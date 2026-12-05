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

public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_1706_10195.LinkRelations1D

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Dimensional Dominance Link-Count Bound (`Section 4.2`)

Formalizes the multi-dimensional range-tree link-count bound (`thm:link-count-nd`,
`main.tex:1044-1053`): two `(d + 1)`-dimensional `BB[α]` range trees on `n` and `m` (`m ≤ n`)
points have at most `O(n (log n log log n)^d)` mutual canonical-cover links.

## Main definitions

- `Papers.«arxiv-1706.10195».RangeTree`, `RangeTree.leafCount`, `RangeTree.pointList`,
  `RangeTree.IsValid`, `RangeTree.numLinks`.

## Main results

- `theorem_link_count_nd` (`thm:link-count-nd`, `main.tex:1047-1053`).
-/

public section

namespace Papers.arxiv_1706_10195

open LeafTree

/-! ### Closed-Interval 1D Companion Bounds -/

/-- Closed-interval 1D linking (`b ∈ C(T^B, [max P_r, ∞))` and `r ∈ C(T^R, (-∞, min P_b])`). -/
@[expose] def AreLinked1DClosed (tR tB : LeafTree ℝ) (r b : NodePath) : Prop :=
  ∃ subR subB, tR.subtreeAt r = some subR ∧ tB.subtreeAt b = some subB ∧
    InCanonicalCover tB (Set.Ici subR.maxLeaf) b ∧
    InCanonicalCover tR (Set.Iic subB.minLeaf) r

/-- Finite set of all closed-interval linked pairs `(r, b)` between `tR` and `tB`. -/
noncomputable def links1DClosed (tR tB : LeafTree ℝ) : Finset (NodePath × NodePath) := by
  classical
  exact (tR.paths.toFinset ×ˢ tB.paths.toFinset).filter (fun p ↦ AreLinked1DClosed tR tB p.1 p.2)

/-- Number of closed-interval 1D links between `tR` and `tB`. -/
noncomputable def numLinks1DClosed (tR tB : LeafTree ℝ) : ℕ :=
  (links1DClosed tR tB).card

/-- Every non-degenerate closed link (`max P_r < min P_b`) is also a strict open link, and
degenerate (`max P_r = min P_b`) closed links number at most `min |R| |B|`. -/
theorem numLinks1DClosed_le_numLinks1D_add_min {tR tB : LeafTree ℝ}
    (hR : tR.IsBST) (hB : tB.IsBST) :
    numLinks1DClosed tR tB ≤ numLinks1D tR tB + min tR.leafCount tB.leafCount := by
  classical
  let deg := (links1DClosed tR tB).filter (fun p ↦
    ∃ subR subB, tR.subtreeAt p.1 = some subR ∧ tB.subtreeAt p.2 = some subB ∧
      subR.maxLeaf = subB.minLeaf)
  have hsub : links1DClosed tR tB ⊆ links1D tR tB ∪ deg := by
    intro ⟨r, b⟩ hmem
    rw [Finset.mem_union]
    have hcl : AreLinked1DClosed tR tB r b := (Finset.mem_filter.mp hmem).2
    obtain ⟨subR, subB, hr, hb, hcb, hcr⟩ := hcl
    have hle : subR.maxLeaf ≤ subB.minLeaf := by
      obtain ⟨s, hs, hI⟩ := hcr.1
      rw [hr] at hs; cases hs
      exact hI subR.maxLeaf subR.maxLeaf_mem
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact Or.inr (Finset.mem_filter.mpr ⟨hmem, subR, subB, hr, hb, heq⟩)
    · left
      rw [mem_links1D_iff]
      refine ⟨subR, subB, hr, hb, ?_, ?_⟩
      · rw [observation_ancestor_testing_open hB hb]
        have h1 := (observation_ancestor_testing hB hb subR.maxLeaf).mp hcb
        exact ⟨hlt, le_of_lt h1.2⟩
      · rw [observation_ancestor_testing_left_open hR hr]
        have h1 := (observation_ancestor_testing_left hR hr subB.minLeaf).mp hcr
        exact ⟨hlt, le_of_lt h1.2⟩
  -- Every degenerate pair `(r, b)` is uniquely determined by `x = max P_r = min P_b`!
  let ptOf (p : NodePath × NodePath) : ℝ :=
    match tR.subtreeAt p.1 with | some subR => subR.maxLeaf | none => 0
  have hinj : Set.InjOn ptOf (deg : Set (NodePath × NodePath)) := by
    rintro ⟨r₁, b₁⟩ h1 ⟨r₂, b₂⟩ h2 hpt
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp h1) with ⟨hcl1, subR₁, subB₁, hr₁, hb₁, heq₁⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp h2) with ⟨hcl2, subR₂, subB₂, hr₂, hb₂, heq₂⟩
    dsimp only at hr₁ hb₁ hr₂ hb₂
    have hx : subR₁.maxLeaf = subR₂.maxLeaf := by simpa [ptOf, hr₁, hr₂] using hpt
    obtain ⟨_, _, hr₁', hb₁', hcb₁, hcr₁⟩ := (Finset.mem_filter.mp hcl1).2
    obtain ⟨_, _, hr₂', hb₂', hcb₂, hcr₂⟩ := (Finset.mem_filter.mp hcl2).2
    dsimp only at hr₁' hb₁' hcb₁ hcr₁ hr₂' hb₂' hcb₂ hcr₂
    rw [hr₁] at hr₁'; cases hr₁'; rw [hb₁] at hb₁'; cases hb₁'
    rw [hr₂] at hr₂'; cases hr₂'; rw [hb₂] at hb₂'; cases hb₂'
    have hReq : r₁ = r₂ := by
      have hcr₂' : InCanonicalCover tR (Set.Iic subR₁.maxLeaf) r₂ := by rwa [hx, heq₂]
      have hcr₁' : InCanonicalCover tR (Set.Iic subR₁.maxLeaf) r₁ := by rwa [heq₁]
      by_contra hne
      have hlen_ne : r₁.length ≠ r₂.length := fun h ↦
        hne (canonicalOneSided_distinct_depths hR (Or.inr (isDownwardClosed_Iic _)) hcr₁' hcr₂' h)
      have hdisj : ∀ a, a ∈ subR₁.toList → a ∉ subR₂.toList := by
        rcases lt_or_gt_of_ne hlen_ne with hlt | hgt
        · rcases canonicalDownward_structure hR (isDownwardClosed_Iic _) hcr₁' hcr₂' (le_of_lt hlt)
            with rfl | ⟨p, hp1, hp2⟩
          · exact absurd rfl hne
          · exact disjoint_toList_of_incomparable hR hr₁ hr₂
              (fun ⟨w, hw⟩ ↦ by
                rw [hp1] at hw; rcases hp2 with ⟨w', hw'⟩
                have h1 := congrArg (List.drop p.length) (hw.trans hw'.symm)
                simp at h1)
              (fun ⟨w, hw⟩ ↦ by
                have := congrArg List.length hw
                rw [List.length_append] at this; omega)
        · rcases canonicalDownward_structure hR (isDownwardClosed_Iic _) hcr₂' hcr₁' (le_of_lt hgt)
            with rfl | ⟨p, hp1, hp2⟩
          · exact absurd rfl hne
          · intro a ha₁ ha₂
            exact disjoint_toList_of_incomparable hR hr₂ hr₁
              (fun ⟨w, hw⟩ ↦ by
                rw [hp1] at hw; rcases hp2 with ⟨w', hw'⟩
                have h1 := congrArg (List.drop p.length) (hw.trans hw'.symm)
                simp at h1)
              (fun ⟨w, hw⟩ ↦ by
                have := congrArg List.length hw
                rw [List.length_append] at this; omega) a ha₂ ha₁
      exact hdisj subR₁.maxLeaf subR₁.maxLeaf_mem (hx ▸ subR₂.maxLeaf_mem)
    have hBeq : b₁ = b₂ := by
      have hcb₂' : InCanonicalCover tB (Set.Ici subR₁.maxLeaf) b₂ := by rwa [hx]
      by_contra hne
      have hlen_ne : b₁.length ≠ b₂.length := fun h ↦
        hne (canonicalOneSided_distinct_depths hB (Or.inl (isUpwardClosed_Ici _)) hcb₁ hcb₂' h)
      have hdisj : ∀ a, a ∈ subB₁.toList → a ∉ subB₂.toList := by
        rcases lt_or_gt_of_ne hlen_ne with hlt | hgt
        · rcases canonicalUpward_structure hB (isUpwardClosed_Ici _) hcb₁ hcb₂' (le_of_lt hlt)
            with rfl | ⟨p, hp1, hp2⟩
          · exact absurd rfl hne
          · exact disjoint_toList_of_incomparable hB hb₁ hb₂
              (fun ⟨w, hw⟩ ↦ by
                rw [hp1] at hw; rcases hp2 with ⟨w', hw'⟩
                have h1 := congrArg (List.drop p.length) (hw.trans hw'.symm)
                simp at h1)
              (fun ⟨w, hw⟩ ↦ by
                have := congrArg List.length hw
                rw [List.length_append] at this; omega)
        · rcases canonicalUpward_structure hB (isUpwardClosed_Ici _) hcb₂' hcb₁ (le_of_lt hgt)
            with rfl | ⟨p, hp1, hp2⟩
          · exact absurd rfl hne
          · intro a ha₁ ha₂
            exact disjoint_toList_of_incomparable hB hb₂ hb₁
              (fun ⟨w, hw⟩ ↦ by
                rw [hp1] at hw; rcases hp2 with ⟨w', hw'⟩
                have h1 := congrArg (List.drop p.length) (hw.trans hw'.symm)
                simp at h1)
              (fun ⟨w, hw⟩ ↦ by
                have := congrArg List.length hw
                rw [List.length_append] at this; omega) a ha₂ ha₁
      have hmem1 : subR₁.maxLeaf ∈ subB₁.toList := heq₁ ▸ subB₁.minLeaf_mem
      have hmem2 : subR₁.maxLeaf ∈ subB₂.toList := (hx.trans heq₂) ▸ subB₂.minLeaf_mem
      exact hdisj subR₁.maxLeaf hmem1 hmem2
    exact Prod.ext hReq hBeq
  have hdegR : deg.card ≤ tR.leafCount := by
    rw [← Finset.card_image_of_injOn hinj, ← tR.toList_length]
    calc
      (deg.image ptOf).card ≤ tR.toList.toFinset.card := Finset.card_le_card (fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨⟨r, b⟩, hmem, rfl⟩
        rcases Finset.mem_filter.mp hmem with ⟨_, subR, _, hr, _, _⟩
        simp only [ptOf, hr, List.mem_toFinset]
        exact mem_toList_of_subtreeAt hr subR.maxLeaf_mem)
      _ ≤ tR.toList.length := List.toFinset_card_le _
  have hdegB : deg.card ≤ tB.leafCount := by
    rw [← Finset.card_image_of_injOn hinj, ← tB.toList_length]
    calc
      (deg.image ptOf).card ≤ tB.toList.toFinset.card := Finset.card_le_card (fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨⟨r, b⟩, hmem, rfl⟩
        rcases Finset.mem_filter.mp hmem with ⟨_, subR, subB, hr, hb, heq⟩
        simp only [ptOf, hr, heq, List.mem_toFinset]
        exact mem_toList_of_subtreeAt hb subB.minLeaf_mem)
      _ ≤ tB.toList.length := List.toFinset_card_le _
  have hcard := Finset.card_le_card hsub
  have hu := Finset.card_union_le (links1D tR tB) deg
  simp only [numLinks1DClosed, numLinks1D_eq]
  omega

/-- Closed-interval companion to Theorem 16 (`thm:link-count-1d`). -/
theorem theorem_link_count_1d_closed {α_bal : ℝ} (hα0 : 0 < α_bal) (hα1 : α_bal < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (tR tB : LeafTree ℝ),
      tR.IsBST → tB.IsBST → tR.IsBBAlpha α_bal → tB.IsBBAlpha α_bal →
      (numLinks1DClosed tR tB : ℝ) ≤ C * ((tR.leafCount + tB.leafCount : ℕ) : ℝ) := by
  obtain ⟨C, hC, h1D⟩ := theorem_link_count_1d hα0 hα1
  refine ⟨C + 1, by linarith, fun tR tB hR hB hbR hbB ↦ ?_⟩
  have hcl : (numLinks1DClosed tR tB : ℝ) ≤
      (numLinks1D tR tB : ℝ) + ((min tR.leafCount tB.leafCount : ℕ) : ℝ) := by
    exact_mod_cast numLinks1DClosed_le_numLinks1D_add_min hR hB
  have hmin : ((min tR.leafCount tB.leafCount : ℕ) : ℝ) ≤
      ((tR.leafCount + tB.leafCount : ℕ) : ℝ) := by
    exact_mod_cast le_trans (min_le_left _ _) (Nat.le_add_right _ _)
  have h1 := h1D tR tB hR hB hbR hbB
  linarith



/-! ### Multi-Dimensional `BB[α]` Range Trees and Theorem 17 (`thm:link-count-nd`) -/

/-- A `(d + 1)`-dimensional layered range tree (`main.tex:907, 1044-1053`):
- `d = 0`: a 1D `LeafTree` on `Fin 1 → ℝ`.
- `d + 1`: a primary `LeafTree` on `Fin (d + 2) → ℝ` ordered by coordinate `0`, together with an
  associated `(d + 1)`-dimensional range tree `assoc u` at every node `u` of the primary tree. -/
inductive RangeTree : ℕ → Type where
  /-- Base 1-dimensional range tree (`d = 0`). -/
  | base (t : LeafTree (Fin 1 → ℝ)) : RangeTree 0
  /-- Layered `(d + 2)`-dimensional range tree with primary skeleton and associated subtrees. -/
  | layer {d : ℕ} (skeleton : LeafTree (Fin (d + 2) → ℝ))
      (assoc : NodePath → RangeTree d) : RangeTree (d + 1)

namespace RangeTree

/-- Number of points stored in a `(d + 1)`-dimensional range tree. -/
def leafCount : ∀ {d : ℕ}, RangeTree d → ℕ
  | _, .base t => t.leafCount
  | _, .layer sk _ => sk.leafCount

@[simp]
theorem leafCount_base (t : LeafTree (Fin 1 → ℝ)) : (RangeTree.base t).leafCount = t.leafCount := by
  rfl

@[simp]
theorem leafCount_layer {d : ℕ} (sk : LeafTree (Fin (d + 2) → ℝ)) (assoc : NodePath → RangeTree d) :
    (RangeTree.layer sk assoc).leafCount = sk.leafCount := by rfl

/-- List of points stored in the top layer of a `(d + 1)`-dimensional range tree. -/
def pointList : ∀ {d : ℕ}, RangeTree d → List (Fin (d + 1) → ℝ)
  | _, .base t => t.toList
  | _, .layer sk _ => sk.toList

@[simp]
theorem pointList_base (t : LeafTree (Fin 1 → ℝ)) : (RangeTree.base t).pointList = t.toList := by
  rfl

@[simp]
theorem pointList_layer {d : ℕ} (sk : LeafTree (Fin (d + 2) → ℝ)) (assoc : NodePath → RangeTree d) :
    (RangeTree.layer sk assoc).pointList = sk.toList := by rfl

theorem one_le_leafCount {d : ℕ} (t : RangeTree d) : 1 ≤ t.leafCount := by
  cases t with
  | base tr => exact tr.one_le_leafCount
  | layer sk _ => exact sk.one_le_leafCount

/-- Validity invariant for a `(d + 1)`-dimensional `BB[α]` range tree: every layer is a `BB[α]`
BST in its coordinate, and the associated tree at every node `u` stores the exact `Fin.tail`
projection of `P_u`. -/
def IsValid (α_bal : ℝ) : ∀ {d : ℕ}, RangeTree d → Prop
  | _, .base t => (t.map (· 0)).IsBST ∧ t.IsBBAlpha α_bal
  | _, .layer sk assoc =>
      (sk.map (· 0)).IsBST ∧ sk.IsBBAlpha α_bal ∧
      ∀ u sub, sk.subtreeAt u = some sub →
        (assoc u).IsValid α_bal ∧ (assoc u).pointList.Perm (sub.toList.map Fin.tail)

theorem isValid_base_iff (α_bal : ℝ) (t : LeafTree (Fin 1 → ℝ)) :
    (RangeTree.base t).IsValid α_bal ↔ (t.map (· 0)).IsBST ∧ t.IsBBAlpha α_bal := by rfl

theorem isValid_layer_iff {d : ℕ} (α_bal : ℝ) (sk : LeafTree (Fin (d + 2) → ℝ))
    (assoc : NodePath → RangeTree d) :
    (RangeTree.layer sk assoc).IsValid α_bal ↔
      (sk.map (· 0)).IsBST ∧ sk.IsBBAlpha α_bal ∧
      ∀ u sub, sk.subtreeAt u = some sub →
        (assoc u).IsValid α_bal ∧ (assoc u).pointList.Perm (sub.toList.map Fin.tail) := by rfl

theorem isValid_assoc_leafCount {α_bal : ℝ} {d : ℕ}
    {sk : LeafTree (Fin (d + 2) → ℝ)} {assoc : NodePath → RangeTree d}
    (hv : (RangeTree.layer sk assoc).IsValid α_bal)
    {u : NodePath} {sub : LeafTree (Fin (d + 2) → ℝ)} (hsub : sk.subtreeAt u = some sub) :
    (assoc u).leafCount = sub.leafCount := by
  have hperm := (hv.2.2 u sub hsub).2
  have hlen : ∀ {k : ℕ} (rt : RangeTree k), rt.pointList.length = rt.leafCount := by
    intro k rt; cases rt with
    | base tr => exact tr.toList_length
    | layer s _ => exact s.toList_length
  rw [← hlen (assoc u), hperm.length_eq, List.length_map, sub.toList_length]

/-- Total number of mutual canonical-cover links `numLinks(T^R, T^B)` between two
`(d + 1)`-dimensional range trees (`main.tex:907, 1045`). -/
noncomputable def numLinks : ∀ {d : ℕ}, RangeTree d → RangeTree d → ℕ
  | _, .base tR, .base tB => numLinks1D (tR.map (· 0)) (tB.map (· 0))
  | _, .layer skR assocR, .layer skB assocB => by
      classical
      exact ∑ u ∈ skR.paths.toFinset, ∑ v ∈ skB.paths.toFinset,
        if AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v then
          numLinks (assocR u) (assocB v)
        else 0

@[simp]
theorem numLinks_base (tR tB : LeafTree (Fin 1 → ℝ)) :
    (RangeTree.base tR).numLinks (RangeTree.base tB) =
      numLinks1D (tR.map (· 0)) (tB.map (· 0)) := by rfl

theorem numLinks_layer {d : ℕ} (skR skB : LeafTree (Fin (d + 2) → ℝ))
    (assocR assocB : NodePath → RangeTree d) :
    (RangeTree.layer skR assocR).numLinks (RangeTree.layer skB assocB) = by
      classical
      exact ∑ u ∈ skR.paths.toFinset, ∑ v ∈ skB.paths.toFinset,
        if AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v then
          numLinks (assocR u) (assocB v)
        else 0 := by rfl

end RangeTree

private theorem numLinks1D_le_trivial {α_bal : ℝ} (hα0 : 0 < α_bal) (hα1 : α_bal < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ (tR tB : LeafTree ℝ),
      tR.IsBST → tB.IsBST → tR.IsBBAlpha α_bal → tB.IsBBAlpha α_bal →
      (numLinks1D tR tB : ℝ) ≤
        D * ((min tR.leafCount tB.leafCount : ℕ) : ℝ) *
          (logBound (max tR.leafCount tB.leafCount) : ℝ) := by
  classical
  obtain ⟨Ch, hCh_pos, hCh⟩ := bbAlpha_height_le_const_mul_logBound (α := ℝ) hα0 hα1
  refine ⟨2 * (Ch : ℝ), by positivity, fun tR tB hR hB hbR hbB ↦ ?_⟩
  have hboundR : numLinks1D tR tB ≤ tR.nodeCount * tB.height := by
    have hsub : links1D tR tB ⊆ tR.paths.toFinset.biUnion (fun r ↦
        (tB.paths.toFinset.filter (fun b ↦ AreLinked1D tR tB r b)).image (fun b ↦ (r, b))) := by
      rintro ⟨r, b⟩ hmem
      have hlnk := (mem_links1D_iff tR tB r b).mp hmem
      have ⟨_, _, hr, hb, _, _⟩ := hlnk
      exact Finset.mem_biUnion.mpr
        ⟨r, List.mem_toFinset.mpr ((mem_paths_iff tR r).mpr (by simp [hr])),
         Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr
           ⟨List.mem_toFinset.mpr ((mem_paths_iff tB b).mpr (by simp [hb])), hlnk⟩, rfl⟩⟩
    have hrow : ∀ r ∈ tR.paths.toFinset,
        ((tB.paths.toFinset.filter (fun b ↦ AreLinked1D tR tB r b)).image (fun b ↦ (r, b))).card ≤
          tB.height := by
      intro r hr
      obtain ⟨subR, hsubR⟩ :=
        Option.isSome_iff_exists.mp ((mem_paths_iff tR r).mp (List.mem_toFinset.mp hr))
      calc
        ((tB.paths.toFinset.filter (fun b ↦ AreLinked1D tR tB r b)).image (fun b ↦ (r, b))).card
            ≤ (tB.paths.toFinset.filter (fun b ↦ AreLinked1D tR tB r b)).card :=
              Finset.card_image_le
        _ ≤ (tB.canonicalCoverFinset (Set.Ioi subR.maxLeaf)).card :=
              Finset.card_le_card (fun b hb ↦ by
            obtain ⟨sR, _, hr', _, hcb, _⟩ := (Finset.mem_filter.mp hb).2
            rw [hsubR] at hr'; cases hr'
            exact (mem_canonicalCoverFinset_iff _ _ _).mpr hcb)
        _ ≤ tB.height := canonicalCover_card_le_height hB (Or.inl (isUpwardClosed_Ioi _))
    rw [numLinks1D_eq]
    calc
      (links1D tR tB).card ≤ ∑ r ∈ tR.paths.toFinset,
          ((tB.paths.toFinset.filter
              (fun b ↦ AreLinked1D tR tB r b)).image (fun b ↦ (r, b))).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ tR.paths.toFinset, tB.height := Finset.sum_le_sum hrow
      _ = tR.paths.toFinset.card * tB.height := by rw [Finset.sum_const, smul_eq_mul]
      _ = tR.nodeCount * tB.height := by
        rw [List.toFinset_card_of_nodup tR.paths_nodup, tR.paths_length]
  have hboundB : numLinks1D tR tB ≤ tB.nodeCount * tR.height := by
    have hsub : links1D tR tB ⊆ tB.paths.toFinset.biUnion (fun b ↦
        (tR.paths.toFinset.filter (fun r ↦ AreLinked1D tR tB r b)).image (fun r ↦ (r, b))) := by
      rintro ⟨r, b⟩ hmem
      have hlnk := (mem_links1D_iff tR tB r b).mp hmem
      have ⟨_, _, hr, hb, _, _⟩ := hlnk
      exact Finset.mem_biUnion.mpr
        ⟨b, List.mem_toFinset.mpr ((mem_paths_iff tB b).mpr (by simp [hb])),
         Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
           ⟨List.mem_toFinset.mpr ((mem_paths_iff tR r).mpr (by simp [hr])), hlnk⟩, rfl⟩⟩
    have hcol : ∀ b ∈ tB.paths.toFinset,
        ((tR.paths.toFinset.filter (fun r ↦ AreLinked1D tR tB r b)).image (fun r ↦ (r, b))).card ≤
          tR.height := by
      intro b hb
      obtain ⟨subB, hsubB⟩ :=
        Option.isSome_iff_exists.mp ((mem_paths_iff tB b).mp (List.mem_toFinset.mp hb))
      calc
        ((tR.paths.toFinset.filter (fun r ↦ AreLinked1D tR tB r b)).image (fun r ↦ (r, b))).card
            ≤ (tR.paths.toFinset.filter (fun r ↦ AreLinked1D tR tB r b)).card :=
              Finset.card_image_le
        _ ≤ (tR.canonicalCoverFinset (Set.Iio subB.minLeaf)).card :=
              Finset.card_le_card (fun r hr ↦ by
            obtain ⟨_, sB, _, hb', _, hcr⟩ := (Finset.mem_filter.mp hr).2
            rw [hsubB] at hb'; cases hb'
            exact (mem_canonicalCoverFinset_iff _ _ _).mpr hcr)
        _ ≤ tR.height := canonicalCover_card_le_height hR (Or.inr (isDownwardClosed_Iio _))
    rw [numLinks1D_eq]
    calc
      (links1D tR tB).card ≤ ∑ b ∈ tB.paths.toFinset,
          ((tR.paths.toFinset.filter
              (fun r ↦ AreLinked1D tR tB r b)).image (fun r ↦ (r, b))).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ tB.paths.toFinset, tR.height := Finset.sum_le_sum hcol
      _ = tB.paths.toFinset.card * tR.height := by rw [Finset.sum_const, smul_eq_mul]
      _ = tB.nodeCount * tR.height := by
        rw [List.toFinset_card_of_nodup tB.paths_nodup, tB.paths_length]
  have hncR := tR.nodeCount_eq_two_mul_leafCount_sub_one
  have hncB := tB.nodeCount_eq_two_mul_leafCount_sub_one
  have hhR : tR.height ≤ Ch * logBound (max tR.leafCount tB.leafCount) :=
    le_trans (hCh tR hbR) (Nat.mul_le_mul_left Ch (logBound_mono (le_max_left _ _)))
  have hhB : tB.height ≤ Ch * logBound (max tR.leafCount tB.leafCount) :=
    le_trans (hCh tB hbB) (Nat.mul_le_mul_left Ch (logBound_mono (le_max_right _ _)))
  rcases le_total tR.leafCount tB.leafCount with hle | hle
  · have hmin : min tR.leafCount tB.leafCount = tR.leafCount := min_eq_left hle
    have hnat : numLinks1D tR tB ≤
        2 * Ch * min tR.leafCount tB.leafCount * logBound (max tR.leafCount tB.leafCount) := by
      rw [hmin]
      have : tR.nodeCount ≤ 2 * tR.leafCount := by omega
      calc
        numLinks1D tR tB ≤ tR.nodeCount * tB.height := hboundR
        _ ≤ (2 * tR.leafCount) * (Ch * logBound (max tR.leafCount tB.leafCount)) :=
            Nat.mul_le_mul this hhB
        _ = 2 * Ch * tR.leafCount * logBound (max tR.leafCount tB.leafCount) := by ring
    exact_mod_cast hnat
  · have hmin : min tR.leafCount tB.leafCount = tB.leafCount := min_eq_right hle
    have hnat : numLinks1D tR tB ≤
        2 * Ch * min tR.leafCount tB.leafCount * logBound (max tR.leafCount tB.leafCount) := by
      rw [hmin]
      have : tB.nodeCount ≤ 2 * tB.leafCount := by omega
      calc
        numLinks1D tR tB ≤ tB.nodeCount * tR.height := hboundB
        _ ≤ (2 * tB.leafCount) * (Ch * logBound (max tR.leafCount tB.leafCount)) :=
            Nat.mul_le_mul this hhR
        _ = 2 * Ch * tB.leafCount * logBound (max tR.leafCount tB.leafCount) := by ring
    exact_mod_cast hnat

private theorem sortByLength_strict {S : Finset NodePath}
    (hinj : ∀ u ∈ S, ∀ v ∈ S, u.length = v.length → u = v) :
    ∃ vs : List NodePath, vs.Nodup ∧ (∀ v, v ∈ vs ↔ v ∈ S) ∧
      vs.Pairwise (fun u v ↦ u.length < v.length) := by
  let vs := S.toList.mergeSort (fun u v ↦ decide (u.length ≤ v.length))
  have hperm : vs.Perm S.toList := List.mergeSort_perm _ _
  have hnd : vs.Nodup := hperm.nodup_iff.mpr S.nodup_toList
  have hmem : ∀ v, v ∈ vs ↔ v ∈ S := fun v ↦ by rw [hperm.mem_iff, Finset.mem_toList]
  have hpw_le : vs.Pairwise (fun u v ↦ u.length ≤ v.length) := by
    have h1 := List.pairwise_mergeSort (le := fun u v : NodePath ↦ decide (u.length ≤ v.length))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) S.toList
    exact h1.imp (fun h ↦ of_decide_eq_true h)
  have hpw_lt : vs.Pairwise (fun u v ↦ u.length < v.length) := by
    rw [List.pairwise_iff_getElem] at hpw_le ⊢
    intro i j hi hj hij
    have hle := hpw_le i j hi hj hij
    have hne : vs[i] ≠ vs[j] := fun h ↦ by
      have hinj' := List.nodup_iff_injective_getElem.mp hnd
      have := hinj' (a₁ := (⟨i, hi⟩ : Fin vs.length)) (a₂ := (⟨j, hj⟩ : Fin vs.length)) h
      simp only [Fin.mk.injEq] at this; omega
    have hne_len : vs[i].length ≠ vs[j].length := fun h ↦
      hne (hinj _ ((hmem _).mp (List.getElem_mem hi)) _ ((hmem _).mp (List.getElem_mem hj)) h)
    omega
  exact ⟨vs, hnd, hmem, hpw_lt⟩

/-- Simultaneous induction proving both the tight `O(max(n, m) · (log · log log)^d)` bound and
the trivial `O(min(n, m) · log^{2d + 1})` bound for `(d + 1)`-dimensional `BB[α]` range trees
(`main.tex:1052`). -/
private theorem theorem_link_count_nd_both {α_bal : ℝ} (hα0 : 0 < α_bal) (hα1 : α_bal < 1) :
    ∀ d : ℕ, ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (tR tB : RangeTree d), tR.IsValid α_bal → tB.IsValid α_bal →
        (tR.numLinks tB : ℝ) ≤
          C * ((max tR.leafCount tB.leafCount : ℕ) : ℝ) *
            ((logBound (max tR.leafCount tB.leafCount) : ℝ) *
             (logLogBound (max tR.leafCount tB.leafCount) : ℝ)) ^ d ∧
        (tR.numLinks tB : ℝ) ≤
          D * ((min tR.leafCount tB.leafCount : ℕ) : ℝ) *
            (logBound (max tR.leafCount tB.leafCount) : ℝ) ^ (2 * d + 1) := by
  classical
  set c : ℝ := 1 / (1 - α_bal)
  have h1m : 0 < 1 - α_bal := by linarith
  have hc1 : 1 < c := by rw [one_lt_div h1m]; linarith
  obtain ⟨Kc, hKc⟩ := exists_pow_ge_real hc1 2
  intro d
  induction d with
  | zero =>
    obtain ⟨C0, hC0_pos, hC0⟩ := theorem_link_count_1d hα0 hα1
    obtain ⟨D0, hD0_pos, hD0⟩ := numLinks1D_le_trivial hα0 hα1
    refine ⟨2 * C0, D0, by positivity, hD0_pos, fun tR tB hR hB ↦ ?_⟩
    cases tR with
    | base trR =>
      cases tB with
      | base trB =>
        simp only [RangeTree.numLinks, RangeTree.leafCount, pow_zero, mul_one, mul_zero, zero_add,
          pow_one]
        have h1 := hC0 (trR.map (· 0)) (trB.map (· 0)) hR.1 hB.1
          (LeafTree.isBBAlpha_map _ hR.2) (LeafTree.isBBAlpha_map _ hB.2)
        have h2 := hD0 (trR.map (· 0)) (trB.map (· 0)) hR.1 hB.1
          (LeafTree.isBBAlpha_map _ hR.2) (LeafTree.isBBAlpha_map _ hB.2)
        simp only [LeafTree.leafCount_map] at h1 h2
        have hsum_le : ((trR.leafCount + trB.leafCount : ℕ) : ℝ) ≤
            2 * ((max trR.leafCount trB.leafCount : ℕ) : ℝ) := by
          have : trR.leafCount + trB.leafCount ≤ 2 * max trR.leafCount trB.leafCount := by omega
          exact_mod_cast this
        exact ⟨by nlinarith, h2⟩
  | succ d ih =>
    obtain ⟨Cd, Dd, hCd_pos, hDd_pos, hIH⟩ := ih
    obtain ⟨Ch, hCh_pos, hCh⟩ :=
      bbAlpha_height_le_const_mul_logBound (α := Fin (d + 2) → ℝ) hα0 hα1
    set Dnext : ℝ := (Ch : ℝ) ^ 2 * Dd
    set Cstar : ℝ := ((Kc * (d + 1) : ℕ) : ℝ) * Cd + Dd / α_bal ^ 2
    set Cnext : ℝ := 2 * (Ch : ℝ) * Cstar
    refine ⟨Cnext, Dnext, by positivity, by positivity, fun tR tB hR hB ↦ ?_⟩
    cases tR with
    | layer skR assocR =>
      cases tB with
      | layer skB assocB =>
        set n := skR.leafCount
        set m := skB.leafCount
        set N := max n m
        set L : ℝ := (logBound N : ℝ)
        set LL : ℝ := (logLogBound N : ℝ)
        have hL2 : (2 : ℝ) ≤ L := by dsimp only [L]; exact_mod_cast two_le_logBound N
        have hLL2 : (2 : ℝ) ≤ LL := by dsimp only [LL]; exact_mod_cast two_le_logLogBound N
        have hL_pos : 0 < L := by linarith
        have hLL_pos : 0 < LL := by linarith
        have hhR : skR.height ≤ Ch * logBound N :=
          le_trans (hCh skR hR.2.1) (Nat.mul_le_mul_left Ch (logBound_mono (le_max_left n m)))
        have hhB : skB.height ≤ Ch * logBound N :=
          le_trans (hCh skB hB.2.1) (Nat.mul_le_mul_left Ch (logBound_mono (le_max_right n m)))
        have hsum_cast : (RangeTree.numLinks (RangeTree.layer skR assocR)
            (RangeTree.layer skB assocB) : ℝ) =
            ∑ u ∈ skR.paths.toFinset, ∑ v ∈ skB.paths.toFinset,
              if AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v then
                ((assocR u).numLinks (assocB v) : ℝ)
              else 0 := by
          simp only [RangeTree.numLinks]
          push_cast
          refine Finset.sum_congr rfl (fun u _ ↦ Finset.sum_congr rfl (fun v _ ↦ ?_))
          split_ifs <;> simp
        -- Step 1: Trivial bound `Dnext * min n m * L ^ (2 * (d + 1) + 1)`.
        have htriv : (RangeTree.numLinks (RangeTree.layer skR assocR)
            (RangeTree.layer skB assocB) : ℝ) ≤
            Dnext * ((min n m : ℕ) : ℝ) * L ^ (2 * (d + 1) + 1) := by
          have hpair_triv : ∀ u ∈ skR.paths.toFinset, ∀ v ∈ skB.paths.toFinset,
              AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v →
              ((assocR u).numLinks (assocB v) : ℝ) ≤
                Dd * ((min (assocR u).leafCount (assocB v).leafCount : ℕ) : ℝ) *
                  L ^ (2 * d + 1) := by
            intro u hu v hv _
            obtain ⟨subR, hsubR⟩ := Option.isSome_iff_exists.mp
              ((mem_paths_iff skR u).mp (List.mem_toFinset.mp hu))
            obtain ⟨subB, hsubB⟩ := Option.isSome_iff_exists.mp
              ((mem_paths_iff skB v).mp (List.mem_toFinset.mp hv))
            have h2 := (hIH (assocR u) (assocB v)
              (hR.2.2 u subR hsubR).1 (hB.2.2 v subB hsubB).1).2
            have hle_N : max (assocR u).leafCount (assocB v).leafCount ≤ N := by
              rw [RangeTree.isValid_assoc_leafCount hR hsubR,
                RangeTree.isValid_assoc_leafCount hB hsubB]
              have h1 := leafCount_le_of_prefix (subtreeAt_nil skR) hsubR (List.nil_prefix)
              have h2' := leafCount_le_of_prefix (subtreeAt_nil skB) hsubB (List.nil_prefix)
              exact max_le (le_trans h1 (le_max_left n m)) (le_trans h2' (le_max_right n m))
            have hL_le : (logBound (max (assocR u).leafCount (assocB v).leafCount) : ℝ) ≤ L := by
              dsimp only [L]; exact_mod_cast logBound_mono hle_N
            exact le_trans h2 (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hL_le _) (by positivity))
          rcases le_total n m with hnm | hmn
          · have hmin : ((min n m : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast min_eq_left hnm
            rw [hmin, hsum_cast]
            have hrow : ∀ u ∈ skR.paths.toFinset,
                (∑ v ∈ skB.paths.toFinset,
                  if AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v then
                    ((assocR u).numLinks (assocB v) : ℝ) else 0) ≤
                ((Ch : ℝ) * L) * (Dd * ((match skR.subtreeAt u with
                  | some s => s.leafCount | none => 0 : ℕ) : ℝ) * L ^ (2 * d + 1)) := by
              intro u hu
              obtain ⟨subU, hsubU⟩ := Option.isSome_iff_exists.mp
                ((mem_paths_iff skR u).mp (List.mem_toFinset.mp hu))
              have hu_cnt := RangeTree.isValid_assoc_leafCount hR hsubU
              have h1 : (∑ v ∈ skB.paths.toFinset,
                    if AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v then
                      ((assocR u).numLinks (assocB v) : ℝ) else 0) ≤
                  ((skB.paths.toFinset.filter
                      (fun v ↦ AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v)).card : ℝ) *
                    (Dd * (subU.leafCount : ℝ) * L ^ (2 * d + 1)) := by
                calc
                  _ ≤ ∑ v ∈ skB.paths.toFinset,
                        if AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v then
                          Dd * (subU.leafCount : ℝ) * L ^ (2 * d + 1) else 0 := by
                        refine Finset.sum_le_sum (fun v hv ↦ ?_)
                        split_ifs with hlnk
                        · have hmin' : ((min (assocR u).leafCount (assocB v).leafCount : ℕ) : ℝ) ≤
                              (subU.leafCount : ℝ) := by
                            rw [← hu_cnt]; exact_mod_cast min_le_left _ _
                          exact le_trans (hpair_triv u hu v hv hlnk) (mul_le_mul_of_nonneg_right
                            (mul_le_mul_of_nonneg_left hmin' (le_of_lt hDd_pos)) (by positivity))
                        · exact le_rfl
                  _ = ((skB.paths.toFinset.filter
                          (fun v ↦ AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v)).card : ℝ) *
                        (Dd * (subU.leafCount : ℝ) * L ^ (2 * d + 1)) := by
                        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                          nsmul_eq_mul]
              have hcard_v : (skB.paths.toFinset.filter
                  (fun v ↦ AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v)).card ≤ skB.height := by
                have hsub : skB.paths.toFinset.filter
                    (fun v ↦ AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v) ⊆
                    (skB.map (· 0)).canonicalCoverFinset (Set.Ioi (subU.map (· 0)).maxLeaf) := by
                  intro v hv
                  obtain ⟨sR, _, hr', _, hcb, _⟩ := (Finset.mem_filter.mp hv).2
                  rw [LeafTree.subtreeAt_map, hsubU] at hr'; cases hr'
                  exact (mem_canonicalCoverFinset_iff _ _ _).mpr hcb
                simpa using le_trans (Finset.card_le_card hsub)
                  (canonicalCover_card_le_height hB.1 (Or.inl (isUpwardClosed_Ioi _)))
              have hcardR : ((skB.paths.toFinset.filter
                  (fun v ↦ AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v)).card : ℝ) ≤
                  (Ch : ℝ) * L := by dsimp only [L]; exact_mod_cast le_trans hcard_v hhB
              rw [hsubU]
              exact le_trans h1 (mul_le_mul_of_nonneg_right hcardR (by positivity))
            have htot : (∑ u ∈ skR.paths.toFinset,
                ((match skR.subtreeAt u with | some s => s.leafCount | none => 0 : ℕ) : ℝ)) ≤
                ((Ch : ℝ) * L) * (n : ℝ) := by
              have hnat : (∑ u ∈ skR.paths.toFinset,
                  match skR.subtreeAt u with | some s => s.leafCount | none => 0) ≤
                  Ch * logBound N * n := by
                have hs := sum_leafCount_paths_le skR
                have hle := le_trans hs (Nat.mul_le_mul_right n hhR)
                convert hle; cases skR.subtreeAt _ <;> rfl
              rw [← Nat.cast_sum]
              dsimp only [L]
              exact_mod_cast hnat
            have hsum_u := Finset.sum_le_sum hrow
            have hrw : (∑ u ∈ skR.paths.toFinset,
                ((Ch : ℝ) * L) * (Dd * ((match skR.subtreeAt u with
                  | some s => s.leafCount | none => 0 : ℕ) : ℝ) * L ^ (2 * d + 1))) =
                ((Ch : ℝ) * L * Dd * L ^ (2 * d + 1)) * (∑ u ∈ skR.paths.toFinset,
                  ((match skR.subtreeAt u with | some s => s.leafCount | none => 0 : ℕ) : ℝ)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ ↦ by ring)
            rw [hrw] at hsum_u
            calc
              _ ≤ ((Ch : ℝ) * L * Dd * L ^ (2 * d + 1)) * (((Ch : ℝ) * L) * (n : ℝ)) :=
                le_trans hsum_u (mul_le_mul_of_nonneg_left htot (by positivity))
              _ = Dnext * (n : ℝ) * L ^ (2 * (d + 1) + 1) := by simp only [Dnext]; ring
          · have hmin : ((min n m : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast min_eq_right hmn
            rw [hmin, hsum_cast, Finset.sum_comm]
            have hcol : ∀ v ∈ skB.paths.toFinset,
                (∑ u ∈ skR.paths.toFinset,
                  if AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v then
                    ((assocR u).numLinks (assocB v) : ℝ) else 0) ≤
                ((Ch : ℝ) * L) * (Dd * ((match skB.subtreeAt v with
                  | some s => s.leafCount | none => 0 : ℕ) : ℝ) * L ^ (2 * d + 1)) := by
              intro v hv
              obtain ⟨subV, hsubV⟩ := Option.isSome_iff_exists.mp
                ((mem_paths_iff skB v).mp (List.mem_toFinset.mp hv))
              have hv_cnt := RangeTree.isValid_assoc_leafCount hB hsubV
              have h1 : (∑ u ∈ skR.paths.toFinset,
                    if AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v then
                      ((assocR u).numLinks (assocB v) : ℝ) else 0) ≤
                  ((skR.paths.toFinset.filter
                      (fun u ↦ AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v)).card : ℝ) *
                    (Dd * (subV.leafCount : ℝ) * L ^ (2 * d + 1)) := by
                calc
                  _ ≤ ∑ u ∈ skR.paths.toFinset,
                        if AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v then
                          Dd * (subV.leafCount : ℝ) * L ^ (2 * d + 1) else 0 := by
                        refine Finset.sum_le_sum (fun u hu ↦ ?_)
                        split_ifs with hlnk
                        · have hmin' : ((min (assocR u).leafCount (assocB v).leafCount : ℕ) : ℝ) ≤
                              (subV.leafCount : ℝ) := by
                            rw [← hv_cnt]; exact_mod_cast min_le_right _ _
                          exact le_trans (hpair_triv u hu v hv hlnk) (mul_le_mul_of_nonneg_right
                            (mul_le_mul_of_nonneg_left hmin' (le_of_lt hDd_pos)) (by positivity))
                        · exact le_rfl
                  _ = ((skR.paths.toFinset.filter
                          (fun u ↦ AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v)).card : ℝ) *
                        (Dd * (subV.leafCount : ℝ) * L ^ (2 * d + 1)) := by
                        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                          nsmul_eq_mul]
              have hcard_u : (skR.paths.toFinset.filter
                  (fun u ↦ AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v)).card ≤ skR.height := by
                have hsub : skR.paths.toFinset.filter
                    (fun u ↦ AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v) ⊆
                    (skR.map (· 0)).canonicalCoverFinset (Set.Iio (subV.map (· 0)).minLeaf) := by
                  intro u hu
                  obtain ⟨_, sB, _, hb', _, hcr⟩ := (Finset.mem_filter.mp hu).2
                  rw [LeafTree.subtreeAt_map, hsubV] at hb'; cases hb'
                  exact (mem_canonicalCoverFinset_iff _ _ _).mpr hcr
                simpa using le_trans (Finset.card_le_card hsub)
                  (canonicalCover_card_le_height hR.1 (Or.inr (isDownwardClosed_Iio _)))
              have hcardR : ((skR.paths.toFinset.filter
                  (fun u ↦ AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v)).card : ℝ) ≤
                  (Ch : ℝ) * L := by dsimp only [L]; exact_mod_cast le_trans hcard_u hhR
              rw [hsubV]
              exact le_trans h1 (mul_le_mul_of_nonneg_right hcardR (by positivity))
            have htot : (∑ v ∈ skB.paths.toFinset,
                ((match skB.subtreeAt v with | some s => s.leafCount | none => 0 : ℕ) : ℝ)) ≤
                ((Ch : ℝ) * L) * (m : ℝ) := by
              have hnat : (∑ v ∈ skB.paths.toFinset,
                  match skB.subtreeAt v with | some s => s.leafCount | none => 0) ≤
                  Ch * logBound N * m := by
                have hs := sum_leafCount_paths_le skB
                have hle := le_trans hs (Nat.mul_le_mul_right m hhB)
                convert hle; cases skB.subtreeAt _ <;> rfl
              rw [← Nat.cast_sum]
              dsimp only [L]
              exact_mod_cast hnat
            have hsum_v := Finset.sum_le_sum hcol
            have hrw : (∑ v ∈ skB.paths.toFinset,
                ((Ch : ℝ) * L) * (Dd * ((match skB.subtreeAt v with
                  | some s => s.leafCount | none => 0 : ℕ) : ℝ) * L ^ (2 * d + 1))) =
                ((Ch : ℝ) * L * Dd * L ^ (2 * d + 1)) * (∑ v ∈ skB.paths.toFinset,
                  ((match skB.subtreeAt v with | some s => s.leafCount | none => 0 : ℕ) : ℝ)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ ↦ by ring)
            rw [hrw] at hsum_v
            calc
              _ ≤ ((Ch : ℝ) * L * Dd * L ^ (2 * d + 1)) * (((Ch : ℝ) * L) * (m : ℝ)) :=
                le_trans hsum_v (mul_le_mul_of_nonneg_left htot (by positivity))
              _ = Dnext * (m : ℝ) * L ^ (2 * (d + 1) + 1) := by simp only [Dnext]; ring
        -- Step 2: Tight bound `Cnext * N * (L * LL) ^ (d + 1)` via geometric-decay split at `i*`!
        have htight : (RangeTree.numLinks (RangeTree.layer skR assocR)
            (RangeTree.layer skB assocB) : ℝ) ≤
            Cnext * (N : ℝ) * (L * LL) ^ (d + 1) := by
          -- Threshold `iStar = Kc * (d + 1) * (Nat.log 2 (logBound N) + 1) ≤ Kc * (d + 1) * LL`!
          set iStar := Kc * (d + 1) * (Nat.log 2 (logBound N) + 1)
          have hiStar_le : (iStar : ℝ) ≤ ((Kc * (d + 1) : ℕ) : ℝ) * LL := by
            have : iStar ≤ Kc * (d + 1) * logLogBound N :=
              Nat.mul_le_mul_left _ (by rw [logLogBound_eq]; omega)
            dsimp only [LL]; exact_mod_cast this
          have hiStar_decay : (1 - α_bal) ^ iStar ≤ 1 / L ^ (d + 1) := by
            have hL_pow : L ≤ (2 : ℝ) ^ (Nat.log 2 (logBound N) + 1) := by
              dsimp only [L]
              exact_mod_cast le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) (logBound N))
            have h1 : L ^ (d + 1) ≤ (2 : ℝ) ^ ((d + 1) * (Nat.log 2 (logBound N) + 1)) := by
              rw [mul_comm, pow_mul]
              exact pow_le_pow_left₀ (by positivity) hL_pow _
            have h2 : (2 : ℝ) ^ ((d + 1) * (Nat.log 2 (logBound N) + 1)) ≤ c ^ iStar := by
              have hi : iStar = Kc * ((d + 1) * (Nat.log 2 (logBound N) + 1)) := by
                simp only [iStar]; ring
              rw [hi]
              conv_rhs => rw [pow_mul]
              exact pow_le_pow_left₀ (by norm_num) hKc _
            have h3 : L ^ (d + 1) ≤ c ^ iStar := le_trans h1 h2
            rw [le_div_iff₀ (pow_pos hL_pos _)]
            have hci : (1 - α_bal) ^ iStar * c ^ iStar = 1 := by
              rw [← mul_pow]; simp only [c, mul_one_div_cancel (ne_of_gt h1m), one_pow]
            calc
              (1 - α_bal) ^ iStar * L ^ (d + 1)
                  ≤ (1 - α_bal) ^ iStar * c ^ iStar :=
                    mul_le_mul_of_nonneg_left h3 (pow_nonneg (le_of_lt h1m) _)
              _ = 1 := hci
          -- Unified helper: given a fixed node of size `k ≤ N` and a one-sided cover `S` of
          -- smaller partner nodes (`|P_v| ≤ k`), total links from `u` to `S` is
          -- `≤ Cstar * k * L^d * LL^(d + 1)`.
          have hslice : ∀ {tO : LeafTree ℝ} (_htO : tO.IsBST) (_hbO : tO.IsBBAlpha α_bal)
              {I : Set ℝ} (_hI : IsUpwardClosed I ∨ IsDownwardClosed I)
              {k : ℕ} (_hkN : k ≤ N) (S : Finset NodePath) (fVal : NodePath → ℝ),
              (∀ v ∈ S, InCanonicalCover tO I v) →
              (∀ v ∈ S, ∃ sub, tO.subtreeAt v = some sub ∧ sub.leafCount ≤ k) →
              (∀ v ∈ S, ∀ sub, tO.subtreeAt v = some sub →
                fVal v ≤ Cd * (k : ℝ) * (L * LL) ^ d ∧
                fVal v ≤ Dd * (sub.leafCount : ℝ) * L ^ (2 * d + 1)) →
              (∑ v ∈ S, fVal v) ≤ Cstar * (k : ℝ) * L ^ d * LL ^ (d + 1) := by
            intro tO htO hbO I hI k _ S fVal hcov hsz hfv
            obtain ⟨vs, hvs_nd, hvs_mem, hvs_pw⟩ := sortByLength_strict (S := S)
              (fun a ha b hb hlen ↦
                canonicalOneSided_distinct_depths htO hI (hcov a ha) (hcov b hb) hlen)
            have hsum_eq : ∑ v ∈ S, fVal v = ∑ i : Fin vs.length, fVal (vs[i]) := by
              have hS_eq : S = vs.toFinset := by ext v; simp [hvs_mem]
              rw [hS_eq, List.sum_toFinset _ hvs_nd]
              clear hS_eq hvs_nd hvs_mem hvs_pw hcov hsz hfv
              induction vs with
              | nil => simp
              | cons x xs ih =>
                simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
                rfl
            rw [hsum_eq]
            have hgeom := canonicalCover_sizes_geometric hα0 hα1 htO hbO hI
              (fun v hv ↦ hcov v ((hvs_mem v).mp hv)) hvs_pw
              (fun v hv ↦ hsz v ((hvs_mem v).mp hv))
            let Ssmall := Finset.univ.filter (fun i : Fin vs.length ↦ i.val < iStar)
            let Slarge := Finset.univ.filter (fun i : Fin vs.length ↦ iStar ≤ i.val)
            have hpart : ∑ i : Fin vs.length, fVal (vs[i]) =
                (∑ i ∈ Ssmall, fVal (vs[i])) + (∑ i ∈ Slarge, fVal (vs[i])) := by
              rw [← Finset.sum_union]
              · congr 1; ext i
                simp only [Ssmall, Slarge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                  true_and, true_iff]
                exact lt_or_ge i.val iStar
              · rw [Finset.disjoint_left]; intro i h1 h2
                have := (Finset.mem_filter.mp h1).2
                have := (Finset.mem_filter.mp h2).2
                omega
            rw [hpart]
            have hsmall_le : (∑ i ∈ Ssmall, fVal (vs[i])) ≤
                ((Kc * (d + 1) : ℕ) : ℝ) * Cd * (k : ℝ) * L ^ d * LL ^ (d + 1) := by
              have hcard_s : Ssmall.card ≤ iStar := by
                have hinj : Set.InjOn Fin.val (Ssmall : Set (Fin vs.length)) :=
                  fun _ _ _ _ h ↦ Fin.ext h
                have himg : Ssmall.image Fin.val ⊆ Finset.range iStar := fun x hx ↦ by
                  rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
                  exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
                calc
                  Ssmall.card = (Ssmall.image Fin.val).card :=
                    (Finset.card_image_of_injOn hinj).symm
                  _ ≤ (Finset.range iStar).card := Finset.card_le_card himg
                  _ = iStar := Finset.card_range iStar
              have hterm : ∀ i ∈ Ssmall, fVal (vs[i]) ≤ Cd * (k : ℝ) * (L * LL) ^ d := by
                intro i _
                have hvS := (hvs_mem _).mp (List.getElem_mem i.isLt)
                obtain ⟨sub, hsub, _⟩ := hsz _ hvS
                exact (hfv _ hvS sub hsub).1
              calc
                ∑ i ∈ Ssmall, fVal (vs[i])
                    ≤ ∑ _i ∈ Ssmall, Cd * (k : ℝ) * (L * LL) ^ d := Finset.sum_le_sum hterm
                _ = (Ssmall.card : ℝ) * (Cd * (k : ℝ) * (L * LL) ^ d) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (iStar : ℝ) * (Cd * (k : ℝ) * (L * LL) ^ d) :=
                      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_s) (by positivity)
                _ ≤ (((Kc * (d + 1) : ℕ) : ℝ) * LL) * (Cd * (k : ℝ) * (L * LL) ^ d) :=
                      mul_le_mul_of_nonneg_right hiStar_le (by positivity)
                _ = ((Kc * (d + 1) : ℕ) : ℝ) * Cd * (k : ℝ) * L ^ d * LL ^ (d + 1) := by
                      rw [mul_pow, pow_succ]; ring
            have hlarge_le : (∑ i ∈ Slarge, fVal (vs[i])) ≤
                (Dd / α_bal ^ 2) * (k : ℝ) * L ^ d * LL ^ (d + 1) := by
              have hterm : ∀ i ∈ Slarge,
                  fVal (vs[i]) ≤
                    (Dd / α_bal) * (k : ℝ) * L ^ d * (1 - α_bal) ^ (i.val - iStar) := by
                intro i hi
                have hge : iStar ≤ i.val := (Finset.mem_filter.mp hi).2
                have hvS := (hvs_mem _).mp (List.getElem_mem i.isLt)
                obtain ⟨sub, hsub, _⟩ := hsz _ hvS
                have h1 := (hfv _ hvS sub hsub).2
                have h2 := hgeom i.val i.isLt sub hsub
                have hpow_split : (1 - α_bal) ^ i.val =
                    (1 - α_bal) ^ iStar * (1 - α_bal) ^ (i.val - iStar) := by
                  rw [← pow_add, Nat.add_sub_cancel' hge]
                have h3 : (sub.leafCount : ℝ) ≤
                    ((k : ℝ) / α_bal) * (1 / L ^ (d + 1)) * (1 - α_bal) ^ (i.val - iStar) := by
                  rw [hpow_split] at h2
                  have h4 := mul_le_mul_of_nonneg_right hiStar_decay
                    (pow_nonneg (le_of_lt h1m) (i.val - iStar))
                  have h5 := mul_le_mul_of_nonneg_left h4
                    (by positivity : (0 : ℝ) ≤ (k : ℝ) / α_bal)
                  linarith
                calc
                  fVal (vs[i]) ≤ Dd * (sub.leafCount : ℝ) * L ^ (2 * d + 1) := h1
                  _ ≤ Dd * (((k : ℝ) / α_bal) * (1 / L ^ (d + 1)) *
                        (1 - α_bal) ^ (i.val - iStar)) * L ^ (2 * d + 1) :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left h3 (le_of_lt hDd_pos)) (by positivity)
                  _ = (Dd / α_bal) * (k : ℝ) * L ^ d * (1 - α_bal) ^ (i.val - iStar) := by
                      have hLpow : L ^ (2 * d + 1) = L ^ d * L ^ (d + 1) := by
                        rw [← pow_add]; congr 1; omega
                      rw [hLpow]
                      have hne0 : L ^ (d + 1) ≠ 0 := ne_of_gt (pow_pos hL_pos _)
                      field_simp
              have hgeom_sum : ∑ i ∈ Slarge, (1 - α_bal) ^ (i.val - iStar) ≤ 1 / α_bal := by
                let g : Fin vs.length → ℕ := fun i ↦ i.val - iStar
                have hinj : Set.InjOn g (Slarge : Set (Fin vs.length)) := by
                  intro a ha b hb hab
                  have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
                  have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
                  apply Fin.ext; dsimp only [g] at hab; omega
                have hsum_im : ∑ i ∈ Slarge, (1 - α_bal) ^ (i.val - iStar) =
                    ∑ j ∈ Slarge.image g, (1 - α_bal) ^ j :=
                  (Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)).symm
                rw [hsum_im]
                have himg_sub : Slarge.image g ⊆ Finset.range vs.length := fun j hj ↦ by
                  rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
                  exact Finset.mem_range.mpr (by dsimp only [g]; have := i.isLt; omega)
                calc
                  ∑ j ∈ Slarge.image g, (1 - α_bal) ^ j
                      ≤ ∑ j ∈ Finset.range vs.length, (1 - α_bal) ^ j :=
                        Finset.sum_le_sum_of_subset_of_nonneg himg_sub
                          (fun _ _ _ ↦ pow_nonneg (le_of_lt h1m) _)
                  _ ≤ 1 / (1 - (1 - α_bal)) := sum_geom_pow_le (le_of_lt h1m) (by linarith) _
                  _ = 1 / α_bal := by ring
              have hLL1 : (1 : ℝ) ≤ LL ^ (d + 1) := one_le_pow₀ (by linarith)
              calc
                ∑ i ∈ Slarge, fVal (vs[i])
                    ≤ ∑ i ∈ Slarge,
                        (Dd / α_bal) * (k : ℝ) * L ^ d * (1 - α_bal) ^ (i.val - iStar) :=
                      Finset.sum_le_sum hterm
                _ = (Dd / α_bal) * (k : ℝ) * L ^ d * ∑ i ∈ Slarge, (1 - α_bal) ^ (i.val - iStar) :=
                      (Finset.mul_sum ..).symm
                _ ≤ (Dd / α_bal) * (k : ℝ) * L ^ d * (1 / α_bal) :=
                      mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
                _ = (Dd / α_bal ^ 2) * (k : ℝ) * L ^ d * 1 := by ring
                _ ≤ (Dd / α_bal ^ 2) * (k : ℝ) * L ^ d * LL ^ (d + 1) :=
                      mul_le_mul_of_nonneg_left hLL1 (by positivity)
            simp only [Cstar]
            linarith
          -- Split `∑ u, ∑ v` into `|P_v| ≤ |P_u|` and `|P_u| < |P_v|`!
          rw [hsum_cast]
          have hsplit : (∑ u ∈ skR.paths.toFinset, ∑ v ∈ skB.paths.toFinset,
                if AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v then
                  ((assocR u).numLinks (assocB v) : ℝ) else 0) ≤
              (∑ u ∈ skR.paths.toFinset, ∑ v ∈ skB.paths.toFinset,
                if AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v ∧
                   (assocB v).leafCount ≤ (assocR u).leafCount then
                  ((assocR u).numLinks (assocB v) : ℝ) else 0) +
              (∑ v ∈ skB.paths.toFinset, ∑ u ∈ skR.paths.toFinset,
                if AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v ∧
                   (assocR u).leafCount ≤ (assocB v).leafCount then
                  ((assocR u).numLinks (assocB v) : ℝ) else 0) := by
            rw [Finset.sum_comm (s := skB.paths.toFinset), ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum (fun u _ ↦ ?_)
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum (fun v _ ↦ ?_)
            by_cases hlnk : AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v
            · rcases le_total (assocB v).leafCount (assocR u).leafCount with hle | hle
              · simp only [hlnk, hle, and_self, ↓reduceIte]
                split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) ((assocR u).numLinks (assocB v))]
              · simp only [hlnk, hle, and_self, ↓reduceIte]
                split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) ((assocR u).numLinks (assocB v))]
            · simp [hlnk]
          have hpart1 : (∑ u ∈ skR.paths.toFinset, ∑ v ∈ skB.paths.toFinset,
                if AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v ∧
                   (assocB v).leafCount ≤ (assocR u).leafCount then
                  ((assocR u).numLinks (assocB v) : ℝ) else 0) ≤
              ((Ch : ℝ) * Cstar) * (N : ℝ) * (L * LL) ^ (d + 1) := by
            have hrow : ∀ u ∈ skR.paths.toFinset,
                (∑ v ∈ skB.paths.toFinset,
                  if AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v ∧
                     (assocB v).leafCount ≤ (assocR u).leafCount then
                    ((assocR u).numLinks (assocB v) : ℝ) else 0) ≤
                Cstar * ((match skR.subtreeAt u with | some s => s.leafCount | none => 0 : ℕ) : ℝ) *
                  L ^ d * LL ^ (d + 1) := by
              intro u hu
              obtain ⟨subU, hsubU⟩ := Option.isSome_iff_exists.mp
                ((mem_paths_iff skR u).mp (List.mem_toFinset.mp hu))
              have hu_cnt := RangeTree.isValid_assoc_leafCount hR hsubU
              have hu_le_N : subU.leafCount ≤ N :=
                le_trans (leafCount_le_of_prefix (subtreeAt_nil skR) hsubU List.nil_prefix)
                  (le_max_left n m)
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hsubU]
              apply hslice (tO := skB.map (· 0)) hB.1 (LeafTree.isBBAlpha_map _ hB.2.1)
                (I := Set.Ioi (subU.map (· 0)).maxLeaf) (Or.inl (isUpwardClosed_Ioi _)) hu_le_N
              · intro v hv
                obtain ⟨sR, _, hr', _, hcb, _⟩ := (Finset.mem_filter.mp hv).2.1
                rw [LeafTree.subtreeAt_map, hsubU] at hr'; cases hr'
                exact hcb
              · intro v hv
                obtain ⟨hvP, _, hsz'⟩ := Finset.mem_filter.mp hv
                obtain ⟨subV, hsubV⟩ := Option.isSome_iff_exists.mp
                  ((mem_paths_iff skB v).mp (List.mem_toFinset.mp hvP))
                refine ⟨subV.map (· 0), by rw [LeafTree.subtreeAt_map, hsubV]; rfl, ?_⟩
                rw [LeafTree.leafCount_map, ← RangeTree.isValid_assoc_leafCount hB hsubV, ← hu_cnt]
                exact hsz'
              · intro v hv subVm hsubVm
                obtain ⟨hvP, _, hsz'⟩ := Finset.mem_filter.mp hv
                obtain ⟨subV, hsubV⟩ := Option.isSome_iff_exists.mp
                  ((mem_paths_iff skB v).mp (List.mem_toFinset.mp hvP))
                rw [LeafTree.subtreeAt_map, hsubV, Option.map_some, Option.some.injEq] at hsubVm
                subst hsubVm
                have hih := hIH (assocR u) (assocB v)
                  (hR.2.2 u subU hsubU).1 (hB.2.2 v subV hsubV).1
                have hv_cnt := RangeTree.isValid_assoc_leafCount hB hsubV
                have hmax_eq : max (assocR u).leafCount (assocB v).leafCount = subU.leafCount := by
                  rw [max_eq_left hsz', hu_cnt]
                have hmin_eq : min (assocR u).leafCount (assocB v).leafCount = subV.leafCount := by
                  rw [min_eq_right hsz', hv_cnt]
                rw [hmax_eq, hmin_eq] at hih
                have hL' : (logBound subU.leafCount : ℝ) ≤ L := by
                  dsimp only [L]; exact_mod_cast logBound_mono hu_le_N
                have hLL' : (logLogBound subU.leafCount : ℝ) ≤ LL := by
                  dsimp only [LL]; exact_mod_cast logLogBound_mono hu_le_N
                refine ⟨le_trans hih.1 (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (by positivity)
                      (mul_le_mul hL' hLL' (by positivity) (by positivity)) _)
                    (by positivity)),
                  le_trans hih.2 ?_⟩
                rw [LeafTree.leafCount_map]
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) hL' _) (by positivity)
            have htot : (∑ u ∈ skR.paths.toFinset,
                ((match skR.subtreeAt u with | some s => s.leafCount | none => 0 : ℕ) : ℝ)) ≤
                ((Ch : ℝ) * L) * (N : ℝ) := by
              have h1 : (∑ u ∈ skR.paths.toFinset,
                  match skR.subtreeAt u with | some s => s.leafCount | none => 0) ≤
                  Ch * logBound N * N := by
                have hs := sum_leafCount_paths_le skR
                have hle := le_trans hs (Nat.mul_le_mul hhR (le_max_left n m))
                convert hle; cases skR.subtreeAt _ <;> rfl
              rw [← Nat.cast_sum]
              dsimp only [L]
              exact_mod_cast h1
            have hsum_u := Finset.sum_le_sum hrow
            have hrw : (∑ u ∈ skR.paths.toFinset,
                Cstar * ((match skR.subtreeAt u with | some s => s.leafCount | none => 0 : ℕ) : ℝ) *
                  L ^ d * LL ^ (d + 1)) =
                (Cstar * L ^ d * LL ^ (d + 1)) * (∑ u ∈ skR.paths.toFinset,
                  ((match skR.subtreeAt u with | some s => s.leafCount | none => 0 : ℕ) : ℝ)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ ↦ by ring)
            rw [hrw] at hsum_u
            calc
              _ ≤ (Cstar * L ^ d * LL ^ (d + 1)) * (((Ch : ℝ) * L) * (N : ℝ)) :=
                le_trans hsum_u (mul_le_mul_of_nonneg_left htot (by positivity))
              _ = ((Ch : ℝ) * Cstar) * (N : ℝ) * (L * LL) ^ (d + 1) := by
                rw [mul_pow, pow_succ]; ring
          have hpart2 : (∑ v ∈ skB.paths.toFinset, ∑ u ∈ skR.paths.toFinset,
                if AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v ∧
                   (assocR u).leafCount ≤ (assocB v).leafCount then
                  ((assocR u).numLinks (assocB v) : ℝ) else 0) ≤
              ((Ch : ℝ) * Cstar) * (N : ℝ) * (L * LL) ^ (d + 1) := by
            have hcol : ∀ v ∈ skB.paths.toFinset,
                (∑ u ∈ skR.paths.toFinset,
                  if AreLinked1D (skR.map (· 0)) (skB.map (· 0)) u v ∧
                     (assocR u).leafCount ≤ (assocB v).leafCount then
                    ((assocR u).numLinks (assocB v) : ℝ) else 0) ≤
                Cstar * ((match skB.subtreeAt v with | some s => s.leafCount | none => 0 : ℕ) : ℝ) *
                  L ^ d * LL ^ (d + 1) := by
              intro v hv
              obtain ⟨subV, hsubV⟩ := Option.isSome_iff_exists.mp
                ((mem_paths_iff skB v).mp (List.mem_toFinset.mp hv))
              have hv_cnt := RangeTree.isValid_assoc_leafCount hB hsubV
              have hv_le_N : subV.leafCount ≤ N :=
                le_trans (leafCount_le_of_prefix (subtreeAt_nil skB) hsubV List.nil_prefix)
                  (le_max_right n m)
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hsubV]
              apply hslice (tO := skR.map (· 0)) hR.1 (LeafTree.isBBAlpha_map _ hR.2.1)
                (I := Set.Iio (subV.map (· 0)).minLeaf) (Or.inr (isDownwardClosed_Iio _)) hv_le_N
              · intro u hu
                obtain ⟨_, sB, _, hb', _, hcr⟩ := (Finset.mem_filter.mp hu).2.1
                rw [LeafTree.subtreeAt_map, hsubV] at hb'; cases hb'
                exact hcr
              · intro u hu
                obtain ⟨huP, _, hsz'⟩ := Finset.mem_filter.mp hu
                obtain ⟨subU, hsubU⟩ := Option.isSome_iff_exists.mp
                  ((mem_paths_iff skR u).mp (List.mem_toFinset.mp huP))
                refine ⟨subU.map (· 0), by rw [LeafTree.subtreeAt_map, hsubU]; rfl, ?_⟩
                rw [LeafTree.leafCount_map, ← RangeTree.isValid_assoc_leafCount hR hsubU, ← hv_cnt]
                exact hsz'
              · intro u hu subUm hsubUm
                obtain ⟨huP, _, hsz'⟩ := Finset.mem_filter.mp hu
                obtain ⟨subU, hsubU⟩ := Option.isSome_iff_exists.mp
                  ((mem_paths_iff skR u).mp (List.mem_toFinset.mp huP))
                rw [LeafTree.subtreeAt_map, hsubU, Option.map_some, Option.some.injEq] at hsubUm
                subst hsubUm
                have hih := hIH (assocR u) (assocB v)
                  (hR.2.2 u subU hsubU).1 (hB.2.2 v subV hsubV).1
                have hu_cnt := RangeTree.isValid_assoc_leafCount hR hsubU
                have hmax_eq : max (assocR u).leafCount (assocB v).leafCount = subV.leafCount := by
                  rw [max_eq_right hsz', hv_cnt]
                have hmin_eq : min (assocR u).leafCount (assocB v).leafCount = subU.leafCount := by
                  rw [min_eq_left hsz', hu_cnt]
                rw [hmax_eq, hmin_eq] at hih
                have hL' : (logBound subV.leafCount : ℝ) ≤ L := by
                  dsimp only [L]; exact_mod_cast logBound_mono hv_le_N
                have hLL' : (logLogBound subV.leafCount : ℝ) ≤ LL := by
                  dsimp only [LL]; exact_mod_cast logLogBound_mono hv_le_N
                refine ⟨le_trans hih.1 (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (by positivity)
                      (mul_le_mul hL' hLL' (by positivity) (by positivity)) _)
                    (by positivity)),
                  le_trans hih.2 ?_⟩
                rw [LeafTree.leafCount_map]
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) hL' _) (by positivity)
            have htot : (∑ v ∈ skB.paths.toFinset,
                ((match skB.subtreeAt v with | some s => s.leafCount | none => 0 : ℕ) : ℝ)) ≤
                ((Ch : ℝ) * L) * (N : ℝ) := by
              have h1 : (∑ v ∈ skB.paths.toFinset,
                  match skB.subtreeAt v with | some s => s.leafCount | none => 0) ≤
                  Ch * logBound N * N := by
                have hs := sum_leafCount_paths_le skB
                have hle := le_trans hs (Nat.mul_le_mul hhB (le_max_right n m))
                convert hle; cases skB.subtreeAt _ <;> rfl
              rw [← Nat.cast_sum]
              dsimp only [L]
              exact_mod_cast h1
            have hsum_v := Finset.sum_le_sum hcol
            have hrw : (∑ v ∈ skB.paths.toFinset,
                Cstar * ((match skB.subtreeAt v with | some s => s.leafCount | none => 0 : ℕ) : ℝ) *
                  L ^ d * LL ^ (d + 1)) =
                (Cstar * L ^ d * LL ^ (d + 1)) * (∑ v ∈ skB.paths.toFinset,
                  ((match skB.subtreeAt v with | some s => s.leafCount | none => 0 : ℕ) : ℝ)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ ↦ by ring)
            rw [hrw] at hsum_v
            calc
              _ ≤ (Cstar * L ^ d * LL ^ (d + 1)) * (((Ch : ℝ) * L) * (N : ℝ)) :=
                le_trans hsum_v (mul_le_mul_of_nonneg_left htot (by positivity))
              _ = ((Ch : ℝ) * Cstar) * (N : ℝ) * (L * LL) ^ (d + 1) := by
                rw [mul_pow, pow_succ]; ring
          have hCnext_eq : Cnext * (N : ℝ) * (L * LL) ^ (d + 1) =
              ((Ch : ℝ) * Cstar) * (N : ℝ) * (L * LL) ^ (d + 1) +
              ((Ch : ℝ) * Cstar) * (N : ℝ) * (L * LL) ^ (d + 1) := by simp only [Cnext]; ring
          linarith
        exact ⟨htight, htriv⟩

/-- **Theorem 17 (`thm:link-count-nd`, `main.tex:1047-1053`)**:
The number of links between two `(d + 1)`-dimensional `BB[α]` range trees `T^R` and `T^B`
containing `n` and `m` (`m ≤ n`) points is `O(n (log n log log n)^d)` (i.e.,
`O(n (log n log log n)^{D - 1})` in ambient dimension `D = d + 1`). -/
theorem theorem_link_count_nd {α_bal : ℝ} (hα0 : 0 < α_bal) (hα1 : α_bal < 1) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (tR tB : RangeTree d),
      tR.IsValid α_bal → tB.IsValid α_bal → tB.leafCount ≤ tR.leafCount →
      (tR.numLinks tB : ℝ) ≤
        C * (tR.leafCount : ℝ) *
          ((logBound tR.leafCount : ℝ) * (logLogBound tR.leafCount : ℝ)) ^ d := by
  obtain ⟨C, _, hC_pos, _, hboth⟩ := theorem_link_count_nd_both hα0 hα1 d
  refine ⟨C, hC_pos, fun tR tB hR hB hmn ↦ ?_⟩
  have h1 := (hboth tR tB hR hB).1
  rwa [max_eq_left hmn] at h1

end Papers.arxiv_1706_10195

