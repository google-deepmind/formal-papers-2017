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

public import Papers.arxiv_1706_10195.KineticStructure

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intersection Detection, Closed-Interval Counterexample, and Queries (`Section 3.1–3.2`)

Formalizes kinetic tournament extrema, linking-certificate failure, intersection detection
(`lem:detect_intersecting_squares`), the closed-interval counterexample
(`main.tex:580-581, 635-656`), and Section 3.2 `D^+` square-intersection queries
(`sub:Queries`, `main.tex:689-704`) of Castermans, Speckmann, Staals, and Verbeek,
*Agglomerative Clustering of Growing Squares* (`arXiv:1706.10195`).

## Main definitions

- `Papers.«arxiv-1706.10195».minLeftX`, `maxRightX`, `linkingCertFails`
- `Papers.«arxiv-1706.10195».queryDPlusNodes`, `queryDPlusIntersects`

## Main results

- `KineticRangeTree3D.isValid_generalPosition`: any valid 3D `BB[1/4]` tree satisfies
  `GeneralPosition` on its stored point set.
- `lemma_detect_intersecting_squares` (`lem:detect_intersecting_squares`, `main.tex:616-621`):
  soundness and completeness of strict open-interval linking certificates.
- `closed_interval_linking_counterexample` (`main.tex:580-581, 635-656`): concrete 2-square
  witness refuting literal closed-interval linking when `B = R = P`.
- `query_dplus_correct_and_time` (`sub:Queries`, `main.tex:689-704`): exact correctness and
  `O(log^3 n)` worst-case query cost.
-/

public section

namespace Papers.arxiv_1706_10195

open LeafTree

/-! ### Kinetic Tournament Extrema and Linking Certificate Failure -/

/-- Minimum `x`-coordinate among bottom-left vertices `{ℓ_a(t) | a ∈ P_w}` stored at ternary node
`w ∈ T^L` (`main.tex:460-465, 519-520`). -/
noncomputable def minLeftX (TL : KineticRangeTree3D) (w : KineticNode3D) (t : ℝ) : ℝ := by
  classical
  exact if h : ((TL.nodeSubset w).map (fun p ↦ (p.bottomLeft t).1)).toFinset.Nonempty then
    ((TL.nodeSubset w).map (fun p ↦ (p.bottomLeft t).1)).toFinset.min' h
  else 0

/-- Maximum `x`-coordinate among top-right vertices `{r_b(t) | b ∈ P_z}` stored at ternary node
`z ∈ T^R` (`main.tex:465-468, 519-520`). -/
noncomputable def maxRightX (TR : KineticRangeTree3D) (z : KineticNode3D) (t : ℝ) : ℝ := by
  classical
  exact if h : ((TR.nodeSubset z).map (fun q ↦ (q.topRight t).1)).toFinset.Nonempty then
    ((TR.nodeSubset z).map (fun q ↦ (q.topRight t).1)).toFinset.max' h
  else 0

theorem minLeftX_le {TL : KineticRangeTree3D} {w : KineticNode3D} {p : GrowingSquare}
    (hp : p ∈ TL.nodeSubset w) (t : ℝ) :
    minLeftX TL w t ≤ (p.bottomLeft t).1 := by
  classical
  have hmem : (p.bottomLeft t).1 ∈ ((TL.nodeSubset w).map (fun a ↦ (a.bottomLeft t).1)).toFinset :=
    List.mem_toFinset.mpr (List.mem_map_of_mem hp)
  have hne : ((TL.nodeSubset w).map (fun a ↦ (a.bottomLeft t).1)).toFinset.Nonempty := ⟨_, hmem⟩
  simp only [minLeftX, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ hmem

theorem exists_mem_eq_minLeftX {TL : KineticRangeTree3D} {w : KineticNode3D}
    (hw : TL.IsValidNode w) (t : ℝ) :
    ∃ a ∈ TL.nodeSubset w, (a.bottomLeft t).1 = minLeftX TL w t := by
  classical
  have hneL := TL.nodeSubset_ne_nil hw
  rcases List.exists_mem_of_ne_nil _ hneL with ⟨p₀, hp₀⟩
  have hne : ((TL.nodeSubset w).map (fun a ↦ (a.bottomLeft t).1)).toFinset.Nonempty :=
    ⟨(p₀.bottomLeft t).1, List.mem_toFinset.mpr (List.mem_map_of_mem hp₀)⟩
  have hmem := Finset.min'_mem _ hne
  rcases List.mem_map.mp (List.mem_toFinset.mp hmem) with ⟨a, ha, ha_eq⟩
  exact ⟨a, ha, by simp only [minLeftX, hne, ↓reduceDIte]; exact ha_eq⟩

theorem le_maxRightX {TR : KineticRangeTree3D} {z : KineticNode3D} {q : GrowingSquare}
    (hq : q ∈ TR.nodeSubset z) (t : ℝ) :
    (q.topRight t).1 ≤ maxRightX TR z t := by
  classical
  have hmem : (q.topRight t).1 ∈ ((TR.nodeSubset z).map (fun b ↦ (b.topRight t).1)).toFinset :=
    List.mem_toFinset.mpr (List.mem_map_of_mem hq)
  have hne : ((TR.nodeSubset z).map (fun b ↦ (b.topRight t).1)).toFinset.Nonempty := ⟨_, hmem⟩
  simp only [maxRightX, hne, ↓reduceDIte]
  exact Finset.le_max' _ _ hmem

theorem exists_mem_eq_maxRightX {TR : KineticRangeTree3D} {z : KineticNode3D}
    (hz : TR.IsValidNode z) (t : ℝ) :
    ∃ b ∈ TR.nodeSubset z, (b.topRight t).1 = maxRightX TR z t := by
  classical
  have hneL := TR.nodeSubset_ne_nil hz
  rcases List.exists_mem_of_ne_nil _ hneL with ⟨q₀, hq₀⟩
  have hne : ((TR.nodeSubset z).map (fun b ↦ (b.topRight t).1)).toFinset.Nonempty :=
    ⟨(q₀.topRight t).1, List.mem_toFinset.mpr (List.mem_map_of_mem hq₀)⟩
  have hmem := Finset.max'_mem _ hne
  rcases List.mem_map.mp (List.mem_toFinset.mp hmem) with ⟨b, hb, hb_eq⟩
  exact ⟨b, hb, by simp only [maxRightX, hne, ↓reduceDIte]; exact hb_eq⟩

/-- Linking certificate failure predicate at time `t`: the leftmost bottom-left corner in `P_w`
reaches or crosses the rightmost top-right corner in `P_z` (`main.tex:519-520, 657-661`). -/
@[expose] def linkingCertFails (TL TR : KineticRangeTree3D) (w z : KineticNode3D) (t : ℝ) : Prop :=
  minLeftX TL w t ≤ maxRightX TR z t

/-! ### Intersection Detection (`lem:detect_intersecting_squares`) -/

/-- In any leaf tree whose `key`-projection is a BST, `key` is injective on `t.toList`. -/
private theorem inj_of_map_isBST {t : LeafTree GrowingSquare} {key : GrowingSquare → ℝ}
    (ht : (t.map key).IsBST) {a b : GrowingSquare}
    (ha : a ∈ t.toList) (hb : b ∈ t.toList) (heq : key a = key b) : a = b := by
  induction t with
  | leaf x =>
    simp only [toList_leaf, List.mem_singleton] at ha hb
    exact ha.trans hb.symm
  | node l r ihl ihr =>
    rw [LeafTree.map_node, isBST_node_iff] at ht
    rw [toList_node] at ha hb
    rcases List.mem_append.mp ha with haL | haR <;>
    rcases List.mem_append.mp hb with hbL | hbR
    · exact ihl ht.1 haL hbL
    · have h1 := isBST_le_maxLeaf ht.1
        (by rw [LeafTree.toList_map]; exact List.mem_map_of_mem haL)
      have h2 := isBST_minLeaf_le ht.2.1
        (by rw [LeafTree.toList_map]; exact List.mem_map_of_mem hbR)
      linarith [ht.2.2]
    · have h1 := isBST_le_maxLeaf ht.1
        (by rw [LeafTree.toList_map]; exact List.mem_map_of_mem hbL)
      have h2 := isBST_minLeaf_le ht.2.1
        (by rw [LeafTree.toList_map]; exact List.mem_map_of_mem haR)
      linarith [ht.2.2]
    · exact ihr ht.2.1 haR hbR

/-- Any valid 3D `BB[1/4]` tree automatically satisfies `GeneralPosition` on its point set. -/
theorem KineticRangeTree3D.isValid_generalPosition {T : KineticRangeTree3D} (hT : T.IsValid)
    {P : Finset GrowingSquare} (hP : T.primary.toList.Perm P.toList) :
    GeneralPosition P := by
  intro p hp q hq hne
  have hp' : p ∈ T.primary.toList := hP.mem_iff.mpr (Finset.mem_toList.mpr hp)
  have hq' : q ∈ T.primary.toList := hP.mem_iff.mpr (Finset.mem_toList.mpr hq)
  have hsec := hT.2.2.1 [] T.primary (subtreeAt_nil T.primary)
  have hter := hT.2.2.2 [] T.primary (subtreeAt_nil T.primary) [] (T.secondary [])
    (subtreeAt_nil (T.secondary []))
  have hpS : p ∈ (T.secondary []).toList := hsec.2.2.mem_iff.mpr hp'
  have hqS : q ∈ (T.secondary []).toList := hsec.2.2.mem_iff.mpr hq'
  have hpT : p ∈ (T.ternary [] []).toList := hter.2.2.mem_iff.mpr hpS
  have hqT : q ∈ (T.ternary [] []).toList := hter.2.2.mem_iff.mpr hqS
  exact ⟨fun hx ↦ hne (inj_of_map_isBST hT.1 hp' hq' hx),
    fun hy ↦ hne (inj_of_map_isBST hsec.1 hpS hqS hy),
    fun hg ↦ hne (inj_of_map_isBST hter.1 hpT hqT hg)⟩

private theorem mem_of_map_mem_subtree {t sub : LeafTree GrowingSquare} {key : GrowingSquare → ℝ}
    {u : NodePath} (ht : (t.map key).IsBST) (hsub : t.subtreeAt u = some sub)
    {p : GrowingSquare} (hpT : p ∈ t.toList) (hpS : key p ∈ (sub.map key).toList) :
    p ∈ sub.toList := by
  rw [LeafTree.toList_map] at hpS
  rcases List.mem_map.mp hpS with ⟨a, ha, hka⟩
  have haT : a ∈ t.toList := mem_toList_of_subtreeAt hsub ha
  have heq : a = p := inj_of_map_isBST ht haT hpT hka
  rwa [← heq]

/-- **Lemma 6 (`lem:detect_intersecting_squares`, `main.tex:616-621`, open-interval repair)**:
For valid 3D `BB[1/4]` range trees `TL`, `TR` storing a finite set `P`:
1. **Soundness**: whenever all squares in `P` are pairwise disjoint at time `t ≥ 0`, no strict
   linking certificate fails at time `t`.
2. **Completeness**: if `□_p` and `□_q` with `p ∈ D^+(q)` are the first pair of squares in `P` to
   intersect at time `t* ≥ 0`, then there exists a strictly linked pair `(w, z)` whose linking
   certificate stays valid on `[0, t*)` and fails at exact time `t*`. -/
theorem lemma_detect_intersecting_squares {P : Finset GrowingSquare}
    {TL TR : KineticRangeTree3D} (hTL : TL.IsValid) (hTR : TR.IsValid)
    (hPL : TL.primary.toList.Perm P.toList) (hPR : TR.primary.toList.Perm P.toList) :
    (∀ t, 0 ≤ t → PairwiseDisjointAt P t →
      ∀ w z, HasLinkingCert TL TR w z → ¬ linkingCertFails TL TR w z t) ∧
    (∀ {p q : GrowingSquare} {tStar : ℝ}, 0 ≤ tStar →
      q ∈ P → p ∈ dominatingPlus P q → p.squaresIntersect q tStar →
      (∀ t, 0 ≤ t → t < tStar → PairwiseDisjointAt P t) →
      ∃ w z, HasLinkingCert TL TR w z ∧ linkingCertFails TL TR w z tStar ∧
        ∀ t, 0 ≤ t → t < tStar → ¬ linkingCertFails TL TR w z t) := by
  have hsound : ∀ t, 0 ≤ t → PairwiseDisjointAt P t →
      ∀ w z, HasLinkingCert TL TR w z → ¬ linkingCertFails TL TR w z t := by
    intro t ht hdisj w z hlnk hfail
    obtain ⟨hw, hz⟩ := hasLinkingCert_isValidNode hlnk
    obtain ⟨a, haW, ha_eq⟩ := exists_mem_eq_minLeftX hw t
    obtain ⟨b, hbZ, hb_eq⟩ := exists_mem_eq_maxRightX hz t
    have haP : a ∈ P :=
      Finset.mem_toList.mp (hPL.mem_iff.mp (TL.nodeSubset_subset_primary hTL hw haW))
    have hbP : b ∈ P :=
      Finset.mem_toList.mp (hPR.mem_iff.mp (TR.nodeSubset_subset_primary hTR hz hbZ))
    obtain ⟨h1, h2, h3⟩ := (hasLinkingCert_iff_areLinked1D TL TR w z).mp hlnk
    obtain ⟨rU, sU, hrU, hsU, h1L, _⟩ := h1
    obtain ⟨rV, sV, hrV, hsV, h2L, _⟩ := h2
    obtain ⟨rK, sK, hrK, hsK, h3L, _⟩ := h3
    rw [LeafTree.subtreeAt_map, Option.map_eq_some_iff] at hrU hsU hrV hsV hrK hsK
    rcases hrU with ⟨rU', hrU', rfl⟩; rcases hsU with ⟨sU', hsU', rfl⟩
    rcases hrV with ⟨rV', hrV', rfl⟩; rcases hsV with ⟨sV', hsV', rfl⟩
    rcases hrK with ⟨rK', hrK', rfl⟩; rcases hsK with ⟨sK', hsK', rfl⟩
    simp only [KineticRangeTree3D.nodeSubset_eq, hsK'] at haW
    simp only [KineticRangeTree3D.nodeSubset_eq, hrK'] at hbZ
    have haV : a ∈ sV'.toList :=
      (hTL.2.2.2 w.1 sU' hsU' w.2.1 sV' hsV').2.2.mem_iff.mp (mem_toList_of_subtreeAt hsK' haW)
    have haU : a ∈ sU'.toList :=
      (hTL.2.2.1 w.1 sU' hsU').2.2.mem_iff.mp (mem_toList_of_subtreeAt hsV' haV)
    have hbV : b ∈ rV'.toList :=
      (hTR.2.2.2 z.1 rU' hrU' z.2.1 rV' hrV').2.2.mem_iff.mp (mem_toList_of_subtreeAt hrK' hbZ)
    have hbU : b ∈ rU'.toList :=
      (hTR.2.2.1 z.1 rU' hrU').2.2.mem_iff.mp (mem_toList_of_subtreeAt hrV' hbV)
    have hbx_le : b.x ≤ (rU'.map (·.x)).maxLeaf :=
      isBST_le_maxLeaf (isBST_subtreeAt hTR.1 (by rw [LeafTree.subtreeAt_map, hrU']; rfl))
        (by rw [LeafTree.toList_map]; exact List.mem_map_of_mem hbU)
    have hax_gt : (rU'.map (·.x)).maxLeaf < a.x := by
      obtain ⟨s, hs, hsub⟩ := h1L.1
      rw [LeafTree.subtreeAt_map, hsU', Option.map_some, Option.some.injEq] at hs
      subst hs
      exact hsub a.x (by rw [LeafTree.toList_map]; exact List.mem_map_of_mem haU)
    have hby_le : b.y ≤ (rV'.map (·.y)).maxLeaf :=
      isBST_le_maxLeaf
        (isBST_subtreeAt (hTR.2.2.1 z.1 rU' hrU').1 (by rw [LeafTree.subtreeAt_map, hrV']; rfl))
        (by rw [LeafTree.toList_map]; exact List.mem_map_of_mem hbV)
    have hay_gt : (rV'.map (·.y)).maxLeaf < a.y := by
      obtain ⟨s, hs, hsub⟩ := h2L.1
      rw [LeafTree.subtreeAt_map, hsV', Option.map_some, Option.some.injEq] at hs
      subst hs
      exact hsub a.y (by rw [LeafTree.toList_map]; exact List.mem_map_of_mem haV)
    have hbg_le : b.gammaCoord ≤ (rK'.map (·.gammaCoord)).maxLeaf :=
      isBST_le_maxLeaf
        (isBST_subtreeAt (hTR.2.2.2 z.1 rU' hrU' z.2.1 rV' hrV').1
          (by rw [LeafTree.subtreeAt_map, hrK']; rfl))
        (by rw [LeafTree.toList_map]; exact List.mem_map_of_mem hbZ)
    have hag_gt : (rK'.map (·.gammaCoord)).maxLeaf < a.gammaCoord := by
      obtain ⟨s, hs, hsub⟩ := h3L.1
      rw [LeafTree.subtreeAt_map, hsK', Option.map_some, Option.some.injEq] at hs
      subst hs
      exact hsub a.gammaCoord (by rw [LeafTree.toList_map]; exact List.mem_map_of_mem haW)
    have hne_ab : a ≠ b := fun h ↦ by subst h; linarith
    have ha_dp : a ∈ dominatingPlus P b := by
      rw [mem_dominatingPlus_iff, mem_dominatingSet_iff]
      exact ⟨⟨haP, hne_ab, le_of_lt (lt_of_le_of_lt hbx_le hax_gt),
        le_of_lt (lt_of_le_of_lt hby_le hay_gt)⟩, lt_of_le_of_lt hbg_le hag_gt⟩
    have hx_le : (a.bottomLeft t).1 ≤ (b.topRight t).1 := by
      rw [ha_eq, hb_eq]; exact hfail
    have hinter : b.squaresIntersect a t :=
      (squaresIntersect_iff_bottomLeft_x_le_of_mem_dominatingPlus ha_dp ht).mpr hx_le
    exact hdisj b hbP a haP hne_ab.symm hinter
  refine ⟨hsound, fun {p q tStar} htStar hqP hpDP hinter hbefore ↦ ?_⟩
  obtain ⟨hpD, hgam⟩ := mem_dominatingPlus_iff.mp hpDP
  obtain ⟨hpP, hne_pq, hdom⟩ := mem_dominatingSet_iff.mp hpD
  have hgp := TL.isValid_generalPosition hTL hPL p hpP q hqP hne_pq
  have hqx : q.x < p.x := lt_of_le_of_ne hdom.1 hgp.1.symm
  have hqy : q.y < p.y := lt_of_le_of_ne hdom.2 hgp.2.1.symm
  -- Apply `lemma_matching_pairs_open` on primary (`x`), secondary (`y`), and ternary (`γ`) layers.
  have hp_prim : p ∈ TL.primary.toList := hPL.mem_iff.mpr (Finset.mem_toList.mpr hpP)
  have hq_prim : q ∈ TR.primary.toList := hPR.mem_iff.mpr (Finset.mem_toList.mpr hqP)
  obtain ⟨u, u', sU_m, rU_m, hu_m, hu'_m, hpU_m, hqU_m, _, _, _, h1L, h1R⟩ :=
    lemma_matching_pairs_open hTL.1 hTR.1
      (by rw [LeafTree.toList_map]; exact List.mem_map_of_mem hp_prim)
      (by rw [LeafTree.toList_map]; exact List.mem_map_of_mem hq_prim) hqx
  rw [LeafTree.subtreeAt_map, Option.map_eq_some_iff] at hu_m hu'_m
  rcases hu_m with ⟨sU, hsU, rfl⟩; rcases hu'_m with ⟨rU, hrU, rfl⟩
  have hpU : p ∈ sU.toList := mem_of_map_mem_subtree hTL.1 hsU hp_prim hpU_m
  have hqU : q ∈ rU.toList := mem_of_map_mem_subtree hTR.1 hrU hq_prim hqU_m
  have hsecL := hTL.2.2.1 u sU hsU
  have hsecR := hTR.2.2.1 u' rU hrU
  have hp_sec : p ∈ (TL.secondary u).toList := hsecL.2.2.mem_iff.mpr hpU
  have hq_sec : q ∈ (TR.secondary u').toList := hsecR.2.2.mem_iff.mpr hqU
  obtain ⟨v, v', sV_m, rV_m, hv_m, hv'_m, hpV_m, hqV_m, _, _, _, h2L, h2R⟩ :=
    lemma_matching_pairs_open hsecL.1 hsecR.1
      (by rw [LeafTree.toList_map]; exact List.mem_map_of_mem hp_sec)
      (by rw [LeafTree.toList_map]; exact List.mem_map_of_mem hq_sec) hqy
  rw [LeafTree.subtreeAt_map, Option.map_eq_some_iff] at hv_m hv'_m
  rcases hv_m with ⟨sV, hsV, rfl⟩; rcases hv'_m with ⟨rV, hrV, rfl⟩
  have hpV : p ∈ sV.toList := mem_of_map_mem_subtree hsecL.1 hsV hp_sec hpV_m
  have hqV : q ∈ rV.toList := mem_of_map_mem_subtree hsecR.1 hrV hq_sec hqV_m
  have hterL := hTL.2.2.2 u sU hsU v sV hsV
  have hterR := hTR.2.2.2 u' rU hrU v' rV hrV
  have hp_ter : p ∈ (TL.ternary u v).toList := hterL.2.2.mem_iff.mpr hpV
  have hq_ter : q ∈ (TR.ternary u' v').toList := hterR.2.2.mem_iff.mpr hqV
  obtain ⟨k, k', sK_m, rK_m, hk_m, hk'_m, hpK_m, hqK_m, _, _, _, h3L, h3R⟩ :=
    lemma_matching_pairs_open hterL.1 hterR.1
      (by rw [LeafTree.toList_map]; exact List.mem_map_of_mem hp_ter)
      (by rw [LeafTree.toList_map]; exact List.mem_map_of_mem hq_ter) hgam
  rw [LeafTree.subtreeAt_map, Option.map_eq_some_iff] at hk_m hk'_m
  rcases hk_m with ⟨sK, hsK, rfl⟩; rcases hk'_m with ⟨rK, hrK, rfl⟩
  have hpK : p ∈ sK.toList := mem_of_map_mem_subtree hterL.1 hsK hp_ter hpK_m
  have hqK : q ∈ rK.toList := mem_of_map_mem_subtree hterR.1 hrK hq_ter hqK_m
  have hlnk : HasLinkingCert TL TR (u, v, k) (u', v', k') := by
    rw [hasLinkingCert_iff_areLinked1D]
    exact ⟨⟨rU.map (·.x), sU.map (·.x), by rw [LeafTree.subtreeAt_map, hrU]; rfl,
        by rw [LeafTree.subtreeAt_map, hsU]; rfl, h1L, h1R⟩,
      ⟨rV.map (·.y), sV.map (·.y), by rw [LeafTree.subtreeAt_map, hrV]; rfl,
        by rw [LeafTree.subtreeAt_map, hsV]; rfl, h2L, h2R⟩,
      ⟨rK.map (·.gammaCoord), sK.map (·.gammaCoord), by rw [LeafTree.subtreeAt_map, hrK]; rfl,
        by rw [LeafTree.subtreeAt_map, hsK]; rfl, h3L, h3R⟩⟩
  refine ⟨(u, v, k), (u', v', k'), hlnk, ?_, fun t ht hlt ↦ hsound t ht (hbefore t ht hlt) _ _ hlnk⟩
  have hpx_le : (p.bottomLeft tStar).1 ≤ (q.topRight tStar).1 :=
    (squaresIntersect_iff_bottomLeft_x_le_of_mem_dominatingPlus hpDP htStar).mp
      (GrowingSquare.squaresIntersect_symm.mp hinter)
  have hmin_le : minLeftX TL (u, v, k) tStar ≤ (p.bottomLeft tStar).1 :=
    minLeftX_le (by simp only [KineticRangeTree3D.nodeSubset_eq, hsK]; exact hpK) tStar
  have hle_max : (q.topRight tStar).1 ≤ maxRightX TR (u', v', k') tStar :=
    le_maxRightX (by simp only [KineticRangeTree3D.nodeSubset_eq, hrK]; exact hqK) tStar
  exact le_trans hmin_le (le_trans hpx_le hle_max)

/-! ### Counterexample for Closed-Interval Linking (`main.tex:580-581, 635-656`) -/

/-- **Closed-Interval Linking Counterexample Witness (`main.tex:580-581, 635-656`)**:
On the concrete 2-square configuration `P = {q, p}` with `q = (0, 0, w = 1)` and
`p = (3, 1, w = 1)` (satisfying general position, disjointness at `t = 0`, `p ∈ D^+(q)`, and
first intersection time `t* = 3 > 0`), and the valid `BB[1/4]` 3D range tree `T` on `{q, p}`:
1. Under the literal closed-interval canonical covers `[x', ∞)` and `(-∞, x]` of
   `lem:matching_pairs` (`main.tex:580-581`), **every** closed-interval linked pair `(w, z)`
   already fails spuriously at `t = 0 < 3` (because `P_w ∩ P_z ≠ ∅`), so **no** closed-interval
   linking certificate detects the intersection at exact time `t* = 3`.
2. Under the repaired strict open-interval linking certificates (`HasLinkingCert`), there exists a
   strictly linked pair staying valid on `[0, 3)` and failing at exact time `t* = 3`. -/
theorem closed_interval_linking_counterexample :
    ∃ (q p : GrowingSquare) (P : Finset GrowingSquare) (T : KineticRangeTree3D),
      (∀ x, x ∈ P ↔ x = q ∨ x = p) ∧ GeneralPosition P ∧ PairwiseDisjointAt P 0 ∧
      p ∈ dominatingPlus P q ∧ p.firstIntersectTime q = 3 ∧
      T.IsValid ∧ T.primary.toList.Perm P.toList ∧
      (∃ w z, HasClosedLinkingCert T T w z) ∧
      (∀ w z, HasClosedLinkingCert T T w z → linkingCertFails T T w z 0) ∧
      (¬ ∃ w z, HasClosedLinkingCert T T w z ∧
        (∀ t, 0 ≤ t → t < 3 → ¬ linkingCertFails T T w z t) ∧
        linkingCertFails T T w z 3) ∧
      (∃ w z, HasLinkingCert T T w z ∧
        (∀ t, 0 ≤ t → t < 3 → ¬ linkingCertFails T T w z t) ∧
        linkingCertFails T T w z 3) := by
  classical
  let q : GrowingSquare := ⟨0, 0, 1, by norm_num⟩
  let p : GrowingSquare := ⟨3, 1, 1, by norm_num⟩
  have hqp_ne : q ≠ p := by intro h; have := congrArg GrowingSquare.x h; norm_num [q, p] at this
  have hpq_ne : p ≠ q := hqp_ne.symm
  let P : Finset GrowingSquare := {q, p}
  let t2 : LeafTree GrowingSquare := node (leaf q) (leaf p)
  let sec : NodePath → LeafTree GrowingSquare
    | [] => t2
    | [false] => leaf q
    | [true] => leaf p
    | _ => leaf q
  let ter : NodePath → NodePath → LeafTree GrowingSquare
    | [], [] => t2
    | [], [false] => leaf q
    | [], [true] => leaf p
    | [false], [] => leaf q
    | [true], [] => leaf p
    | _, _ => leaf q
  let T : KineticRangeTree3D := ⟨t2, sec, ter⟩
  have hP_mem : ∀ x, x ∈ P ↔ x = q ∨ x = p := fun x ↦ by simp [P]
  have hgp : GeneralPosition P := by
    intro a ha b hb hne
    rw [hP_mem] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hne
    · exact ⟨by norm_num [q, p], by norm_num [q, p],
        by simp only [GrowingSquare.gammaCoord_eq]; norm_num [q, p]⟩
    · exact ⟨by norm_num [q, p], by norm_num [q, p],
        by simp only [GrowingSquare.gammaCoord_eq]; norm_num [q, p]⟩
    · exact absurd rfl hne
  have hdisj0 : PairwiseDisjointAt P 0 := by
    intro a ha b hb hne
    exact GrowingSquare.not_squaresIntersect_zero_of_center_ne (Or.inl (hgp a ha b hb hne).1)
  have hpDP : p ∈ dominatingPlus P q := by
    rw [mem_dominatingPlus_iff, mem_dominatingSet_iff]
    exact ⟨⟨(hP_mem p).mpr (Or.inr rfl), hpq_ne, by norm_num [q, p], by norm_num [q, p]⟩,
      by simp only [GrowingSquare.gammaCoord_eq]; norm_num [q, p]⟩
  have hft : p.firstIntersectTime q = 3 := by
    rw [GrowingSquare.firstIntersectTime_eq]
    norm_num [q, p]
  have ht2_bst_x : (t2.map (·.x)).IsBST := by
    simp only [t2, LeafTree.map_node, LeafTree.map_leaf, isBST_node_iff, isBST_leaf, maxLeaf_leaf,
      minLeaf_leaf, true_and]
    norm_num [q, p]
  have ht2_bst_y : (t2.map (·.y)).IsBST := by
    simp only [t2, LeafTree.map_node, LeafTree.map_leaf, isBST_node_iff, isBST_leaf, maxLeaf_leaf,
      minLeaf_leaf, true_and]
    norm_num [q, p]
  have ht2_bst_g : (t2.map (·.gammaCoord)).IsBST := by
    simp only [t2, LeafTree.map_node, LeafTree.map_leaf, isBST_node_iff, isBST_leaf, maxLeaf_leaf,
      minLeaf_leaf, true_and, GrowingSquare.gammaCoord_eq]
    norm_num [q, p]
  have ht2_bb : t2.IsBBQuarter := by
    simp only [t2, isBBQuarter_node_iff, isBBQuarter_leaf, leafCount_leaf, true_and]; omega
  have hT_valid : T.IsValid := by
    refine ⟨ht2_bst_x, ht2_bb, ?_, ?_⟩
    · intro u subU hsubU
      rcases u with _ | ⟨d, rest⟩
      · simp only [T, subtreeAt_nil, Option.some.injEq] at hsubU; subst hsubU
        exact ⟨ht2_bst_y, ht2_bb, List.Perm.refl _⟩
      · cases d <;> cases rest with
        | nil =>
          simp only [T, t2, subtreeAt_node_false, subtreeAt_node_true, subtreeAt_nil,
            Option.some.injEq] at hsubU
          subst hsubU
          exact ⟨by simp [T, sec, LeafTree.map_leaf], by simp [T, sec], List.Perm.refl _⟩
        | cons _ _ => simp [T, t2] at hsubU
    · intro u subU hsubU v subV hsubV
      rcases u with _ | ⟨d, rest⟩
      · simp only [T, subtreeAt_nil, Option.some.injEq] at hsubU; subst hsubU
        rcases v with _ | ⟨d2, rest2⟩
        · simp only [T, sec, subtreeAt_nil, Option.some.injEq] at hsubV; subst hsubV
          exact ⟨ht2_bst_g, ht2_bb, List.Perm.refl _⟩
        · cases d2 <;> cases rest2 with
          | nil =>
            simp only [T, sec, t2, subtreeAt_node_false, subtreeAt_node_true, subtreeAt_nil,
              Option.some.injEq] at hsubV
            subst hsubV
            exact ⟨by simp [T, ter, LeafTree.map_leaf], by simp [T, ter], List.Perm.refl _⟩
          | cons _ _ => simp [T, sec, t2] at hsubV
      · cases d <;> cases rest with
        | nil =>
          simp only [T, t2, subtreeAt_node_false, subtreeAt_node_true, subtreeAt_nil,
            Option.some.injEq] at hsubU
          subst hsubU
          cases v with
          | nil =>
            simp only [T, sec, subtreeAt_nil, Option.some.injEq] at hsubV; subst hsubV
            exact ⟨by simp [T, ter, LeafTree.map_leaf], by simp [T, ter], List.Perm.refl _⟩
          | cons _ _ => simp [T, sec] at hsubV
        | cons _ _ => simp [T, t2] at hsubU
  have hT_perm : T.primary.toList.Perm P.toList := by
    have hnd : ([q, p] : List GrowingSquare).Nodup := by simp [hqp_ne]
    rw [show T.primary.toList = [q, p] by simp [T, t2]]
    refine (List.perm_ext_iff_of_nodup hnd P.nodup_toList).mpr (fun a ↦ ?_)
    simp [P]
  -- Helper 1: exact canonical-cover characterization on a 2-leaf BST `node (leaf a) (leaf b)`.
  have hcov_root_Ici : ∀ (a b c : ℝ), a < b →
      (InCanonicalCover (node (leaf a) (leaf b)) (Set.Ici c) [] ↔ c ≤ a) := by
    intro a b c hab
    constructor
    · rintro ⟨⟨s, hs, hsub⟩, _⟩
      simp only [subtreeAt_nil, Option.some.injEq] at hs; subst hs
      exact hsub a (by simp)
    · intro hca
      refine ⟨⟨node (leaf a) (leaf b), subtreeAt_nil _, fun x hx ↦ ?_⟩, fun p hp ↦ ?_⟩
      · simp only [toList_node, toList_leaf, List.mem_append, List.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact show c ≤ _ by linarith
      · rw [parentPath?_nil] at hp; cases hp
  have hcov_false_Iic : ∀ (a b c : ℝ), a < b →
      (InCanonicalCover (node (leaf a) (leaf b)) (Set.Iic c) [false] ↔ a ≤ c ∧ c < b) := by
    intro a b c hab
    constructor
    · rintro ⟨⟨s, hs, hsub⟩, hnot⟩
      simp only [subtreeAt_node_false, subtreeAt_nil, Option.some.injEq] at hs; subst hs
      refine ⟨hsub a (by simp), ?_⟩
      by_contra hge
      push Not at hge
      apply hnot [] (by simpa using parentPath?_append_singleton (p := []) (d := false))
      refine ⟨node (leaf a) (leaf b), subtreeAt_nil _, fun x hx ↦ ?_⟩
      simp only [toList_node, toList_leaf, List.mem_append, List.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact show _ ≤ c by linarith
    · rintro ⟨hac, hcb⟩
      refine ⟨⟨leaf a, by simp, fun x hx ↦ ?_⟩, fun p hp ⟨sp, hsp, hsub⟩ ↦ ?_⟩
      · simp only [toList_leaf, List.mem_singleton] at hx; subst hx; exact hac
      · have hpnil : p = [] := by
          have := parentPath?_append_singleton (p := []) (d := false)
          simp only [List.nil_append] at this
          rw [this, Option.some.injEq] at hp; exact hp.symm
        subst hpnil
        simp only [subtreeAt_nil, Option.some.injEq] at hsp; subst hsp
        have hb : b ≤ c := hsub b (by simp)
        linarith
  have hcov_leaf_any : ∀ (a : ℝ) (I : Set ℝ) (u : NodePath),
      InCanonicalCover (leaf a) I u ↔ u = [] ∧ a ∈ I := by
    intro a I u
    cases u with
    | nil =>
      constructor
      · rintro ⟨⟨s, hs, hsub⟩, _⟩
        simp only [subtreeAt_nil, Option.some.injEq] at hs; subst hs
        exact ⟨rfl, hsub a (by simp)⟩
      · rintro ⟨_, haI⟩
        refine ⟨⟨leaf a, subtreeAt_nil _, fun x hx ↦ ?_⟩, fun p hp ↦ ?_⟩
        · simp only [toList_leaf, List.mem_singleton] at hx; subst hx; exact haI
        · rw [parentPath?_nil] at hp; cases hp
    | cons d rest =>
      constructor
      · rintro ⟨⟨_, hs, _⟩, _⟩; simp at hs
      · rintro ⟨h, _⟩; cases h
  -- Helper 2: any closed-linked 1D pair on `node (leaf a) (leaf b)` with `a < b` is
  -- `([], [false])` or `([true], [])`.
  have hclosed1d_overlap : ∀ (u u' : NodePath) (a b : ℝ), a < b →
      ∀ (subU subU' : LeafTree ℝ),
        (node (leaf a) (leaf b)).subtreeAt u = some subU →
        (node (leaf a) (leaf b)).subtreeAt u' = some subU' →
        InCanonicalCover (node (leaf a) (leaf b)) (Set.Ici subU'.maxLeaf) u →
        InCanonicalCover (node (leaf a) (leaf b)) (Set.Iic subU.minLeaf) u' →
        (u = [] ∧ u' = [false]) ∨ (u = [true] ∧ u' = []) := by
    intro u u' a b hab subU subU' hu hu' ⟨⟨_, hu1, hsubU⟩, hnotU⟩ ⟨⟨_, hu1', hsubU'⟩, hnotU'⟩
    rw [hu, Option.some.injEq] at hu1; subst hu1
    rw [hu', Option.some.injEq] at hu1'; subst hu1'
    have hpar_f : parentPath? [false] = some [] := by
      simpa using parentPath?_append_singleton (p := []) (d := false)
    have hpar_t : parentPath? [true] = some [] := by
      simpa using parentPath?_append_singleton (p := []) (d := true)
    rcases u with _ | ⟨d1, r1⟩ <;> rcases u' with _ | ⟨d2, r2⟩
    · simp only [subtreeAt_nil, Option.some.injEq] at hu hu'; subst hu; subst hu'
      have hba := hsubU a (by simp)
      simp only [Set.mem_Ici, maxLeaf_node, maxLeaf_leaf] at hba
      linarith
    · cases r2 with
      | cons _ _ => cases d2 <;> simp at hu'
      | nil =>
        cases d2 with
        | false => exact Or.inl ⟨rfl, rfl⟩
        | true =>
          simp only [subtreeAt_nil, subtreeAt_node_true, Option.some.injEq] at hu hu'
          subst hu; subst hu'
          have hba := hsubU a (by simp)
          simp only [Set.mem_Ici, maxLeaf_leaf] at hba
          linarith
    · cases r1 with
      | cons _ _ => cases d1 <;> simp at hu
      | nil =>
        cases d1 with
        | false =>
          simp only [subtreeAt_node_false, subtreeAt_nil, Option.some.injEq] at hu hu'
          subst hu; subst hu'
          have hba := hsubU a (by simp)
          simp only [Set.mem_Ici, maxLeaf_node, maxLeaf_leaf] at hba
          linarith
        | true => exact Or.inr ⟨rfl, rfl⟩
    · cases d1 <;> cases r1 <;> cases d2 <;> cases r2
      all_goals
        try (simp at hu; done)
        try (simp at hu'; done)
      · simp only [subtreeAt_node_false, subtreeAt_nil, Option.some.injEq] at hu hu'
        subst hu; subst hu'
        exfalso; apply hnotU [] hpar_f
        refine ⟨node (leaf a) (leaf b), subtreeAt_nil _, fun x hx ↦ ?_⟩
        simp only [toList_node, toList_leaf, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx <;>
          (rw [hx]; simp only [Set.mem_Ici, maxLeaf_leaf]; linarith)
      · simp only [subtreeAt_node_false, subtreeAt_node_true, subtreeAt_nil, Option.some.injEq]
          at hu hu'
        subst hu; subst hu'
        have hba := hsubU a (by simp)
        simp only [Set.mem_Ici, maxLeaf_leaf] at hba
        linarith
      · simp only [subtreeAt_node_true, subtreeAt_node_false, subtreeAt_nil, Option.some.injEq]
          at hu hu'
        subst hu; subst hu'
        exfalso; apply hnotU' [] hpar_f
        refine ⟨node (leaf a) (leaf b), subtreeAt_nil _, fun x hx ↦ ?_⟩
        simp only [toList_node, toList_leaf, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx <;>
          (rw [hx]; simp only [Set.mem_Iic, minLeaf_leaf]; linarith)
      · simp only [subtreeAt_node_true, subtreeAt_nil, Option.some.injEq] at hu hu'
        subst hu; subst hu'
        exfalso; apply hnotU' [] hpar_t
        refine ⟨node (leaf a) (leaf b), subtreeAt_nil _, fun x hx ↦ ?_⟩
        simp only [toList_node, toList_leaf, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx <;>
          (rw [hx]; simp only [Set.mem_Iic, minLeaf_leaf]; linarith)
  have hex_closed : ∃ w z, HasClosedLinkingCert T T w z := by
    refine ⟨([], [], []), ([false], [], []), ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · simp only [T, t2, KineticRangeTree3D.mUpper_zero, subtreeAt_node_false, subtreeAt_nil,
        LeafTree.map_node, LeafTree.map_leaf, maxLeaf_leaf]
      exact (hcov_root_Ici q.x p.x q.x (by norm_num [q, p])).mpr le_rfl
    · simp only [T, sec, t2, KineticRangeTree3D.mUpper_one, subtreeAt_nil, LeafTree.map_node,
        LeafTree.map_leaf, maxLeaf_leaf]
      exact (hcov_root_Ici q.y p.y q.y (by norm_num [q, p])).mpr le_rfl
    · simp only [T, ter, t2, KineticRangeTree3D.mUpper_two, subtreeAt_nil, LeafTree.map_node,
        LeafTree.map_leaf, maxLeaf_leaf]
      exact (hcov_root_Ici q.gammaCoord p.gammaCoord q.gammaCoord
        (by simp only [GrowingSquare.gammaCoord_eq]; norm_num [q, p])).mpr le_rfl
    · simp only [T, t2, KineticRangeTree3D.mLower_zero, subtreeAt_nil, LeafTree.map_node,
        LeafTree.map_leaf, minLeaf_node, minLeaf_leaf]
      exact (hcov_false_Iic q.x p.x q.x (by norm_num [q, p])).mpr ⟨le_rfl, by norm_num [q, p]⟩
    · simp only [T, sec, t2, KineticRangeTree3D.mLower_one, subtreeAt_nil, LeafTree.map_node,
        LeafTree.map_leaf, minLeaf_node, minLeaf_leaf]
      exact (hcov_leaf_any q.y _ []).mpr ⟨rfl, le_rfl⟩
    · simp only [T, ter, t2, KineticRangeTree3D.mLower_two, subtreeAt_nil, LeafTree.map_node,
        LeafTree.map_leaf, minLeaf_node, minLeaf_leaf]
      exact (hcov_leaf_any q.gammaCoord _ []).mpr ⟨rfl, le_rfl⟩
  have hpar_f : parentPath? [false] = some [] := by
    simpa using parentPath?_append_singleton (p := []) (d := false)
  have hpar_t : parentPath? [true] = some [] := by
    simpa using parentPath?_append_singleton (p := []) (d := true)
  have hall_fail0 : ∀ w z, HasClosedLinkingCert T T w z → linkingCertFails T T w z 0 := by
    rintro ⟨u, v, k⟩ ⟨u', v', k'⟩ ⟨⟨h1L, h2L, h3L⟩, ⟨h1R, h2R, h3R⟩⟩
    obtain ⟨sU_m, hsU_m, _⟩ := h1L.1
    obtain ⟨rU_m, hrU_m, _⟩ := h1R.1
    rw [LeafTree.subtreeAt_map, Option.map_eq_some_iff] at hsU_m hrU_m
    rcases hsU_m with ⟨sU, hsU, rfl⟩; rcases hrU_m with ⟨rU, hrU, rfl⟩
    simp only [KineticRangeTree3D.mUpper_zero, KineticRangeTree3D.mLower_zero, hsU, hrU] at h1L h1R
    have hcase := hclosed1d_overlap u u' q.x p.x (by norm_num [q, p])
      (sU.map (·.x)) (rU.map (·.x))
      (by simpa only [T, t2, LeafTree.map_node, LeafTree.map_leaf] using
        (show (T.primary.map (·.x)).subtreeAt u = some (sU.map (·.x)) by
          rw [LeafTree.subtreeAt_map, hsU]; rfl))
      (by simpa only [T, t2, LeafTree.map_node, LeafTree.map_leaf] using
        (show (T.primary.map (·.x)).subtreeAt u' = some (rU.map (·.x)) by
          rw [LeafTree.subtreeAt_map, hrU]; rfl))
      (by simpa only [T, t2, LeafTree.map_node, LeafTree.map_leaf] using h1L)
      (by simpa only [T, t2, LeafTree.map_node, LeafTree.map_leaf] using h1R)
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- `u = []`, `u' = [false]`: both subsets contain `q`.
      have hv'_nil : v' = [] := by
        obtain ⟨s, hs, _⟩ := h2R.1
        cases v' with | nil => rfl | cons _ _ => simp [T, sec] at hs
      have hk'_nil : k' = [] := by
        subst hv'_nil
        obtain ⟨s, hs, _⟩ := h3R.1
        cases k' with | nil => rfl | cons _ _ => simp [T, ter] at hs
      subst hv'_nil; subst hk'_nil
      have hv_nil : v = [] := by
        rcases h2L with ⟨⟨sV, hsV, _⟩, hnotV⟩
        cases v with
        | nil => rfl
        | cons d rest =>
          cases rest with
          | cons _ _ => cases d <;> simp [T, sec, t2] at hsV
          | nil =>
            exfalso
            have hpar : parentPath? [d] = some [] := by cases d <;> [exact hpar_f; exact hpar_t]
            apply hnotV [] hpar
            refine ⟨node (leaf q.y) (leaf p.y),
              by simp [T, sec, t2, LeafTree.map_node, LeafTree.map_leaf], fun x hx ↦ ?_⟩
            simp only [toList_node, toList_leaf, List.mem_append, List.mem_singleton] at hx
            simp only [Set.mem_Ici, T, sec, KineticRangeTree3D.mUpper_one, subtreeAt_nil,
              LeafTree.map_leaf, maxLeaf_leaf]
            rcases hx with rfl | rfl <;> norm_num [q, p]
      subst hv_nil
      have hk_nil : k = [] := by
        rcases h3L with ⟨⟨sK, hsK, _⟩, hnotK⟩
        cases k with
        | nil => rfl
        | cons d rest =>
          cases rest with
          | cons _ _ => cases d <;> simp [T, ter, t2] at hsK
          | nil =>
            exfalso
            have hpar : parentPath? [d] = some [] := by cases d <;> [exact hpar_f; exact hpar_t]
            apply hnotK [] hpar
            refine ⟨node (leaf q.gammaCoord) (leaf p.gammaCoord),
              by simp [T, ter, t2, LeafTree.map_node, LeafTree.map_leaf], fun x hx ↦ ?_⟩
            simp only [toList_node, toList_leaf, List.mem_append, List.mem_singleton] at hx
            simp only [Set.mem_Ici, T, ter, KineticRangeTree3D.mUpper_two, subtreeAt_nil,
              LeafTree.map_leaf, maxLeaf_leaf, GrowingSquare.gammaCoord_eq]
            rcases hx with rfl | rfl <;> norm_num [q, p]
      subst hk_nil
      have hmin : minLeftX T ([], [], []) 0 ≤ (q.bottomLeft 0).1 :=
        minLeftX_le (by simp [KineticRangeTree3D.nodeSubset_eq, T, ter, t2]) 0
      have hmax : (q.topRight 0).1 ≤ maxRightX T ([false], [], []) 0 :=
        le_maxRightX (by simp [KineticRangeTree3D.nodeSubset_eq, T, ter]) 0
      simp only [linkingCertFails]
      simp only [GrowingSquare.bottomLeft_zero, GrowingSquare.topRight_zero] at hmin hmax
      linarith
    · -- `u = [true]`, `u' = []`: both subsets contain `p`.
      have hv_nil : v = [] := by
        obtain ⟨s, hs, _⟩ := h2L.1
        cases v with | nil => rfl | cons _ _ => simp [T, sec] at hs
      have hk_nil : k = [] := by
        subst hv_nil
        obtain ⟨s, hs, _⟩ := h3L.1
        cases k with | nil => rfl | cons _ _ => simp [T, ter] at hs
      subst hv_nil; subst hk_nil
      have hv'_nil : v' = [] := by
        rcases h2R with ⟨⟨rV, hrV, _⟩, hnotV⟩
        cases v' with
        | nil => rfl
        | cons d rest =>
          cases rest with
          | cons _ _ => cases d <;> simp [T, sec, t2] at hrV
          | nil =>
            exfalso
            have hpar : parentPath? [d] = some [] := by cases d <;> [exact hpar_f; exact hpar_t]
            apply hnotV [] hpar
            refine ⟨node (leaf q.y) (leaf p.y),
              by simp [T, sec, t2, LeafTree.map_node, LeafTree.map_leaf], fun x hx ↦ ?_⟩
            simp only [toList_node, toList_leaf, List.mem_append, List.mem_singleton] at hx
            simp only [Set.mem_Iic, T, sec, KineticRangeTree3D.mLower_one, subtreeAt_nil,
              LeafTree.map_leaf, minLeaf_leaf]
            rcases hx with rfl | rfl <;> norm_num [q, p]
      subst hv'_nil
      have hk'_nil : k' = [] := by
        rcases h3R with ⟨⟨rK, hrK, _⟩, hnotK⟩
        cases k' with
        | nil => rfl
        | cons d rest =>
          cases rest with
          | cons _ _ => cases d <;> simp [T, ter, t2] at hrK
          | nil =>
            exfalso
            have hpar : parentPath? [d] = some [] := by cases d <;> [exact hpar_f; exact hpar_t]
            apply hnotK [] hpar
            refine ⟨node (leaf q.gammaCoord) (leaf p.gammaCoord),
              by simp [T, ter, t2, LeafTree.map_node, LeafTree.map_leaf], fun x hx ↦ ?_⟩
            simp only [toList_node, toList_leaf, List.mem_append, List.mem_singleton] at hx
            simp only [Set.mem_Iic, T, ter, KineticRangeTree3D.mLower_two, subtreeAt_nil,
              LeafTree.map_leaf, minLeaf_leaf, GrowingSquare.gammaCoord_eq]
            rcases hx with rfl | rfl <;> norm_num [q, p]
      subst hk'_nil
      have hmin : minLeftX T ([true], [], []) 0 ≤ (p.bottomLeft 0).1 :=
        minLeftX_le (by simp [KineticRangeTree3D.nodeSubset_eq, T, ter]) 0
      have hmax : (p.topRight 0).1 ≤ maxRightX T ([], [], []) 0 :=
        le_maxRightX (by simp [KineticRangeTree3D.nodeSubset_eq, T, ter, t2]) 0
      simp only [linkingCertFails]
      simp only [GrowingSquare.bottomLeft_zero, GrowingSquare.topRight_zero] at hmin hmax
      linarith
  have hno_detect : ¬ ∃ w z, HasClosedLinkingCert T T w z ∧
      (∀ t, 0 ≤ t → t < 3 → ¬ linkingCertFails T T w z t) ∧
      linkingCertFails T T w z 3 := by
    rintro ⟨w, z, hcl, hval, _⟩
    exact hval 0 le_rfl (by norm_num) (hall_fail0 w z hcl)
  have hopen_detect : ∃ w z, HasLinkingCert T T w z ∧
      (∀ t, 0 ≤ t → t < 3 → ¬ linkingCertFails T T w z t) ∧
      linkingCertFails T T w z 3 := by
    have hdet := (lemma_detect_intersecting_squares hT_valid hT_valid hT_perm hT_perm).2
      (p := p) (q := q) (tStar := 3) (by norm_num) ((hP_mem q).mpr (Or.inl rfl)) hpDP
      (by rw [← hft]; exact GrowingSquare.squaresIntersect_at_firstIntersectTime p q)
      (fun t ht hlt a ha b hb hne ↦ by
        rw [hP_mem] at ha hb
        rw [GrowingSquare.squaresIntersect_iff_firstIntersectTime_le ht]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hne
        · rw [GrowingSquare.firstIntersectTime_symm, hft]; linarith
        · rw [hft]; linarith
        · exact absurd rfl hne)
    rcases hdet with ⟨w, z, hlnk, hf3, hval⟩
    exact ⟨w, z, hlnk, hval, hf3⟩
  exact ⟨q, p, P, T, hP_mem, hgp, hdisj0, hpDP, hft, hT_valid, hT_perm, hex_closed, hall_fail0,
    hno_detect, hopen_detect⟩

/-! ### Section 3.2 Intersection Queries (`sub:Queries`, `main.tex:689-704`) -/

/-- The `O(log^3 n)` canonical-cover nodes `Q^L(q)` queried to test whether any `p ∈ D^+(q)`
intersects `□_q(t)` (`main.tex:691-699`). -/
noncomputable def queryDPlusNodes (TL : KineticRangeTree3D) (q : GrowingSquare) :
    Finset KineticNode3D :=
  canonicalCoverNodesL TL (squareKey3D q)

/-- Section 3.2 query predicate: returns true iff some `w ∈ Q^L(q)` has
`minLeftX w t ≤ (r_q t).1`. -/
def queryDPlusIntersects (TL : KineticRangeTree3D) (q : GrowingSquare) (t : ℝ) : Prop :=
  ∃ w ∈ queryDPlusNodes TL q, minLeftX TL w t ≤ (q.topRight t).1

/-- **Section 3.2 Query Correctness and `O(log^3 n)` Cost (`sub:Queries`, `main.tex:689-704`)**:
For a valid 3D `BB[1/4]` range tree `TL` storing `P`, any query square `q` in general position
relative to `P`, and any `t ≥ 0`:
1. `queryDPlusIntersects TL q t` holds iff there exists `p ∈ D^+(q)` whose square intersects
   `□_q(t)`.
2. The query inspects at most `27 * (logBound |P|)^3` nodes (worst-case `O(log^3 n)` time). -/
theorem query_dplus_correct_and_time {P : Finset GrowingSquare} {TL : KineticRangeTree3D}
    (hTL : TL.IsValid) (hPL : TL.primary.toList.Perm P.toList)
    (q : GrowingSquare)
    (hgpq : ∀ p ∈ P, p ≠ q → p.x ≠ q.x ∧ p.y ≠ q.y ∧ p.gammaCoord ≠ q.gammaCoord)
    {t : ℝ} (ht : 0 ≤ t) :
    (queryDPlusIntersects TL q t ↔ ∃ p ∈ dominatingPlus P q, q.squaresIntersect p t) ∧
    (queryDPlusNodes TL q).card ≤ 27 * (logBound P.card) ^ 3 := by
  classical
  have hcardP : TL.primary.leafCount = P.card := by
    rw [← TL.primary.toList_length, hPL.length_eq, Finset.length_toList]
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨w, hwQ, hmin_le⟩
      rcases (mem_canonicalCoverNodesL_iff TL (squareKey3D q) w).mp hwQ with ⟨hw, h1, h2, h3⟩
      obtain ⟨a, haW, ha_eq⟩ := exists_mem_eq_minLeftX hw t
      have haP : a ∈ P :=
        Finset.mem_toList.mp (hPL.mem_iff.mp (TL.nodeSubset_subset_primary hTL hw haW))
      obtain ⟨sU_m, hsU_m, hsub1⟩ := h1.1
      obtain ⟨sV_m, hsV_m, hsub2⟩ := h2.1
      obtain ⟨sK_m, hsK_m, hsub3⟩ := h3.1
      rw [LeafTree.subtreeAt_map, Option.map_eq_some_iff] at hsU_m hsV_m hsK_m
      rcases hsU_m with ⟨sU, hsU, rfl⟩
      rcases hsV_m with ⟨sV, hsV, rfl⟩
      rcases hsK_m with ⟨sK, hsK, rfl⟩
      simp only [KineticRangeTree3D.nodeSubset_eq, hsK] at haW
      have haV : a ∈ sV.toList :=
        (hTL.2.2.2 w.1 sU hsU w.2.1 sV hsV).2.2.mem_iff.mp (mem_toList_of_subtreeAt hsK haW)
      have haU : a ∈ sU.toList :=
        (hTL.2.2.1 w.1 sU hsU).2.2.mem_iff.mp (mem_toList_of_subtreeAt hsV haV)
      have hax : q.x < a.x := by
        have h := hsub1 a.x (by rw [LeafTree.toList_map]; exact List.mem_map_of_mem haU)
        simpa only [Set.mem_Ioi, squareKey3D_zero] using h
      have hay : q.y < a.y := by
        have h := hsub2 a.y (by rw [LeafTree.toList_map]; exact List.mem_map_of_mem haV)
        simpa only [Set.mem_Ioi, squareKey3D_one] using h
      have hag : q.gammaCoord < a.gammaCoord := by
        have h := hsub3 a.gammaCoord (by rw [LeafTree.toList_map]; exact List.mem_map_of_mem haW)
        simpa only [Set.mem_Ioi, squareKey3D_two] using h
      have ha_dp : a ∈ dominatingPlus P q := by
        rw [mem_dominatingPlus_iff, mem_dominatingSet_iff]
        exact ⟨⟨haP, fun h ↦ by subst h; linarith, le_of_lt hax, le_of_lt hay⟩, hag⟩
      refine ⟨a, ha_dp,
        (squaresIntersect_iff_bottomLeft_x_le_of_mem_dominatingPlus ha_dp ht).mpr ?_⟩
      rwa [ha_eq]
    · rintro ⟨p, hpDP, hinter⟩
      obtain ⟨hpD, hgam⟩ := mem_dominatingPlus_iff.mp hpDP
      obtain ⟨hpP, hne_pq, hdom⟩ := mem_dominatingSet_iff.mp hpD
      have hgp := hgpq p hpP hne_pq
      have hqx : q.x < p.x := lt_of_le_of_ne hdom.1 hgp.1.symm
      have hqy : q.y < p.y := lt_of_le_of_ne hdom.2 hgp.2.1.symm
      have hp_prim : p ∈ TL.primary.toList := hPL.mem_iff.mpr (Finset.mem_toList.mpr hpP)
      obtain ⟨u, sU_m, hu_m, hpU_m, hcov1⟩ :=
        exists_canonicalCover_of_mem (t := TL.primary.map (·.x)) (I := Set.Ioi q.x)
          (by rw [LeafTree.toList_map]; exact List.mem_map_of_mem hp_prim) hqx
      rw [LeafTree.subtreeAt_map, Option.map_eq_some_iff] at hu_m
      rcases hu_m with ⟨sU, hsU, rfl⟩
      have hpU : p ∈ sU.toList := mem_of_map_mem_subtree hTL.1 hsU hp_prim hpU_m
      have hsec := hTL.2.2.1 u sU hsU
      have hp_sec : p ∈ (TL.secondary u).toList := hsec.2.2.mem_iff.mpr hpU
      obtain ⟨v, sV_m, hv_m, hpV_m, hcov2⟩ :=
        exists_canonicalCover_of_mem (t := (TL.secondary u).map (·.y)) (I := Set.Ioi q.y)
          (by rw [LeafTree.toList_map]; exact List.mem_map_of_mem hp_sec) hqy
      rw [LeafTree.subtreeAt_map, Option.map_eq_some_iff] at hv_m
      rcases hv_m with ⟨sV, hsV, rfl⟩
      have hpV : p ∈ sV.toList := mem_of_map_mem_subtree hsec.1 hsV hp_sec hpV_m
      have hter := hTL.2.2.2 u sU hsU v sV hsV
      have hp_ter : p ∈ (TL.ternary u v).toList := hter.2.2.mem_iff.mpr hpV
      obtain ⟨k, sK_m, hk_m, hpK_m, hcov3⟩ :=
        exists_canonicalCover_of_mem (t := (TL.ternary u v).map (·.gammaCoord))
          (I := Set.Ioi q.gammaCoord)
          (by rw [LeafTree.toList_map]; exact List.mem_map_of_mem hp_ter) hgam
      rw [LeafTree.subtreeAt_map, Option.map_eq_some_iff] at hk_m
      rcases hk_m with ⟨sK, hsK, rfl⟩
      have hpK : p ∈ sK.toList := mem_of_map_mem_subtree hter.1 hsK hp_ter hpK_m
      have hwQ : (u, v, k) ∈ queryDPlusNodes TL q := by
        rw [queryDPlusNodes, mem_canonicalCoverNodesL_iff]
        refine ⟨⟨by simp [hsU], by simp [hsV], by simp [hsK]⟩, ?_, ?_, ?_⟩
        · simpa only [squareKey3D_zero] using hcov1
        · simpa only [squareKey3D_one] using hcov2
        · simpa only [squareKey3D_two] using hcov3
      have hpx_le : (p.bottomLeft t).1 ≤ (q.topRight t).1 :=
        (squaresIntersect_iff_bottomLeft_x_le_of_mem_dominatingPlus hpDP ht).mp hinter
      refine ⟨(u, v, k), hwQ, le_trans ?_ hpx_le⟩
      exact minLeftX_le (by simp only [KineticRangeTree3D.nodeSubset_eq, hsK]; exact hpK) t
  · rw [← hcardP]
    exact card_canonicalCoverNodesL_le hTL (squareKey3D q)

end Papers.arxiv_1706_10195
