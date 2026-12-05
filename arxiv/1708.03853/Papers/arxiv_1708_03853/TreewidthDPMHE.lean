module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, I. Vinod Reddy, "The
   Parameterized Complexity of Happy Colorings", arXiv:1708.03853v1,
   https://arxiv.org/abs/1708.03853v1. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import CslibFrontier.Computability.Complexity.Parameterized
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Papers.arxiv_1708_03853.Defs

import Mathlib.Data.Finset.Card
import Papers.arxiv_1708_03853.Cographs
import Papers.arxiv_1708_03853.FPTFramework
import Papers.arxiv_1708_03853.StandardParamMHE
import Papers.arxiv_1708_03853.TreewidthDPCommon
import Papers.arxiv_1708_03853.TreewidthDPMHECore
import Papers.arxiv_1708_03853.TreewidthDecomp
import Papers.arxiv_1708_03853.TreewidthDecompCore

/-!
# Treewidth Dynamic Programming for `MaxHappyEdges` (Theorem 1, `MHE` Half)

Formalizes the `MaxHappyEdges` (`MHE`) half of Theorem 1 of Misra–Reddy (`arXiv:1708.03853`,
Section 3.1): `MaxHappyEdges` is fixed-parameter tractable when parameterized by `ℓ + w`, where
`ℓ` is the number of precolored colors (`x.numUsedColors`, and hence also `x.numColors`) and `w`
is the treewidth of `x.graph.induced`.

## Main results

* `Papers.«arxiv-1708.03853».maxHappyEdges_mem_FPT_colors_add_treewidth`
* `Papers.«arxiv-1708.03853».maxHappyEdges_mem_FPT_usedColors_add_treewidth`:
  **Theorem 1 (`MHE` half)**.

## References

* Neeldhara Misra, I. Vinod Reddy, *The Parameterized Complexity of Happy Colorings*,
  arXiv:1708.03853 (2017), Theorem 1 (Section 3.1).
-/
namespace Papers.arxiv_1708_03853

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### 2. Combinatorial happy-edge decomposition on `FlatTDValid` -/

private theorem list_getD_eq_getElem_mhe {α : Type*} (l : List α) (i : ℕ) (d : α)
    (hi : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private noncomputable def subHappyEdges (G : Graph) (W Bset : Finset ℕ) (col : ℕ → ℕ) :
    Finset (Sym2 ℕ) := by
  classical
  exact ((W ×ˢ W).image fun p => s(p.1, p.2)).filter fun e =>
    e ∈ G.toSimpleGraph.edgeSet ∧
    Sym2.lift ⟨fun u v => col u = col v ∧ ¬(u ∈ Bset ∧ v ∈ Bset),
      fun _ _ => propext ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, fun ⟨a, b⟩ => h2 ⟨b, a⟩⟩,
        fun ⟨h1, h2⟩ => ⟨h1.symm, fun ⟨a, b⟩ => h2 ⟨b, a⟩⟩⟩⟩ e

private theorem mem_subHappyEdges {G : Graph} {W Bset : Finset ℕ} {col : ℕ → ℕ} {e : Sym2 ℕ} :
    e ∈ subHappyEdges G W Bset col ↔
      ∃ u ∈ W, ∃ v ∈ W, e = s(u, v) ∧ G.toSimpleGraph.Adj u v ∧
        col u = col v ∧ ¬(u ∈ Bset ∧ v ∈ Bset) := by
  classical
  unfold subHappyEdges
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, hadj, hlift⟩
    exact ⟨u, hu, v, hv, rfl, hadj, hlift.1, hlift.2⟩
  · rintro ⟨u, hu, v, hv, rfl, hadj, hcol, hnb⟩
    exact ⟨⟨(u, v), ⟨hu, hv⟩, rfl⟩, hadj, hcol, hnb⟩

private theorem subHappyEdges_congr {G : Graph} {W Bset : Finset ℕ} {c₁ c₂ : ℕ → ℕ}
    (hc : ∀ u ∈ W, c₁ u = c₂ u) :
    subHappyEdges G W Bset c₁ = subHappyEdges G W Bset c₂ := by
  ext e
  simp only [mem_subHappyEdges]
  constructor
  · rintro ⟨u, hu, v, hv, rfl, hadj, hcol, hnb⟩
    exact ⟨u, hu, v, hv, rfl, hadj, by rw [← hc u hu, ← hc v hv, hcol], hnb⟩
  · rintro ⟨u, hu, v, hv, rfl, hadj, hcol, hnb⟩
    exact ⟨u, hu, v, hv, rfl, hadj, by rw [hc u hu, hc v hv, hcol], hnb⟩

private theorem card_subHappyEdges_le_cap (x : HappyColoringInstance) {W Bset : Finset ℕ}
    (hW : W ⊆ x.graph.vertices.toFinset) (col : ℕ → ℕ) :
    (subHappyEdges x.graph W Bset col).card ≤ mheEdgeCap x := by
  classical
  have hsub : subHappyEdges x.graph W Bset col ⊆
      (W ×ˢ W).image fun p : ℕ × ℕ => s(p.1, p.2) := by
    intro e he
    obtain ⟨u, hu, v, hv, rfl, _, _, _⟩ := mem_subHappyEdges.mp he
    exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
  have h1 := Finset.card_le_card hsub
  have h2 : ((W ×ˢ W).image fun p : ℕ × ℕ => s(p.1, p.2)).card ≤ (W ×ˢ W).card :=
    Finset.card_image_le
  rw [Finset.card_product] at h2
  have h3 : W.card ≤ x.graph.vertices.length :=
    (Finset.card_le_card hW).trans (List.toFinset_card_le _)
  rw [mheEdgeCap_eq_sq]
  exact (h1.trans h2).trans (Nat.mul_le_mul h3 h3)

private theorem card_subHappyEdges_root_eq {G : Graph} {L : ℕ}
    (c : {v // v ∈ G.vertices} → Fin L) (col : ℕ → ℕ)
    (hcol : ∀ v (hv : v ∈ G.vertices), col v = (c ⟨v, hv⟩).1) :
    happyEdgeCount G.induced c = (subHappyEdges G G.vertices.toFinset ∅ col).card := by
  classical
  rw [← card_happyEdges]
  refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hadj, hc⟩ := isHappyEdge_mk_iff.mp (mem_happyEdges.mp he)
      rw [mem_subHappyEdges]
      refine ⟨u.1, List.mem_toFinset.mpr u.2, v.1, List.mem_toFinset.mpr v.2, rfl,
        Graph.induced_adj.mp hadj, ?_, by simp⟩
      rw [hcol u.1 u.2, hcol v.1 v.2, hc]
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    obtain ⟨u, hu, v, hv, rfl, hadj, hceq, _⟩ := mem_subHappyEdges.mp he
    rw [List.mem_toFinset] at hu hv
    refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
    rw [mem_happyEdges, isHappyEdge_mk_iff]
    refine ⟨Graph.induced_adj.mpr hadj, Fin.ext ?_⟩
    rw [← hcol u hu, ← hcol v hv, hceq]

private theorem bagNewHappyEdges_eq_card {x : HappyColoringInstance} {B : ℕ}
    {parentBag childBag : List ℕ} (hnd : childBag.Nodup) {childCode : ℕ} {col : ℕ → ℕ}
    (hcol : ∀ u ∈ childBag, col u = bagColorAt x.numColors B childBag childCode u) :
    bagNewHappyEdges x B parentBag childBag childCode =
      (subHappyEdges x.graph childBag.toFinset parentBag.toFinset col).card := by
  classical
  rw [bagNewHappyEdges_eq_length]
  let L := childBag.flatMap fun u =>
    (childBag.filter fun v =>
      decide (u < v) && x.graph.adjBool u v &&
      !(parentBag.any (fun p => decide (p = u)) && parentBag.any (fun p => decide (p = v))) &&
      decide (bagColorAt x.numColors B childBag childCode u =
        bagColorAt x.numColors B childBag childCode v)).map fun v => (u, v)
  have hlen : (childBag.flatMap fun u =>
      childBag.filter fun v =>
        decide (u < v) && x.graph.adjBool u v &&
        !(parentBag.any (fun p => decide (p = u)) && parentBag.any (fun p => decide (p = v))) &&
        decide (bagColorAt x.numColors B childBag childCode u =
          bagColorAt x.numColors B childBag childCode v)).length = L.length := by
    simp only [L, List.length_flatMap, List.length_map]
  rw [hlen]
  have hLnd : L.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => (hnd.filter _).map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
    refine hnd.imp_of_mem fun {u₁ u₂} _ _ hne p hp₁ hp₂ => ?_
    obtain ⟨v₁, _, rfl⟩ := List.mem_map.mp hp₁
    obtain ⟨v₂, _, heq⟩ := List.mem_map.mp hp₂
    exact hne (Prod.mk.inj heq).1.symm
  rw [← List.toFinset_card_of_nodup hLnd]
  have hmemL : ∀ q : ℕ × ℕ, q ∈ L.toFinset ↔
      q.1 ∈ childBag ∧ q.2 ∈ childBag ∧ q.1 < q.2 ∧ x.graph.toSimpleGraph.Adj q.1 q.2 ∧
      ¬(q.1 ∈ parentBag ∧ q.2 ∈ parentBag) ∧ col q.1 = col q.2 := by
    intro ⟨u, v⟩
    simp only [L, List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_filter,
      Prod.mk.injEq, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      List.any_eq_false, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
    constructor
    · rintro ⟨u', hu', v', ⟨hv', ⟨⟨⟨hlt, hadj⟩, hnotp⟩, hce⟩⟩, rfl, rfl⟩
      refine ⟨hu', hv', hlt, hadj, ?_, by rw [hcol u' hu', hcol v' hv', hce]⟩
      rintro ⟨hup, hvp⟩
      rcases hnotp with hu_f | hv_f
      · exact hu_f u' hup rfl
      · exact hv_f v' hvp rfl
    · rintro ⟨hu, hv, hlt, hadj, hnotp, hce⟩
      refine ⟨u, hu, v, ⟨hv, ⟨⟨⟨hlt, hadj⟩, ?_⟩, by rw [← hcol u hu, ← hcol v hv, hce]⟩⟩, rfl, rfl⟩
      by_cases hup : u ∈ parentBag
      · right
        intro p hp heq
        exact hnotp ⟨hup, heq ▸ hp⟩
      · left
        intro p hp heq
        exact hup (heq ▸ hp)
  refine Finset.card_bij (fun q _ => s(q.1, q.2)) ?_ ?_ ?_
  · intro q hq
    obtain ⟨hu, hv, _, hadj, hnotp, hce⟩ := (hmemL q).mp hq
    rw [mem_subHappyEdges]
    exact ⟨q.1, List.mem_toFinset.mpr hu, q.2, List.mem_toFinset.mpr hv, rfl, hadj, hce,
      fun ⟨a, b⟩ => hnotp ⟨List.mem_toFinset.mp a, List.mem_toFinset.mp b⟩⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨_, _, hlt₁, _, _, _⟩ := (hmemL q₁).mp hq₁
    obtain ⟨_, _, hlt₂, _, _, _⟩ := (hmemL q₂).mp hq₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · omega
  · intro e he
    obtain ⟨u, hu, v, hv, rfl, hadj, hce, hnotp⟩ := mem_subHappyEdges.mp he
    rw [List.mem_toFinset] at hu hv
    have hnotp' : ¬(u ∈ parentBag ∧ v ∈ parentBag) := fun ⟨a, b⟩ =>
      hnotp ⟨List.mem_toFinset.mpr a, List.mem_toFinset.mpr b⟩
    have hne : u ≠ v := hadj.ne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(u, v), (hmemL (u, v)).mpr ⟨hu, hv, hlt, hadj, hnotp', hce⟩, rfl⟩
    · exact ⟨(v, u), (hmemL (v, u)).mpr ⟨hv, hu, hgt, hadj.symm, fun ⟨a, b⟩ => hnotp' ⟨b, a⟩,
        hce.symm⟩, Sym2.eq_swap⟩

private theorem subHappyEdges_root_split (G : Graph) {V₀ B₀ : Finset ℕ} (hB₀ : B₀ ⊆ V₀)
    (col : ℕ → ℕ) :
    (subHappyEdges G V₀ ∅ col).card =
      (subHappyEdges G V₀ B₀ col).card + (subHappyEdges G B₀ ∅ col).card := by
  classical
  have hdisj : Disjoint (subHappyEdges G V₀ B₀ col) (subHappyEdges G B₀ ∅ col) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨u₁, _, v₁, _, rfl, _, _, hnot⟩ := mem_subHappyEdges.mp h1
    obtain ⟨u₂, hu₂, v₂, hv₂, heq, _, _, _⟩ := mem_subHappyEdges.mp h2
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot ⟨hu₂, hv₂⟩
    · exact hnot ⟨hv₂, hu₂⟩
  have hunion : subHappyEdges G V₀ ∅ col =
      subHappyEdges G V₀ B₀ col ∪ subHappyEdges G B₀ ∅ col := by
    ext e
    simp only [Finset.mem_union, mem_subHappyEdges, Finset.notMem_empty, and_self,
      not_false_eq_true, and_true]
    constructor
    · rintro ⟨u, hu, v, hv, rfl, hadj, hce⟩
      by_cases hboth : u ∈ B₀ ∧ v ∈ B₀
      · exact Or.inr ⟨u, hboth.1, v, hboth.2, rfl, hadj, hce⟩
      · exact Or.inl ⟨u, hu, v, hv, rfl, hadj, hce, hboth⟩
    · rintro (⟨u, hu, v, hv, rfl, hadj, hce, _⟩ | ⟨u, hu, v, hv, rfl, hadj, hce⟩)
      · exact ⟨u, hu, v, hv, rfl, hadj, hce⟩
      · exact ⟨u, hB₀ hu, v, hB₀ hv, rfl, hadj, hce⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private theorem subHappyEdges_node_decomp {G : Graph} {nodes : List TDNode} {maxBag : ℕ}
    {V : ℕ → Finset ℕ}
    (hV_all : ∀ i < nodes.length,
      let bag := (nodes.getD i ([], [])).1
      let ch := (nodes.getD i ([], [])).2
      bag.Nodup ∧ bag.length ≤ maxBag ∧ (∀ v ∈ bag, v ∈ G.vertices) ∧ bag.toFinset ⊆ V i ∧
      ch.Nodup ∧ (∀ c ∈ ch, i < c ∧ c < nodes.length) ∧
      (∀ c₁ ∈ ch, ∀ c₂ ∈ ch, c₁ ≠ c₂ →
        Disjoint (V c₁ \ bag.toFinset) (V c₂ \ bag.toFinset)) ∧
      (V i \ bag.toFinset = ch.toFinset.biUnion fun c => V c \ bag.toFinset) ∧
      (∀ c ∈ ch, V c ∩ bag.toFinset ⊆ (nodes.getD c ([], [])).1.toFinset) ∧
      (∀ c ∈ ch, ∀ w ∈ V c \ bag.toFinset, ∀ u ∈ G.vertices,
        G.toSimpleGraph.Adj w u → u ∈ V c))
    {i : ℕ} (hi : i < nodes.length) (hVi_sub : V i ⊆ G.vertices.toFinset) (col : ℕ → ℕ) :
    let bag := (nodes.getD i ([], [])).1
    let ch := (nodes.getD i ([], [])).2
    (subHappyEdges G (V i) bag.toFinset col).card =
      (ch.map fun c =>
        (subHappyEdges G (V c) (nodes.getD c ([], [])).1.toFinset col).card +
        (subHappyEdges G (nodes.getD c ([], [])).1.toFinset bag.toFinset col).card).sum := by
  classical
  dsimp only
  set bag := (nodes.getD i ([], [])).1
  set ch := (nodes.getD i ([], [])).2
  obtain ⟨_, _, _, hbag_sub, hch_nd, hch_lt, hch_disj, hVi_eq, hch_inter, hch_sep⟩ := hV_all i hi
  let piece : ℕ → Finset (Sym2 ℕ) := fun c =>
    subHappyEdges G (V c) (nodes.getD c ([], [])).1.toFinset col ∪
    subHappyEdges G (nodes.getD c ([], [])).1.toFinset bag.toFinset col
  have hVc_sub_Vi : ∀ c ∈ ch, V c ⊆ V i := by
    intro c hc u hu
    by_cases hub : u ∈ bag.toFinset
    · exact hbag_sub hub
    · have hu_sdiff : u ∈ V i \ bag.toFinset := by
        rw [hVi_eq]
        exact Finset.mem_biUnion.mpr
          ⟨c, List.mem_toFinset.mpr hc, Finset.mem_sdiff.mpr ⟨hu, hub⟩⟩
      exact (Finset.mem_sdiff.mp hu_sdiff).1
  have hpiece_endpoints : ∀ c ∈ ch, ∀ e ∈ piece c,
      ∃ u ∈ V c, ∃ v ∈ V c, e = s(u, v) ∧ G.toSimpleGraph.Adj u v ∧
        col u = col v ∧ ¬(u ∈ bag.toFinset ∧ v ∈ bag.toFinset) := by
    intro c hc e he
    have hc_lt := (hch_lt c hc).2
    have hbagc_sub : (nodes.getD c ([], [])).1.toFinset ⊆ V c := (hV_all c hc_lt).2.2.2.1
    rcases Finset.mem_union.mp he with h1 | h2
    · obtain ⟨u, hu, v, hv, rfl, hadj, hce, hnotbc⟩ := mem_subHappyEdges.mp h1
      refine ⟨u, hu, v, hv, rfl, hadj, hce, fun ⟨hub, hvb⟩ => hnotbc ⟨?_, ?_⟩⟩
      · exact hch_inter c hc (Finset.mem_inter.mpr ⟨hu, hub⟩)
      · exact hch_inter c hc (Finset.mem_inter.mpr ⟨hv, hvb⟩)
    · obtain ⟨u, hu, v, hv, rfl, hadj, hce, hnotb⟩ := mem_subHappyEdges.mp h2
      exact ⟨u, hbagc_sub hu, v, hbagc_sub hv, rfl, hadj, hce, hnotb⟩
  have hunion : subHappyEdges G (V i) bag.toFinset col = ch.toFinset.biUnion piece := by
    ext e
    rw [Finset.mem_biUnion]
    constructor
    · intro he
      obtain ⟨u, hu, v, hv, rfl, hadj, hce, hnotb⟩ := mem_subHappyEdges.mp he
      have huG : u ∈ G.vertices := List.mem_toFinset.mp (hVi_sub hu)
      have hvG : v ∈ G.vertices := List.mem_toFinset.mp (hVi_sub hv)
      have hex_c : ∃ c ∈ ch, u ∈ V c ∧ v ∈ V c := by
        by_cases hub : u ∈ bag.toFinset
        · have hvb : v ∉ bag.toFinset := fun h => hnotb ⟨hub, h⟩
          have hv_sd : v ∈ V i \ bag.toFinset := Finset.mem_sdiff.mpr ⟨hv, hvb⟩
          rw [hVi_eq, Finset.mem_biUnion] at hv_sd
          obtain ⟨c, hc, hvc⟩ := hv_sd
          have hc' := List.mem_toFinset.mp hc
          exact ⟨c, hc', hch_sep c hc' v hvc u huG hadj.symm, (Finset.mem_sdiff.mp hvc).1⟩
        · have hu_sd : u ∈ V i \ bag.toFinset := Finset.mem_sdiff.mpr ⟨hu, hub⟩
          rw [hVi_eq, Finset.mem_biUnion] at hu_sd
          obtain ⟨c, hc, huc⟩ := hu_sd
          have hc' := List.mem_toFinset.mp hc
          exact ⟨c, hc', (Finset.mem_sdiff.mp huc).1, hch_sep c hc' u huc v hvG hadj⟩
      obtain ⟨c, hc, huc, hvc⟩ := hex_c
      refine ⟨c, List.mem_toFinset.mpr hc, ?_⟩
      by_cases hbc : u ∈ (nodes.getD c ([], [])).1.toFinset ∧
          v ∈ (nodes.getD c ([], [])).1.toFinset
      · exact Finset.mem_union_right _
          (mem_subHappyEdges.mpr ⟨u, hbc.1, v, hbc.2, rfl, hadj, hce, hnotb⟩)
      · exact Finset.mem_union_left _
          (mem_subHappyEdges.mpr ⟨u, huc, v, hvc, rfl, hadj, hce, hbc⟩)
    · rintro ⟨c, hc, he⟩
      have hc' := List.mem_toFinset.mp hc
      obtain ⟨u, hu, v, hv, rfl, hadj, hce, hnotb⟩ := hpiece_endpoints c hc' e he
      exact mem_subHappyEdges.mpr
        ⟨u, hVc_sub_Vi c hc' hu, v, hVc_sub_Vi c hc' hv, rfl, hadj, hce, hnotb⟩
  have hpw_disj : Set.PairwiseDisjoint (ch.toFinset : Set ℕ) piece := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint (piece c₁) (piece c₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have hc₁' := List.mem_toFinset.mp (Finset.mem_coe.mp hc₁)
    have hc₂' := List.mem_toFinset.mp (Finset.mem_coe.mp hc₂)
    obtain ⟨u₁, hu₁, v₁, hv₁, rfl, _, _, hnotb₁⟩ := hpiece_endpoints c₁ hc₁' e he₁
    obtain ⟨u₂, hu₂, v₂, hv₂, heq, _, _, _⟩ := hpiece_endpoints c₂ hc₂' s(u₁, v₁) he₂
    have hu₁c₂ : u₁ ∈ V c₂ ∧ v₁ ∈ V c₂ := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hu₂, hv₂⟩
      · exact ⟨hv₂, hu₂⟩
    by_cases hub : u₁ ∈ bag.toFinset
    · have hvb : v₁ ∉ bag.toFinset := fun h => hnotb₁ ⟨hub, h⟩
      exact Finset.disjoint_left.mp (hch_disj c₁ hc₁' c₂ hc₂' hne)
        (Finset.mem_sdiff.mpr ⟨hv₁, hvb⟩) (Finset.mem_sdiff.mpr ⟨hu₁c₂.2, hvb⟩)
    · exact Finset.disjoint_left.mp (hch_disj c₁ hc₁' c₂ hc₂' hne)
        (Finset.mem_sdiff.mpr ⟨hu₁, hub⟩) (Finset.mem_sdiff.mpr ⟨hu₁c₂.1, hub⟩)
  have hpiece_card : ∀ c ∈ ch.toFinset, (piece c).card =
      (subHappyEdges G (V c) (nodes.getD c ([], [])).1.toFinset col).card +
      (subHappyEdges G (nodes.getD c ([], [])).1.toFinset bag.toFinset col).card := by
    intro c _
    refine Finset.card_union_of_disjoint ?_
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨u₁, _, v₁, _, rfl, _, _, hnotbc⟩ := mem_subHappyEdges.mp h1
    obtain ⟨u₂, hu₂, v₂, hv₂, heq, _, _, _⟩ := mem_subHappyEdges.mp h2
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnotbc ⟨hu₂, hv₂⟩
    · exact hnotbc ⟨hv₂, hu₂⟩
  rw [hunion, Finset.card_biUnion hpw_disj, Finset.sum_congr rfl hpiece_card]
  rw [List.sum_toFinset _ hch_nd]

/-! ### 3. Correctness of bottom-up `dpMHE` on `FlatTDValid` -/

private theorem dpMHE_inv {x : HappyColoringInstance} {B maxBag : ℕ} {nodes : List TDNode}
    (hL : 0 < x.numColors) (hB : x.numColors ^ maxBag ≤ B)
    (hvp : validPrecolors x = true)
    (V : ℕ → Finset ℕ)
    (hV_all : ∀ i < nodes.length,
      let bag := (nodes.getD i ([], [])).1
      let ch := (nodes.getD i ([], [])).2
      bag.Nodup ∧ bag.length ≤ maxBag ∧ (∀ v ∈ bag, v ∈ x.graph.vertices) ∧ bag.toFinset ⊆ V i ∧
      ch.Nodup ∧ (∀ c ∈ ch, i < c ∧ c < nodes.length) ∧
      (∀ c₁ ∈ ch, ∀ c₂ ∈ ch, c₁ ≠ c₂ →
        Disjoint (V c₁ \ bag.toFinset) (V c₂ \ bag.toFinset)) ∧
      (V i \ bag.toFinset = ch.toFinset.biUnion fun c => V c \ bag.toFinset) ∧
      (∀ c ∈ ch, V c ∩ bag.toFinset ⊆ (nodes.getD c ([], [])).1.toFinset) ∧
      (∀ c ∈ ch, ∀ w ∈ V c \ bag.toFinset, ∀ u ∈ x.graph.vertices,
        x.graph.toSimpleGraph.Adj w u → u ∈ V c)) :
    ∀ t ≤ nodes.length,
      let tables := (dpMHEStep x B nodes)^[t] []
      tables.length = t ∧
      ∀ k < t,
        let i := nodes.length - t + k
        let bag := (nodes.getD i ([], [])).1
        (tables.getD k []).length = x.numColors ^ bag.length ∧
        (V i ⊆ x.graph.vertices.toFinset →
          ∀ code < x.numColors ^ bag.length,
            (bagCodeValid x B bag code = false → (tables.getD k []).getD code none = none) ∧
            (bagCodeValid x B bag code = true →
              ∃ m, (tables.getD k []).getD code none = some m ∧
                (∃ col : ℕ → ℕ,
                  (∀ v ∈ V i, col v < x.numColors) ∧
                  (∀ v ∈ V i, ∀ pc, x.precolorAt v = some pc → col v = pc) ∧
                  (∀ u ∈ bag, col u = bagColorAt x.numColors B bag code u) ∧
                  (subHappyEdges x.graph (V i) bag.toFinset col).card = m) ∧
                (∀ col : ℕ → ℕ,
                  (∀ v ∈ V i, col v < x.numColors) →
                  (∀ v ∈ V i, ∀ pc, x.precolorAt v = some pc → col v = pc) →
                  (∀ u ∈ bag, col u = bagColorAt x.numColors B bag code u) →
                  (subHappyEdges x.graph (V i) bag.toFinset col).card ≤ m))) := by
  classical
  have hvp' := (validPrecolors_eq_true_iff x).mp hvp
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ t ih =>
    intro ht
    dsimp only
    rw [Function.iterate_succ_apply']
    set tables := (dpMHEStep x B nodes)^[t] []
    obtain ⟨htlen, hih⟩ := ih (Nat.le_of_succ_le ht)
    rw [dpMHEStep_eq_cons]
    refine ⟨by simp [htlen], fun k hk => ?_⟩
    cases k with
    | succ k' =>
      have hk' : k' < t := by omega
      have hidx : nodes.length - (t + 1) + (k' + 1) = nodes.length - t + k' := by omega
      simpa only [List.getD_cons_succ, hidx] using hih k' hk'
    | zero =>
      simp only [List.getD_cons_zero, add_zero]
      set i := nodes.length - (t + 1)
      have hi : i < nodes.length := by omega
      have hi_eq : nodes.length - 1 - tables.length = i := by omega
      set bag := (nodes.getD i ([], [])).1
      set ch := (nodes.getD i ([], [])).2
      obtain ⟨hbag_nd, hbag_le, hbag_V, hbag_sub, hch_nd, hch_lt, hch_disj, hVi_eq,
        hch_inter, hch_sep⟩ := hV_all i hi
      have hpow_bag : powCapped x.numColors bag.length B = x.numColors ^ bag.length :=
        powCapped_eq_pow ((Nat.pow_le_pow_right hL hbag_le).trans hB)
      have htbl_len : (dpMHENodeTable x B nodes tables).length = x.numColors ^ bag.length := by
        rw [dpMHENodeTable_eq_map]
        dsimp only
        rw [hi_eq, List.length_map, List.length_range]
        exact hpow_bag
      refine ⟨htbl_len, fun hVi_sub code hcode => ?_⟩
      have hVc_sub_Vi : ∀ c ∈ ch, V c ⊆ V i := fun c hc u hu => by
        by_cases hub : u ∈ bag.toFinset
        · exact hbag_sub hub
        · have hsd : u ∈ V i \ bag.toFinset := by
            rw [hVi_eq]
            exact Finset.mem_biUnion.mpr
              ⟨c, List.mem_toFinset.mpr hc, Finset.mem_sdiff.mpr ⟨hu, hub⟩⟩
          exact (Finset.mem_sdiff.mp hsd).1
      have hget_code : (dpMHENodeTable x B nodes tables).getD code none =
          if bagCodeValid x B bag code then
            (sumOptionList (ch.map fun c =>
              let cNode := nodes.getD c ([], [])
              let cTbl := tables.getD (c - (i + 1)) []
              dpMHEChildBest x B bag cNode.1 cTbl code)).map (min (mheEdgeCap x))
          else none := by
        rw [dpMHENodeTable_eq_map]
        dsimp only
        rw [hi_eq, list_getD_eq_getElem_mhe _ _ _
          (by rw [List.length_map, List.length_range]; exact hpow_bag.symm ▸ hcode)]
        simp only [List.getElem_map, List.getElem_range]
        rfl
      constructor
      · intro hinv
        rw [hget_code, hinv]; rfl
      · intro hval
        rw [hget_code, hval]
        simp only [↓reduceIte]
        have hcode_pre : ∀ u ∈ bag, ∀ pc, x.precolorAt u = some pc →
            bagColorAt x.numColors B bag code u = pc :=
          (bagCodeValid_eq_true_iff hbag_nd).mp hval
        -- Analyze each child `c ∈ ch`: `dpMHEChildBest` returns `some m_c` with exact opt value.
        have hchild_spec : ∀ c ∈ ch,
            let cBag := (nodes.getD c ([], [])).1
            let cTbl := tables.getD (c - (i + 1)) []
            ∃ mc, dpMHEChildBest x B bag cBag cTbl code = some mc ∧
              (∃ colc : ℕ → ℕ,
                (∀ v ∈ V c, colc v < x.numColors) ∧
                (∀ v ∈ V c, ∀ pc, x.precolorAt v = some pc → colc v = pc) ∧
                (∀ u ∈ bag, u ∈ cBag → colc u = bagColorAt x.numColors B bag code u) ∧
                (subHappyEdges x.graph (V c) cBag.toFinset colc).card +
                  (subHappyEdges x.graph cBag.toFinset bag.toFinset colc).card = mc) ∧
              (∀ colc : ℕ → ℕ,
                (∀ v ∈ V c, colc v < x.numColors) →
                (∀ v ∈ V c, ∀ pc, x.precolorAt v = some pc → colc v = pc) →
                (∀ u ∈ bag, u ∈ cBag → colc u = bagColorAt x.numColors B bag code u) →
                (subHappyEdges x.graph (V c) cBag.toFinset colc).card +
                  (subHappyEdges x.graph cBag.toFinset bag.toFinset colc).card ≤ mc) := by
          intro c hc
          dsimp only
          set cBag := (nodes.getD c ([], [])).1
          set cTbl := tables.getD (c - (i + 1)) []
          have hc_gt : i < c := (hch_lt c hc).1
          have hc_lt : c < nodes.length := (hch_lt c hc).2
          have hkc : c - (i + 1) < t := by omega
          have hkc_eq : nodes.length - t + (c - (i + 1)) = c := by omega
          have hcih := hih (c - (i + 1)) hkc
          simp only [hkc_eq] at hcih
          obtain ⟨hcBag_nd, hcBag_le, hcBag_V, hcBag_sub, _, _, _, _, _, _⟩ := hV_all c hc_lt
          have hpow_cBag : powCapped x.numColors cBag.length B = x.numColors ^ cBag.length :=
            powCapped_eq_pow ((Nat.pow_le_pow_right hL hcBag_le).trans hB)
          -- Construct one valid child bag code `cc₀` agreeing with `code` on `bag ∩ cBag`.
          let baseCol : ℕ → ℕ := fun u =>
            if u ∈ bag then bagColorAt x.numColors B bag code u
            else match x.precolorAt u with
              | some pc => pc
              | none => 0
          have hbase_lt : ∀ u ∈ cBag, baseCol u < x.numColors := by
            intro u hu
            dsimp only [baseCol]
            split_ifs
            · exact bagColorAt_lt hL
            · cases hpc : x.precolorAt u with
              | none => exact hL
              | some pc => exact hvp'.2 u (hcBag_V u hu) pc hpc
          obtain ⟨cc₀, hcc₀_lt, hcc₀_eq⟩ := exists_bagCode_of_coloring hL
            ((Nat.pow_le_pow_right hL hcBag_le).trans hB) baseCol hbase_lt
          have hcc₀_valid : bagCodeValid x B cBag cc₀ = true := by
            rw [bagCodeValid_eq_true_iff hcBag_nd]
            intro u hu pc hpc
            rw [hcc₀_eq u hu]
            dsimp only [baseCol]
            split_ifs with hub
            · exact hcode_pre u hub pc hpc
            · simp [hpc]
          have hcc₀_agree : bagCodesAgree x.numColors B bag code cBag cc₀ = true := by
            rw [bagCodesAgree_eq_true_iff]
            intro u hub huc
            rw [hcc₀_eq u huc]
            dsimp only [baseCol]
            simp [hub]
          obtain ⟨m₀, hm₀_get, _, _⟩ :=
            (hcih.2 ((hVc_sub_Vi c hc).trans hVi_sub) cc₀ hcc₀_lt).2 hcc₀_valid
          set candList := (List.range (powCapped x.numColors cBag.length B)).map fun childCode =>
            if bagCodesAgree x.numColors B bag code cBag childCode then
              (cTbl.getD childCode none).map fun val =>
                min (mheEdgeCap x) (val + bagNewHappyEdges x B bag cBag childCode)
            else none
          have hcand_ne_none : ∃ v, some v ∈ candList := by
            refine ⟨min (mheEdgeCap x) (m₀ + bagNewHappyEdges x B bag cBag cc₀), ?_⟩
            refine List.mem_map.mpr ⟨cc₀, List.mem_range.mpr (hpow_cBag.symm ▸ hcc₀_lt), ?_⟩
            change (if bagCodesAgree x.numColors B bag code cBag cc₀ = true then
              ((tables.getD (c - (i + 1)) []).getD cc₀ none).map fun val =>
                min (mheEdgeCap x) (val + bagNewHappyEdges x B bag cBag cc₀)
              else none) = _
            simp only [hcc₀_agree, ↓reduceIte, hm₀_get, Option.map_some]
          cases hmax : maxOptionList candList with
          | none =>
            obtain ⟨v, hv⟩ := hcand_ne_none
            exact absurd (maxOptionList_eq_none_iff.mp hmax (some v) hv) (Option.some_ne_none v)
          | some mc =>
            obtain ⟨hmc_mem, hmc_ge⟩ := maxOptionList_eq_some_iff.mp hmax
            have hbest_eq : dpMHEChildBest x B bag cBag cTbl code = some mc := hmax
            refine ⟨mc, hbest_eq, ?_, ?_⟩
            · obtain ⟨cc, hcc_rng, hcc_val⟩ := List.mem_map.mp hmc_mem
              have hcc_lt : cc < x.numColors ^ cBag.length :=
                hpow_cBag ▸ List.mem_range.mp hcc_rng
              cases hagr : bagCodesAgree x.numColors B bag code cBag cc with
              | false => simp [hagr] at hcc_val
              | true =>
                simp only [hagr, ↓reduceIte] at hcc_val
                cases hget : cTbl.getD cc none with
                | none => rw [hget] at hcc_val; cases hcc_val
                | some val =>
                  rw [hget, Option.map_some, Option.some.injEq] at hcc_val
                  have hcc_valid : bagCodeValid x B cBag cc = true := by
                    cases hv : bagCodeValid x B cBag cc with
                    | true => rfl
                    | false =>
                      have hnone := (hcih.2 ((hVc_sub_Vi c hc).trans hVi_sub) cc hcc_lt).1 hv
                      rw [hget] at hnone; cases hnone
                  obtain ⟨m_cc, hm_cc_get, ⟨colc, hcolc_lt, hcolc_pre, hcolc_bag, hcolc_card⟩,
                    _⟩ := (hcih.2 ((hVc_sub_Vi c hc).trans hVi_sub) cc hcc_lt).2 hcc_valid
                  have hval_eq : val = m_cc := Option.some.inj (hget.symm.trans hm_cc_get)
                  have hnew_eq : bagNewHappyEdges x B bag cBag cc =
                      (subHappyEdges x.graph cBag.toFinset bag.toFinset colc).card :=
                    bagNewHappyEdges_eq_card hcBag_nd hcolc_bag
                  have hsum_le_cap :
                      (subHappyEdges x.graph (V c) cBag.toFinset colc).card +
                      (subHappyEdges x.graph cBag.toFinset bag.toFinset colc).card ≤
                      mheEdgeCap x := by
                    have hdisj_c : Disjoint (subHappyEdges x.graph (V c) cBag.toFinset colc)
                        (subHappyEdges x.graph cBag.toFinset bag.toFinset colc) := by
                      rw [Finset.disjoint_left]
                      intro e h1 h2
                      obtain ⟨u₁, _, v₁, _, rfl, _, _, hnotbc⟩ := mem_subHappyEdges.mp h1
                      obtain ⟨u₂, hu₂, v₂, hv₂, heq, _, _, _⟩ := mem_subHappyEdges.mp h2
                      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact hnotbc ⟨hu₂, hv₂⟩
                      · exact hnotbc ⟨hv₂, hu₂⟩
                    have hsub_all : subHappyEdges x.graph (V c) cBag.toFinset colc ∪
                        subHappyEdges x.graph cBag.toFinset bag.toFinset colc ⊆
                        subHappyEdges x.graph (V c) ∅ colc := by
                      intro e he
                      rcases Finset.mem_union.mp he with h1 | h2
                      · obtain ⟨u, hu, v, hv, rfl, hadj, hce, _⟩ := mem_subHappyEdges.mp h1
                        exact mem_subHappyEdges.mpr ⟨u, hu, v, hv, rfl, hadj, hce, by simp⟩
                      · obtain ⟨u, hu, v, hv, rfl, hadj, hce, _⟩ := mem_subHappyEdges.mp h2
                        exact mem_subHappyEdges.mpr
                          ⟨u, hcBag_sub hu, v, hcBag_sub hv, rfl, hadj, hce, by simp⟩
                    rw [← Finset.card_union_of_disjoint hdisj_c]
                    exact (Finset.card_le_card hsub_all).trans
                      (card_subHappyEdges_le_cap x ((hVc_sub_Vi c hc).trans hVi_sub) colc)
                  refine ⟨colc, hcolc_lt, hcolc_pre, fun u hub huc => ?_, ?_⟩
                  · rw [hcolc_bag u huc]
                    exact ((bagCodesAgree_eq_true_iff.mp hagr) u hub huc).symm
                  · rw [← hcc_val, hval_eq, ← hcolc_card, hnew_eq]
                    exact (Nat.min_eq_right hsum_le_cap).symm
            · intro colc hcolc_lt hcolc_pre hcolc_agr
              obtain ⟨cc, hcc_lt, hcc_eq⟩ := exists_bagCode_of_coloring hL
                ((Nat.pow_le_pow_right hL hcBag_le).trans hB) colc
                (fun u hu => hcolc_lt u (hcBag_sub (List.mem_toFinset.mpr hu)))
              have hcc_valid : bagCodeValid x B cBag cc = true := by
                rw [bagCodeValid_eq_true_iff hcBag_nd]
                intro u hu pc hpc
                rw [hcc_eq u hu]
                exact hcolc_pre u (hcBag_sub (List.mem_toFinset.mpr hu)) pc hpc
              have hcc_agr : bagCodesAgree x.numColors B bag code cBag cc = true := by
                rw [bagCodesAgree_eq_true_iff]
                intro u hub huc
                rw [hcc_eq u huc]
                exact (hcolc_agr u hub huc).symm
              obtain ⟨m_cc, hm_cc_get, _, hm_cc_opt⟩ :=
                (hcih.2 ((hVc_sub_Vi c hc).trans hVi_sub) cc hcc_lt).2 hcc_valid
              have hsub_le : (subHappyEdges x.graph (V c) cBag.toFinset colc).card ≤ m_cc :=
                hm_cc_opt colc hcolc_lt hcolc_pre (fun u hu => (hcc_eq u hu).symm)
              have hnew_eq : bagNewHappyEdges x B bag cBag cc =
                  (subHappyEdges x.graph cBag.toFinset bag.toFinset colc).card :=
                bagNewHappyEdges_eq_card hcBag_nd (fun u hu => (hcc_eq u hu).symm)
              have hcand_in :
                  some (min (mheEdgeCap x) (m_cc + bagNewHappyEdges x B bag cBag cc)) ∈
                    candList := by
                refine List.mem_map.mpr ⟨cc, List.mem_range.mpr (hpow_cBag.symm ▸ hcc_lt), ?_⟩
                change (if bagCodesAgree x.numColors B bag code cBag cc = true then
                  ((tables.getD (c - (i + 1)) []).getD cc none).map fun val =>
                    min (mheEdgeCap x) (val + bagNewHappyEdges x B bag cBag cc)
                  else none) = _
                simp only [hcc_agr, ↓reduceIte, hm_cc_get, Option.map_some]
              have hmc_bound := hmc_ge _ hcand_in
              have hsum_le_cap :
                  (subHappyEdges x.graph (V c) cBag.toFinset colc).card +
                  (subHappyEdges x.graph cBag.toFinset bag.toFinset colc).card ≤
                  mheEdgeCap x := by
                have hdisj_c : Disjoint (subHappyEdges x.graph (V c) cBag.toFinset colc)
                    (subHappyEdges x.graph cBag.toFinset bag.toFinset colc) := by
                  rw [Finset.disjoint_left]
                  intro e h1 h2
                  obtain ⟨u₁, _, v₁, _, rfl, _, _, hnotbc⟩ := mem_subHappyEdges.mp h1
                  obtain ⟨u₂, hu₂, v₂, hv₂, heq, _, _, _⟩ := mem_subHappyEdges.mp h2
                  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hnotbc ⟨hu₂, hv₂⟩
                  · exact hnotbc ⟨hv₂, hu₂⟩
                have hsub_all : subHappyEdges x.graph (V c) cBag.toFinset colc ∪
                    subHappyEdges x.graph cBag.toFinset bag.toFinset colc ⊆
                    subHappyEdges x.graph (V c) ∅ colc := by
                  intro e he
                  rcases Finset.mem_union.mp he with h1 | h2
                  · obtain ⟨u, hu, v, hv, rfl, hadj, hce, _⟩ := mem_subHappyEdges.mp h1
                    exact mem_subHappyEdges.mpr ⟨u, hu, v, hv, rfl, hadj, hce, by simp⟩
                  · obtain ⟨u, hu, v, hv, rfl, hadj, hce, _⟩ := mem_subHappyEdges.mp h2
                    exact mem_subHappyEdges.mpr
                      ⟨u, hcBag_sub hu, v, hcBag_sub hv, rfl, hadj, hce, by simp⟩
                rw [← Finset.card_union_of_disjoint hdisj_c]
                exact (Finset.card_le_card hsub_all).trans
                  (card_subHappyEdges_le_cap x ((hVc_sub_Vi c hc).trans hVi_sub) colc)
              have hle_min :
                  (subHappyEdges x.graph (V c) cBag.toFinset colc).card +
                  (subHappyEdges x.graph cBag.toFinset bag.toFinset colc).card ≤
                  min (mheEdgeCap x) (m_cc + bagNewHappyEdges x B bag cBag cc) := by
                rw [Nat.le_min]
                exact ⟨hsum_le_cap, by omega⟩
              exact hle_min.trans hmc_bound
        -- Combine all children via `sumOptionList`.
        set chOpts := ch.map fun c =>
          let cNode := nodes.getD c ([], [])
          let cTbl := tables.getD (c - (i + 1)) []
          dpMHEChildBest x B bag cNode.1 cTbl code
        have hch_all_some : ∀ o ∈ chOpts, o.isSome = true := by
          intro o ho
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ho
          obtain ⟨mc, hmc, _, _⟩ := hchild_spec c hc
          simp only [hmc, Option.isSome_some]
        set s := (chOpts.map fun o => o.getD 0).sum
        have hsum_some : sumOptionList chOpts = some s :=
          sumOptionList_eq_some_iff.mpr ⟨hch_all_some, rfl⟩
        -- Glue child optimal colorings into one coloring `col` on `V i`.
        have hglue : ∃ col : ℕ → ℕ,
            (∀ v ∈ V i, col v < x.numColors) ∧
            (∀ v ∈ V i, ∀ pc, x.precolorAt v = some pc → col v = pc) ∧
            (∀ u ∈ bag, col u = bagColorAt x.numColors B bag code u) ∧
            (subHappyEdges x.graph (V i) bag.toFinset col).card = s := by
          choose mc hmc_eq hcolc_ex _ using hchild_spec
          choose colc hcolc_lt hcolc_pre hcolc_agr hcolc_card using hcolc_ex
          let col : ℕ → ℕ := fun v =>
            if v ∈ bag then bagColorAt x.numColors B bag code v
            else if h : ∃ c, ∃ hc : c ∈ ch, v ∈ V c \ bag.toFinset then
              colc (Classical.choose h) (Classical.choose (Classical.choose_spec h)) v
            else 0
          have hcol_bag : ∀ u ∈ bag, col u = bagColorAt x.numColors B bag code u := fun u hu => by
            dsimp only [col]; simp [hu]
          have hcol_agree_child : ∀ c (hc : c ∈ ch), ∀ v ∈ V c, col v = colc c hc v := by
            intro c hc v hv
            by_cases hvb : v ∈ bag
            · rw [hcol_bag v hvb]
              have hvc_bag : v ∈ (nodes.getD c ([], [])).1 :=
                List.mem_toFinset.mp (hch_inter c hc
                  (Finset.mem_inter.mpr ⟨hv, List.mem_toFinset.mpr hvb⟩))
              exact (hcolc_agr c hc v hvb hvc_bag).symm
            · have hv_sd : v ∈ V c \ bag.toFinset :=
                Finset.mem_sdiff.mpr ⟨hv, fun h => hvb (List.mem_toFinset.mp h)⟩
              have hex : ∃ c', ∃ hc' : c' ∈ ch, v ∈ V c' \ bag.toFinset := ⟨c, hc, hv_sd⟩
              dsimp only [col]
              simp only [hvb, ↓reduceIte, hex, ↓reduceDIte]
              set c' := Classical.choose hex
              have hc'_spec := Classical.choose_spec hex
              have hc' : c' ∈ ch := Classical.choose hc'_spec
              have hvc' : v ∈ V c' \ bag.toFinset := Classical.choose_spec hc'_spec
              have hceq : c' = c := by
                by_contra hne
                exact Finset.disjoint_left.mp (hch_disj c' hc' c hc hne) hvc' hv_sd
              subst hceq
              rfl
          have hcol_lt : ∀ v ∈ V i, col v < x.numColors := by
            intro v hv
            by_cases hvb : v ∈ bag
            · rw [hcol_bag v hvb]; exact bagColorAt_lt hL
            · have hv_sd : v ∈ V i \ bag.toFinset :=
                Finset.mem_sdiff.mpr ⟨hv, fun h => hvb (List.mem_toFinset.mp h)⟩
              rw [hVi_eq, Finset.mem_biUnion] at hv_sd
              obtain ⟨c, hc, hvc⟩ := hv_sd
              have hc' := List.mem_toFinset.mp hc
              rw [hcol_agree_child c hc' v (Finset.mem_sdiff.mp hvc).1]
              exact hcolc_lt c hc' v (Finset.mem_sdiff.mp hvc).1
          have hcol_pre : ∀ v ∈ V i, ∀ pc, x.precolorAt v = some pc → col v = pc := by
            intro v hv pc hpc
            by_cases hvb : v ∈ bag
            · rw [hcol_bag v hvb]; exact hcode_pre v hvb pc hpc
            · have hv_sd : v ∈ V i \ bag.toFinset :=
                Finset.mem_sdiff.mpr ⟨hv, fun h => hvb (List.mem_toFinset.mp h)⟩
              rw [hVi_eq, Finset.mem_biUnion] at hv_sd
              obtain ⟨c, hc, hvc⟩ := hv_sd
              have hc' := List.mem_toFinset.mp hc
              rw [hcol_agree_child c hc' v (Finset.mem_sdiff.mp hvc).1]
              exact hcolc_pre c hc' v (Finset.mem_sdiff.mp hvc).1 pc hpc
          refine ⟨col, hcol_lt, hcol_pre, hcol_bag, ?_⟩
          rw [subHappyEdges_node_decomp hV_all hi hVi_sub col]
          simp only [s, chOpts, List.map_map]
          congr 1
          refine List.map_congr_left fun c hc => ?_
          dsimp only [Function.comp_apply]
          rw [hmc_eq c hc, Option.getD_some, ← hcolc_card c hc]
          have hcBag_sub := (hV_all c (hch_lt c hc).2).2.2.2.1
          rw [subHappyEdges_congr (hcol_agree_child c hc),
            subHappyEdges_congr fun u hu => hcol_agree_child c hc u (hcBag_sub hu)]
        obtain ⟨col_opt, hcol_opt_lt, hcol_opt_pre, hcol_opt_bag, hcol_opt_card⟩ := hglue
        have hs_le_cap : s ≤ mheEdgeCap x := hcol_opt_card ▸
          card_subHappyEdges_le_cap x hVi_sub col_opt
        refine ⟨s, ?_, ⟨col_opt, hcol_opt_lt, hcol_opt_pre, hcol_opt_bag, hcol_opt_card⟩, ?_⟩
        · rw [hsum_some, Option.map_some, Nat.min_eq_right hs_le_cap]
        · intro col hcol_lt hcol_pre hcol_bag
          rw [subHappyEdges_node_decomp hV_all hi hVi_sub col]
          simp only [s, chOpts, List.map_map]
          have hsum_le : ∀ L : List ℕ, (∀ c ∈ L, c ∈ ch) →
              (L.map fun c =>
                (subHappyEdges x.graph (V c) (nodes.getD c ([], [])).1.toFinset col).card +
                (subHappyEdges x.graph
                  (nodes.getD c ([], [])).1.toFinset bag.toFinset col).card).sum ≤
              (L.map fun c =>
                (dpMHEChildBest x B bag (nodes.getD c ([], [])).1
                  (tables.getD (c - (i + 1)) []) code).getD 0).sum := by
            intro L
            induction L with
            | nil => intro _; exact Nat.zero_le _
            | cons c cs ihL =>
              intro hmem
              simp only [List.map_cons, List.sum_cons]
              have hc := hmem c List.mem_cons_self
              obtain ⟨mc, hmc_eq, _, hmc_opt⟩ := hchild_spec c hc
              have hVc_sub_Vi : V c ⊆ V i := fun u hu => by
                by_cases hub : u ∈ bag.toFinset
                · exact hbag_sub hub
                · have hsd : u ∈ V i \ bag.toFinset := by
                    rw [hVi_eq]
                    exact Finset.mem_biUnion.mpr
                      ⟨c, List.mem_toFinset.mpr hc, Finset.mem_sdiff.mpr ⟨hu, hub⟩⟩
                  exact (Finset.mem_sdiff.mp hsd).1
              have hhead := hmc_opt col (fun v hv => hcol_lt v (hVc_sub_Vi hv))
                (fun v hv => hcol_pre v (hVc_sub_Vi hv))
                (fun u hub _ => hcol_bag u hub)
              rw [hmc_eq, Option.getD_some]
              exact Nat.add_le_add hhead (ihL fun x hx => hmem x (List.mem_cons_of_mem _ hx))
          exact hsum_le ch fun _ h => h

private theorem dpMHE_correct {x : HappyColoringInstance} {B maxBag : ℕ} {nodes : List TDNode}
    (hL : 0 < x.numColors) (hB : x.numColors ^ maxBag ≤ B)
    (hvp : validPrecolors x = true) (hvalid : FlatTDValid x.graph nodes maxBag) :
    ∃ opt, dpMHE x B nodes = some opt ∧
      (x.target ≤ opt ↔ x ∈ MaxHappyEdges) := by
  classical
  obtain ⟨hpos, V, hV0, hV_all⟩ := hvalid
  have hvp' := (validPrecolors_eq_true_iff x).mp hvp
  have hinv := dpMHE_inv hL hB hvp V hV_all nodes.length le_rfl
  dsimp only at hinv
  set tables := (dpMHEStep x B nodes)^[nodes.length] []
  obtain ⟨htlen, hroot⟩ := hinv
  have h0 := hroot 0 hpos
  simp only [Nat.sub_self, zero_add] at h0
  set rootTbl := tables.headD []
  set rootBag := (nodes.getD 0 ([], [])).1
  have hrootTbl_eq : rootTbl = tables.getD 0 [] := by
    dsimp only [rootTbl]
    cases h : tables with
    | nil => rw [h] at htlen; simp at htlen; omega
    | cons a as => rfl
  rw [← hrootTbl_eq] at h0
  have hV0_sub : V 0 ⊆ x.graph.vertices.toFinset := hV0.subset
  have h0_sub := h0.2 hV0_sub
  obtain ⟨hrBag_nd, hrBag_le, hrBag_V, hrBag_sub, _, _, _, _, _, _⟩ := hV_all 0 hpos
  change rootBag.Nodup at hrBag_nd
  have hpow_root : powCapped x.numColors rootBag.length B = x.numColors ^ rootBag.length :=
    powCapped_eq_pow ((Nat.pow_le_pow_right hL hrBag_le).trans hB)
  -- Construct one valid coloring of `x` to guarantee `dpMHE x B nodes` is `some opt`.
  let baseCol : ℕ → ℕ := fun v =>
    match x.precolorAt v with
    | some pc => pc
    | none => 0
  have hbase_lt : ∀ v ∈ rootBag, baseCol v < x.numColors := fun v hv => by
    dsimp only [baseCol]
    cases hpc : x.precolorAt v with
    | none => exact hL
    | some pc => exact hvp'.2 v (hrBag_V v hv) pc hpc
  obtain ⟨code₀, hcode₀_lt, hcode₀_eq⟩ := exists_bagCode_of_coloring hL
    ((Nat.pow_le_pow_right hL hrBag_le).trans hB) baseCol hbase_lt
  have hcode₀_valid : bagCodeValid x B rootBag code₀ = true := by
    rw [bagCodeValid_eq_true_iff hrBag_nd]
    intro u hu pc hpc
    rw [hcode₀_eq u hu]
    simp [baseCol, hpc]
  obtain ⟨m₀, hm₀_get, _, _⟩ := (h0_sub code₀ hcode₀_lt).2 hcode₀_valid
  set rootCand := (List.range (powCapped x.numColors rootBag.length B)).map fun code =>
    (rootTbl.getD code none).map fun val =>
      val + bagNewHappyEdges x B [] rootBag code
  have hcand_ne : ∃ v, some v ∈ rootCand := by
    refine ⟨m₀ + bagNewHappyEdges x B [] rootBag code₀, ?_⟩
    refine List.mem_map.mpr ⟨code₀, List.mem_range.mpr (hpow_root.symm ▸ hcode₀_lt), ?_⟩
    simp only [hm₀_get, Option.map_some]
  cases hmax : maxOptionList rootCand with
  | none =>
    obtain ⟨v, hv⟩ := hcand_ne
    exact absurd (maxOptionList_eq_none_iff.mp hmax (some v) hv) (Option.some_ne_none v)
  | some opt =>
    obtain ⟨hopt_mem, hopt_ge⟩ := maxOptionList_eq_some_iff.mp hmax
    have hdp_eq : dpMHE x B nodes = some opt := hmax
    refine ⟨opt, hdp_eq, ?_⟩
    constructor
    · intro hle
      obtain ⟨code, hcode_rng, hcode_val⟩ := List.mem_map.mp hopt_mem
      have hcode_lt : code < x.numColors ^ rootBag.length :=
        hpow_root ▸ List.mem_range.mp hcode_rng
      cases hget : rootTbl.getD code none with
      | none => rw [hget] at hcode_val; cases hcode_val
      | some val =>
        rw [hget, Option.map_some, Option.some.injEq] at hcode_val
        have hcode_valid : bagCodeValid x B rootBag code = true := by
          cases hv : bagCodeValid x B rootBag code with
          | true => rfl
          | false =>
            have hnone := (h0_sub code hcode_lt).1 hv
            rw [hget] at hnone; cases hnone
        obtain ⟨m_c, hm_c_get, ⟨col, hcol_lt, hcol_pre, hcol_bag, hcol_card⟩, _⟩ :=
          (h0_sub code hcode_lt).2 hcode_valid
        have hval_eq : val = m_c := Option.some.inj (hget.symm.trans hm_c_get)
        let c : {v // v ∈ x.graph.vertices} → Fin x.numColors :=
          fun v => ⟨col v.1, hcol_lt v.1 (hV0.symm ▸ List.mem_toFinset.mpr v.2)⟩
        refine ⟨c, fun v pc hpc => hcol_pre v.1 (hV0.symm ▸ List.mem_toFinset.mpr v.2) pc hpc, ?_⟩
        have hcnt : happyEdgeCount x.graph.induced c = opt := by
          rw [card_subHappyEdges_root_eq c col (fun _ _ => rfl), ← hV0,
            subHappyEdges_root_split x.graph hrBag_sub col, hcol_card, ← hval_eq]
          have hbag_eq : bagNewHappyEdges x B [] rootBag code =
              (subHappyEdges x.graph rootBag.toFinset ∅ col).card := by
            have := bagNewHappyEdges_eq_card (parentBag := []) hrBag_nd hcol_bag
            simpa only [List.toFinset_nil] using this
          rw [← hbag_eq, hcode_val]
        omega
    · rintro ⟨c, hext, hcnt⟩
      let col : ℕ → ℕ := fun v => if hv : v ∈ x.graph.vertices then (c ⟨v, hv⟩).1 else 0
      have hcol_lt : ∀ v ∈ V 0, col v < x.numColors := fun v hv => by
        have hv' : v ∈ x.graph.vertices := List.mem_toFinset.mp (hV0 ▸ hv)
        simp only [col, hv', ↓reduceDIte]
        exact (c ⟨v, hv'⟩).2
      have hcol_pre : ∀ v ∈ V 0, ∀ pc, x.precolorAt v = some pc → col v = pc := by
        intro v hv pc hpc
        have hv' : v ∈ x.graph.vertices := List.mem_toFinset.mp (hV0 ▸ hv)
        simp only [col, hv', ↓reduceDIte]
        exact hext ⟨v, hv'⟩ pc hpc
      obtain ⟨code, hcode_lt, hcode_eq⟩ := exists_bagCode_of_coloring hL
        ((Nat.pow_le_pow_right hL hrBag_le).trans hB) col
        (fun u hu => hcol_lt u (hrBag_sub (List.mem_toFinset.mpr hu)))
      have hcode_valid : bagCodeValid x B rootBag code = true := by
        rw [bagCodeValid_eq_true_iff hrBag_nd]
        intro u hu pc hpc
        rw [hcode_eq u hu]
        exact hcol_pre u (hrBag_sub (List.mem_toFinset.mpr hu)) pc hpc
      obtain ⟨m_c, hm_c_get, _, hm_c_opt⟩ := (h0_sub code hcode_lt).2 hcode_valid
      have hsub_le := hm_c_opt col hcol_lt hcol_pre (fun u hu => (hcode_eq u hu).symm)
      have hbag_eq : bagNewHappyEdges x B [] rootBag code =
          (subHappyEdges x.graph rootBag.toFinset ∅ col).card := by
        have := bagNewHappyEdges_eq_card (parentBag := []) hrBag_nd
          (fun u hu => (hcode_eq u hu).symm)
        simpa only [List.toFinset_nil] using this
      have hcand_in : some (m_c + bagNewHappyEdges x B [] rootBag code) ∈ rootCand := by
        refine List.mem_map.mpr ⟨code, List.mem_range.mpr (hpow_root.symm ▸ hcode_lt), ?_⟩
        simp only [hm_c_get, Option.map_some]
      have hle_opt := hopt_ge _ hcand_in
      have htot : happyEdgeCount x.graph.induced c =
          (subHappyEdges x.graph (V 0) rootBag.toFinset col).card +
          (subHappyEdges x.graph rootBag.toFinset ∅ col).card := by
        rw [card_subHappyEdges_root_eq c col (fun v hv => by simp [col, hv]), ← hV0,
          subHappyEdges_root_split x.graph hrBag_sub col]
      omega

/-! ### 5. Soundness, completeness, and Theorem 1 (`MHE` half) -/

private theorem tryMHETreewidth_sound (x : HappyColoringInstance) (B : ℕ) (b : Bool)
    (h : tryMHETreewidth (x, B) = some b) : b = true ↔ x ∈ MaxHappyEdges := by
  rw [tryMHETreewidth_eq_ite] at h
  cases hvp : validPrecolors x with
  | false =>
    simp only [hvp, Bool.not_false, ↓reduceIte, Option.some.injEq] at h
    subst h
    refine ⟨fun hf => (by cases hf), fun hx => ?_⟩
    have := validPrecolors_of_mem_maxHappyEdges hx
    rw [hvp] at this
    cases this
  | true =>
    simp only [hvp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hemp : x.graph.vertices.isEmpty with
    | true =>
      simp only [hemp, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hnil : x.graph.vertices = [] := List.isEmpty_iff.mp hemp
      rw [decide_eq_true_eq]
      constructor
      · intro hk0
        refine ⟨fun v => False.elim (by simpa [hnil] using v.2),
          fun v => False.elim (by simpa [hnil] using v.2), by omega⟩
      · rintro ⟨c, _, hcnt⟩
        have hzero : happyEdgeCount x.graph.induced c = 0 := by
          rw [← card_happyEdges, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro e he
          induction e using Sym2.ind with
          | _ u _ => exact False.elim (by simpa [hnil] using u.2)
        omega
    | false =>
      simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hL0 : x.numColors = 0
      · simp only [hL0, decide_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hne : x.graph.vertices ≠ [] := fun hnil => by
          rw [hnil] at hemp; simp at hemp
        obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
        refine ⟨fun hf => (by cases hf), fun ⟨c, _, _⟩ => ?_⟩
        have := (c ⟨v, hv⟩).2
        omega
      · simp only [hL0, decide_false, Bool.false_eq_true, ↓reduceIte] at h
        cases hfind : (List.range B).find? fun w =>
            decide (powCapped 2 (3 * (w + 1) + 3) B ≤ B) &&
            decide (powCapped x.numColors (4 * (w + 1) + 3) B ≤ B) &&
            (buildTreeDecomp x.graph w B).isSome with
        | none => rw [hfind] at h; cases h
        | some w =>
          rw [hfind] at h
          dsimp only at h
          have hpred := List.find?_some (p := fun w =>
            decide (powCapped 2 (3 * (w + 1) + 3) B ≤ B) &&
            decide (powCapped x.numColors (4 * (w + 1) + 3) B ≤ B) &&
            (buildTreeDecomp x.graph w B).isSome) hfind
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
          cases htd : buildTreeDecomp x.graph w B with
          | none => rw [htd] at h; cases h
          | some nodes =>
            rw [htd] at h
            dsimp only at h
            have hvalid := buildTreeDecomp_sound htd
            have hpowB : x.numColors ^ (4 * (w + 1) + 3) ≤ B := powCapped_le_iff.mp hpred.1.2
            obtain ⟨opt, hopt, hiff⟩ := dpMHE_correct (Nat.pos_of_ne_zero hL0) hpowB hvp hvalid
            rw [hopt, Option.map_some, Option.some.injEq] at h
            rw [← h, decide_eq_true_eq]
            exact hiff

private theorem tryMHETreewidth_complete :
    ∃ F : ℕ → ℕ, ∀ x : HappyColoringInstance,
      ∃ B ≤ F (x.numColors + x.graph.induced.treewidth),
        (tryMHETreewidth (x, B)).isSome = true := by
  refine ⟨fun p => max (2 ^ (3 * (p + 1) + 3)) ((p + 1) ^ (4 * (p + 1) + 3)) + p + 1, fun x => ?_⟩
  set p := x.numColors + x.graph.induced.treewidth
  set M := max (2 ^ (3 * (p + 1) + 3)) ((p + 1) ^ (4 * (p + 1) + 3))
  set B := M + p + 1
  refine ⟨B, le_rfl, ?_⟩
  rw [tryMHETreewidth_eq_ite]
  cases hvp : validPrecolors x with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hemp : x.graph.vertices.isEmpty with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hL0 : x.numColors = 0
      · simp [hL0]
      · simp only [hL0, decide_false, Bool.false_eq_true, ↓reduceIte]
        set w := x.graph.induced.treewidth
        have hw_le_p : w ≤ p := Nat.le_add_left _ _
        have hL_le_p1 : x.numColors ≤ p + 1 := by omega
        have hw_lt_B : w < B := by omega
        have h2_le_M : 2 ^ (3 * (p + 1) + 3) ≤ M := le_max_left _ _
        have hL_le_M : (p + 1) ^ (4 * (p + 1) + 3) ≤ M := le_max_right _ _
        have h2pow : 2 ^ (3 * (w + 1) + 3) ≤ B := by
          have h1 : 2 ^ (3 * (w + 1) + 3) ≤ 2 ^ (3 * (p + 1) + 3) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hLpow : x.numColors ^ (4 * (w + 1) + 3) ≤ B := by
          have h1 : x.numColors ^ (4 * (w + 1) + 3) ≤ (p + 1) ^ (4 * (w + 1) + 3) :=
            Nat.pow_le_pow_left hL_le_p1 _
          have h2 : (p + 1) ^ (4 * (w + 1) + 3) ≤ (p + 1) ^ (4 * (p + 1) + 3) :=
            Nat.pow_le_pow_right (Nat.succ_pos p) (by omega)
          omega
        have htd_some : (buildTreeDecomp x.graph w B).isSome = true :=
          buildTreeDecomp_complete (SimpleGraph.hasTreewidthLe_treewidth x.graph.induced) h2pow
        have hw_pred : (decide (powCapped 2 (3 * (w + 1) + 3) B ≤ B) &&
            decide (powCapped x.numColors (4 * (w + 1) + 3) B ≤ B) &&
            (buildTreeDecomp x.graph w B).isSome) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, powCapped_le_iff]
          exact ⟨⟨h2pow, hLpow⟩, htd_some⟩
        cases hfind : (List.range B).find? fun w' =>
            decide (powCapped 2 (3 * (w' + 1) + 3) B ≤ B) &&
            decide (powCapped x.numColors (4 * (w' + 1) + 3) B ≤ B) &&
            (buildTreeDecomp x.graph w' B).isSome with
        | none =>
          have := List.find?_eq_none.mp hfind w (List.mem_range.mpr hw_lt_B)
          rw [hw_pred] at this
          exact absurd rfl this
        | some w' =>
          dsimp only
          have hpred' := List.find?_some (p := fun w' =>
            decide (powCapped 2 (3 * (w' + 1) + 3) B ≤ B) &&
            decide (powCapped x.numColors (4 * (w' + 1) + 3) B ≤ B) &&
            (buildTreeDecomp x.graph w' B).isSome) hfind
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred'
          obtain ⟨nodes, htd'⟩ := Option.isSome_iff_exists.mp hpred'.2
          rw [htd']
          dsimp only
          have hvalid := buildTreeDecomp_sound htd'
          have hpowB' : x.numColors ^ (4 * (w' + 1) + 3) ≤ B := powCapped_le_iff.mp hpred'.1.2
          obtain ⟨opt, hopt, _⟩ := dpMHE_correct (Nat.pos_of_ne_zero hL0) hpowB' hvp hvalid
          simp [hopt]

/-- `MaxHappyEdges` is fixed-parameter tractable when parameterized by total colors plus treewidth
(`x.numColors + x.graph.induced.treewidth`). -/
theorem maxHappyEdges_mem_FPT_colors_add_treewidth :
    MaxHappyEdges ∈ FPT encHappyColoringInstance fun x =>
      x.numColors + x.graph.induced.treewidth :=
  mem_FPT_of_polyTime_unaryBudget computableInPolyTime_tryMHETreewidth
    tryMHETreewidth_sound tryMHETreewidth_complete

/-- **Theorem 1 (Misra–Reddy `arXiv:1708.03853`, Section 3.1, `MHE` half)**:
`MaxHappyEdges` is fixed-parameter tractable when parameterized by `ℓ + w`, where `ℓ` is the number
of precolored colors (`x.numUsedColors`) and `w` is the treewidth of `x.graph.induced`. -/
theorem maxHappyEdges_mem_FPT_usedColors_add_treewidth :
    MaxHappyEdges ∈ FPT encHappyColoringInstance fun x =>
      x.numUsedColors + x.graph.induced.treewidth :=
  (FPTReducible.of_computableInPolyTime computableInPolyTime_compressPalette
    (h := fun k => k + 1) compressPalette_numColors_add_treewidth
    (fun x => (compressPalette_mem_MHE_iff x).symm)).mem_FPT
    maxHappyEdges_mem_FPT_colors_add_treewidth

end

end Papers.arxiv_1708_03853
