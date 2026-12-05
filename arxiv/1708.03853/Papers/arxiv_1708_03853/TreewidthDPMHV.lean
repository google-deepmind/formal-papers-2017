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
import Papers.arxiv_1708_03853.TreewidthDPMHVCore
import Papers.arxiv_1708_03853.TreewidthDecomp
import Papers.arxiv_1708_03853.TreewidthDecompCore

/-!
# Treewidth Dynamic Programming for `MaxHappyVertices` (Theorem 1, `MHV` Half)

Formalizes the `MaxHappyVertices` (`MHV`) half of Theorem 1 of Misra–Reddy (`arXiv:1708.03853`,
Section 3.1): `MaxHappyVertices` is fixed-parameter tractable when parameterized by `ℓ + w`, where
`ℓ` is the number of precolored colors (`x.numUsedColors`, and hence also `x.numColors`) and `w`
is the treewidth of `x.graph.induced`.

## Main results

* `Papers.«arxiv-1708.03853».maxHappyVertices_mem_FPT_colors_add_treewidth`
* `Papers.«arxiv-1708.03853».maxHappyVertices_mem_FPT_usedColors_add_treewidth`:
  **Theorem 1 (`MHV` half)**.

## References

* Neeldhara Misra, I. Vinod Reddy, *The Parameterized Complexity of Happy Colorings*,
  arXiv:1708.03853 (2017), Theorem 1 (Section 3.1).
-/
namespace Papers.arxiv_1708_03853

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### 2. Combinatorial happy-vertex semantics on `FlatTDValid` -/

private theorem list_getD_eq_getElem_mhv {α : Type*} (l : List α) (i : ℕ) (d : α)
    (hi : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem mhvColor_lt {x : HappyColoringInstance} {B : ℕ} {bag : List ℕ} {state u : ℕ}
    (hL : 0 < x.numColors) : mhvColor x B bag state u < x.numColors := by
  rw [mhvColor_eq_div_two]
  have hlt := bagColorAt_lt (B := B) (bag := bag) (code := state) (u := u)
    (by omega : 0 < 2 * x.numColors)
  omega

private theorem exists_mhvState {x : HappyColoringInstance} {B : ℕ} {bag : List ℕ}
    (hL : 0 < x.numColors) (hB : (2 * x.numColors) ^ bag.length ≤ B)
    (col : ℕ → ℕ) (want : ℕ → Bool) (hcol : ∀ u ∈ bag, col u < x.numColors) :
    ∃ state < (2 * x.numColors) ^ bag.length,
      (∀ u ∈ bag, mhvColor x B bag state u = col u) ∧
      (∀ u ∈ bag, mhvWant x B bag state u = want u) := by
  let f : ℕ → ℕ := fun u => 2 * col u + if want u then 1 else 0
  have hf : ∀ u ∈ bag, f u < 2 * x.numColors := fun u hu => by
    have := hcol u hu
    dsimp only [f]
    cases want u <;> simp <;> omega
  obtain ⟨state, hlt, hdig⟩ := exists_bagCode_of_coloring (by omega : 0 < 2 * x.numColors) hB f hf
  refine ⟨state, hlt, fun u hu => ?_, fun u hu => ?_⟩
  · rw [mhvColor_eq_div_two, hdig u hu]
    dsimp only [f]
    by_cases hwu : want u = true
    · simp only [hwu, ↓reduceIte]; omega
    · have hwf : want u = false := Bool.eq_false_iff.mpr hwu
      simp only [hwf, Bool.false_eq_true, ↓reduceIte]; omega
  · rw [mhvWant_eq_decide, hdig u hu]
    dsimp only [f]
    by_cases hwu : want u = true
    · simp [hwu]
    · simp [Bool.eq_false_iff.mpr hwu]

private theorem mhvStateValid_eq_true_iff {x : HappyColoringInstance} {B : ℕ} {bag : List ℕ}
    (hnd : bag.Nodup) {state : ℕ} :
    mhvStateValid x B bag state = true ↔
      ∀ u ∈ bag, ∀ pc, x.precolorAt u = some pc → mhvColor x B bag state u = pc := by
  rw [mhvStateValid_eq_all, List.all_eq_true]
  constructor
  · intro hall u hu pc hpc
    have hidx : bag.idxOf u < bag.length := List.idxOf_lt_length_of_mem hu
    have h := hall (bag.idxOf u) (List.mem_range.mpr hidx)
    rw [list_getD_eq_getElem_mhv _ _ _ hidx, List.getElem_idxOf hidx, hpc] at h
    exact of_decide_eq_true h
  · intro h d hd
    have hlt := List.mem_range.mp hd
    rw [list_getD_eq_getElem_mhv _ _ _ hlt]
    cases hpc : x.precolorAt bag[d] with
    | none => rfl
    | some pc =>
      simp only [decide_eq_true_eq]
      have hidx_eq : bag.idxOf bag[d] = d := hnd.idxOf_getElem d hlt
      have := h bag[d] (List.getElem_mem hlt) pc hpc
      rw [mhvColor_eq_div_two, bagColorAt_eq_bagDigit] at this
      rwa [hidx_eq] at this

private theorem dpMHVChildCompat_eq_true_iff {x : HappyColoringInstance} {B : ℕ}
    {parentBag : List ℕ} {parentState : ℕ} {childBag : List ℕ} {childState : ℕ} :
    dpMHVChildCompat x B parentBag parentState childBag childState = true ↔
      (∀ u ∈ parentBag, u ∈ childBag →
        mhvColor x B parentBag parentState u = mhvColor x B childBag childState u) ∧
      (∀ u ∈ parentBag, u ∈ childBag → mhvWant x B parentBag parentState u = true →
        mhvWant x B childBag childState u = true ∧
        ∀ w ∈ childBag, w ∉ parentBag → x.graph.toSimpleGraph.Adj u w →
          mhvColor x B childBag childState w = mhvColor x B childBag childState u) ∧
      (∀ v ∈ childBag, v ∉ parentBag → mhvWant x B childBag childState v = true →
        ∀ w ∈ childBag, x.graph.toSimpleGraph.Adj v w →
          mhvColor x B childBag childState w = mhvColor x B childBag childState v) := by
  rw [dpMHVChildCompat_eq_and]
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_true, List.any_eq_false, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun u hup huc => ?_, fun u hup huc hw => ?_, fun v hvc hvp hw w hwc hadj => ?_⟩
    · rcases h1 u hup with hnot | heq
      · exact absurd rfl (hnot u huc)
      · exact heq
    · have hleft : (mhvWant x B parentBag parentState u &&
          childBag.any fun v => decide (v = u)) = true := by
        simp only [hw, Bool.true_and, List.any_eq_true, decide_eq_true_eq]
        exact ⟨u, huc, rfl⟩
      rcases h2 u hup with hnot | ⟨hwc, hall⟩
      · rw [hleft] at hnot; cases hnot
      · refine ⟨hwc, fun w hwc' hwp hadj => ?_⟩
        rcases hall w hwc' with (⟨p, hp, rfl⟩ | hnotadj) | heq
        · exact absurd hp hwp
        · exact absurd ((Graph.adjBool_eq_true_iff _ _ _).mpr hadj) (by rw [hnotadj]; simp)
        · exact heq
    · have hleft : (mhvWant x B childBag childState v &&
          !(parentBag.any fun p => decide (p = v))) = true := by
        simp only [hw, Bool.true_and, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
        intro p hp heq; exact hvp (heq ▸ hp)
      rcases h3 v hvc with hnot | hall
      · rw [hleft] at hnot; cases hnot
      · rcases hall w hwc with hnotadj | heq
        · exact absurd ((Graph.adjBool_eq_true_iff _ _ _).mpr hadj) (by rw [hnotadj]; simp)
        · exact heq
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun u hup => ?_, fun u hup => ?_⟩, fun v hvc => ?_⟩
    · by_cases huc : u ∈ childBag
      · exact Or.inr (h1 u hup huc)
      · exact Or.inl fun v hv heq => huc (heq ▸ hv)
    · by_cases hboth : mhvWant x B parentBag parentState u = true ∧ u ∈ childBag
      · obtain ⟨hwc, hall⟩ := h2 u hup hboth.2 hboth.1
        right
        refine ⟨hwc, fun w hwc' => ?_⟩
        by_cases hwp : w ∈ parentBag
        · exact Or.inl (Or.inl ⟨w, hwp, rfl⟩)
        · by_cases hadj : x.graph.toSimpleGraph.Adj u w
          · exact Or.inr (hall w hwc' hwp hadj)
          · left; right
            cases hb : x.graph.adjBool u w with
            | false => rfl
            | true => exact absurd ((Graph.adjBool_eq_true_iff _ _ _).mp hb) hadj
      · left
        cases hw : mhvWant x B parentBag parentState u with
        | false => rfl
        | true =>
          have huc : u ∉ childBag := fun h => hboth ⟨hw, h⟩
          simp only [Bool.true_and, List.any_eq_false, decide_eq_true_eq]
          intro v hv heq; exact huc (heq ▸ hv)
    · by_cases hboth : mhvWant x B childBag childState v = true ∧ v ∉ parentBag
      · right
        intro w hwc
        by_cases hadj : x.graph.toSimpleGraph.Adj v w
        · exact Or.inr (h3 v hvc hboth.2 hboth.1 w hwc hadj)
        · left
          cases hb : x.graph.adjBool v w with
          | false => rfl
          | true => exact absurd ((Graph.adjBool_eq_true_iff _ _ _).mp hb) hadj
      · left
        cases hw : mhvWant x B childBag childState v with
        | false => rfl
        | true =>
          have hvp : v ∈ parentBag := by
            by_contra hn; exact hboth ⟨hw, hn⟩
          simp only [Bool.true_and, Bool.not_eq_false', List.any_eq_true, decide_eq_true_eq]
          exact ⟨v, hvp, rfl⟩

private noncomputable def subHappyVerts (G : Graph) (W Bset : Finset ℕ) (col : ℕ → ℕ) :
    Finset ℕ := by
  classical
  exact (W \ Bset).filter fun v => ∀ u ∈ W, G.toSimpleGraph.Adj v u → col u = col v

private theorem mem_subHappyVerts {G : Graph} {W Bset : Finset ℕ} {col : ℕ → ℕ} {v : ℕ} :
    v ∈ subHappyVerts G W Bset col ↔
      v ∈ W ∧ v ∉ Bset ∧ ∀ u ∈ W, G.toSimpleGraph.Adj v u → col u = col v := by
  classical
  unfold subHappyVerts
  simp only [Finset.mem_filter, Finset.mem_sdiff, and_assoc]

private theorem subHappyVerts_congr {G : Graph} {W Bset : Finset ℕ} {c₁ c₂ : ℕ → ℕ}
    (hc : ∀ u ∈ W, c₁ u = c₂ u) :
    subHappyVerts G W Bset c₁ = subHappyVerts G W Bset c₂ := by
  ext v
  simp only [mem_subHappyVerts]
  constructor
  · rintro ⟨hv, hnb, hall⟩
    exact ⟨hv, hnb, fun u hu hadj => by rw [← hc u hu, ← hc v hv]; exact hall u hu hadj⟩
  · rintro ⟨hv, hnb, hall⟩
    exact ⟨hv, hnb, fun u hu hadj => by rw [hc u hu, hc v hv]; exact hall u hu hadj⟩

private theorem card_subHappyVerts_le_length {x : HappyColoringInstance} {W Bset : Finset ℕ}
    (hW : W ⊆ x.graph.vertices.toFinset) (col : ℕ → ℕ) :
    (subHappyVerts x.graph W Bset col).card ≤ x.graph.vertices.length := by
  classical
  have h1 : (subHappyVerts x.graph W Bset col).card ≤ (W \ Bset).card := Finset.card_filter_le _ _
  have h2 : (W \ Bset).card ≤ W.card := Finset.card_le_card Finset.sdiff_subset
  have h3 : W.card ≤ x.graph.vertices.length :=
    (Finset.card_le_card hW).trans (List.toFinset_card_le _)
  exact (h1.trans h2).trans h3

private theorem card_subHappyVerts_root_eq {G : Graph} {L : ℕ}
    (c : {v // v ∈ G.vertices} → Fin L) (col : ℕ → ℕ)
    (hcol : ∀ v (hv : v ∈ G.vertices), col v = (c ⟨v, hv⟩).1) :
    happyVertexCount G.induced c = (subHappyVerts G G.vertices.toFinset ∅ col).card := by
  classical
  rw [← card_happyVertices]
  refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
  · intro v hv
    rw [mem_happyVertices] at hv
    rw [mem_subHappyVerts]
    refine ⟨List.mem_toFinset.mpr v.2, Finset.notMem_empty _, fun u hu hadj => ?_⟩
    have hu' := List.mem_toFinset.mp hu
    rw [hcol u hu', hcol v.1 v.2]
    exact congrArg Fin.val (hv ⟨u, hu'⟩ (Graph.induced_adj.mpr hadj))
  · intro v₁ _ v₂ _ h
    exact Subtype.ext h
  · intro v hv
    obtain ⟨hvG, _, hall⟩ := mem_subHappyVerts.mp hv
    have hv' := List.mem_toFinset.mp hvG
    refine ⟨⟨v, hv'⟩, ?_, rfl⟩
    rw [mem_happyVertices]
    intro u hadj
    have heq := hall u.1 (List.mem_toFinset.mpr u.2) (Graph.induced_adj.mp hadj)
    rw [hcol u.1 u.2, hcol v hv'] at heq
    exact Fin.ext heq

private def MHVConsistent (x : HappyColoringInstance) (B : ℕ) (Vi : Finset ℕ)
    (bag : List ℕ) (state : ℕ) (col : ℕ → ℕ) : Prop :=
  (∀ v ∈ Vi, col v < x.numColors) ∧
  (∀ v ∈ Vi, ∀ pc, x.precolorAt v = some pc → col v = pc) ∧
  (∀ u ∈ bag, col u = mhvColor x B bag state u) ∧
  (∀ u ∈ bag, mhvWant x B bag state u = true →
    ∀ w ∈ Vi \ bag.toFinset, x.graph.toSimpleGraph.Adj u w → col w = col u)

private theorem bagNewHappyVerts_eq_card {x : HappyColoringInstance} {B : ℕ}
    {parentBag childBag : List ℕ} (hnd : childBag.Nodup) {childState : ℕ} :
    bagNewHappyVerts x B parentBag childBag childState =
      ((childBag.toFinset \ parentBag.toFinset).filter fun v =>
        mhvWant x B childBag childState v = true).card := by
  classical
  rw [bagNewHappyVerts_eq_length, ← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext v
  simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, Finset.mem_sdiff,
    Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
  constructor
  · rintro ⟨hvc, hnotp, hwant⟩
    exact ⟨⟨hvc, fun hvp => hnotp v hvp rfl⟩, hwant⟩
  · rintro ⟨⟨hvc, hnotp⟩, hwant⟩
    exact ⟨hvc, fun p hp heq => hnotp (heq ▸ hp), hwant⟩

private noncomputable def newBagHappyVerts (G : Graph) (subV cBag bag : Finset ℕ)
    (col : ℕ → ℕ) : Finset ℕ := by
  classical exact (cBag \ bag).filter fun v => ∀ u ∈ subV, G.toSimpleGraph.Adj v u → col u = col v

private theorem subHappyVerts_node_decomp {G : Graph} {nodes : List TDNode} {maxBag : ℕ}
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
    (subHappyVerts G (V i) bag.toFinset col).card =
      (ch.map fun c =>
        let cBag := (nodes.getD c ([], [])).1
        (subHappyVerts G (V c) cBag.toFinset col).card +
        (newBagHappyVerts G (V c) cBag.toFinset bag.toFinset col).card).sum := by
  classical
  dsimp only
  unfold newBagHappyVerts
  set bag := (nodes.getD i ([], [])).1
  set ch := (nodes.getD i ([], [])).2
  obtain ⟨_, _, _, hbag_sub, hch_nd, hch_lt, hch_disj, hVi_eq, hch_inter, hch_sep⟩ := hV_all i hi
  let piece : ℕ → Finset ℕ := fun c =>
    let cBag := (nodes.getD c ([], [])).1
    subHappyVerts G (V c) cBag.toFinset col ∪
    ((cBag.toFinset \ bag.toFinset).filter fun v =>
      ∀ u ∈ V c, G.toSimpleGraph.Adj v u → col u = col v)
  have hVc_sub_Vi : ∀ c ∈ ch, V c ⊆ V i := fun c hc u hu => by
    by_cases hub : u ∈ bag.toFinset
    · exact hbag_sub hub
    · have hsd : u ∈ V i \ bag.toFinset := by
        rw [hVi_eq]
        exact Finset.mem_biUnion.mpr
          ⟨c, List.mem_toFinset.mpr hc, Finset.mem_sdiff.mpr ⟨hu, hub⟩⟩
      exact (Finset.mem_sdiff.mp hsd).1
  have hpiece_sub : ∀ c ∈ ch, piece c ⊆ V c \ bag.toFinset := by
    intro c hc v hv
    have hcBag_sub := (hV_all c (hch_lt c hc).2).2.2.2.1
    rcases Finset.mem_union.mp hv with h1 | h2
    · obtain ⟨hvc, hnotbc, _⟩ := mem_subHappyVerts.mp h1
      exact Finset.mem_sdiff.mpr ⟨hvc, fun hvb =>
        hnotbc (hch_inter c hc (Finset.mem_inter.mpr ⟨hvc, hvb⟩))⟩
    · obtain ⟨hvbc, hnotb⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1
      exact Finset.mem_sdiff.mpr ⟨hcBag_sub hvbc, hnotb⟩
  have hunion : subHappyVerts G (V i) bag.toFinset col = ch.toFinset.biUnion piece := by
    ext v
    rw [Finset.mem_biUnion, mem_subHappyVerts]
    constructor
    · rintro ⟨hvi, hnotb, hall⟩
      have hsd : v ∈ V i \ bag.toFinset := Finset.mem_sdiff.mpr ⟨hvi, hnotb⟩
      rw [hVi_eq, Finset.mem_biUnion] at hsd
      obtain ⟨c, hc, hv_c⟩ := hsd
      have hc' := List.mem_toFinset.mp hc
      have hvc := (Finset.mem_sdiff.mp hv_c).1
      refine ⟨c, hc, ?_⟩
      by_cases hvbc : v ∈ (nodes.getD c ([], [])).1.toFinset
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hvbc, hnotb⟩, fun u hu hadj =>
            hall u (hVc_sub_Vi c hc' hu) hadj⟩)
      · refine Finset.mem_union_left _ (mem_subHappyVerts.mpr ⟨hvc, hvbc, fun u hu hadj =>
          hall u (hVc_sub_Vi c hc' hu) hadj⟩)
    · rintro ⟨c, hc, hv⟩
      have hc' := List.mem_toFinset.mp hc
      have hv_sd := hpiece_sub c hc' hv
      have hvc := (Finset.mem_sdiff.mp hv_sd).1
      have hnotb := (Finset.mem_sdiff.mp hv_sd).2
      have hall_c : ∀ u ∈ V c, G.toSimpleGraph.Adj v u → col u = col v := by
        rcases Finset.mem_union.mp hv with h1 | h2
        · exact (mem_subHappyVerts.mp h1).2.2
        · exact (Finset.mem_filter.mp h2).2
      refine ⟨hVc_sub_Vi c hc' hvc, hnotb, fun u huVi hadj => ?_⟩
      have huG : u ∈ G.vertices := List.mem_toFinset.mp (hVi_sub huVi)
      exact hall_c u (hch_sep c hc' v hv_sd u huG hadj) hadj
  have hpw_disj : Set.PairwiseDisjoint (ch.toFinset : Set ℕ) piece := by
    intro c₁ hc₁ c₂ hc₂ hne
    have hc₁' := List.mem_toFinset.mp (Finset.mem_coe.mp hc₁)
    have hc₂' := List.mem_toFinset.mp (Finset.mem_coe.mp hc₂)
    exact (hch_disj c₁ hc₁' c₂ hc₂' hne).mono (hpiece_sub c₁ hc₁') (hpiece_sub c₂ hc₂')
  have hpiece_card : ∀ c ∈ ch.toFinset, (piece c).card =
      (subHappyVerts G (V c) (nodes.getD c ([], [])).1.toFinset col).card +
      (((nodes.getD c ([], [])).1.toFinset \ bag.toFinset).filter fun v =>
        ∀ u ∈ V c, G.toSimpleGraph.Adj v u → col u = col v).card := by
    intro c _
    refine Finset.card_union_of_disjoint ?_
    rw [Finset.disjoint_left]
    intro v h1 h2
    exact (mem_subHappyVerts.mp h1).2.1 (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1
  rw [hunion, Finset.card_biUnion hpw_disj, Finset.sum_congr rfl hpiece_card]
  rw [List.sum_toFinset _ hch_nd]

/-! ### 3. Correctness of bottom-up `dpMHV` on `FlatTDValid` -/

private theorem dpMHV_inv {x : HappyColoringInstance} {B maxBag : ℕ} {nodes : List TDNode}
    (hL : 0 < x.numColors) (hB : (2 * x.numColors) ^ maxBag ≤ B)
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
      let tables := (dpMHVStep x B nodes)^[t] []
      tables.length = t ∧
      ∀ k < t,
        let i := nodes.length - t + k
        let bag := (nodes.getD i ([], [])).1
        (tables.getD k []).length = (2 * x.numColors) ^ bag.length ∧
        (V i ⊆ x.graph.vertices.toFinset →
          ∀ state < (2 * x.numColors) ^ bag.length,
            (∀ m, (tables.getD k []).getD state none = some m →
              ∃ col, MHVConsistent x B (V i) bag state col ∧
                m ≤ (subHappyVerts x.graph (V i) bag.toFinset col).card) ∧
            (∀ col, MHVConsistent x B (V i) bag state col →
              ∃ m, (tables.getD k []).getD state none = some m ∧
                (subHappyVerts x.graph (V i) bag.toFinset col).card ≤ m)) := by
  classical
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ t ih =>
    intro ht
    dsimp only
    rw [Function.iterate_succ_apply']
    set tables := (dpMHVStep x B nodes)^[t] []
    obtain ⟨htlen, hih⟩ := ih (Nat.le_of_succ_le ht)
    rw [dpMHVStep_eq_cons]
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
      have hL2 : 0 < 2 * x.numColors := by omega
      have hpow_bag : powCapped (2 * x.numColors) bag.length B =
          (2 * x.numColors) ^ bag.length :=
        powCapped_eq_pow ((Nat.pow_le_pow_right hL2 hbag_le).trans hB)
      have htbl_len : (dpMHVNodeTable x B nodes tables).length =
          (2 * x.numColors) ^ bag.length := by
        rw [dpMHVNodeTable_eq_map]
        dsimp only
        rw [hi_eq, List.length_map, List.length_range]
        exact hpow_bag
      refine ⟨htbl_len, fun hVi_sub state hstate => ?_⟩
      have hVc_sub_Vi : ∀ c ∈ ch, V c ⊆ V i := fun c hc u hu => by
        by_cases hub : u ∈ bag.toFinset
        · exact hbag_sub hub
        · have hsd : u ∈ V i \ bag.toFinset := by
            rw [hVi_eq]
            exact Finset.mem_biUnion.mpr
              ⟨c, List.mem_toFinset.mpr hc, Finset.mem_sdiff.mpr ⟨hu, hub⟩⟩
          exact (Finset.mem_sdiff.mp hsd).1
      have hget_state : (dpMHVNodeTable x B nodes tables).getD state none =
          if mhvStateValid x B bag state then
            (sumOptionList (ch.map fun c =>
              let cNode := nodes.getD c ([], [])
              let cTbl := tables.getD (c - (i + 1)) []
              dpMHVChildBest x B bag cNode.1 cTbl state)).map (min x.graph.vertices.length)
          else none := by
        rw [dpMHVNodeTable_eq_map]
        dsimp only
        rw [hi_eq, list_getD_eq_getElem_mhv _ _ _
          (by rw [List.length_map, List.length_range]; exact hpow_bag.symm ▸ hstate)]
        simp only [List.getElem_map, List.getElem_range]
        rfl
      constructor
      · -- Attainability (`some m → ∃ col, MHVConsistent ∧ m ≤ card`)
        intro m hm
        rw [hget_state] at hm
        cases hval : mhvStateValid x B bag state with
        | false => rw [hval] at hm; simp at hm
        | true =>
          rw [hval] at hm
          simp only [↓reduceIte] at hm
          set chOpts := ch.map fun c =>
            let cNode := nodes.getD c ([], [])
            let cTbl := tables.getD (c - (i + 1)) []
            dpMHVChildBest x B bag cNode.1 cTbl state
          cases hsum : sumOptionList chOpts with
          | none => rw [hsum] at hm; cases hm
          | some s =>
            rw [hsum, Option.map_some, Option.some.injEq] at hm
            obtain ⟨hall_some, hs_eq⟩ := sumOptionList_eq_some_iff.mp hsum
            have hcode_pre := (mhvStateValid_eq_true_iff hbag_nd).mp hval
            -- Extract optimal witness coloring `col_c` for each child `c ∈ ch`.
            have hchild_ex : ∀ c ∈ ch,
                let cBag := (nodes.getD c ([], [])).1
                let cTbl := tables.getD (c - (i + 1)) []
                ∃ mc, dpMHVChildBest x B bag cBag cTbl state = some mc ∧
                  ∃ colc : ℕ → ℕ,
                    (∀ v ∈ V c, colc v < x.numColors) ∧
                    (∀ v ∈ V c, ∀ pc, x.precolorAt v = some pc → colc v = pc) ∧
                    (∀ u ∈ bag, u ∈ cBag → colc u = mhvColor x B bag state u) ∧
                    (∀ u ∈ bag, mhvWant x B bag state u = true →
                      ∀ w ∈ V c \ bag.toFinset, x.graph.toSimpleGraph.Adj u w →
                        colc w = colc u) ∧
                    mc ≤ (subHappyVerts x.graph (V c) cBag.toFinset colc).card +
                      ((cBag.toFinset \ bag.toFinset).filter fun v =>
                        ∀ u ∈ V c, x.graph.toSimpleGraph.Adj v u → colc u = colc v).card := by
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
              obtain ⟨hcBag_nd, hcBag_le, _, hcBag_sub, _, _, _, _, _, _⟩ := hV_all c hc_lt
              have hpow_cBag : powCapped (2 * x.numColors) cBag.length B =
                  (2 * x.numColors) ^ cBag.length :=
                powCapped_eq_pow ((Nat.pow_le_pow_right hL2 hcBag_le).trans hB)
              have hmem_opt : dpMHVChildBest x B bag cBag cTbl state ∈ chOpts :=
                List.mem_map.mpr ⟨c, hc, rfl⟩
              obtain ⟨mc, hmc_eq⟩ := Option.isSome_iff_exists.mp (hall_some _ hmem_opt)
              obtain ⟨hmc_mem, _⟩ := maxOptionList_eq_some_iff.mp hmc_eq
              obtain ⟨cs, hcs_rng, hcs_val⟩ := List.mem_map.mp hmc_mem
              have hcs_lt : cs < (2 * x.numColors) ^ cBag.length :=
                hpow_cBag ▸ List.mem_range.mp hcs_rng
              cases hcomp : dpMHVChildCompat x B bag state cBag cs with
              | false => simp [hcomp] at hcs_val
              | true =>
                simp only [hcomp, ↓reduceIte] at hcs_val
                cases hget : cTbl.getD cs none with
                | none => rw [hget] at hcs_val; cases hcs_val
                | some val =>
                  rw [hget, Option.map_some, Option.some.injEq] at hcs_val
                  obtain ⟨colc, ⟨hcolc_lt, hcolc_pre, hcolc_bag, hcolc_want⟩, hval_le⟩ :=
                    (hcih.2 ((hVc_sub_Vi c hc).trans hVi_sub) cs hcs_lt).1 val hget
                  obtain ⟨hc_agr, hc_prop, hc_new⟩ := dpMHVChildCompat_eq_true_iff.mp hcomp
                  refine ⟨mc, hmc_eq, colc, hcolc_lt, hcolc_pre, ?_, ?_, ?_⟩
                  · intro u hub huc
                    rw [hcolc_bag u huc, ← hc_agr u hub huc]
                  · intro u hub hwant w hw hadj
                    have hwVc := (Finset.mem_sdiff.mp hw).1
                    have hwnotb := (Finset.mem_sdiff.mp hw).2
                    have huG : u ∈ x.graph.vertices := hbag_V u hub
                    have huVc : u ∈ V c := hch_sep c hc w hw u huG hadj.symm
                    have hucBag : u ∈ cBag := List.mem_toFinset.mp
                      (hch_inter c hc (Finset.mem_inter.mpr ⟨huVc, List.mem_toFinset.mpr hub⟩))
                    obtain ⟨huwc, hu_bag_nbr⟩ := hc_prop u hub hucBag hwant
                    by_cases hwbc : w ∈ cBag
                    · rw [hcolc_bag w hwbc, hcolc_bag u hucBag]
                      exact hu_bag_nbr w hwbc (fun h => hwnotb (List.mem_toFinset.mpr h)) hadj
                    · exact hcolc_want u hucBag huwc w
                        (Finset.mem_sdiff.mpr ⟨hwVc, fun h => hwbc (List.mem_toFinset.mp h)⟩) hadj
                  · have hnew_le : bagNewHappyVerts x B bag cBag cs ≤
                        ((cBag.toFinset \ bag.toFinset).filter fun v =>
                          ∀ u ∈ V c, x.graph.toSimpleGraph.Adj v u → colc u = colc v).card := by
                      rw [bagNewHappyVerts_eq_card hcBag_nd]
                      refine Finset.card_le_card fun v hv => ?_
                      obtain ⟨hvsd, hvwant⟩ := Finset.mem_filter.mp hv
                      obtain ⟨hvbc, hvnotb⟩ := Finset.mem_sdiff.mp hvsd
                      have hvbc' := List.mem_toFinset.mp hvbc
                      have hvnotb' : v ∉ bag := fun h => hvnotb (List.mem_toFinset.mpr h)
                      refine Finset.mem_filter.mpr ⟨hvsd, fun u huVc hadj => ?_⟩
                      by_cases hubc : u ∈ cBag
                      · rw [hcolc_bag u hubc, hcolc_bag v hvbc']
                        exact hc_new v hvbc' hvnotb' hvwant u hubc hadj
                      · exact hcolc_want v hvbc' hvwant u
                          (Finset.mem_sdiff.mpr ⟨huVc, fun h => hubc (List.mem_toFinset.mp h)⟩) hadj
                    have hmc_le : mc ≤ val + bagNewHappyVerts x B bag cBag cs := by
                      rw [← hcs_val]; exact Nat.min_le_right _ _
                    change val ≤ (subHappyVerts x.graph (V c) cBag.toFinset colc).card at hval_le
                    omega
            choose mc hmc_eq hcolc_ex using hchild_ex
            choose colc hcolc_lt hcolc_pre hcolc_agr hcolc_want hcolc_le using hcolc_ex
            let col : ℕ → ℕ := fun v =>
              if v ∈ bag then mhvColor x B bag state v
              else if h : ∃ c, ∃ hc : c ∈ ch, v ∈ V c \ bag.toFinset then
                colc (Classical.choose h) (Classical.choose (Classical.choose_spec h)) v
              else 0
            have hcol_bag : ∀ u ∈ bag, col u = mhvColor x B bag state u := fun u hu => by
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
            have hcons : MHVConsistent x B (V i) bag state col := by
              refine ⟨?_, ?_, hcol_bag, ?_⟩
              · intro v hv
                by_cases hvb : v ∈ bag
                · rw [hcol_bag v hvb]; exact mhvColor_lt hL
                · have hsd : v ∈ V i \ bag.toFinset :=
                    Finset.mem_sdiff.mpr ⟨hv, fun h => hvb (List.mem_toFinset.mp h)⟩
                  rw [hVi_eq, Finset.mem_biUnion] at hsd
                  obtain ⟨c, hc, hvc⟩ := hsd
                  have hc' := List.mem_toFinset.mp hc
                  rw [hcol_agree_child c hc' v (Finset.mem_sdiff.mp hvc).1]
                  exact hcolc_lt c hc' v (Finset.mem_sdiff.mp hvc).1
              · intro v hv pc hpc
                by_cases hvb : v ∈ bag
                · rw [hcol_bag v hvb]; exact hcode_pre v hvb pc hpc
                · have hsd : v ∈ V i \ bag.toFinset :=
                    Finset.mem_sdiff.mpr ⟨hv, fun h => hvb (List.mem_toFinset.mp h)⟩
                  rw [hVi_eq, Finset.mem_biUnion] at hsd
                  obtain ⟨c, hc, hvc⟩ := hsd
                  have hc' := List.mem_toFinset.mp hc
                  rw [hcol_agree_child c hc' v (Finset.mem_sdiff.mp hvc).1]
                  exact hcolc_pre c hc' v (Finset.mem_sdiff.mp hvc).1 pc hpc
              · intro u hub hwant w hw hadj
                rw [hVi_eq, Finset.mem_biUnion] at hw
                obtain ⟨c, hc, hwc⟩ := hw
                have hc' := List.mem_toFinset.mp hc
                have huVc : u ∈ V c := hch_sep c hc' w hwc u (hbag_V u hub) hadj.symm
                rw [hcol_agree_child c hc' w (Finset.mem_sdiff.mp hwc).1,
                  hcol_agree_child c hc' u huVc]
                exact hcolc_want c hc' u hub hwant w hwc hadj
            refine ⟨col, hcons, ?_⟩
            have hm_le_s : m ≤ s := by rw [← hm]; exact Nat.min_le_right _ _
            have hs_le : s ≤ (subHappyVerts x.graph (V i) bag.toFinset col).card := by
              rw [subHappyVerts_node_decomp hV_all hi hVi_sub col, ← hs_eq]
              unfold newBagHappyVerts
              simp only [chOpts, List.map_map]
              have hsum_le : ∀ L : List ℕ, (∀ c ∈ L, c ∈ ch) →
                  (L.map fun c =>
                    (dpMHVChildBest x B bag (nodes.getD c ([], [])).1
                      (tables.getD (c - (i + 1)) []) state).getD 0).sum ≤
                  (L.map fun c =>
                    (subHappyVerts x.graph (V c) (nodes.getD c ([], [])).1.toFinset col).card +
                    (((nodes.getD c ([], [])).1.toFinset \ bag.toFinset).filter fun v =>
                      ∀ u ∈ V c, x.graph.toSimpleGraph.Adj v u → col u = col v).card).sum := by
                intro L
                induction L with
                | nil => intro _; exact Nat.zero_le _
                | cons c cs ihL =>
                  intro hmem
                  simp only [List.map_cons, List.sum_cons]
                  have hc := hmem c List.mem_cons_self
                  rw [hmc_eq c hc, Option.getD_some]
                  have hsub_eq :
                      subHappyVerts x.graph (V c) (nodes.getD c ([], [])).1.toFinset col =
                      subHappyVerts x.graph (V c) (nodes.getD c ([], [])).1.toFinset (colc c hc) :=
                    subHappyVerts_congr (hcol_agree_child c hc)
                  have hfilt_eq :
                      ((nodes.getD c ([], [])).1.toFinset \ bag.toFinset).filter
                        (fun v => ∀ u ∈ V c, x.graph.toSimpleGraph.Adj v u → col u = col v) =
                      ((nodes.getD c ([], [])).1.toFinset \ bag.toFinset).filter
                        (fun v => ∀ u ∈ V c, x.graph.toSimpleGraph.Adj v u →
                          colc c hc u = colc c hc v) := by
                    ext v
                    simp only [Finset.mem_filter, Finset.mem_sdiff]
                    constructor
                    · rintro ⟨⟨hvbc, hvnb⟩, hall⟩
                      have hvVc := (hV_all c (hch_lt c hc).2).2.2.2.1 hvbc
                      refine ⟨⟨hvbc, hvnb⟩, fun u hu hadj => ?_⟩
                      rw [← hcol_agree_child c hc u hu, ← hcol_agree_child c hc v hvVc]
                      exact hall u hu hadj
                    · rintro ⟨⟨hvbc, hvnb⟩, hall⟩
                      have hvVc := (hV_all c (hch_lt c hc).2).2.2.2.1 hvbc
                      refine ⟨⟨hvbc, hvnb⟩, fun u hu hadj => ?_⟩
                      rw [hcol_agree_child c hc u hu, hcol_agree_child c hc v hvVc]
                      exact hall u hu hadj
                  rw [hsub_eq, hfilt_eq]
                  exact Nat.add_le_add (hcolc_le c hc)
                    (ihL fun y hy => hmem y (List.mem_cons_of_mem _ hy))
              exact hsum_le ch fun _ h => h
            exact hm_le_s.trans hs_le
      · -- Optimality (`MHVConsistent col → ∃ m, getD = some m ∧ card ≤ m`)
        intro col ⟨hcol_lt, hcol_pre, hcol_bag, hcol_want⟩
        have hval : mhvStateValid x B bag state = true := by
          rw [mhvStateValid_eq_true_iff hbag_nd]
          intro u hu pc hpc
          rw [← hcol_bag u hu]
          exact hcol_pre u (hbag_sub (List.mem_toFinset.mpr hu)) pc hpc
        rw [hget_state, hval]
        simp only [↓reduceIte]
        -- For each child `c ∈ ch`, construct compatible `childState` achieving `col`'s score.
        have hchild_opt : ∀ c ∈ ch,
            let cBag := (nodes.getD c ([], [])).1
            let cTbl := tables.getD (c - (i + 1)) []
            ∃ mc, dpMHVChildBest x B bag cBag cTbl state = some mc ∧
              (subHappyVerts x.graph (V c) cBag.toFinset col).card +
                ((cBag.toFinset \ bag.toFinset).filter fun v =>
                  ∀ u ∈ V c, x.graph.toSimpleGraph.Adj v u → col u = col v).card ≤ mc := by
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
          obtain ⟨hcBag_nd, hcBag_le, _, hcBag_sub, _, _, _, _, _, _⟩ := hV_all c hc_lt
          have hpow_cBag : powCapped (2 * x.numColors) cBag.length B =
              (2 * x.numColors) ^ cBag.length :=
            powCapped_eq_pow ((Nat.pow_le_pow_right hL2 hcBag_le).trans hB)
          let cWant : ℕ → Bool := fun v =>
            if v ∈ bag then decide (∀ w ∈ V c \ cBag.toFinset, x.graph.toSimpleGraph.Adj v w →
              col w = col v)
            else decide (∀ w ∈ V c, x.graph.toSimpleGraph.Adj v w → col w = col v)
          obtain ⟨cs, hcs_lt, hcs_col, hcs_want⟩ := exists_mhvState hL
            ((Nat.pow_le_pow_right hL2 hcBag_le).trans hB) col cWant
            (fun u hu => hcol_lt u (hVc_sub_Vi c hc (hcBag_sub (List.mem_toFinset.mpr hu))))
          have hcons_c : MHVConsistent x B (V c) cBag cs col := by
            refine ⟨fun v hv => hcol_lt v (hVc_sub_Vi c hc hv),
              fun v hv => hcol_pre v (hVc_sub_Vi c hc hv),
              fun u hu => (hcs_col u hu).symm, fun u hu hwant w hw hadj => ?_⟩
            rw [hcs_want u hu] at hwant
            dsimp only [cWant] at hwant
            split_ifs at hwant
            · exact of_decide_eq_true hwant w hw hadj
            · exact of_decide_eq_true hwant w (Finset.mem_sdiff.mp hw).1 hadj
          obtain ⟨val, hval_get, hval_ge⟩ :=
            (hcih.2 ((hVc_sub_Vi c hc).trans hVi_sub) cs hcs_lt).2 col hcons_c
          have hcomp : dpMHVChildCompat x B bag state cBag cs = true := by
            rw [dpMHVChildCompat_eq_true_iff]
            refine ⟨fun u hub huc => by rw [hcs_col u huc, hcol_bag u hub],
              fun u hub huc hwant => ?_, fun v hvc hvnotb hwant w hwc hadj => ?_⟩
            · refine ⟨?_, fun w hwc hwnotb hadj => ?_⟩
              · rw [hcs_want u huc]
                simp only [cWant, hub, ↓reduceIte, decide_eq_true_eq]
                intro w hw hadj
                have hw_sd : w ∈ V i \ bag.toFinset := by
                  have hwVc := (Finset.mem_sdiff.mp hw).1
                  have hwnotbc := (Finset.mem_sdiff.mp hw).2
                  have hwnotb : w ∉ bag.toFinset := fun hwb =>
                    hwnotbc (hch_inter c hc (Finset.mem_inter.mpr ⟨hwVc, hwb⟩))
                  exact Finset.mem_sdiff.mpr ⟨hVc_sub_Vi c hc hwVc, hwnotb⟩
                exact hcol_want u hub hwant w hw_sd hadj
              · rw [hcs_col w hwc, hcs_col u huc]
                have hw_sd : w ∈ V i \ bag.toFinset := Finset.mem_sdiff.mpr
                  ⟨hVc_sub_Vi c hc (hcBag_sub (List.mem_toFinset.mpr hwc)),
                    fun h => hwnotb (List.mem_toFinset.mp h)⟩
                exact hcol_want u hub hwant w hw_sd hadj
            · rw [hcs_want v hvc] at hwant
              simp only [cWant, hvnotb, ↓reduceIte, decide_eq_true_eq] at hwant
              rw [hcs_col w hwc, hcs_col v hvc]
              exact hwant w (hcBag_sub (List.mem_toFinset.mpr hwc)) hadj
          have hnew_eq : bagNewHappyVerts x B bag cBag cs =
              ((cBag.toFinset \ bag.toFinset).filter fun v =>
                ∀ u ∈ V c, x.graph.toSimpleGraph.Adj v u → col u = col v).card := by
            rw [bagNewHappyVerts_eq_card hcBag_nd]
            congr 1
            ext v
            simp only [Finset.mem_filter, Finset.mem_sdiff]
            constructor
            · rintro ⟨⟨hvbc, hvnb⟩, hvw⟩
              have hvbc' := List.mem_toFinset.mp hvbc
              have hvnb' : v ∉ bag := fun h => hvnb (List.mem_toFinset.mpr h)
              rw [hcs_want v hvbc'] at hvw
              simp only [cWant, hvnb', ↓reduceIte, decide_eq_true_eq] at hvw
              exact ⟨⟨hvbc, hvnb⟩, hvw⟩
            · rintro ⟨⟨hvbc, hvnb⟩, hall⟩
              have hvbc' := List.mem_toFinset.mp hvbc
              have hvnb' : v ∉ bag := fun h => hvnb (List.mem_toFinset.mpr h)
              refine ⟨⟨hvbc, hvnb⟩, ?_⟩
              rw [hcs_want v hvbc']
              simp only [cWant, hvnb', ↓reduceIte, decide_eq_true_eq]
              exact hall
          have hsum_le_cap :
              (subHappyVerts x.graph (V c) cBag.toFinset col).card +
              ((cBag.toFinset \ bag.toFinset).filter fun v =>
                ∀ u ∈ V c, x.graph.toSimpleGraph.Adj v u → col u = col v).card ≤
              x.graph.vertices.length := by
            have hdisj_c : Disjoint (subHappyVerts x.graph (V c) cBag.toFinset col)
                ((cBag.toFinset \ bag.toFinset).filter fun v =>
                  ∀ u ∈ V c, x.graph.toSimpleGraph.Adj v u → col u = col v) := by
              rw [Finset.disjoint_left]
              intro v h1 h2
              exact (mem_subHappyVerts.mp h1).2.1
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1
            have hsub_V : subHappyVerts x.graph (V c) cBag.toFinset col ∪
                ((cBag.toFinset \ bag.toFinset).filter fun v =>
                  ∀ u ∈ V c, x.graph.toSimpleGraph.Adj v u → col u = col v) ⊆ V c := by
              intro v hv
              rcases Finset.mem_union.mp hv with h1 | h2
              · exact (mem_subHappyVerts.mp h1).1
              · exact hcBag_sub (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1
            rw [← Finset.card_union_of_disjoint hdisj_c]
            exact ((Finset.card_le_card hsub_V).trans
              (Finset.card_le_card ((hVc_sub_Vi c hc).trans hVi_sub))).trans
              (List.toFinset_card_le _)
          set candList := (List.range (powCapped (2 * x.numColors) cBag.length B)).map
            fun childState =>
              if dpMHVChildCompat x B bag state cBag childState then
                (cTbl.getD childState none).map fun v =>
                  min x.graph.vertices.length (v + bagNewHappyVerts x B bag cBag childState)
              else none
          have hcand_in :
              some (min x.graph.vertices.length (val + bagNewHappyVerts x B bag cBag cs)) ∈
                candList := by
            refine List.mem_map.mpr ⟨cs, List.mem_range.mpr (hpow_cBag.symm ▸ hcs_lt), ?_⟩
            change (if dpMHVChildCompat x B bag state cBag cs = true then
              ((tables.getD (c - (i + 1)) []).getD cs none).map fun v =>
                min x.graph.vertices.length (v + bagNewHappyVerts x B bag cBag cs)
              else none) = _
            simp only [hcomp, ↓reduceIte, hval_get, Option.map_some]
          cases hmax : maxOptionList candList with
          | none =>
            exact absurd (maxOptionList_eq_none_iff.mp hmax _ hcand_in) (Option.some_ne_none _)
          | some mc =>
            have hmc_ge := (maxOptionList_eq_some_iff.mp hmax).2 _ hcand_in
            refine ⟨mc, hmax, ?_⟩
            have hle_min :
                (subHappyVerts x.graph (V c) cBag.toFinset col).card +
                ((cBag.toFinset \ bag.toFinset).filter fun v =>
                  ∀ u ∈ V c, x.graph.toSimpleGraph.Adj v u → col u = col v).card ≤
                min x.graph.vertices.length (val + bagNewHappyVerts x B bag cBag cs) := by
              rw [Nat.le_min]
              change (subHappyVerts x.graph (V c) cBag.toFinset col).card ≤ val at hval_ge
              exact ⟨hsum_le_cap, by omega⟩
            exact hle_min.trans hmc_ge
        set chOpts := ch.map fun c =>
          let cNode := nodes.getD c ([], [])
          let cTbl := tables.getD (c - (i + 1)) []
          dpMHVChildBest x B bag cNode.1 cTbl state
        have hall_some : ∀ o ∈ chOpts, o.isSome = true := by
          intro o ho
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ho
          obtain ⟨mc, hmc, _⟩ := hchild_opt c hc
          simp only [hmc, Option.isSome_some]
        set s := (chOpts.map fun o => o.getD 0).sum
        have hsum_some : sumOptionList chOpts = some s :=
          sumOptionList_eq_some_iff.mpr ⟨hall_some, rfl⟩
        refine ⟨min x.graph.vertices.length s, ?_, ?_⟩
        · rw [hsum_some, Option.map_some]
        · rw [Nat.le_min]
          refine ⟨card_subHappyVerts_le_length hVi_sub col, ?_⟩
          rw [subHappyVerts_node_decomp hV_all hi hVi_sub col]
          unfold newBagHappyVerts
          simp only [s, chOpts, List.map_map]
          have hsum_le : ∀ L : List ℕ, (∀ c ∈ L, c ∈ ch) →
              (L.map fun c =>
                (subHappyVerts x.graph (V c) (nodes.getD c ([], [])).1.toFinset col).card +
                (((nodes.getD c ([], [])).1.toFinset \ bag.toFinset).filter fun v =>
                  ∀ u ∈ V c, x.graph.toSimpleGraph.Adj v u → col u = col v).card).sum ≤
              (L.map fun c =>
                (dpMHVChildBest x B bag (nodes.getD c ([], [])).1
                  (tables.getD (c - (i + 1)) []) state).getD 0).sum := by
            intro L
            induction L with
            | nil => intro _; exact Nat.zero_le _
            | cons c cs ihL =>
              intro hmem
              simp only [List.map_cons, List.sum_cons]
              have hc := hmem c List.mem_cons_self
              obtain ⟨mc, hmc_eq, hmc_ge⟩ := hchild_opt c hc
              rw [hmc_eq, Option.getD_some]
              exact Nat.add_le_add hmc_ge (ihL fun y hy => hmem y (List.mem_cons_of_mem _ hy))
          exact hsum_le ch fun _ h => h

private theorem dpMHV_correct {x : HappyColoringInstance} {B maxBag : ℕ} {nodes : List TDNode}
    (hL : 0 < x.numColors) (hB : (2 * x.numColors) ^ maxBag ≤ B)
    (hvp : validPrecolors x = true) (hvalid : FlatTDValid x.graph nodes maxBag) :
    ∃ opt, dpMHV x B nodes = some opt ∧
      (x.target ≤ opt ↔ x ∈ MaxHappyVertices) := by
  classical
  obtain ⟨hpos, V, hV0, hV_all⟩ := hvalid
  have hvp' := (validPrecolors_eq_true_iff x).mp hvp
  have hL2 : 0 < 2 * x.numColors := by omega
  have hinv := dpMHV_inv hL hB V hV_all nodes.length le_rfl
  dsimp only at hinv
  set tables := (dpMHVStep x B nodes)^[nodes.length] []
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
  obtain ⟨hrBag_nd, hrBag_le, _, hrBag_sub, _, _, _, _, _, _⟩ := hV_all 0 hpos
  change rootBag.Nodup at hrBag_nd
  have hpow_root : powCapped (2 * x.numColors) rootBag.length B =
      (2 * x.numColors) ^ rootBag.length :=
    powCapped_eq_pow ((Nat.pow_le_pow_right hL2 hrBag_le).trans hB)
  have hV0_sub : V 0 ⊆ x.graph.vertices.toFinset := hV0.subset
  -- Every valid coloring `col` of `V 0` produces a candidate in `rootCand` with value `≥ card`.
  set rootCand := (List.range (powCapped (2 * x.numColors) rootBag.length B)).map fun state =>
    if dpMHVChildCompat x B [] 0 rootBag state then
      (rootTbl.getD state none).map fun val =>
        val + bagNewHappyVerts x B [] rootBag state
    else none
  have hcol_to_cand : ∀ col : ℕ → ℕ,
      (∀ v ∈ V 0, col v < x.numColors) →
      (∀ v ∈ V 0, ∀ pc, x.precolorAt v = some pc → col v = pc) →
      ∃ v, some v ∈ rootCand ∧ (subHappyVerts x.graph (V 0) ∅ col).card ≤ v := by
    intro col hcol_lt hcol_pre
    let rWant : ℕ → Bool := fun v => decide (∀ w ∈ V 0, x.graph.toSimpleGraph.Adj v w →
      col w = col v)
    obtain ⟨st, hst_lt, hst_col, hst_want⟩ := exists_mhvState hL
      ((Nat.pow_le_pow_right hL2 hrBag_le).trans hB) col rWant
      (fun u hu => hcol_lt u (hrBag_sub (List.mem_toFinset.mpr hu)))
    have hcons0 : MHVConsistent x B (V 0) rootBag st col := by
      refine ⟨hcol_lt, hcol_pre, fun u hu => (hst_col u hu).symm, fun u hu hwant w hw hadj => ?_⟩
      rw [hst_want u hu] at hwant
      exact of_decide_eq_true hwant w (Finset.mem_sdiff.mp hw).1 hadj
    obtain ⟨val, hval_get, hval_ge⟩ := (h0.2 hV0_sub st hst_lt).2 col hcons0
    have hcomp0 : dpMHVChildCompat x B [] 0 rootBag st = true := by
      rw [dpMHVChildCompat_eq_true_iff]
      refine ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
        fun v hvr _ hwant w hwr hadj => ?_⟩
      rw [hst_want v hvr] at hwant
      rw [hst_col w hwr, hst_col v hvr]
      exact of_decide_eq_true hwant w (hrBag_sub (List.mem_toFinset.mpr hwr)) hadj
    have hnew0 : bagNewHappyVerts x B [] rootBag st =
        (rootBag.toFinset.filter fun v => ∀ w ∈ V 0, x.graph.toSimpleGraph.Adj v w →
          col w = col v).card := by
      rw [bagNewHappyVerts_eq_card hrBag_nd]
      simp only [List.toFinset_nil, Finset.sdiff_empty]
      congr 1
      ext v
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hvr, hvw⟩
        rw [hst_want v (List.mem_toFinset.mp hvr)] at hvw
        exact ⟨hvr, of_decide_eq_true hvw⟩
      · rintro ⟨hvr, hall⟩
        refine ⟨hvr, ?_⟩
        rw [hst_want v (List.mem_toFinset.mp hvr)]
        exact decide_eq_true hall
    have hsplit : (subHappyVerts x.graph (V 0) ∅ col).card =
        (subHappyVerts x.graph (V 0) rootBag.toFinset col).card +
        (rootBag.toFinset.filter fun v => ∀ w ∈ V 0, x.graph.toSimpleGraph.Adj v w →
          col w = col v).card := by
      have hdisj : Disjoint (subHappyVerts x.graph (V 0) rootBag.toFinset col)
          (rootBag.toFinset.filter fun v => ∀ w ∈ V 0, x.graph.toSimpleGraph.Adj v w →
            col w = col v) := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        exact (mem_subHappyVerts.mp h1).2.1 (Finset.mem_filter.mp h2).1
      have hunion : subHappyVerts x.graph (V 0) ∅ col =
          subHappyVerts x.graph (V 0) rootBag.toFinset col ∪
          (rootBag.toFinset.filter fun v => ∀ w ∈ V 0, x.graph.toSimpleGraph.Adj v w →
            col w = col v) := by
        ext v
        simp only [Finset.mem_union, mem_subHappyVerts, Finset.mem_filter, Finset.notMem_empty,
          not_false_eq_true, true_and]
        constructor
        · rintro ⟨hv0, hall⟩
          by_cases hvr : v ∈ rootBag.toFinset
          · exact Or.inr ⟨hvr, hall⟩
          · exact Or.inl ⟨hv0, hvr, hall⟩
        · rintro (⟨hv0, _, hall⟩ | ⟨hvr, hall⟩)
          · exact ⟨hv0, hall⟩
          · exact ⟨hrBag_sub hvr, hall⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    refine ⟨val + bagNewHappyVerts x B [] rootBag st, ?_, by omega⟩
    refine List.mem_map.mpr ⟨st, List.mem_range.mpr (hpow_root.symm ▸ hst_lt), ?_⟩
    simp only [hcomp0, ↓reduceIte, hval_get, Option.map_some]
  -- Existence of one default coloring guarantees `dpMHV` returns `some opt`.
  let baseCol : ℕ → ℕ := fun v =>
    match x.precolorAt v with
    | some pc => pc
    | none => 0
  have hbase_lt : ∀ v ∈ V 0, baseCol v < x.numColors := fun v hv => by
    dsimp only [baseCol]
    cases hpc : x.precolorAt v with
    | none => exact hL
    | some pc => exact hvp'.2 v (List.mem_toFinset.mp (hV0 ▸ hv)) pc hpc
  have hbase_pre : ∀ v ∈ V 0, ∀ pc, x.precolorAt v = some pc → baseCol v = pc :=
    fun v _ pc hpc => by simp [baseCol, hpc]
  obtain ⟨v₀, hv₀_mem, _⟩ := hcol_to_cand baseCol hbase_lt hbase_pre
  cases hmax : maxOptionList rootCand with
  | none =>
    exact absurd (maxOptionList_eq_none_iff.mp hmax (some v₀) hv₀_mem) (Option.some_ne_none v₀)
  | some opt =>
    obtain ⟨hopt_mem, hopt_ge⟩ := maxOptionList_eq_some_iff.mp hmax
    have hdp_eq : dpMHV x B nodes = some opt := hmax
    refine ⟨opt, hdp_eq, ?_⟩
    constructor
    · intro hle
      obtain ⟨st, hst_rng, hst_val⟩ := List.mem_map.mp hopt_mem
      have hst_lt : st < (2 * x.numColors) ^ rootBag.length :=
        hpow_root ▸ List.mem_range.mp hst_rng
      cases hcomp0 : dpMHVChildCompat x B [] 0 rootBag st with
      | false => simp [hcomp0] at hst_val
      | true =>
        simp only [hcomp0, ↓reduceIte] at hst_val
        cases hget : rootTbl.getD st none with
        | none => rw [hget] at hst_val; cases hst_val
        | some val =>
          rw [hget, Option.map_some, Option.some.injEq] at hst_val
          obtain ⟨col, ⟨hcol_lt, hcol_pre, hcol_bag, hcol_want⟩, hval_le⟩ :=
            (h0.2 hV0_sub st hst_lt).1 val hget
          have hcomp_root := (dpMHVChildCompat_eq_true_iff.mp hcomp0).2.2
          let c : {v // v ∈ x.graph.vertices} → Fin x.numColors :=
            fun v => ⟨col v.1, hcol_lt v.1 (hV0.symm ▸ List.mem_toFinset.mpr v.2)⟩
          refine ⟨c, fun v pc hpc => hcol_pre v.1 (hV0.symm ▸ List.mem_toFinset.mpr v.2) pc hpc, ?_⟩
          have hnew_le : bagNewHappyVerts x B [] rootBag st ≤
              (rootBag.toFinset.filter fun v => ∀ w ∈ V 0, x.graph.toSimpleGraph.Adj v w →
                col w = col v).card := by
            rw [bagNewHappyVerts_eq_card hrBag_nd]
            simp only [List.toFinset_nil, Finset.sdiff_empty]
            refine Finset.card_le_card fun v hv => ?_
            obtain ⟨hvr, hvwant⟩ := Finset.mem_filter.mp hv
            have hvr' := List.mem_toFinset.mp hvr
            refine Finset.mem_filter.mpr ⟨hvr, fun w hw hadj => ?_⟩
            by_cases hwr : w ∈ rootBag
            · rw [hcol_bag w hwr, hcol_bag v hvr']
              exact hcomp_root v hvr' List.not_mem_nil hvwant w hwr hadj
            · exact hcol_want v hvr' hvwant w
                (Finset.mem_sdiff.mpr ⟨hw, fun h => hwr (List.mem_toFinset.mp h)⟩) hadj
          have hdisj : Disjoint (subHappyVerts x.graph (V 0) rootBag.toFinset col)
              (rootBag.toFinset.filter fun v => ∀ w ∈ V 0, x.graph.toSimpleGraph.Adj v w →
                col w = col v) := by
            rw [Finset.disjoint_left]
            intro v h1 h2
            exact (mem_subHappyVerts.mp h1).2.1 (Finset.mem_filter.mp h2).1
          have hsub_all : subHappyVerts x.graph (V 0) rootBag.toFinset col ∪
              (rootBag.toFinset.filter fun v => ∀ w ∈ V 0, x.graph.toSimpleGraph.Adj v w →
                col w = col v) ⊆ subHappyVerts x.graph (V 0) ∅ col := by
            intro v hv
            rcases Finset.mem_union.mp hv with h1 | h2
            · obtain ⟨hv0, _, hall⟩ := mem_subHappyVerts.mp h1
              exact mem_subHappyVerts.mpr ⟨hv0, Finset.notMem_empty _, hall⟩
            · obtain ⟨hvr, hall⟩ := Finset.mem_filter.mp h2
              exact mem_subHappyVerts.mpr ⟨hrBag_sub hvr, Finset.notMem_empty _, hall⟩
          have hcnt_ge : opt ≤ happyVertexCount x.graph.induced c := by
            rw [card_subHappyVerts_root_eq c col (fun _ _ => rfl), ← hV0]
            have hcard_u := (Finset.card_le_card hsub_all)
            rw [Finset.card_union_of_disjoint hdisj] at hcard_u
            omega
          exact hle.trans hcnt_ge
    · rintro ⟨c, hext, hcnt⟩
      let col : ℕ → ℕ := fun v => if hv : v ∈ x.graph.vertices then (c ⟨v, hv⟩).1 else 0
      have hcol_lt : ∀ v ∈ V 0, col v < x.numColors := fun v hv => by
        have hv' := List.mem_toFinset.mp (hV0 ▸ hv)
        simp only [col, hv', ↓reduceDIte]
        exact (c ⟨v, hv'⟩).2
      have hcol_pre : ∀ v ∈ V 0, ∀ pc, x.precolorAt v = some pc → col v = pc := by
        intro v hv pc hpc
        have hv' := List.mem_toFinset.mp (hV0 ▸ hv)
        simp only [col, hv', ↓reduceDIte]
        exact hext ⟨v, hv'⟩ pc hpc
      obtain ⟨v, hv_mem, hv_ge⟩ := hcol_to_cand col hcol_lt hcol_pre
      have hv_le := hopt_ge v hv_mem
      have htot : happyVertexCount x.graph.induced c =
          (subHappyVerts x.graph (V 0) ∅ col).card := by
        rw [card_subHappyVerts_root_eq c col (fun v hv => by simp [col, hv]), hV0]
      omega

/-! ### 5. Soundness, completeness, and Theorem 1 (`MHV` half) -/

private theorem tryMHVTreewidth_sound (x : HappyColoringInstance) (B : ℕ) (b : Bool)
    (h : tryMHVTreewidth (x, B) = some b) : b = true ↔ x ∈ MaxHappyVertices := by
  rw [tryMHVTreewidth_eq_ite] at h
  cases hvp : validPrecolors x with
  | false =>
    simp only [hvp, Bool.not_false, ↓reduceIte, Option.some.injEq] at h
    subst h
    refine ⟨fun hf => (by cases hf), fun hx => ?_⟩
    have := validPrecolors_of_mem_maxHappyVertices hx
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
        have hzero : happyVertexCount x.graph.induced c = 0 := by
          rw [← card_happyVertices, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro v _
          exact False.elim (by simpa [hnil] using v.2)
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
            decide (powCapped (2 * x.numColors) (4 * (w + 1) + 3) B ≤ B) &&
            (buildTreeDecomp x.graph w B).isSome with
        | none => rw [hfind] at h; cases h
        | some w =>
          rw [hfind] at h
          dsimp only at h
          have hpred := List.find?_some (p := fun w =>
            decide (powCapped 2 (3 * (w + 1) + 3) B ≤ B) &&
            decide (powCapped (2 * x.numColors) (4 * (w + 1) + 3) B ≤ B) &&
            (buildTreeDecomp x.graph w B).isSome) hfind
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
          cases htd : buildTreeDecomp x.graph w B with
          | none => rw [htd] at h; cases h
          | some nodes =>
            rw [htd] at h
            dsimp only at h
            have hvalid := buildTreeDecomp_sound htd
            have hpowB : (2 * x.numColors) ^ (4 * (w + 1) + 3) ≤ B :=
              powCapped_le_iff.mp hpred.1.2
            obtain ⟨opt, hopt, hiff⟩ := dpMHV_correct (Nat.pos_of_ne_zero hL0) hpowB hvp hvalid
            rw [hopt, Option.map_some, Option.some.injEq] at h
            rw [← h, decide_eq_true_eq]
            exact hiff

private theorem tryMHVTreewidth_complete :
    ∃ F : ℕ → ℕ, ∀ x : HappyColoringInstance,
      ∃ B ≤ F (x.numColors + x.graph.induced.treewidth),
        (tryMHVTreewidth (x, B)).isSome = true := by
  refine ⟨fun p => max (2 ^ (3 * (p + 1) + 3)) ((2 * (p + 1)) ^ (4 * (p + 1) + 3)) + p + 1,
    fun x => ?_⟩
  set p := x.numColors + x.graph.induced.treewidth
  set M := max (2 ^ (3 * (p + 1) + 3)) ((2 * (p + 1)) ^ (4 * (p + 1) + 3))
  set B := M + p + 1
  refine ⟨B, le_rfl, ?_⟩
  rw [tryMHVTreewidth_eq_ite]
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
        have h2L_le : 2 * x.numColors ≤ 2 * (p + 1) := by omega
        have hw_lt_B : w < B := by omega
        have h2_le_M : 2 ^ (3 * (p + 1) + 3) ≤ M := le_max_left _ _
        have hL_le_M : (2 * (p + 1)) ^ (4 * (p + 1) + 3) ≤ M := le_max_right _ _
        have h2pow : 2 ^ (3 * (w + 1) + 3) ≤ B := by
          have h1 : 2 ^ (3 * (w + 1) + 3) ≤ 2 ^ (3 * (p + 1) + 3) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hLpow : (2 * x.numColors) ^ (4 * (w + 1) + 3) ≤ B := by
          have h1 : (2 * x.numColors) ^ (4 * (w + 1) + 3) ≤ (2 * (p + 1)) ^ (4 * (w + 1) + 3) :=
            Nat.pow_le_pow_left h2L_le _
          have h2 : (2 * (p + 1)) ^ (4 * (w + 1) + 3) ≤ (2 * (p + 1)) ^ (4 * (p + 1) + 3) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have htd_some : (buildTreeDecomp x.graph w B).isSome = true :=
          buildTreeDecomp_complete (SimpleGraph.hasTreewidthLe_treewidth x.graph.induced) h2pow
        have hw_pred : (decide (powCapped 2 (3 * (w + 1) + 3) B ≤ B) &&
            decide (powCapped (2 * x.numColors) (4 * (w + 1) + 3) B ≤ B) &&
            (buildTreeDecomp x.graph w B).isSome) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, powCapped_le_iff]
          exact ⟨⟨h2pow, hLpow⟩, htd_some⟩
        cases hfind : (List.range B).find? fun w' =>
            decide (powCapped 2 (3 * (w' + 1) + 3) B ≤ B) &&
            decide (powCapped (2 * x.numColors) (4 * (w' + 1) + 3) B ≤ B) &&
            (buildTreeDecomp x.graph w' B).isSome with
        | none =>
          have := List.find?_eq_none.mp hfind w (List.mem_range.mpr hw_lt_B)
          rw [hw_pred] at this
          exact absurd rfl this
        | some w' =>
          dsimp only
          have hpred' := List.find?_some (p := fun w' =>
            decide (powCapped 2 (3 * (w' + 1) + 3) B ≤ B) &&
            decide (powCapped (2 * x.numColors) (4 * (w' + 1) + 3) B ≤ B) &&
            (buildTreeDecomp x.graph w' B).isSome) hfind
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred'
          obtain ⟨nodes, htd'⟩ := Option.isSome_iff_exists.mp hpred'.2
          rw [htd']
          dsimp only
          have hvalid := buildTreeDecomp_sound htd'
          have hpowB' : (2 * x.numColors) ^ (4 * (w' + 1) + 3) ≤ B :=
            powCapped_le_iff.mp hpred'.1.2
          obtain ⟨opt, hopt, _⟩ := dpMHV_correct (Nat.pos_of_ne_zero hL0) hpowB' hvp hvalid
          simp [hopt]

/-- `MaxHappyVertices` is fixed-parameter tractable when parameterized by total colors plus
treewidth (`x.numColors + x.graph.induced.treewidth`). -/
theorem maxHappyVertices_mem_FPT_colors_add_treewidth :
    MaxHappyVertices ∈ FPT encHappyColoringInstance fun x =>
      x.numColors + x.graph.induced.treewidth :=
  mem_FPT_of_polyTime_unaryBudget computableInPolyTime_tryMHVTreewidth
    tryMHVTreewidth_sound tryMHVTreewidth_complete

/-- **Theorem 1 (Misra–Reddy `arXiv:1708.03853`, Section 3.1, `MHV` half)**:
`MaxHappyVertices` is fixed-parameter tractable when parameterized by `ℓ + w`, where `ℓ` is the
number of precolored colors (`x.numUsedColors`) and `w` is the treewidth of `x.graph.induced`. -/
theorem maxHappyVertices_mem_FPT_usedColors_add_treewidth :
    MaxHappyVertices ∈ FPT encHappyColoringInstance fun x =>
      x.numUsedColors + x.graph.induced.treewidth :=
  (FPTReducible.of_computableInPolyTime computableInPolyTime_compressPalette
    (h := fun k => k + 1) compressPalette_numColors_add_treewidth
    (fun x => (compressPalette_mem_MHV_iff x).symm)).mem_FPT
    maxHappyVertices_mem_FPT_colors_add_treewidth

end

end Papers.arxiv_1708_03853
