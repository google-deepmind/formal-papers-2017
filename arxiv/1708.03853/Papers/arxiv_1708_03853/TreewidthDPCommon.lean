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

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Papers.arxiv_1708_03853.CliqueModulatorLemma
public import Papers.arxiv_1708_03853.Cographs
public import Papers.arxiv_1708_03853.Defs
public import Papers.arxiv_1708_03853.FPTFramework
public import Papers.arxiv_1708_03853.StandardParamMHE

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Shared Treewidth DP Helpers: Palette Compression, Capped Powers, and Base-`L` Bag Codes

Provides the shared polynomial-time primitives used by both bottom-up treewidth dynamic programming
modules (`TreewidthDPMHE` and `TreewidthDPMHV`) for Theorem 1 of Misra–Reddy (`arXiv:1708.03853`):

1. **Palette compression (`compressPalette`)**: compresses the color palette of any valid
   `HappyColoringInstance` to at most `x.numUsedColors + 1` colors while preserving `MaxHappyEdges`,
   `MaxHappyVertices`, and the underlying graph `x.graph`.
2. **Capped integer powers (`powCapped`)**: computes `min (B + 1) (b ^ e)` in polynomial time with
   unary `e` and unary `B`, avoiding exponential intermediate bit-lengths.
3. **Base-`L` bag coloring codes (`bagDigit`, `bagColorAt`, `bagCodeValid`, `bagCodesAgree`)**:
   encodes and decodes total `L`-colorings on a nodup bag list.
4. **Option-list combinators (`maxOptionList`, `sumOptionList`)**: polynomial-time maximum and sum
   over `List (Option ℕ)`.

## Main definitions

* `Papers.«arxiv-1708.03853».compressPalette`
* `Papers.«arxiv-1708.03853».powCapped`
* `Papers.«arxiv-1708.03853».bagDigit`, `Papers.«arxiv-1708.03853».bagColorAt`,
  `Papers.«arxiv-1708.03853».bagCodeValid`, `Papers.«arxiv-1708.03853».bagCodesAgree`
* `Papers.«arxiv-1708.03853».maxOptionList`, `Papers.«arxiv-1708.03853».sumOptionList`

## Main results

* `Papers.«arxiv-1708.03853».compressPalette_mem_MHE_iff`,
  `Papers.«arxiv-1708.03853».compressPalette_mem_MHV_iff`,
  `Papers.«arxiv-1708.03853».compressPalette_numColors_add_treewidth`,
  `Papers.«arxiv-1708.03853».computableInPolyTime_compressPalette`
* `Papers.«arxiv-1708.03853».powCapped_eq_min`,
  `Papers.«arxiv-1708.03853».exists_bagCode_of_coloring`,
  `Papers.«arxiv-1708.03853».maxOptionList_eq_some_iff`,
  `Papers.«arxiv-1708.03853».sumOptionList_eq_some_iff`

## References

* Neeldhara Misra, I. Vinod Reddy, *The Parameterized Complexity of Happy Colorings*,
  arXiv:1708.03853 (2017), Section 3.1 (Theorem 1).
-/

namespace Papers.arxiv_1708_03853

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### 1. Palette compression (`numColors ≤ numUsedColors + 1`) -/

private def dpTrivialNo : HappyColoringInstance := ⟨⟨[0], []⟩, 0, [none], 1⟩

private def compressedColors (x : HappyColoringInstance) : List ℕ :=
  let used := precolorUsedColors x
  let fresh := firstFreshNat used
  if decide (fresh < x.numColors) then fresh :: used else used

/-- Compress the palette of `x` to `compressedColors x` (all precolored colors plus at most one
fresh color), returning a trivial NO instance when `x` has an invalid precoloring. -/
def compressPalette (x : HappyColoringInstance) : HappyColoringInstance :=
  if !validPrecolors x then dpTrivialNo
  else
    let cand := compressedColors x
    ⟨x.graph, cand.length,
      x.graph.vertices.map fun v => (x.precolorAt v).map fun col => cand.idxOf col,
      x.target⟩

private theorem list_getD_eq_getElem_dp {α : Type*} (l : List α) (i : ℕ) (d : α)
    (hi : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem dpTrivialNo_not_mem_MHE : dpTrivialNo ∉ MaxHappyEdges := by
  rintro ⟨c, _, _⟩
  exact Fin.elim0 (c ⟨0, by simp [dpTrivialNo]⟩)

private theorem dpTrivialNo_not_mem_MHV : dpTrivialNo ∉ MaxHappyVertices := by
  rintro ⟨c, _, _⟩
  exact Fin.elim0 (c ⟨0, by simp [dpTrivialNo]⟩)

private theorem mem_compressedColors_of_precolor {x : HappyColoringInstance} {v col : ℕ}
    (hv : v ∈ x.graph.vertices) (hpc : x.precolorAt v = some col) :
    col ∈ compressedColors x := by
  have hused : col ∈ precolorUsedColors x := mem_precolorUsedColors_iff.mpr ⟨v, hv, hpc⟩
  unfold compressedColors
  dsimp only
  split_ifs
  · exact List.mem_cons_of_mem _ hused
  · exact hused

private theorem compressedColors_lt {x : HappyColoringInstance}
    (hvp_col : ∀ v ∈ x.graph.vertices, ∀ col, x.precolorAt v = some col → col < x.numColors)
    {col : ℕ} (hmem : col ∈ compressedColors x) : col < x.numColors := by
  unfold compressedColors at hmem
  dsimp only at hmem
  split_ifs at hmem with hlt
  · rcases List.mem_cons.mp hmem with rfl | hused
    · exact of_decide_eq_true hlt
    · obtain ⟨v, hv, hpc⟩ := mem_precolorUsedColors_iff.mp hused
      exact hvp_col v hv col hpc
  · obtain ⟨v, hv, hpc⟩ := mem_precolorUsedColors_iff.mp hmem
    exact hvp_col v hv col hpc

private theorem compressPalette_precolorAt {x : HappyColoringInstance}
    (hvp : validPrecolors x = true) {v : ℕ} (hv : v ∈ x.graph.vertices) :
    (compressPalette x).precolorAt v =
      (x.precolorAt v).map fun col => (compressedColors x).idxOf col := by
  unfold compressPalette
  simp only [hvp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  change ((x.graph.vertices.map fun w =>
      (x.precolorAt w).map fun col => (compressedColors x).idxOf col).getD
    (x.graph.vertices.idxOf v) none) = _
  have hlt : x.graph.vertices.idxOf v < x.graph.vertices.length := List.idxOf_lt_length_of_mem hv
  have hltM : x.graph.vertices.idxOf v <
      (x.graph.vertices.map fun w =>
        (x.precolorAt w).map fun col => (compressedColors x).idxOf col).length := by
    simp only [List.length_map]; exact hlt
  rw [list_getD_eq_getElem_dp _ _ _ hltM, List.getElem_map, List.getElem_idxOf hlt]

private theorem compressPalette_graph_of_valid {x : HappyColoringInstance}
    (hvp : validPrecolors x = true) : (compressPalette x).graph = x.graph := by
  unfold compressPalette
  simp only [hvp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem compressPalette_numColors_of_valid {x : HappyColoringInstance}
    (hvp : validPrecolors x = true) :
    (compressPalette x).numColors = (compressedColors x).length := by
  unfold compressPalette
  simp only [hvp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem compressPalette_target_of_valid {x : HappyColoringInstance}
    (hvp : validPrecolors x = true) : (compressPalette x).target = x.target := by
  unfold compressPalette
  simp only [hvp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem exists_compressColor_map {x : HappyColoringInstance}
    (_hvp : validPrecolors x = true) :
    ∃ f : Fin x.numColors → Fin (compressedColors x).length,
      ∀ v ∈ x.graph.vertices, ∀ col, x.precolorAt v = some col →
        ∀ hlt : col < x.numColors, (f ⟨col, hlt⟩).1 = (compressedColors x).idxOf col := by
  classical
  let cand := compressedColors x
  let used := precolorUsedColors x
  let fresh := firstFreshNat used
  have hfresh_mem : ∀ col : Fin x.numColors, col.1 ∉ cand → fresh ∈ cand := by
    intro col hnot
    have hnot_used : col.1 ∉ used := by
      intro hu
      apply hnot
      unfold cand compressedColors
      dsimp only
      split_ifs
      · exact List.mem_cons_of_mem _ hu
      · exact hu
    have hcard_lt : (used.toFinset.filter (· < x.numColors)).card < x.numColors := by
      have hsub : used.toFinset.filter (· < x.numColors) ⊂ Finset.range x.numColors := by
        rw [Finset.ssubset_iff_of_subset fun c hc =>
          Finset.mem_range.mpr (Finset.mem_filter.mp hc).2]
        refine ⟨col.1, Finset.mem_range.mpr col.2, fun hmem =>
          hnot_used (List.mem_toFinset.mp (Finset.mem_filter.mp hmem).1)⟩
      simpa only [Finset.card_range] using Finset.card_lt_card hsub
    have hfresh_lt : fresh < x.numColors := firstFreshNat_lt_of_card_lt hcard_lt
    unfold cand compressedColors
    dsimp only
    have hdec : decide (firstFreshNat (precolorUsedColors x) < x.numColors) = true :=
      decide_eq_true hfresh_lt
    rw [hdec]
    exact List.mem_cons_self
  refine ⟨fun col =>
    if h : col.1 ∈ cand then ⟨cand.idxOf col.1, List.idxOf_lt_length_of_mem h⟩
    else ⟨cand.idxOf fresh, List.idxOf_lt_length_of_mem (hfresh_mem col h)⟩, ?_⟩
  intro v hv col hpc hlt
  have hmem : col ∈ cand := mem_compressedColors_of_precolor hv hpc
  dsimp only
  simp only [hmem, ↓reduceDIte]
  rfl

private theorem exists_decompressColor_map {x : HappyColoringInstance}
    (hvp : validPrecolors x = true) :
    ∃ g : Fin (compressedColors x).length → Fin x.numColors,
      ∀ v ∈ x.graph.vertices, ∀ col, x.precolorAt v = some col →
        ∀ hlt : (compressedColors x).idxOf col < (compressedColors x).length,
          (g ⟨(compressedColors x).idxOf col, hlt⟩).1 = col := by
  have hvp' := (validPrecolors_eq_true_iff x).mp hvp
  refine ⟨fun j => ⟨(compressedColors x)[j.1],
    compressedColors_lt hvp'.2 (List.getElem_mem j.2)⟩, ?_⟩
  intro v hv col hpc hlt
  exact List.getElem_idxOf hlt

private theorem happyEdgeCount_congr_graph {G₁ G₂ : Graph} (hG : G₁ = G₂) {α : Type*}
    (c₁ : {v // v ∈ G₁.vertices} → α) (c₂ : {v // v ∈ G₂.vertices} → α)
    (hc : ∀ v (hv₁ : v ∈ G₁.vertices) (hv₂ : v ∈ G₂.vertices), c₁ ⟨v, hv₁⟩ = c₂ ⟨v, hv₂⟩) :
    happyEdgeCount G₁.induced c₁ = happyEdgeCount G₂.induced c₂ := by
  subst hG
  have heq : c₁ = c₂ := funext fun ⟨v, hv⟩ => hc v hv hv
  rw [heq]

private theorem happyVertexCount_congr_graph {G₁ G₂ : Graph} (hG : G₁ = G₂) {α : Type*}
    (c₁ : {v // v ∈ G₁.vertices} → α) (c₂ : {v // v ∈ G₂.vertices} → α)
    (hc : ∀ v (hv₁ : v ∈ G₁.vertices) (hv₂ : v ∈ G₂.vertices), c₁ ⟨v, hv₁⟩ = c₂ ⟨v, hv₂⟩) :
    happyVertexCount G₁.induced c₁ = happyVertexCount G₂.induced c₂ := by
  subst hG
  have heq : c₁ = c₂ := funext fun ⟨v, hv⟩ => hc v hv hv
  rw [heq]

/-- `compressPalette` preserves `MaxHappyEdges` membership. -/
theorem compressPalette_mem_MHE_iff (x : HappyColoringInstance) :
    compressPalette x ∈ MaxHappyEdges ↔ x ∈ MaxHappyEdges := by
  cases hvp : validPrecolors x with
  | false =>
    have hcp : compressPalette x = dpTrivialNo := by
      unfold compressPalette; simp [hvp]
    rw [hcp]
    refine ⟨fun h => absurd h dpTrivialNo_not_mem_MHE, fun hx => ?_⟩
    have := validPrecolors_of_mem_maxHappyEdges hx
    rw [hvp] at this; cases this
  | true =>
    have hG := compressPalette_graph_of_valid hvp
    have hL := compressPalette_numColors_of_valid hvp
    have hk := compressPalette_target_of_valid hvp
    constructor
    · rintro ⟨c', hext', hcnt'⟩
      obtain ⟨g, hg⟩ := exists_decompressColor_map hvp
      let eV : {v // v ∈ x.graph.vertices} ≃ {v // v ∈ (compressPalette x).graph.vertices} :=
        Equiv.subtypeEquivRight fun _ => by rw [hG]
      let c : {v // v ∈ x.graph.vertices} → Fin x.numColors :=
        fun v => g (Fin.cast hL (c' (eV v)))
      refine ⟨c, ?_, ?_⟩
      · intro v col hpc
        have hpc' : (compressPalette x).precolorAt (eV v).1 =
            some ((compressedColors x).idxOf col) := by
          change (compressPalette x).precolorAt v.1 = _
          rw [compressPalette_precolorAt hvp v.2, hpc]; rfl
        have hcv' : (Fin.cast hL (c' (eV v))).1 = (compressedColors x).idxOf col := by
          simpa using hext' (eV v) ((compressedColors x).idxOf col) hpc'
        have hlt : (compressedColors x).idxOf col < (compressedColors x).length :=
          hcv' ▸ (Fin.cast hL (c' (eV v))).2
        have heq : Fin.cast hL (c' (eV v)) = ⟨(compressedColors x).idxOf col, hlt⟩ := Fin.ext hcv'
        simp only [c, heq]
        exact hg v.1 v.2 col hpc hlt
      · have hle1 : happyEdgeCount (compressPalette x).graph.induced c' ≤
            happyEdgeCount (compressPalette x).graph.induced (fun v => g (Fin.cast hL (c' v))) :=
          happyEdgeCount_le_comp _ c' (fun a => g (Fin.cast hL a))
        have hcast : happyEdgeCount x.graph.induced c =
            happyEdgeCount (compressPalette x).graph.induced (fun v => g (Fin.cast hL (c' v))) :=
          happyEdgeCount_congr_graph hG.symm c _ fun _ _ _ => rfl
        rw [hk] at hcnt'
        omega
    · rintro ⟨c, hext, hcnt⟩
      obtain ⟨f, hf⟩ := exists_compressColor_map hvp
      let eV : {v // v ∈ (compressPalette x).graph.vertices} ≃ {v // v ∈ x.graph.vertices} :=
        Equiv.subtypeEquivRight fun _ => by rw [hG]
      let c' : {v // v ∈ (compressPalette x).graph.vertices} → Fin (compressPalette x).numColors :=
        fun v => Fin.cast hL.symm (f (c (eV v)))
      refine ⟨c', ?_, ?_⟩
      · intro v k hpc'
        have hv : v.1 ∈ x.graph.vertices := (eV v).2
        rw [compressPalette_precolorAt hvp hv] at hpc'
        cases hpc : x.precolorAt v.1 with
        | none => rw [hpc] at hpc'; cases hpc'
        | some col =>
          rw [hpc, Option.map_some, Option.some.injEq] at hpc'
          have hcv : (c (eV v)).1 = col := hext (eV v) col hpc
          have hlt : col < x.numColors := hcv ▸ (c (eV v)).2
          have heq : c (eV v) = ⟨col, hlt⟩ := Fin.ext hcv
          simp only [c', heq, Fin.val_cast]
          rw [hf v.1 hv col hpc hlt, hpc']
      · have hle1 : happyEdgeCount x.graph.induced c ≤
            happyEdgeCount x.graph.induced (fun v => Fin.cast hL.symm (f (c v))) :=
          happyEdgeCount_le_comp _ c (fun a => Fin.cast hL.symm (f a))
        have hcast : happyEdgeCount (compressPalette x).graph.induced c' =
            happyEdgeCount x.graph.induced (fun v => Fin.cast hL.symm (f (c v))) :=
          happyEdgeCount_congr_graph hG c' _ fun _ _ _ => rfl
        rw [hk, hcast]
        exact hcnt.trans hle1

/-- `compressPalette` preserves `MaxHappyVertices` membership. -/
theorem compressPalette_mem_MHV_iff (x : HappyColoringInstance) :
    compressPalette x ∈ MaxHappyVertices ↔ x ∈ MaxHappyVertices := by
  cases hvp : validPrecolors x with
  | false =>
    have hcp : compressPalette x = dpTrivialNo := by
      unfold compressPalette; simp [hvp]
    rw [hcp]
    refine ⟨fun h => absurd h dpTrivialNo_not_mem_MHV, fun hx => ?_⟩
    have := validPrecolors_of_mem_maxHappyVertices hx
    rw [hvp] at this; cases this
  | true =>
    have hG := compressPalette_graph_of_valid hvp
    have hL := compressPalette_numColors_of_valid hvp
    have hk := compressPalette_target_of_valid hvp
    constructor
    · rintro ⟨c', hext', hcnt'⟩
      obtain ⟨g, hg⟩ := exists_decompressColor_map hvp
      let eV : {v // v ∈ x.graph.vertices} ≃ {v // v ∈ (compressPalette x).graph.vertices} :=
        Equiv.subtypeEquivRight fun _ => by rw [hG]
      let c : {v // v ∈ x.graph.vertices} → Fin x.numColors :=
        fun v => g (Fin.cast hL (c' (eV v)))
      refine ⟨c, ?_, ?_⟩
      · intro v col hpc
        have hpc' : (compressPalette x).precolorAt (eV v).1 =
            some ((compressedColors x).idxOf col) := by
          change (compressPalette x).precolorAt v.1 = _
          rw [compressPalette_precolorAt hvp v.2, hpc]; rfl
        have hcv' : (Fin.cast hL (c' (eV v))).1 = (compressedColors x).idxOf col := by
          simpa using hext' (eV v) ((compressedColors x).idxOf col) hpc'
        have hlt : (compressedColors x).idxOf col < (compressedColors x).length :=
          hcv' ▸ (Fin.cast hL (c' (eV v))).2
        have heq : Fin.cast hL (c' (eV v)) = ⟨(compressedColors x).idxOf col, hlt⟩ := Fin.ext hcv'
        simp only [c, heq]
        exact hg v.1 v.2 col hpc hlt
      · have hle1 : happyVertexCount (compressPalette x).graph.induced c' ≤
            happyVertexCount (compressPalette x).graph.induced (fun v => g (Fin.cast hL (c' v))) :=
          happyVertexCount_le_comp _ c' (fun a => g (Fin.cast hL a))
        have hcast : happyVertexCount x.graph.induced c =
            happyVertexCount (compressPalette x).graph.induced (fun v => g (Fin.cast hL (c' v))) :=
          happyVertexCount_congr_graph hG.symm c _ fun _ _ _ => rfl
        rw [hk] at hcnt'
        omega
    · rintro ⟨c, hext, hcnt⟩
      obtain ⟨f, hf⟩ := exists_compressColor_map hvp
      let eV : {v // v ∈ (compressPalette x).graph.vertices} ≃ {v // v ∈ x.graph.vertices} :=
        Equiv.subtypeEquivRight fun _ => by rw [hG]
      let c' : {v // v ∈ (compressPalette x).graph.vertices} → Fin (compressPalette x).numColors :=
        fun v => Fin.cast hL.symm (f (c (eV v)))
      refine ⟨c', ?_, ?_⟩
      · intro v k hpc'
        have hv : v.1 ∈ x.graph.vertices := (eV v).2
        rw [compressPalette_precolorAt hvp hv] at hpc'
        cases hpc : x.precolorAt v.1 with
        | none => rw [hpc] at hpc'; cases hpc'
        | some col =>
          rw [hpc, Option.map_some, Option.some.injEq] at hpc'
          have hcv : (c (eV v)).1 = col := hext (eV v) col hpc
          have hlt : col < x.numColors := hcv ▸ (c (eV v)).2
          have heq : c (eV v) = ⟨col, hlt⟩ := Fin.ext hcv
          simp only [c', heq, Fin.val_cast]
          rw [hf v.1 hv col hpc hlt, hpc']
      · have hle1 : happyVertexCount x.graph.induced c ≤
            happyVertexCount x.graph.induced (fun v => Fin.cast hL.symm (f (c v))) :=
          happyVertexCount_le_comp _ c (fun a => Fin.cast hL.symm (f a))
        have hcast : happyVertexCount (compressPalette x).graph.induced c' =
            happyVertexCount x.graph.induced (fun v => Fin.cast hL.symm (f (c v))) :=
          happyVertexCount_congr_graph hG c' _ fun _ _ _ => rfl
        rw [hk, hcast]
        exact hcnt.trans hle1

/-- The compressed instance satisfies `numColors + treewidth ≤ numUsedColors + treewidth + 1`. -/
theorem compressPalette_numColors_add_treewidth (x : HappyColoringInstance) :
    (compressPalette x).numColors + (compressPalette x).graph.induced.treewidth ≤
      x.numUsedColors + x.graph.induced.treewidth + 1 := by
  cases hvp : validPrecolors x with
  | false =>
    have hcp : compressPalette x = dpTrivialNo := by
      unfold compressPalette; simp [hvp]
    rw [hcp]
    have htw0 : dpTrivialNo.graph.induced.treewidth = 0 := by
      have hcard : Nat.card {v // v ∈ dpTrivialNo.graph.vertices} = 1 := by
        rw [Nat.card_eq_fintype_card, Graph.card_vertexSubtype]
        simp [dpTrivialNo]
      have hle := SimpleGraph.treewidth_le_natCard_sub_one dpTrivialNo.graph.induced
      rw [hcard] at hle
      omega
    rw [htw0]
    simp [dpTrivialNo]
  | true =>
    have hL := compressPalette_numColors_of_valid hvp
    have hcand_le : (compressedColors x).length ≤ x.numUsedColors + 1 := by
      rw [← length_precolorUsedColors_eq_numUsedColors hvp]
      unfold compressedColors
      dsimp only
      split_ifs
      · simp
      · exact Nat.le_succ _
    have htw_eq : (compressPalette x).graph.induced.treewidth = x.graph.induced.treewidth := by
      have hG := compressPalette_graph_of_valid hvp
      rw [hG]
    rw [hL, htw_eq]
    omega

private theorem computableInPolyTime_compressedColors :
    ComputableInPolyTime compressedColors encHappyColoringInstance (encList encNat) := by
  unfold compressedColors
  have hused := computableInPolyTime_precolorUsedColors
  have hfresh := computableInPolyTime_firstFreshNat.comp hused
  have hcond := ComputableInPolyTime.binary_lt.comp (hfresh.prod computableInPolyTime_numColors)
  have hcons : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        firstFreshNat (precolorUsedColors x) :: precolorUsedColors x)
      encHappyColoringInstance (encList encNat) :=
    ((ComputableInPolyTime.cons encNat).comp (hfresh.prod hused)).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.ite hcond hcons hused

/-- `compressPalette` is computable in polynomial time. -/
theorem computableInPolyTime_compressPalette :
    ComputableInPolyTime compressPalette encHappyColoringInstance encHappyColoringInstance := by
  unfold compressPalette
  have hvp := computableInPolyTime_validPrecolors
  have hcand := computableInPolyTime_compressedColors
  have hlen : ComputableInPolyTime (fun x : HappyColoringInstance => (compressedColors x).length)
      encHappyColoringInstance encNat :=
    (ComputableInPolyTime.length_list_binary encNat).comp hcand
  have hV : ComputableInPolyTime (fun x : HappyColoringInstance => x.graph.vertices)
      encHappyColoringInstance (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp (computableInPolyTime_graph.of_enc_eq fun _ => rfl)
  have hpre : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        x.graph.vertices.map fun v =>
          (x.precolorAt v).map fun col => (compressedColors x).idxOf col)
      encHappyColoringInstance (encList (encOption encNat)) := by
    refine ComputableInPolyTime.mapWithInput hV ?_
    refine ComputableInPolyTime.optionMapWithInput computableInPolyTime_precolorAt ?_
    let encR := encPair (encPair encHappyColoringInstance encNat) encNat
    have hx : ComputableInPolyTime
        (fun r : (HappyColoringInstance × ℕ) × ℕ => r.1.1) encR encHappyColoringInstance :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hcol : ComputableInPolyTime
        (fun r : (HappyColoringInstance × ℕ) × ℕ => r.2) encR encNat :=
      ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.idxOf encNat).comp ((hcand.comp hx).prod hcol))
  have hmk := computableInPolyTime_mkHappy computableInPolyTime_graph hlen hpre
    computableInPolyTime_target
  exact ComputableInPolyTime.ite (ComputableInPolyTime.bool_not.comp hvp)
    (ComputableInPolyTime.const dpTrivialNo) hmk

/-! ### 2. Safe capped integer power `powCapped` -/

/-- Capped power `min (B + 1) (b ^ e)`, computed by iterating capped multiplication `e` times so
intermediate values stay bounded by `B + 1`. -/
@[expose]
def powCapped (b e B : ℕ) : ℕ :=
  (fun a => min (B + 1) (a * b))^[e] 1

theorem powCapped_eq_min (b e B : ℕ) : powCapped b e B = min (B + 1) (b ^ e) := by
  unfold powCapped
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    cases b with
    | zero => simp
    | succ b' =>
      by_cases h : (b' + 1) ^ e ≤ B + 1
      · rw [Nat.min_eq_right h]
      · have h1 : B + 1 ≤ (b' + 1) ^ e := by omega
        rw [Nat.min_eq_left h1]
        have h2 : B + 1 ≤ (B + 1) * (b' + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos b')
        have h3 : B + 1 ≤ (b' + 1) ^ e * (b' + 1) :=
          h1.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos b'))
        rw [Nat.min_eq_left h2, Nat.min_eq_left h3]

theorem powCapped_le_succ (b e B : ℕ) : powCapped b e B ≤ B + 1 := by
  rw [powCapped_eq_min]
  exact Nat.min_le_left _ _

theorem powCapped_le_iff {b e B : ℕ} : powCapped b e B ≤ B ↔ b ^ e ≤ B := by
  rw [powCapped_eq_min]
  omega

theorem powCapped_eq_pow {b e B : ℕ} (h : b ^ e ≤ B) : powCapped b e B = b ^ e := by
  rw [powCapped_eq_min]
  omega

theorem computableInPolyTime_powCapped :
    ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) => powCapped q.1 q.2.1 q.2.2)
      (encPair encNat (encPair encUnary encUnary)) encNat := by
  unfold powCapped
  let encQ := encPair encNat (encPair encUnary encUnary)
  have he : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) => q.2.1) encQ encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hinit : ComputableInPolyTime (fun _ : ℕ × (ℕ × ℕ) => (1 : ℕ)) encQ encNat :=
    ComputableInPolyTime.const 1
  have hstep : ComputableInPolyTime
      (fun r : (ℕ × (ℕ × ℕ)) × ℕ => min (r.1.2.2 + 1) (r.2 * r.1.1))
      (encPair encQ encNat) encNat := by
    let encR := encPair encQ encNat
    have hb : ComputableInPolyTime (fun r : (ℕ × (ℕ × ℕ)) × ℕ => r.1.1) encR encNat :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hB1 : ComputableInPolyTime (fun r : (ℕ × (ℕ × ℕ)) × ℕ => r.1.2.2 + 1) encR encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_succ.comp
          ((ComputableInPolyTime.snd _ _).comp
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))))
    have ha : ComputableInPolyTime (fun r : (ℕ × (ℕ × ℕ)) × ℕ => r.2) encR encNat :=
      ComputableInPolyTime.snd _ _
    have hmul : ComputableInPolyTime (fun r : (ℕ × (ℕ × ℕ)) × ℕ => r.2 * r.1.1) encR encNat :=
      ComputableInPolyTime.binary_mul' ha hb
    have hcond : ComputableInPolyTime
        (fun r : (ℕ × (ℕ × ℕ)) × ℕ => decide (r.1.2.2 + 1 ≤ r.2 * r.1.1)) encR encBool :=
      ComputableInPolyTime.binary_le.comp (hB1.prod hmul)
    exact (ComputableInPolyTime.ite hcond hB1 hmul).of_enc_eq fun r => by
      by_cases h : r.1.2.2 + 1 ≤ r.2 * r.1.1
      · simp only [h, decide_true, ↓reduceIte, Nat.min_eq_left h]
      · have hgt : r.2 * r.1.1 ≤ r.1.2.2 + 1 := by omega
        simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right hgt]
  refine ComputableInPolyTime.iterateWith
    (step := fun q : ℕ × (ℕ × ℕ) => fun a : ℕ => min (q.2.2 + 1) (a * q.1))
    (ComputableInPolyTime.id' (encIn := encQ)) he hinit hstep
    (bound := fun q => (encQ q).length + 4)
    (PolyBounded.of_forall_le 4 1 fun _ => by simp only [pow_one, encQ]; omega) ?_
  intro q i _
  have hle : (fun a => min (q.2.2 + 1) (a * q.1))^[i] 1 ≤ q.2.2 + 1 := by
    simpa only [powCapped] using powCapped_le_succ q.1 i q.2.2
  have h1 := length_encNat_le_log2 hle
  have h2 := Nat.log2_le_self (q.2.2 + 1)
  have hB_un : (encUnary q.2.2).length = q.2.2 := List.length_replicate
  have hlen_B : q.2.2 ≤ (encQ q).length := by
    simp only [encQ, length_encPair, hB_un]
    omega
  omega

theorem computableInPolyTime_powCapped_unary :
    ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) => powCapped q.1 q.2.1 q.2.2)
      (encPair encNat (encPair encUnary encUnary)) encUnary := by
  let encQ := encPair encNat (encPair encUnary encUnary)
  have hB1 : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) => q.2.2 + 1) encQ encUnary :=
    ComputableInPolyTime.unary_succ.comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  exact ComputableInPolyTime.binary_to_unary_bounded computableInPolyTime_powCapped hB1
    fun q => powCapped_le_succ q.1 q.2.1 q.2.2

/-! ### 3. Base-`L` bag coloring codes -/

/-- The `d`-th base-`L` digit of `code`, computed using `powCapped L d B`. -/
@[expose]
def bagDigit (L B code d : ℕ) : ℕ :=
  (code / powCapped L d B) % L

/-- The color assigned to vertex `u` in `bag` by base-`L` code `code`. -/
@[expose]
def bagColorAt (L B : ℕ) (bag : List ℕ) (code u : ℕ) : ℕ :=
  bagDigit L B code (bag.idxOf u)

theorem bagColorAt_eq_bagDigit (L B : ℕ) (bag : List ℕ) (code u : ℕ) :
    bagColorAt L B bag code u = bagDigit L B code (bag.idxOf u) :=
  rfl

/-- Check that base-`L` coloring code `code` on `bag` respects all precolors of `x`. -/
@[expose]
def bagCodeValid (x : HappyColoringInstance) (B : ℕ) (bag : List ℕ) (code : ℕ) : Bool :=
  (List.range bag.length).all fun d =>
    match x.precolorAt (bag.getD d 0) with
    | none => true
    | some col => decide (bagDigit x.numColors B code d = col)

/-- Check that base-`L` coloring codes `code₁` on `bag₁` and `code₂` on `bag₂` agree on
`bag₁ ∩ bag₂`. -/
@[expose]
def bagCodesAgree (L B : ℕ) (bag₁ : List ℕ) (code₁ : ℕ) (bag₂ : List ℕ) (code₂ : ℕ) : Bool :=
  bag₁.all fun u =>
    !(bag₂.any fun v => decide (v = u)) ||
      decide (bagColorAt L B bag₁ code₁ u = bagColorAt L B bag₂ code₂ u)

theorem bagDigit_lt {L B code d : ℕ} (hL : 0 < L) : bagDigit L B code d < L :=
  Nat.mod_lt _ hL

theorem bagColorAt_lt {L B : ℕ} {bag : List ℕ} {code u : ℕ} (hL : 0 < L) :
    bagColorAt L B bag code u < L :=
  bagDigit_lt hL

theorem exists_bagCode_of_fn {L B m : ℕ} (hL : 0 < L) (hB : L ^ m ≤ B)
    (f : ℕ → ℕ) (hf : ∀ d < m, f d < L) :
    ∃ code < L ^ m, ∀ d < m, bagDigit L B code d = f d := by
  induction m with
  | zero => exact ⟨0, by simp, fun d hd => by omega⟩
  | succ k ih =>
    have hBk : L ^ k ≤ B := (Nat.pow_le_pow_right hL (Nat.le_succ k)).trans hB
    obtain ⟨c₀, hc₀, hdig⟩ := ih hBk (fun d hd => hf d (Nat.lt_succ_of_lt hd))
    let code := c₀ + f k * L ^ k
    have hfk : f k < L := hf k (Nat.lt_succ_self k)
    have hlt : code < L ^ (k + 1) := by
      have h1 : f k * L ^ k + L ^ k ≤ L * L ^ k := by
        have : f k + 1 ≤ L := hfk
        calc f k * L ^ k + L ^ k = (f k + 1) * L ^ k := by ring
          _ ≤ L * L ^ k := Nat.mul_le_mul_right _ this
      rw [pow_succ']
      dsimp only [code]
      omega
    refine ⟨code, hlt, fun d hd => ?_⟩
    have hpow_le : L ^ d ≤ B := (Nat.pow_le_pow_right hL hd.le).trans hB
    unfold bagDigit
    rw [powCapped_eq_pow hpow_le]
    by_cases hdk : d < k
    · have hksub : L ^ k = L ^ (k - d) * L ^ d := by
        rw [← pow_add, Nat.sub_add_cancel hdk.le]
      have hpos : 0 < L ^ d := pow_pos hL d
      have hdiv : code / L ^ d = c₀ / L ^ d + f k * L ^ (k - d) := by
        dsimp only [code]
        rw [hksub, ← mul_assoc, Nat.add_mul_div_right _ _ hpos]
      have hdvd : L ∣ f k * L ^ (k - d) := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - d ≠ 0)
        rw [hr, pow_succ]
        exact dvd_mul_of_dvd_right (dvd_mul_left L _) _
      rw [hdiv, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod]
      have hpow_d := powCapped_eq_pow ((Nat.pow_le_pow_right hL hdk.le).trans hBk)
      have := hdig d hdk
      unfold bagDigit at this
      rwa [hpow_d] at this
    · have hdeq : d = k := by omega
      subst hdeq
      have hpos : 0 < L ^ d := pow_pos hL d
      have hdiv : code / L ^ d = f d := by
        dsimp only [code]
        rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hc₀, zero_add]
      rw [hdiv, Nat.mod_eq_of_lt hfk]

theorem exists_bagCode_of_coloring {L B : ℕ} {bag : List ℕ}
    (hL : 0 < L) (hB : L ^ bag.length ≤ B) (col : ℕ → ℕ) (hcol : ∀ u ∈ bag, col u < L) :
    ∃ code < L ^ bag.length, ∀ u ∈ bag, bagColorAt L B bag code u = col u := by
  let f : ℕ → ℕ := fun d => if h : d < bag.length then col bag[d] else 0
  have hf : ∀ d < bag.length, f d < L := fun d hd => by
    simp only [f, hd, ↓reduceDIte]
    exact hcol _ (List.getElem_mem hd)
  obtain ⟨code, hlt, hdig⟩ := exists_bagCode_of_fn hL hB f hf
  refine ⟨code, hlt, fun u hu => ?_⟩
  unfold bagColorAt
  have hidx : bag.idxOf u < bag.length := List.idxOf_lt_length_of_mem hu
  rw [hdig _ hidx]
  simp only [f, hidx, ↓reduceDIte, List.getElem_idxOf]

theorem bagCodeValid_eq_true_iff {x : HappyColoringInstance} {B : ℕ} {bag : List ℕ}
    (hnd : bag.Nodup) {code : ℕ} :
    bagCodeValid x B bag code = true ↔
      ∀ u ∈ bag, ∀ col, x.precolorAt u = some col →
        bagColorAt x.numColors B bag code u = col := by
  unfold bagCodeValid
  rw [List.all_eq_true]
  constructor
  · intro hall u hu col hpc
    have hidx : bag.idxOf u < bag.length := List.idxOf_lt_length_of_mem hu
    have h := hall (bag.idxOf u) (List.mem_range.mpr hidx)
    rw [list_getD_eq_getElem_dp _ _ _ hidx, List.getElem_idxOf hidx, hpc] at h
    exact of_decide_eq_true h
  · intro h d hd
    have hlt := List.mem_range.mp hd
    rw [list_getD_eq_getElem_dp _ _ _ hlt]
    cases hpc : x.precolorAt bag[d] with
    | none => rfl
    | some col =>
      simp only [decide_eq_true_eq]
      have hidx_eq : bag.idxOf bag[d] = d := hnd.idxOf_getElem d hlt
      have := h bag[d] (List.getElem_mem hlt) col hpc
      unfold bagColorAt at this
      rwa [hidx_eq] at this

theorem bagCodesAgree_eq_true_iff {L B : ℕ} {bag₁ : List ℕ} {code₁ : ℕ}
    {bag₂ : List ℕ} {code₂ : ℕ} :
    bagCodesAgree L B bag₁ code₁ bag₂ code₂ = true ↔
      ∀ u ∈ bag₁, u ∈ bag₂ → bagColorAt L B bag₁ code₁ u = bagColorAt L B bag₂ code₂ u := by
  unfold bagCodesAgree
  rw [List.all_eq_true]
  constructor
  · intro hall u hu₁ hu₂
    have h := hall u hu₁
    have hany : bag₂.any (fun v => decide (v = u)) = true :=
      List.any_eq_true.mpr ⟨u, hu₂, decide_eq_true rfl⟩
    simp only [hany, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
    exact h
  · intro h u hu₁
    by_cases hu₂ : u ∈ bag₂
    · have hany : bag₂.any (fun v => decide (v = u)) = true :=
        List.any_eq_true.mpr ⟨u, hu₂, decide_eq_true rfl⟩
      simp only [hany, Bool.not_true, Bool.false_or, decide_eq_true_eq]
      exact h u hu₁ hu₂
    · have hany : bag₂.any (fun v => decide (v = u)) = false :=
        List.any_eq_false.mpr fun v hv => by
          simp only [decide_eq_true_eq]; intro heq; exact hu₂ (heq ▸ hv)
      simp [hany]

theorem computableInPolyTime_bagDigit :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => bagDigit q.1.1 q.1.2 q.2.1 q.2.2)
      (encPair (encPair encNat encUnary) (encPair encNat encUnary)) encNat := by
  unfold bagDigit
  let encQ := encPair (encPair encNat encUnary) (encPair encNat encUnary)
  have hL : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1) encQ encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hB : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.2) encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hcode : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.1) encQ encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hd : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.2) encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hpow : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) => powCapped q.1.1 q.2.2 q.1.2) encQ encNat :=
    computableInPolyTime_powCapped.comp (hL.prod (hd.prod hB))
  have hdiv : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.1 / powCapped q.1.1 q.2.2 q.1.2) encQ encNat :=
    ComputableInPolyTime.binary_div' hcode hpow
  exact ComputableInPolyTime.binary_mod' hdiv hL

theorem computableInPolyTime_bagColorAt :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ) => bagColorAt q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encPair (encPair (encPair encNat encUnary) (encList encNat)) (encPair encNat encNat))
      encNat := by
  unfold bagColorAt
  let encQ := encPair (encPair (encPair encNat encUnary) (encList encNat)) (encPair encNat encNat)
  have hL : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ) => q.1.1.1) encQ encNat :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hB : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ) => q.1.1.2) encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hbag : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ) => q.1.2) encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hcode : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ) => q.2.1) encQ encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hu : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ) => q.2.2) encQ encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hidx : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ) => q.1.2.idxOf q.2.2) encQ encUnary :=
    (ComputableInPolyTime.idxOf encNat).comp (hbag.prod hu)
  exact (computableInPolyTime_bagDigit.comp ((hL.prod hB).prod (hcode.prod hidx))).of_enc_eq
    fun _ => rfl

theorem computableInPolyTime_bagCodeValid :
    ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × (List ℕ × ℕ) =>
        bagCodeValid q.1.1 q.1.2 q.2.1 q.2.2)
      (encPair (encPair encHappyColoringInstance encUnary) (encPair (encList encNat) encNat))
      encBool := by
  unfold bagCodeValid
  let encQ := encPair (encPair encHappyColoringInstance encUnary) (encPair (encList encNat) encNat)
  have hbag : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × (List ℕ × ℕ) => q.2.1) encQ (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hrng : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × (List ℕ × ℕ) => List.range q.2.1.length)
      encQ (encList encUnary) :=
    ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encNat).comp hbag)
  refine ComputableInPolyTime.allWithInput hrng ?_
  let encR := encPair encQ encUnary
  have hq : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × ℕ) × (List ℕ × ℕ)) × ℕ => r.1) encR encQ :=
    ComputableInPolyTime.fst _ _
  have hd : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × ℕ) × (List ℕ × ℕ)) × ℕ => r.2) encR encUnary :=
    ComputableInPolyTime.snd _ _
  have hx : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × ℕ) × (List ℕ × ℕ)) × ℕ => r.1.1.1)
      encR encHappyColoringInstance :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hq)
  have hB : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × ℕ) × (List ℕ × ℕ)) × ℕ => r.1.1.2) encR encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hq)
  have hbag' : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × ℕ) × (List ℕ × ℕ)) × ℕ => r.1.2.1)
      encR (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hq)
  have hcode : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × ℕ) × (List ℕ × ℕ)) × ℕ => r.1.2.2) encR encNat :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hq)
  have hv : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × ℕ) × (List ℕ × ℕ)) × ℕ => r.1.2.1.getD r.2 0)
      encR encNat :=
    ComputableInPolyTime.listGetDWithInput hbag' hd 0
  have hpc : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × ℕ) × (List ℕ × ℕ)) × ℕ =>
        r.1.1.1.precolorAt (r.1.2.1.getD r.2 0)) encR (encOption encNat) :=
    computableInPolyTime_precolorAt.comp (hx.prod hv)
  have hdig : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × ℕ) × (List ℕ × ℕ)) × ℕ =>
        bagDigit r.1.1.1.numColors r.1.1.2 r.1.2.2 r.2) encR encNat :=
    (computableInPolyTime_bagDigit.comp
      (((computableInPolyTime_numColors.comp hx).prod hB).prod (hcode.prod hd))).of_enc_eq
      fun _ => rfl
  refine (ComputableInPolyTime.optionElimWithInput hpc (ComputableInPolyTime.const true) ?_)
    |>.of_enc_eq fun r => by cases r.1.1.1.precolorAt (r.1.2.1.getD r.2 0) <;> rfl
  exact ComputableInPolyTime.decide_eq'
    (hdig.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)

theorem computableInPolyTime_bagCodesAgree :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ)) =>
        bagCodesAgree q.1.1 q.1.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2)
      (encPair (encPair encNat encUnary)
        (encPair (encPair (encList encNat) encNat) (encPair (encList encNat) encNat)))
      encBool := by
  unfold bagCodesAgree
  let encQ := encPair (encPair encNat encUnary)
    (encPair (encPair (encList encNat) encNat) (encPair (encList encNat) encNat))
  have hbag1 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ)) => q.2.1.1) encQ (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  refine ComputableInPolyTime.allWithInput hbag1 ?_
  let encR := encPair encQ encNat
  have hq : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ))) × ℕ => r.1) encR encQ :=
    ComputableInPolyTime.fst _ _
  have hu : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ))) × ℕ => r.2) encR encNat :=
    ComputableInPolyTime.snd _ _
  have hLB : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ))) × ℕ => r.1.1)
      encR (encPair encNat encUnary) :=
    (ComputableInPolyTime.fst _ _).comp hq
  have hb1 : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ))) × ℕ => r.1.2.1.1)
      encR (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hq))
  have hc1 : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ))) × ℕ => r.1.2.1.2) encR encNat :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hq))
  have hb2 : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ))) × ℕ => r.1.2.2.1)
      encR (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hq))
  have hc2 : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ))) × ℕ => r.1.2.2.2) encR encNat :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hq))
  have hmem2 : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ))) × ℕ =>
        r.1.2.2.1.any fun v => decide (v = r.2)) encR encBool := by
    refine ComputableInPolyTime.anyWithInput hb2 ?_
    exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
      (hu.comp (ComputableInPolyTime.fst _ _))
  have hcol1 : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ))) × ℕ =>
        bagColorAt r.1.1.1 r.1.1.2 r.1.2.1.1 r.1.2.1.2 r.2) encR encNat :=
    (computableInPolyTime_bagColorAt.comp ((hLB.prod hb1).prod (hc1.prod hu))).of_enc_eq
      fun _ => rfl
  have hcol2 : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ))) × ℕ =>
        bagColorAt r.1.1.1 r.1.1.2 r.1.2.2.1 r.1.2.2.2 r.2) encR encNat :=
    (computableInPolyTime_bagColorAt.comp ((hLB.prod hb2).prod (hc2.prod hu))).of_enc_eq
      fun _ => rfl
  exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hmem2)
    (ComputableInPolyTime.decide_eq' hcol1 hcol2)

/-! ### 4. Polynomial-time Option-list maximum and sum combinators -/

/-- Maximum value among all `some v` elements in `l` (`none` if every element is `none`). -/
@[expose]
def maxOptionList (l : List (Option ℕ)) : Option ℕ :=
  let vals := (l.filter Option.isSome).map fun o => o.getD 0
  vals.find? fun v => vals.all fun w => decide (w ≤ v)

/-- Sum of all elements of `l` if every element is `some _`, otherwise `none`. -/
@[expose]
def sumOptionList (l : List (Option ℕ)) : Option ℕ :=
  if l.all Option.isSome then some ((l.map fun o => o.getD 0).sum) else none

private theorem exists_list_max {l : List ℕ} (hne : l ≠ []) :
    ∃ m ∈ l, ∀ w ∈ l, w ≤ m := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil => exact ⟨a, List.mem_cons_self, fun w hw => by simp_all⟩
    | cons b t' =>
      obtain ⟨m, hm, hle⟩ := ih (List.cons_ne_nil b t')
      by_cases hab : a ≤ m
      · refine ⟨m, List.mem_cons_of_mem _ hm, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hwt
        · exact hab
        · exact hle w hwt
      · refine ⟨a, List.mem_cons_self, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hwt
        · exact le_rfl
        · exact (hle w hwt).trans (by omega)

private theorem mem_vals_iff {l : List (Option ℕ)} {v : ℕ} :
    v ∈ ((l.filter Option.isSome).map fun o => o.getD 0) ↔ some v ∈ l := by
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨o, ⟨ho, hsome⟩, hget⟩
    obtain ⟨w, rfl⟩ := Option.isSome_iff_exists.mp hsome
    simp only [Option.getD_some] at hget
    exact hget ▸ ho
  · intro h
    exact ⟨some v, ⟨h, rfl⟩, rfl⟩

theorem maxOptionList_eq_none_iff {l : List (Option ℕ)} :
    maxOptionList l = none ↔ ∀ o ∈ l, o = none := by
  unfold maxOptionList
  set vals := (l.filter Option.isSome).map fun o => o.getD 0
  constructor
  · intro h o ho
    cases o with
    | none => rfl
    | some v =>
      exfalso
      have hv : v ∈ vals := mem_vals_iff.mpr ho
      have hne : vals ≠ [] := fun hemp => by rw [hemp] at hv; exact List.not_mem_nil hv
      obtain ⟨m, hm, hmax⟩ := exists_list_max hne
      have hpred : (vals.all fun w => decide (w ≤ m)) = true :=
        List.all_eq_true.mpr fun w hw => decide_eq_true (hmax w hw)
      have := List.find?_eq_none.mp h m hm
      rw [hpred] at this
      exact this rfl
  · intro hall
    have hnil : vals = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v hv
      have hmem := mem_vals_iff.mp hv
      exact Option.some_ne_none v (hall (some v) hmem)
    simp [hnil]

theorem maxOptionList_eq_some_iff {l : List (Option ℕ)} {m : ℕ} :
    maxOptionList l = some m ↔ some m ∈ l ∧ ∀ v, some v ∈ l → v ≤ m := by
  unfold maxOptionList
  dsimp only
  set vals := (l.filter Option.isSome).map fun o => o.getD 0
  constructor
  · intro h
    have hm_mem : m ∈ vals := List.mem_of_find?_eq_some h
    have hm_pred : (vals.all fun w => decide (w ≤ m)) = true :=
      List.find?_some (p := fun v => vals.all fun w => decide (w ≤ v)) h
    refine ⟨mem_vals_iff.mp hm_mem, fun v hv => ?_⟩
    exact of_decide_eq_true (List.all_eq_true.mp hm_pred v (mem_vals_iff.mpr hv))
  · rintro ⟨hm, hmax⟩
    have hm_mem : m ∈ vals := mem_vals_iff.mpr hm
    cases hfind : vals.find? fun v => vals.all fun w => decide (w ≤ v) with
    | none =>
      have hpred : (vals.all fun w => decide (w ≤ m)) = true :=
        List.all_eq_true.mpr fun w hw => decide_eq_true (hmax w (mem_vals_iff.mp hw))
      have := List.find?_eq_none.mp hfind m hm_mem
      rw [hpred] at this
      exact absurd rfl this
    | some m' =>
      have hm'_mem := List.mem_of_find?_eq_some hfind
      have hm'_pred := List.find?_some (p := fun v => vals.all fun w => decide (w ≤ v)) hfind
      have h1 : m' ≤ m := hmax m' (mem_vals_iff.mp hm'_mem)
      have h2 : m ≤ m' := of_decide_eq_true (List.all_eq_true.mp hm'_pred m hm_mem)
      have heq : m' = m := by omega
      rw [heq]

theorem sumOptionList_eq_some_iff {l : List (Option ℕ)} {s : ℕ} :
    sumOptionList l = some s ↔
      (∀ o ∈ l, o.isSome = true) ∧ (l.map fun o => o.getD 0).sum = s := by
  unfold sumOptionList
  by_cases hall : l.all Option.isSome = true
  · simp only [hall, ↓reduceIte, Option.some.injEq]
    exact ⟨fun h => ⟨List.all_eq_true.mp hall, h⟩, fun h => h.2⟩
  · have hf : l.all Option.isSome = false := Bool.eq_false_iff.mpr hall
    simp only [hf, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
    rintro ⟨h, _⟩
    exact hall (List.all_eq_true.mpr h)

theorem computableInPolyTime_maxOptionList :
    ComputableInPolyTime maxOptionList (encList (encOption encNat)) (encOption encNat) := by
  unfold maxOptionList
  have hfilt : ComputableInPolyTime
      (fun l : List (Option ℕ) => l.filter Option.isSome)
      (encList (encOption encNat)) (encList (encOption encNat)) :=
    ComputableInPolyTime.filter (ComputableInPolyTime.optionIsSome (encB := encNat)
      ComputableInPolyTime.id')
  have hvals : ComputableInPolyTime
      (fun l : List (Option ℕ) => (l.filter Option.isSome).map fun o => o.getD 0)
      (encList (encOption encNat)) (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact ComputableInPolyTime.optionGetDWithInput (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.const 0)
  have hfind : ComputableInPolyTime
      (fun vals : List ℕ => vals.find? fun v => vals.all fun w => decide (w ≤ v))
      (encList encNat) (encOption encNat) := by
    refine ComputableInPolyTime.findWithInput ComputableInPolyTime.id' ?_
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.fst _ _) ?_
    exact ComputableInPolyTime.binary_le.comp
      ((ComputableInPolyTime.snd _ _).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
  exact hfind.comp hvals

theorem computableInPolyTime_sumOptionList :
    ComputableInPolyTime sumOptionList (encList (encOption encNat)) (encOption encNat) := by
  unfold sumOptionList
  have hall : ComputableInPolyTime (fun l : List (Option ℕ) => l.all Option.isSome)
      (encList (encOption encNat)) encBool :=
    ComputableInPolyTime.allWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.optionIsSome (encB := encNat) (ComputableInPolyTime.snd _ _))
  have hvals : ComputableInPolyTime
      (fun l : List (Option ℕ) => l.map fun o => o.getD 0)
      (encList (encOption encNat)) (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput ComputableInPolyTime.id' ?_
    exact ComputableInPolyTime.optionGetDWithInput (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.const 0)
  have hsum : ComputableInPolyTime
      (fun l : List (Option ℕ) => some ((l.map fun o => o.getD 0).sum))
      (encList (encOption encNat)) (encOption encNat) :=
    (ComputableInPolyTime.optionSome encNat).comp (ComputableInPolyTime.binary_sum.comp hvals)
  exact ComputableInPolyTime.ite hall hsum (ComputableInPolyTime.const none)

end

end Papers.arxiv_1708_03853
