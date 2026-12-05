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

public import Papers.arxiv_1708_03853.Defs
public import Papers.arxiv_1708_03853.FPTFramework
public import Papers.arxiv_1708_03853.PartMatching
public import Papers.arxiv_1708_03853.Cographs
public import Papers.arxiv_1708_03853.NPCompleteness
public import Papers.arxiv_1708_03853.ModulatorMHE
public import Papers.arxiv_1708_03853.CliqueModulatorLemma

import CslibFrontier.Computability.Complexity.Problems.Clique
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Theorem 3 (MHE): FPT Algorithm Parameterized by Clique Modulator

This module formalizes the `MHE` half of Theorem 3 of Misra–Reddy (`arXiv:1708.03853`), showing
that `MaxHappyEdges` is fixed-parameter tractable when parameterized by the clique modulator number
`cliqueModulatorNum x.graph` (with polynomial dependence on `x.numColors`).

Given a clique modulator `X` of size `d` (with clique complement `C = V \ X`):
- If `|C_U| ≤ d + 1`, absorb `C_U` into `X' := X ++ C_U` (size `≤ 2d + 1`) so every vertex in the
  remaining clique `C_P` is precolored, and solve via `ModulatorMHE`.
- If `|C_U| > d + 1`, by Lemma 1 (`cliqueUncolored_monochromatic_of_optimal`) every optimal
  coloring assigns a single color to all of `C_U`; try each candidate color in `candidateColors x`
  (`≤ n + 1` choices), precolor all of `C_U` with it, and solve via `ModulatorMHE`.

## Main results

* `Papers.arxiv_1708_03853.maxHappyEdges_mem_FPT_cliqueModulator`: Theorem 3 (`MHE` half).

## References

* Neeldhara Misra, I. Vinod Reddy, *The Parameterized Complexity of Happy Colorings*,
  arXiv:1708.03853 (2017), Theorem 3.
-/

namespace Papers.arxiv_1708_03853

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### 1. All-precolored clique `MHE` subroutine and budgeted clique-modulator decider -/

/-- Number of happy edges inside a precolored clique `C`. -/
private def mheCCPreScore (x : HappyColoringInstance) (C : List ℕ) : ℕ :=
  ((List.range C.length).map fun i =>
    ((List.range C.length).filter fun j =>
      decide (i < j) &&
      decide (x.precolorAt (C.getD i 0) = x.precolorAt (C.getD j 0))).length).sum

/-- Decision subroutine for `MHE` when `X` is a clique modulator and every vertex of `C = V \ X`
is precolored (valid whenever `X.length ^ X.length ≤ B`). -/
private def mheAllPreCliqueTry (x : HappyColoringInstance) (X C : List ℕ) (B : ℕ) : Bool :=
  let d := X.length
  if decide (d = 0) then decide (x.target ≤ mheCCPreScore x C)
  else
    (List.range (min B (d ^ d))).any fun code =>
      mheCodeValid x X code &&
      decide (x.target ≤ mheXXScore x.graph X code + mheCCPreScore x C +
        mhePreCrossScore x X C code)

/-- Budgeted `MHE` decider parameterized by clique modulator number. -/
private def tryMHEClique (p : HappyColoringInstance × ℕ) : Option Bool :=
  let x := p.1
  let B := p.2
  if !validPrecolors x then some false
  else
    match findVertexCoverInBudget x.graph.compl B with
    | none => none
    | some X =>
      let d := X.length
      let V := x.graph.distinctVertices
      let C := V.filter fun w => !(X.any fun u => decide (u = w))
      let Cu := C.filter fun w => !(x.precolorAt w).isSome
      let Cp := C.filter fun w => (x.precolorAt w).isSome
      if decide (Cu.length ≤ d + 1) then
        let X' := X ++ Cu
        let d' := X'.length
        if decide (B < d' ^ d') then none
        else some (mheAllPreCliqueTry x X' Cp B)
      else
        if decide (B < d ^ d) then none
        else
          some ((candidateColors x).any fun col =>
            mheAllPreCliqueTry (precolorAllWith x Cu col) X C B)

/-! ### 2. Soundness and completeness of `tryMHEClique` -/

private theorem mheCCPreScore_eq_card {x : HappyColoringInstance} {C : List ℕ}
    (hC_nodup : C.Nodup) (hCV : ∀ w ∈ C, w ∈ x.graph.vertices)
    (hC_clique : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → x.graph.toSimpleGraph.Adj u v)
    (hC_pre : ∀ w ∈ C, (x.precolorAt w).isSome = true)
    (c : {v // v ∈ x.graph.vertices} → Fin x.numColors) (hext : x.ExtendsPrecoloring c) :
    mheCCPreScore x C = ((happyEdges x.graph.induced c).filter (edgeBothIn C)).card := by
  classical
  unfold mheCCPreScore
  set m := C.length
  have hsum : ((List.range m).map fun i =>
      ((List.range m).filter fun j =>
        decide (i < j) &&
        decide (x.precolorAt (C.getD i 0) = x.precolorAt (C.getD j 0))).length).sum =
      ((Finset.range m ×ˢ Finset.range m).filter fun q =>
        q.1 < q.2 ∧ x.precolorAt (C.getD q.1 0) = x.precolorAt (C.getD q.2 0)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    rw [sum_map_eq_sum_toFinset_nodup List.nodup_range]
    have hrf : (List.range m).toFinset = Finset.range m := by
      ext i; simp only [List.mem_toFinset, List.mem_range, Finset.mem_range]
    rw [hrf]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    have hsub : ((List.range m).filter fun j =>
        decide (i < j) &&
        decide (x.precolorAt (C.getD i 0) = x.precolorAt (C.getD j 0))).toFinset =
        (Finset.range m).filter fun j =>
          i < j ∧ x.precolorAt (C.getD i 0) = x.precolorAt (C.getD j 0) := by
      ext j
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter,
        Finset.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    rw [hsub, Finset.card_filter]
  rw [hsum]
  refine Finset.card_bij
    (fun q hq =>
      let hi := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
      let hj := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
      s(⟨C.getD q.1 0, hCV _ (by rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)⟩,
        ⟨C.getD q.2 0, hCV _ (by rw [list_getD_eq_getElem _ _ _ hj]; exact List.getElem_mem hj)⟩))
    ?_ ?_ ?_
  · intro q hq
    have hf := Finset.mem_filter.mp hq
    have hi := Finset.mem_range.mp (Finset.mem_product.mp hf.1).1
    have hj := Finset.mem_range.mp (Finset.mem_product.mp hf.1).2
    have hmi : C.getD q.1 0 ∈ C := by
      rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi
    have hmj : C.getD q.2 0 ∈ C := by
      rw [list_getD_eq_getElem _ _ _ hj]; exact List.getElem_mem hj
    have hne : C.getD q.1 0 ≠ C.getD q.2 0 := by
      rw [list_getD_eq_getElem _ _ _ hi, list_getD_eq_getElem _ _ _ hj]
      intro heq
      have := (List.Nodup.getElem_inj_iff hC_nodup).mp heq
      omega
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hC_pre _ hmi)
    have hcj : x.precolorAt (C.getD q.2 0) = some ci := hf.2.2.symm.trans hci
    have hce : c ⟨C.getD q.1 0, hCV _ hmi⟩ = c ⟨C.getD q.2 0, hCV _ hmj⟩ :=
      Fin.ext ((hext _ ci hci).trans (hext _ ci hcj).symm)
    refine Finset.mem_filter.mpr ⟨mem_happyEdges.mpr (isHappyEdge_mk_iff.mpr
      ⟨Graph.induced_adj.mpr (hC_clique _ hmi _ hmj hne), hce⟩), ⟨hmi, hmj⟩⟩
  · intro q₁ h₁ q₂ h₂ heq
    have hi1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).1
    have hj1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).2
    have hi2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).1
    have hj2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).2
    have hlt1 := (Finset.mem_filter.mp h₁).2.1
    have hlt2 := (Finset.mem_filter.mp h₂).2.1
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have ha' : C[q₁.1]'hi1 = C[q₂.1]'hi2 := by
        simpa only [list_getD_eq_getElem _ _ _ hi1, list_getD_eq_getElem _ _ _ hi2] using
          congrArg Subtype.val ha
      have hb' : C[q₁.2]'hj1 = C[q₂.2]'hj2 := by
        simpa only [list_getD_eq_getElem _ _ _ hj1, list_getD_eq_getElem _ _ _ hj2] using
          congrArg Subtype.val hb
      exact Prod.ext ((List.Nodup.getElem_inj_iff hC_nodup).mp ha')
        ((List.Nodup.getElem_inj_iff hC_nodup).mp hb')
    · have ha' : C[q₁.1]'hi1 = C[q₂.2]'hj2 := by
        simpa only [list_getD_eq_getElem _ _ _ hi1, list_getD_eq_getElem _ _ _ hj2] using
          congrArg Subtype.val ha
      have hb' : C[q₁.2]'hj1 = C[q₂.1]'hi2 := by
        simpa only [list_getD_eq_getElem _ _ _ hj1, list_getD_eq_getElem _ _ _ hi2] using
          congrArg Subtype.val hb
      have h1' := (List.Nodup.getElem_inj_iff hC_nodup).mp ha'
      have h2' := (List.Nodup.getElem_inj_iff hC_nodup).mp hb'
      omega
  · intro s hs
    induction s using Sym2.ind with
    | _ u v =>
      have hf := Finset.mem_filter.mp hs
      have hhe := isHappyEdge_mk_iff.mp (mem_happyEdges.mp hf.1)
      have huC : u.1 ∈ C := hf.2.1
      have hvC : v.1 ∈ C := hf.2.2
      obtain ⟨i, hi, hCi⟩ := List.mem_iff_getElem.mp huC
      obtain ⟨j, hj, hCj⟩ := List.mem_iff_getElem.mp hvC
      have hgetI : C.getD i 0 = u.1 := by rw [list_getD_eq_getElem _ _ _ hi, hCi]
      have hgetJ : C.getD j 0 = v.1 := by rw [list_getD_eq_getElem _ _ _ hj, hCj]
      have hij : i ≠ j := fun h => hhe.1.ne (Subtype.ext (by rw [← hgetI, ← hgetJ, h]))
      obtain ⟨cu, hcu⟩ := Option.isSome_iff_exists.mp (hC_pre u.1 huC)
      obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp (hC_pre v.1 hvC)
      have hceq : cu = cv :=
        (hext u cu hcu).symm.trans ((congrArg Fin.val hhe.2).trans (hext v cv hcv))
      have hpceq : x.precolorAt u.1 = x.precolorAt v.1 := by rw [hcu, hcv, hceq]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩, hlt,
          by rw [hgetI, hgetJ, hpceq]⟩, ?_⟩
        dsimp only; rw [Sym2.eq_iff]; left; exact ⟨Subtype.ext hgetI, Subtype.ext hgetJ⟩
      · refine ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hi⟩, hgt,
          by rw [hgetI, hgetJ, hpceq]⟩, ?_⟩
        dsimp only; rw [Sym2.eq_iff]; right; exact ⟨Subtype.ext hgetJ, Subtype.ext hgetI⟩

private theorem happyEdgeCount_split_mod {G : Graph} {X C : List ℕ}
    (hpart : ∀ v ∈ G.vertices, v ∈ X ∨ v ∈ C)
    (hdisj : ∀ u ∈ X, u ∉ C) {α : Type*} (c : {v // v ∈ G.vertices} → α) :
    happyEdgeCount G.induced c =
      ((happyEdges G.induced c).filter (edgeBothIn X)).card +
      ((happyEdges G.induced c).filter (edgeBothIn C)).card +
      ((happyEdges G.induced c).filter (edgeCross X C)).card := by
  classical
  rw [← card_happyEdges]
  have hunion : happyEdges G.induced c =
      ((happyEdges G.induced c).filter (edgeBothIn X)) ∪
      ((happyEdges G.induced c).filter (edgeBothIn C)) ∪
      ((happyEdges G.induced c).filter (edgeCross X C)) := by
    ext s
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hs
      induction s using Sym2.ind with
      | _ u v =>
        rcases hpart u.1 u.2 with huX | huC <;> rcases hpart v.1 v.2 with hvX | hvC
        · exact Or.inl (Or.inl ⟨hs, ⟨huX, hvX⟩⟩)
        · exact Or.inr ⟨hs, Or.inl ⟨huX, hvC⟩⟩
        · exact Or.inr ⟨hs, Or.inr ⟨huC, hvX⟩⟩
        · exact Or.inl (Or.inr ⟨hs, ⟨huC, hvC⟩⟩)
    · rintro ((⟨hs, _⟩ | ⟨hs, _⟩) | ⟨hs, _⟩) <;> exact hs
  have hd1 : Disjoint ((happyEdges G.induced c).filter (edgeBothIn X))
      ((happyEdges G.induced c).filter (edgeBothIn C)) := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    have ha := (Finset.mem_filter.mp h1).2
    have hb := (Finset.mem_filter.mp h2).2
    induction s using Sym2.ind with
    | _ u _ => exact hdisj u.1 ha.1 hb.1
  have hd2 : Disjoint (((happyEdges G.induced c).filter (edgeBothIn X)) ∪
      ((happyEdges G.induced c).filter (edgeBothIn C)))
      ((happyEdges G.induced c).filter (edgeCross X C)) := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    have hb := (Finset.mem_filter.mp h2).2
    induction s using Sym2.ind with
    | _ u v =>
      rcases Finset.mem_union.mp h1 with h1a | h1b
      · have ha := (Finset.mem_filter.mp h1a).2
        rcases hb with ⟨_, hv⟩ | ⟨hu, _⟩
        · exact hdisj v.1 ha.2 hv
        · exact hdisj u.1 ha.1 hu
      · have ha := (Finset.mem_filter.mp h1b).2
        rcases hb with ⟨hu, _⟩ | ⟨_, hv⟩
        · exact hdisj u.1 hu ha.1
        · exact hdisj v.1 hv ha.2
  calc (happyEdges G.induced c).card
      = (((happyEdges G.induced c).filter (edgeBothIn X)) ∪
          ((happyEdges G.induced c).filter (edgeBothIn C)) ∪
          ((happyEdges G.induced c).filter (edgeCross X C))).card := congrArg Finset.card hunion
    _ = ((happyEdges G.induced c).filter (edgeBothIn X)).card +
        ((happyEdges G.induced c).filter (edgeBothIn C)).card +
        ((happyEdges G.induced c).filter (edgeCross X C)).card := by
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

private theorem mheAllPreCliqueTry_iff {x : HappyColoringInstance} {X C : List ℕ} {B : ℕ}
    (hvp : validPrecolors x = true)
    (hX_nodup : X.Nodup) (hC_nodup : C.Nodup)
    (hXV : ∀ u ∈ X, u ∈ x.graph.vertices) (hCV : ∀ w ∈ C, w ∈ x.graph.vertices)
    (hdisj : ∀ u ∈ X, u ∉ C)
    (hpart : ∀ v ∈ x.graph.vertices, v ∈ X ∨ v ∈ C)
    (hC_clique : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → x.graph.toSimpleGraph.Adj u v)
    (hC_pre : ∀ w ∈ C, (x.precolorAt w).isSome = true)
    (hB : X.length ^ X.length ≤ B) :
    mheAllPreCliqueTry x X C B = true ↔ x ∈ MaxHappyEdges := by
  classical
  have hvp' := (validPrecolors_eq_true_iff x).mp hvp
  unfold mheAllPreCliqueTry
  dsimp only
  by_cases hd0 : X.length = 0
  · have hXnil : X = [] := List.eq_nil_of_length_eq_zero hd0
    simp only [hd0, decide_true, ↓reduceIte, decide_eq_true_eq]
    constructor
    · intro ht
      by_cases hVnil : x.graph.vertices = []
      · have hempty : ∀ v : {v // v ∈ x.graph.vertices}, False := fun ⟨_, hv⟩ => by
          rw [hVnil] at hv; cases hv
        have hCnil : C = [] := by
          cases hC : C with
          | nil => rfl
          | cons w _ => exact (hempty ⟨w, hCV w (hC ▸ List.mem_cons_self)⟩).elim
        have hcc0 : mheCCPreScore x C = 0 := by simp [mheCCPreScore, hCnil]
        exact ⟨fun v => (hempty v).elim, fun v => (hempty v).elim, by omega⟩
      · have hpos : 0 < x.numColors := hvp'.1 hVnil
        let c : {v // v ∈ x.graph.vertices} → Fin x.numColors := fun v =>
          match hpc : x.precolorAt v.1 with
          | none => ⟨0, hpos⟩
          | some col => ⟨col, hvp'.2 v.1 v.2 col hpc⟩
        have hext : x.ExtendsPrecoloring c := fun v col hpc => by
          dsimp only [c]
          split
          · rename_i h; rw [h] at hpc; cases hpc
          · rename_i col' h; rw [h] at hpc; exact Option.some.inj hpc
        refine ⟨c, hext, ?_⟩
        rw [happyEdgeCount_split_mod hpart hdisj c,
          ← mheCCPreScore_eq_card hC_nodup hCV hC_clique hC_pre c hext]
        omega
    · rintro ⟨c, hext, hcnt⟩
      have h0X : ((happyEdges x.graph.induced c).filter (edgeBothIn X)).card = 0 := by
        refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun s hs => ?_)
        have h := (Finset.mem_filter.mp hs).2
        induction s using Sym2.ind with
        | _ u _ => have := h.1; rw [hXnil] at this; cases this
      have h0XC : ((happyEdges x.graph.induced c).filter (edgeCross X C)).card = 0 := by
        refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun s hs => ?_)
        have h := (Finset.mem_filter.mp hs).2
        induction s using Sym2.ind with
        | _ u v =>
          rcases h with ⟨hu, _⟩ | ⟨_, hv⟩ <;> rw [hXnil] at * <;> cases ‹_ ∈ []›
      rw [happyEdgeCount_split_mod hpart hdisj c, h0X, h0XC,
        ← mheCCPreScore_eq_card hC_nodup hCV hC_clique hC_pre c hext] at hcnt
      omega
  · have hd : 0 < X.length := Nat.pos_of_ne_zero hd0
    have hmin : min B (X.length ^ X.length) = X.length ^ X.length := Nat.min_eq_right hB
    simp only [hd0, decide_false, Bool.false_eq_true, ↓reduceIte, hmin, List.any_eq_true,
      List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    have hℓpos : 0 < x.numColors := by
      apply hvp'.1
      intro hnil
      have h0 := hXV (X.getD 0 0)
        (by rw [list_getD_eq_getElem _ _ _ hd]; exact List.getElem_mem hd)
      rw [hnil] at h0; cases h0
    constructor
    · rintro ⟨code, _, hcode_ok, htarget⟩
      obtain ⟨φ, hφ_inj, hφ_pre, hφ_sum⟩ :=
        mhePreCrossScore_attain hd hC_nodup hXV hCV hvp hC_pre hcode_ok
      let fc : ℕ → Fin x.numColors := fun v =>
        if v ∈ X then φ (partOf X.length code (X.idxOf v))
        else
          match x.precolorAt v with
          | some col => if hlt : col < x.numColors then ⟨col, hlt⟩ else ⟨0, hℓpos⟩
          | none => ⟨0, hℓpos⟩
      let c : {v // v ∈ x.graph.vertices} → Fin x.numColors := fun v => fc v.1
      have hfc_X : ∀ i (hi : i < X.length), fc (X.getD i 0) = φ (partOf X.length code i) := by
        intro i hi
        have hmem : X.getD i 0 ∈ X := by
          rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi
        have hidx : X.idxOf (X.getD i 0) = i := by
          rw [list_getD_eq_getElem _ _ _ hi]
          exact List.Nodup.idxOf_getElem hX_nodup i hi
        simp only [fc, hmem, ↓reduceIte, hidx]
      have hcode_c : ∀ i (hi : i < X.length) j (hj : j < X.length),
          partOf X.length code i = partOf X.length code j ↔
            c ⟨X.getD i 0, hXV _ (by
              rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)⟩ =
            c ⟨X.getD j 0, hXV _ (by
              rw [list_getD_eq_getElem _ _ _ hj]; exact List.getElem_mem hj)⟩ := by
        intro i hi j hj
        change _ ↔ fc (X.getD i 0) = fc (X.getD j 0)
        rw [hfc_X i hi, hfc_X j hj]
        exact ⟨fun h => congrArg φ h, fun h =>
          hφ_inj _ ((mem_activeParts_iff hd).mpr ⟨i, hi, rfl⟩)
            _ ((mem_activeParts_iff hd).mpr ⟨j, hj, rfl⟩) h⟩
      have hext : x.ExtendsPrecoloring c := by
        intro v col hpc
        change (fc v.1).1 = col
        by_cases hvX : v.1 ∈ X
        · obtain ⟨i, hi, hXi⟩ := List.mem_iff_getElem.mp hvX
          have hget : X.getD i 0 = v.1 := by rw [list_getD_eq_getElem _ _ _ hi, hXi]
          rw [← hget, hfc_X i hi]
          exact hφ_pre i hi col (hget ▸ hpc)
        · have hlt : col < x.numColors := hvp'.2 v.1 v.2 col hpc
          simp only [fc, hvX, ↓reduceIte, hpc, hlt, ↓reduceDIte]
      refine ⟨c, hext, ?_⟩
      rw [happyEdgeCount_split_mod hpart hdisj c,
        ← mheXXScore_eq_card hX_nodup hXV c hcode_c,
        ← mheCCPreScore_eq_card hC_nodup hCV hC_clique hC_pre c hext,
        mhePreCrossScore_eq_sum_parts hd hX_nodup hC_nodup hXV hCV hdisj hC_pre c hext φ
          (fun i hi => (hfc_X i hi).symm),
        hφ_sum]
      exact htarget
    · rintro ⟨c, hext, hcnt⟩
      let fc : ℕ → Fin x.numColors := fun v =>
        if hv : v ∈ x.graph.vertices then c ⟨v, hv⟩ else ⟨0, hℓpos⟩
      obtain ⟨code, hcode_lt, hcode_eq⟩ := exists_code_for_coloring hd fc
      have hcode_c : ∀ i (hi : i < X.length) j (hj : j < X.length),
          partOf X.length code i = partOf X.length code j ↔
            c ⟨X.getD i 0, hXV _ (by
              rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)⟩ =
            c ⟨X.getD j 0, hXV _ (by
              rw [list_getD_eq_getElem _ _ _ hj]; exact List.getElem_mem hj)⟩ := by
        intro i hi j hj
        have h1 := hXV (X.getD i 0)
          (by rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)
        have h2 := hXV (X.getD j 0)
          (by rw [list_getD_eq_getElem _ _ _ hj]; exact List.getElem_mem hj)
        simpa only [fc, h1, h2, ↓reduceDIte] using hcode_eq i hi j hj
      obtain ⟨hvalid, φ, hφ_at, hφ_inj, hφ_fix⟩ := mheCodeValid_of_coloring hd hXV c hext hcode_c
      refine ⟨code, hcode_lt, hvalid, ?_⟩
      have hcross_le : ((happyEdges x.graph.induced c).filter (edgeCross X C)).card ≤
          mhePreCrossScore x X C code :=
        mhePreCrossScore_upper hd hX_nodup hC_nodup hXV hCV hdisj hvp hC_pre c hext φ
          hφ_at hφ_inj hφ_fix
      rw [happyEdgeCount_split_mod hpart hdisj c,
        ← mheXXScore_eq_card hX_nodup hXV c hcode_c,
        ← mheCCPreScore_eq_card hC_nodup hCV hC_clique hC_pre c hext] at hcnt
      omega

private theorem tryMHEClique_sound (x : HappyColoringInstance) (B : ℕ) (b : Bool)
    (hb : tryMHEClique (x, B) = some b) : b = true ↔ x ∈ MaxHappyEdges := by
  classical
  unfold tryMHEClique at hb
  dsimp only at hb
  cases hvp : validPrecolors x with
  | false =>
    simp only [hvp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hb
    subst hb
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨c, hext, _⟩
    have htrue : validPrecolors x = true := (validPrecolors_eq_true_iff x).mpr ⟨fun hne => by
      cases hvs : x.graph.vertices with
      | nil => exact absurd hvs hne
      | cons v _ => exact Fin.pos (c ⟨v, hvs ▸ List.mem_cons_self⟩),
      fun v hv col hpc => by rw [← hext ⟨v, hv⟩ col hpc]; exact (c ⟨v, hv⟩).2⟩
    rw [hvp] at htrue; cases htrue
  | true =>
    simp only [hvp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
    cases hfc : findVertexCoverInBudget x.graph.compl B with
    | none => rw [hfc] at hb; cases hb
    | some X =>
      rw [hfc] at hb
      dsimp only at hb
      obtain ⟨hX_nodup, hXV', hcov⟩ := findVertexCoverInBudget_sound hfc
      have hXV : ∀ u ∈ X, u ∈ x.graph.vertices := fun u hu => by
        simpa [Graph.compl] using hXV' u hu
      have hvp' := (validPrecolors_eq_true_iff x).mp hvp
      set V := x.graph.distinctVertices
      set C := V.filter fun w => !(X.any fun u => decide (u = w))
      set Cu := C.filter fun w => !(x.precolorAt w).isSome
      set Cp := C.filter fun w => (x.precolorAt w).isSome
      have hC_nodup : C.Nodup := x.graph.nodup_distinctVertices.filter _
      have hCu_nodup : Cu.Nodup := hC_nodup.filter _
      have hCp_nodup : Cp.Nodup := hC_nodup.filter _
      have hCV : ∀ w ∈ C, w ∈ x.graph.vertices := fun w hw =>
        Graph.mem_distinctVertices.mp (List.mem_filter.mp hw).1
      have hCuV : ∀ w ∈ Cu, w ∈ x.graph.vertices := fun w hw => hCV w (List.mem_filter.mp hw).1
      have hCpV : ∀ w ∈ Cp, w ∈ x.graph.vertices := fun w hw => hCV w (List.mem_filter.mp hw).1
      have hdisj_XC : ∀ u ∈ X, u ∉ C := fun u hu hC => by
        have h := (List.mem_filter.mp hC).2
        have hany : X.any (fun a => decide (a = u)) = true :=
          List.any_eq_true.mpr ⟨u, hu, decide_eq_true rfl⟩
        simp [hany] at h
      have hpart_XC : ∀ v ∈ x.graph.vertices, v ∈ X ∨ v ∈ C := fun v hv => by
        by_cases hvX : v ∈ X
        · exact Or.inl hvX
        · right
          rw [List.mem_filter]
          refine ⟨Graph.mem_distinctVertices.mpr hv, ?_⟩
          simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
          intro u hu heq; exact hvX (heq ▸ hu)
      have hC_clique : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → x.graph.toSimpleGraph.Adj u v := by
        intro u hu v hv hne
        by_contra hna
        have hadjC : x.graph.compl.toSimpleGraph.Adj u v :=
          (Graph.compl_adj_iff (hCV u hu) (hCV v hv)).mpr ⟨hne, hna⟩
        rcases hcov u (by simpa [Graph.compl] using hCV u hu)
            v (by simpa [Graph.compl] using hCV v hv) hadjC with h | h
        · exact hdisj_XC u h hu
        · exact hdisj_XC v h hv
      by_cases hCu_le : Cu.length ≤ X.length + 1
      · simp only [hCu_le, decide_true, ↓reduceIte] at hb
        set X' := X ++ Cu
        by_cases hB : B < X'.length ^ X'.length
        · simp only [hB, decide_true, ↓reduceIte] at hb; cases hb
        · have hBge : X'.length ^ X'.length ≤ B := Nat.le_of_not_lt hB
          simp only [hB, decide_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb
          rw [← hb]
          have hX'_nodup : X'.Nodup :=
            List.nodup_append.mpr ⟨hX_nodup, hCu_nodup, fun u hu w hcu heq =>
              hdisj_XC u hu (heq ▸ (List.mem_filter.mp hcu).1)⟩
          have hX'V : ∀ u ∈ X', u ∈ x.graph.vertices := fun u hu => by
            rcases List.mem_append.mp hu with h | h
            · exact hXV u h
            · exact hCuV u h
          have hdisj_X'Cp : ∀ u ∈ X', u ∉ Cp := fun u hu hcp => by
            rcases List.mem_append.mp hu with h | h
            · exact hdisj_XC u h (List.mem_filter.mp hcp).1
            · have ha := (List.mem_filter.mp h).2
              have hb' := (List.mem_filter.mp hcp).2
              simp [hb'] at ha
          have hpart_X'Cp : ∀ v ∈ x.graph.vertices, v ∈ X' ∨ v ∈ Cp := fun v hv => by
            rcases hpart_XC v hv with h | h
            · exact Or.inl (List.mem_append_left _ h)
            · cases hp : (x.precolorAt v).isSome with
              | false =>
                exact Or.inl (List.mem_append_right _ (List.mem_filter.mpr ⟨h, by simp [hp]⟩))
              | true => exact Or.inr (List.mem_filter.mpr ⟨h, hp⟩)
          have hCp_clique : ∀ u ∈ Cp, ∀ v ∈ Cp, u ≠ v → x.graph.toSimpleGraph.Adj u v :=
            fun u hu v hv hne =>
              hC_clique u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1 hne
          have hCp_pre : ∀ w ∈ Cp, (x.precolorAt w).isSome = true := fun w hw =>
            (List.mem_filter.mp hw).2
          exact mheAllPreCliqueTry_iff hvp hX'_nodup hCp_nodup hX'V hCpV hdisj_X'Cp hpart_X'Cp
            hCp_clique hCp_pre hBge
      · simp only [hCu_le, decide_false, Bool.false_eq_true, ↓reduceIte] at hb
        by_cases hB : B < X.length ^ X.length
        · simp only [hB, decide_true, ↓reduceIte] at hb; cases hb
        · have hBge : X.length ^ X.length ≤ B := Nat.le_of_not_lt hB
          simp only [hB, decide_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb
          rw [← hb, List.any_eq_true]
          have hCu_gt : X.length + 1 < Cu.length := by omega
          have hcol_iff : ∀ col ∈ candidateColors x,
              mheAllPreCliqueTry (precolorAllWith x Cu col) X C B = true ↔
                ∃ c : {v // v ∈ x.graph.vertices} → Fin x.numColors,
                  (∀ v : {v // v ∈ x.graph.vertices}, ∀ c',
                    (precolorAllWith x Cu col).precolorAt v.1 = some c' → (c v).1 = c') ∧
                  x.target ≤ happyEdgeCount x.graph.induced c := by
            intro col hcol
            have hcol_lt : col < x.numColors := candidateColors_lt hvp'.2 hcol
            have hvp_col : validPrecolors (precolorAllWith x Cu col) = true := by
              rw [validPrecolors_eq_true_iff, precolorAllWith_graph, precolorAllWith_numColors]
              refine ⟨hvp'.1, fun v hv c' hpc' => ?_⟩
              rw [precolorAllWith_precolorAt hv] at hpc'
              split_ifs at hpc'
              · exact (Option.some.inj hpc') ▸ hcol_lt
              · exact hvp'.2 v hv c' hpc'
            have hC_pre_col : ∀ w ∈ C, ((precolorAllWith x Cu col).precolorAt w).isSome = true := by
              intro w hw
              rw [precolorAllWith_precolorAt (hCV w hw)]
              by_cases hwCu : w ∈ Cu
              · simp only [hwCu, ↓reduceIte, Option.isSome_some]
              · simp only [hwCu, ↓reduceIte]
                cases hp : (x.precolorAt w).isSome with
                | true => rfl
                | false => exact absurd (List.mem_filter.mpr ⟨hw, by simp [hp]⟩) hwCu
            have hmem_iff : precolorAllWith x Cu col ∈ MaxHappyEdges ↔
                ∃ c : {v // v ∈ x.graph.vertices} → Fin x.numColors,
                  (∀ v : {v // v ∈ x.graph.vertices}, ∀ c',
                    (precolorAllWith x Cu col).precolorAt v.1 = some c' → (c v).1 = c') ∧
                  x.target ≤ happyEdgeCount x.graph.induced c := by
              have hG : (precolorAllWith x Cu col).graph = x.graph :=
                precolorAllWith_graph x Cu col
              have hL : (precolorAllWith x Cu col).numColors = x.numColors :=
                precolorAllWith_numColors x Cu col
              have ht : (precolorAllWith x Cu col).target = x.target :=
                precolorAllWith_target x Cu col
              rcases hx' : precolorAllWith x Cu col with ⟨G', L', pc', t'⟩
              rw [hx'] at hG hL ht
              dsimp only at hG hL ht
              subst hG hL ht
              rfl
            have htr := mheAllPreCliqueTry_iff hvp_col hX_nodup hC_nodup
              (by rw [precolorAllWith_graph]; exact hXV)
              (by rw [precolorAllWith_graph]; exact hCV)
              hdisj_XC
              (by rw [precolorAllWith_graph]; exact hpart_XC)
              (by rw [precolorAllWith_graph]; exact hC_clique)
              hC_pre_col hBge
            exact htr.trans hmem_iff
          constructor
          · rintro ⟨col, hcol, htry⟩
            obtain ⟨c, hext_col, hcnt⟩ := (hcol_iff col hcol).mp htry
            refine ⟨c, fun v c' hpc => ?_, hcnt⟩
            have hnotCu : v.1 ∉ Cu := fun h => by
              have hp := (List.mem_filter.mp h).2
              simp [hpc] at hp
            have hpc_new : (precolorAllWith x Cu col).precolorAt v.1 = some c' := by
              rw [precolorAllWith_precolorAt v.2]
              simp only [hnotCu, ↓reduceIte, hpc]
            exact hext_col v c' hpc_new
          · rintro ⟨c₀, hext₀, hcnt₀⟩
            set ValidCols : Finset ({v // v ∈ x.graph.vertices} → Fin x.numColors) :=
              Finset.univ.filter fun c => x.ExtendsPrecoloring c
            have hValid_ne : ValidCols.Nonempty :=
              ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hext₀⟩⟩
            obtain ⟨c, hc_mem, hc_max⟩ :=
              Finset.exists_max_image ValidCols (happyEdgeCount x.graph.induced) hValid_ne
            have hext : x.ExtendsPrecoloring c := (Finset.mem_filter.mp hc_mem).2
            have hcnt : x.target ≤ happyEdgeCount x.graph.induced c :=
              hcnt₀.trans (hc_max c₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hext₀⟩))
            set Xf : Finset {v // v ∈ x.graph.vertices} :=
              Finset.univ.filter fun v => v.1 ∈ X
            have hXf_card : Xf.card = X.length := by
              rw [← List.toFinset_card_of_nodup hX_nodup]
              symm
              refine Finset.card_bij
                (fun u hu => ⟨u, hXV u (List.mem_toFinset.mp hu)⟩)
                (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp hu⟩)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun v hv =>
                  ⟨v.1, List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2, Subtype.ext rfl⟩)
            have hXf_mod :
                IsCliqueModulator x.graph.induced (Xf : Set {v // v ∈ x.graph.vertices}) := by
              intro u hu v hv hne
              have huX : u.1 ∉ X := fun h =>
                hu (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
              have hvX : v.1 ∉ X := fun h =>
                hv (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
              have huC : u.1 ∈ C := (hpart_XC u.1 u.2).resolve_left huX
              have hvC : v.1 ∈ C := (hpart_XC v.1 v.2).resolve_left hvX
              exact Graph.induced_adj.mpr (hC_clique u.1 huC v.1 hvC (fun h => hne (Subtype.ext h)))
            let pf : {v // v ∈ x.graph.vertices} → Option (Fin x.numColors) := fun v =>
              match hpc : x.precolorAt v.1 with
              | none => none
              | some col => if hlt : col < x.numColors then some ⟨col, hlt⟩ else none
            have hpf_none : ∀ v : {v // v ∈ x.graph.vertices},
                pf v = none ↔ x.precolorAt v.1 = none := by
              intro v
              simp only [pf]
              split
              · rename_i h; simp [h]
              · rename_i col h
                have hlt : col < x.numColors := hvp'.2 v.1 v.2 col h
                simp [hlt, h]
            have hCUf_card :
                (Finset.univ.filter fun v : {v // v ∈ x.graph.vertices} =>
                  v ∉ Xf ∧ pf v = none).card = Cu.length := by
              rw [← List.toFinset_card_of_nodup hCu_nodup]
              refine Finset.card_bij (fun v _ => v.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
              · intro v hv
                obtain ⟨hnotX, hpn⟩ := (Finset.mem_filter.mp hv).2
                have hvX : v.1 ∉ X := fun h =>
                  hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                have hvC : v.1 ∈ C := (hpart_XC v.1 v.2).resolve_left hvX
                have hpc : x.precolorAt v.1 = none := (hpf_none v).mp hpn
                exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hvC, by simp [hpc]⟩)
              · intro w hw
                have hwCu := List.mem_toFinset.mp hw
                have hwC := (List.mem_filter.mp hwCu).1
                have hwNotX : w ∉ X := fun h => hdisj_XC w h hwC
                have hpc : x.precolorAt w = none := by
                  have h := (List.mem_filter.mp hwCu).2
                  cases hp : x.precolorAt w with
                  | none => rfl
                  | some _ => simp [hp] at h
                refine ⟨⟨w, hCV w hwC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun h => hwNotX (Finset.mem_filter.mp h).2,
                  (hpf_none ⟨w, hCV w hwC⟩).mpr hpc⟩, rfl⟩
            have hmono := cliqueUncolored_monochromatic_of_optimal x.graph.induced Xf hXf_mod pf c
              (fun v col hpf => by
                simp only [pf] at hpf
                split at hpf
                · cases hpf
                · rename_i col' hpc
                  split_ifs at hpf with hlt
                  have heq := Option.some.inj hpf
                  exact Fin.ext ((hext v col' hpc).trans (congrArg Fin.val heq)))
              (fun c' hc' => hc_max c' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun v col hpc => by
                  have hlt : col < x.numColors := hvp'.2 v.1 v.2 col hpc
                  have hpf : pf v = some ⟨col, hlt⟩ := by
                    simp only [pf]
                    split
                    · rename_i h; rw [h] at hpc; cases hpc
                    · rename_i col' h
                      rw [h] at hpc
                      have := Option.some.inj hpc
                      subst this
                      simp [hlt]
                  exact congrArg Fin.val (hc' v ⟨col, hlt⟩ hpf)⟩))
              (by rw [hXf_card, hCUf_card]; exact hCu_gt)
            have hCu_pos : 0 < Cu.length := by omega
            set w₀ := Cu.getD 0 0
            have hw₀_Cu : w₀ ∈ Cu := by
              dsimp only [w₀]
              rw [list_getD_eq_getElem _ _ _ hCu_pos]
              exact List.getElem_mem hCu_pos
            have hw₀_mem : (⟨w₀, hCuV w₀ hw₀_Cu⟩ : {v // v ∈ x.graph.vertices}) ∈
                Finset.univ.filter fun v => v ∉ Xf ∧ pf v = none := by
              have hw₀C := (List.mem_filter.mp hw₀_Cu).1
              have hpc : x.precolorAt w₀ = none := by
                have h := (List.mem_filter.mp hw₀_Cu).2
                cases hp : x.precolorAt w₀ with
                | none => rfl
                | some _ => simp [hp] at h
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun h => hdisj_XC w₀ (Finset.mem_filter.mp h).2 hw₀C,
                (hpf_none ⟨w₀, hCuV w₀ hw₀_Cu⟩).mpr hpc⟩
            set a₀ : Fin x.numColors := c ⟨w₀, hCuV w₀ hw₀_Cu⟩
            obtain ⟨a, ha_cand, σ, hσ_a₀, hσ_fix⟩ := exists_candidateColor_perm a₀
            refine ⟨a, ha_cand, (hcol_iff a ha_cand).mpr ⟨σ ∘ c, ?_, ?_⟩⟩
            · intro v col hpc_new
              have hv' : v.1 ∈ x.graph.vertices := v.2
              rw [precolorAllWith_precolorAt hv'] at hpc_new
              by_cases hvCu : v.1 ∈ Cu
              · simp only [hvCu, ↓reduceIte, Option.some.injEq] at hpc_new
                have hvC := (List.mem_filter.mp hvCu).1
                have hpc_none : x.precolorAt v.1 = none := by
                  have h := (List.mem_filter.mp hvCu).2
                  cases hp : x.precolorAt v.1 with
                  | none => rfl
                  | some _ => simp [hp] at h
                have hv_mem : (⟨v.1, hv'⟩ : {u // u ∈ x.graph.vertices}) ∈
                    Finset.univ.filter fun u => u ∉ Xf ∧ pf u = none :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun h => hdisj_XC v.1 (Finset.mem_filter.mp h).2 hvC,
                    (hpf_none ⟨v.1, hv'⟩).mpr hpc_none⟩
                have hcv : c ⟨v.1, hv'⟩ = a₀ := hmono ⟨v.1, hv'⟩ hv_mem _ hw₀_mem
                simp only [Function.comp_apply, hcv, hσ_a₀, hpc_new]
              · simp only [hvCu, ↓reduceIte] at hpc_new
                have hlt : col < x.numColors := hvp'.2 v.1 hv' col hpc_new
                have hcv : c ⟨v.1, hv'⟩ = ⟨col, hlt⟩ := Fin.ext (hext ⟨v.1, hv'⟩ col hpc_new)
                simp only [Function.comp_apply, hcv, hσ_fix v.1 hv' col hpc_new hlt]
            · exact hcnt.trans (happyEdgeCount_le_comp x.graph.induced c σ)

private theorem tryMHEClique_complete (x : HappyColoringInstance) :
    ∃ B ≤ max (2 ^ cliqueModulatorNum x.graph)
      ((2 * cliqueModulatorNum x.graph + 1) ^ (2 * cliqueModulatorNum x.graph + 1)),
      (tryMHEClique (x, B)).isSome = true := by
  set d := cliqueModulatorNum x.graph
  set B := max (2 ^ d) ((2 * d + 1) ^ (2 * d + 1))
  refine ⟨B, le_rfl, ?_⟩
  unfold tryMHEClique
  dsimp only
  cases hvp : validPrecolors x with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨X, hX, hXlen⟩ :=
      findVertexCoverInBudget_complete (G := x.graph.compl) (B := B) (le_max_left _ _)
    rw [hX]
    dsimp only
    have hXle : X.length ≤ d := hXlen
    set V := x.graph.distinctVertices
    set C := V.filter fun w => !(X.any fun u => decide (u = w))
    set Cu := C.filter fun w => !(x.precolorAt w).isSome
    by_cases hCu : Cu.length ≤ X.length + 1
    · simp only [hCu, decide_true, ↓reduceIte]
      have hlen : (X ++ Cu).length ≤ 2 * d + 1 := by simp only [List.length_append]; omega
      have hpow : (X ++ Cu).length ^ (X ++ Cu).length ≤ (2 * d + 1) ^ (2 * d + 1) := by
        calc (X ++ Cu).length ^ (X ++ Cu).length
            ≤ (2 * d + 1) ^ (X ++ Cu).length := Nat.pow_le_pow_left hlen _
          _ ≤ (2 * d + 1) ^ (2 * d + 1) := Nat.pow_le_pow_right (by omega) hlen
      have hnotlt : ¬ B < (X ++ Cu).length ^ (X ++ Cu).length := by
        have : (2 * d + 1) ^ (2 * d + 1) ≤ B := le_max_right _ _
        omega
      simp only [hnotlt, decide_false, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
    · simp only [hCu, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hlen : X.length ≤ 2 * d + 1 := by omega
      have hpow : X.length ^ X.length ≤ (2 * d + 1) ^ (2 * d + 1) := by
        calc X.length ^ X.length
            ≤ (2 * d + 1) ^ X.length := Nat.pow_le_pow_left hlen _
          _ ≤ (2 * d + 1) ^ (2 * d + 1) := Nat.pow_le_pow_right (by omega) hlen
      have hnotlt : ¬ B < X.length ^ X.length := by
        have : (2 * d + 1) ^ (2 * d + 1) ≤ B := le_max_right _ _
        omega
      simp only [hnotlt, decide_false, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]

/-! ### 3. Polynomial-time computability of `tryMHEClique` -/

private theorem computableInPolyTime_mheCCPreScore :
    ComputableInPolyTime (fun q : HappyColoringInstance × List ℕ => mheCCPreScore q.1 q.2)
      (encPair encHappyColoringInstance (encList encNat)) encNat := by
  unfold mheCCPreScore
  let encQ := encPair encHappyColoringInstance (encList encNat)
  have hx : ComputableInPolyTime (fun q : HappyColoringInstance × List ℕ => q.1)
      encQ encHappyColoringInstance := ComputableInPolyTime.fst _ _
  have hC : ComputableInPolyTime (fun q : HappyColoringInstance × List ℕ => q.2)
      encQ (encList encNat) := ComputableInPolyTime.snd _ _
  have hrng := ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encNat).comp hC)
  refine ComputableInPolyTime.binary_sum.comp (ComputableInPolyTime.mapWithInput hrng ?_)
  refine ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length_list encUnary).comp
    (ComputableInPolyTime.filterWithInput (hrng.comp (ComputableInPolyTime.fst _ _)) ?_))
  let encS := encPair (encPair encQ encUnary) encUnary
  have hq : ComputableInPolyTime (fun s : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => s.1.1)
      encS encQ := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hiU : ComputableInPolyTime (fun s : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => s.1.2)
      encS encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hjU : ComputableInPolyTime (fun s : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => s.2)
      encS encUnary := ComputableInPolyTime.snd _ _
  have hlt := ComputableInPolyTime.binary_lt.comp
    ((ComputableInPolyTime.unary_to_binary.comp hiU).prod
      (ComputableInPolyTime.unary_to_binary.comp hjU))
  have hCi := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (hC.comp hq)
    (ComputableInPolyTime.unary_to_binary.comp hiU)
  have hCj := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (hC.comp hq)
    (ComputableInPolyTime.unary_to_binary.comp hjU)
  have hpci := computableInPolyTime_precolorAt.comp ((hx.comp hq).prod hCi)
  have hpcj := computableInPolyTime_precolorAt.comp ((hx.comp hq).prod hCj)
  exact ComputableInPolyTime.bool_and' hlt (ComputableInPolyTime.decide_eq' hpci hpcj)

private theorem computableInPolyTime_mheAllPreCliqueTry :
    ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ =>
        mheAllPreCliqueTry q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encHappyColoringInstance (encList encNat)) (encList encNat))
        encUnary) encBool := by
  unfold mheAllPreCliqueTry
  let encQ := encPair (encPair (encPair encHappyColoringInstance (encList encNat))
    (encList encNat)) encUnary
  have hx : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ => q.1.1.1)
      encQ encHappyColoringInstance :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hX : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ => q.1.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hC : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ => q.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hB : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd _ _
  have hdU := (ComputableInPolyTime.length_list encNat).comp hX
  have hdB := ComputableInPolyTime.unary_to_binary.comp hdU
  have hd0 := ComputableInPolyTime.decide_eq' hdB (ComputableInPolyTime.const 0)
  have hcc : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ => mheCCPreScore q.1.1.1 q.1.2)
      encQ encNat :=
    (computableInPolyTime_mheCCPreScore.comp (hx.prod hC)).of_enc_eq fun _ => rfl
  have hbranch0 := ComputableInPolyTime.binary_le.comp
    ((computableInPolyTime_target.comp hx).prod hcc)
  have hdd := ComputableInPolyTime.binary_pow' hdB hdU
  have hrng : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ =>
        List.range (min q.2 (q.1.1.2.length ^ q.1.1.2.length))) encQ (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.binary_min_unary' hB hdd))).of_enc_eq fun _ => by simp
  refine ComputableInPolyTime.ite hd0 hbranch0 (ComputableInPolyTime.anyWithInput hrng ?_)
  let encR := encPair encQ encNat
  have hq : ComputableInPolyTime
      (fun r : (((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × ℕ => r.1) encR encQ :=
    ComputableInPolyTime.fst _ _
  have hcode : ComputableInPolyTime
      (fun r : (((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × ℕ => r.2) encR encNat :=
    ComputableInPolyTime.snd _ _
  have hval := (computableInPolyTime_mheCodeValid.comp
    (((hx.comp hq).prod (hX.comp hq)).prod hcode)).of_enc_eq fun _ => rfl
  have hxx := (computableInPolyTime_mheXXScore.comp
    (((computableInPolyTime_graph.comp (hx.comp hq)).prod (hX.comp hq)).prod hcode)).of_enc_eq
    fun _ => rfl
  have hpr := (computableInPolyTime_mhePreCrossScore.comp
    ((((hx.comp hq).prod (hX.comp hq)).prod (hC.comp hq)).prod hcode)).of_enc_eq fun _ => rfl
  have htot := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add' hxx (hcc.comp hq)) hpr
  exact (ComputableInPolyTime.bool_and' hval
    (ComputableInPolyTime.binary_le.comp
      ((computableInPolyTime_target.comp (hx.comp hq)).prod htot))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_tryMHEClique :
    ComputableInPolyTime tryMHEClique (encPair encHappyColoringInstance encUnary)
      (encOption encBool) := by
  unfold tryMHEClique
  let encP := encPair encHappyColoringInstance encUnary
  have hx : ComputableInPolyTime (fun p : HappyColoringInstance × ℕ => p.1)
      encP encHappyColoringInstance := ComputableInPolyTime.fst _ _
  have hB : ComputableInPolyTime (fun p : HappyColoringInstance × ℕ => p.2)
      encP encUnary := ComputableInPolyTime.snd _ _
  have hvp := computableInPolyTime_validPrecolors.comp hx
  have hvc : ComputableInPolyTime
      (fun p : HappyColoringInstance × ℕ => findVertexCoverInBudget p.1.graph.compl p.2)
      encP (encOption (encList encNat)) :=
    computableInPolyTime_findVertexCoverInBudget.comp
      ((Graph.computableInPolyTime_compl.comp (computableInPolyTime_graph.comp hx)).prod hB)
  refine ComputableInPolyTime.ite (ComputableInPolyTime.bool_not.comp hvp)
    (ComputableInPolyTime.const (some false)) ?_
  have hbranch : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × List ℕ =>
        let x := q.1.1
        let B := q.1.2
        let X := q.2
        let d := X.length
        let V := x.graph.distinctVertices
        let C := V.filter fun w => !(X.any fun u => decide (u = w))
        let Cu := C.filter fun w => !(x.precolorAt w).isSome
        let Cp := C.filter fun w => (x.precolorAt w).isSome
        if decide (Cu.length ≤ d + 1) then
          let X' := X ++ Cu
          let d' := X'.length
          if decide (B < d' ^ d') then none
          else some (mheAllPreCliqueTry x X' Cp B)
        else
          if decide (B < d ^ d) then none
          else
            some ((candidateColors x).any fun col =>
              mheAllPreCliqueTry (precolorAllWith x Cu col) X C B))
      (encPair encP (encList encNat)) (encOption encBool) := by
    let encQ := encPair encP (encList encNat)
    have hx' : ComputableInPolyTime (fun q : (HappyColoringInstance × ℕ) × List ℕ => q.1.1)
        encQ encHappyColoringInstance :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hB' : ComputableInPolyTime (fun q : (HappyColoringInstance × ℕ) × List ℕ => q.1.2)
        encQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hX' : ComputableInPolyTime (fun q : (HappyColoringInstance × ℕ) × List ℕ => q.2)
        encQ (encList encNat) := ComputableInPolyTime.snd _ _
    have hdU := (ComputableInPolyTime.length_list encNat).comp hX'
    have hdB := ComputableInPolyTime.unary_to_binary.comp hdU
    have hV := Graph.computableInPolyTime_distinctVertices.comp
      (computableInPolyTime_graph.comp hx')
    have hC : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × List ℕ =>
          q.1.1.graph.distinctVertices.filter fun w => !(q.2.any fun u => decide (u = w)))
        encQ (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hV ?_
      refine ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.anyWithInput (hX'.comp (ComputableInPolyTime.fst _ _)) ?_)
      exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hCu : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × List ℕ =>
          (q.1.1.graph.distinctVertices.filter fun w => !(q.2.any fun u => decide (u = w))).filter
            fun w => !(q.1.1.precolorAt w).isSome) encQ (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hC ?_
      exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.optionIsSome (encB := encNat)
        (computableInPolyTime_precolorAt.comp
          ((hx'.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))))
    have hCp : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × List ℕ =>
          (q.1.1.graph.distinctVertices.filter fun w => !(q.2.any fun u => decide (u = w))).filter
            fun w => (q.1.1.precolorAt w).isSome) encQ (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hC ?_
      exact ComputableInPolyTime.optionIsSome (encB := encNat)
        (computableInPolyTime_precolorAt.comp
          ((hx'.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
    have hCuLe := ComputableInPolyTime.binary_le.comp
      ((ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encNat).comp hCu)).prod
        (ComputableInPolyTime.binary_add' hdB (ComputableInPolyTime.const 1)))
    have hXapp : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × List ℕ =>
          q.2 ++ (q.1.1.graph.distinctVertices.filter fun w =>
            !(q.2.any fun u => decide (u = w))).filter fun w => !(q.1.1.precolorAt w).isSome)
        encQ (encList encNat) :=
      (ComputableInPolyTime.listAppend' hX' hCu).of_enc_eq fun _ => rfl
    have hd'U := (ComputableInPolyTime.length_list encNat).comp hXapp
    have hd'B := ComputableInPolyTime.unary_to_binary.comp hd'U
    have hBlt1 := ComputableInPolyTime.binary_lt.comp
      ((ComputableInPolyTime.unary_to_binary.comp hB').prod
        (ComputableInPolyTime.binary_pow' hd'B hd'U))
    have htry1 := (computableInPolyTime_mheAllPreCliqueTry.comp
      (((hx'.prod hXapp).prod hCp).prod hB')).of_enc_eq fun _ => rfl
    have hbr1 := ComputableInPolyTime.ite hBlt1 (ComputableInPolyTime.const none)
      ((ComputableInPolyTime.optionSome _).comp htry1)
    have hBlt2 := ComputableInPolyTime.binary_lt.comp
      ((ComputableInPolyTime.unary_to_binary.comp hB').prod
        (ComputableInPolyTime.binary_pow' hdB hdU))
    have hany2 : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × List ℕ =>
          (candidateColors q.1.1).any fun col =>
            mheAllPreCliqueTry
              (precolorAllWith q.1.1
                ((q.1.1.graph.distinctVertices.filter fun w =>
                  !(q.2.any fun u => decide (u = w))).filter
                    fun w => !(q.1.1.precolorAt w).isSome) col)
              q.2
              (q.1.1.graph.distinctVertices.filter fun w => !(q.2.any fun u => decide (u = w)))
              q.1.2) encQ encBool := by
      refine ComputableInPolyTime.anyWithInput (computableInPolyTime_candidateColors.comp hx') ?_
      let encR := encPair encQ encNat
      have hq : ComputableInPolyTime
          (fun r : ((HappyColoringInstance × ℕ) × List ℕ) × ℕ => r.1) encR encQ :=
        ComputableInPolyTime.fst _ _
      have hcol : ComputableInPolyTime
          (fun r : ((HappyColoringInstance × ℕ) × List ℕ) × ℕ => r.2) encR encNat :=
        ComputableInPolyTime.snd _ _
      have hxNew := (computableInPolyTime_precolorAllWith.comp
        (((hx'.comp hq).prod (hCu.comp hq)).prod hcol)).of_enc_eq fun _ => rfl
      exact (computableInPolyTime_mheAllPreCliqueTry.comp
        (((hxNew.prod (hX'.comp hq)).prod (hC.comp hq)).prod (hB'.comp hq))).of_enc_eq
        fun _ => rfl
    have hbr2 := ComputableInPolyTime.ite hBlt2 (ComputableInPolyTime.const none)
      ((ComputableInPolyTime.optionSome _).comp hany2)
    exact (ComputableInPolyTime.ite hCuLe hbr1 hbr2).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.optionElimWithInput hvc (ComputableInPolyTime.const none)
    hbranch).of_enc_eq fun p => by
      cases findVertexCoverInBudget p.1.graph.compl p.2 <;> rfl

/-- **Theorem 3 (`MHE` half, Misra–Reddy `arXiv:1708.03853`)**:
`MaxHappyEdges` is fixed-parameter tractable when parameterized by the clique modulator number
`cliqueModulatorNum x.graph` (with polynomial dependence on the number of colors `x.numColors`). -/
theorem maxHappyEdges_mem_FPT_cliqueModulator :
    MaxHappyEdges ∈ FPT encHappyColoringInstance fun x => cliqueModulatorNum x.graph :=
  mem_FPT_of_polyTime_unaryBudget (tryBudget := tryMHEClique)
    computableInPolyTime_tryMHEClique tryMHEClique_sound
    ⟨fun d => max (2 ^ d) ((2 * d + 1) ^ (2 * d + 1)), tryMHEClique_complete⟩

end

end Papers.arxiv_1708_03853
