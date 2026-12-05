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
public import Papers.arxiv_1708_03853.Defs

import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Papers.arxiv_1708_03853.CliqueModulatorLemma
import Papers.arxiv_1708_03853.Cographs
import Papers.arxiv_1708_03853.StandardParamMHE
import Papers.arxiv_1708_03853.VertexCoverMHV

/-!
# Standard Parameterization for `MHV` (Lemma 3)

Formalizes Lemma 3 of Misra and Reddy (`arXiv:1708.03853`, Section 3.3): `MaxHappyVertices` is
`FPT` when parameterized by `k + ℓ` (and in fact by `k + ℓ_used`, where `k` is the target number
of happy vertices and `ℓ_used` is the number of colors appearing in the precoloring), via a
polynomial-time `FPT` reduction to Theorem 2 (`maxHappyVertices_mem_FPT_vertexCover`).

## Main results

* `Papers.«arxiv-1708.03853».maxHappyVertices_mem_FPT_target_add_usedColors`:
  **Lemma 3 (sharp form)**: `MaxHappyVertices` is `FPT` parameterized by
  `x.target + x.numUsedColors`.
* `Papers.«arxiv-1708.03853».maxHappyVertices_mem_FPT_target_add_colors`:
  **Lemma 3**: `MaxHappyVertices` is `FPT` parameterized by `x.target + x.numColors`.
-/

namespace Papers.arxiv_1708_03853

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### 1. Reduction construction and permanently unhappy vertices -/

private def mhvIsSU (x : HappyColoringInstance) (V : List ℕ) (v : ℕ) : Bool :=
  (x.precolorAt v).isSome &&
    V.any fun u =>
      x.graph.adjBool v u && (x.precolorAt u).isSome && decide (x.precolorAt u ≠ x.precolorAt v)

private def mhvIsQU (x : HappyColoringInstance) (V : List ℕ) (v : ℕ) : Bool :=
  !(x.precolorAt v).isSome &&
    V.any fun u₁ =>
      V.any fun u₂ =>
        x.graph.adjBool v u₁ && x.graph.adjBool v u₂ &&
          (x.precolorAt u₁).isSome && (x.precolorAt u₂).isSome &&
          decide (x.precolorAt u₁ ≠ x.precolorAt u₂)

private def mhvIsU (x : HappyColoringInstance) (V : List ℕ) (v : ℕ) : Bool :=
  mhvIsSU x V v || mhvIsQU x V v

private def mhvCanWinSH (x : HappyColoringInstance) : Bool :=
  let V := x.graph.distinctVertices
  let SH := V.filter fun v => (x.precolorAt v).isSome && !mhvIsSU x V v
  (precolorUsedColors x).any fun col =>
    decide (x.target ≤ (SH.filter fun v => decide (x.precolorAt v = some col)).length)

private def mhvCanWinQH (x : HappyColoringInstance) : Bool :=
  let V := x.graph.distinctVertices
  let QH := V.filter fun v => !(x.precolorAt v).isSome && !mhvIsQU x V v
  (precolorUsedColors x).any fun col =>
    decide (x.target ≤ (QH.filter fun v =>
      V.all fun u => !(x.graph.adjBool v u && (x.precolorAt u).isSome) ||
        decide (x.precolorAt u = some col)).length)

private def mhvReducedInst (x : HappyColoringInstance) : HappyColoringInstance :=
  let V := x.graph.distinctVertices
  let used := precolorUsedColors x
  let c₁ := used.getD 0 0
  let c₂ := used.getD 1 0
  let z₁ := firstFreshNat V
  let z₂ := firstFreshNat (z₁ :: V)
  let U := V.filter fun v => mhvIsU x V v
  let V' := z₁ :: z₂ :: V
  let E_orig := x.graph.edges.filter fun e =>
    (V.any fun w => decide (w = e.1)) && (V.any fun w => decide (w = e.2)) &&
      !(mhvIsU x V e.1 && mhvIsU x V e.2)
  let E_z := U.flatMap fun u => [(z₁, u), (z₂, u)]
  let E' := (z₁, z₂) :: (E_z ++ E_orig)
  let pc' := some c₁ :: some c₂ :: V.map x.precolorAt
  ⟨⟨V', E'⟩, x.numColors, pc', x.target⟩

private def reduceMHVStandard (x : HappyColoringInstance) : HappyColoringInstance :=
  if !validPrecolors x then trivialNoInst
  else if decide (x.target = 0) then trivialYesInst
  else
    let V := x.graph.distinctVertices
    let used := precolorUsedColors x
    if decide (used.length ≤ 1) then
      if decide (x.target ≤ V.length) then trivialYesInst else trivialNoInst
    else if mhvCanWinSH x || mhvCanWinQH x then trivialYesInst
    else mhvReducedInst x

private theorem mhvIsU_not_happy {x : HappyColoringInstance}
    {c : {v // v ∈ x.graph.vertices} → Fin x.numColors} (hext : x.ExtendsPrecoloring c)
    {v : {v // v ∈ x.graph.vertices}}
    (hU : mhvIsU x x.graph.distinctVertices v.1 = true) :
    ¬ IsHappyVertex x.graph.induced c v := by
  intro hhap
  unfold mhvIsU at hU
  rcases Bool.or_eq_true_iff.mp hU with hSU | hQU
  · unfold mhvIsSU at hSU
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hSU
    obtain ⟨hsv, u, huV, ⟨hadj, hsu⟩, hne⟩ := hSU
    obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp hsv
    obtain ⟨cu, hcu⟩ := Option.isSome_iff_exists.mp hsu
    have heq := hhap ⟨u, Graph.mem_distinctVertices.mp huV⟩
      (Graph.induced_adj.mpr ((x.graph.adjBool_eq_true_iff _ _).mp hadj))
    have h1 := hext ⟨u, Graph.mem_distinctVertices.mp huV⟩ cu hcu
    have h2 := hext v cv hcv
    rw [heq, h2] at h1
    exact hne (by rw [hcu, hcv, h1])
  · unfold mhvIsQU at hQU
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hQU
    obtain ⟨_, u₁, hu₁V, u₂, hu₂V, ⟨⟨⟨hadj1, hadj2⟩, hsu₁⟩, hsu₂⟩, hne⟩ := hQU
    obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp hsu₁
    obtain ⟨c₂, hc₂⟩ := Option.isSome_iff_exists.mp hsu₂
    have heq1 := hhap ⟨u₁, Graph.mem_distinctVertices.mp hu₁V⟩
      (Graph.induced_adj.mpr ((x.graph.adjBool_eq_true_iff _ _).mp hadj1))
    have heq2 := hhap ⟨u₂, Graph.mem_distinctVertices.mp hu₂V⟩
      (Graph.induced_adj.mpr ((x.graph.adjBool_eq_true_iff _ _).mp hadj2))
    have h1 := hext ⟨u₁, Graph.mem_distinctVertices.mp hu₁V⟩ c₁ hc₁
    have h2 := hext ⟨u₂, Graph.mem_distinctVertices.mp hu₂V⟩ c₂ hc₂
    rw [heq1] at h1
    rw [heq2] at h2
    exact hne (by rw [hc₁, hc₂, ← h1, h2])

/-! ### 2. Correctness of the gadget reduction and vertex-cover bound -/

private theorem mhvReducedInst_iff {x : HappyColoringInstance}
    (hvp : validPrecolors x = true) (hused2 : 2 ≤ (precolorUsedColors x).length) :
    x ∈ MaxHappyVertices ↔ mhvReducedInst x ∈ MaxHappyVertices := by
  have hvp' := (validPrecolors_eq_true_iff x).mp hvp
  set V := x.graph.distinctVertices
  set used := precolorUsedColors x
  set c₁ := used.getD 0 0
  set c₂ := used.getD 1 0
  set z₁ := firstFreshNat V
  set z₂ := firstFreshNat (z₁ :: V)
  set U := V.filter fun v => mhvIsU x V v
  set G' := (mhvReducedInst x).graph
  have hc₁_mem : c₁ ∈ used := by
    dsimp only [c₁]
    rw [list_getD_eq_getElem _ _ _ (by omega)]
    exact List.getElem_mem (by omega)
  have hc₂_mem : c₂ ∈ used := by
    dsimp only [c₂]
    rw [list_getD_eq_getElem _ _ _ (by omega)]
    exact List.getElem_mem (by omega)
  have hc₁_lt : c₁ < x.numColors := by
    obtain ⟨v, hv, hpc⟩ := mem_precolorUsedColors_iff.mp hc₁_mem
    exact hvp'.2 v hv c₁ hpc
  have hc₂_lt : c₂ < x.numColors := by
    obtain ⟨v, hv, hpc⟩ := mem_precolorUsedColors_iff.mp hc₂_mem
    exact hvp'.2 v hv c₂ hpc
  have hc₁_ne_c₂ : c₁ ≠ c₂ := by
    dsimp only [c₁, c₂]
    rw [list_getD_eq_getElem _ _ _ (by omega), list_getD_eq_getElem _ _ _ (by omega)]
    intro h
    have := (List.Nodup.getElem_inj_iff (nodup_precolorUsedColors x)).mp h
    omega
  have hz₁_not : z₁ ∉ V := firstFreshNat_not_mem V
  have hz₂_not_cons : z₂ ∉ z₁ :: V := firstFreshNat_not_mem (z₁ :: V)
  have hz₂_ne_z₁ : z₂ ≠ z₁ := fun h => hz₂_not_cons (h ▸ List.mem_cons_self)
  have hz₂_not : z₂ ∉ V := fun h => hz₂_not_cons (List.mem_cons_of_mem _ h)
  have hV'_eq : G'.vertices = z₁ :: z₂ :: V := rfl
  have hpc'_z₁ : (mhvReducedInst x).precolorAt z₁ = some c₁ := by
    change (some c₁ :: some c₂ :: V.map x.precolorAt).getD ((z₁ :: z₂ :: V).idxOf z₁) none = some c₁
    simp
  have hpc'_z₂ : (mhvReducedInst x).precolorAt z₂ = some c₂ := by
    change (some c₁ :: some c₂ :: V.map x.precolorAt).getD ((z₁ :: z₂ :: V).idxOf z₂) none = some c₂
    simp [hz₂_ne_z₁.symm]
  have hpc'_V : ∀ v ∈ V, (mhvReducedInst x).precolorAt v = x.precolorAt v := by
    intro v hv
    change (some c₁ :: some c₂ :: V.map x.precolorAt).getD ((z₁ :: z₂ :: V).idxOf v) none =
      x.precolorAt v
    have h1 : z₁ ≠ v := fun h => hz₁_not (h ▸ hv)
    have h2 : z₂ ≠ v := fun h => hz₂_not (h ▸ hv)
    have hi : V.idxOf v < V.length := List.idxOf_lt_length_of_mem hv
    have hidx : (z₁ :: z₂ :: V).idxOf v = V.idxOf v + 2 := by
      simp [h1, h2]
    rw [hidx, list_getD_eq_getElem _ _ _ (by simp only [List.length_cons, List.length_map]; omega)]
    simp [List.getElem_idxOf hi]
  have hadj_z₁z₂ : G'.toSimpleGraph.Adj z₁ z₂ := by
    rw [Graph.toSimpleGraph_adj]
    exact ⟨hz₂_ne_z₁.symm, Or.inl List.mem_cons_self⟩
  have hadj_z₁_U : ∀ u ∈ U, G'.toSimpleGraph.Adj z₁ u := by
    intro u hu
    have huV : u ∈ V := (List.mem_filter.mp hu).1
    rw [Graph.toSimpleGraph_adj]
    refine ⟨fun h => hz₁_not (h ▸ huV), Or.inl (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))⟩
    exact List.mem_flatMap.mpr ⟨u, hu, List.mem_cons_self⟩
  have hadj_z₂_U : ∀ u ∈ U, G'.toSimpleGraph.Adj z₂ u := by
    intro u hu
    have huV : u ∈ V := (List.mem_filter.mp hu).1
    rw [Graph.toSimpleGraph_adj]
    refine ⟨fun h => hz₂_not (h ▸ huV), Or.inl (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))⟩
    exact List.mem_flatMap.mpr ⟨u, hu, List.mem_cons_of_mem _ List.mem_cons_self⟩
  have hadj_H : ∀ v ∈ V, mhvIsU x V v = false → ∀ w ∈ G'.vertices,
      G'.toSimpleGraph.Adj v w ↔ (w ∈ V ∧ x.graph.toSimpleGraph.Adj v w) := by
    intro v hvV hvH w _
    have hv_notU : v ∉ U := fun h => by
      have := (List.mem_filter.mp h).2; simp [hvH] at this
    have hv_nez1 : v ≠ z₁ := fun h => hz₁_not (h ▸ hvV)
    have hv_nez2 : v ≠ z₂ := fun h => hz₂_not (h ▸ hvV)
    rw [Graph.toSimpleGraph_adj]
    constructor
    · rintro ⟨hne, hmem | hmem⟩
      · rcases List.mem_cons.mp hmem with hpair | hrest
        · exact absurd (Prod.mk.inj hpair).1 hv_nez1
        · rcases List.mem_append.mp hrest with hz | horig
          · obtain ⟨u, _, hu_mem⟩ := List.mem_flatMap.mp hz
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_mem
            rcases hu_mem with h1 | h2
            · exact absurd (Prod.mk.inj h1).1 hv_nez1
            · exact absurd (Prod.mk.inj h2).1 hv_nez2
          · obtain ⟨he, hflt⟩ := List.mem_filter.mp horig
            simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hflt
            obtain ⟨⟨_, ⟨w', hw'V, rfl⟩⟩, _⟩ := hflt
            exact ⟨hw'V, (Graph.toSimpleGraph_adj).mpr ⟨hne, Or.inl he⟩⟩
      · rcases List.mem_cons.mp hmem with hpair | hrest
        · exact absurd (Prod.mk.inj hpair).2 hv_nez2
        · rcases List.mem_append.mp hrest with hz | horig
          · obtain ⟨u, huU, hu_mem⟩ := List.mem_flatMap.mp hz
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_mem
            rcases hu_mem with h1 | h2
            · exact absurd ((Prod.mk.inj h1).2 ▸ huU) hv_notU
            · exact absurd ((Prod.mk.inj h2).2 ▸ huU) hv_notU
          · obtain ⟨he, hflt⟩ := List.mem_filter.mp horig
            simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hflt
            obtain ⟨⟨⟨w', hw'V, rfl⟩, _⟩, _⟩ := hflt
            exact ⟨hw'V, (Graph.toSimpleGraph_adj).mpr ⟨hne, Or.inr he⟩⟩
    · rintro ⟨hwV, hadj⟩
      obtain ⟨hne, he | he⟩ := Graph.toSimpleGraph_adj.mp hadj
      · refine ⟨hne, Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_filter.mpr ⟨he, ?_⟩)))⟩
        have hvH' : mhvIsU x x.graph.distinctVertices v = false := hvH
        simp only [hvH', Bool.false_and, Bool.not_false, Bool.and_true, Bool.and_eq_true,
          List.any_eq_true, decide_eq_true_eq]
        exact ⟨⟨v, hvV, rfl⟩, ⟨w, hwV, rfl⟩⟩
      · refine ⟨hne, Or.inr (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_filter.mpr ⟨he, ?_⟩)))⟩
        have hvH' : mhvIsU x x.graph.distinctVertices v = false := hvH
        simp only [hvH', Bool.and_false, Bool.not_false, Bool.and_true, Bool.and_eq_true,
          List.any_eq_true, decide_eq_true_eq]
        exact ⟨⟨w, hwV, rfl⟩, ⟨v, hvV, rfl⟩⟩
  have hmem_V' : ∀ v : {v // v ∈ x.graph.vertices}, v.1 ∈ G'.vertices := fun v => by
    rw [hV'_eq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (Graph.mem_distinctVertices.mpr v.2))
  have hcard_eq : ∀ (c : {v // v ∈ x.graph.vertices} → Fin x.numColors)
      (c' : {v // v ∈ G'.vertices} → Fin x.numColors),
      x.ExtendsPrecoloring c →
      (mhvReducedInst x).ExtendsPrecoloring c' →
      (∀ v : {v // v ∈ x.graph.vertices}, c' ⟨v.1, hmem_V' v⟩ = c v) →
      happyVertexCount G'.induced c' = happyVertexCount x.graph.induced c := by
    intro c c' hext hext' hagree
    have hcz1 : (c' ⟨z₁, by rw [hV'_eq]; exact List.mem_cons_self⟩).1 = c₁ :=
      hext' ⟨z₁, _⟩ c₁ hpc'_z₁
    have hcz2 : (c' ⟨z₂, by rw [hV'_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩).1 = c₂ :=
      hext' ⟨z₂, _⟩ c₂ hpc'_z₂
    rw [← card_happyVertices, ← card_happyVertices]
    refine Finset.card_bij
      (fun v hv =>
        have hvV : v.1 ∈ V := by
          have hv' : v.1 ∈ z₁ :: z₂ :: V := v.2
          rcases List.mem_cons.mp hv' with hv1 | hrest
          · exfalso
            have hhap := mem_happyVertices.mp hv
            have hv_eq : v = ⟨z₁, by rw [hV'_eq]; exact List.mem_cons_self⟩ := Subtype.ext hv1
            have heq := hhap ⟨z₂, by rw [hV'_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩
              (Graph.induced_adj.mpr (hv1.symm ▸ hadj_z₁z₂))
            rw [hv_eq] at heq
            exact hc₁_ne_c₂ (hcz1.symm.trans ((congrArg Fin.val heq).symm.trans hcz2))
          · rcases List.mem_cons.mp hrest with hv2 | hvV
            · exfalso
              have hhap := mem_happyVertices.mp hv
              have hv_eq : v =
                  ⟨z₂, by rw [hV'_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩ :=
                Subtype.ext hv2
              have heq := hhap ⟨z₁, by rw [hV'_eq]; exact List.mem_cons_self⟩
                (Graph.induced_adj.mpr (hv2.symm ▸ hadj_z₁z₂.symm))
              rw [hv_eq] at heq
              exact hc₁_ne_c₂ (hcz1.symm.trans ((congrArg Fin.val heq).trans hcz2))
            · exact hvV
        ⟨v.1, Graph.mem_distinctVertices.mp hvV⟩) ?_ ?_ ?_
    · intro v hv
      have hhap := mem_happyVertices.mp hv
      have hvV : v.1 ∈ V := by
        have hv' : v.1 ∈ z₁ :: z₂ :: V := v.2
        rcases List.mem_cons.mp hv' with hv1 | hrest
        · exfalso
          have hv_eq : v = ⟨z₁, by rw [hV'_eq]; exact List.mem_cons_self⟩ := Subtype.ext hv1
          have heq := hhap ⟨z₂, by rw [hV'_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩
            (Graph.induced_adj.mpr (hv1.symm ▸ hadj_z₁z₂))
          rw [hv_eq] at heq
          exact hc₁_ne_c₂ (hcz1.symm.trans ((congrArg Fin.val heq).symm.trans hcz2))
        · rcases List.mem_cons.mp hrest with hv2 | hvV
          · exfalso
            have hv_eq : v =
                ⟨z₂, by rw [hV'_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩ :=
              Subtype.ext hv2
            have heq := hhap ⟨z₁, by rw [hV'_eq]; exact List.mem_cons_self⟩
              (Graph.induced_adj.mpr (hv2.symm ▸ hadj_z₁z₂.symm))
            rw [hv_eq] at heq
            exact hc₁_ne_c₂ (hcz1.symm.trans ((congrArg Fin.val heq).trans hcz2))
          · exact hvV
      have hvH : mhvIsU x V v.1 = false := by
        cases h : mhvIsU x V v.1 with
        | false => rfl
        | true =>
          exfalso
          have hvU : v.1 ∈ U := List.mem_filter.mpr ⟨hvV, h⟩
          have heq1 := hhap ⟨z₁, by rw [hV'_eq]; exact List.mem_cons_self⟩
            (Graph.induced_adj.mpr (hadj_z₁_U v.1 hvU).symm)
          have heq2 := hhap ⟨z₂, by rw [hV'_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩
            (Graph.induced_adj.mpr (hadj_z₂_U v.1 hvU).symm)
          have : c₁ = c₂ := by
            rw [← hcz1, ← hcz2, heq1, heq2]
          exact hc₁_ne_c₂ this
      rw [mem_happyVertices]
      intro u hadj
      have hadj' : G'.induced.Adj v ⟨u.1, hmem_V' u⟩ :=
        Graph.induced_adj.mpr ((hadj_H v.1 hvV hvH u.1 (hmem_V' u)).mpr
          ⟨Graph.mem_distinctVertices.mpr u.2, Graph.induced_adj.mp hadj⟩)
      have heq := hhap ⟨u.1, hmem_V' u⟩ hadj'
      rw [← hagree u, ← hagree ⟨v.1, Graph.mem_distinctVertices.mp hvV⟩]
      exact heq
    · intro v₁ _ v₂ _ heq
      exact Subtype.ext (congrArg (Subtype.val : {v // v ∈ x.graph.vertices} → ℕ) heq)
    · intro v hv
      have hvV : v.1 ∈ V := Graph.mem_distinctVertices.mpr v.2
      have hvH : mhvIsU x V v.1 = false := by
        cases h : mhvIsU x V v.1 with
        | false => rfl
        | true => exact absurd (mem_happyVertices.mp hv) (mhvIsU_not_happy hext h)
      refine ⟨⟨v.1, hmem_V' v⟩, mem_happyVertices.mpr fun u hadj' => ?_, Subtype.ext rfl⟩
      obtain ⟨huV, hadj⟩ := (hadj_H v.1 hvV hvH u.1 u.2).mp (Graph.induced_adj.mp hadj')
      have huG : u.1 ∈ x.graph.vertices := Graph.mem_distinctVertices.mp huV
      have heq := (mem_happyVertices.mp hv) ⟨u.1, huG⟩ (Graph.induced_adj.mpr hadj)
      have hu_sub : (⟨u.1, hmem_V' ⟨u.1, huG⟩⟩ : {w // w ∈ G'.vertices}) = u := Subtype.ext rfl
      rw [← hu_sub, hagree ⟨u.1, huG⟩, hagree v]
      exact heq
  constructor
  · rintro ⟨c, hext, hcnt⟩
    let c' : {v // v ∈ G'.vertices} → Fin x.numColors := fun v =>
      if h1 : v.1 = z₁ then ⟨c₁, hc₁_lt⟩
      else if h2 : v.1 = z₂ then ⟨c₂, hc₂_lt⟩
      else if hv : v.1 ∈ x.graph.vertices then c ⟨v.1, hv⟩
      else ⟨c₁, hc₁_lt⟩
    have hext' : (mhvReducedInst x).ExtendsPrecoloring c' := by
      intro v col hpc
      have hv' : v.1 ∈ z₁ :: z₂ :: V := v.2
      rcases List.mem_cons.mp hv' with hv1 | hrest
      · rw [hv1, hpc'_z₁] at hpc
        simp only [c', hv1, ↓reduceDIte]
        exact Option.some.inj hpc
      · rcases List.mem_cons.mp hrest with hv2 | hvV
        · rw [hv2, hpc'_z₂] at hpc
          simp only [c', hv2, hz₂_ne_z₁, ↓reduceDIte]
          exact Option.some.inj hpc
        · have h1 : v.1 ≠ z₁ := fun h => hz₁_not (h ▸ hvV)
          have h2 : v.1 ≠ z₂ := fun h => hz₂_not (h ▸ hvV)
          have hvG : v.1 ∈ x.graph.vertices := Graph.mem_distinctVertices.mp hvV
          rw [hpc'_V v.1 hvV] at hpc
          simp only [c', h1, h2, hvG, ↓reduceDIte]
          exact hext ⟨v.1, hvG⟩ col hpc
    have hagree : ∀ v : {v // v ∈ x.graph.vertices}, c' ⟨v.1, hmem_V' v⟩ = c v := by
      intro v
      have hvV := Graph.mem_distinctVertices.mpr v.2
      have h1 : v.1 ≠ z₁ := fun h => hz₁_not (h ▸ hvV)
      have h2 : v.1 ≠ z₂ := fun h => hz₂_not (h ▸ hvV)
      simp only [c', h1, h2, v.2, ↓reduceDIte]
    refine ⟨c', hext', ?_⟩
    change x.target ≤ happyVertexCount G'.induced c'
    rw [hcard_eq c c' hext hext' hagree]
    exact hcnt
  · rintro ⟨c', hext', hcnt'⟩
    let c : {v // v ∈ x.graph.vertices} → Fin x.numColors := fun v => c' ⟨v.1, hmem_V' v⟩
    have hext : x.ExtendsPrecoloring c := by
      intro v col hpc
      have hvV := Graph.mem_distinctVertices.mpr v.2
      exact hext' ⟨v.1, hmem_V' v⟩ col ((hpc'_V v.1 hvV).trans hpc)
    refine ⟨c, hext, ?_⟩
    have heq := hcard_eq c c' hext hext' (fun _ => rfl)
    rw [← heq]
    exact hcnt'

private theorem reduceMHVStandard_iff (x : HappyColoringInstance) :
    x ∈ MaxHappyVertices ↔ reduceMHVStandard x ∈ MaxHappyVertices := by
  unfold reduceMHVStandard
  dsimp only
  cases hvp : validPrecolors x with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact ⟨fun hx => absurd (validPrecolors_of_mem_maxHappyVertices hx) (by simp [hvp]),
      fun h => absurd h trivialNoInst_not_mem_MHV⟩
  | true =>
    have hvp' := (validPrecolors_eq_true_iff x).mp hvp
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases ht0 : x.target = 0
    · simp only [ht0, decide_true, ↓reduceIte]
      refine ⟨fun _ => trivialYesInst_mem_MHV, fun _ => ?_⟩
      by_cases hV : x.graph.vertices = []
      · exact ⟨fun v => absurd v.2 (by simp [hV]), fun v _ _ => absurd v.2 (by simp [hV]), by omega⟩
      · have hL : 0 < x.numColors := hvp'.1 hV
        let c : {v // v ∈ x.graph.vertices} → Fin x.numColors := fun v =>
          if h : (x.precolorAt v.1).isSome then
            ⟨(x.precolorAt v.1).get h, hvp'.2 v.1 v.2 _ (Option.some_get h).symm⟩
          else ⟨0, hL⟩
        have hext : x.ExtendsPrecoloring c := by
          intro v col hpc
          have hs : (x.precolorAt v.1).isSome = true := by simp [hpc]
          simp only [c, hs, ↓reduceDIte]
          apply Option.some.inj
          rw [Option.some_get hs, hpc]
        exact ⟨c, hext, by omega⟩
    · simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte]
      set V := x.graph.distinctVertices
      set used := precolorUsedColors x
      by_cases hu1 : used.length ≤ 1
      · simp only [hu1, decide_true, ↓reduceIte]
        by_cases hle : x.target ≤ V.length
        · simp only [hle, decide_true, ↓reduceIte]
          refine ⟨fun _ => trivialYesInst_mem_MHV, fun _ => ?_⟩
          have hVne : x.graph.vertices ≠ [] := by
            intro hV
            have hdv : V = [] := by
              cases h : V with
              | nil => rfl
              | cons a _ =>
                have := (Graph.mem_distinctVertices (G := x.graph) (v := a)).mp
                  (show a ∈ V by rw [h]; exact List.mem_cons_self)
                simp [hV] at this
            have hlen0 : V.length = 0 := by rw [hdv]; rfl
            omega
          have hL : 0 < x.numColors := hvp'.1 hVne
          set col₀ := used.headD 0
          have hcol₀_lt : col₀ < x.numColors := by
            cases h : used with
            | nil => simp [col₀, h, hL]
            | cons a t =>
              simp only [col₀, h, List.headD_cons]
              obtain ⟨v, hv, hpc⟩ := mem_precolorUsedColors_iff.mp
                (show a ∈ used by rw [h]; exact List.mem_cons_self)
              exact hvp'.2 v hv a hpc
          let c : {v // v ∈ x.graph.vertices} → Fin x.numColors := fun _ => ⟨col₀, hcol₀_lt⟩
          have hext : x.ExtendsPrecoloring c := by
            intro v col hpc
            have hmem : col ∈ used := mem_precolorUsedColors_iff.mpr ⟨v.1, v.2, hpc⟩
            cases h : used with
            | nil => rw [h] at hmem; cases hmem
            | cons a t =>
              have hlen : t.length + 1 ≤ 1 := by
                have h1 : (a :: t).length ≤ 1 := h ▸ hu1
                simpa only [List.length_cons] using h1
              have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst ht
              have hcol_eq : col = a := by
                rw [h] at hmem
                exact List.mem_singleton.mp hmem
              simp only [c, col₀, h, List.headD_cons, hcol_eq]
          have hcnt : happyVertexCount x.graph.induced c = V.length := by
            rw [← card_happyVertices]
            have hall : happyVertices x.graph.induced c = Finset.univ := by
              ext v; simp [mem_happyVertices, isHappyVertex_iff, c]
            rw [hall, Finset.card_univ, Graph.card_vertexSubtype, Graph.length_distinctVertices]
          exact ⟨c, hext, by omega⟩
        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun hx => ?_, fun h => absurd h trivialNoInst_not_mem_MHV⟩
          obtain ⟨c, _, hcnt⟩ := hx
          have hleV : happyVertexCount x.graph.induced c ≤ V.length := by
            rw [← card_happyVertices]
            calc (happyVertices x.graph.induced c).card
                ≤ Fintype.card {v // v ∈ x.graph.vertices} := Finset.card_le_univ _
              _ = x.graph.vertices.toFinset.card := Graph.card_vertexSubtype x.graph
              _ = V.length := (Graph.length_distinctVertices x.graph).symm
          omega
      · simp only [hu1, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hused2 : 2 ≤ used.length := by omega
        by_cases hwin : (mhvCanWinSH x || mhvCanWinQH x) = true
        · simp only [hwin, ↓reduceIte]
          refine ⟨fun _ => trivialYesInst_mem_MHV, fun _ => ?_⟩
          rcases Bool.or_eq_true_iff.mp hwin with hSH | hQH
          · unfold mhvCanWinSH at hSH
            obtain ⟨col, hcol_used, hge⟩ := List.any_eq_true.mp hSH
            set SH := V.filter fun v => (x.precolorAt v).isSome && !mhvIsSU x V v
            have hge' : x.target ≤ (SH.filter fun v => decide (x.precolorAt v = some col)).length :=
              of_decide_eq_true hge
            obtain ⟨v₀, hv₀, hpc₀⟩ := mem_precolorUsedColors_iff.mp hcol_used
            have hcol_lt : col < x.numColors := hvp'.2 v₀ hv₀ col hpc₀
            let c : {v // v ∈ x.graph.vertices} → Fin x.numColors := fun v =>
              if h : (x.precolorAt v.1).isSome then
                ⟨(x.precolorAt v.1).get h, hvp'.2 v.1 v.2 _ (Option.some_get h).symm⟩
              else ⟨col, hcol_lt⟩
            have hext : x.ExtendsPrecoloring c := by
              intro v col' hpc
              have hs : (x.precolorAt v.1).isSome = true := by simp [hpc]
              simp only [c, hs, ↓reduceDIte]
              apply Option.some.inj
              rw [Option.some_get hs, hpc]
            refine ⟨c, hext, ?_⟩
            set L := SH.filter fun v => decide (x.precolorAt v = some col)
            have hnodup : L.Nodup := (x.graph.nodup_distinctVertices.filter _).filter _
            have hle_cnt : L.length ≤ happyVertexCount x.graph.induced c := by
              rw [← card_happyVertices, ← List.toFinset_card_of_nodup hnodup]
              refine Finset.card_le_card_of_injOn
                (fun w => if hw : w ∈ x.graph.vertices then ⟨w, hw⟩ else ⟨v₀, hv₀⟩) ?_ ?_
              · intro w hw
                have hm := List.mem_filter.mp (List.mem_toFinset.mp hw)
                have hmSH := List.mem_filter.mp hm.1
                have hwV := Graph.mem_distinctVertices.mp hmSH.1
                have hpcw : x.precolorAt w = some col := of_decide_eq_true hm.2
                have hnotSU : mhvIsSU x V w = false := by
                  have := hmSH.2
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
                  exact this.2
                simp only [Finset.mem_coe, hwV, ↓reduceDIte, mem_happyVertices]
                intro u hadj
                have hcw : c ⟨w, hwV⟩ = ⟨col, hcol_lt⟩ := Fin.ext (hext ⟨w, hwV⟩ col hpcw)
                rw [hcw]
                cases hpu : x.precolorAt u.1 with
                | none =>
                  have hs : (x.precolorAt u.1).isSome = false := by simp [hpu]
                  simp only [c, hs, Bool.false_eq_true, ↓reduceDIte]
                | some col' =>
                  have hcu : c u = ⟨col', hvp'.2 u.1 u.2 col' hpu⟩ := Fin.ext (hext u col' hpu)
                  rw [hcu]
                  by_cases heqc : col' = col
                  · exact Fin.ext heqc
                  · exfalso
                    have hSU : mhvIsSU x V w = true := by
                      unfold mhvIsSU
                      simp only [hpcw, Option.isSome_some, Bool.true_and, List.any_eq_true,
                        Bool.and_eq_true, decide_eq_true_eq]
                      refine ⟨u.1, Graph.mem_distinctVertices.mpr u.2,
                        ⟨(x.graph.adjBool_eq_true_iff _ _).mpr (Graph.induced_adj.mp hadj),
                          by simp [hpu]⟩, ?_⟩
                      rw [hpu]
                      exact fun h => heqc (Option.some.inj h)
                    simp [hSU] at hnotSU
              · intro w₁ hw₁ w₂ hw₂ heq
                have h1 := Graph.mem_distinctVertices.mp
                  (List.mem_filter.mp (List.mem_filter.mp (List.mem_toFinset.mp hw₁)).1).1
                have h2 := Graph.mem_distinctVertices.mp
                  (List.mem_filter.mp (List.mem_filter.mp (List.mem_toFinset.mp hw₂)).1).1
                simp only [h1, h2, ↓reduceDIte] at heq
                exact congrArg Subtype.val heq
            exact hge'.trans hle_cnt
          · unfold mhvCanWinQH at hQH
            obtain ⟨col, hcol_used, hge⟩ := List.any_eq_true.mp hQH
            set QH := V.filter fun v => !(x.precolorAt v).isSome && !mhvIsQU x V v
            have hge' : x.target ≤ (QH.filter fun v =>
                V.all fun u => !(x.graph.adjBool v u && (x.precolorAt u).isSome) ||
                  decide (x.precolorAt u = some col)).length := of_decide_eq_true hge
            obtain ⟨v₀, hv₀, hpc₀⟩ := mem_precolorUsedColors_iff.mp hcol_used
            have hcol_lt : col < x.numColors := hvp'.2 v₀ hv₀ col hpc₀
            let c : {v // v ∈ x.graph.vertices} → Fin x.numColors := fun v =>
              if h : (x.precolorAt v.1).isSome then
                ⟨(x.precolorAt v.1).get h, hvp'.2 v.1 v.2 _ (Option.some_get h).symm⟩
              else ⟨col, hcol_lt⟩
            have hext : x.ExtendsPrecoloring c := by
              intro v col' hpc
              have hs : (x.precolorAt v.1).isSome = true := by simp [hpc]
              simp only [c, hs, ↓reduceDIte]
              apply Option.some.inj
              rw [Option.some_get hs, hpc]
            refine ⟨c, hext, ?_⟩
            set L := QH.filter fun v =>
              V.all fun u => !(x.graph.adjBool v u && (x.precolorAt u).isSome) ||
                decide (x.precolorAt u = some col)
            have hnodup : L.Nodup := (x.graph.nodup_distinctVertices.filter _).filter _
            have hle_cnt : L.length ≤ happyVertexCount x.graph.induced c := by
              rw [← card_happyVertices, ← List.toFinset_card_of_nodup hnodup]
              refine Finset.card_le_card_of_injOn
                (fun w => if hw : w ∈ x.graph.vertices then ⟨w, hw⟩ else ⟨v₀, hv₀⟩) ?_ ?_
              · intro w hw
                have hm := List.mem_filter.mp (List.mem_toFinset.mp hw)
                have hmQH := List.mem_filter.mp hm.1
                have hwV := Graph.mem_distinctVertices.mp hmQH.1
                have hsw : (x.precolorAt w).isSome = false := by
                  have := hmQH.2
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
                  exact this.1
                have hall := List.all_eq_true.mp hm.2
                simp only [Finset.mem_coe, hwV, ↓reduceDIte, mem_happyVertices]
                intro u hadj
                have hcw : c ⟨w, hwV⟩ = ⟨col, hcol_lt⟩ := by
                  simp only [c, hsw, Bool.false_eq_true, ↓reduceDIte]
                rw [hcw]
                cases hpu : x.precolorAt u.1 with
                | none =>
                  have hs : (x.precolorAt u.1).isSome = false := by simp [hpu]
                  simp only [c, hs, Bool.false_eq_true, ↓reduceDIte]
                | some col' =>
                  have hu_all := hall u.1 (Graph.mem_distinctVertices.mpr u.2)
                  have hadjB : x.graph.adjBool w u.1 = true :=
                    (x.graph.adjBool_eq_true_iff _ _).mpr (Graph.induced_adj.mp hadj)
                  simp only [hadjB, hpu, Option.isSome_some, Bool.and_self, Bool.not_true,
                    Bool.false_or, decide_eq_true_eq, Option.some.injEq] at hu_all
                  exact Fin.ext ((hext u col' hpu).trans hu_all)
              · intro w₁ hw₁ w₂ hw₂ heq
                have h1 := Graph.mem_distinctVertices.mp
                  (List.mem_filter.mp (List.mem_filter.mp (List.mem_toFinset.mp hw₁)).1).1
                have h2 := Graph.mem_distinctVertices.mp
                  (List.mem_filter.mp (List.mem_filter.mp (List.mem_toFinset.mp hw₂)).1).1
                simp only [h1, h2, ↓reduceDIte] at heq
                exact congrArg Subtype.val heq
            exact hge'.trans hle_cnt
        · simp only [hwin]
          exact mhvReducedInst_iff hvp hused2

private theorem reduceMHVStandard_vcNum (x : HappyColoringInstance) :
    (reduceMHVStandard x).graph.vertexCoverNum ≤
      2 * (x.target + x.numUsedColors) ^ 2 + 2 := by
  unfold reduceMHVStandard
  dsimp only
  cases hvp : validPrecolors x with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, trivialNoInst_vcNum]
    exact Nat.zero_le _
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs with ht0 hu1 hle hwin
    · rw [trivialYesInst_vcNum]; exact Nat.zero_le _
    · rw [trivialYesInst_vcNum]; exact Nat.zero_le _
    · rw [trivialNoInst_vcNum]; exact Nat.zero_le _
    · rw [trivialYesInst_vcNum]; exact Nat.zero_le _
    · set V := x.graph.distinctVertices
      set used := precolorUsedColors x
      have hused_len : used.length = x.numUsedColors :=
        length_precolorUsedColors_eq_numUsedColors hvp
      have hused2 : 2 ≤ used.length := by
        simp only [decide_eq_true_eq] at hu1; omega
      set SH := V.filter fun v => (x.precolorAt v).isSome && !mhvIsSU x V v
      set QH := V.filter fun v => !(x.precolorAt v).isSome && !mhvIsQU x V v
      set H := V.filter fun v => !mhvIsU x V v
      have hnotSH : ∀ col ∈ used,
          (SH.filter fun v => decide (x.precolorAt v = some col)).length < x.target := by
        intro col hcol
        have hfalse : mhvCanWinSH x = false :=
          (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hwin)).1
        unfold mhvCanWinSH at hfalse
        have hne : decide (x.target ≤
            (SH.filter fun v => decide (x.precolorAt v = some col)).length) = false := by
          cases hd : decide (x.target ≤
              (SH.filter fun v => decide (x.precolorAt v = some col)).length) with
          | false => rfl
          | true =>
            have : (used.any fun col =>
                decide (x.target ≤ (SH.filter fun v =>
                  decide (x.precolorAt v = some col)).length)) = true :=
              List.any_eq_true.mpr ⟨col, hcol, hd⟩
            rw [this] at hfalse; cases hfalse
        simp only [decide_eq_false_iff_not] at hne
        omega
      have hnotQH : ∀ col ∈ used,
          (QH.filter fun v => V.all fun u => !(x.graph.adjBool v u && (x.precolorAt u).isSome) ||
            decide (x.precolorAt u = some col)).length < x.target := by
        intro col hcol
        have hfalse : mhvCanWinQH x = false :=
          (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hwin)).2
        unfold mhvCanWinQH at hfalse
        have hne : decide (x.target ≤ (QH.filter fun v =>
            V.all fun u => !(x.graph.adjBool v u && (x.precolorAt u).isSome) ||
              decide (x.precolorAt u = some col)).length) = false := by
          cases hd : decide (x.target ≤ (QH.filter fun v =>
              V.all fun u => !(x.graph.adjBool v u && (x.precolorAt u).isSome) ||
                decide (x.precolorAt u = some col)).length) with
          | false => rfl
          | true =>
            have : (used.any fun col =>
                decide (x.target ≤ (QH.filter fun v =>
                  V.all fun u => !(x.graph.adjBool v u && (x.precolorAt u).isSome) ||
                    decide (x.precolorAt u = some col)).length)) = true :=
              List.any_eq_true.mpr ⟨col, hcol, hd⟩
            rw [this] at hfalse; cases hfalse
        simp only [decide_eq_false_iff_not] at hne
        omega
      have hSH_le : SH.length ≤ used.length * x.target := by
        rw [← List.toFinset_card_of_nodup (x.graph.nodup_distinctVertices.filter _)]
        have hsub : SH.toFinset ⊆ used.toFinset.biUnion fun col =>
            (SH.filter fun v => decide (x.precolorAt v = some col)).toFinset := by
          intro v hv
          have hm := List.mem_filter.mp (List.mem_toFinset.mp hv)
          have hsome := (Bool.and_eq_true _ _).mp hm.2 |>.1
          obtain ⟨col, hpc⟩ := Option.isSome_iff_exists.mp hsome
          refine Finset.mem_biUnion.mpr ⟨col, List.mem_toFinset.mpr
            (mem_precolorUsedColors_iff.mpr ⟨v, Graph.mem_distinctVertices.mp hm.1, hpc⟩),
            List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp hv, by simp [hpc]⟩)⟩
        calc SH.toFinset.card
            ≤ (used.toFinset.biUnion fun col =>
                (SH.filter fun v => decide (x.precolorAt v = some col)).toFinset).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ col ∈ used.toFinset,
                (SH.filter fun v => decide (x.precolorAt v = some col)).toFinset.card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _col ∈ used.toFinset, x.target :=
              Finset.sum_le_sum fun col hcol => (List.toFinset_card_le _).trans
                (Nat.le_of_lt (hnotSH col (List.mem_toFinset.mp hcol)))
          _ = used.toFinset.card * x.target := by simp
          _ = used.length * x.target := by
              rw [List.toFinset_card_of_nodup (nodup_precolorUsedColors x)]
      have hQH_le : QH.length ≤ used.length * x.target := by
        rw [← List.toFinset_card_of_nodup (x.graph.nodup_distinctVertices.filter _)]
        have hc0_mem : used.getD 0 0 ∈ used := by
          rw [list_getD_eq_getElem _ _ _ (by omega)]; exact List.getElem_mem (by omega)
        have hsub : QH.toFinset ⊆ used.toFinset.biUnion fun col =>
            (QH.filter fun v => V.all fun u => !(x.graph.adjBool v u && (x.precolorAt u).isSome) ||
              decide (x.precolorAt u = some col)).toFinset := by
          intro v hv
          have hvQH := List.mem_toFinset.mp hv
          have hm := List.mem_filter.mp hvQH
          have hnotQU : mhvIsQU x V v = false := by
            have := hm.2
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
            exact this.2
          have hpvNone : (x.precolorAt v).isSome = false := by
            have := hm.2
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
            exact this.1
          by_cases hnbr : ∃ u ∈ V, x.graph.adjBool v u = true ∧ (x.precolorAt u).isSome = true
          · obtain ⟨u₁, hu₁V, hadj1, hsu₁⟩ := hnbr
            obtain ⟨col, hpc₁⟩ := Option.isSome_iff_exists.mp hsu₁
            refine Finset.mem_biUnion.mpr ⟨col, List.mem_toFinset.mpr
              (mem_precolorUsedColors_iff.mpr ⟨u₁, Graph.mem_distinctVertices.mp hu₁V, hpc₁⟩),
              List.mem_toFinset.mpr (List.mem_filter.mpr
                ⟨hvQH, List.all_eq_true.mpr fun u hu => ?_⟩)⟩
            by_cases hboth : x.graph.adjBool v u = true ∧ (x.precolorAt u).isSome = true
            · simp only [hboth.1, hboth.2, Bool.and_self, Bool.not_true, Bool.false_or,
                decide_eq_true_eq]
              by_contra hne
              have hQU : mhvIsQU x V v = true := by
                unfold mhvIsQU
                simp only [hpvNone, Bool.not_false, Bool.true_and, List.any_eq_true,
                  Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨u₁, hu₁V, u, hu, ⟨⟨⟨hadj1, hboth.1⟩, hsu₁⟩, hboth.2⟩,
                  fun heq => hne (heq.symm.trans hpc₁)⟩
              simp [hQU] at hnotQU
            · have hb : (x.graph.adjBool v u && (x.precolorAt u).isSome) = false := by
                cases h1 : x.graph.adjBool v u <;> cases h2 : (x.precolorAt u).isSome
                · rfl
                · rfl
                · rfl
                · exact absurd ⟨h1, h2⟩ hboth
              simp [hb]
          · push Not at hnbr
            refine Finset.mem_biUnion.mpr ⟨used.getD 0 0, List.mem_toFinset.mpr hc0_mem,
              List.mem_toFinset.mpr (List.mem_filter.mpr
                ⟨hvQH, List.all_eq_true.mpr fun u hu => ?_⟩)⟩
            have hb : (x.graph.adjBool v u && (x.precolorAt u).isSome) = false := by
              cases h1 : x.graph.adjBool v u with
              | false => rfl
              | true => simp [hnbr u hu h1]
            simp [hb]
        calc QH.toFinset.card
            ≤ (used.toFinset.biUnion fun col =>
                (QH.filter fun v => V.all fun u =>
                  !(x.graph.adjBool v u && (x.precolorAt u).isSome) ||
                    decide (x.precolorAt u = some col)).toFinset).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ col ∈ used.toFinset,
                (QH.filter fun v => V.all fun u =>
                  !(x.graph.adjBool v u && (x.precolorAt u).isSome) ||
                    decide (x.precolorAt u = some col)).toFinset.card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _col ∈ used.toFinset, x.target :=
              Finset.sum_le_sum fun col hcol => (List.toFinset_card_le _).trans
                (Nat.le_of_lt (hnotQH col (List.mem_toFinset.mp hcol)))
          _ = used.toFinset.card * x.target := by simp
          _ = used.length * x.target := by
              rw [List.toFinset_card_of_nodup (nodup_precolorUsedColors x)]
      have hH_le : H.length ≤ SH.length + QH.length := by
        rw [← List.toFinset_card_of_nodup (x.graph.nodup_distinctVertices.filter _),
          ← List.toFinset_card_of_nodup (x.graph.nodup_distinctVertices.filter _),
          ← List.toFinset_card_of_nodup (x.graph.nodup_distinctVertices.filter _)]
        have hsub : H.toFinset ⊆ SH.toFinset ∪ QH.toFinset := by
          intro v hv
          have hm := List.mem_filter.mp (List.mem_toFinset.mp hv)
          have hnotU : mhvIsU x V v = false := by simpa using hm.2
          unfold mhvIsU at hnotU
          obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hnotU
          rw [Finset.mem_union]
          cases hs : (x.precolorAt v).isSome with
          | true =>
            left
            exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hm.1, by simp [hs, h1]⟩)
          | false =>
            right
            exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hm.1, by simp [hs, h2]⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      set z₁ := firstFreshNat V
      set z₂ := firstFreshNat (z₁ :: V)
      have hvc : (mhvReducedInst x).graph.vertexCoverNum ≤ (z₁ :: z₂ :: H).length := by
        refine vertexCoverNum_le_of_list_cover ?_ ?_
        · intro v hv
          change v ∈ z₁ :: z₂ :: V
          rcases List.mem_cons.mp hv with rfl | hrest
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hrest with rfl | hvH
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_filter.mp hvH).1)
        · intro u _ v _ hadj
          obtain ⟨_, hmem | hmem⟩ := Graph.toSimpleGraph_adj.mp hadj
          · change (u, v) ∈ (z₁, z₂) :: _ at hmem
            rcases List.mem_cons.mp hmem with hp | hrest
            · left; rw [(Prod.mk.inj hp).1]; exact List.mem_cons_self
            · rcases List.mem_append.mp hrest with hz | horig
              · obtain ⟨w, _, hw⟩ := List.mem_flatMap.mp hz
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with h1 | h2
                · left; rw [(Prod.mk.inj h1).1]; exact List.mem_cons_self
                · left; rw [(Prod.mk.inj h2).1]; exact List.mem_cons_of_mem _ List.mem_cons_self
              · have hflt := (List.mem_filter.mp horig).2
                simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq,
                  Bool.not_eq_true', Bool.and_eq_false_iff] at hflt
                obtain ⟨⟨⟨u', hu'V, rfl⟩, ⟨v', hv'V, rfl⟩⟩, hu0 | hv0⟩ := hflt
                · left
                  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_filter.mpr ⟨hu'V, by rw [hu0]; rfl⟩))
                · right
                  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_filter.mpr ⟨hv'V, by rw [hv0]; rfl⟩))
          · change (v, u) ∈ (z₁, z₂) :: _ at hmem
            rcases List.mem_cons.mp hmem with hp | hrest
            · right; rw [(Prod.mk.inj hp).1]; exact List.mem_cons_self
            · rcases List.mem_append.mp hrest with hz | horig
              · obtain ⟨w, _, hw⟩ := List.mem_flatMap.mp hz
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with h1 | h2
                · right; rw [(Prod.mk.inj h1).1]; exact List.mem_cons_self
                · right; rw [(Prod.mk.inj h2).1]; exact List.mem_cons_of_mem _ List.mem_cons_self
              · have hflt := (List.mem_filter.mp horig).2
                simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq,
                  Bool.not_eq_true', Bool.and_eq_false_iff] at hflt
                obtain ⟨⟨⟨v', hv'V, rfl⟩, ⟨u', hu'V, rfl⟩⟩, hv0 | hu0⟩ := hflt
                · right
                  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_filter.mpr ⟨hv'V, by rw [hv0]; rfl⟩))
                · left
                  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_filter.mpr ⟨hu'V, by rw [hu0]; rfl⟩))
      rw [hused_len] at hSH_le hQH_le
      have hprod_le : x.numUsedColors * x.target ≤ (x.target + x.numUsedColors) ^ 2 := by
        nlinarith
      simp only [List.length_cons] at hvc
      omega

/-! ### 3. Polynomial-time computability of the `MHV` reduction -/

private theorem computableInPolyTime_mhvIsSU :
    ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ => mhvIsSU q.1.1 q.1.2 q.2)
      (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encBool := by
  unfold mhvIsSU
  let encQ := encPair (encPair encHappyColoringInstance (encList encNat)) encNat
  have hx := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst
    (encPair encHappyColoringInstance (encList encNat)) encNat)
  have hV := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst
    (encPair encHappyColoringInstance (encList encNat)) encNat)
  have hv := ComputableInPolyTime.snd (encPair encHappyColoringInstance (encList encNat)) encNat
  have hpv := computableInPolyTime_precolorAt.comp (hx.prod hv)
  have hany : ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ =>
        q.1.2.any fun u =>
          q.1.1.graph.adjBool q.2 u && (q.1.1.precolorAt u).isSome &&
            decide (q.1.1.precolorAt u ≠ q.1.1.precolorAt q.2)) encQ encBool := by
    refine ComputableInPolyTime.anyWithInput hV ?_
    have hq := ComputableInPolyTime.fst encQ encNat
    have hu := ComputableInPolyTime.snd encQ encNat
    have hadj := Graph.computableInPolyTime_adjBool_comp
      (computableInPolyTime_graph.comp (hx.comp hq)) (hv.comp hq) hu
    have hpu := computableInPolyTime_precolorAt.comp ((hx.comp hq).prod hu)
    have hne : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ =>
          decide (r.1.1.1.precolorAt r.2 ≠ r.1.1.1.precolorAt r.1.2))
        (encPair encQ encNat) encBool :=
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.decide_eq' hpu (hpv.comp hq))).of_enc_eq fun r => by
          dsimp only [Function.comp_apply]
          by_cases h : r.1.1.1.precolorAt r.2 = r.1.1.1.precolorAt r.1.2 <;> simp [h]
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' hadj
        (ComputableInPolyTime.optionIsSome (encB := encNat) hpu)) hne
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.optionIsSome (encB := encNat) hpv) hany

private theorem computableInPolyTime_mhvIsQU :
    ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ => mhvIsQU q.1.1 q.1.2 q.2)
      (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encBool := by
  unfold mhvIsQU
  let encQ := encPair (encPair encHappyColoringInstance (encList encNat)) encNat
  have hx := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst
    (encPair encHappyColoringInstance (encList encNat)) encNat)
  have hV := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst
    (encPair encHappyColoringInstance (encList encNat)) encNat)
  have hv := ComputableInPolyTime.snd (encPair encHappyColoringInstance (encList encNat)) encNat
  have hpv := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.optionIsSome (encB := encNat)
      (computableInPolyTime_precolorAt.comp (hx.prod hv)))
  have hany1 : ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ =>
        q.1.2.any fun u₁ => q.1.2.any fun u₂ =>
          q.1.1.graph.adjBool q.2 u₁ && q.1.1.graph.adjBool q.2 u₂ &&
            (q.1.1.precolorAt u₁).isSome && (q.1.1.precolorAt u₂).isSome &&
            decide (q.1.1.precolorAt u₁ ≠ q.1.1.precolorAt u₂)) encQ encBool := by
    refine ComputableInPolyTime.anyWithInput hV ?_
    let encR := encPair encQ encNat
    have hq := ComputableInPolyTime.fst encQ encNat
    have hu1 := ComputableInPolyTime.snd encQ encNat
    refine ComputableInPolyTime.anyWithInput (hV.comp hq) ?_
    have hr := ComputableInPolyTime.fst encR encNat
    have hu2 := ComputableInPolyTime.snd encR encNat
    have hx' := hx.comp (hq.comp hr)
    have hv' := hv.comp (hq.comp hr)
    have hu1' := hu1.comp hr
    have hadj1 := Graph.computableInPolyTime_adjBool_comp
      (computableInPolyTime_graph.comp hx') hv' hu1'
    have hadj2 := Graph.computableInPolyTime_adjBool_comp
      (computableInPolyTime_graph.comp hx') hv' hu2
    have hpu1 := computableInPolyTime_precolorAt.comp (hx'.prod hu1')
    have hpu2 := computableInPolyTime_precolorAt.comp (hx'.prod hu2)
    have hne : ComputableInPolyTime
        (fun r : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ =>
          decide (r.1.1.1.1.precolorAt r.1.2 ≠ r.1.1.1.1.precolorAt r.2))
        (encPair encR encNat) encBool :=
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.decide_eq' hpu1 hpu2)).of_enc_eq fun r => by
          dsimp only [Function.comp_apply]
          by_cases h : r.1.1.1.1.precolorAt r.1.2 = r.1.1.1.1.precolorAt r.2 <;> simp [h]
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' hadj1 hadj2)
          (ComputableInPolyTime.optionIsSome (encB := encNat) hpu1))
        (ComputableInPolyTime.optionIsSome (encB := encNat) hpu2)) hne
  exact ComputableInPolyTime.bool_and' hpv hany1

private theorem computableInPolyTime_mhvIsU :
    ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ => mhvIsU q.1.1 q.1.2 q.2)
      (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encBool :=
  ComputableInPolyTime.bool_or' computableInPolyTime_mhvIsSU computableInPolyTime_mhvIsQU

private theorem computableInPolyTime_mhvCanWinSH :
    ComputableInPolyTime mhvCanWinSH encHappyColoringInstance encBool := by
  unfold mhvCanWinSH
  have hV : ComputableInPolyTime (fun x : HappyColoringInstance => x.graph.distinctVertices)
      encHappyColoringInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp computableInPolyTime_graph
  have hSH : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        x.graph.distinctVertices.filter fun v =>
          (x.precolorAt v).isSome && !mhvIsSU x x.graph.distinctVertices v)
      encHappyColoringInstance (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hV ?_
    have hx := ComputableInPolyTime.fst encHappyColoringInstance encNat
    have hv := ComputableInPolyTime.snd encHappyColoringInstance encNat
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.optionIsSome (encB := encNat)
        (computableInPolyTime_precolorAt.comp (hx.prod hv)))
      (ComputableInPolyTime.bool_not.comp
        (computableInPolyTime_mhvIsSU.comp ((hx.prod (hV.comp hx)).prod hv)))
  refine ComputableInPolyTime.anyWithInput computableInPolyTime_precolorUsedColors ?_
  let encQ := encPair encHappyColoringInstance encNat
  have hx := ComputableInPolyTime.fst encHappyColoringInstance encNat
  have hcol := ComputableInPolyTime.snd encHappyColoringInstance encNat
  have hflt : ComputableInPolyTime
      (fun q : HappyColoringInstance × ℕ =>
        (q.1.graph.distinctVertices.filter fun v =>
          (q.1.precolorAt v).isSome && !mhvIsSU q.1 q.1.graph.distinctVertices v).filter
          fun v => decide (q.1.precolorAt v = some q.2)) encQ (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput (hSH.comp hx) ?_
    have hq := ComputableInPolyTime.fst encQ encNat
    have hv := ComputableInPolyTime.snd encQ encNat
    exact ComputableInPolyTime.decide_eq'
      (computableInPolyTime_precolorAt.comp ((hx.comp hq).prod hv))
      ((ComputableInPolyTime.optionSome encNat).comp (hcol.comp hq))
  exact ComputableInPolyTime.binary_le.comp
    ((computableInPolyTime_target.comp hx).prod
      ((ComputableInPolyTime.length_list_binary encNat).comp hflt))

private theorem computableInPolyTime_mhvCanWinQH :
    ComputableInPolyTime mhvCanWinQH encHappyColoringInstance encBool := by
  unfold mhvCanWinQH
  have hV : ComputableInPolyTime (fun x : HappyColoringInstance => x.graph.distinctVertices)
      encHappyColoringInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp computableInPolyTime_graph
  have hQH : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        x.graph.distinctVertices.filter fun v =>
          !(x.precolorAt v).isSome && !mhvIsQU x x.graph.distinctVertices v)
      encHappyColoringInstance (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hV ?_
    have hx := ComputableInPolyTime.fst encHappyColoringInstance encNat
    have hv := ComputableInPolyTime.snd encHappyColoringInstance encNat
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.optionIsSome (encB := encNat)
          (computableInPolyTime_precolorAt.comp (hx.prod hv))))
      (ComputableInPolyTime.bool_not.comp
        (computableInPolyTime_mhvIsQU.comp ((hx.prod (hV.comp hx)).prod hv)))
  refine ComputableInPolyTime.anyWithInput computableInPolyTime_precolorUsedColors ?_
  let encQ := encPair encHappyColoringInstance encNat
  have hx := ComputableInPolyTime.fst encHappyColoringInstance encNat
  have hcol := ComputableInPolyTime.snd encHappyColoringInstance encNat
  have hflt : ComputableInPolyTime
      (fun q : HappyColoringInstance × ℕ =>
        (q.1.graph.distinctVertices.filter fun v =>
          !(q.1.precolorAt v).isSome && !mhvIsQU q.1 q.1.graph.distinctVertices v).filter
          fun v => q.1.graph.distinctVertices.all fun u =>
            !(q.1.graph.adjBool v u && (q.1.precolorAt u).isSome) ||
              decide (q.1.precolorAt u = some q.2)) encQ (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput (hQH.comp hx) ?_
    let encR := encPair encQ encNat
    have hq := ComputableInPolyTime.fst encQ encNat
    have hv := ComputableInPolyTime.snd encQ encNat
    refine ComputableInPolyTime.allWithInput (hV.comp (hx.comp hq)) ?_
    have hr := ComputableInPolyTime.fst encR encNat
    have hu := ComputableInPolyTime.snd encR encNat
    have hx' := hx.comp (hq.comp hr)
    have hadj := Graph.computableInPolyTime_adjBool_comp
      (computableInPolyTime_graph.comp hx') (hv.comp hr) hu
    have hpu := computableInPolyTime_precolorAt.comp (hx'.prod hu)
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bool_and' hadj
        (ComputableInPolyTime.optionIsSome (encB := encNat) hpu)))
      (ComputableInPolyTime.decide_eq' hpu
        ((ComputableInPolyTime.optionSome encNat).comp (hcol.comp (hq.comp hr))))
  exact ComputableInPolyTime.binary_le.comp
    ((computableInPolyTime_target.comp hx).prod
      ((ComputableInPolyTime.length_list_binary encNat).comp hflt))

private theorem computableInPolyTime_mhvReducedInst :
    ComputableInPolyTime mhvReducedInst encHappyColoringInstance encHappyColoringInstance := by
  let z1Fn : HappyColoringInstance → ℕ := fun x => firstFreshNat x.graph.distinctVertices
  let z2Fn : HappyColoringInstance → ℕ := fun x =>
    firstFreshNat (z1Fn x :: x.graph.distinctVertices)
  have hV : ComputableInPolyTime (fun x : HappyColoringInstance => x.graph.distinctVertices)
      encHappyColoringInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp computableInPolyTime_graph
  have hused := computableInPolyTime_precolorUsedColors
  have hc1 : ComputableInPolyTime (fun x : HappyColoringInstance => (precolorUsedColors x).getD 0 0)
      encHappyColoringInstance encNat :=
    ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hused (ComputableInPolyTime.const 0)
  have hc2 : ComputableInPolyTime (fun x : HappyColoringInstance => (precolorUsedColors x).getD 1 0)
      encHappyColoringInstance encNat :=
    ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hused (ComputableInPolyTime.const 1)
  have hz1 : ComputableInPolyTime z1Fn encHappyColoringInstance encNat :=
    computableInPolyTime_firstFreshNat.comp hV
  have hz2 : ComputableInPolyTime z2Fn encHappyColoringInstance encNat :=
    computableInPolyTime_firstFreshNat.comp ((ComputableInPolyTime.cons encNat).comp (hz1.prod hV))
  have hU : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        x.graph.distinctVertices.filter fun v => mhvIsU x x.graph.distinctVertices v)
      encHappyColoringInstance (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hV ?_
    have hx := ComputableInPolyTime.fst encHappyColoringInstance encNat
    have hv := ComputableInPolyTime.snd encHappyColoringInstance encNat
    exact computableInPolyTime_mhvIsU.comp ((hx.prod (hV.comp hx)).prod hv)
  have hV' : ComputableInPolyTime
      (fun x : HappyColoringInstance => z1Fn x :: z2Fn x :: x.graph.distinctVertices)
      encHappyColoringInstance (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      (hz1.prod ((ComputableInPolyTime.cons encNat).comp (hz2.prod hV)))
  have hedges0 : ComputableInPolyTime (fun x : HappyColoringInstance => x.graph.edges)
      encHappyColoringInstance (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.snd _ _).comp
      (computableInPolyTime_graph.of_enc_eq fun _ => rfl)
  have hEorig : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        x.graph.edges.filter fun e =>
          (x.graph.distinctVertices.any fun w => decide (w = e.1)) &&
            (x.graph.distinctVertices.any fun w => decide (w = e.2)) &&
            !(mhvIsU x x.graph.distinctVertices e.1 && mhvIsU x x.graph.distinctVertices e.2))
      encHappyColoringInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput hedges0 ?_
    let encQ := encPair encHappyColoringInstance (encPair encNat encNat)
    have hx := ComputableInPolyTime.fst encHappyColoringInstance (encPair encNat encNat)
    have he := ComputableInPolyTime.snd encHappyColoringInstance (encPair encNat encNat)
    have he1 := (ComputableInPolyTime.fst encNat encNat).comp he
    have he2 := (ComputableInPolyTime.snd encNat encNat).comp he
    have hin1 : ComputableInPolyTime
        (fun q : HappyColoringInstance × (ℕ × ℕ) =>
          q.1.graph.distinctVertices.any fun w => decide (w = q.2.1)) encQ encBool := by
      refine ComputableInPolyTime.anyWithInput (hV.comp hx) ?_
      exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        (he1.comp (ComputableInPolyTime.fst _ _))
    have hin2 : ComputableInPolyTime
        (fun q : HappyColoringInstance × (ℕ × ℕ) =>
          q.1.graph.distinctVertices.any fun w => decide (w = q.2.2)) encQ encBool := by
      refine ComputableInPolyTime.anyWithInput (hV.comp hx) ?_
      exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        (he2.comp (ComputableInPolyTime.fst _ _))
    have hu1 := computableInPolyTime_mhvIsU.comp ((hx.prod (hV.comp hx)).prod he1)
    have hu2 := computableInPolyTime_mhvIsU.comp ((hx.prod (hV.comp hx)).prod he2)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' hin1 hin2)
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bool_and' hu1 hu2))
  have hEz : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        (x.graph.distinctVertices.filter fun v => mhvIsU x x.graph.distinctVertices v).flatMap
          fun u => [(z1Fn x, u), (z2Fn x, u)])
      encHappyColoringInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hU ?_
    have hx := ComputableInPolyTime.fst encHappyColoringInstance encNat
    have hu := ComputableInPolyTime.snd encHappyColoringInstance encNat
    have hp1 : ComputableInPolyTime
        (fun q : HappyColoringInstance × ℕ => (z1Fn q.1, q.2))
        (encPair encHappyColoringInstance encNat) (encPair encNat encNat) :=
      (hz1.comp hx).prod hu
    have hp2 : ComputableInPolyTime
        (fun q : HappyColoringInstance × ℕ => (z2Fn q.1, q.2))
        (encPair encHappyColoringInstance encNat) (encPair encNat encNat) :=
      (hz2.comp hx).prod hu
    have hnil : ComputableInPolyTime
        (fun _ : HappyColoringInstance × ℕ => ([] : List (ℕ × ℕ)))
        (encPair encHappyColoringInstance encNat) (encList (encPair encNat encNat)) :=
      ComputableInPolyTime.const []
    have hl2 : ComputableInPolyTime
        (fun q : HappyColoringInstance × ℕ => [(z2Fn q.1, q.2)])
        (encPair encHappyColoringInstance encNat) (encList (encPair encNat encNat)) :=
      ((ComputableInPolyTime.cons (encPair encNat encNat)).comp (hp2.prod hnil)).of_enc_eq
        fun _ => rfl
    exact ((ComputableInPolyTime.cons (encPair encNat encNat)).comp (hp1.prod hl2)).of_enc_eq
      fun _ => rfl
  have hE' : ComputableInPolyTime
      (fun x : HappyColoringInstance => (mhvReducedInst x).graph.edges)
      encHappyColoringInstance (encList (encPair encNat encNat)) :=
    ((ComputableInPolyTime.cons (encPair encNat encNat)).comp
      ((hz1.prod hz2).prod (ComputableInPolyTime.listAppend' hEz hEorig))).of_enc_eq fun _ => rfl
  have hG' : ComputableInPolyTime (fun x : HappyColoringInstance => (mhvReducedInst x).graph)
      encHappyColoringInstance encGraph := (hV'.prod hE').of_enc_eq fun _ => rfl
  have hpcV : ComputableInPolyTime
      (fun x : HappyColoringInstance => x.graph.distinctVertices.map x.precolorAt)
      encHappyColoringInstance (encList (encOption encNat)) := by
    refine ComputableInPolyTime.mapWithInput hV ?_
    exact computableInPolyTime_precolorAt.comp
      ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.snd _ _))
  have hpc' : ComputableInPolyTime (fun x : HappyColoringInstance => (mhvReducedInst x).precolor)
      encHappyColoringInstance (encList (encOption encNat)) :=
    ((ComputableInPolyTime.cons (encOption encNat)).comp
      (((ComputableInPolyTime.optionSome encNat).comp hc1).prod
        ((ComputableInPolyTime.cons (encOption encNat)).comp
          (((ComputableInPolyTime.optionSome encNat).comp hc2).prod hpcV)))).of_enc_eq fun _ => rfl
  exact (computableInPolyTime_mkHappy hG' computableInPolyTime_numColors hpc'
    computableInPolyTime_target).of_enc_eq fun x => by
      change encHappyColoringInstance ⟨(mhvReducedInst x).graph, x.numColors,
        (mhvReducedInst x).precolor, x.target⟩ = encHappyColoringInstance (mhvReducedInst x)
      rfl

private theorem computableInPolyTime_reduceMHVStandard :
    ComputableInPolyTime reduceMHVStandard encHappyColoringInstance encHappyColoringInstance := by
  unfold reduceMHVStandard
  have hvp := computableInPolyTime_validPrecolors
  have ht0 := ComputableInPolyTime.decide_eq' computableInPolyTime_target
    (ComputableInPolyTime.const 0)
  have hV : ComputableInPolyTime (fun x : HappyColoringInstance => x.graph.distinctVertices)
      encHappyColoringInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp computableInPolyTime_graph
  have hused := computableInPolyTime_precolorUsedColors
  have hu1 := ComputableInPolyTime.binary_le.comp
    (((ComputableInPolyTime.length_list_binary encNat).comp hused).prod
      (ComputableInPolyTime.const 1))
  have hleV := ComputableInPolyTime.binary_le.comp
    (computableInPolyTime_target.prod
      ((ComputableInPolyTime.length_list_binary encNat).comp hV))
  exact ComputableInPolyTime.ite (ComputableInPolyTime.bool_not.comp hvp)
    (ComputableInPolyTime.const trivialNoInst)
    (ComputableInPolyTime.ite ht0 (ComputableInPolyTime.const trivialYesInst)
      (ComputableInPolyTime.ite hu1
        (ComputableInPolyTime.ite hleV (ComputableInPolyTime.const trivialYesInst)
          (ComputableInPolyTime.const trivialNoInst))
        (ComputableInPolyTime.ite
          (ComputableInPolyTime.bool_or' computableInPolyTime_mhvCanWinSH
            computableInPolyTime_mhvCanWinQH)
          (ComputableInPolyTime.const trivialYesInst)
          computableInPolyTime_mhvReducedInst)))

/-- **Lemma 3 (sharp form, Misra–Reddy `arXiv:1708.03853`, Section 3.3)**:
`MaxHappyVertices` is fixed-parameter tractable when parameterized by `k + ℓ_used`, where `k`
is the desired number of happy vertices (`x.target`) and `ℓ_used` is the number of colors used
in the precoloring (`x.numUsedColors`). -/
theorem maxHappyVertices_mem_FPT_target_add_usedColors :
    MaxHappyVertices ∈ FPT encHappyColoringInstance fun x => x.target + x.numUsedColors :=
  (FPTReducible.of_computableInPolyTime computableInPolyTime_reduceMHVStandard
    (h := fun τ => 2 * τ ^ 2 + 2) reduceMHVStandard_vcNum reduceMHVStandard_iff).mem_FPT
    maxHappyVertices_mem_FPT_vertexCover

/-- **Lemma 3 (Misra–Reddy `arXiv:1708.03853`, Section 3.3)**:
`MaxHappyVertices` is fixed-parameter tractable when parameterized by `k + ℓ`, where `k` is the
desired number of happy vertices (`x.target`) and `ℓ` is the total number of available colors
(`x.numColors`). -/
theorem maxHappyVertices_mem_FPT_target_add_colors :
    MaxHappyVertices ∈ FPT encHappyColoringInstance fun x => x.target + x.numColors :=
  FPT_subset_FPT_of_le_comp
    (enc := encHappyColoringInstance)
    (κ := fun x => x.target + x.numUsedColors)
    (κ' := fun x => x.target + x.numColors)
    (h := fun n => n)
    (fun x => Nat.add_le_add_left x.numUsedColors_le_numColors x.target)
    maxHappyVertices_mem_FPT_target_add_usedColors

end

end Papers.arxiv_1708_03853
