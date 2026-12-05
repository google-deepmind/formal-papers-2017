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
public import Papers.arxiv_1708_03853.CliqueModulatorLemma
public import Papers.arxiv_1708_03853.Cographs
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
import Papers.arxiv_1708_03853.VertexCoverMHE

/-!
# Standard Parameterization for `MHE` (Lemma 2)

Formalizes Lemma 2 of Misra and Reddy (`arXiv:1708.03853`, Section 3.3): `MaxHappyEdges` is
`FPT` when parameterized by the standard parameter `k` (the target number of happy edges),
via a polynomial-time `FPT` reduction to Theorem 2 (`maxHappyEdges_mem_FPT_vertexCover`).

Also provides shared trivial `YES`/`NO` instances and precolor-cardinality helpers used by the
companion `MHV` standard-parameterization module `StandardParamMHV`.

## Main results

* `Papers.«arxiv-1708.03853».maxHappyEdges_mem_FPT_target`:
  **Lemma 2**: `MaxHappyEdges` is `FPT` parameterized by `x.target`.
-/

namespace Papers.arxiv_1708_03853

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### 1. Shared trivial instances, vertex-cover bound, and used-color count -/

theorem length_precolorUsedColors_eq_numUsedColors {x : HappyColoringInstance}
    (hvp : validPrecolors x = true) :
    (precolorUsedColors x).length = x.numUsedColors := by
  have hvp' := (validPrecolors_eq_true_iff x).mp hvp
  rw [← HappyColoringInstance.card_usedColorSet,
    ← List.toFinset_card_of_nodup (nodup_precolorUsedColors x)]
  congr 1
  ext col
  simp only [List.mem_toFinset, mem_precolorUsedColors_iff,
    HappyColoringInstance.mem_usedColorSet]
  exact ⟨fun ⟨v, hv, hpc⟩ => ⟨hvp'.2 v hv col hpc, v, hv, hpc⟩, fun ⟨_, h⟩ => h⟩

theorem validPrecolors_of_mem_maxHappyEdges {x : HappyColoringInstance}
    (hx : x ∈ MaxHappyEdges) : validPrecolors x = true := by
  obtain ⟨c, hext, _⟩ := hx
  rw [validPrecolors_eq_true_iff]
  refine ⟨fun hne => ?_, fun v hv col hpc => ?_⟩
  · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
    exact Fin.pos (c ⟨v, hv⟩)
  · rw [← hext ⟨v, hv⟩ col hpc]
    exact (c ⟨v, hv⟩).2

theorem validPrecolors_of_mem_maxHappyVertices {x : HappyColoringInstance}
    (hx : x ∈ MaxHappyVertices) : validPrecolors x = true := by
  obtain ⟨c, hext, _⟩ := hx
  rw [validPrecolors_eq_true_iff]
  refine ⟨fun hne => ?_, fun v hv col hpc => ?_⟩
  · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
    exact Fin.pos (c ⟨v, hv⟩)
  · rw [← hext ⟨v, hv⟩ col hpc]
    exact (c ⟨v, hv⟩).2

/-- Trivial `YES` instance of both `MaxHappyEdges` and `MaxHappyVertices`. -/
def trivialYesInst : HappyColoringInstance := ⟨⟨[], []⟩, 0, [], 0⟩

/-- Trivial `NO` instance of both `MaxHappyEdges` and `MaxHappyVertices`. -/
def trivialNoInst : HappyColoringInstance := ⟨⟨[0], []⟩, 0, [none], 1⟩

theorem trivialYesInst_mem_MHE : trivialYesInst ∈ MaxHappyEdges := by
  refine ⟨fun v => absurd v.2 (by simp [trivialYesInst]), ?_, Nat.zero_le _⟩
  intro v _ _; exact absurd v.2 (by simp [trivialYesInst])

theorem trivialYesInst_mem_MHV : trivialYesInst ∈ MaxHappyVertices := by
  refine ⟨fun v => absurd v.2 (by simp [trivialYesInst]), ?_, Nat.zero_le _⟩
  intro v _ _; exact absurd v.2 (by simp [trivialYesInst])

theorem trivialNoInst_not_mem_MHE : trivialNoInst ∉ MaxHappyEdges := by
  rintro ⟨c, _, _⟩
  exact Fin.elim0 (c ⟨0, by simp [trivialNoInst]⟩)

theorem trivialNoInst_not_mem_MHV : trivialNoInst ∉ MaxHappyVertices := by
  rintro ⟨c, _, _⟩
  exact Fin.elim0 (c ⟨0, by simp [trivialNoInst]⟩)

theorem trivialYesInst_vcNum : trivialYesInst.graph.vertexCoverNum = 0 := by
  have hmem : (⟨trivialYesInst.graph, 0⟩ : VertexCoverInstance) ∈ VertexCover := by
    rw [mem_VertexCover_iff_exists_card_le]
    exact ⟨Nat.zero_le _, ∅, fun _ h => absurd h (Finset.notMem_empty _),
      fun _ hu => absurd hu (by simp [trivialYesInst]), Finset.card_empty.le⟩
  exact Nat.eq_zero_of_le_zero (trivialYesInst.graph.vertexCoverNum_le_of_mem_VertexCover hmem)

theorem trivialNoInst_vcNum : trivialNoInst.graph.vertexCoverNum = 0 := by
  have hmem : (⟨trivialNoInst.graph, 0⟩ : VertexCoverInstance) ∈ VertexCover := by
    rw [mem_VertexCover_iff_exists_card_le]
    refine ⟨Nat.zero_le _, ∅, fun _ h => absurd h (Finset.notMem_empty _), ?_,
      Finset.card_empty.le⟩
    intro u _ v _ hadj
    rw [Graph.toSimpleGraph_adj] at hadj
    simp [trivialNoInst] at hadj
  exact Nat.eq_zero_of_le_zero (trivialNoInst.graph.vertexCoverNum_le_of_mem_VertexCover hmem)

theorem vertexCoverNum_le_of_list_cover {G : Graph} {S : List ℕ}
    (hSV : ∀ v ∈ S, v ∈ G.vertices)
    (hcov : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) :
    G.vertexCoverNum ≤ S.length := by
  have hsub : S.toFinset ⊆ G.vertices.toFinset := fun v hv =>
    List.mem_toFinset.mpr (hSV v (List.mem_toFinset.mp hv))
  have hmem : (⟨G, S.toFinset.card⟩ : VertexCoverInstance) ∈ VertexCover := by
    rw [mem_VertexCover_iff_exists_card_le]
    refine ⟨Finset.card_le_card hsub, S.toFinset,
      fun v hv => hSV v (List.mem_toFinset.mp hv),
      fun u hu v hv hadj => ?_, le_rfl⟩
    rcases hcov u hu v hv hadj with huS | hvS
    · exact Or.inl (List.mem_toFinset.mpr huS)
    · exact Or.inr (List.mem_toFinset.mpr hvS)
  exact (G.vertexCoverNum_le_of_mem_VertexCover hmem).trans (List.toFinset_card_le S)

/-! ### 2. Combinatorial lower bound on uncolored vertices of positive degree -/

/-- If every uncolored vertex in a finite graph `G` has degree at least `1`, then there exists a
valid total coloring `c` extending `p` that produces at least `|Q| / 2` happy edges incident to the
uncolored set `Q`. -/
private noncomputable def uncolHappyEdges {V : Type*} [Fintype V] (G : SimpleGraph V)
    {L : ℕ} (p : V → Option (Fin L)) (c : V → Fin L) : Finset (Sym2 V) := by
  classical exact (happyEdges G c).filter fun e => ∃ w, p w = none ∧ w ∈ e

private theorem uncolHappyEdges_subset {V : Type*} [Fintype V] (G : SimpleGraph V)
    {L : ℕ} (p : V → Option (Fin L)) (c : V → Fin L) :
    uncolHappyEdges G p c ⊆ happyEdges G c := by
  classical exact Finset.filter_subset _ _

private theorem exists_coloring_two_mul_happyEdges_ge_uncolored {V : Type*} [Fintype V]
    (G : SimpleGraph V) {L : ℕ} (hL : 0 < L) :
    ∀ n : ℕ, ∀ p : V → Option (Fin L),
      (Finset.univ.filter fun v => p v = none).card = n →
      (∀ v, p v = none → ∃ u, G.Adj v u) →
      ∃ c : V → Fin L, (∀ v col, p v = some col → c v = col) ∧
        n ≤ 2 * (uncolHappyEdges G p c).card := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hcard hdeg
    set Q : Finset V := Finset.univ.filter fun v => p v = none
    by_cases hQ : Q = ∅
    · have hn0 : n = 0 := by rw [← hcard, hQ, Finset.card_empty]
      subst hn0
      refine ⟨fun v => (p v).getD ⟨0, hL⟩, fun v col hpc => by simp [hpc], Nat.zero_le _⟩
    · have hQne : Q.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQ
      by_cases hcross : ∃ v ∈ Q, ∃ s, G.Adj v s ∧ p s ≠ none
      · obtain ⟨v, hvQ, s, hadj, hs_ne⟩ := hcross
        obtain ⟨col, hps⟩ := Option.ne_none_iff_exists'.mp hs_ne
        let p' : V → Option (Fin L) := Function.update p v (some col)
        have hQ'_eq : (Finset.univ.filter fun w => p' w = none) = Q.erase v := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Q, p']
          by_cases hwv : w = v
          · subst hwv; simp
          · simp [hwv]
        have hcard' : (Finset.univ.filter fun w => p' w = none).card = n - 1 := by
          rw [hQ'_eq, Finset.card_erase_of_mem hvQ, hcard]
        have hlt : n - 1 < n := by
          have : 0 < Q.card := hQne.card_pos
          omega
        have hdeg' : ∀ w, p' w = none → ∃ u, G.Adj w u := by
          intro w hw
          have hwQ : w ∈ Q.erase v := hQ'_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
          exact hdeg w (Finset.mem_filter.mp (Finset.mem_of_mem_erase hwQ)).2
        obtain ⟨c, hext', hcnt'⟩ := ih (n - 1) hlt p' hcard' hdeg'
        have hext : ∀ w col', p w = some col' → c w = col' := by
          intro w col' hpw
          have hne : w ≠ v := fun heq => by
            subst heq
            have hv0 := (Finset.mem_filter.mp hvQ).2
            rw [hv0] at hpw; cases hpw
          exact hext' w col' (by simp [p', hne, hpw])
        have hcv : c v = col := hext' v col (by simp [p'])
        have hcs : c s = col := hext s col hps
        let e₀ : Sym2 V := s(v, s)
        let E := (happyEdges G c).filter fun e => ∃ w, p w = none ∧ w ∈ e
        let E' := (happyEdges G c).filter fun e => ∃ w, p' w = none ∧ w ∈ e
        have he₀_mem : e₀ ∈ E := by
          refine Finset.mem_filter.mpr ⟨mem_happyEdges.mpr ?_,
            ⟨v, (Finset.mem_filter.mp hvQ).2, Sym2.mem_mk_left v s⟩⟩
          rw [isHappyEdge_mk_iff]
          exact ⟨hadj, hcv.trans hcs.symm⟩
        have he₀_not : e₀ ∉ E' := by
          intro hm
          obtain ⟨w, hpw', hwe⟩ := (Finset.mem_filter.mp hm).2
          have hw_or : w = v ∨ w = s := by simpa [e₀] using Sym2.mem_iff.mp hwe
          rcases hw_or with rfl | rfl
          · simp [p'] at hpw'
          · have hwv : w ≠ v := hadj.ne.symm
            simp [p', hwv, hps] at hpw'
        have hsub : insert e₀ E' ⊆ E := by
          intro e he
          rcases Finset.mem_insert.mp he with rfl | he'
          · exact he₀_mem
          · obtain ⟨hhap, w, hpw', hwe⟩ := Finset.mem_filter.mp he'
            have hwQ : w ∈ Q.erase v := hQ'_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpw'⟩
            exact Finset.mem_filter.mpr
              ⟨hhap, w, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hwQ)).2, hwe⟩
        have hcard_le : E'.card + 1 ≤ E.card := by
          have := Finset.card_le_card hsub
          rwa [Finset.card_insert_of_notMem he₀_not] at this
        refine ⟨c, hext, ?_⟩
        have hE'_eq : E'.card = (uncolHappyEdges G p' c).card := by congr 1
        have hE_eq : E.card = (uncolHappyEdges G p c).card := by congr 1
        omega
      · push Not at hcross
        obtain ⟨v, hvQ⟩ := hQne
        have hpv : p v = none := (Finset.mem_filter.mp hvQ).2
        obtain ⟨u, hadj⟩ := hdeg v hpv
        have hpu : p u = none := hcross v hvQ u hadj
        have huQ : u ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu⟩
        have huv : u ≠ v := hadj.ne.symm
        let col0 : Fin L := ⟨0, hL⟩
        let p' : V → Option (Fin L) :=
          Function.update (Function.update p v (some col0)) u (some col0)
        have hQ'_eq : (Finset.univ.filter fun w => p' w = none) = (Q.erase v).erase u := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Q, p']
          by_cases hwu : w = u
          · subst hwu; simp
          · by_cases hwv : w = v
            · subst hwv; simp [hwu]
            · simp [hwu, hwv]
        have hu_er : u ∈ Q.erase v := Finset.mem_erase.mpr ⟨huv, huQ⟩
        have hcard' : (Finset.univ.filter fun w => p' w = none).card = n - 2 := by
          rw [hQ'_eq, Finset.card_erase_of_mem hu_er, Finset.card_erase_of_mem hvQ, hcard]
          omega
        have hQ_ge2 : 2 ≤ Q.card := by
          have h1 : 1 ≤ (Q.erase v).card := Finset.Nonempty.card_pos ⟨u, hu_er⟩
          have h2 := Finset.card_erase_add_one hvQ
          omega
        have hlt : n - 2 < n := by omega
        have hdeg' : ∀ w, p' w = none → ∃ z, G.Adj w z := by
          intro w hw
          have hwQ : w ∈ (Q.erase v).erase u :=
            hQ'_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
          exact hdeg w (Finset.mem_filter.mp
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwQ))).2
        obtain ⟨c, hext', hcnt'⟩ := ih (n - 2) hlt p' hcard' hdeg'
        have hext : ∀ w col', p w = some col' → c w = col' := by
          intro w col' hpw
          have hwu : w ≠ u := fun h => by subst h; rw [hpu] at hpw; cases hpw
          have hwv : w ≠ v := fun h => by subst h; rw [hpv] at hpw; cases hpw
          exact hext' w col' (by simp [p', hwu, hwv, hpw])
        have hcu : c u = col0 := hext' u col0 (by simp [p'])
        have hcv : c v = col0 := hext' v col0 (by simp [p', huv.symm])
        let e₀ : Sym2 V := s(v, u)
        let E := (happyEdges G c).filter fun e => ∃ w, p w = none ∧ w ∈ e
        let E' := (happyEdges G c).filter fun e => ∃ w, p' w = none ∧ w ∈ e
        have he₀_mem : e₀ ∈ E := by
          refine Finset.mem_filter.mpr ⟨mem_happyEdges.mpr ?_, ⟨v, hpv, Sym2.mem_mk_left v u⟩⟩
          rw [isHappyEdge_mk_iff]
          exact ⟨hadj, hcv.trans hcu.symm⟩
        have he₀_not : e₀ ∉ E' := by
          intro hm
          obtain ⟨w, hpw', hwe⟩ := (Finset.mem_filter.mp hm).2
          have hw_or : w = v ∨ w = u := by simpa [e₀] using Sym2.mem_iff.mp hwe
          rcases hw_or with rfl | rfl
          · simp [p', huv.symm] at hpw'
          · simp [p'] at hpw'
        have hsub : insert e₀ E' ⊆ E := by
          intro e he
          rcases Finset.mem_insert.mp he with rfl | he'
          · exact he₀_mem
          · obtain ⟨hhap, w, hpw', hwe⟩ := Finset.mem_filter.mp he'
            have hwQ : w ∈ (Q.erase v).erase u :=
              hQ'_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpw'⟩
            exact Finset.mem_filter.mpr ⟨hhap, w,
              (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwQ))).2, hwe⟩
        have hcard_le : E'.card + 1 ≤ E.card := by
          have := Finset.card_le_card hsub
          rwa [Finset.card_insert_of_notMem he₀_not] at this
        refine ⟨c, hext, ?_⟩
        have hE'_eq : E'.card = (uncolHappyEdges G p' c).card := by congr 1
        have hE_eq : E.card = (uncolHappyEdges G p c).card := by congr 1
        omega

/-! ### 3. Polynomial-time `FPT` reduction for `MHE` parameterized by `k` -/

private def preHappyEdgePairs (x : HappyColoringInstance) : List (ℕ × ℕ) :=
  let V := x.graph.distinctVertices
  V.flatMap fun u =>
    (V.filter fun v =>
      decide (u < v) && x.graph.adjBool u v &&
      (x.precolorAt u).isSome && (x.precolorAt v).isSome &&
      decide (x.precolorAt u = x.precolorAt v)).map fun v => (u, v)

private def preHappyEdgeCount (x : HappyColoringInstance) : ℕ :=
  (preHappyEdgePairs x).length

private def mheReducedGraph (x : HappyColoringInstance) : Graph :=
  ⟨x.graph.vertices, x.graph.edges.filter fun e =>
    !((x.precolorAt e.1).isSome && (x.precolorAt e.2).isSome)⟩

private def reduceMHEStandard (x : HappyColoringInstance) : HappyColoringInstance :=
  if !validPrecolors x then trivialNoInst
  else
    let hS := preHappyEdgeCount x
    if decide (x.target ≤ hS) then trivialYesInst
    else
      let k' := x.target - hS
      let G' := mheReducedGraph x
      let V := x.graph.distinctVertices
      let Q' := V.filter fun v => !(x.precolorAt v).isSome && V.any fun u => G'.adjBool v u
      if decide (2 * k' ≤ Q'.length) then trivialYesInst
      else ⟨G', x.numColors, x.precolor, k'⟩

private theorem nodup_preHappyEdgePairs (x : HappyColoringInstance) :
    (preHappyEdgePairs x).Nodup := by
  unfold preHappyEdgePairs
  dsimp only
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => (x.graph.nodup_distinctVertices.filter _).map
      (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  refine x.graph.nodup_distinctVertices.imp_of_mem ?_
  intro u₁ u₂ _ _ hne
  change List.Disjoint _ _
  rw [List.disjoint_left]
  intro p hp1 hp2
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
  obtain ⟨_, _, h2⟩ := List.mem_map.mp hp2
  exact hne (Prod.mk.inj h2).1.symm

private theorem happyEdgeCount_split_mheReduced {x : HappyColoringInstance}
    (c : {v // v ∈ x.graph.vertices} → Fin x.numColors) (hext : x.ExtendsPrecoloring c) :
    happyEdgeCount x.graph.induced c =
      happyEdgeCount (mheReducedGraph x).induced c + preHappyEdgeCount x := by
  classical
  have hG'_adj : ∀ u v : {v // v ∈ x.graph.vertices},
      (mheReducedGraph x).induced.Adj u v ↔
        x.graph.induced.Adj u v ∧
          ((x.precolorAt u.1).isSome && (x.precolorAt v.1).isSome) = false := by
    intro u v
    simp only [Graph.induced_adj, Graph.toSimpleGraph_adj, mheReducedGraph, List.mem_filter,
      Bool.not_eq_true']
    constructor
    · rintro ⟨hne, ⟨h1, hb1⟩ | ⟨h2, hb2⟩⟩
      · exact ⟨⟨hne, Or.inl h1⟩, hb1⟩
      · exact ⟨⟨hne, Or.inr h2⟩, by simpa [Bool.and_comm] using hb2⟩
    · rintro ⟨⟨hne, h1 | h2⟩, hb⟩
      · exact ⟨hne, Or.inl ⟨h1, hb⟩⟩
      · exact ⟨hne, Or.inr ⟨h2, by simpa [Bool.and_comm] using hb⟩⟩
  let bothPre : Sym2 {v // v ∈ x.graph.vertices} → Bool :=
    Sym2.lift ⟨fun u v => (x.precolorAt u.1).isSome && (x.precolorAt v.1).isSome,
      fun u v => Bool.and_comm _ _⟩
  set E1 : Finset (Sym2 {v // v ∈ x.graph.vertices}) := happyEdges (mheReducedGraph x).induced c
  set E2 : Finset (Sym2 {v // v ∈ x.graph.vertices}) :=
    (happyEdges x.graph.induced c).filter fun e => bothPre e = true
  have hE1_eq : E1 = (happyEdges x.graph.induced c).filter fun e => bothPre e = false := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      have hm1 : s(u, v) ∈ E1 ↔ (mheReducedGraph x).induced.Adj u v ∧ c u = c v :=
        (mem_happyEdges (G := (mheReducedGraph x).induced) (c := c) (e := s(u, v))).trans
          isHappyEdge_mk_iff
      rw [hm1, hG'_adj u v]
      simp only [Finset.mem_filter, mem_happyEdges, isHappyEdge_mk_iff, bothPre, Sym2.lift_mk]
      tauto
  have hdisj : Disjoint E1 E2 := by
    rw [hE1_eq, Finset.disjoint_left]
    intro e h1 h2
    have b1 := (Finset.mem_filter.mp h1).2
    have b2 := (Finset.mem_filter.mp h2).2
    rw [b2] at b1
    cases b1
  have hunion : happyEdges x.graph.induced c = E1 ∪ E2 := by
    ext e
    rw [hE1_eq]
    simp only [Finset.mem_union, Finset.mem_filter, E2]
    cases bothPre e <;> simp
  have hE1_card : E1.card = happyEdgeCount (mheReducedGraph x).induced c :=
    card_happyEdges (mheReducedGraph x).induced c
  have hE2_card : E2.card = preHappyEdgeCount x := by
    unfold preHappyEdgeCount
    rw [← List.toFinset_card_of_nodup (nodup_preHappyEdgePairs x)]
    symm
    refine Finset.card_bij
      (fun p hp =>
        have hm := List.mem_toFinset.mp hp
        have hu : p.1 ∈ x.graph.vertices := by
          unfold preHappyEdgePairs at hm
          obtain ⟨u, hu, h2⟩ := List.mem_flatMap.mp hm
          obtain ⟨v, _, heq⟩ := List.mem_map.mp h2
          cases heq
          exact Graph.mem_distinctVertices.mp hu
        have hv : p.2 ∈ x.graph.vertices := by
          unfold preHappyEdgePairs at hm
          obtain ⟨u, _, h2⟩ := List.mem_flatMap.mp hm
          obtain ⟨v, hv, heq⟩ := List.mem_map.mp h2
          cases heq
          exact Graph.mem_distinctVertices.mp (List.mem_filter.mp hv).1
        s(⟨p.1, hu⟩, ⟨p.2, hv⟩)) ?_ ?_ ?_
    · intro p hp
      have hm := List.mem_toFinset.mp hp
      unfold preHappyEdgePairs at hm
      obtain ⟨u, hu, h2⟩ := List.mem_flatMap.mp hm
      obtain ⟨v, hv, heq⟩ := List.mem_map.mp h2
      cases heq
      have hflt := (List.mem_filter.mp hv).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hflt
      obtain ⟨⟨⟨⟨hlt, hadj⟩, hsu⟩, hsv⟩, hpeq⟩ := hflt
      obtain ⟨cu, hcu⟩ := Option.isSome_iff_exists.mp hsu
      have hcv : x.precolorAt v = some cu := hpeq.symm.trans hcu
      refine Finset.mem_filter.mpr ⟨mem_happyEdges.mpr ?_, ?_⟩
      · rw [isHappyEdge_mk_iff]
        refine ⟨Graph.induced_adj.mpr ((x.graph.adjBool_eq_true_iff u v).mp hadj), Fin.ext ?_⟩
        rw [hext ⟨u, Graph.mem_distinctVertices.mp hu⟩ cu hcu,
          hext ⟨v, Graph.mem_distinctVertices.mp (List.mem_filter.mp hv).1⟩ cu hcv]
      · simp only [bothPre, Sym2.lift_mk, Bool.and_eq_true]
        exact ⟨hsu, hsv⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hlt1 : p₁.1 < p₁.2 := by
        have hm := List.mem_toFinset.mp hp₁
        unfold preHappyEdgePairs at hm
        obtain ⟨u, _, h2⟩ := List.mem_flatMap.mp hm
        obtain ⟨v, hv, hp⟩ := List.mem_map.mp h2
        cases hp
        have hflt := (List.mem_filter.mp hv).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hflt
        exact hflt.1.1.1.1
      have hlt2 : p₂.1 < p₂.2 := by
        have hm := List.mem_toFinset.mp hp₂
        unfold preHappyEdgePairs at hm
        obtain ⟨u, _, h2⟩ := List.mem_flatMap.mp hm
        obtain ⟨v, hv, hp⟩ := List.mem_map.mp h2
        cases hp
        have hflt := (List.mem_filter.mp hv).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hflt
        exact hflt.1.1.1.1
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)
      · have h1' : p₁.1 = p₂.2 := congrArg Subtype.val h1
        have h2' : p₁.2 = p₂.1 := congrArg Subtype.val h2
        omega
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨hhap, hpre⟩ := Finset.mem_filter.mp he
        obtain ⟨hadj, hcol⟩ := isHappyEdge_mk_iff.mp (mem_happyEdges.mp hhap)
        simp only [bothPre, Sym2.lift_mk, Bool.and_eq_true] at hpre
        have hne : u.1 ≠ v.1 := fun h => hadj.ne (Subtype.ext h)
        obtain ⟨cu, hcu⟩ := Option.isSome_iff_exists.mp hpre.1
        obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp hpre.2
        have hceq : cu = cv := by
          rw [← hext u cu hcu, ← hext v cv hcv, hcol]
        have hpeq : x.precolorAt u.1 = x.precolorAt v.1 := by rw [hcu, hcv, hceq]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨(u.1, v.1), List.mem_toFinset.mpr ?_, rfl⟩
          unfold preHappyEdgePairs
          refine List.mem_flatMap.mpr ⟨u.1, Graph.mem_distinctVertices.mpr u.2,
            List.mem_map.mpr ⟨v.1, List.mem_filter.mpr ⟨Graph.mem_distinctVertices.mpr v.2, ?_⟩,
              rfl⟩⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨⟨hlt, (x.graph.adjBool_eq_true_iff _ _).mpr (Graph.induced_adj.mp hadj)⟩,
            hpre.1⟩, hpre.2⟩, hpeq⟩
        · refine ⟨(v.1, u.1), List.mem_toFinset.mpr ?_, Sym2.eq_swap⟩
          unfold preHappyEdgePairs
          refine List.mem_flatMap.mpr ⟨v.1, Graph.mem_distinctVertices.mpr v.2,
            List.mem_map.mpr ⟨u.1, List.mem_filter.mpr ⟨Graph.mem_distinctVertices.mpr u.2, ?_⟩,
              rfl⟩⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨⟨hgt, (x.graph.adjBool_eq_true_iff _ _).mpr (Graph.induced_adj.mp hadj.symm)⟩,
            hpre.2⟩, hpre.1⟩, hpeq.symm⟩
  calc happyEdgeCount x.graph.induced c
      = (happyEdges x.graph.induced c).card := (card_happyEdges _ _).symm
    _ = (E1 ∪ E2).card := congrArg Finset.card hunion
    _ = E1.card + E2.card := Finset.card_union_of_disjoint hdisj
    _ = happyEdgeCount (mheReducedGraph x).induced c + preHappyEdgeCount x := by
        rw [hE1_card, hE2_card]

private theorem reduceMHEStandard_iff (x : HappyColoringInstance) :
    x ∈ MaxHappyEdges ↔ reduceMHEStandard x ∈ MaxHappyEdges := by
  classical
  unfold reduceMHEStandard
  dsimp only
  cases hvp : validPrecolors x with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact ⟨fun hx => absurd (validPrecolors_of_mem_maxHappyEdges hx) (by simp [hvp]),
      fun h => absurd h trivialNoInst_not_mem_MHE⟩
  | true =>
    have hvp' := (validPrecolors_eq_true_iff x).mp hvp
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set hS := preHappyEdgeCount x
    by_cases hle : x.target ≤ hS
    · simp only [hle, decide_true, ↓reduceIte]
      refine ⟨fun _ => trivialYesInst_mem_MHE, fun _ => ?_⟩
      by_cases hV : x.graph.vertices = []
      · refine ⟨fun v => absurd v.2 (by simp [hV]), fun v _ _ => absurd v.2 (by simp [hV]), ?_⟩
        have hS0 : hS = 0 := by
          unfold hS preHappyEdgeCount preHappyEdgePairs
          have hdv : x.graph.distinctVertices = [] := by
            cases hd : x.graph.distinctVertices with
            | nil => rfl
            | cons a t =>
              have := Graph.mem_distinctVertices.mp (by rw [hd]; exact List.mem_cons_self)
              simp [hV] at this
          simp [hdv]
        omega
      · have hL : 0 < x.numColors := hvp'.1 hV
        let c : {v // v ∈ x.graph.vertices} → Fin x.numColors := fun v =>
          if h : (x.precolorAt v.1).isSome then
            ⟨(x.precolorAt v.1).get h,
              hvp'.2 v.1 v.2 _ (Option.some_get h).symm⟩
          else ⟨0, hL⟩
        have hext : x.ExtendsPrecoloring c := by
          intro v col hpc
          have hs : (x.precolorAt v.1).isSome = true := by simp [hpc]
          simp only [c, hs, ↓reduceDIte]
          have hget : (x.precolorAt v.1).get hs = col := by
            apply Option.some.inj
            rw [Option.some_get hs, hpc]
          exact hget
        have hsplit := happyEdgeCount_split_mheReduced c hext
        exact ⟨c, hext, by omega⟩
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      set k' := x.target - hS
      set G' := mheReducedGraph x
      set V := x.graph.distinctVertices
      set Q' := V.filter fun v => !(x.precolorAt v).isSome && V.any fun u => G'.adjBool v u
      by_cases hQ : 2 * k' ≤ Q'.length
      · simp only [hQ, decide_true, ↓reduceIte]
        refine ⟨fun _ => trivialYesInst_mem_MHE, fun _ => ?_⟩
        have hQpos : 0 < Q'.length := by omega
        have hVne : x.graph.vertices ≠ [] := by
          intro hV
          have hmem : Q'.getD 0 0 ∈ Q' := by
            rw [list_getD_eq_getElem _ _ _ hQpos]; exact List.getElem_mem hQpos
          have := Graph.mem_distinctVertices.mp (List.mem_filter.mp hmem).1
          simp [hV] at this
        have hL : 0 < x.numColors := hvp'.1 hVne
        let p : {v // v ∈ x.graph.vertices} → Option (Fin x.numColors) := fun v =>
          if h : (x.precolorAt v.1).isSome then
            some ⟨(x.precolorAt v.1).get h, hvp'.2 v.1 v.2 _ (Option.some_get h).symm⟩
          else if v.1 ∈ Q' then none else some ⟨0, hL⟩
        have hp_none : ∀ v : {v // v ∈ x.graph.vertices}, p v = none ↔ v.1 ∈ Q' := by
          intro v
          by_cases hs : (x.precolorAt v.1).isSome = true
          · simp only [p, hs, ↓reduceDIte, reduceCtorEq, false_iff]
            intro hvQ
            have hb := (List.mem_filter.mp hvQ).2
            simp [hs] at hb
          · simp only [p, hs]
            by_cases hvQ : v.1 ∈ Q' <;> simp [hvQ]
        have hQcard : (Finset.univ.filter fun v => p v = none).card = Q'.length := by
          rw [← List.toFinset_card_of_nodup (x.graph.nodup_distinctVertices.filter _)]
          refine Finset.card_bij (fun v _ => v.1)
            (fun v hv => List.mem_toFinset.mpr ((hp_none v).mp (Finset.mem_filter.mp hv).2))
            (fun _ _ _ _ h => Subtype.ext h)
            (fun w hw => ⟨⟨w, Graph.mem_distinctVertices.mp
              (List.mem_filter.mp (List.mem_toFinset.mp hw)).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (hp_none _).mpr (List.mem_toFinset.mp hw)⟩, rfl⟩)
        have hdeg : ∀ v : {v // v ∈ x.graph.vertices}, p v = none →
            ∃ u : {v // v ∈ x.graph.vertices}, G'.induced.Adj v u := by
          intro v hv
          have hvQ := (hp_none v).mp hv
          have hb := (List.mem_filter.mp hvQ).2
          simp only [Bool.and_eq_true, List.any_eq_true] at hb
          obtain ⟨u, huV, hadj⟩ := hb.2
          exact ⟨⟨u, Graph.mem_distinctVertices.mp huV⟩,
            Graph.induced_adj.mpr ((G'.adjBool_eq_true_iff _ _).mp hadj)⟩
        obtain ⟨c, hext_p, hcnt_p⟩ :=
          exists_coloring_two_mul_happyEdges_ge_uncolored G'.induced hL Q'.length p hQcard hdeg
        have hext : x.ExtendsPrecoloring c := by
          intro v col hpc
          have hs : (x.precolorAt v.1).isSome = true := by simp [hpc]
          have hget : (x.precolorAt v.1).get hs = col := by
            apply Option.some.inj
            rw [Option.some_get hs, hpc]
          have hpv : p v = some ⟨col, hvp'.2 v.1 v.2 col hpc⟩ := by
            simp only [p, hs, ↓reduceDIte]
            exact congrArg some (Fin.ext hget)
          exact congrArg Fin.val (hext_p v _ hpv)
        have hcntG' : Q'.length ≤ 2 * happyEdgeCount G'.induced c := by
          refine hcnt_p.trans (Nat.mul_le_mul_left 2 ?_)
          rw [← card_happyEdges]
          exact Finset.card_le_card (uncolHappyEdges_subset _ _ _)
        have hsplit : happyEdgeCount x.graph.induced c = happyEdgeCount G'.induced c + hS :=
          happyEdgeCount_split_mheReduced c hext
        dsimp only [k'] at hQ
        exact ⟨c, hext, by omega⟩
      · simp only [hQ, decide_false, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro ⟨c, hext, hcnt⟩
          have hsplit : happyEdgeCount x.graph.induced c = happyEdgeCount G'.induced c + hS :=
            happyEdgeCount_split_mheReduced c hext
          refine ⟨c, hext, ?_⟩
          change k' ≤ happyEdgeCount G'.induced c
          dsimp only [k']
          omega
        · rintro ⟨c, hext, hcnt⟩
          have hext' : x.ExtendsPrecoloring c := hext
          have hsplit : happyEdgeCount x.graph.induced c = happyEdgeCount G'.induced c + hS :=
            happyEdgeCount_split_mheReduced (x := x) c hext'
          change k' ≤ happyEdgeCount G'.induced c at hcnt
          dsimp only [k'] at hcnt
          exact ⟨c, hext', by omega⟩

private theorem reduceMHEStandard_vcNum (x : HappyColoringInstance) :
    (reduceMHEStandard x).graph.vertexCoverNum ≤ 2 * x.target := by
  unfold reduceMHEStandard
  dsimp only
  split_ifs with h1 h2 h3
  · rw [trivialNoInst_vcNum]; exact Nat.zero_le _
  · rw [trivialYesInst_vcNum]; exact Nat.zero_le _
  · rw [trivialYesInst_vcNum]; exact Nat.zero_le _
  · set hS := preHappyEdgeCount x
    set k' := x.target - hS
    set G' := mheReducedGraph x
    set V := x.graph.distinctVertices
    set Q' := V.filter fun v => !(x.precolorAt v).isSome && V.any fun u => G'.adjBool v u
    have hQlt : Q'.length < 2 * k' := by
      simp only [decide_eq_true_eq] at h3; omega
    have hvc : G'.vertexCoverNum ≤ Q'.length := by
      refine vertexCoverNum_le_of_list_cover
        (fun v hv => Graph.mem_distinctVertices.mp (List.mem_filter.mp hv).1) ?_
      intro u hu v hv hadj
      have hadj' := Graph.toSimpleGraph_adj.mp hadj
      have hnotBoth : !((x.precolorAt u).isSome && (x.precolorAt v).isSome) = true := by
        rcases hadj'.2 with h | h
        · change (u, v) ∈ x.graph.edges.filter _ at h
          exact (List.mem_filter.mp h).2
        · change (v, u) ∈ x.graph.edges.filter _ at h
          simpa [Bool.and_comm] using (List.mem_filter.mp h).2
      simp only [Bool.not_eq_true'] at hnotBoth
      rcases Bool.and_eq_false_iff.mp hnotBoth with hu0 | hv0
      · left
        refine List.mem_filter.mpr ⟨Graph.mem_distinctVertices.mpr hu, ?_⟩
        simp only [hu0, Bool.not_false, Bool.true_and, List.any_eq_true]
        exact ⟨v, Graph.mem_distinctVertices.mpr hv, (G'.adjBool_eq_true_iff u v).mpr hadj⟩
      · right
        refine List.mem_filter.mpr ⟨Graph.mem_distinctVertices.mpr hv, ?_⟩
        simp only [hv0, Bool.not_false, Bool.true_and, List.any_eq_true]
        exact ⟨u, Graph.mem_distinctVertices.mpr hu, (G'.adjBool_eq_true_iff v u).mpr hadj.symm⟩
    exact hvc.trans (by omega)

private theorem computableInPolyTime_preHappyEdgeCount :
    ComputableInPolyTime preHappyEdgeCount encHappyColoringInstance encNat := by
  unfold preHappyEdgeCount preHappyEdgePairs
  have hV : ComputableInPolyTime (fun x : HappyColoringInstance => x.graph.distinctVertices)
      encHappyColoringInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp computableInPolyTime_graph
  have hpairs : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        x.graph.distinctVertices.flatMap fun u =>
          (x.graph.distinctVertices.filter fun v =>
            decide (u < v) && x.graph.adjBool u v &&
            (x.precolorAt u).isSome && (x.precolorAt v).isSome &&
            decide (x.precolorAt u = x.precolorAt v)).map fun v => (u, v))
      encHappyColoringInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hV ?_
    let encQ := encPair encHappyColoringInstance encNat
    have hx : ComputableInPolyTime (fun q : HappyColoringInstance × ℕ => q.1)
        encQ encHappyColoringInstance := ComputableInPolyTime.fst _ _
    have hu : ComputableInPolyTime (fun q : HappyColoringInstance × ℕ => q.2)
        encQ encNat := ComputableInPolyTime.snd _ _
    have hfilt : ComputableInPolyTime
        (fun q : HappyColoringInstance × ℕ =>
          q.1.graph.distinctVertices.filter fun v =>
            decide (q.2 < v) && q.1.graph.adjBool q.2 v &&
            (q.1.precolorAt q.2).isSome && (q.1.precolorAt v).isSome &&
            decide (q.1.precolorAt q.2 = q.1.precolorAt v))
        encQ (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput (hV.comp hx) ?_
      have hq := ComputableInPolyTime.fst encQ encNat
      have hv := ComputableInPolyTime.snd encQ encNat
      have hx' := hx.comp hq
      have hu' := hu.comp hq
      have hlt := ComputableInPolyTime.binary_lt.comp (hu'.prod hv)
      have hadj := Graph.computableInPolyTime_adjBool_comp
        (computableInPolyTime_graph.comp hx') hu' hv
      have hpu := computableInPolyTime_precolorAt.comp (hx'.prod hu')
      have hpv := computableInPolyTime_precolorAt.comp (hx'.prod hv)
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_and' hlt hadj)
            (ComputableInPolyTime.optionIsSome (encB := encNat) hpu))
          (ComputableInPolyTime.optionIsSome (encB := encNat) hpv))
        (ComputableInPolyTime.decide_eq' hpu hpv)
    exact ComputableInPolyTime.mapWithInput hfilt
      ((hu.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  exact (ComputableInPolyTime.length_list_binary (encPair encNat encNat)).comp hpairs

private theorem computableInPolyTime_mheReducedGraph :
    ComputableInPolyTime mheReducedGraph encHappyColoringInstance encGraph := by
  unfold mheReducedGraph
  have hverts : ComputableInPolyTime (fun x : HappyColoringInstance => x.graph.vertices)
      encHappyColoringInstance (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp
      (computableInPolyTime_graph.of_enc_eq fun _ => rfl)
  have hedges0 : ComputableInPolyTime (fun x : HappyColoringInstance => x.graph.edges)
      encHappyColoringInstance (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.snd _ _).comp
      (computableInPolyTime_graph.of_enc_eq fun _ => rfl)
  have hedges : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        x.graph.edges.filter fun e => !((x.precolorAt e.1).isSome && (x.precolorAt e.2).isSome))
      encHappyColoringInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput hedges0 ?_
    have hx := ComputableInPolyTime.fst encHappyColoringInstance (encPair encNat encNat)
    have he := ComputableInPolyTime.snd encHappyColoringInstance (encPair encNat encNat)
    have hp1 := computableInPolyTime_precolorAt.comp
      (hx.prod ((ComputableInPolyTime.fst encNat encNat).comp he))
    have hp2 := computableInPolyTime_precolorAt.comp
      (hx.prod ((ComputableInPolyTime.snd encNat encNat).comp he))
    exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.optionIsSome (encB := encNat) hp1)
      (ComputableInPolyTime.optionIsSome (encB := encNat) hp2))
  exact (hverts.prod hedges).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_reduceMHEStandard :
    ComputableInPolyTime reduceMHEStandard encHappyColoringInstance encHappyColoringInstance := by
  unfold reduceMHEStandard
  have hvp := computableInPolyTime_validPrecolors
  have hhS := computableInPolyTime_preHappyEdgeCount
  have hle := ComputableInPolyTime.binary_le.comp (computableInPolyTime_target.prod hhS)
  have hk' := ComputableInPolyTime.binary_sub' computableInPolyTime_target hhS
  have hG' := computableInPolyTime_mheReducedGraph
  have hV : ComputableInPolyTime (fun x : HappyColoringInstance => x.graph.distinctVertices)
      encHappyColoringInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp computableInPolyTime_graph
  have hQ' : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        x.graph.distinctVertices.filter fun v =>
          !(x.precolorAt v).isSome &&
            x.graph.distinctVertices.any fun u => (mheReducedGraph x).adjBool v u)
      encHappyColoringInstance (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hV ?_
    let encQ := encPair encHappyColoringInstance encNat
    have hx := ComputableInPolyTime.fst encHappyColoringInstance encNat
    have hv := ComputableInPolyTime.snd encHappyColoringInstance encNat
    have hpv := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.optionIsSome (encB := encNat)
        (computableInPolyTime_precolorAt.comp (hx.prod hv)))
    have hany : ComputableInPolyTime
        (fun q : HappyColoringInstance × ℕ =>
          q.1.graph.distinctVertices.any fun u => (mheReducedGraph q.1).adjBool q.2 u)
        encQ encBool := by
      refine ComputableInPolyTime.anyWithInput (hV.comp hx) ?_
      have hq := ComputableInPolyTime.fst encQ encNat
      have hu := ComputableInPolyTime.snd encQ encNat
      exact Graph.computableInPolyTime_adjBool_comp (hG'.comp (hx.comp hq)) (hv.comp hq) hu
    exact ComputableInPolyTime.bool_and' hpv hany
  have h2k := ComputableInPolyTime.binary_le.comp
    ((ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hk').prod
      ((ComputableInPolyTime.length_list_binary encNat).comp hQ'))
  have hred := computableInPolyTime_mkHappy hG' computableInPolyTime_numColors
    computableInPolyTime_precolor hk'
  exact ComputableInPolyTime.ite (ComputableInPolyTime.bool_not.comp hvp)
    (ComputableInPolyTime.const trivialNoInst)
    (ComputableInPolyTime.ite hle (ComputableInPolyTime.const trivialYesInst)
      (ComputableInPolyTime.ite h2k (ComputableInPolyTime.const trivialYesInst) hred))

/-- **Lemma 2 (Misra–Reddy `arXiv:1708.03853`, Section 3.3)**:
`MaxHappyEdges` is fixed-parameter tractable when parameterized by the standard parameter `k`
(`x.target`, the desired number of happy edges). -/
theorem maxHappyEdges_mem_FPT_target :
    MaxHappyEdges ∈ FPT encHappyColoringInstance fun x => x.target :=
  (FPTReducible.of_computableInPolyTime computableInPolyTime_reduceMHEStandard
    (h := fun k => 2 * k) reduceMHEStandard_vcNum reduceMHEStandard_iff).mem_FPT
    maxHappyEdges_mem_FPT_vertexCover

end

end Papers.arxiv_1708_03853
