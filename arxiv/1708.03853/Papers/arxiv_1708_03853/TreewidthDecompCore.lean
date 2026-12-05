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
public import Papers.arxiv_1708_03853.Defs
public import Papers.arxiv_1708_03853.FPTFramework
public import Papers.arxiv_1708_03853.TreewidthSepCore
public import Papers.arxiv_1708_03853.VertexCoverMHVHelpers

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Papers.arxiv_1708_03853.TreewidthSep

/-!
# Flat Tree Decomposition Approximation: Definitions and Polynomial-Time Bound

Defines the Robertson–Seymour 4-approximation flat rooted tree decomposition builder
`buildTreeDecomp` (using the unit-capacity separator oracle `findVertexSep`), the flat rooted
tree decomposition validity predicate `FlatTDValid`, and proves that `buildTreeDecomp` runs in
polynomial time when both the target width `w` and the separator mask budget `B` are encoded in
unary (`computableInPolyTime_buildTreeDecomp`).

## Main definitions

* `Papers.«arxiv-1708.03853».connComps`: connected components of an induced subgraph `G[W]`.
* `Papers.«arxiv-1708.03853».findBalancedSep`: bitmask search for a balanced `≤ w + 1` separator.
* `Papers.«arxiv-1708.03853».buildTreeDecomp`: flat rooted tree decomposition builder of bag size
  at most `4 * (w + 1) + 3`.
* `Papers.«arxiv-1708.03853».FlatTDValid`: rooted separation and running-intersection validity
  predicate consumed by bottom-up dynamic programming.

## Main results

* `Papers.«arxiv-1708.03853».connComps_spec`: partition, connectedness, and closure properties of
  `connComps`.
* `Papers.«arxiv-1708.03853».computableInPolyTime_buildTreeDecomp`: polynomial-time computability
  of `buildTreeDecomp` with unary `w` and `B`.
-/

namespace Papers.arxiv_1708_03853

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### 1. Connected components on an induced vertex list -/

/-- Single peeling step extracting the BFS connected component of the first remaining vertex. -/
@[expose]
def compStep (G : Graph) (st : List ℕ × List (List ℕ)) : List ℕ × List (List ℕ) :=
  match st.1 with
  | [] => ([], st.2)
  | v :: _ =>
    let comp := bfsReachable (Graph.mk st.1 G.edges) [v]
    (st.1.filter fun u => !(comp.any fun c => decide (c = u)), st.2 ++ [comp])

/-- Connected components of the induced subgraph `G[W]`, computed by iterated BFS peeling. -/
@[expose]
def connComps (G : Graph) (W : List ℕ) : List (List ℕ) :=
  ((compStep G)^[W.length] (W, [])).2

private theorem compStep_inv (G : Graph) (W : List ℕ) (hW : W.Nodup) :
    ∀ t,
      let st := (compStep G)^[t] (W, [])
      st.1.Nodup ∧
      (∀ u ∈ st.1, u ∈ W) ∧
      (∀ C ∈ st.2, C ≠ [] ∧ C.Nodup ∧ (∀ u ∈ C, u ∈ W) ∧
        (∀ u ∈ C, u ∉ st.1) ∧
        (∀ u ∈ C, ∀ v ∈ W, G.toSimpleGraph.Adj u v → v ∈ C) ∧
        (∀ u ∈ C, ∀ v ∈ C, ∃ p : G.toSimpleGraph.Walk u v, ∀ z ∈ p.support, z ∈ C)) ∧
      (∀ w ∈ W, w ∈ st.1 ∨ ∃ C ∈ st.2, w ∈ C) ∧
      (∀ i j, (hi : i < st.2.length) → (hj : j < st.2.length) → i ≠ j →
        ∀ u ∈ st.2[i], u ∉ st.2[j]) ∧
      (st.1.length + (st.2.map List.length).sum = W.length) ∧
      (st.1.length ≤ W.length - t) := by
  intro t
  induction t with
  | zero =>
    refine ⟨hW, fun _ h => h, fun _ h => absurd h List.not_mem_nil,
      fun _ h => Or.inl h, fun _ _ hi => absurd hi (Nat.not_lt_zero _),
      by simp, by simp⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    set st := (compStep G)^[t] (W, [])
    obtain ⟨hrem_nd, hrem_sub, hC_all, hcov, hdisj, hsum, hlen_rem⟩ := ih
    unfold compStep
    cases hrem : st.1 with
    | nil =>
      rw [hrem] at hrem_nd hrem_sub hC_all hcov hsum hlen_rem
      refine ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil, hC_all, hcov, hdisj, hsum,
        by simp⟩
    | cons v rest =>
      dsimp only
      set H : Graph := Graph.mk (v :: rest) G.edges
      set comp := bfsReachable H [v]
      have hv_rem : v ∈ v :: rest := List.mem_cons_self
      have hcomp_nd : comp.Nodup := nodup_bfsReachable H [v]
      have hcomp_sub_rem : ∀ u ∈ comp, u ∈ v :: rest := fun u hu =>
        ((mem_bfsReachable_iff (G := H)).mp hu).1
      have hcomp_sub_W : ∀ u ∈ comp, u ∈ W := fun u hu =>
        hrem_sub u (hrem ▸ hcomp_sub_rem u hu)
      have hv_comp : v ∈ comp :=
        (mem_bfsReachable_iff (G := H)).mpr
          ⟨hv_rem, ⟨v, hv_rem⟩, List.mem_cons_self, SimpleGraph.Reachable.refl _⟩
      have hcomp_ne : comp ≠ [] := List.ne_nil_of_mem hv_comp
      have hcomp_closed : ∀ u ∈ comp, ∀ w ∈ W, G.toSimpleGraph.Adj u w → w ∈ comp := by
        intro u hu w hw hadj
        have hw_rem : w ∈ v :: rest := by
          rcases hcov w hw with h1 | ⟨C, hC, hwC⟩
          · exact hrem ▸ h1
          · exfalso
            have huC := (hC_all C hC).2.2.2.2.1 w hwC u (hcomp_sub_W u hu) hadj.symm
            exact (hC_all C hC).2.2.2.1 u huC (hrem ▸ hcomp_sub_rem u hu)
        obtain ⟨huH, s, hs, hreach⟩ := (mem_bfsReachable_iff (G := H)).mp hu
        refine (mem_bfsReachable_iff (G := H)).mpr ⟨hw_rem, s, hs, hreach.trans ?_⟩
        exact SimpleGraph.Adj.reachable ((Graph.induced_adj (G := H)).mpr hadj)
      have hcomp_conn : ∀ u ∈ comp, ∀ w ∈ comp,
          ∃ p : G.toSimpleGraph.Walk u w, ∀ z ∈ p.support, z ∈ comp := by
        intro u hu w hw
        obtain ⟨huH, s₁, hs₁, hr₁⟩ := (mem_bfsReachable_iff (G := H)).mp hu
        obtain ⟨hwH, s₂, hs₂, hr₂⟩ := (mem_bfsReachable_iff (G := H)).mp hw
        simp only [List.mem_singleton] at hs₁ hs₂
        have hs_eq : s₁ = s₂ := Subtype.ext (hs₁.trans hs₂.symm)
        subst hs_eq
        obtain ⟨q⟩ := hr₁.symm.trans hr₂
        have hlift : ∀ {a b : {z // z ∈ H.vertices}} (r : H.induced.Walk a b),
            (∀ x ∈ r.support, x.1 ∈ comp) →
            ∃ p : G.toSimpleGraph.Walk a.1 b.1, ∀ z ∈ p.support, z ∈ comp := by
          intro a b r
          induction r with
          | nil =>
            intro hr
            exact ⟨SimpleGraph.Walk.nil, fun z hz => by
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
              exact hz ▸ hr _ (SimpleGraph.Walk.start_mem_support _)⟩
          | @cons a b c hab rest' ihr =>
            intro hr
            obtain ⟨p', hp'⟩ := ihr (fun x hx => hr x (List.mem_cons_of_mem _ hx))
            refine ⟨SimpleGraph.Walk.cons ((Graph.induced_adj (G := H)).mp hab) p', fun z hz => ?_⟩
            rcases List.mem_cons.mp hz with rfl | hzp
            · exact hr a (SimpleGraph.Walk.start_mem_support _)
            · exact hp' z hzp
        refine hlift q fun x hx => ?_
        refine (mem_bfsReachable_iff (G := H)).mpr
          ⟨x.2, s₁, List.mem_singleton.mpr hs₁, hr₁.trans ⟨q.takeUntil x hx⟩⟩
      set rem' := (v :: rest).filter fun u => !(comp.any fun c => decide (c = u))
      have hrem'_iff : ∀ u, u ∈ rem' ↔ u ∈ v :: rest ∧ u ∉ comp := by
        intro u
        simp only [rem', List.mem_filter, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hu => h2 u hu rfl⟩,
          fun ⟨h1, h2⟩ => ⟨h1, fun c hc hcu => h2 (hcu ▸ hc)⟩⟩
      have hrem_nd' : (v :: rest).Nodup := hrem ▸ hrem_nd
      have hsum_step : rem'.length + comp.length = (v :: rest).length := by
        rw [← List.toFinset_card_of_nodup (hrem_nd'.filter _),
          ← List.toFinset_card_of_nodup hcomp_nd, ← List.toFinset_card_of_nodup hrem_nd',
          ← Finset.card_union_of_disjoint]
        · congr 1; ext u
          simp only [Finset.mem_union, List.mem_toFinset]
          change u ∈ rem' ∨ u ∈ comp ↔ u ∈ v :: rest
          rw [hrem'_iff]
          exact ⟨fun h => h.elim And.left (hcomp_sub_rem u), fun h => by
            by_cases hc : u ∈ comp
            · exact Or.inr hc
            · exact Or.inl ⟨h, hc⟩⟩
        · rw [Finset.disjoint_left]
          intro u h1 h2
          have h1' : u ∈ rem' := List.mem_toFinset.mp h1
          exact ((hrem'_iff u).mp h1').2 (List.mem_toFinset.mp h2)
      have hcomp_pos : 1 ≤ comp.length := List.length_pos_of_mem hv_comp
      refine ⟨hrem_nd'.filter _, fun u hu => hrem_sub u (hrem ▸ (hrem'_iff u).mp hu).1,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro C hC
        rcases List.mem_append.mp hC with hCold | hCnew
        · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hC_all C hCold
          exact ⟨h1, h2, h3, fun u hu hu' => h4 u hu (hrem ▸ (hrem'_iff u).mp hu').1, h5, h6⟩
        · simp only [List.mem_singleton] at hCnew; subst hCnew
          exact ⟨hcomp_ne, hcomp_nd, hcomp_sub_W, fun u hu hu' => ((hrem'_iff u).mp hu').2 hu,
            hcomp_closed, hcomp_conn⟩
      · intro w hw
        rcases hcov w hw with h1 | ⟨C, hC, hwC⟩
        · rw [hrem] at h1
          by_cases hc : w ∈ comp
          · exact Or.inr ⟨comp, List.mem_append.mpr (Or.inr List.mem_cons_self), hc⟩
          · exact Or.inl ((hrem'_iff w).mpr ⟨h1, hc⟩)
        · exact Or.inr ⟨C, List.mem_append.mpr (Or.inl hC), hwC⟩
      · intro i j hi hj hne u hu hu'
        simp only [List.length_append, List.length_singleton] at hi hj
        by_cases hi' : i < st.2.length <;> by_cases hj' : j < st.2.length
        · rw [List.getElem_append_left hi'] at hu
          rw [List.getElem_append_left hj'] at hu'
          exact hdisj i j hi' hj' hne u hu hu'
        · have hjeq : j = st.2.length := by omega
          subst hjeq
          rw [List.getElem_append_left hi'] at hu
          rw [List.getElem_append_right le_rfl] at hu'
          simp only [Nat.sub_self, List.getElem_singleton] at hu'
          exact (hC_all _ (List.getElem_mem hi')).2.2.2.1 u hu (hrem ▸ hcomp_sub_rem u hu')
        · have hieq : i = st.2.length := by omega
          subst hieq
          rw [List.getElem_append_right le_rfl] at hu
          simp only [Nat.sub_self, List.getElem_singleton] at hu
          rw [List.getElem_append_left hj'] at hu'
          exact (hC_all _ (List.getElem_mem hj')).2.2.2.1 u hu' (hrem ▸ hcomp_sub_rem u hu)
        · omega
      · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        rw [hrem] at hsum
        omega
      · rw [hrem] at hlen_rem
        omega

/-- Full specification of `connComps G W` for any deduplicated vertex list `W`. -/
theorem connComps_spec (G : Graph) (W : List ℕ) (hW : W.Nodup) :
    let comps := connComps G W
    (∀ C ∈ comps, C ≠ [] ∧ C.Nodup ∧ (∀ u ∈ C, u ∈ W) ∧
      (∀ u ∈ C, ∀ v ∈ W, G.toSimpleGraph.Adj u v → v ∈ C) ∧
      (∀ u ∈ C, ∀ v ∈ C, ∃ p : G.toSimpleGraph.Walk u v, ∀ z ∈ p.support, z ∈ C)) ∧
    (∀ w ∈ W, ∃ C ∈ comps, w ∈ C) ∧
    (∀ i j, (hi : i < comps.length) → (hj : j < comps.length) → i ≠ j →
      ∀ u ∈ comps[i], u ∉ comps[j]) ∧
    (comps.map List.length).sum = W.length ∧
    comps.length ≤ W.length := by
  have hinv := compStep_inv G W hW W.length
  obtain ⟨_, _, hC_all, hcov, hdisj, hsum, hrem0⟩ := hinv
  have hrem_nil : ((compStep G)^[W.length] (W, [])).1 = [] :=
    List.eq_nil_of_length_eq_zero (by omega)
  have hsum' : ((connComps G W).map List.length).sum = W.length := by
    unfold connComps
    rw [hrem_nil, List.length_nil, zero_add] at hsum
    exact hsum
  have hlen_le : (connComps G W).length ≤ W.length := by
    rw [← hsum']
    have hge1 : ∀ l ∈ (connComps G W).map List.length, 1 ≤ l := by
      intro l hl
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hl
      exact List.length_pos_iff.mpr (hC_all C hC).1
    have hsum_ge : ∀ L : List ℕ, (∀ x ∈ L, 1 ≤ x) → L.length ≤ L.sum := by
      intro L
      induction L with
      | nil => intro _; exact Nat.zero_le _
      | cons a as ih =>
        intro h
        simp only [List.length_cons, List.sum_cons]
        have h1 := h a List.mem_cons_self
        have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
        omega
    have := hsum_ge _ hge1
    simpa only [List.length_map] using this
  refine ⟨fun C hC => ?_, fun w hw => ?_, hdisj, hsum', hlen_le⟩
  · obtain ⟨h1, h2, h3, _, h5, h6⟩ := hC_all C hC
    exact ⟨h1, h2, h3, h5, h6⟩
  · rcases hcov w hw with h1 | h2
    · rw [hrem_nil] at h1; cases h1
    · exact h2

private theorem computableInPolyTime_connComps :
    ComputableInPolyTime (fun p : Graph × List ℕ => connComps p.1 p.2)
      (encPair encGraph (encList encNat)) (encList (encList encNat)) := by
  unfold connComps
  let encP := encPair encGraph (encList encNat)
  let encS := encPair (encList encNat) (encList (encList encNat))
  have hG := ComputableInPolyTime.fst encGraph (encList encNat)
  have hW := ComputableInPolyTime.snd encGraph (encList encNat)
  have hsteps : ComputableInPolyTime (fun p : Graph × List ℕ => p.2.length) encP encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hW
  have hnil : ComputableInPolyTime (fun _ : Graph × List ℕ => ([] : List (List ℕ)))
      encP (encList (encList encNat)) := ComputableInPolyTime.const []
  have hinit : ComputableInPolyTime (fun p : Graph × List ℕ => (p.2, ([] : List (List ℕ))))
      encP encS := hW.prod hnil
  have hstep : ComputableInPolyTime
      (fun q : Graph × (List ℕ × List (List ℕ)) => compStep q.1 q.2)
      (encPair encGraph encS) encS := by
    unfold compStep
    let encQ := encPair encGraph encS
    have hGq := ComputableInPolyTime.fst encGraph encS
    have hst := ComputableInPolyTime.snd encGraph encS
    have hrem := (ComputableInPolyTime.fst (encList encNat) (encList (encList encNat))).comp hst
    have hacc := (ComputableInPolyTime.snd (encList encNat) (encList (encList encNat))).comp hst
    have hemp := (ComputableInPolyTime.listIsEmpty' encNat).comp hrem
    have hv := (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) (0 : ℕ)).comp
      hrem
    have hH : ComputableInPolyTime
        (fun q : Graph × (List ℕ × List (List ℕ)) => Graph.mk q.2.1 q.1.edges)
        encQ encGraph :=
      encGraph_mk_polyTime hrem (encGraph_edges_polyTime hGq)
    have hseed : ComputableInPolyTime
        (fun q : Graph × (List ℕ × List (List ℕ)) => [q.2.1.headD 0])
        encQ (encList encNat) :=
      (ComputableInPolyTime.cons encNat).comp
        (hv.prod (ComputableInPolyTime.const (b := ([] : List ℕ))))
    have hcomp : ComputableInPolyTime
        (fun q : Graph × (List ℕ × List (List ℕ)) =>
          bfsReachable (Graph.mk q.2.1 q.1.edges) [q.2.1.headD 0])
        encQ (encList encNat) :=
      computableInPolyTime_bfsReachable.comp (hH.prod hseed)
    have hrem' : ComputableInPolyTime
        (fun q : Graph × (List ℕ × List (List ℕ)) =>
          q.2.1.filter fun u =>
            !((bfsReachable (Graph.mk q.2.1 q.1.edges) [q.2.1.headD 0]).any
              fun c => decide (c = u)))
        encQ (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hrem ?_
      have hq := ComputableInPolyTime.fst encQ encNat
      have hu := ComputableInPolyTime.snd encQ encNat
      refine ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.anyWithInput (hcomp.comp hq) ?_)
      exact ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.snd (encPair encQ encNat) encNat)
        (hu.comp (ComputableInPolyTime.fst (encPair encQ encNat) encNat))
    have hacc' : ComputableInPolyTime
        (fun q : Graph × (List ℕ × List (List ℕ)) =>
          q.2.2 ++ [bfsReachable (Graph.mk q.2.1 q.1.edges) [q.2.1.headD 0]])
        encQ (encList (encList encNat)) :=
      (ComputableInPolyTime.listAppend (encList encNat)).comp
        (hacc.prod ((ComputableInPolyTime.cons (encList encNat)).comp
          (hcomp.prod (ComputableInPolyTime.const (b := ([] : List (List ℕ)))))))
    have hnilNat : ComputableInPolyTime
        (fun _ : Graph × (List ℕ × List (List ℕ)) => ([] : List ℕ))
        encQ (encList encNat) := ComputableInPolyTime.const []
    exact (ComputableInPolyTime.ite hemp (hnilNat.prod hacc) (hrem'.prod hacc')).of_enc_eq
      fun q => by
        rcases q with ⟨G, rem, acc⟩
        dsimp only [Function.comp_apply]
        congr 1
        cases rem <;> rfl
  -- Size bound at every iteration `i ≤ p.2.length`:
  -- `rem` is a sublist of `p.2`, `acc.length ≤ i ≤ p.2.length`, and every `C ∈ acc` has
  -- `C.Nodup` and `∀ c ∈ C, c ∈ p.2` (so `C.length ≤ p.2.length` and `(encNat c).length ≤ L`).
  have hst_inv : ∀ p : Graph × List ℕ, ∀ i,
      let st := (compStep p.1)^[i] (p.2, [])
      st.1.Sublist p.2 ∧
      st.2.length ≤ i ∧
      ∀ C ∈ st.2, C.length ≤ p.2.length ∧ ∀ c ∈ C, (encNat c).length ≤ (encP p).length := by
    intro p i
    induction i with
    | zero => exact ⟨List.Sublist.refl _, Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩
    | succ i ihi =>
      dsimp only
      rw [Function.iterate_succ_apply']
      set st := (compStep p.1)^[i] (p.2, [])
      obtain ⟨hsub, hlen, hall⟩ := ihi
      unfold compStep
      cases hrem : st.1 with
      | nil =>
        rw [hrem] at hsub
        exact ⟨hsub, Nat.le_succ_of_le hlen, hall⟩
      | cons v rest =>
        dsimp only
        rw [hrem] at hsub
        refine ⟨List.filter_sublist.trans hsub,
          by simp only [List.length_append, List.length_singleton]; omega, fun C hC => ?_⟩
        rcases List.mem_append.mp hC with hCold | hCnew
        · exact hall C hCold
        · simp only [List.mem_singleton] at hCnew; subst hCnew
          set H : Graph := Graph.mk (v :: rest) p.1.edges
          have hsub_W : ∀ c ∈ bfsReachable H [v], c ∈ p.2 := fun c hc =>
            hsub.subset ((mem_bfsReachable_iff (G := H)).mp hc).1
          have hC_len : (bfsReachable H [v]).length ≤ p.2.length := by
            rw [← List.toFinset_card_of_nodup (nodup_bfsReachable H [v])]
            exact (Finset.card_le_card fun c hc =>
              List.mem_toFinset.mpr (hsub_W c (List.mem_toFinset.mp hc))).trans
              (List.toFinset_card_le p.2)
          refine ⟨hC_len, fun c hc => ?_⟩
          have h1 : (encNat c).length ≤ (encList encNat p.2).length :=
            (List.single_le_sum (fun _ _ => Nat.zero_le _) _
              (List.mem_map.mpr ⟨c, hsub_W c hc, rfl⟩)).trans
              (sum_length_le_length_encList (enc := encNat) p.2)
          have h2 : (encList encNat p.2).length ≤ (encP p).length := by
            simp only [encP, length_encPair]; omega
          omega
  have hW_len : ∀ p : Graph × List ℕ, p.2.length ≤ (encP p).length := fun p => by
    have h1 := length_le_length_encList encNat p.2
    have h2 : (encList encNat p.2).length ≤ (encP p).length := by
      simp only [encP, length_encPair]; omega
    omega
  have hbound : PolyBounded (fun p : Graph × List ℕ => (encP p).length)
      (fun p => 2 * (encP p).length + 1 +
        (encP p).length * (2 * ((encP p).length * (2 * (encP p).length + 1)) + 1)) := by
    refine PolyBounded.of_forall_le 12 3 fun p => ?_
    set L := (encP p).length
    have h1 : L * (2 * (L * (2 * L + 1)) + 1) ≤ 8 * (L + 1) ^ 3 := by
      have : (L + 1) ^ 3 = L * L * L + 3 * L * L + 3 * L + 1 := by ring
      nlinarith
    have h2 : 2 * L + 1 ≤ 4 * (L + 1) ^ 3 := by
      have : (L + 1) ^ 3 = L * L * L + 3 * L * L + 3 * L + 1 := by ring
      nlinarith
    omega
  have hiter := ComputableInPolyTime.iterateWith (step := compStep) hG hsteps hinit hstep hbound
    fun p i hi => by
      obtain ⟨hsub, hlen, hall⟩ := hst_inv p i
      have hWL := hW_len p
      rw [length_encPair]
      have h1 : (encList encNat ((compStep p.1)^[i] (p.2, [])).1).length ≤ (encP p).length := by
        have hs := length_encList_sublist encNat hsub
        have h2 : (encList encNat p.2).length ≤ (encP p).length := by
          simp only [encP, length_encPair]; omega
        omega
      have h2 : (encList (encList encNat) ((compStep p.1)^[i] (p.2, [])).2).length ≤
          (encP p).length * (2 * ((encP p).length * (2 * (encP p).length + 1)) + 1) := by
        refine (length_encList_le (encList encNat) _
          (b := (encP p).length * (2 * (encP p).length + 1)) ?_).trans
          (Nat.mul_le_mul_right _ (hlen.trans (hi.trans hWL)))
        intro C hC
        obtain ⟨hClen, hCval⟩ := hall C hC
        exact (length_encList_le encNat C (b := (encP p).length) hCval).trans
          (Nat.mul_le_mul_right _ (hClen.trans hWL))
      omega
  exact (ComputableInPolyTime.snd (encList encNat) (encList (encList encNat))).comp hiter

/-! ### 2. Balanced separator search over bitmasks -/

/-- Vertices of `S` whose bit index in `mask` equals `side`. -/
@[expose]
def maskSide (S : List ℕ) (mask : ℕ) (side : Bool) : List ℕ :=
  (S.zipIdx.filter fun p => decide (bitAt mask p.2 = side)).map Prod.fst

theorem maskSide_eq_map_filter (S : List ℕ) (mask : ℕ) (side : Bool) :
    maskSide S mask side =
      (S.zipIdx.filter fun p => decide (bitAt mask p.2 = side)).map Prod.fst :=
  rfl

/-- Search bitmasks `mask < B` for a balanced partition `(A, B_set)` of `S` with
`k + 1 ≤ A.length ≤ 2 * k + 2` that admits a `≤ k` vertex separator in `G[S ++ W]`. -/
@[expose]
def findBalancedSep (G : Graph) (S W : List ℕ) (k B : ℕ) : Option (List ℕ) :=
  let goodMask := (List.range B).find? fun mask =>
    let A := maskSide S mask true
    let Bset := maskSide S mask false
    decide (k + 1 ≤ A.length) && decide (A.length ≤ 2 * k + 2) &&
      (findVertexSep G (S ++ W) A Bset k).isSome
  match goodMask with
  | none => none
  | some mask =>
    findVertexSep G (S ++ W) (maskSide S mask true) (maskSide S mask false) k

theorem findBalancedSep_eq_match (G : Graph) (S W : List ℕ) (k B : ℕ) :
    findBalancedSep G S W k B =
      match (List.range B).find? (fun mask =>
          decide (k + 1 ≤ (maskSide S mask true).length) &&
          decide ((maskSide S mask true).length ≤ 2 * k + 2) &&
          (findVertexSep G (S ++ W) (maskSide S mask true) (maskSide S mask false) k).isSome) with
      | none => none
      | some mask =>
        findVertexSep G (S ++ W) (maskSide S mask true) (maskSide S mask false) k :=
  rfl

private theorem computableInPolyTime_maskSide (side : Bool) :
    ComputableInPolyTime (fun p : List ℕ × ℕ => maskSide p.1 p.2 side)
      (encPair (encList encNat) encNat) (encList encNat) := by
  unfold maskSide
  let encP := encPair (encList encNat) encNat
  have hS := ComputableInPolyTime.fst (encList encNat) encNat
  have hm := ComputableInPolyTime.snd (encList encNat) encNat
  have hzip := (ComputableInPolyTime.zipIdx encNat).comp hS
  have hfilt : ComputableInPolyTime
      (fun p : List ℕ × ℕ => p.1.zipIdx.filter fun q => decide (bitAt p.2 q.2 = side))
      encP (encList (encPair encNat encUnary)) := by
    refine ComputableInPolyTime.filterWithInput hzip ?_
    have hp := ComputableInPolyTime.fst encP (encPair encNat encUnary)
    have hq := ComputableInPolyTime.snd encP (encPair encNat encUnary)
    have hbit := computableInPolyTime_bitAt.comp
      ((hm.comp hp).prod ((ComputableInPolyTime.snd encNat encUnary).comp hq))
    exact ComputableInPolyTime.decide_eq' hbit (ComputableInPolyTime.const side)
  exact (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat encUnary)).comp hfilt

private abbrev BalCtx := (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ

private abbrev encBalCtx : BalCtx ↪ List Bool :=
  encPair (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encUnary) encUnary

private theorem computableInPolyTime_findBalancedSep :
    ComputableInPolyTime
      (fun c : BalCtx => findBalancedSep c.1.1.1.1 c.1.1.1.2 c.1.1.2 c.1.2 c.2)
      encBalCtx (encOption (encList encNat)) := by
  unfold findBalancedSep
  have hc1 := ComputableInPolyTime.fst
    (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encUnary) encUnary
  have hB : ComputableInPolyTime (fun c : BalCtx => c.2) encBalCtx encUnary :=
    ComputableInPolyTime.snd _ _
  have hc11 := (ComputableInPolyTime.fst
    (encPair (encPair encGraph (encList encNat)) (encList encNat)) encUnary).comp hc1
  have hk : ComputableInPolyTime (fun c : BalCtx => c.1.2) encBalCtx encUnary :=
    ((ComputableInPolyTime.snd _ _).comp hc1).of_enc_eq fun _ => rfl
  have hc111 := (ComputableInPolyTime.fst (encPair encGraph (encList encNat))
    (encList encNat)).comp hc11
  have hW : ComputableInPolyTime (fun c : BalCtx => c.1.1.2) encBalCtx (encList encNat) :=
    ((ComputableInPolyTime.snd _ _).comp hc11).of_enc_eq fun _ => rfl
  have hG : ComputableInPolyTime (fun c : BalCtx => c.1.1.1.1) encBalCtx encGraph :=
    ((ComputableInPolyTime.fst _ _).comp hc111).of_enc_eq fun _ => rfl
  have hS : ComputableInPolyTime (fun c : BalCtx => c.1.1.1.2) encBalCtx (encList encNat) :=
    ((ComputableInPolyTime.snd _ _).comp hc111).of_enc_eq fun _ => rfl
  have hSW : ComputableInPolyTime (fun c : BalCtx => c.1.1.1.2 ++ c.1.1.2)
      encBalCtx (encList encNat) :=
    ((ComputableInPolyTime.listAppend encNat).comp (hS.prod hW)).of_enc_eq fun _ => rfl
  have hrng : ComputableInPolyTime (fun c : BalCtx => List.range c.2) encBalCtx (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp hB)).of_enc_eq fun _ => by simp
  have hsep : ComputableInPolyTime
      (fun q : BalCtx × ℕ =>
        findVertexSep q.1.1.1.1.1 (q.1.1.1.1.2 ++ q.1.1.1.2)
          (maskSide q.1.1.1.1.2 q.2 true) (maskSide q.1.1.1.1.2 q.2 false) q.1.1.2)
      (encPair encBalCtx encNat) (encOption (encList encNat)) := by
    have hq1 := ComputableInPolyTime.fst encBalCtx encNat
    have hm := ComputableInPolyTime.snd encBalCtx encNat
    have hA := (computableInPolyTime_maskSide true).comp ((hS.comp hq1).prod hm)
    have hBset := (computableInPolyTime_maskSide false).comp ((hS.comp hq1).prod hm)
    exact (computableInPolyTime_findVertexSep.comp
      ((((((hG.comp hq1).prod (hSW.comp hq1)).prod hA).prod hBset).prod (hk.comp hq1)))).of_enc_eq
      fun _ => rfl
  have hgood : ComputableInPolyTime
      (fun c : BalCtx =>
        (List.range c.2).find? fun mask =>
          let A := maskSide c.1.1.1.2 mask true
          let Bset := maskSide c.1.1.1.2 mask false
          decide (c.1.2 + 1 ≤ A.length) && decide (A.length ≤ 2 * c.1.2 + 2) &&
            (findVertexSep c.1.1.1.1 (c.1.1.1.2 ++ c.1.1.2) A Bset c.1.2).isSome)
      encBalCtx (encOption encNat) := by
    refine ComputableInPolyTime.findWithInput hrng ?_
    have hq1 := ComputableInPolyTime.fst encBalCtx encNat
    have hm := ComputableInPolyTime.snd encBalCtx encNat
    have hA : ComputableInPolyTime (fun q : BalCtx × ℕ => maskSide q.1.1.1.1.2 q.2 true)
        (encPair encBalCtx encNat) (encList encNat) :=
      ((computableInPolyTime_maskSide true).comp ((hS.comp hq1).prod hm)).of_enc_eq fun _ => rfl
    have hAlen : ComputableInPolyTime
        (fun q : BalCtx × ℕ => (maskSide q.1.1.1.1.2 q.2 true).length)
        (encPair encBalCtx encNat) encNat :=
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encNat).comp hA)).of_enc_eq fun _ => rfl
    have hk_bin : ComputableInPolyTime (fun q : BalCtx × ℕ => q.1.1.2)
        (encPair encBalCtx encNat) encNat :=
      (ComputableInPolyTime.unary_to_binary.comp (hk.comp hq1)).of_enc_eq fun _ => rfl
    have hlo := ComputableInPolyTime.binary_le'
      (ComputableInPolyTime.binary_add' hk_bin (ComputableInPolyTime.const 1)) hAlen
    have hhi := ComputableInPolyTime.binary_le' hAlen
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hk_bin)
        (ComputableInPolyTime.const 2))
    have hsome := ComputableInPolyTime.optionIsSome (encB := encList encNat) hsep
    exact (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' hlo hhi) hsome).of_enc_eq fun _ => rfl
  have hnone : ComputableInPolyTime (fun _ : BalCtx => (none : Option (List ℕ)))
      encBalCtx (encOption (encList encNat)) := ComputableInPolyTime.const none
  exact (ComputableInPolyTime.optionElimWithInput hgood hnone hsep).of_enc_eq fun c => by
    dsimp only [Function.comp_apply]
    congr 1
    cases (List.range c.2).find? _ <;> rfl

/-! ### 3. Flat rooted tree decomposition builder -/

/-- A node `(bag, children)` of a flat rooted tree decomposition. -/
abbrev TDNode := List ℕ × List ℕ
/-- A pending worklist item `(S, W)` pairing boundary bag `S` with remaining component `W`. -/
abbrev TDWork := List ℕ × List ℕ
/-- Worklist state `((pending, builtNodes), failed)` of the flat tree decomposition builder. -/
abbrev TDState := (List TDWork × List TDNode) × Bool

/-- Binary encoding of `TDNode`. -/
abbrev encTDNode : TDNode ↪ List Bool := encPair (encList encNat) (encList encNat)
/-- Binary encoding of `TDWork`. -/
abbrev encTDWork : TDWork ↪ List Bool := encPair (encList encNat) (encList encNat)
/-- Binary encoding of `TDState`. -/
abbrev encTDState : TDState ↪ List Bool :=
  encPair (encPair (encList encTDWork) (encList encTDNode)) encBool

/-- One BFS worklist step of the Robertson–Seymour 4-approximation tree decomposition algorithm
with target width `w` (`k = w + 1`) and separator bitmask budget `B`. -/
@[expose]
def tdStep (G : Graph) (w B : ℕ) (st : TDState) : TDState :=
  let k := w + 1
  if st.2 then st
  else
    match st.1.1 with
    | [] => st
    | (S, W) :: rest =>
      let nodes := st.1.2
      let nextId := nodes.length + 1 + rest.length
      if W.length ≤ k then
        ((rest, nodes ++ [(S ++ W, [])]), false)
      else if S.length < 3 * k + 3 then
        match W with
        | [] => ((rest, nodes ++ [(S, [])]), false)
        | v :: W' =>
          ((rest ++ [(v :: S, W')], nodes ++ [(v :: S, [nextId])]), false)
      else
        match findBalancedSep G S W k B with
        | none => ((rest, nodes), true)
        | some Z =>
          let W' := W.filter fun u => !(Z.any fun z => decide (z = u))
          let comps := connComps G W'
          let bag := S ++ (Z.filter fun z => !(S.any fun s => decide (s = z)))
          let children := (List.range comps.length).map (nextId + ·)
          let newWork := comps.map fun C =>
            let SC := bag.filter fun u => C.any fun c => G.adjBool u c
            (SC, C)
          ((rest ++ newWork, nodes ++ [(bag, children)]), false)

theorem tdStep_eq_ite (G : Graph) (w B : ℕ) (st : TDState) :
    tdStep G w B st =
      if st.2 then st
      else match st.1.1 with
        | [] => st
        | (S, W) :: rest =>
          let nodes := st.1.2; let nextId := nodes.length + 1 + rest.length
          if W.length ≤ w + 1 then ((rest, nodes ++ [(S ++ W, [])]), false)
          else if S.length < 3 * (w + 1) + 3 then
            match W with
            | [] => ((rest, nodes ++ [(S, [])]), false)
            | v :: W' => ((rest ++ [(v :: S, W')], nodes ++ [(v :: S, [nextId])]), false)
          else match findBalancedSep G S W (w + 1) B with
            | none => ((rest, nodes), true)
            | some Z =>
              let comps := connComps G (W.filter fun u => !(Z.any fun z => decide (z = u)))
              let bag := S ++ (Z.filter fun z => !(S.any fun s => decide (s = z)))
              let newWork := comps.map fun C =>
                (bag.filter fun u => C.any fun c => G.adjBool u c, C)
              ((rest ++ newWork,
                nodes ++ [(bag, (List.range comps.length).map (nextId + ·))]), false) :=
  rfl

/-- Flat rooted tree decomposition builder: returns `some nodes` with bag sizes `≤ 4 * (w + 1) + 3`
if every balanced separation step succeeds within bitmask budget `B`, and `none` otherwise. -/
@[expose]
def buildTreeDecomp (G : Graph) (w B : ℕ) : Option (List TDNode) :=
  let V := G.distinctVertices
  let finalSt := (tdStep G w B)^[3 * V.length + 1] (([([], V)], []), false)
  if !finalSt.2 && finalSt.1.1.isEmpty then some finalSt.1.2 else none

theorem buildTreeDecomp_eq_ite (G : Graph) (w B : ℕ) :
    buildTreeDecomp G w B =
      let finalSt := (tdStep G w B)^[3 * G.distinctVertices.length + 1]
        (([([], G.distinctVertices)], []), false)
      if !finalSt.2 && finalSt.1.1.isEmpty then some finalSt.1.2 else none :=
  rfl

/-- Validity of a flat rooted tree decomposition `nodes : List (List ℕ × List ℕ)` of `G` with
maximum bag size `maxBag`. Each node `i < nodes.length` has a subtree vertex set `V i` satisfying
the rooted separation, disjointness, and running-intersection invariants needed for bottom-up DP. -/
@[expose]
def FlatTDValid (G : Graph) (nodes : List TDNode) (maxBag : ℕ) : Prop :=
  0 < nodes.length ∧
  ∃ V : ℕ → Finset ℕ,
    V 0 = G.vertices.toFinset ∧
    ∀ i < nodes.length,
      let bag := (nodes.getD i ([], [])).1
      let ch := (nodes.getD i ([], [])).2
      bag.Nodup ∧ bag.length ≤ maxBag ∧
      (∀ v ∈ bag, v ∈ G.vertices) ∧
      bag.toFinset ⊆ V i ∧
      ch.Nodup ∧
      (∀ c ∈ ch, i < c ∧ c < nodes.length) ∧
      (∀ c₁ ∈ ch, ∀ c₂ ∈ ch, c₁ ≠ c₂ →
        Disjoint (V c₁ \ bag.toFinset) (V c₂ \ bag.toFinset)) ∧
      (V i \ bag.toFinset = ch.toFinset.biUnion fun c => V c \ bag.toFinset) ∧
      (∀ c ∈ ch, V c ∩ bag.toFinset ⊆ (nodes.getD c ([], [])).1.toFinset) ∧
      (∀ c ∈ ch, ∀ w ∈ V c \ bag.toFinset, ∀ u ∈ G.vertices,
        G.toSimpleGraph.Adj w u → u ∈ V c)

/-! ### 4. Polynomial-time computability of `buildTreeDecomp` -/

/-- Input context `((G, w), B)` for the flat rooted tree decomposition builder. -/
abbrev TDCtx := (Graph × ℕ) × ℕ

/-- Binary/unary encoding of `TDCtx`. -/
abbrev encTDCtx : TDCtx ↪ List Bool := encPair (encPair encGraph encUnary) encUnary

private def tdCase3Some (q : TDCtx × TDState) (Z : List ℕ) : TDState :=
  let S := (q.2.1.1.headD ([], [])).1
  let W := (q.2.1.1.headD ([], [])).2
  let nextId := q.2.1.2.length + 1 + q.2.1.1.tail.length
  let W' := W.filter fun u => !(Z.any fun z => decide (z = u))
  let comps := connComps q.1.1.1 W'
  let bag := S ++ (Z.filter fun z => !(S.any fun s => decide (s = z)))
  let children := (List.range comps.length).map (nextId + ·)
  let newWork := comps.map fun C =>
    let SC := bag.filter fun u => C.any fun c => q.1.1.1.adjBool u c
    (SC, C)
  ((q.2.1.1.tail ++ newWork, q.2.1.2 ++ [(bag, children)]), false)

private theorem computableInPolyTime_tdCase3Some :
    ComputableInPolyTime (fun r : (TDCtx × TDState) × List ℕ => tdCase3Some r.1 r.2)
      (encPair (encPair encTDCtx encTDState) (encList encNat)) encTDState := by
  unfold tdCase3Some
  let encQ := encPair encTDCtx encTDState
  let encR := encPair encQ (encList encNat)
  have hq : ComputableInPolyTime (fun r : (TDCtx × TDState) × List ℕ => r.1) encR encQ :=
    ComputableInPolyTime.fst encQ (encList encNat)
  have hZ : ComputableInPolyTime (fun r : (TDCtx × TDState) × List ℕ => r.2)
      encR (encList encNat) := ComputableInPolyTime.snd encQ (encList encNat)
  have hctx := (ComputableInPolyTime.fst encTDCtx encTDState).comp hq
  have hst := (ComputableInPolyTime.snd encTDCtx encTDState).comp hq
  have hGr : ComputableInPolyTime (fun r : (TDCtx × TDState) × List ℕ => r.1.1.1.1)
      encR encGraph :=
    ((ComputableInPolyTime.fst encGraph encUnary).comp
      ((ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary).comp hctx)).of_enc_eq
      fun _ => rfl
  have hpair := (ComputableInPolyTime.fst
    (encPair (encList encTDWork) (encList encTDNode)) encBool).comp hst
  have hwork := (ComputableInPolyTime.fst (encList encTDWork) (encList encTDNode)).comp hpair
  have hnodesr : ComputableInPolyTime (fun r : (TDCtx × TDState) × List ℕ => r.1.2.1.2)
      encR (encList encTDNode) :=
    ((ComputableInPolyTime.snd (encList encTDWork) (encList encTDNode)).comp hpair).of_enc_eq
      fun _ => rfl
  have hhd := (ComputableInPolyTime.headD (encA := encTDWork)
    (encL := encList encTDWork) (([], []) : TDWork)).comp hwork
  have hrestr : ComputableInPolyTime (fun r : (TDCtx × TDState) × List ℕ => r.1.2.1.1.tail)
      encR (encList encTDWork) :=
    ((ComputableInPolyTime.listTail encTDWork).comp hwork).of_enc_eq fun _ => rfl
  have hSr : ComputableInPolyTime
      (fun r : (TDCtx × TDState) × List ℕ => (r.1.2.1.1.headD ([], [])).1)
      encR (encList encNat) :=
    ((ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp hhd).of_enc_eq fun _ => rfl
  have hWr : ComputableInPolyTime
      (fun r : (TDCtx × TDState) × List ℕ => (r.1.2.1.1.headD ([], [])).2)
      encR (encList encNat) :=
    ((ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp hhd).of_enc_eq fun _ => rfl
  have hnodesLen := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encTDNode).comp hnodesr)
  have hrestLen := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encTDWork).comp hrestr)
  have hnextIdr : ComputableInPolyTime
      (fun r : (TDCtx × TDState) × List ℕ => r.1.2.1.2.length + 1 + r.1.2.1.1.tail.length)
      encR encNat :=
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' hnodesLen (ComputableInPolyTime.const 1))
      hrestLen).of_enc_eq fun _ => rfl
  have hWfilt : ComputableInPolyTime
      (fun r : (TDCtx × TDState) × List ℕ =>
        (r.1.2.1.1.headD ([], [])).2.filter fun u => !(r.2.any fun z => decide (z = u)))
      encR (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hWr ?_
    have hr := ComputableInPolyTime.fst encR encNat
    have hu := ComputableInPolyTime.snd encR encNat
    refine (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.anyWithInput (hZ.comp hr) ?_)).of_enc_eq fun _ => rfl
    exact (ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.snd (encPair encR encNat) encNat)
      (hu.comp (ComputableInPolyTime.fst (encPair encR encNat) encNat))).of_enc_eq fun _ => rfl
  have hcomps : ComputableInPolyTime
      (fun r : (TDCtx × TDState) × List ℕ =>
        connComps r.1.1.1.1 ((r.1.2.1.1.headD ([], [])).2.filter
          fun u => !(r.2.any fun z => decide (z = u))))
      encR (encList (encList encNat)) :=
    (computableInPolyTime_connComps.comp (hGr.prod hWfilt)).of_enc_eq fun _ => rfl
  have hZfilt : ComputableInPolyTime
      (fun r : (TDCtx × TDState) × List ℕ =>
        r.2.filter fun z => !((r.1.2.1.1.headD ([], [])).1.any fun s => decide (s = z)))
      encR (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hZ ?_
    have hr := ComputableInPolyTime.fst encR encNat
    have hz := ComputableInPolyTime.snd encR encNat
    refine (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.anyWithInput (hSr.comp hr) ?_)).of_enc_eq fun _ => rfl
    exact (ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.snd (encPair encR encNat) encNat)
      (hz.comp (ComputableInPolyTime.fst (encPair encR encNat) encNat))).of_enc_eq fun _ => rfl
  have hbag : ComputableInPolyTime
      (fun r : (TDCtx × TDState) × List ℕ =>
        (r.1.2.1.1.headD ([], [])).1 ++ (r.2.filter fun z =>
          !((r.1.2.1.1.headD ([], [])).1.any fun s => decide (s = z))))
      encR (encList encNat) :=
    ((ComputableInPolyTime.listAppend encNat).comp (hSr.prod hZfilt)).of_enc_eq fun _ => rfl
  have hrngC : ComputableInPolyTime
      (fun r : (TDCtx × TDState) × List ℕ =>
        List.range (connComps r.1.1.1.1
          ((r.1.2.1.1.headD ([], [])).2.filter fun u =>
            !(r.2.any fun z => decide (z = u)))).length)
      encR (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.length_list (encList encNat)).comp hcomps))).of_enc_eq
      fun _ => by simp
  have hchildren : ComputableInPolyTime
      (fun r : (TDCtx × TDState) × List ℕ =>
        (List.range (connComps r.1.1.1.1
          ((r.1.2.1.1.headD ([], [])).2.filter fun u =>
            !(r.2.any fun z => decide (z = u)))).length).map
          ((r.1.2.1.2.length + 1 + r.1.2.1.1.tail.length) + ·))
      encR (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hrngC ?_
    exact (ComputableInPolyTime.binary_add'
      (hnextIdr.comp (ComputableInPolyTime.fst encR encNat))
      (ComputableInPolyTime.snd encR encNat)).of_enc_eq fun _ => rfl
  have hnewWork : ComputableInPolyTime
      (fun r : (TDCtx × TDState) × List ℕ =>
        let S := (r.1.2.1.1.headD ([], [])).1
        let bag := S ++ (r.2.filter fun z => !(S.any fun s => decide (s = z)))
        (connComps r.1.1.1.1
          ((r.1.2.1.1.headD ([], [])).2.filter fun u =>
            !(r.2.any fun z => decide (z = u)))).map fun C =>
          (bag.filter fun u => C.any fun c => r.1.1.1.1.adjBool u c, C))
      encR (encList encTDWork) := by
    refine ComputableInPolyTime.mapWithInput hcomps ?_
    let encRC := encPair encR (encList encNat)
    have hr := ComputableInPolyTime.fst encR (encList encNat)
    have hC := ComputableInPolyTime.snd encR (encList encNat)
    have hSC : ComputableInPolyTime
        (fun p : ((TDCtx × TDState) × List ℕ) × List ℕ =>
          let S := (p.1.1.2.1.1.headD ([], [])).1
          let bag := S ++ (p.1.2.filter fun z => !(S.any fun s => decide (s = z)))
          bag.filter fun u => p.2.any fun c => p.1.1.1.1.1.adjBool u c)
        encRC (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput (hbag.comp hr) ?_
      have hp := ComputableInPolyTime.fst encRC encNat
      have hu := ComputableInPolyTime.snd encRC encNat
      refine ComputableInPolyTime.anyWithInput (hC.comp hp) ?_
      exact (Graph.computableInPolyTime_adjBool_comp
        (hGr.comp (hr.comp (hp.comp (ComputableInPolyTime.fst (encPair encRC encNat) encNat))))
        (hu.comp (ComputableInPolyTime.fst (encPair encRC encNat) encNat))
        (ComputableInPolyTime.snd (encPair encRC encNat) encNat)).of_enc_eq fun _ => rfl
    exact (hSC.prod hC).of_enc_eq fun _ => rfl
  have hnilNodeR : ComputableInPolyTime
      (fun _ : (TDCtx × TDState) × List ℕ => ([] : List TDNode))
      encR (encList encTDNode) := ComputableInPolyTime.const []
  exact ((((ComputableInPolyTime.listAppend encTDWork).comp (hrestr.prod hnewWork)).prod
    ((ComputableInPolyTime.listAppend encTDNode).comp
      (hnodesr.prod ((ComputableInPolyTime.cons encTDNode).comp
        ((hbag.prod hchildren).prod hnilNodeR))))).prod
    (ComputableInPolyTime.const false)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_tdStep :
    ComputableInPolyTime (fun q : TDCtx × TDState => tdStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair encTDCtx encTDState) encTDState := by
  let encQ := encPair encTDCtx encTDState
  have hctx : ComputableInPolyTime (fun q : TDCtx × TDState => q.1) encQ encTDCtx :=
    ComputableInPolyTime.fst encTDCtx encTDState
  have hst : ComputableInPolyTime (fun q : TDCtx × TDState => q.2) encQ encTDState :=
    ComputableInPolyTime.snd encTDCtx encTDState
  have hG : ComputableInPolyTime (fun q : TDCtx × TDState => q.1.1.1) encQ encGraph :=
    ((ComputableInPolyTime.fst encGraph encUnary).comp
      ((ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary).comp hctx)).of_enc_eq
      fun _ => rfl
  have hw : ComputableInPolyTime (fun q : TDCtx × TDState => q.1.1.2) encQ encUnary :=
    ((ComputableInPolyTime.snd encGraph encUnary).comp
      ((ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary).comp hctx)).of_enc_eq
      fun _ => rfl
  have hB : ComputableInPolyTime (fun q : TDCtx × TDState => q.1.2) encQ encUnary :=
    ((ComputableInPolyTime.snd (encPair encGraph encUnary) encUnary).comp hctx).of_enc_eq
      fun _ => rfl
  have hk : ComputableInPolyTime (fun q : TDCtx × TDState => q.1.1.2 + 1) encQ encUnary :=
    (ComputableInPolyTime.unary_succ.comp hw).of_enc_eq fun _ => rfl
  have hk_bin : ComputableInPolyTime (fun q : TDCtx × TDState => q.1.1.2 + 1) encQ encNat :=
    (ComputableInPolyTime.unary_to_binary.comp hk).of_enc_eq fun _ => rfl
  have hpair : ComputableInPolyTime (fun q : TDCtx × TDState => q.2.1)
      encQ (encPair (encList encTDWork) (encList encTDNode)) :=
    ((ComputableInPolyTime.fst
      (encPair (encList encTDWork) (encList encTDNode)) encBool).comp hst).of_enc_eq fun _ => rfl
  have hfail : ComputableInPolyTime (fun q : TDCtx × TDState => q.2.2) encQ encBool :=
    ((ComputableInPolyTime.snd
      (encPair (encList encTDWork) (encList encTDNode)) encBool).comp hst).of_enc_eq fun _ => rfl
  have hwork : ComputableInPolyTime (fun q : TDCtx × TDState => q.2.1.1) encQ (encList encTDWork) :=
    ((ComputableInPolyTime.fst (encList encTDWork) (encList encTDNode)).comp hpair).of_enc_eq
      fun _ => rfl
  have hnodes : ComputableInPolyTime (fun q : TDCtx × TDState => q.2.1.2)
      encQ (encList encTDNode) :=
    ((ComputableInPolyTime.snd (encList encTDWork) (encList encTDNode)).comp hpair).of_enc_eq
      fun _ => rfl
  have hworkEmp : ComputableInPolyTime (fun q : TDCtx × TDState => q.2.1.1.isEmpty) encQ encBool :=
    ((ComputableInPolyTime.listIsEmpty' encTDWork).comp hwork).of_enc_eq fun _ => rfl
  have hhd : ComputableInPolyTime (fun q : TDCtx × TDState => q.2.1.1.headD ([], []))
      encQ encTDWork :=
    ((ComputableInPolyTime.headD (encA := encTDWork)
      (encL := encList encTDWork) (([], []) : TDWork)).comp hwork).of_enc_eq fun _ => rfl
  have hrest : ComputableInPolyTime (fun q : TDCtx × TDState => q.2.1.1.tail)
      encQ (encList encTDWork) :=
    ((ComputableInPolyTime.listTail encTDWork).comp hwork).of_enc_eq fun _ => rfl
  have hS : ComputableInPolyTime (fun q : TDCtx × TDState => (q.2.1.1.headD ([], [])).1)
      encQ (encList encNat) :=
    ((ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp hhd).of_enc_eq fun _ => rfl
  have hW : ComputableInPolyTime (fun q : TDCtx × TDState => (q.2.1.1.headD ([], [])).2)
      encQ (encList encNat) :=
    ((ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp hhd).of_enc_eq fun _ => rfl
  have hWlen : ComputableInPolyTime (fun q : TDCtx × TDState => (q.2.1.1.headD ([], [])).2.length)
      encQ encNat :=
    (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encNat).comp hW)).of_enc_eq fun _ => rfl
  have hSlen : ComputableInPolyTime (fun q : TDCtx × TDState => (q.2.1.1.headD ([], [])).1.length)
      encQ encNat :=
    (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encNat).comp hS)).of_enc_eq fun _ => rfl
  have hnodesLen : ComputableInPolyTime (fun q : TDCtx × TDState => q.2.1.2.length) encQ encNat :=
    (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encTDNode).comp hnodes)).of_enc_eq fun _ => rfl
  have hrestLen : ComputableInPolyTime (fun q : TDCtx × TDState => q.2.1.1.tail.length)
      encQ encNat :=
    (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encTDWork).comp hrest)).of_enc_eq fun _ => rfl
  have hnextId : ComputableInPolyTime
      (fun q : TDCtx × TDState => q.2.1.2.length + 1 + q.2.1.1.tail.length) encQ encNat :=
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' hnodesLen (ComputableInPolyTime.const 1))
      hrestLen).of_enc_eq fun _ => rfl
  have hfalse : ComputableInPolyTime (fun _ : TDCtx × TDState => false) encQ encBool :=
    ComputableInPolyTime.const false
  have htrue : ComputableInPolyTime (fun _ : TDCtx × TDState => true) encQ encBool :=
    ComputableInPolyTime.const true
  have hnilNat : ComputableInPolyTime (fun _ : TDCtx × TDState => ([] : List ℕ))
      encQ (encList encNat) := ComputableInPolyTime.const []
  have hnilNode : ComputableInPolyTime (fun _ : TDCtx × TDState => ([] : List TDNode))
      encQ (encList encTDNode) := ComputableInPolyTime.const []
  have hnilWork : ComputableInPolyTime (fun _ : TDCtx × TDState => ([] : List TDWork))
      encQ (encList encTDWork) := ComputableInPolyTime.const []
  have hSW : ComputableInPolyTime
      (fun q : TDCtx × TDState => (q.2.1.1.headD ([], [])).1 ++ (q.2.1.1.headD ([], [])).2)
      encQ (encList encNat) :=
    ((ComputableInPolyTime.listAppend encNat).comp (hS.prod hW)).of_enc_eq fun _ => rfl
  have hcase1 : ComputableInPolyTime
      (fun q : TDCtx × TDState =>
        ((q.2.1.1.tail,
          q.2.1.2 ++ [((q.2.1.1.headD ([], [])).1 ++ (q.2.1.1.headD ([], [])).2, [])]), false))
      encQ encTDState :=
    ((hrest.prod ((ComputableInPolyTime.listAppend encTDNode).comp
      (hnodes.prod ((ComputableInPolyTime.cons encTDNode).comp
        ((hSW.prod hnilNat).prod hnilNode))))).prod hfalse).of_enc_eq fun _ => rfl
  have hWemp := (ComputableInPolyTime.listIsEmpty' encNat).comp hW
  have hv := (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) (0 : ℕ)).comp hW
  have hW' := (ComputableInPolyTime.listTail encNat).comp hW
  have hvS := (ComputableInPolyTime.cons encNat).comp (hv.prod hS)
  have hcase2Empty : ComputableInPolyTime
      (fun q : TDCtx × TDState =>
        ((q.2.1.1.tail, q.2.1.2 ++ [((q.2.1.1.headD ([], [])).1, [])]), false))
      encQ encTDState :=
    ((hrest.prod ((ComputableInPolyTime.listAppend encTDNode).comp
      (hnodes.prod ((ComputableInPolyTime.cons encTDNode).comp
        ((hS.prod hnilNat).prod hnilNode))))).prod hfalse).of_enc_eq fun _ => rfl
  have hcase2Cons : ComputableInPolyTime
      (fun q : TDCtx × TDState =>
        let S := (q.2.1.1.headD ([], [])).1
        let W := (q.2.1.1.headD ([], [])).2
        let nextId := q.2.1.2.length + 1 + q.2.1.1.tail.length
        ((q.2.1.1.tail ++ [(W.headD 0 :: S, W.tail)],
          q.2.1.2 ++ [(W.headD 0 :: S, [nextId])]), false))
      encQ encTDState :=
    ((((ComputableInPolyTime.listAppend encTDWork).comp
      (hrest.prod ((ComputableInPolyTime.cons encTDWork).comp
        ((hvS.prod hW').prod hnilWork)))).prod
      ((ComputableInPolyTime.listAppend encTDNode).comp
        (hnodes.prod ((ComputableInPolyTime.cons encTDNode).comp
          ((hvS.prod ((ComputableInPolyTime.cons encNat).comp
            (hnextId.prod hnilNat))).prod hnilNode))))).prod hfalse).of_enc_eq fun _ => rfl
  have hcase2 := ComputableInPolyTime.ite hWemp hcase2Empty hcase2Cons
  have hbal : ComputableInPolyTime
      (fun q : TDCtx × TDState =>
        findBalancedSep q.1.1.1 (q.2.1.1.headD ([], [])).1 (q.2.1.1.headD ([], [])).2
          (q.1.1.2 + 1) q.1.2)
      encQ (encOption (encList encNat)) :=
    (computableInPolyTime_findBalancedSep.comp
      ((((hG.prod hS).prod hW).prod hk).prod hB)).of_enc_eq fun _ => rfl
  have hcase3None : ComputableInPolyTime
      (fun q : TDCtx × TDState => ((q.2.1.1.tail, q.2.1.2), true))
      encQ encTDState := ((hrest.prod hnodes).prod htrue).of_enc_eq fun _ => rfl
  have hcase3 : ComputableInPolyTime
      (fun q : TDCtx × TDState =>
        (findBalancedSep q.1.1.1 (q.2.1.1.headD ([], [])).1 (q.2.1.1.headD ([], [])).2
          (q.1.1.2 + 1) q.1.2).elim ((q.2.1.1.tail, q.2.1.2), true) (tdCase3Some q))
      encQ encTDState :=
    (ComputableInPolyTime.optionElimWithInput hbal hcase3None
      computableInPolyTime_tdCase3Some).of_enc_eq fun _ => rfl
  have hcond1 := ComputableInPolyTime.binary_le' hWlen hk_bin
  have hcond2 := ComputableInPolyTime.binary_lt' hSlen
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) hk_bin)
      (ComputableInPolyTime.const 3))
  have hbody := ComputableInPolyTime.ite hcond1 hcase1
    (ComputableInPolyTime.ite hcond2 hcase2 hcase3)
  have hnonFail := ComputableInPolyTime.ite hworkEmp hst hbody
  exact (ComputableInPolyTime.ite hfail hst hnonFail).of_enc_eq fun q => by
    rcases q with ⟨⟨⟨G, w⟩, B⟩, ⟨work, nodes⟩, fail⟩
    dsimp only [Function.comp_apply]
    congr 1
    unfold tdStep
    cases fail with
    | true => rfl
    | false =>
      dsimp only [Bool.false_eq_true, ↓reduceIte]
      cases work with
      | nil => rfl
      | cons sw rest =>
        rcases sw with ⟨S, W⟩
        dsimp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
          List.tail_cons]
        by_cases h1 : W.length ≤ w + 1
        · simp only [h1, decide_true, Bool.false_eq_true, ↓reduceIte]
        · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : S.length < 3 * (w + 1) + 3
          · simp only [h2, decide_true, ↓reduceIte]
            cases W <;> rfl
          · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
            cases findBalancedSep G S W (w + 1) B <;> rfl

/-- Polynomial-time computability of `buildTreeDecomp` when both `w` and `B` are in unary. -/
theorem computableInPolyTime_buildTreeDecomp :
    ComputableInPolyTime (fun c : TDCtx => buildTreeDecomp c.1.1 c.1.2 c.2)
      encTDCtx (encOption (encList encTDNode)) := by
  unfold buildTreeDecomp
  have hG := (ComputableInPolyTime.fst encGraph encUnary).comp
    (ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary)
  have hV := Graph.computableInPolyTime_distinctVertices.comp hG
  have hVlen := (ComputableInPolyTime.length_list encNat).comp hV
  have hsteps : ComputableInPolyTime (fun c : TDCtx => 3 * c.1.1.distinctVertices.length + 1)
      encTDCtx encUnary :=
    ComputableInPolyTime.unary_succ.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hVlen)
  have hinit : ComputableInPolyTime
      (fun c : TDCtx => (([([], c.1.1.distinctVertices)], ([] : List TDNode)), false))
      encTDCtx encTDState :=
    (((ComputableInPolyTime.cons encTDWork).comp
      (((ComputableInPolyTime.const []).prod hV).prod (ComputableInPolyTime.const []))).prod
      (ComputableInPolyTime.const [])).prod (ComputableInPolyTime.const false)
  have hlen_sum : ∀ M : List ℕ, (∀ x ∈ M, 1 ≤ x) → M.length ≤ M.sum := by
    intro M; induction M with
    | nil => intro _; exact Nat.zero_le _
    | cons a as ih =>
      intro h; have := h a List.mem_cons_self
      have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp only [List.length_cons, List.sum_cons]; omega
  -- Track light size invariant on `(tdStep G w B)^[i]` for all `i ≤ 3 * V.length + 1`.
  have hinv : ∀ (G : Graph) (w B i : ℕ),
      let st := (tdStep G w B)^[i] (([([], G.distinctVertices)], []), false)
      st.1.2.length ≤ i ∧
      (∀ sw ∈ st.1.1, sw.1.Nodup ∧ sw.1.length ≤ 3 * (w + 1) + 3 ∧ sw.2.Nodup ∧
        (∀ s ∈ sw.1, s ∉ sw.2) ∧
        (∀ v ∈ sw.1, v ∈ G.vertices) ∧ (∀ v ∈ sw.2, v ∈ G.vertices) ∧
        (i = 0 ∨ 1 ≤ sw.2.length)) ∧
      (st.1.1.map fun sw => sw.2.length).sum ≤ G.distinctVertices.length ∧
      (∀ nd ∈ st.1.2, nd.1.length ≤ 4 * (w + 1) + 3 ∧ (∀ v ∈ nd.1, v ∈ G.vertices) ∧
        nd.2.length ≤ G.distinctVertices.length + 1 ∧
        ∀ ch ∈ nd.2, ch ≤ 4 * G.distinctVertices.length + 4 + i) := by
    intro G w B i
    induction i with
    | zero =>
      refine ⟨Nat.zero_le _, fun sw hsw => ?_, by simp, fun _ h => absurd h List.not_mem_nil⟩
      simp only [Function.iterate_zero, id_eq, List.mem_singleton] at hsw
      subst hsw
      exact ⟨List.nodup_nil, Nat.zero_le _, G.nodup_distinctVertices,
        fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
        fun v hv => G.mem_distinctVertices.mp hv, Or.inl rfl⟩
    | succ i ihi =>
      dsimp only
      rw [Function.iterate_succ_apply']
      set st := (tdStep G w B)^[i] (([([], G.distinctVertices)], []), false)
      obtain ⟨hnodes_len, hwork_all, hW_sum, hnodes_all⟩ := ihi
      have hwork_len : st.1.1.length ≤ G.distinctVertices.length + 1 := by
        cases i with
        | zero => simp [st]
        | succ i' =>
          have h1 := hlen_sum (st.1.1.map fun sw : TDWork => sw.2.length) fun l hl => by
            obtain ⟨sw, hsw, rfl⟩ := List.mem_map.mp hl
            exact (hwork_all sw hsw).2.2.2.2.2.2.resolve_left (by simp)
          simp only [List.length_map] at h1; omega
      unfold tdStep
      cases hfail : st.2 with
      | true =>
        simp only [↓reduceIte]
        exact ⟨Nat.le_succ_of_le hnodes_len, fun sw hsw => by
          obtain ⟨hndS, a, b, hdisj, c', d, hpos⟩ := hwork_all sw hsw
          have hi_ne : i ≠ 0 := fun h0 => by subst h0; cases hfail
          rcases hpos with h0 | h1
          · exact absurd h0 hi_ne
          · exact ⟨hndS, a, b, hdisj, c', d, Or.inr h1⟩,
          hW_sum, fun nd hnd => by
            obtain ⟨a, b, c', d⟩ := hnodes_all nd hnd
            exact ⟨a, b, c', fun ch hch => (d ch hch).trans (Nat.le_succ _)⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hwk : st.1.1 with
        | nil =>
          dsimp only
          rw [hwk] at hW_sum ⊢
          exact ⟨Nat.le_succ_of_le hnodes_len, fun _ h => absurd h List.not_mem_nil,
            hW_sum, fun nd hnd => by
              obtain ⟨a, b, c', d⟩ := hnodes_all nd hnd
              exact ⟨a, b, c', fun ch hch => (d ch hch).trans (Nat.le_succ _)⟩⟩
        | cons sw rest =>
          rcases sw with ⟨S, W⟩
          dsimp only
          have hsw_mem : (S, W) ∈ st.1.1 := hwk ▸ List.mem_cons_self
          obtain ⟨hS_nd, hS_le, hW_nd, hSW_disj, hS_V, hW_V, _⟩ := hwork_all (S, W) hsw_mem
          dsimp only at hS_nd hS_le hW_nd hSW_disj hS_V hW_V
          have hrest_all : ∀ x ∈ rest, x.1.Nodup ∧ x.1.length ≤ 3 * (w + 1) + 3 ∧ x.2.Nodup ∧
              (∀ s ∈ x.1, s ∉ x.2) ∧
              (∀ v ∈ x.1, v ∈ G.vertices) ∧ (∀ v ∈ x.2, v ∈ G.vertices) ∧ 1 ≤ x.2.length := by
            intro x hx
            have hmem : x ∈ st.1.1 := hwk ▸ List.mem_cons_of_mem _ hx
            obtain ⟨hndS, a, b, hdisj, c', d, hpos⟩ := hwork_all x hmem
            refine ⟨hndS, a, b, hdisj, c', d, ?_⟩
            rcases hpos with rfl | h1
            · change [([], G.distinctVertices)] = (S, W) :: rest at hwk
              have hr : rest = [] := (List.cons.inj hwk.symm).2
              rw [hr] at hx; cases hx
            · exact h1
          have hsum_cons : W.length + (rest.map fun sw => sw.2.length).sum ≤
              G.distinctVertices.length := by
            rw [hwk, List.map_cons, List.sum_cons] at hW_sum; exact hW_sum
          by_cases h1 : W.length ≤ w + 1
          · simp only [h1, ↓reduceIte]
            refine ⟨by simp only [List.length_append, List.length_singleton]; omega,
              fun x hx => by
                obtain ⟨hndS, a, b, hdisj, c', d, e⟩ := hrest_all x hx
                exact ⟨hndS, a, b, hdisj, c', d, Or.inr e⟩,
              by omega, fun nd hnd => ?_⟩
            rcases List.mem_append.mp hnd with hnd' | hnew
            · obtain ⟨a, b, c', d⟩ := hnodes_all nd hnd'
              exact ⟨a, b, c', fun ch hch => (d ch hch).trans (Nat.le_succ _)⟩
            · simp only [List.mem_singleton] at hnew; subst hnew
              exact ⟨by simp only [List.length_append]; omega,
                fun v hv => (List.mem_append.mp hv).elim (hS_V v) (hW_V v),
                Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩
          · simp only [h1, ↓reduceIte]
            by_cases h2 : S.length < 3 * (w + 1) + 3
            · simp only [h2, ↓reduceIte]
              cases hWeq : W with
              | nil => rw [hWeq] at h1; simp at h1
              | cons v W' =>
                dsimp only
                rw [hWeq] at hW_nd hSW_disj hW_V hsum_cons h1
                have hW'_len : 1 ≤ W'.length := by simp only [List.length_cons] at h1; omega
                have hv_notS : v ∉ S := fun hvS => hSW_disj v hvS List.mem_cons_self
                obtain ⟨hv_notW', hW'_nd⟩ := List.nodup_cons.mp hW_nd
                refine ⟨by simp only [List.length_append, List.length_singleton]; omega,
                  fun x hx => ?_, ?_, fun nd hnd => ?_⟩
                · rcases List.mem_append.mp hx with hr | hnew
                  · obtain ⟨hndS, a, b, hdisj, c', d, e⟩ := hrest_all x hr
                    exact ⟨hndS, a, b, hdisj, c', d, Or.inr e⟩
                  · simp only [List.mem_singleton] at hnew; subst hnew
                    refine ⟨List.nodup_cons.mpr ⟨hv_notS, hS_nd⟩,
                      by simp only [List.length_cons]; omega, hW'_nd, ?_,
                      fun u hu => (List.mem_cons.mp hu).elim
                        (fun heq => heq ▸ hW_V v List.mem_cons_self) (hS_V u),
                      fun u hu => hW_V u (List.mem_cons_of_mem _ hu), Or.inr hW'_len⟩
                    intro s hs hsW'
                    rcases List.mem_cons.mp hs with rfl | hsS
                    · exact hv_notW' hsW'
                    · exact hSW_disj s hsS (List.mem_cons_of_mem _ hsW')
                · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
                  dsimp only
                  simp only [List.length_cons] at hsum_cons; omega
                · rcases List.mem_append.mp hnd with hnd' | hnew
                  · obtain ⟨a, b, c', d⟩ := hnodes_all nd hnd'
                    exact ⟨a, b, c', fun ch hch => (d ch hch).trans (Nat.le_succ _)⟩
                  · simp only [List.mem_singleton] at hnew; subst hnew
                    rw [hwk, List.length_cons] at hwork_len
                    exact ⟨by simp only [List.length_cons]; omega,
                      fun u hu => (List.mem_cons.mp hu).elim
                        (fun heq => heq ▸ hW_V v List.mem_cons_self) (hS_V u),
                      by simp, fun ch hch => by
                        simp only [List.mem_singleton] at hch; subst hch; omega⟩
            · simp only [h2, ↓reduceIte]
              cases hbal : findBalancedSep G S W (w + 1) B with
              | none =>
                dsimp only
                exact ⟨Nat.le_succ_of_le hnodes_len,
                  fun x hx => by
                    obtain ⟨hndS, a, b, hdisj, c', d, e⟩ := hrest_all x hx
                    exact ⟨hndS, a, b, hdisj, c', d, Or.inr e⟩,
                  by omega, fun nd hnd => by
                    obtain ⟨a, b, c', d⟩ := hnodes_all nd hnd
                    exact ⟨a, b, c', fun ch hch => (d ch hch).trans (Nat.le_succ _)⟩⟩
              | some Z =>
                dsimp only
                unfold findBalancedSep at hbal
                cases hgm : (List.range B).find? (fun mask =>
                    decide (w + 1 + 1 ≤ (maskSide S mask true).length) &&
                    decide ((maskSide S mask true).length ≤ 2 * (w + 1) + 2) &&
                    (findVertexSep G (S ++ W) (maskSide S mask true)
                      (maskSide S mask false) (w + 1)).isSome) with
                | none => rw [hgm] at hbal; cases hbal
                | some mask =>
                  rw [hgm] at hbal
                  have hpred := List.find?_some hgm
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
                  obtain ⟨⟨hAlo, hAhi⟩, _⟩ := hpred
                  let A := maskSide S mask true
                  let Bset := maskSide S mask false
                  have hAlo' : w + 1 + 1 ≤ A.length := hAlo
                  have hAhi' : A.length ≤ 2 * (w + 1) + 2 := hAhi
                  obtain ⟨hZ_nd, hZ_len, hZ_sep⟩ := findVertexSep_sound hbal
                  let W' := W.filter fun u => !(Z.any fun z => decide (z = u))
                  let comps := connComps G W'
                  let bag := S ++ (Z.filter fun z => !(S.any fun s => decide (s = z)))
                  have hW'_nd : W'.Nodup := hW_nd.filter _
                  obtain ⟨hC_all, _, _, hC_sum, hC_len⟩ := connComps_spec G W' hW'_nd
                  have hW'_le : W'.length ≤ W.length := List.length_filter_le _ _
                  have hbag_nd : bag.Nodup := by
                    rw [List.nodup_append]
                    refine ⟨hS_nd, hZ_nd.filter _, fun s hs z hz heq => ?_⟩
                    subst heq
                    have hns := (List.mem_filter.mp hz).2
                    simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hns
                    exact hns s hs rfl
                  have hbag_V : ∀ v ∈ bag, v ∈ G.vertices := fun v hv => by
                    rcases List.mem_append.mp hv with hvS | hvZ
                    · exact hS_V v hvS
                    · have hvSW := hZ_sep.1 v (List.mem_filter.mp hvZ).1
                      exact (List.mem_append.mp hvSW).elim (hS_V v) (hW_V v)
                  have hbag_le : bag.length ≤ 4 * (w + 1) + 3 := by
                    have h1' : (Z.filter fun z => !(S.any fun s => decide (s = z))).length ≤
                        Z.length := List.length_filter_le _ _
                    simp only [bag, List.length_append]; omega
                  have hAB_len : A.length + Bset.length = S.length := by
                    simp only [A, Bset, maskSide, List.length_map]
                    have hpart : ∀ L : List (ℕ × ℕ), ∀ Q : ℕ × ℕ → Bool,
                        (L.filter fun x => decide (Q x = true)).length +
                          (L.filter fun x => decide (Q x = false)).length = L.length := by
                      intro L Q
                      induction L with
                      | nil => simp
                      | cons a as ih =>
                        cases hQ : Q a <;>
                          simp only [List.filter_cons, hQ, decide_true, decide_false,
                            Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
                            List.length_cons] <;> omega
                    simpa only [List.length_zipIdx] using hpart S.zipIdx (fun p => bitAt mask p.2)
                  have hBhi : Bset.length ≤ 2 * (w + 1) + 2 := by omega
                  have hzip_mem : ∀ {a j}, (a, j) ∈ S.zipIdx → a ∈ S := by
                    intro a j hmem
                    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
                    simp only [List.length_zipIdx] at hidx
                    rw [List.getElem_zipIdx] at hget
                    exact (Prod.mk.inj hget).1 ▸ List.getElem_mem hidx
                  have hS_cov : ∀ u ∈ S, u ∈ A ∨ u ∈ Bset := by
                    intro u hu
                    obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.mp hu
                    have hzip : (u, j) ∈ S.zipIdx := by
                      rw [List.mem_iff_getElem]
                      exact ⟨j, by simpa using hj, by simp [hju]⟩
                    cases hb : bitAt mask j with
                    | true =>
                      exact Or.inl (List.mem_map.mpr
                        ⟨(u, j), List.mem_filter.mpr ⟨hzip, by simp [hb]⟩, rfl⟩)
                    | false =>
                      exact Or.inr (List.mem_map.mpr
                        ⟨(u, j), List.mem_filter.mpr ⟨hzip, by simp [hb]⟩, rfl⟩)
                  have hSC_le : ∀ C ∈ comps,
                      (bag.filter fun u => C.any fun c => G.adjBool u c).length ≤
                        3 * (w + 1) + 3 := by
                    intro C hC
                    let SC := bag.filter fun u => C.any fun c => G.adjBool u c
                    have hnot_both :
                        ¬ ((∃ a ∈ SC, a ∈ A ∧ a ∉ Z) ∧ (∃ b ∈ SC, b ∈ Bset ∧ b ∉ Z)) := by
                      rintro ⟨⟨a, haSC, haA, haZ⟩, ⟨b, hbSC, hbB, hbZ⟩⟩
                      obtain ⟨c₁, hc₁, hadj₁⟩ := List.any_eq_true.mp (List.mem_filter.mp haSC).2
                      obtain ⟨c₂, hc₂, hadj₂⟩ := List.any_eq_true.mp (List.mem_filter.mp hbSC).2
                      obtain ⟨q, hq⟩ := (hC_all C hC).2.2.2.2 c₁ hc₁ c₂ hc₂
                      have hadj₁' := (G.adjBool_eq_true_iff _ _).mp hadj₁
                      have hadj₂' := ((G.adjBool_eq_true_iff _ _).mp hadj₂).symm
                      let p := SimpleGraph.Walk.cons hadj₁' (q.concat hadj₂')
                      have hpU : ∀ x ∈ p.support, x ∈ S ++ W := by
                        intro x hx
                        rcases List.mem_cons.mp hx with rfl | hx1
                        · exact List.mem_append.mpr (Or.inl (by
                            obtain ⟨⟨a', j⟩, hmem, rfl⟩ := List.mem_map.mp haA
                            exact hzip_mem (List.mem_filter.mp hmem).1))
                        · rw [SimpleGraph.Walk.support_concat] at hx1
                          rcases List.mem_append.mp hx1 with hxq | hxb
                          · exact List.mem_append.mpr
                              (Or.inr (List.mem_filter.mp ((hC_all C hC).2.2.1 x (hq x hxq))).1)
                          · simp only [List.mem_singleton] at hxb; subst hxb
                            exact List.mem_append.mpr (Or.inl (by
                              obtain ⟨⟨b', j⟩, hmem, rfl⟩ := List.mem_map.mp hbB
                              exact hzip_mem (List.mem_filter.mp hmem).1))
                      obtain ⟨z, hz, hzZ⟩ := hZ_sep.2 a b haA hbB p hpU
                      rcases List.mem_cons.mp hz with rfl | hz1
                      · exact haZ hzZ
                      · rw [SimpleGraph.Walk.support_concat] at hz1
                        rcases List.mem_append.mp hz1 with hzq | hzb
                        · have hzW' := (hC_all C hC).2.2.1 z (hq z hzq)
                          have hnotZ := (List.mem_filter.mp hzW').2
                          simp only [Bool.not_eq_true', List.any_eq_false,
                            decide_eq_true_eq] at hnotZ
                          exact hnotZ z hzZ rfl
                        · simp only [List.mem_singleton] at hzb; exact hbZ (hzb ▸ hzZ)
                    rw [← List.toFinset_card_of_nodup (hbag_nd.filter _)]
                    by_cases hA_hit : ∃ a ∈ SC, a ∈ A ∧ a ∉ Z
                    · have hB_no : ∀ b ∈ SC, b ∈ Bset → b ∈ Z := fun b hbSC hbB => by
                        by_contra hbZ; exact hnot_both ⟨hA_hit, b, hbSC, hbB, hbZ⟩
                      have hsub : SC.toFinset ⊆ A.toFinset ∪ Z.toFinset := by
                        intro u hu
                        have huSC := List.mem_toFinset.mp hu
                        have hubag := (List.mem_filter.mp huSC).1
                        simp only [Finset.mem_union, List.mem_toFinset]
                        rcases List.mem_append.mp hubag with huS | huZ
                        · rcases hS_cov u huS with huA | huB
                          · exact Or.inl huA
                          · exact Or.inr (hB_no u huSC huB)
                        · exact Or.inr (List.mem_filter.mp huZ).1
                      calc SC.toFinset.card ≤ (A.toFinset ∪ Z.toFinset).card :=
                            Finset.card_le_card hsub
                        _ ≤ A.toFinset.card + Z.toFinset.card := Finset.card_union_le _ _
                        _ ≤ A.length + Z.length :=
                            Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)
                        _ ≤ 3 * (w + 1) + 3 := by omega
                    · have hA_no : ∀ a ∈ SC, a ∈ A → a ∈ Z := fun a haSC haA => by
                        by_contra haZ; exact hA_hit ⟨a, haSC, haA, haZ⟩
                      have hsub : SC.toFinset ⊆ Bset.toFinset ∪ Z.toFinset := by
                        intro u hu
                        have huSC := List.mem_toFinset.mp hu
                        have hubag := (List.mem_filter.mp huSC).1
                        simp only [Finset.mem_union, List.mem_toFinset]
                        rcases List.mem_append.mp hubag with huS | huZ
                        · rcases hS_cov u huS with huA | huB
                          · exact Or.inr (hA_no u huSC huA)
                          · exact Or.inl huB
                        · exact Or.inr (List.mem_filter.mp huZ).1
                      calc SC.toFinset.card ≤ (Bset.toFinset ∪ Z.toFinset).card :=
                            Finset.card_le_card hsub
                        _ ≤ Bset.toFinset.card + Z.toFinset.card := Finset.card_union_le _ _
                        _ ≤ Bset.length + Z.length :=
                            Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)
                        _ ≤ 3 * (w + 1) + 3 := by omega
                  refine ⟨by simp only [List.length_append, List.length_singleton]; omega,
                    fun x hx => ?_, ?_, fun nd hnd => ?_⟩
                  · rcases List.mem_append.mp hx with hr | hnew
                    · obtain ⟨hndS, a, b, hdisj, c', d, e⟩ := hrest_all x hr
                      exact ⟨hndS, a, b, hdisj, c', d, Or.inr e⟩
                    · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hnew
                      refine ⟨hbag_nd.filter _, hSC_le C hC, (hC_all C hC).2.1, ?_,
                        fun v hv => hbag_V v (List.mem_filter.mp hv).1,
                        fun v hv => hW_V v (List.mem_filter.mp ((hC_all C hC).2.2.1 v hv)).1,
                        Or.inr (List.length_pos_iff.mpr (hC_all C hC).1)⟩
                      intro s hs hsC
                      have hs_bag := (List.mem_filter.mp hs).1
                      have hsW' := (hC_all C hC).2.2.1 s hsC
                      rcases List.mem_append.mp hs_bag with hsS | hsZ
                      · exact hSW_disj s hsS (List.mem_filter.mp hsW').1
                      · have hnotZ := (List.mem_filter.mp hsW').2
                        simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hnotZ
                        exact hnotZ s (List.mem_filter.mp hsZ).1 rfl
                  · rw [List.map_append, List.sum_append, List.map_map]
                    have hsum_eq : (comps.map ((fun sw : TDWork => sw.2.length) ∘ fun C =>
                        (bag.filter fun u => C.any fun c => G.adjBool u c, C))).sum =
                        W'.length := by
                      simpa [Function.comp_def] using hC_sum
                    change (rest.map fun sw => sw.2.length).sum +
                      (comps.map ((fun sw : TDWork => sw.2.length) ∘ fun C =>
                        (bag.filter fun u => C.any fun c => G.adjBool u c, C))).sum ≤
                        G.distinctVertices.length
                    omega
                  · rcases List.mem_append.mp hnd with hnd' | hnew
                    · obtain ⟨a, b, c', d⟩ := hnodes_all nd hnd'
                      exact ⟨a, b, c', fun ch hch => (d ch hch).trans (Nat.le_succ _)⟩
                    · simp only [List.mem_singleton] at hnew; subst hnew
                      rw [hwk, List.length_cons] at hwork_len
                      have hC_len' : comps.length ≤ W'.length := hC_len
                      refine ⟨hbag_le, hbag_V, by
                        change ((List.range comps.length).map _).length ≤
                          G.distinctVertices.length + 1
                        simp only [List.length_map, List.length_range]; omega,
                        fun ch hch => ?_⟩
                      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hch
                      have hj' : j < comps.length := List.mem_range.mp hj
                      omega
  -- Derive a concrete polynomial bound on `(encTDState st).length` for all `i ≤ 3 * V.length + 1`.
  have hencV : ∀ c : TDCtx, ∀ v ∈ c.1.1.vertices, (encNat v).length ≤ (encTDCtx c).length := by
    intro c v hv
    have h1 : (encNat v).length ≤ (encList encNat c.1.1.vertices).length :=
      (List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map.mpr ⟨v, hv, rfl⟩)).trans
        (sum_length_le_length_encList (enc := encNat) c.1.1.vertices)
    have h2 : (encList encNat c.1.1.vertices).length ≤ (encGraph c.1.1).length := by
      change (encList encNat c.1.1.vertices).length ≤
        (encPair (encList encNat) (encList (encPair encNat encNat))
          (c.1.1.vertices, c.1.1.edges)).length
      rw [length_encPair]
      dsimp only
      omega
    have h3 : (encGraph c.1.1).length ≤ (encTDCtx c).length := by
      simp only [encTDCtx, length_encPair]; omega
    omega
  have hV_L : ∀ c : TDCtx, c.1.1.distinctVertices.length ≤ (encTDCtx c).length := fun c => by
    have h1 := c.1.1.length_distinctVertices_le
    have h2 : (encGraph c.1.1).length ≤ (encTDCtx c).length := by
      simp only [encTDCtx, length_encPair]; omega
    omega
  have hw_L : ∀ c : TDCtx, c.1.2 ≤ (encTDCtx c).length := fun c => by
    have h1 : (encUnary c.1.2).length = c.1.2 := List.length_replicate
    have h2 : (encUnary c.1.2).length ≤ (encTDCtx c).length := by
      simp only [encTDCtx, length_encPair]; omega
    omega
  have hbound : PolyBounded (fun c : TDCtx => (encTDCtx c).length)
      (fun c =>
        let L := (encTDCtx c).length
        2 * (2 * ((L + 1) * (2 * (2 * ((4 * (L + 1) + 3) * (2 * L + 1)) + 1 +
          L * (2 * L + 1)) + 1)) + 1 +
          (3 * L + 1) * (2 * (2 * ((4 * (L + 1) + 3) * (2 * L + 1)) + 1 +
            (L + 1) * (2 * (7 * L + 7) + 1)) + 1)) + 1 + 1) := by
    refine PolyBounded.of_forall_le 2000 3 fun c => ?_
    dsimp only
    set L := (encTDCtx c).length
    have hcube : (L + 1) ^ 3 = L * L * L + 3 * L * L + 3 * L + 1 := by ring
    nlinarith
  have hiter := ComputableInPolyTime.iterateWith
    (step := fun c : TDCtx => tdStep c.1.1 c.1.2 c.2)
    (ComputableInPolyTime.id' (encIn := encTDCtx)) hsteps hinit computableInPolyTime_tdStep
    hbound fun c i hi => by
      obtain ⟨hnodes_len, hwork_all, hW_sum, hnodes_all⟩ := hinv c.1.1 c.1.2 c.2 i
      have hVL := hV_L c
      have hwL := hw_L c
      set L := (encTDCtx c).length
      set st := (tdStep c.1.1 c.1.2 c.2)^[i] (([([], c.1.1.distinctVertices)], []), false)
      have hwork_len : st.1.1.length ≤ L + 1 := by
        cases i with
        | zero => simp [st]
        | succ i' =>
          have h1 := hlen_sum (st.1.1.map fun sw : TDWork => sw.2.length) fun l hl => by
            obtain ⟨sw, hsw, rfl⟩ := List.mem_map.mp hl
            exact (hwork_all sw hsw).2.2.2.2.2.2.resolve_left (by simp)
          simp only [List.length_map] at h1; omega
      have hw_enc : (encList encTDWork st.1.1).length ≤
          (L + 1) * (2 * (2 * ((4 * (L + 1) + 3) * (2 * L + 1)) + 1 +
            L * (2 * L + 1)) + 1) := by
        refine (length_encList_le encTDWork st.1.1
          (b := 2 * ((4 * (L + 1) + 3) * (2 * L + 1)) + 1 + L * (2 * L + 1)) ?_).trans
          (Nat.mul_le_mul_right _ hwork_len)
        intro sw hsw
        obtain ⟨_, hSlen, _, _, hSV, hWV, _⟩ := hwork_all sw hsw
        have hWlen : sw.2.length ≤ L := by
          have h1 : sw.2.length ≤ (st.1.1.map fun x : TDWork => x.2.length).sum :=
            List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨sw, hsw, rfl⟩)
          omega
        rw [length_encPair]
        have hSenc : (encList encNat sw.1).length ≤ (4 * (L + 1) + 3) * (2 * L + 1) :=
          (length_encList_le encNat sw.1 (b := L) fun v hv => hencV c v (hSV v hv)).trans
            (Nat.mul_le_mul_right _ (by omega))
        have hWenc : (encList encNat sw.2).length ≤ L * (2 * L + 1) :=
          (length_encList_le encNat sw.2 (b := L) fun v hv => hencV c v (hWV v hv)).trans
            (Nat.mul_le_mul_right _ hWlen)
        omega
      have hn_enc : (encList encTDNode st.1.2).length ≤
          (3 * L + 1) * (2 * (2 * ((4 * (L + 1) + 3) * (2 * L + 1)) + 1 +
            (L + 1) * (2 * (7 * L + 7) + 1)) + 1) := by
        refine (length_encList_le encTDNode st.1.2
          (b := 2 * ((4 * (L + 1) + 3) * (2 * L + 1)) + 1 +
            (L + 1) * (2 * (7 * L + 7) + 1)) ?_).trans
          (Nat.mul_le_mul_right _ (by omega))
        intro nd hnd
        obtain ⟨hblen, hbV, hclen, hcval⟩ := hnodes_all nd hnd
        rw [length_encPair]
        have hbenc : (encList encNat nd.1).length ≤ (4 * (L + 1) + 3) * (2 * L + 1) :=
          (length_encList_le encNat nd.1 (b := L) fun v hv => hencV c v (hbV v hv)).trans
            (Nat.mul_le_mul_right _ (by omega))
        have hcenc : (encList encNat nd.2).length ≤ (L + 1) * (2 * (7 * L + 7) + 1) := by
          refine (length_encList_le encNat nd.2 (b := 7 * L + 7) ?_).trans
            (Nat.mul_le_mul_right _ (by omega))
          intro ch hch
          have hch_le : ch ≤ 7 * L + 5 := by
            have := hcval ch hch
            omega
          have h1 := length_encNat_le_log2 hch_le
          have h2 := Nat.log2_le_self (7 * L + 5)
          omega
        omega
      have hbool : (encBool st.2).length = 1 := by cases st.2 <;> rfl
      change (encTDState st).length ≤ _
      simp only [encTDState, length_encPair, hbool]
      omega
  have hpair := (ComputableInPolyTime.fst
    (encPair (encList encTDWork) (encList encTDNode)) encBool).comp hiter
  have hfail := (ComputableInPolyTime.snd
    (encPair (encList encTDWork) (encList encTDNode)) encBool).comp hiter
  have hwork := (ComputableInPolyTime.fst (encList encTDWork) (encList encTDNode)).comp hpair
  have hnodes := (ComputableInPolyTime.snd (encList encTDWork) (encList encTDNode)).comp hpair
  have hcond := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_not.comp hfail)
    ((ComputableInPolyTime.listIsEmpty' encTDWork).comp hwork)
  have hnone : ComputableInPolyTime (fun _ : TDCtx => (none : Option (List TDNode)))
      encTDCtx (encOption (encList encTDNode)) := ComputableInPolyTime.const none
  exact ComputableInPolyTime.ite hcond
    ((ComputableInPolyTime.optionSome (encList encTDNode)).comp hnodes) hnone

end

end Papers.arxiv_1708_03853
