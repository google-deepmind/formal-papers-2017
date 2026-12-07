module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delfosse, Naomi H. Nickerson,
   "Almost-linear time decoding algorithm for topological codes", arXiv:1709.06218,
   https://arxiv.org/abs/1709.06218, DOI: https://doi.org/10.22331/q-2021-12-02-595. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1709_06218.Peeling

import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.FinCases

/-!
# Union-Find Cluster Growth (Algorithm 1) and Spanning-Forest Invariant

This module formalizes Algorithm 1 (`main.tex:372-400`) and the spanning-forest diameter
invariant underpinning Theorem 1 (`main.tex:429-459`) of Nicolas Delfosse and Naomi H. Nickerson,
*"Almost-linear time decoding algorithm for topological codes"* (`arXiv:1709.06218`).

## Main definitions

* `Papers.arxiv_1709_06218.GraphCSSCode.syncGrowStep` / `syncValidate` / `naiveUFDecoder`:
  Algorithm 1: synchronous half-edge growth of all odd clusters followed by peeling erasure
  decoding.
* `Papers.arxiv_1709_06218.GraphCSSCode.HasBoundedForest`: spanning-forest diameter invariant on
  the edge-subdivided bipartite graph `G_{1/2}` bounding every simple path inside a cluster `K`
  by `2 * t(K) + 2 * h(K)` half-edges.
* `Papers.arxiv_1709_06218.GraphCSSCode.BipartiteFrontier`: alternating vertex/midpoint frontier
  polarity invariant preserved by synchronous half-edge growth.

## Main results

* `GraphCSSCode.hasBoundedForest_init`, `GraphCSSCode.hasBoundedForest_step`,
  `GraphCSSCode.hasBoundedForest_syncGrowStep`: preservation of `HasBoundedForest` under
  disjoint-witness and synchronous odd-cluster growth.
* `GraphCSSCode.syncValidate_spec`: synchronous syndrome validation terminates with
  `HasBoundedForest` and all clusters even for every valid syndrome.
* `GraphCSSCode.naiveUFDecoder_syndrome`: Algorithm 1 always returns a correction consistent with
  the observed syndrome.
-/

public section

namespace Papers.arxiv_1709_06218

open QuantumCoding
open scoped symmDiff

/-! ### Acyclic Graph Path Decomposition and Spanning Forest Extension -/

section ForestLemmas

variable {α : Type*}

private lemma acyclic_path_unique {T : SimpleGraph α} (hT : T.IsAcyclic) {u v : α}
    (p q : T.Walk u v) (hp : p.IsPath) (hq : q.IsPath) : p = q :=
  congrArg Subtype.val ((hT.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hq⟩)

private lemma mapLe_support {T T' : SimpleGraph α} (hle : T ≤ T') :
    ∀ {u v : α} (q : T.Walk u v), (q.mapLe hle).support = q.support
  | _, _, .nil => rfl
  | _, _, .cons _ q' => congrArg (List.cons _) (mapLe_support hle q')

private lemma mapLe_edges {T T' : SimpleGraph α} (hle : T ≤ T') :
    ∀ {u v : α} (q : T.Walk u v), (q.mapLe hle).edges = q.edges
  | _, _, .nil => rfl
  | _, _, .cons _ q' => congrArg (List.cons _) (mapLe_edges hle q')

private lemma mapLe_length {T T' : SimpleGraph α} (hle : T ≤ T') :
    ∀ {u v : α} (q : T.Walk u v), (q.mapLe hle).length = q.length
  | _, _, .nil => rfl
  | _, _, .cons _ q' => congrArg Nat.succ (mapLe_length hle q')

private lemma acyclic_walk_sub_of_le {T T' : SimpleGraph α} (hle : T ≤ T') (hT' : T'.IsAcyclic)
    {u v : α} (p : T'.Walk u v) (hp : p.IsPath) (hr : T.Reachable u v) :
    ∀ e ∈ p.edges, e ∈ T.edgeSet := by
  classical
  obtain ⟨w⟩ := hr
  let q := w.toPath
  have hq_lift : (q.1.mapLe hle).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, mapLe_support]
    exact q.2.support_nodup
  have heq : p = q.1.mapLe hle := acyclic_path_unique hT' p (q.1.mapLe hle) hp hq_lift
  rw [heq, mapLe_edges]
  intro e he
  exact SimpleGraph.Walk.edges_subset_edgeSet q.1 he

private lemma exists_spanningForest_extend [Finite α]
    {T K : SimpleGraph α} (hle : T ≤ K) (hT : T.IsAcyclic) :
    ∃ T' : SimpleGraph α, T ≤ T' ∧ T' ≤ K ∧ T'.IsAcyclic ∧
      ∀ x y : α, K.Reachable x y ↔ T'.Reachable x y := by
  classical
  cases nonempty_fintype α
  suffices hlist : ∀ (es : List (Sym2 α)), (∀ e ∈ es, e ∈ K.edgeSet) →
      ∃ T' : SimpleGraph α, T ≤ T' ∧ T' ≤ K ∧ T'.IsAcyclic ∧
        ∀ e ∈ es, ∀ u v, e = s(u, v) → T'.Reachable u v by
    obtain ⟨T', h1, h2, h3, h4⟩ := hlist K.edgeFinset.toList (fun e he => by
      rw [Finset.mem_toList, SimpleGraph.mem_edgeFinset] at he
      exact he)
    refine ⟨T', h1, h2, h3, fun x y => ⟨?_, SimpleGraph.Reachable.mono h2⟩⟩
    rintro ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      have hmem : s(a, b) ∈ K.edgeFinset.toList := by
        rw [Finset.mem_toList, SimpleGraph.mem_edgeFinset]
        exact hab
      exact (h4 s(a, b) hmem a b rfl).trans ih
  intro es
  induction es with
  | nil =>
    intro _
    exact ⟨T, le_rfl, hle, hT, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons e es ih =>
    intro hes
    obtain ⟨T', h1, h2, h3, h4⟩ := ih (fun e' he' => hes e' (List.mem_cons_of_mem e he'))
    have heK : e ∈ K.edgeSet := hes e List.mem_cons_self
    induction e using Sym2.ind with
    | _ u v =>
      by_cases hreach : T'.Reachable u v
      · refine ⟨T', h1, h2, h3, fun e' he' a b hab => ?_⟩
        rcases List.mem_cons.mp he' with rfl | htail
        · rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hreach
          · exact hreach.symm
        · exact h4 e' htail a b hab
      · let T'' := T' ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
        have hT''_le : T'' ≤ K := by
          refine sup_le h2 ?_
          intro a b hab
          obtain ⟨hmem, _⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hab
          have heq : s(a, b) = s(u, v) := Set.mem_singleton_iff.mp hmem
          have hmemK : s(a, b) ∈ K.edgeSet := heq ▸ heK
          exact hmemK
        have hT''_acyc : T''.IsAcyclic :=
          GraphCSSCode.isAcyclic_sup_edge_of_not_reachable h3 hreach
        refine ⟨T'', h1.trans le_sup_left, hT''_le, hT''_acyc, fun e' he' a b hab => ?_⟩
        rcases List.mem_cons.mp he' with rfl | htail
        · have huv_ne : u ≠ v := fun h => hreach (h ▸ SimpleGraph.Reachable.refl u)
          have hadj : T''.Adj u v := Or.inr ⟨Set.mem_singleton _, huv_ne⟩
          rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hadj.reachable
          · exact hadj.symm.reachable
        · exact (h4 e' htail a b hab).mono le_sup_left

private lemma walk_split_last_in_comp {T T' : SimpleGraph α}
    {x y : α} (p : T'.Walk x y) :
    ∃ z : α, ∃ (p₁ : T'.Walk x z) (p₂ : T'.Walk z y),
      p = p₁.append p₂ ∧ T.Reachable x z ∧
      ∀ w ∈ p₂.support.tail, ¬ T.Reachable x w := by
  classical
  suffices hlen : ∀ n (a b : α) (q : T'.Walk a b), q.length = n → T.Reachable x a →
      ∃ z : α, ∃ (q₁ : T'.Walk a z) (q₂ : T'.Walk z b),
        q = q₁.append q₂ ∧ T.Reachable x z ∧
        ∀ w ∈ q₂.support.tail, ¬ T.Reachable x w from
    hlen p.length x y p rfl (SimpleGraph.Reachable.refl x)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b q hq hxa
    by_cases hall : ∀ w ∈ q.support.tail, ¬ T.Reachable x w
    · exact ⟨a, .nil, q, rfl, hxa, hall⟩
    · push Not at hall
      obtain ⟨w, hw_tail, hxw⟩ := hall
      cases q with
      | nil => simp at hw_tail
      | @cons _ b' _ hab' q' =>
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hw_tail
        let q1 := q'.takeUntil w hw_tail
        let q2 := q'.dropUntil w hw_tail
        have hsplit : q' = q1.append q2 := (SimpleGraph.Walk.take_spec q' hw_tail).symm
        have hlen_lt : q2.length < n := by
          have hl : q'.length = q1.length + q2.length := by
            rw [hsplit, SimpleGraph.Walk.length_append]
          simp only [SimpleGraph.Walk.length_cons] at hq
          omega
        obtain ⟨z, r1, r2, hr_eq, hxz, htail⟩ := ih q2.length hlen_lt w b q2 rfl hxw
        refine ⟨z, (SimpleGraph.Walk.cons hab' q1).append r1, r2, ?_, hxz, htail⟩
        rw [← SimpleGraph.Walk.append_assoc, ← hr_eq]
        change SimpleGraph.Walk.cons hab' q' = SimpleGraph.Walk.cons hab' (q1.append q2)
        rw [← hsplit]

private lemma forest_path_edges_bound [DecidableEq α]
    {T T' : SimpleGraph α} [DecidableEq T.ConnectedComponent]
    [DecidablePred fun e : Sym2 α => e ∈ T.edgeSet]
    (hle : T ≤ T') (hT' : T'.IsAcyclic)
    (B : T.ConnectedComponent → ℕ)
    (hB : ∀ u v (q : T.Walk u v), q.IsPath → q.length ≤ B (T.connectedComponentMk u))
    (Act : Finset T.ConnectedComponent)
    (hAct : ∀ a b, T'.Adj a b → ¬ T.Adj a b →
      T.connectedComponentMk a ∈ Act ∨ T.connectedComponentMk b ∈ Act)
    {x y : α} (p : T'.Walk x y) (hp : p.IsPath) :
    let Cs := p.support.toFinset.image T.connectedComponentMk
    (p.edges.filter fun e ↦ decide (e ∈ T.edgeSet)).length ≤ ∑ c ∈ Cs, B c ∧
    (p.edges.filter fun e ↦ decide (e ∉ T.edgeSet)).length +
      (if T.connectedComponentMk x ∈ Act then 1 else 0) ≤
      2 * (Cs ∩ Act).card := by
  suffices haux : ∀ n (a b : α) (q : T'.Walk a b), q.length = n → q.IsPath →
      let Cs := q.support.toFinset.image T.connectedComponentMk
      (q.edges.filter fun e ↦ decide (e ∈ T.edgeSet)).length ≤ ∑ c ∈ Cs, B c ∧
      (q.edges.filter fun e ↦ decide (e ∉ T.edgeSet)).length +
        (if T.connectedComponentMk a ∈ Act then 1 else 0) ≤
        2 * (Cs ∩ Act).card from
    haux p.length x y p rfl hp
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b q hq hq_path
    dsimp only
    obtain ⟨z, q₁, q₂, hsplit, haz, htail⟩ := walk_split_last_in_comp (T := T) q
    have hq₁_path : q₁.IsPath := by
      have h1 : (q₁.append q₂).IsPath := hsplit ▸ hq_path
      exact h1.of_append_left
    have hq₁_in_T : ∀ e ∈ q₁.edges, e ∈ T.edgeSet :=
      acyclic_walk_sub_of_le hle hT' q₁ hq₁_path haz
    have hq₁_len : q₁.length ≤ B (T.connectedComponentMk a) := by
      obtain ⟨w⟩ := haz
      have hq_lift : (w.toPath.1.mapLe hle).IsPath := by
        rw [SimpleGraph.Walk.isPath_def, mapLe_support]
        exact w.toPath.2.support_nodup
      have heq := acyclic_path_unique hT' q₁ (w.toPath.1.mapLe hle) hq₁_path hq_lift
      rw [heq, mapLe_length]
      exact hB a z w.toPath.1 w.toPath.2
    have hq₁_T : (q₁.edges.filter fun e ↦ decide (e ∈ T.edgeSet)).length = q₁.length := by
      have hf : q₁.edges.filter (fun e ↦ decide (e ∈ T.edgeSet)) = q₁.edges :=
        List.filter_eq_self.mpr fun e he => decide_eq_true (hq₁_in_T e he)
      rw [hf, SimpleGraph.Walk.length_edges]
    have hq₁_nT : (q₁.edges.filter fun e ↦ decide (e ∉ T.edgeSet)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro e he
      simp [hq₁_in_T e he]
    have hc0_mem : T.connectedComponentMk a ∈
        q.support.toFinset.image T.connectedComponentMk :=
      Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support q), rfl⟩
    cases q₂ with
    | nil =>
      rw [hsplit, SimpleGraph.Walk.append_nil]
      refine ⟨?_, ?_⟩
      · rw [hq₁_T]
        have hsingle : B (T.connectedComponentMk a) ≤
            ∑ c ∈ q₁.support.toFinset.image T.connectedComponentMk, B c :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_image.mpr
              ⟨a, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support q₁), rfl⟩)
        exact hq₁_len.trans hsingle
      · rw [hq₁_nT, Nat.zero_add]
        split_ifs with hact
        · have hpos : 1 ≤ (q₁.support.toFinset.image T.connectedComponentMk ∩ Act).card :=
            Finset.card_pos.mpr ⟨T.connectedComponentMk a, Finset.mem_inter.mpr
              ⟨Finset.mem_image.mpr
                ⟨a, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support q₁), rfl⟩, hact⟩⟩
          omega
        · omega
    | @cons _ b' _ hzb' q₃ =>
      have hq₃_path : q₃.IsPath :=
        ((hsplit ▸ hq_path : (q₁.append (.cons hzb' q₃)).IsPath).of_append_right).of_cons
      have hlen_lt : q₃.length < n := by
        have hl : q.length = q₁.length + (q₃.length + 1) := by
          rw [hsplit, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
        omega
      obtain ⟨ihT, ihnT⟩ := ih q₃.length hlen_lt b' b q₃ rfl hq₃_path
      have hnot_reach : ¬ T.Reachable a b' :=
        htail b' (by
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
          exact SimpleGraph.Walk.start_mem_support q₃)
      have hzb'_not_T : ¬ T.Adj z b' := fun hadj => hnot_reach (haz.trans hadj.reachable)
      have hc0_not_Cs3 : T.connectedComponentMk a ∉
          q₃.support.toFinset.image T.connectedComponentMk := by
        intro hm
        obtain ⟨w, hw, hcw⟩ := Finset.mem_image.mp hm
        have hr : T.Reachable a w := SimpleGraph.ConnectedComponent.exact hcw.symm
        exact htail w (by
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
          exact List.mem_toFinset.mp hw) hr
      have hCs3_sub : q₃.support.toFinset.image T.connectedComponentMk ⊆
          (q.support.toFinset.image T.connectedComponentMk).erase (T.connectedComponentMk a) := by
        intro c hc
        refine Finset.mem_erase.mpr ⟨fun heq => hc0_not_Cs3 (heq ▸ hc), ?_⟩
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
        refine Finset.mem_image.mpr ⟨w, List.mem_toFinset.mpr ?_, rfl⟩
        rw [hsplit, SimpleGraph.Walk.support_append]
        exact List.mem_append_right _ (by
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
          exact List.mem_toFinset.mp hw)
      have hedges : q.edges = q₁.edges ++ s(z, b') :: q₃.edges := by
        rw [hsplit, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons]
      have hsz_not : s(z, b') ∉ T.edgeSet := hzb'_not_T
      refine ⟨?_, ?_⟩
      · rw [hedges, List.filter_append, List.length_append, hq₁_T, List.filter_cons,
          decide_eq_false hsz_not]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hsum_le : ∑ c ∈ q₃.support.toFinset.image T.connectedComponentMk, B c ≤
            ∑ c ∈ (q.support.toFinset.image T.connectedComponentMk).erase
              (T.connectedComponentMk a), B c :=
          Finset.sum_le_sum_of_subset hCs3_sub
        have hsum_add : B (T.connectedComponentMk a) +
            ∑ c ∈ (q.support.toFinset.image T.connectedComponentMk).erase
              (T.connectedComponentMk a), B c =
            ∑ c ∈ q.support.toFinset.image T.connectedComponentMk, B c :=
          Finset.add_sum_erase _ _ hc0_mem
        omega
      · rw [hedges, List.filter_append, List.length_append, hq₁_nT, Nat.zero_add,
          List.filter_cons, decide_eq_true hsz_not]
        simp only [↓reduceIte, List.length_cons]
        have hcomp_z : T.connectedComponentMk z = T.connectedComponentMk a :=
          SimpleGraph.ConnectedComponent.sound haz.symm
        have hor : T.connectedComponentMk a ∈ Act ∨ T.connectedComponentMk b' ∈ Act := by
          rw [← hcomp_z]
          exact hAct z b' hzb' hzb'_not_T
        by_cases ha_act : T.connectedComponentMk a ∈ Act
        · have hinter_sub : q₃.support.toFinset.image T.connectedComponentMk ∩ Act ⊆
              (q.support.toFinset.image T.connectedComponentMk ∩ Act).erase
                (T.connectedComponentMk a) := by
            intro c hc
            obtain ⟨hc1, hc2⟩ := Finset.mem_inter.mp hc
            have h1 := Finset.mem_erase.mp (hCs3_sub hc1)
            exact Finset.mem_erase.mpr ⟨h1.1, Finset.mem_inter.mpr ⟨h1.2, hc2⟩⟩
          have hcard_le := Finset.card_le_card hinter_sub
          have ha_in : T.connectedComponentMk a ∈
              q.support.toFinset.image T.connectedComponentMk ∩ Act :=
            Finset.mem_inter.mpr ⟨hc0_mem, ha_act⟩
          rw [Finset.card_erase_of_mem ha_in] at hcard_le
          have hpos : 1 ≤ (q.support.toFinset.image T.connectedComponentMk ∩ Act).card :=
            Finset.card_pos.mpr ⟨_, ha_in⟩
          simp only [ha_act, ↓reduceIte]
          split_ifs at ihnT <;> omega
        · have hb'_act : T.connectedComponentMk b' ∈ Act := hor.resolve_left ha_act
          have hinter_sub : q₃.support.toFinset.image T.connectedComponentMk ∩ Act ⊆
              q.support.toFinset.image T.connectedComponentMk ∩ Act :=
            Finset.inter_subset_inter_right (hCs3_sub.trans (Finset.erase_subset _ _))
          have hcard_le := Finset.card_le_card hinter_sub
          simp only [ha_act, ↓reduceIte]
          simp only [hb'_act, ↓reduceIte] at ihnT
          omega

/-- Public export of the spanning-forest extension lemma for finite simple graphs. -/
theorem exists_spanningForest_extend_graph [Finite α]
    {T K : SimpleGraph α} (hle : T ≤ K) (hT : T.IsAcyclic) :
    ∃ T' : SimpleGraph α, T ≤ T' ∧ T' ≤ K ∧ T'.IsAcyclic ∧
      ∀ x y : α, K.Reachable x y ↔ T'.Reachable x y :=
  exists_spanningForest_extend hle hT

/-- Public export of the `T`-edge sum bound along a simple path in an extended forest `T' ≥ T`. -/
theorem forest_path_T_edges_bound [Finite α] [DecidableEq α]
    {T T' : SimpleGraph α} [DecidableEq T.ConnectedComponent]
    [DecidablePred fun e : Sym2 α => e ∈ T.edgeSet]
    (hle : T ≤ T') (hT' : T'.IsAcyclic)
    (B : T.ConnectedComponent → ℕ)
    (hB : ∀ u v (q : T.Walk u v), q.IsPath → q.length ≤ B (T.connectedComponentMk u))
    {x y : α} (p : T'.Walk x y) (hp : p.IsPath) :
    (p.edges.filter fun e ↦ decide (e ∈ T.edgeSet)).length ≤
      ∑ c ∈ p.support.toFinset.image T.connectedComponentMk, B c := by
  have : Finite T.ConnectedComponent :=
    Finite.of_surjective T.connectedComponentMk Quot.exists_rep
  have : Fintype T.ConnectedComponent := Fintype.ofFinite _
  exact (forest_path_edges_bound hle hT' B hB Finset.univ
    (fun _ _ _ _ => Or.inl (Finset.mem_univ _)) p hp).1

end ForestLemmas

/-! ### Half-Edge Clusters, Growth Schedules, and Invariants -/

namespace GraphCSSCode

variable {V E F : Type*}

/-- The set of nodes in `V ⊕ E` belonging to `x`'s connected component in `G.halfEdgeGraph H`. -/
noncomputable def halfClusterOf [Fintype V] [Fintype E] (G : GraphCSSCode V E F)
    (H : Finset (HalfEdge G)) (x : V ⊕ E) : Finset (V ⊕ E) := by
  classical
  exact Finset.univ.filter fun y ↦ (G.halfEdgeGraph H).Reachable x y

theorem mem_halfClusterOf_iff [Fintype V] [Fintype E] (G : GraphCSSCode V E F)
    (H : Finset (HalfEdge G)) (x y : V ⊕ E) :
    y ∈ G.halfClusterOf H x ↔ (G.halfEdgeGraph H).Reachable x y := by
  classical
  change (y ∈ Finset.univ.filter fun z ↦ (G.halfEdgeGraph H).Reachable x z) ↔ _
  simp

/-- Syndrome vertices from `σ` lying inside `x`'s half-edge cluster in `G.halfEdgeGraph H`. -/
noncomputable def clusterSyndrome (G : GraphCSSCode V E F)
    (H : Finset (HalfEdge G)) (σ : Finset V) (x : V ⊕ E) : Finset V := by
  classical
  exact σ.filter fun v ↦ (G.halfEdgeGraph H).Reachable x (.inl v)

theorem mem_clusterSyndrome_iff (G : GraphCSSCode V E F)
    (H : Finset (HalfEdge G)) (σ : Finset V) (x : V ⊕ E) (v : V) :
    v ∈ G.clusterSyndrome H σ x ↔ v ∈ σ ∧ (G.halfEdgeGraph H).Reachable x (.inl v) := by
  classical
  change (v ∈ σ.filter fun w ↦ (G.halfEdgeGraph H).Reachable x (.inl w)) ↔ _
  simp

/-- Every half-edge cluster of `H` contains an even number of syndrome vertices from `σ`. -/
def AllHalfClustersEven (G : GraphCSSCode V E F)
    (H : Finset (HalfEdge G)) (σ : Finset V) : Prop :=
  ∀ x : V ⊕ E, Even (G.clusterSyndrome H σ x).card

/-- Characterization of `GraphCSSCode.AllHalfClustersEven`. -/
theorem allHalfClustersEven_iff (G : GraphCSSCode V E F)
    (H : Finset (HalfEdge G)) (σ : Finset V) :
    G.AllHalfClustersEven H σ ↔ ∀ x : V ⊕ E, Even (G.clusterSyndrome H σ x).card := by rfl

/-- Vertex reachability in `G.halfEdgeGraph H` coincides with vertex reachability in
`G.erasureGraph (G.fullEdges H)` (dangling half-edges never connect two distinct vertices). -/
theorem halfEdgeGraph_reachable_inl_iff [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (H : Finset (HalfEdge G)) (u v : V) :
    (G.halfEdgeGraph H).Reachable (.inl u) (.inl v) ↔
      (G.erasureGraph (G.fullEdges H)).Reachable u v := by
  constructor
  · rintro ⟨w⟩
    suffices hlen : ∀ (n : ℕ) (a b : V) (p : (G.halfEdgeGraph H).Walk (.inl a) (.inl b)),
        p.length = n → (G.erasureGraph (G.fullEdges H)).Reachable a b from
      hlen w.length u v w rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b p hp
      cases p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons _ y _ hxy p1 =>
        cases y with
        | inl _ => exact False.elim ((G.halfEdgeGraph_adj_inl_inl H _ _).mp hxy)
        | inr e =>
          obtain ⟨ha, hha⟩ := (G.halfEdgeGraph_adj_inl_inr H _ _).mp hxy
          cases p1 with
          | @cons _ w' _ hyw p2 =>
            cases w' with
            | inr _ => exact False.elim ((G.halfEdgeGraph_adj_inr_inr H _ _).mp hyw)
            | inl c =>
              obtain ⟨hc, hhc⟩ := (G.halfEdgeGraph_adj_inr_inl H _ _).mp hyw
              have hac : (G.erasureGraph (G.fullEdges H)).Reachable a c := by
                by_cases hEq : a = c
                · subst hEq; exact SimpleGraph.Reachable.refl _
                · have hend : G.ends e = s(a, c) := by
                    obtain ⟨u₁, u₂, _, he⟩ := G.exists_distinct_ends e
                    rw [he, Sym2.mem_iff] at ha hc
                    rw [he]
                    rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
                    · exact absurd rfl hEq
                    · rfl
                    · exact Sym2.eq_swap
                    · exact absurd rfl hEq
                  have hefull : e ∈ G.fullEdges H := by
                    rw [mem_fullEdges_iff]
                    intro w hw
                    rw [hend, Sym2.mem_iff] at hw
                    rcases hw with rfl | rfl
                    · exact hha
                    · exact hhc
                  exact SimpleGraph.Adj.reachable ((G.erasureGraph_adj _).mpr ⟨e, hefull, hend⟩)
              have hlt : p2.length < n := by
                simp only [SimpleGraph.Walk.length_cons] at hp
                omega
              exact hac.trans (ih p2.length hlt c b p2 rfl)
  · rintro ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      obtain ⟨e, hefull, hend⟩ := (G.erasureGraph_adj _).mp hab
      have ha : a ∈ G.ends e := hend ▸ Sym2.mem_mk_left a b
      have hb : b ∈ G.ends e := hend ▸ Sym2.mem_mk_right a b
      have h1 : (G.halfEdgeGraph H).Adj (.inl a) (.inr e) :=
        (G.halfEdgeGraph_adj_inl_inr H a e).mpr ⟨ha, (mem_fullEdges_iff G H e).mp hefull a ha⟩
      have h2 : (G.halfEdgeGraph H).Adj (.inr e) (.inl b) :=
        (G.halfEdgeGraph_adj_inr_inl H e b).mpr ⟨hb, (mem_fullEdges_iff G H e).mp hefull b hb⟩
      exact h1.reachable.trans (h2.reachable.trans ih)

/-- If every half-edge cluster of `H` is even, then every cluster of `G.fullEdges H` is even. -/
theorem allClustersEven_fullEdges_of_allHalfClustersEven [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : GraphCSSCode V E F} {H : Finset (HalfEdge G)}
    {σ : Finset V} (heven : G.AllHalfClustersEven H σ) :
    G.AllClustersEven (G.fullEdges H) σ := by
  rw [allClustersEven_iff]
  intro v
  have hset : σ ∩ G.clusterOf (G.fullEdges H) v = G.clusterSyndrome H σ (.inl v) := by
    ext w
    rw [Finset.mem_inter, mem_clusterOf_iff, mem_clusterSyndrome_iff,
      halfEdgeGraph_reachable_inl_iff]
  rw [hset]
  exact heven (.inl v)

/-- **Odd-Cluster Error Cut Lemma** (`main.tex:441-445`): if `G.fullHalfEdges ε₀ ⊆ H` and `x`'s
half-edge cluster has an odd number of syndrome vertices from `G.syndromeSet err`, then there is
an uncovered half-edge of `err \ ε₀` incident to `x`'s half-edge cluster. -/
theorem exists_uncovered_error_halfEdge_of_odd [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : GraphCSSCode V E F} {ε₀ err : Finset E}
    {H : Finset (HalfEdge G)} (hinit : G.fullHalfEdges ε₀ ⊆ H) {x : V ⊕ E}
    (hodd : Odd (G.clusterSyndrome H (G.syndromeSet err) x).card) :
    ∃ h : HalfEdge G, h.edge ∈ err \ ε₀ ∧ h ∉ H ∧
      ((G.halfEdgeGraph H).Reachable x (.inl h.vertex) ∨
        (G.halfEdgeGraph H).Reachable x (.inr h.edge)) := by
  classical
  let C : Finset V := Finset.univ.filter fun v ↦ (G.halfEdgeGraph H).Reachable x (.inl v)
  have hinter : G.syndromeSet err ∩ C = G.clusterSyndrome H (G.syndromeSet err) x := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_clusterSyndrome_iff, C]
  have hnot_closed : ¬ G.IsEdgeClosed err C := by
    intro hcl
    have hev := even_card_syndromeSet_inter_of_isEdgeClosed (Finset.Subset.refl err) hcl
    rw [hinter] at hev
    exact Nat.not_even_iff_odd.mpr hodd hev
  rw [isEdgeClosed_iff] at hnot_closed
  push Not at hnot_closed
  obtain ⟨e, he_err, u, v, hend, hnot_iff⟩ := hnot_closed
  have hcut : ∃ a b, G.ends e = s(a, b) ∧ a ∈ C ∧ b ∉ C := by
    rcases hnot_iff with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨u, v, hend, hu, hv⟩
    · exact ⟨v, u, hend.trans Sym2.eq_swap, hv, hu⟩
  obtain ⟨a, b, hend', haC, hbC⟩ := hcut
  have hra : (G.halfEdgeGraph H).Reachable x (.inl a) := (Finset.mem_filter.mp haC).2
  have hrb : ¬ (G.halfEdgeGraph H).Reachable x (.inl b) := fun h =>
    hbC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have ha_mem : a ∈ G.ends e := hend' ▸ Sym2.mem_mk_left a b
  have hb_mem : b ∈ G.ends e := hend' ▸ Sym2.mem_mk_right a b
  have he_not_ε₀ : e ∉ ε₀ := by
    intro he0
    have h1 : (G.halfEdgeGraph H).Adj (.inl a) (.inr e) :=
      (G.halfEdgeGraph_adj_inl_inr H a e).mpr
        ⟨ha_mem, hinit ((mem_fullHalfEdges_iff G ε₀ ⟨e, a, ha_mem⟩).mpr he0)⟩
    have h2 : (G.halfEdgeGraph H).Adj (.inr e) (.inl b) :=
      (G.halfEdgeGraph_adj_inr_inl H e b).mpr
        ⟨hb_mem, hinit ((mem_fullHalfEdges_iff G ε₀ ⟨e, b, hb_mem⟩).mpr he0)⟩
    exact hrb (hra.trans (h1.reachable.trans h2.reachable))
  have he_sdiff : e ∈ err \ ε₀ := Finset.mem_sdiff.mpr ⟨he_err, he_not_ε₀⟩
  by_cases hha : (⟨e, a, ha_mem⟩ : HalfEdge G) ∈ H
  · have hre : (G.halfEdgeGraph H).Reachable x (.inr e) :=
      hra.trans (SimpleGraph.Adj.reachable
        ((G.halfEdgeGraph_adj_inl_inr H a e).mpr ⟨ha_mem, hha⟩))
    have hhb : (⟨e, b, hb_mem⟩ : HalfEdge G) ∉ H := by
      intro hmem
      have hadj : (G.halfEdgeGraph H).Adj (.inr e) (.inl b) :=
        (G.halfEdgeGraph_adj_inr_inl H e b).mpr ⟨hb_mem, hmem⟩
      exact hrb (hre.trans hadj.reachable)
    exact ⟨⟨e, b, hb_mem⟩, he_sdiff, hhb, Or.inr hre⟩
  · exact ⟨⟨e, a, ha_mem⟩, he_sdiff, hha, Or.inl hra⟩

/-- Growing a subset of nodes `active ⊆ V ⊕ E` by one half-edge adds all half-edges having at least
one endpoint in `active`. -/
def growHalfEdges [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (H : Finset (HalfEdge G)) (active : Finset (V ⊕ E)) :
    Finset (HalfEdge G) :=
  H ∪ Finset.univ.filter fun h : HalfEdge G ↦ .inl h.vertex ∈ active ∨ .inr h.edge ∈ active

theorem subset_growHalfEdges [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (H : Finset (HalfEdge G)) (active : Finset (V ⊕ E)) :
    H ⊆ G.growHalfEdges H active := by
  unfold GraphCSSCode.growHalfEdges
  exact @Finset.subset_union_left (HalfEdge G) _ H _

theorem mem_growHalfEdges_iff [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (H : Finset (HalfEdge G)) (active : Finset (V ⊕ E))
    (h : HalfEdge G) :
    h ∈ G.growHalfEdges H active ↔
      h ∈ H ∨ (.inl h.vertex ∈ active ∨ .inr h.edge ∈ active) := by
  change (h ∈ H ∪ Finset.univ.filter fun h' : G.HalfEdge ↦
    .inl h'.vertex ∈ active ∨ .inr h'.edge ∈ active) ↔ _
  simp

/-! ### Spanning-Forest Diameter Invariant `HasBoundedForest` -/

/-- Number of initial erased edges `e ∈ ε₀` whose midpoint `.inr e` lies in `x`'s `T`-component. -/
noncomputable def compErasureCount (T : SimpleGraph (V ⊕ E)) (ε₀ : Finset E) (x : V ⊕ E) : ℕ := by
  classical
  exact (ε₀.filter fun e ↦ T.Reachable x (.inr e)).card

/-- `compErasureCount` depends only on the `T`-connected component of `x`. -/
theorem compErasureCount_eq_of_reachable {T : SimpleGraph (V ⊕ E)} {ε₀ : Finset E} {x y : V ⊕ E}
    (hxy : T.Reachable x y) :
    compErasureCount T ε₀ x = compErasureCount T ε₀ y := by
  classical
  simp only [compErasureCount]
  congr 1; ext e; simp only [Finset.mem_filter]
  exact and_congr_right fun _ => ⟨hxy.symm.trans, hxy.trans⟩

/-- Summing `compErasureCount` across distinct `T`-components is bounded by `ε₀.card`. -/
theorem sum_compErasureCount_le (T : SimpleGraph (V ⊕ E)) (ε₀ : Finset E)
    (Cs : Finset T.ConnectedComponent) :
    ∑ c ∈ Cs, compErasureCount T ε₀ c.out ≤ ε₀.card := by
  classical
  have hdisj : (Cs : Set T.ConnectedComponent).PairwiseDisjoint
      (fun c => ε₀.filter fun e ↦ T.Reachable c.out (.inr e)) := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun e he1 he2 => hne ?_
    have h12 : T.Reachable c₁.out c₂.out :=
      (Finset.mem_filter.mp he1).2.trans (Finset.mem_filter.mp he2).2.symm
    rw [← Quot.out_eq c₁, ← Quot.out_eq c₂]
    exact SimpleGraph.ConnectedComponent.sound h12
  rw [show (∑ c ∈ Cs, compErasureCount T ε₀ c.out) =
      (Cs.biUnion fun c => ε₀.filter fun e ↦ T.Reachable c.out (.inr e)).card from
    (Finset.card_biUnion hdisj).symm]
  refine Finset.card_le_card fun e he => ?_
  obtain ⟨_, _, hec⟩ := Finset.mem_biUnion.mp he
  exact (Finset.mem_filter.mp hec).1

/-- Number of half-edges in `S` whose vertex endpoint `.inl h.vertex` lies in `x`'s
`T`-component. -/
noncomputable def compHalfErrorCount (G : GraphCSSCode V E F) (T : SimpleGraph (V ⊕ E))
    (S : Finset (HalfEdge G)) (x : V ⊕ E) : ℕ := by
  classical
  exact (S.filter fun h ↦ T.Reachable x (.inl h.vertex)).card

/-- `compHalfErrorCount` depends only on the `T`-connected component of `x`. -/
theorem compHalfErrorCount_eq_of_reachable {G : GraphCSSCode V E F} {T : SimpleGraph (V ⊕ E)}
    {S : Finset (HalfEdge G)} {x y : V ⊕ E} (hxy : T.Reachable x y) :
    G.compHalfErrorCount T S x = G.compHalfErrorCount T S y := by
  classical
  simp only [compHalfErrorCount]
  congr 1; ext h; simp only [Finset.mem_filter]
  exact and_congr_right fun _ => ⟨hxy.symm.trans, hxy.trans⟩

/-- Summing `compHalfErrorCount` across distinct `T`-components is bounded by `S.card`. -/
theorem sum_compHalfErrorCount_le (G : GraphCSSCode V E F) (T : SimpleGraph (V ⊕ E))
    (S : Finset (HalfEdge G)) (Cs : Finset T.ConnectedComponent) :
    ∑ c ∈ Cs, G.compHalfErrorCount T S c.out ≤ S.card := by
  classical
  have hdisj : (Cs : Set T.ConnectedComponent).PairwiseDisjoint
      (fun c => S.filter fun h ↦ T.Reachable c.out (.inl h.vertex)) := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun h hh1 hh2 => hne ?_
    have h12 : T.Reachable c₁.out c₂.out :=
      (Finset.mem_filter.mp hh1).2.trans (Finset.mem_filter.mp hh2).2.symm
    rw [← Quot.out_eq c₁, ← Quot.out_eq c₂]
    exact SimpleGraph.ConnectedComponent.sound h12
  rw [show (∑ c ∈ Cs, G.compHalfErrorCount T S c.out) =
      (Cs.biUnion fun c => S.filter fun h ↦ T.Reachable c.out (.inl h.vertex)).card from
    (Finset.card_biUnion hdisj).symm]
  refine Finset.card_le_card fun h hh => ?_
  obtain ⟨_, _, hhc⟩ := Finset.mem_biUnion.mp hh
  exact (Finset.mem_filter.mp hhc).1

/-- The spanning-forest diameter invariant on `G_{1/2}`: there exists a spanning forest
`T ≤ G.halfEdgeGraph H` such that every simple path in `T` starting at `x` has length at most
`2 * t(C_x) + 2 * h(C_x)` half-edges, where `t(C_x)` is the number of initial erased edges in
`C_x` and `h(C_x)` is the number of covered half-edges of `err \ ε₀` in `C_x`. -/
def HasBoundedForest [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (ε₀ err : Finset E) (H : Finset (HalfEdge G)) : Prop :=
  ∃ T : SimpleGraph (V ⊕ E),
    T ≤ G.halfEdgeGraph H ∧
    T.IsAcyclic ∧
    (∀ x y : V ⊕ E, (G.halfEdgeGraph H).Reachable x y ↔ T.Reachable x y) ∧
    (∀ x y : V ⊕ E, ∀ p : T.Walk x y, p.IsPath →
      p.length ≤ 2 * compErasureCount T ε₀ x +
        2 * G.compHalfErrorCount T (H ∩ G.fullHalfEdges (err \ ε₀)) x)

/-- Characterization of `GraphCSSCode.HasBoundedForest`. -/
theorem hasBoundedForest_iff [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (ε₀ err : Finset E) (H : Finset (HalfEdge G)) :
    G.HasBoundedForest ε₀ err H ↔
      ∃ T : SimpleGraph (V ⊕ E),
        T ≤ G.halfEdgeGraph H ∧
        T.IsAcyclic ∧
        (∀ x y : V ⊕ E, (G.halfEdgeGraph H).Reachable x y ↔ T.Reachable x y) ∧
        (∀ x y : V ⊕ E, ∀ p : T.Walk x y, p.IsPath →
          p.length ≤ 2 * compErasureCount T ε₀ x +
            2 * G.compHalfErrorCount T (H ∩ G.fullHalfEdges (err \ ε₀)) x) := by rfl

/-- Base case: `H₀ = G.fullHalfEdges ε₀` satisfies `HasBoundedForest`. -/
theorem hasBoundedForest_init [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (ε₀ err : Finset E) :
    G.HasBoundedForest ε₀ err (G.fullHalfEdges ε₀) := by
  classical
  have hbot : (⊥ : SimpleGraph (V ⊕ E)).IsAcyclic := by
    intro v c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons hadj _ => exact False.elim hadj
  obtain ⟨T, _, hTle, hTacyc, hTreach⟩ :=
    exists_spanningForest_extend (T := ⊥) (K := G.halfEdgeGraph (G.fullHalfEdges ε₀))
      bot_le hbot
  refine ⟨T, hTle, hTacyc, hTreach, fun x y p hp => ?_⟩
  -- Every edge of `p` is a distinct half-edge of some `e ∈ ε₀` in `x`'s `T`-component.
  let usedHalf : Finset (HalfEdge G) :=
    (G.fullHalfEdges ε₀).filter fun h ↦
      T.Reachable x (.inr h.edge)
  have hp_sub : p.edges.toFinset ⊆
      usedHalf.image fun h ↦ s(.inl h.vertex, .inr h.edge) := by
    intro s hs
    have hs_in : s ∈ p.edges := List.mem_toFinset.mp hs
    have hs_edge : s ∈ T.edgeSet := SimpleGraph.Walk.edges_subset_edgeSet p hs_in
    have hs_H : s ∈ (G.halfEdgeGraph (G.fullHalfEdges ε₀)).edgeSet :=
      SimpleGraph.edgeSet_mono hTle hs_edge
    generalize hrep : s = s' at hs_in hs_edge hs_H
    induction s' using Sym2.ind with
    | _ a b =>
      have ha_reach : T.Reachable x a :=
        ⟨p.takeUntil a (SimpleGraph.Walk.fst_mem_support_of_mem_edges p hs_in)⟩
      cases a with
      | inl v =>
        cases b with
        | inl _ => exact False.elim ((G.halfEdgeGraph_adj_inl_inl _ _ _).mp hs_H)
        | inr e =>
          obtain ⟨hv, hmem⟩ := (G.halfEdgeGraph_adj_inl_inr _ _ _).mp hs_H
          have hre : T.Reachable x (.inr e) :=
            ha_reach.trans (SimpleGraph.Adj.reachable hs_edge)
          exact Finset.mem_image.mpr ⟨⟨e, v, hv⟩, Finset.mem_filter.mpr ⟨hmem, hre⟩, rfl⟩
      | inr e =>
        cases b with
        | inr _ => exact False.elim ((G.halfEdgeGraph_adj_inr_inr _ _ _).mp hs_H)
        | inl v =>
          obtain ⟨hv, hmem⟩ := (G.halfEdgeGraph_adj_inr_inl _ _ _).mp hs_H
          exact Finset.mem_image.mpr ⟨⟨e, v, hv⟩, Finset.mem_filter.mpr ⟨hmem, ha_reach⟩,
            Sym2.eq_swap⟩
  have hp_len : p.length ≤ usedHalf.card := by
    calc p.length = p.edges.length := (SimpleGraph.Walk.length_edges p).symm
      _ = p.edges.toFinset.card := (List.toFinset_card_of_nodup hp.edges_nodup).symm
      _ ≤ (usedHalf.image fun h ↦ s(.inl h.vertex, .inr h.edge)).card :=
        Finset.card_le_card hp_sub
      _ ≤ usedHalf.card := Finset.card_image_le
  have hused_eq : usedHalf =
      G.fullHalfEdges (ε₀.filter fun e ↦ T.Reachable x (.inr e)) := by
    ext h
    simp only [usedHalf, Finset.mem_filter, mem_fullHalfEdges_iff]
  rw [hused_eq, G.card_fullHalfEdges] at hp_len
  change p.length ≤ 2 * compErasureCount T ε₀ x at hp_len
  omega

/-- **Inductive Preservation of `HasBoundedForest`**: growing any subset of odd clusters `Act`
whose newly covered half-edges of `err \ ε₀` are disjoint across distinct clusters in `Act`
preserves `HasBoundedForest`. -/
theorem hasBoundedForest_step [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : GraphCSSCode V E F} {ε₀ err : Finset E} {H : Finset (HalfEdge G)}
    (hBF : G.HasBoundedForest ε₀ err H)
    (active : Finset (V ⊕ E))
    (hactive_closed : ∀ x y, (G.halfEdgeGraph H).Reachable x y → (x ∈ active ↔ y ∈ active))
    (hactive_witness : ∀ x ∈ active, ∃ h : HalfEdge G,
      h.edge ∈ err \ ε₀ ∧ h ∉ H ∧ h ∈ G.growHalfEdges H active ∧
      ∀ y ∈ active,
        ((G.halfEdgeGraph H).Reachable y (.inl h.vertex) ∨
          (G.halfEdgeGraph H).Reachable y (.inr h.edge)) →
        (G.halfEdgeGraph H).Reachable x y) :
    G.HasBoundedForest ε₀ err (G.growHalfEdges H active) := by
  classical
  obtain ⟨T, hTle, hTacyc, hTreach, hTbound⟩ := hBF
  let H' := G.growHalfEdges H active
  have hHH' : H ⊆ H' := G.subset_growHalfEdges H active
  have hTle' : T ≤ G.halfEdgeGraph H' := hTle.trans (G.halfEdgeGraph_mono hHH')
  obtain ⟨T', hTT', hT'le, hT'acyc, hT'reach⟩ :=
    exists_spanningForest_extend hTle' hTacyc
  refine ⟨T', hT'le, hT'acyc, hT'reach, fun x y p hp => ?_⟩
  -- Set up the `T`-component bound function `B` and the set of active `T`-components `Act`.
  let B : T.ConnectedComponent → ℕ := fun c =>
    2 * compErasureCount T ε₀ c.out +
      2 * G.compHalfErrorCount T (H ∩ G.fullHalfEdges (err \ ε₀)) c.out
  have hB : ∀ u v (q : T.Walk u v), q.IsPath → q.length ≤ B (T.connectedComponentMk u) := by
    intro u v q hq
    have hru : T.Reachable u (T.connectedComponentMk u).out :=
      SimpleGraph.ConnectedComponent.exact
        (Quot.out_eq (T.connectedComponentMk u)).symm
    have ht_eq := compErasureCount_eq_of_reachable (ε₀ := ε₀) hru
    have hh_eq := G.compHalfErrorCount_eq_of_reachable (S := H ∩ G.fullHalfEdges (err \ ε₀)) hru
    simpa only [B, ht_eq, hh_eq] using hTbound u v q hq
  let Act : Finset T.ConnectedComponent := active.image T.connectedComponentMk
  have hmem_Act : ∀ z : V ⊕ E, T.connectedComponentMk z ∈ Act ↔ z ∈ active := by
    intro z
    simp only [Act, Finset.mem_image]
    constructor
    · rintro ⟨w, hw, hcw⟩
      have hr : (G.halfEdgeGraph H).Reachable w z :=
        (hTreach w z).mpr (SimpleGraph.ConnectedComponent.exact hcw)
      exact (hactive_closed w z hr).mp hw
    · intro hz
      exact ⟨z, hz, rfl⟩
  have hAct : ∀ a b, T'.Adj a b → ¬ T.Adj a b →
      T.connectedComponentMk a ∈ Act ∨ T.connectedComponentMk b ∈ Act := by
    intro a b hab' hnotT
    have habH' : (G.halfEdgeGraph H').Adj a b := hT'le hab'
    have hnotH : ¬ (G.halfEdgeGraph H).Adj a b := by
      intro habH
      -- Actually `hnotT` only says `¬ T.Adj a b`, wait: could `(a, b)` already be in `H`?
      -- If `(a, b)` were in `H`, then `T.Reachable a b`, contradicting `T'.IsAcyclic` since
      -- `T' ≥ T` and `T'.Adj a b` with `¬ T.Adj a b`!
      have hrT : T.Reachable a b := (hTreach a b).mp habH.reachable
      obtain ⟨w⟩ := hrT
      let q := w.toPath
      have hq_lift : (q.1.mapLe hTT').IsPath := by
        rw [SimpleGraph.Walk.isPath_def, mapLe_support]
        exact q.2.support_nodup
      have h1_path : (SimpleGraph.Walk.cons hab' .nil).IsPath :=
        SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [T'.ne_of_adj hab'])
      have heq := acyclic_path_unique hT'acyc (.cons hab' .nil) (q.1.mapLe hTT') h1_path hq_lift
      have hmem_e : s(a, b) ∈ (q.1.mapLe hTT').edges := by
        rw [← heq]; simp
      rw [mapLe_edges] at hmem_e
      exact hnotT (SimpleGraph.Walk.edges_subset_edgeSet q.1 hmem_e)
    -- Extract the new half-edge in `H' \ H`.
    rw [hmem_Act, hmem_Act]
    cases a with
    | inl v =>
      cases b with
      | inl _ => exact False.elim ((G.halfEdgeGraph_adj_inl_inl H' _ _).mp habH')
      | inr e =>
        obtain ⟨hv, hmem'⟩ := (G.halfEdgeGraph_adj_inl_inr H' v e).mp habH'
        have hnot_mem : (⟨e, v, hv⟩ : HalfEdge G) ∉ H :=
          fun h => hnotH ((G.halfEdgeGraph_adj_inl_inr H v e).mpr ⟨hv, h⟩)
        exact ((mem_growHalfEdges_iff G H active _).mp hmem').resolve_left hnot_mem
    | inr e =>
      cases b with
      | inr _ => exact False.elim ((G.halfEdgeGraph_adj_inr_inr H' _ _).mp habH')
      | inl v =>
        obtain ⟨hv, hmem'⟩ := (G.halfEdgeGraph_adj_inr_inl H' e v).mp habH'
        have hnot_mem : (⟨e, v, hv⟩ : HalfEdge G) ∉ H :=
          fun h => hnotH ((G.halfEdgeGraph_adj_inr_inl H e v).mpr ⟨hv, h⟩)
        exact (((mem_growHalfEdges_iff G H active _).mp hmem').resolve_left hnot_mem).symm
  -- Apply the forest path decomposition lemma!
  obtain ⟨hT_edges, hnT_edges⟩ := forest_path_edges_bound hTT' hT'acyc B hB Act hAct p hp
  let Cs := p.support.toFinset.image T.connectedComponentMk
  have hp_split : p.length =
      (p.edges.filter fun e ↦ decide (e ∈ T.edgeSet)).length +
      (p.edges.filter fun e ↦ decide (e ∉ T.edgeSet)).length := by
    rw [← SimpleGraph.Walk.length_edges p]
    have hpart : ∀ (l : List (Sym2 (V ⊕ E))),
        l.length = (l.filter fun e ↦ decide (e ∈ T.edgeSet)).length +
          (l.filter fun e ↦ decide (e ∉ T.edgeSet)).length := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        by_cases ha : a ∈ T.edgeSet
        · simp [ha, ih]; omega
        · simp [ha, ih]; omega
    exact hpart p.edges
  -- Every `c ∈ Cs` lies inside `x`'s `T'`-component.
  have hCs_reach : ∀ c ∈ Cs, T'.Reachable x c.out := by
    intro c hc
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
    have hxw : T'.Reachable x w := ⟨p.takeUntil w (List.mem_toFinset.mp hw)⟩
    have hwo : T.Reachable w (T.connectedComponentMk w).out :=
      SimpleGraph.ConnectedComponent.exact
        (Quot.out_eq (T.connectedComponentMk w)).symm
    exact hxw.trans (hwo.mono hTT')
  -- 1. Sum of `compErasureCount T ε₀ c.out` over `c ∈ Cs` is ≤ `compErasureCount T' ε₀ x`.
  have hsum_t : ∑ c ∈ Cs, compErasureCount T ε₀ c.out ≤ compErasureCount T' ε₀ x := by
    have hdisj : (Cs : Set T.ConnectedComponent).PairwiseDisjoint
        (fun c => ε₀.filter fun e ↦ T.Reachable c.out (.inr e)) := by
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun e he1 he2 => hne ?_
      have h1 : T.Reachable c₁.out (.inr e) := (Finset.mem_filter.mp he1).2
      have h2 : T.Reachable c₂.out (.inr e) := (Finset.mem_filter.mp he2).2
      have h12 : T.Reachable c₁.out c₂.out := h1.trans h2.symm
      rw [← Quot.out_eq c₁, ← Quot.out_eq c₂]
      exact SimpleGraph.ConnectedComponent.sound h12
    rw [show (∑ c ∈ Cs, compErasureCount T ε₀ c.out) =
        (Cs.biUnion fun c => ε₀.filter fun e ↦ T.Reachable c.out (.inr e)).card from
      (Finset.card_biUnion hdisj).symm]
    refine Finset.card_le_card fun e he => ?_
    obtain ⟨c, hcCs, hec⟩ := Finset.mem_biUnion.mp he
    obtain ⟨he0, hrc⟩ := Finset.mem_filter.mp hec
    exact Finset.mem_filter.mpr ⟨he0, (hCs_reach c hcCs).trans (hrc.mono hTT')⟩
  -- 2. Sum of old covered error half-edges + new witnessed error half-edges ≤ new covered count.
  let oldErr := H ∩ G.fullHalfEdges (err \ ε₀)
  let newErr := (H' \ H) ∩ G.fullHalfEdges (err \ ε₀)
  have hsum_h_old : ∑ c ∈ Cs, G.compHalfErrorCount T oldErr c.out ≤
      G.compHalfErrorCount T' oldErr x := by
    have hdisj : (Cs : Set T.ConnectedComponent).PairwiseDisjoint
        (fun c => oldErr.filter fun h ↦ T.Reachable c.out (.inl h.vertex)) := by
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun h hh1 hh2 => hne ?_
      have h12 : T.Reachable c₁.out c₂.out :=
        (Finset.mem_filter.mp hh1).2.trans (Finset.mem_filter.mp hh2).2.symm
      rw [← Quot.out_eq c₁, ← Quot.out_eq c₂]
      exact SimpleGraph.ConnectedComponent.sound h12
    rw [show (∑ c ∈ Cs, G.compHalfErrorCount T oldErr c.out) =
        (Cs.biUnion fun c => oldErr.filter fun h ↦ T.Reachable c.out (.inl h.vertex)).card from
      (Finset.card_biUnion hdisj).symm]
    refine Finset.card_le_card fun h hh => ?_
    obtain ⟨c, hcCs, hhc⟩ := Finset.mem_biUnion.mp hh
    obtain ⟨hh0, hrc⟩ := Finset.mem_filter.mp hhc
    exact Finset.mem_filter.mpr ⟨hh0, (hCs_reach c hcCs).trans (hrc.mono hTT')⟩
  -- 3. Each active component visited by `p` accounts for a distinct newly covered error half-edge.
  have hcard_new : (Cs ∩ Act).card ≤ G.compHalfErrorCount T' newErr x := by
    have hwit : ∀ c : T.ConnectedComponent, c ∈ Cs ∩ Act →
        ∃ h : HalfEdge G,
          h ∈ newErr.filter (fun h ↦ T'.Reachable x (.inl h.vertex)) ∧
          ∀ y ∈ active,
            ((G.halfEdgeGraph H).Reachable y (.inl h.vertex) ∨
              (G.halfEdgeGraph H).Reachable y (.inr h.edge)) →
            (G.halfEdgeGraph H).Reachable c.out y := by
      intro c hc
      obtain ⟨hcCs, hcAct⟩ := Finset.mem_inter.mp hc
      have hcout_act : c.out ∈ active :=
        (hmem_Act c.out).mp (by
          have hq : T.connectedComponentMk c.out = c := Quot.out_eq c
          rwa [hq])
      obtain ⟨h, hh_err, hh_notH, hh_H', huniq⟩ := hactive_witness c.out hcout_act
      have hh_new : h ∈ newErr := Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hh_H', hh_notH⟩, (mem_fullHalfEdges_iff G (err \ ε₀) h).mpr hh_err⟩
      have hend_act : .inl h.vertex ∈ active ∨ .inr h.edge ∈ active :=
        ((mem_growHalfEdges_iff G H active h).mp hh_H').resolve_left hh_notH
      have hcout_reach_v : T'.Reachable c.out (.inl h.vertex) := by
        rcases hend_act with hv_act | he_act
        · have hrH : (G.halfEdgeGraph H).Reachable c.out (.inl h.vertex) :=
            huniq (.inl h.vertex) hv_act (Or.inl (SimpleGraph.Reachable.refl _))
          exact ((hTreach _ _).mp hrH).mono hTT'
        · have hrH : (G.halfEdgeGraph H).Reachable c.out (.inr h.edge) :=
            huniq (.inr h.edge) he_act (Or.inr (SimpleGraph.Reachable.refl _))
          have hadj' : (G.halfEdgeGraph H').Adj (.inr h.edge) (.inl h.vertex) :=
            (G.halfEdgeGraph_adj_inr_inl H' h.edge h.vertex).mpr ⟨h.mem_ends, hh_H'⟩
          exact (((hTreach _ _).mp hrH).mono hTT').trans ((hT'reach _ _).mp hadj'.reachable)
      refine ⟨h, Finset.mem_filter.mpr ⟨hh_new, (hCs_reach c hcCs).trans hcout_reach_v⟩, huniq⟩
    choose f hf_mem hf_uniq using hwit
    have hcard_eq : (Cs ∩ Act).card = (Cs ∩ Act).attach.card := (Finset.card_attach).symm
    rw [hcard_eq]
    have hinj : Set.InjOn (fun c : {c // c ∈ Cs ∩ Act} => f c.1 c.2)
        ((Cs ∩ Act).attach : Set {c // c ∈ Cs ∩ Act}) := by
      intro c₁ _ c₂ _ heq
      dsimp only at heq
      have h1_mem := (Finset.mem_filter.mp (hf_mem c₁.1 c₁.2)).1
      have h1_sdiff := (Finset.mem_inter.mp h1_mem).1
      have h1_H' := (Finset.mem_sdiff.mp h1_sdiff).1
      have h1_notH := (Finset.mem_sdiff.mp h1_sdiff).2
      have hor : .inl (f c₁.1 c₁.2).vertex ∈ active ∨ .inr (f c₁.1 c₁.2).edge ∈ active :=
        ((mem_growHalfEdges_iff G H active (f c₁.1 c₁.2)).mp h1_H').resolve_left h1_notH
      have hr12 : (G.halfEdgeGraph H).Reachable c₁.1.out c₂.1.out := by
        rcases hor with hv_act | he_act
        · have hr1 := hf_uniq c₁.1 c₁.2 (.inl (f c₁.1 c₁.2).vertex) hv_act
            (Or.inl (SimpleGraph.Reachable.refl _))
          have hr2 := hf_uniq c₂.1 c₂.2 (.inl (f c₁.1 c₁.2).vertex) hv_act
            (Or.inl (by rw [heq]))
          exact hr1.trans hr2.symm
        · have hr1 := hf_uniq c₁.1 c₁.2 (.inr (f c₁.1 c₁.2).edge) he_act
            (Or.inr (SimpleGraph.Reachable.refl _))
          have hr2 := hf_uniq c₂.1 c₂.2 (.inr (f c₁.1 c₁.2).edge) he_act
            (Or.inr (by rw [heq]))
          exact hr1.trans hr2.symm
      apply Subtype.ext
      rw [← Quot.out_eq c₁.1, ← Quot.out_eq c₂.1]
      exact SimpleGraph.ConnectedComponent.sound ((hTreach _ _).mp hr12)
    have himg_sub : (Cs ∩ Act).attach.image (fun c => f c.1 c.2) ⊆
        newErr.filter fun h ↦ T'.Reachable x (.inl h.vertex) := by
      intro h hh
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hh
      exact hf_mem c.1 c.2
    calc (Cs ∩ Act).attach.card
        = ((Cs ∩ Act).attach.image (fun c => f c.1 c.2)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (newErr.filter fun h ↦ T'.Reachable x (.inl h.vertex)).card :=
          Finset.card_le_card himg_sub
  -- 4. Combine `oldErr` and `newErr` into `H' ∩ fullHalfEdges (err \ ε₀)`.
  have hcov_add : G.compHalfErrorCount T' oldErr x + G.compHalfErrorCount T' newErr x =
      G.compHalfErrorCount T' (H' ∩ G.fullHalfEdges (err \ ε₀)) x := by
    simp only [compHalfErrorCount]
    have hdisj : Disjoint
        (oldErr.filter fun h ↦ T'.Reachable x (.inl h.vertex))
        (newErr.filter fun h ↦ T'.Reachable x (.inl h.vertex)) := by
      refine Finset.disjoint_left.mpr fun h h1 h2 => ?_
      have hhH : h ∈ H := (Finset.mem_inter.mp (Finset.mem_filter.mp h1).1).1
      have hhnotH : h ∉ H :=
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_filter.mp h2).1).1).2
      exact hhnotH hhH
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext h
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff,
      oldErr, newErr]
    constructor
    · rintro (⟨⟨hhH, herr⟩, hr⟩ | ⟨⟨⟨hhH', _⟩, herr⟩, hr⟩)
      · exact ⟨⟨hHH' hhH, herr⟩, hr⟩
      · exact ⟨⟨hhH', herr⟩, hr⟩
    · rintro ⟨⟨hhH', herr⟩, hr⟩
      by_cases hhH : h ∈ H
      · exact Or.inl ⟨⟨hhH, herr⟩, hr⟩
      · exact Or.inr ⟨⟨⟨hhH', hhH⟩, herr⟩, hr⟩
  -- 5. Assemble the total length bound.
  have hB_sum : ∑ c ∈ Cs, B c =
      2 * (∑ c ∈ Cs, compErasureCount T ε₀ c.out) +
      2 * (∑ c ∈ Cs, G.compHalfErrorCount T oldErr c.out) := by
    simp only [B, oldErr, Finset.sum_add_distrib, Finset.mul_sum]
  change (p.edges.filter fun e ↦ decide (e ∈ T.edgeSet)).length ≤ ∑ c ∈ Cs, B c at hT_edges
  change (p.edges.filter fun e ↦ decide (e ∉ T.edgeSet)).length +
      (if T.connectedComponentMk x ∈ Act then 1 else 0) ≤ 2 * (Cs ∩ Act).card at hnT_edges
  have hnT_le : (p.edges.filter fun e ↦ decide (e ∉ T.edgeSet)).length ≤ 2 * (Cs ∩ Act).card := by
    omega
  change p.length ≤ 2 * compErasureCount T' ε₀ x +
    2 * G.compHalfErrorCount T' (H' ∩ G.fullHalfEdges (err \ ε₀)) x
  omega

/-! ### Bipartite Frontier Polarity Invariant for Synchronous Growth -/

/-- A cluster containing `x` is purely `V`-bounded if every edge midpoint `.inr e` in the cluster
already has all incident half-edges of `e` inside `H` (so its outer frontier consists solely of
vertices `.inl v`). -/
def PureVBounded (G : GraphCSSCode V E F) (H : Finset (HalfEdge G)) (x : V ⊕ E) : Prop :=
  ∀ e : E, (G.halfEdgeGraph H).Reachable x (.inr e) →
    ∀ (v : V) (hv : v ∈ G.ends e), ⟨e, v, hv⟩ ∈ H

/-- A cluster containing `x` is purely `E`-bounded if every vertex `.inl v` in the cluster already
has all incident half-edges of `v` inside `H` (so its outer frontier consists solely of edge
midpoints `.inr e`). -/
def PureEBounded (G : GraphCSSCode V E F) (H : Finset (HalfEdge G)) (x : V ⊕ E) : Prop :=
  ∀ v : V, (G.halfEdgeGraph H).Reachable x (.inl v) →
    ∀ (e : E) (hv : v ∈ G.ends e), ⟨e, v, hv⟩ ∈ H

/-- Alternating bipartite frontier invariant for synchronous half-edge growth (`isOddRound = false`
before even rounds `0, 2, ...`, `isOddRound = true` before odd rounds `1, 3, ...`). -/
structure BipartiteFrontier (G : GraphCSSCode V E F)
    (H : Finset (HalfEdge G)) (σ : Finset V) (isOddRound : Bool) : Prop where
  /-- Every cluster is either purely `V`-bounded or purely `E`-bounded. -/
  pure : ∀ x : V ⊕ E, G.PureVBounded H x ∨ G.PureEBounded H x
  /-- Every odd cluster has polarity matching `isOddRound`. -/
  oddPolarity : ∀ x : V ⊕ E, Odd (G.clusterSyndrome H σ x).card →
    if isOddRound then G.PureEBounded H x else G.PureVBounded H x

/-- Initially (`H₀ = G.fullHalfEdges ε₀`, `isOddRound = false`), every cluster is pure (isolated
unoccupied midpoints are vacuously `PureEBounded`; all other clusters are `PureVBounded`), and
every odd cluster is purely `V`-bounded. -/
theorem bipartiteFrontier_init [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (ε₀ : Finset E) (σ : Finset V) :
    G.BipartiteFrontier (G.fullHalfEdges ε₀) σ false where
  pure x := by
    cases x with
    | inl v₀ =>
      left
      intro e hre v hv
      obtain ⟨w⟩ := hre
      cases w.reverse with
      | @cons _ y _ hadj _ =>
        cases y with
        | inr _ => exact False.elim ((G.halfEdgeGraph_adj_inr_inr _ _ _).mp hadj)
        | inl u =>
          obtain ⟨hu, hmem⟩ := (G.halfEdgeGraph_adj_inr_inl _ _ _).mp hadj
          exact (mem_fullHalfEdges_iff G ε₀ ⟨e, v, hv⟩).mpr
            ((mem_fullHalfEdges_iff G ε₀ ⟨e, u, hu⟩).mp hmem)
    | inr e₀ =>
      by_cases he₀ : e₀ ∈ ε₀
      · left
        intro e hre v hv
        obtain ⟨w⟩ := hre
        cases w.reverse with
        | nil =>
          exact (mem_fullHalfEdges_iff G ε₀ ⟨e₀, v, hv⟩).mpr he₀
        | @cons _ y _ hadj _ =>
          cases y with
          | inr _ => exact False.elim ((G.halfEdgeGraph_adj_inr_inr _ _ _).mp hadj)
          | inl u =>
            obtain ⟨hu, hmem⟩ := (G.halfEdgeGraph_adj_inr_inl _ _ _).mp hadj
            exact (mem_fullHalfEdges_iff G ε₀ ⟨e, v, hv⟩).mpr
              ((mem_fullHalfEdges_iff G ε₀ ⟨e, u, hu⟩).mp hmem)
      · right
        intro v hrv _ _
        obtain ⟨w⟩ := hrv
        cases w with
        | @cons _ y _ hadj _ =>
          cases y with
          | inr _ => exact False.elim ((G.halfEdgeGraph_adj_inr_inr _ _ _).mp hadj)
          | inl u =>
            obtain ⟨hu, hmem⟩ := (G.halfEdgeGraph_adj_inr_inl _ _ _).mp hadj
            exact False.elim (he₀ ((mem_fullHalfEdges_iff G ε₀ ⟨e₀, u, hu⟩).mp hmem))
  oddPolarity x hodd := by
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro e hre v hv
    obtain ⟨w⟩ := hre
    cases w.reverse with
    | nil =>
      have hne_syn : (G.clusterSyndrome (G.fullHalfEdges ε₀) σ (.inr e)).Nonempty :=
        Finset.card_pos.mp (by obtain ⟨k, hk⟩ := hodd; omega)
      obtain ⟨v₀, hv₀⟩ := hne_syn
      obtain ⟨_, hr⟩ := (mem_clusterSyndrome_iff G _ σ (.inr e) v₀).mp hv₀
      obtain ⟨p⟩ := hr
      cases p with
      | @cons _ y _ hadj _ =>
        cases y with
        | inr _ => exact False.elim ((G.halfEdgeGraph_adj_inr_inr _ _ _).mp hadj)
        | inl u =>
          obtain ⟨hu, hmem⟩ := (G.halfEdgeGraph_adj_inr_inl _ _ _).mp hadj
          exact (mem_fullHalfEdges_iff G ε₀ ⟨e, v, hv⟩).mpr
            ((mem_fullHalfEdges_iff G ε₀ ⟨e, u, hu⟩).mp hmem)
    | @cons _ y _ hadj _ =>
      cases y with
      | inr _ => exact False.elim ((G.halfEdgeGraph_adj_inr_inr _ _ _).mp hadj)
      | inl u =>
        obtain ⟨hu, hmem⟩ := (G.halfEdgeGraph_adj_inr_inl _ _ _).mp hadj
        exact (mem_fullHalfEdges_iff G ε₀ ⟨e, v, hv⟩).mpr
          ((mem_fullHalfEdges_iff G ε₀ ⟨e, u, hu⟩).mp hmem)

/-- The set of nodes belonging to odd half-edge clusters in `H`. -/
noncomputable def oddClusterNodes [Fintype V] [Fintype E] (G : GraphCSSCode V E F)
    (H : Finset (HalfEdge G)) (σ : Finset V) : Finset (V ⊕ E) := by
  classical
  exact Finset.univ.filter fun x ↦ Odd (G.clusterSyndrome H σ x).card

theorem mem_oddClusterNodes_iff [Fintype V] [Fintype E] (G : GraphCSSCode V E F)
    (H : Finset (HalfEdge G)) (σ : Finset V) (x : V ⊕ E) :
    x ∈ G.oddClusterNodes H σ ↔ Odd (G.clusterSyndrome H σ x).card := by
  classical
  change (x ∈ Finset.univ.filter fun y ↦ Odd (G.clusterSyndrome H σ y).card) ↔ _
  simp

/-- Reachable nodes have identical `clusterSyndrome`. -/
theorem clusterSyndrome_eq_of_reachable {G : GraphCSSCode V E F}
    {H : Finset (HalfEdge G)} {σ : Finset V} {x y : V ⊕ E}
    (hxy : (G.halfEdgeGraph H).Reachable x y) :
    G.clusterSyndrome H σ x = G.clusterSyndrome H σ y := by
  ext v
  simp only [mem_clusterSyndrome_iff]
  exact and_congr_right fun _ => ⟨hxy.symm.trans, hxy.trans⟩

/-- One synchronous round of Algorithm 1 (`main.tex:372-400`): grow all odd clusters by one
half-edge simultaneously. -/
noncomputable def syncGrowStep [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (H : Finset (HalfEdge G)) (σ : Finset V) : Finset (HalfEdge G) :=
  G.growHalfEdges H (G.oddClusterNodes H σ)

/-- Characterization of `GraphCSSCode.syncGrowStep`. -/
theorem syncGrowStep_eq [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (H : Finset (HalfEdge G)) (σ : Finset V) :
    G.syncGrowStep H σ = G.growHalfEdges H (G.oddClusterNodes H σ) := by
  unfold GraphCSSCode.syncGrowStep
  exact Eq.refl (G.growHalfEdges H (G.oddClusterNodes H σ))

private lemma pureVBounded_of_reachable {G : GraphCSSCode V E F} {H : Finset (HalfEdge G)}
    {x y : V ⊕ E} (hxy : (G.halfEdgeGraph H).Reachable x y) (hx : G.PureVBounded H x) :
    G.PureVBounded H y :=
  fun e hre => hx e (hxy.trans hre)

private lemma pureEBounded_of_reachable {G : GraphCSSCode V E F} {H : Finset (HalfEdge G)}
    {x y : V ⊕ E} (hxy : (G.halfEdgeGraph H).Reachable x y) (hx : G.PureEBounded H x) :
    G.PureEBounded H y :=
  fun v hrv => hx v (hxy.trans hrv)

/-- Preservation of `BipartiteFrontier` under one synchronous growth round
(`isOddRound ↦ !isOddRound`). -/
theorem bipartiteFrontier_syncGrowStep [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : GraphCSSCode V E F} {H : Finset (HalfEdge G)} {σ : Finset V} {isOddRound : Bool}
    (hBF : G.BipartiteFrontier H σ isOddRound) :
    G.BipartiteFrontier (G.syncGrowStep H σ) σ (!isOddRound) := by
  let H' := G.syncGrowStep H σ
  let act := G.oddClusterNodes H σ
  have hHH' : H ⊆ H' := G.subset_growHalfEdges H act
  -- Any new half-edge `h ∈ H' \ H` must originate from the active side and hit the opposite side.
  have hnew_pol : ∀ (h : HalfEdge G), h ∈ H' → h ∉ H →
      if isOddRound then
        .inr h.edge ∈ act ∧ G.PureVBounded H (.inl h.vertex)
      else
        .inl h.vertex ∈ act ∧ G.PureEBounded H (.inr h.edge) := by
    intro h hh' hnotH
    have hor : .inl h.vertex ∈ act ∨ .inr h.edge ∈ act :=
      ((mem_growHalfEdges_iff G H act h).mp hh').resolve_left hnotH
    cases isOddRound with
    | false =>
      have hv_act : .inl h.vertex ∈ act := by
        rcases hor with hv | he
        · exact hv
        · have hodd := (mem_oddClusterNodes_iff G H σ (.inr h.edge)).mp he
          have hpv : G.PureVBounded H (.inr h.edge) := by
            simpa using hBF.oddPolarity (.inr h.edge) hodd
          exact False.elim (hnotH (hpv h.edge (SimpleGraph.Reachable.refl _) h.vertex h.mem_ends))
      have he_pe : G.PureEBounded H (.inr h.edge) := by
        rcases hBF.pure (.inr h.edge) with hpv | hpe
        · exact False.elim (hnotH (hpv h.edge (SimpleGraph.Reachable.refl _) h.vertex h.mem_ends))
        · exact hpe
      exact ⟨hv_act, he_pe⟩
    | true =>
      have he_act : .inr h.edge ∈ act := by
        rcases hor with hv | he
        · have hodd := (mem_oddClusterNodes_iff G H σ (.inl h.vertex)).mp hv
          have hpe : G.PureEBounded H (.inl h.vertex) := by
            simpa using hBF.oddPolarity (.inl h.vertex) hodd
          exact False.elim (hnotH (hpe h.vertex (SimpleGraph.Reachable.refl _) h.edge h.mem_ends))
        · exact he
      have hv_pv : G.PureVBounded H (.inl h.vertex) := by
        rcases hBF.pure (.inl h.vertex) with hpv | hpe
        · exact hpv
        · exact False.elim (hnotH (hpe h.vertex (SimpleGraph.Reachable.refl _) h.edge h.mem_ends))
      exact ⟨he_act, hv_pv⟩
  -- Every node in an `H'`-cluster touching `act` inherits the flipped target polarity.
  have htarget_of_act : ∀ x : V ⊕ E, x ∈ act →
      if isOddRound then G.PureVBounded H' x else G.PureEBounded H' x := by
    cases isOddRound with
    | false =>
      intro x hx v hrv e hv
      have hpe_or_act : ∀ a b : V ⊕ E, (G.halfEdgeGraph H').Adj a b →
          ((a ∈ act ∨ G.PureEBounded H a) ↔ (b ∈ act ∨ G.PureEBounded H b)) := by
        intro a b hab'
        by_cases hab : (G.halfEdgeGraph H).Adj a b
        · have hact_iff : a ∈ act ↔ b ∈ act := by
            simp only [act, mem_oddClusterNodes_iff, clusterSyndrome_eq_of_reachable hab.reachable]
          exact ⟨fun h => h.elim (fun h1 => Or.inl (hact_iff.mp h1))
              (fun h2 => Or.inr (pureEBounded_of_reachable hab.reachable h2)),
            fun h => h.elim (fun h1 => Or.inl (hact_iff.mpr h1))
              (fun h2 => Or.inr (pureEBounded_of_reachable hab.symm.reachable h2))⟩
        · cases a with
          | inl v' =>
            cases b with
            | inl _ => exact False.elim ((G.halfEdgeGraph_adj_inl_inl H' _ _).mp hab')
            | inr e' =>
              obtain ⟨hv', hmem'⟩ := (G.halfEdgeGraph_adj_inl_inr H' v' e').mp hab'
              have hnp := hnew_pol ⟨e', v', hv'⟩ hmem'
                (fun h => hab ((G.halfEdgeGraph_adj_inl_inr H v' e').mpr ⟨hv', h⟩))
              simp only [Bool.false_eq_true, ↓reduceIte] at hnp
              exact ⟨fun _ => Or.inr hnp.2, fun _ => Or.inl hnp.1⟩
          | inr e' =>
            cases b with
            | inr _ => exact False.elim ((G.halfEdgeGraph_adj_inr_inr H' _ _).mp hab')
            | inl v' =>
              obtain ⟨hv', hmem'⟩ := (G.halfEdgeGraph_adj_inr_inl H' e' v').mp hab'
              have hnp := hnew_pol ⟨e', v', hv'⟩ hmem'
                (fun h => hab ((G.halfEdgeGraph_adj_inr_inl H e' v').mpr ⟨hv', h⟩))
              simp only [Bool.false_eq_true, ↓reduceIte] at hnp
              exact ⟨fun _ => Or.inl hnp.1, fun _ => Or.inr hnp.2⟩
      have hv_prop : .inl v ∈ act ∨ G.PureEBounded H (.inl v) := by
        obtain ⟨w⟩ := hrv
        have hprop : ∀ {a b} (p : (G.halfEdgeGraph H').Walk a b),
            (a ∈ act ∨ G.PureEBounded H a) → (b ∈ act ∨ G.PureEBounded H b) := by
          intro a b p
          induction p with
          | nil => exact id
          | cons hadj _ ih => intro ha; exact ih ((hpe_or_act _ _ hadj).mp ha)
        exact hprop w (Or.inl hx)
      rcases hv_prop with hv_act | hv_pe
      · exact (mem_growHalfEdges_iff G H act ⟨e, v, hv⟩).mpr (Or.inr (Or.inl hv_act))
      · exact hHH' (hv_pe v (SimpleGraph.Reachable.refl _) e hv)
    | true =>
      intro x hx e hre v hv
      have hpv_or_act : ∀ a b : V ⊕ E, (G.halfEdgeGraph H').Adj a b →
          ((a ∈ act ∨ G.PureVBounded H a) ↔ (b ∈ act ∨ G.PureVBounded H b)) := by
        intro a b hab'
        by_cases hab : (G.halfEdgeGraph H).Adj a b
        · have hact_iff : a ∈ act ↔ b ∈ act := by
            simp only [act, mem_oddClusterNodes_iff, clusterSyndrome_eq_of_reachable hab.reachable]
          exact ⟨fun h => h.elim (fun h1 => Or.inl (hact_iff.mp h1))
              (fun h2 => Or.inr (pureVBounded_of_reachable hab.reachable h2)),
            fun h => h.elim (fun h1 => Or.inl (hact_iff.mpr h1))
              (fun h2 => Or.inr (pureVBounded_of_reachable hab.symm.reachable h2))⟩
        · cases a with
          | inl v' =>
            cases b with
            | inl _ => exact False.elim ((G.halfEdgeGraph_adj_inl_inl H' _ _).mp hab')
            | inr e' =>
              obtain ⟨hv', hmem'⟩ := (G.halfEdgeGraph_adj_inl_inr H' v' e').mp hab'
              have hnp := hnew_pol ⟨e', v', hv'⟩ hmem'
                (fun h => hab ((G.halfEdgeGraph_adj_inl_inr H v' e').mpr ⟨hv', h⟩))
              simp only [↓reduceIte] at hnp
              exact ⟨fun _ => Or.inl hnp.1, fun _ => Or.inr hnp.2⟩
          | inr e' =>
            cases b with
            | inr _ => exact False.elim ((G.halfEdgeGraph_adj_inr_inr H' _ _).mp hab')
            | inl v' =>
              obtain ⟨hv', hmem'⟩ := (G.halfEdgeGraph_adj_inr_inl H' e' v').mp hab'
              have hnp := hnew_pol ⟨e', v', hv'⟩ hmem'
                (fun h => hab ((G.halfEdgeGraph_adj_inr_inl H e' v').mpr ⟨hv', h⟩))
              simp only [↓reduceIte] at hnp
              exact ⟨fun _ => Or.inr hnp.2, fun _ => Or.inl hnp.1⟩
      have he_prop : .inr e ∈ act ∨ G.PureVBounded H (.inr e) := by
        obtain ⟨w⟩ := hre
        have hprop : ∀ {a b} (p : (G.halfEdgeGraph H').Walk a b),
            (a ∈ act ∨ G.PureVBounded H a) → (b ∈ act ∨ G.PureVBounded H b) := by
          intro a b p
          induction p with
          | nil => exact id
          | cons hadj _ ih => intro ha; exact ih ((hpv_or_act _ _ hadj).mp ha)
        exact hprop w (Or.inl hx)
      rcases he_prop with he_act | he_pv
      · exact (mem_growHalfEdges_iff G H act ⟨e, v, hv⟩).mpr (Or.inr (Or.inr he_act))
      · exact hHH' (he_pv e (SimpleGraph.Reachable.refl _) v hv)
  -- If an `H'`-cluster contains NO node of `act`, then it equals its original `H`-cluster.
  have huntouched : ∀ x : V ⊕ E,
      (∀ y : V ⊕ E, (G.halfEdgeGraph H').Reachable x y → y ∉ act) →
      ∀ y : V ⊕ E, (G.halfEdgeGraph H').Reachable x y ↔ (G.halfEdgeGraph H).Reachable x y := by
    intro x hno y
    refine ⟨?_, SimpleGraph.Reachable.mono (G.halfEdgeGraph_mono hHH')⟩
    rintro ⟨w⟩
    suffices ∀ {a b} (p : (G.halfEdgeGraph H').Walk a b),
        (G.halfEdgeGraph H').Reachable x a → (G.halfEdgeGraph H).Reachable a b from
      this w (SimpleGraph.Reachable.refl x)
    intro a b p
    induction p with
    | nil => intro _; exact SimpleGraph.Reachable.refl _
    | @cons a b' c hab' q ih =>
      intro hxa
      have hxb' : (G.halfEdgeGraph H').Reachable x b' := hxa.trans hab'.reachable
      have hab : (G.halfEdgeGraph H).Adj a b' := by
        by_contra hnot
        cases a with
        | inl v' =>
          cases b' with
          | inl _ => exact False.elim ((G.halfEdgeGraph_adj_inl_inl H' _ _).mp hab')
          | inr e' =>
            obtain ⟨hv', hmem'⟩ := (G.halfEdgeGraph_adj_inl_inr H' v' e').mp hab'
            have hor := ((mem_growHalfEdges_iff G H act ⟨e', v', hv'⟩).mp hmem').resolve_left
              (fun h => hnot ((G.halfEdgeGraph_adj_inl_inr H v' e').mpr ⟨hv', h⟩))
            exact hor.elim (hno (.inl v') hxa) (hno (.inr e') hxb')
        | inr e' =>
          cases b' with
          | inr _ => exact False.elim ((G.halfEdgeGraph_adj_inr_inr H' _ _).mp hab')
          | inl v' =>
            obtain ⟨hv', hmem'⟩ := (G.halfEdgeGraph_adj_inr_inl H' e' v').mp hab'
            have hor := ((mem_growHalfEdges_iff G H act ⟨e', v', hv'⟩).mp hmem').resolve_left
              (fun h => hnot ((G.halfEdgeGraph_adj_inr_inl H e' v').mpr ⟨hv', h⟩))
            exact hor.elim (hno (.inl v') hxb') (hno (.inr e') hxa)
      exact hab.reachable.trans (ih hxb')
  refine ⟨?_, ?_⟩
  · intro x
    by_cases hex : ∃ y : V ⊕ E, (G.halfEdgeGraph H').Reachable x y ∧ y ∈ act
    · obtain ⟨y, hxy, hy⟩ := hex
      have ht := htarget_of_act y hy
      cases isOddRound with
      | false => exact Or.inr (pureEBounded_of_reachable hxy.symm ht)
      | true => exact Or.inl (pureVBounded_of_reachable hxy.symm ht)
    · push Not at hex
      have heq := huntouched x hex
      rcases hBF.pure x with hpv | hpe
      · exact Or.inl fun e hre v hv => hHH' (hpv e ((heq _).mp hre) v hv)
      · exact Or.inr fun v hrv e hv => hHH' (hpe v ((heq _).mp hrv) e hv)
  · intro x hodd'
    have hex : ∃ y : V ⊕ E, (G.halfEdgeGraph H').Reachable x y ∧ y ∈ act := by
      by_contra hno
      push Not at hno
      have hsyn_eq : G.clusterSyndrome H' σ x = G.clusterSyndrome H σ x := by
        ext v; simp only [mem_clusterSyndrome_iff, huntouched x hno]
      exact hno x (SimpleGraph.Reachable.refl x)
        ((mem_oddClusterNodes_iff ..).mpr (hsyn_eq ▸ hodd'))
    obtain ⟨y, hxy, hy⟩ := hex
    have ht := htarget_of_act y hy
    cases isOddRound with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]; exact pureEBounded_of_reachable hxy.symm ht
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact pureVBounded_of_reachable hxy.symm ht

/-- One synchronous growth round preserves `HasBoundedForest` under `BipartiteFrontier`. -/
theorem hasBoundedForest_syncGrowStep [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : GraphCSSCode V E F} {ε₀ err : Finset E} {H : Finset (HalfEdge G)} {isOddRound : Bool}
    (hinit : G.fullHalfEdges ε₀ ⊆ H)
    (hBF : G.HasBoundedForest ε₀ err H)
    (hBP : G.BipartiteFrontier H (G.syndromeSet err) isOddRound) :
    G.HasBoundedForest ε₀ err (G.syncGrowStep H (G.syndromeSet err)) := by
  refine hasBoundedForest_step hBF (G.oddClusterNodes H (G.syndromeSet err)) ?_ ?_
  · intro x y hxy
    simp only [mem_oddClusterNodes_iff, clusterSyndrome_eq_of_reachable hxy]
  · intro x hx
    have hodd : Odd (G.clusterSyndrome H (G.syndromeSet err) x).card :=
      (mem_oddClusterNodes_iff G H _ x).mp hx
    obtain ⟨h, hh_err, hh_notH, hinc⟩ :=
      exists_uncovered_error_halfEdge_of_odd hinit hodd
    have hh_H' : h ∈ G.growHalfEdges H (G.oddClusterNodes H (G.syndromeSet err)) := by
      rw [mem_growHalfEdges_iff]
      right
      rcases hinc with hv | he
      · left; rw [mem_oddClusterNodes_iff, ← clusterSyndrome_eq_of_reachable hv]; exact hodd
      · right; rw [mem_oddClusterNodes_iff, ← clusterSyndrome_eq_of_reachable he]; exact hodd
    refine ⟨h, hh_err, hh_notH, hh_H', fun y hy hinc_y => ?_⟩
    have hodd_y : Odd (G.clusterSyndrome H (G.syndromeSet err) y).card :=
      (mem_oddClusterNodes_iff G H _ y).mp hy
    cases isOddRound with
    | false =>
      have hpvx : G.PureVBounded H x := by simpa using hBP.oddPolarity x hodd
      have hpvy : G.PureVBounded H y := by simpa using hBP.oddPolarity y hodd_y
      have hx_v : (G.halfEdgeGraph H).Reachable x (.inl h.vertex) := hinc.resolve_right fun hre =>
        hh_notH (hpvx h.edge hre h.vertex h.mem_ends)
      have hy_v : (G.halfEdgeGraph H).Reachable y (.inl h.vertex) := hinc_y.resolve_right fun hre =>
        hh_notH (hpvy h.edge hre h.vertex h.mem_ends)
      exact hx_v.trans hy_v.symm
    | true =>
      have hpex : G.PureEBounded H x := by simpa using hBP.oddPolarity x hodd
      have hpey : G.PureEBounded H y := by simpa using hBP.oddPolarity y hodd_y
      have hx_e : (G.halfEdgeGraph H).Reachable x (.inr h.edge) := hinc.resolve_left fun hrv =>
        hh_notH (hpex h.vertex hrv h.edge h.mem_ends)
      have hy_e : (G.halfEdgeGraph H).Reachable y (.inr h.edge) := hinc_y.resolve_left fun hrv =>
        hh_notH (hpey h.vertex hrv h.edge h.mem_ends)
      exact hx_e.trans hy_e.symm

/-! ### Algorithm 1 (Naive Union-Find Decoder) and Section 5 Weighted Growth Decoder -/

/-- Recursive driver for synchronous syndrome validation (Algorithm 1, Steps 1–7,
`main.tex:382-396`): repeatedly applies `syncGrowStep` until fixed point. -/
noncomputable def syncValidateAux [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (σ : Finset V) (H : Finset (HalfEdge G)) :
    Finset (HalfEdge G) :=
  let H' := G.syncGrowStep H σ
  if hgt : H.card < H'.card then
    have _hdec : Fintype.card (HalfEdge G) - H'.card < Fintype.card (HalfEdge G) - H.card := by
      have hle : H'.card ≤ Fintype.card (HalfEdge G) := Finset.card_le_univ H'
      omega
    G.syncValidateAux σ H'
  else
    H
termination_by Fintype.card (HalfEdge G) - H.card

/-- Syndrome validation stage of Algorithm 1 (Steps 1–7, `main.tex:378-395`): starts from
`G.fullHalfEdges ε₀` and synchronously grows all odd clusters until none remain. -/
noncomputable def syncValidate [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (ε₀ : Finset E) (σ : Finset V) : Finset (HalfEdge G) :=
  G.syncValidateAux σ (G.fullHalfEdges ε₀)

/-- **Algorithm 1 (`main.tex:372-400`)**: Union-Find decoder (naive
version): runs syndrome validation `syncValidate`, extracts the fully grown erasure
`G.fullEdges`, and applies the peeling decoder `peelingDecoder`. -/
noncomputable def naiveUFDecoder [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (ε₀ : Finset E) (σ : Finset V) : Finset E :=
  G.peelingDecoder (G.fullEdges (G.syncValidate ε₀ σ)) σ

/-- Evaluation of Algorithm 1 as peeling on `G.fullEdges (G.syncValidate ε₀ σ)`. -/
theorem naiveUFDecoder_eq [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (ε₀ : Finset E) (σ : Finset V) :
    G.naiveUFDecoder ε₀ σ = G.peelingDecoder (G.fullEdges (G.syncValidate ε₀ σ)) σ := by
  unfold GraphCSSCode.naiveUFDecoder
  exact Eq.refl (G.peelingDecoder (G.fullEdges (G.syncValidate ε₀ σ)) σ)

/-- One unfolding step of `syncValidateAux` when `syncGrowStep` strictly increases cardinality. -/
theorem syncValidateAux_eq_of_lt [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : GraphCSSCode V E F} {σ : Finset V} {H : Finset (HalfEdge G)}
    (hgt : H.card < (G.syncGrowStep H σ).card) :
    G.syncValidateAux σ H = G.syncValidateAux σ (G.syncGrowStep H σ) := by
  rw [syncValidateAux]; simp only [hgt, ↓reduceDIte]

/-- Termination step of `syncValidateAux` at a fixed point of `syncGrowStep`. -/
theorem syncValidateAux_eq_self [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : GraphCSSCode V E F} {σ : Finset V} {H : Finset (HalfEdge G)}
    (hnot : ¬ H.card < (G.syncGrowStep H σ).card) :
    G.syncValidateAux σ H = H := by
  rw [syncValidateAux]; simp only [hnot, ↓reduceDIte]

/-- Unfolding of `syncValidate` in terms of `syncValidateAux`. -/
theorem syncValidate_eq_aux [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (ε₀ : Finset E) (σ : Finset V) :
    G.syncValidate ε₀ σ = G.syncValidateAux σ (G.fullHalfEdges ε₀) := by rfl

/-- Joint invariant for `syncValidateAux`: preserves `G.fullHalfEdges ε₀ ⊆ H`,
`HasBoundedForest`, and terminates with `AllHalfClustersEven`. -/
theorem syncValidateAux_spec [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : GraphCSSCode V E F} {ε₀ err : Finset E} {H : Finset (HalfEdge G)} {isOddRound : Bool}
    (hinit : G.fullHalfEdges ε₀ ⊆ H)
    (hBF : G.HasBoundedForest ε₀ err H)
    (hBP : G.BipartiteFrontier H (G.syndromeSet err) isOddRound) :
    let Hfin := G.syncValidateAux (G.syndromeSet err) H
    G.fullHalfEdges ε₀ ⊆ Hfin ∧
    G.HasBoundedForest ε₀ err Hfin ∧
    G.AllHalfClustersEven Hfin (G.syndromeSet err) := by
  suffices haux : ∀ k (H : Finset (HalfEdge G)) (b : Bool),
      Fintype.card (HalfEdge G) - H.card = k →
      G.fullHalfEdges ε₀ ⊆ H → G.HasBoundedForest ε₀ err H →
      G.BipartiteFrontier H (G.syndromeSet err) b →
      let Hfin := G.syncValidateAux (G.syndromeSet err) H
      G.fullHalfEdges ε₀ ⊆ Hfin ∧ G.HasBoundedForest ε₀ err Hfin ∧
        G.AllHalfClustersEven Hfin (G.syndromeSet err) from
    haux _ H isOddRound rfl hinit hBF hBP
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H b hk hinit hBF hBP
    let H' := G.syncGrowStep H (G.syndromeSet err)
    by_cases hgt : H.card < H'.card
    · rw [syncValidateAux_eq_of_lt hgt]
      have hlt : Fintype.card (HalfEdge G) - H'.card < k := by
        have hle : H'.card ≤ Fintype.card (HalfEdge G) := Finset.card_le_univ H'
        omega
      exact ih _ hlt H' (!b) rfl (hinit.trans (G.subset_growHalfEdges H _))
        (hasBoundedForest_syncGrowStep hinit hBF hBP) (bipartiteFrontier_syncGrowStep hBP)
    · rw [syncValidateAux_eq_self hgt]
      refine ⟨hinit, hBF, fun x => ?_⟩
      by_contra hne
      have hodd : Odd (G.clusterSyndrome H (G.syndromeSet err) x).card :=
        Nat.not_even_iff_odd.mp hne
      obtain ⟨h, _, hh_notH, hinc⟩ := exists_uncovered_error_halfEdge_of_odd hinit hodd
      have hh_H' : h ∈ H' := by
        rw [show H' = G.growHalfEdges H (G.oddClusterNodes H (G.syndromeSet err)) from rfl,
          mem_growHalfEdges_iff]
        right
        rcases hinc with hv | he
        · left; rw [mem_oddClusterNodes_iff, ← clusterSyndrome_eq_of_reachable hv]; exact hodd
        · right; rw [mem_oddClusterNodes_iff, ← clusterSyndrome_eq_of_reachable he]; exact hodd
      have hssub : H ⊂ H' := Finset.ssubset_iff_subset_ne.mpr
        ⟨G.subset_growHalfEdges H _, fun heq => hh_notH (heq ▸ hh_H')⟩
      exact hgt (Finset.card_lt_card hssub)

/-- `syncValidate` terminates with `HasBoundedForest` and all clusters even. -/
theorem syncValidate_spec [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (ε₀ err : Finset E) :
    let Hfin := G.syncValidate ε₀ (G.syndromeSet err)
    G.fullHalfEdges ε₀ ⊆ Hfin ∧
    G.HasBoundedForest ε₀ err Hfin ∧
    G.AllHalfClustersEven Hfin (G.syndromeSet err) :=
  syncValidateAux_spec (Finset.Subset.refl _) (G.hasBoundedForest_init ε₀ err)
    (G.bipartiteFrontier_init ε₀ (G.syndromeSet err))

/-- Algorithm 1 always produces a valid correction whose syndrome matches `G.syndromeSet err`. -/
theorem naiveUFDecoder_syndrome [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (ε₀ err : Finset E) :
    G.syndromeSet (G.naiveUFDecoder ε₀ (G.syndromeSet err)) = G.syndromeSet err :=
  peelingDecoder_syndrome
    (allClustersEven_fullEdges_of_allHalfClustersEven (G.syncValidate_spec ε₀ err).2.2)

end GraphCSSCode

end Papers.arxiv_1709_06218

