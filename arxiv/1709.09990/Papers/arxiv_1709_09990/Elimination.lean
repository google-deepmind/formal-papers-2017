module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom C. van der Zanden, Hans L. Bodlaender,
   "Computing Treewidth on the GPU", arXiv:1709.09990, https://arxiv.org/abs/1709.09990.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Elimination Orderings, Vertex Elimination Confluence, and Treewidth Equivalence

This module formalizes the preliminaries of Tom C. van der Zanden and Hans L. Bodlaender,
"Computing Treewidth on the GPU" (`arXiv:1709.09990`, Sections 1 and 2, `main.tex:89-103`):

- The reachability set `elimReachable G S v` corresponding to
  $Q(S, v) = \{u \in V \setminus S \mid \text{there is a path } v, p_1, \ldots, p_m, u
  \text{ with } p_1, \ldots, p_m \in S\}$ (`main.tex:101`).
- Single-vertex elimination `elimStepGraph G v` (removing `v` and turning its neighborhood into a
  clique), sequential list elimination `elimFold G L`, and the remaining graph `elimGraph G S` on
  `{x : V // x ∉ S}`.
- **Order-independence / confluence of vertex elimination** (`main.tex:89`): eliminating a set `S`
  in any order produces the same intermediate graph `elimGraph G S`, and the degree of `v ∉ S` in
  `elimGraph G S` equals `|Q(S, v)|`.
- **Elimination-ordering characterization of treewidth** (`main.tex:101-103`):
  `G.treewidth ≤ k` if and only if there exists an elimination ordering
  `σ : Fin (Fintype.card V) ≃ V` with `elimWidth G σ ≤ k`, and
  `G.treewidth` equals the minimum of `elimWidth G σ` over all permutations `σ`.
- **Suffix treewidth law** (`main.tex:173-175`): extending a prefix `S` to a width-`≤ k` ordering
  implies `(elimGraph G S).treewidth ≤ k`.

## Main definitions

- `Papers.arxiv_1709_09990.elimReachable`
- `Papers.arxiv_1709_09990.elimReachableFinset`, `Papers.arxiv_1709_09990.elimDeg`
- `Papers.arxiv_1709_09990.elimStepGraph`, `Papers.arxiv_1709_09990.elimFold`,
  `Papers.arxiv_1709_09990.elimGraph`
- `Papers.arxiv_1709_09990.prefixSet`, `Papers.arxiv_1709_09990.elimWidth`,
  `Papers.arxiv_1709_09990.fillInGraph`

## Main results

- `Papers.arxiv_1709_09990.mem_elimReachable_iff_exists_isPath`
- `Papers.arxiv_1709_09990.elimStepGraph_comm`,
  `Papers.arxiv_1709_09990.elimFold_eq_of_mem_iff`,
  `Papers.arxiv_1709_09990.elimFold_adj_iff`
- `Papers.arxiv_1709_09990.degree_elimGraph_eq_elimDeg`
- `Papers.arxiv_1709_09990.treewidth_le_iff_exists_elimOrdering`,
  `Papers.arxiv_1709_09990.exists_elimOrdering_eq_treewidth`,
  `Papers.arxiv_1709_09990.treewidth_le_elimWidth`
- `Papers.arxiv_1709_09990.elimGraph_treewidth_le_of_prefix_extension`
-/

public section

namespace Papers.arxiv_1709_09990

open SimpleGraph

section ReachableAndElimination

variable {V : Type*}

/-- The elimination-reachability set `Q(S, v)` of `main.tex:101`: vertices `u ∉ S` distinct from
`v` reachable from `v` in `G` by a walk whose internal vertices lie in `S`. -/
def elimReachable (G : SimpleGraph V) (S : Set V) (v : V) : Set V :=
  {u : V | u ∉ S ∧ u ≠ v ∧ ∃ p : G.Walk v u, ∀ w ∈ p.support, w = v ∨ w = u ∨ w ∈ S}

/-- Membership characterization for `elimReachable`. -/
theorem mem_elimReachable_iff {G : SimpleGraph V} {S : Set V} {v u : V} :
    u ∈ elimReachable G S v ↔
      u ∉ S ∧ u ≠ v ∧ ∃ p : G.Walk v u, ∀ w ∈ p.support, w = v ∨ w = u ∨ w ∈ S := by
  rfl

/-- Path characterization of `elimReachable`: `u ∈ Q(S, v)` iff `u ∉ S`, `u ≠ v`, and there is a
simple path from `v` to `u` whose strictly internal vertices all belong to `S`. -/
theorem mem_elimReachable_iff_exists_isPath {G : SimpleGraph V} {S : Set V} {v u : V} :
    u ∈ elimReachable G S v ↔
      u ∉ S ∧ u ≠ v ∧ ∃ p : G.Walk v u, p.IsPath ∧
        ∀ w ∈ p.support, w ≠ v → w ≠ u → w ∈ S := by
  classical
  constructor
  · rintro ⟨huS, huv, p, hp⟩
    refine ⟨huS, huv, p.bypass, p.bypass_isPath, fun w hw hwv hwu ↦ ?_⟩
    rcases hp w (p.support_bypass_subset_support hw) with rfl | rfl | hwS
    · exact (hwv rfl).elim
    · exact (hwu rfl).elim
    · exact hwS
  · rintro ⟨huS, huv, p, _, hp⟩
    refine ⟨huS, huv, p, fun w hw ↦ ?_⟩
    by_cases hwv : w = v
    · exact .inl hwv
    · by_cases hwu : w = u
      · exact .inr (.inl hwu)
      · exact .inr (.inr (hp w hw hwv hwu))

/-- Symmetry of `elimReachable` on vertices outside `S`. -/
theorem elimReachable_symm {G : SimpleGraph V} {S : Set V} {u v : V}
    (hv : v ∉ S) (hu : u ∈ elimReachable G S v) : v ∈ elimReachable G S u := by
  rcases hu with ⟨_, huv, p, hp⟩
  refine ⟨hv, huv.symm, p.reverse, fun w hw ↦ ?_⟩
  rw [Walk.support_reverse, List.mem_reverse] at hw
  rcases hp w hw with rfl | rfl | hwS
  · exact .inr (.inl rfl)
  · exact .inl rfl
  · exact .inr (.inr hwS)

/-- Adjacent vertices outside `S` belong to each other's `elimReachable` set. -/
theorem mem_elimReachable_of_adj {G : SimpleGraph V} {S : Set V} {v u : V}
    (hu : u ∉ S) (hadj : G.Adj v u) : u ∈ elimReachable G S v := by
  refine ⟨hu, hadj.ne.symm, .cons hadj .nil, fun w hw ↦ ?_⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
  exact hw.elim .inl (fun h ↦ .inr (.inl h))

/-- Monotonicity of `elimReachable` in the graph `G`. -/
theorem elimReachable_mono_graph {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {S : Set V} {v : V} :
    elimReachable G₁ S v ⊆ elimReachable G₂ S v := by
  rintro u ⟨huS, huv, p, hp⟩
  refine ⟨huS, huv, p.map (Hom.ofLE hle), fun w hw ↦ ?_⟩
  rw [Walk.support_map] at hw
  rcases List.mem_map.mp hw with ⟨z, hz, rfl⟩
  exact hp z hz

/-- When `S = ∅`, `elimReachable G ∅ v` is precisely the neighborhood `G.neighborSet v`. -/
@[simp]
theorem elimReachable_empty (G : SimpleGraph V) (v : V) :
    elimReachable G ∅ v = G.neighborSet v := by
  ext u
  constructor
  · rintro ⟨_, huv, p, hp⟩
    classical
    have hq_path : p.bypass.IsPath := p.bypass_isPath
    have hq_supp : ∀ w ∈ p.bypass.support, w = v ∨ w = u := fun w hw ↦ by
      rcases hp w (p.support_bypass_subset_support hw) with h | h | h
      · exact .inl h
      · exact .inr h
      · exact h.elim
    revert hq_path hq_supp
    generalize p.bypass = q
    intro hq_path hq_supp
    cases q with
    | nil => exact (huv rfl).elim
    | @cons _ w _ hadj q' =>
      cases q' with
      | nil => exact hadj
      | @cons _ z _ hadj' q'' =>
        have hw_mem : w ∈ (Walk.cons hadj (Walk.cons hadj' q'')).support := by
          simp [Walk.support_cons]
        rcases hq_supp w hw_mem with hwv | hwu
        · exact (hadj.ne hwv.symm).elim
        · have hnd := hq_path.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          have hw_in : w ∈ q''.support := hwu.symm ▸ Walk.end_mem_support q''
          exact (hnd.2.1 hw_in).elim
  · intro hadj
    exact mem_elimReachable_of_adj (Set.notMem_empty u) hadj

/-- Single-vertex elimination `elimStepGraph G v` on `V`: deletes all edges incident to `v` and
turns `G.neighborSet v` into a clique (`main.tex:89, 103`). -/
def elimStepGraph (G : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj x y := x ≠ v ∧ y ≠ v ∧ (G.Adj x y ∨ (x ≠ y ∧ G.Adj x v ∧ G.Adj y v))
  symm := ⟨fun _ _ ⟨hx, hy, h⟩ ↦ ⟨hy, hx, h.elim (fun ha ↦ .inl ha.symm)
    (fun ⟨hne, hxv, hyv⟩ ↦ .inr ⟨hne.symm, hyv, hxv⟩)⟩⟩
  loopless := ⟨fun x ⟨_, _, h⟩ ↦ h.elim (G.loopless.irrefl x) (fun ⟨hne, _, _⟩ ↦ hne rfl)⟩

/-- Adjacency characterization of `elimStepGraph`. -/
theorem elimStepGraph_adj {G : SimpleGraph V} {v x y : V} :
    (elimStepGraph G v).Adj x y ↔
      x ≠ v ∧ y ≠ v ∧ (G.Adj x y ∨ (x ≠ y ∧ G.Adj x v ∧ G.Adj y v)) := by
  rfl

/-- Sequential elimination of a list of vertices `L` from `G` by folding `elimStepGraph`. -/
def elimFold (G : SimpleGraph V) (L : List V) : SimpleGraph V :=
  L.foldl elimStepGraph G

/-- Eliminating the empty list leaves `G` unchanged. -/
@[simp]
theorem elimFold_nil (G : SimpleGraph V) : elimFold G [] = G := by rfl

/-- Eliminating `v :: L` eliminates `v` first and then `L`. -/
@[simp]
theorem elimFold_cons (G : SimpleGraph V) (v : V) (L : List V) :
    elimFold G (v :: L) = elimFold (elimStepGraph G v) L := by rfl

/-- Appending two elimination lists composes sequential elimination. -/
theorem elimFold_append (G : SimpleGraph V) (L₁ L₂ : List V) :
    elimFold G (L₁ ++ L₂) = elimFold (elimFold G L₁) L₂ :=
  List.foldl_append

/-- Exact adjacency characterization of sequential vertex elimination `elimFold G L`: two vertices
are adjacent after eliminating `L` iff neither lies in `L` and one is in `Q(L, ·)` of the other. -/
theorem elimFold_adj_iff (G : SimpleGraph V) (L : List V) {x y : V} :
    (elimFold G L).Adj x y ↔ x ∉ L ∧ y ∉ L ∧ y ∈ elimReachable G {z | z ∈ L} x := by
  induction L using List.reverseRecOn generalizing x y with
  | nil =>
    simp only [elimFold_nil, List.not_mem_nil, not_false_eq_true, true_and]
    change G.Adj x y ↔ y ∈ elimReachable G ∅ x
    rw [elimReachable_empty, mem_neighborSet]
  | append_singleton L v ih =>
    rw [elimFold_append]
    change (elimStepGraph (elimFold G L) v).Adj x y ↔ _
    rw [elimStepGraph_adj]
    constructor
    · rintro ⟨hxv, hyv, hxy | ⟨hne, hxv_adj, hyv_adj⟩⟩
      · obtain ⟨hxL, hyL, _, hne, p, hp⟩ := (ih (x := x) (y := y)).mp hxy
        refine ⟨by simp [hxL, hxv], by simp [hyL, hyv], by simp [hyL, hyv], hne, p, fun w hw ↦ ?_⟩
        rcases hp w hw with rfl | rfl | hwL
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (List.mem_append_left [v] hwL))
      · obtain ⟨hxL, _, _, _, p₁, hp₁⟩ := (ih (x := x) (y := v)).mp hxv_adj
        obtain ⟨hyL, _, _, _, p₂, hp₂⟩ := (ih (x := y) (y := v)).mp hyv_adj
        refine ⟨by simp [hxL, hxv], by simp [hyL, hyv], by simp [hyL, hyv], hne.symm,
          p₁.append p₂.reverse, fun w hw ↦ ?_⟩
        rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
        rcases hw with hw₁ | hw₂
        · rcases hp₁ w hw₁ with rfl | rfl | hwL
          · exact .inl rfl
          · exact .inr (.inr (List.mem_append_right L (List.mem_singleton_self w)))
          · exact .inr (.inr (List.mem_append_left [v] hwL))
        · rcases hp₂ w hw₂ with rfl | rfl | hwL
          · exact .inr (.inl rfl)
          · exact .inr (.inr (List.mem_append_right L (List.mem_singleton_self w)))
          · exact .inr (.inr (List.mem_append_left [v] hwL))
    · rintro ⟨hxLv, hyLv, _, hne, p, hp⟩
      simp only [List.mem_append, List.mem_singleton, not_or] at hxLv hyLv
      refine ⟨hxLv.2, hyLv.2, ?_⟩
      classical
      let q := p.bypass
      have hq_path : q.IsPath := p.bypass_isPath
      have hq_supp : ∀ w ∈ q.support, w = x ∨ w = y ∨ w ∈ L ∨ w = v := fun w hw ↦ by
        rcases hp w (p.support_bypass_subset_support hw) with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton] at h
          exact .inr (.inr h)
      by_cases hvq : v ∈ q.support
      · by_cases hvL : v ∈ L
        · left
          refine (ih (x := x) (y := y)).mpr ⟨hxLv.1, hyLv.1, hyLv.1, hne, q, fun w hw ↦ ?_⟩
          rcases hq_supp w hw with h | h | h | rfl
          exacts [.inl h, .inr (.inl h), .inr (.inr h), .inr (.inr hvL)]
        · right
          refine ⟨hne.symm, ?_, ?_⟩
          · refine (ih (x := x) (y := v)).mpr ⟨hxLv.1, hvL, hvL, Ne.symm hxLv.2, q.takeUntil v hvq,
              fun w hw ↦ ?_⟩
            have hwq := q.support_takeUntil_subset_support hvq hw
            rcases hq_supp w hwq with rfl | hwy | hwL | rfl
            · exact .inl rfl
            · exfalso
              exact Walk.endpoint_notMem_support_takeUntil hq_path hvq hyLv.2 (hwy ▸ hw)
            · exact .inr (.inr hwL)
            · exact .inr (.inl rfl)
          · refine (ih (x := y) (y := v)).mpr ⟨hyLv.1, hvL, hvL, Ne.symm hyLv.2,
              (q.dropUntil v hvq).reverse, fun w hw ↦ ?_⟩
            rw [Walk.support_reverse, List.mem_reverse] at hw
            have hwq := (q.isSubwalk_dropUntil hvq).support_subset hw
            rcases hq_supp w hwq with hwx | rfl | hwL | rfl
            · exfalso
              have htake_eq : q = (q.takeUntil v hvq).append (q.dropUntil v hvq) :=
                (q.take_spec hvq).symm
              have htail : x ∈ (q.dropUntil v hvq).support.tail := by
                have hx_mem : x ∈ (q.dropUntil v hvq).support := hwx ▸ hw
                have hcons := (q.dropUntil v hvq).cons_tail_support
                rw [← hcons, List.mem_cons] at hx_mem
                exact hx_mem.resolve_left hxLv.2
              have hpath' : ((q.takeUntil v hvq).append (q.dropUntil v hvq)).IsPath :=
                htake_eq ▸ hq_path
              rw [Walk.isPath_append] at hpath'
              exact hpath'.2.2 (Walk.start_mem_support _) htail
            · exact .inl rfl
            · exact .inr (.inr hwL)
            · exact .inr (.inl rfl)
      · left
        refine (ih (x := x) (y := y)).mpr ⟨hxLv.1, hyLv.1, hyLv.1, hne, q, fun w hw ↦ ?_⟩
        rcases hq_supp w hw with h | h | h | rfl
        exacts [.inl h, .inr (.inl h), .inr (.inr h), (hvq hw).elim]

/-- **Order-independence (confluence) of vertex elimination (`main.tex:89`)**: eliminating two
lists of vertices with the same underlying set produces the exact same intermediate graph. -/
theorem elimFold_eq_of_mem_iff (G : SimpleGraph V) {L₁ L₂ : List V}
    (h : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : elimFold G L₁ = elimFold G L₂ := by
  ext x y
  rw [elimFold_adj_iff, elimFold_adj_iff]
  have hset : ({z | z ∈ L₁} : Set V) = {z | z ∈ L₂} := Set.ext h
  rw [hset]
  simp only [h]

/-- Single-vertex eliminations commute: eliminating `u` then `v` equals eliminating `v` then `u`. -/
theorem elimStepGraph_comm (G : SimpleGraph V) (u v : V) :
    elimStepGraph (elimStepGraph G u) v = elimStepGraph (elimStepGraph G v) u := by
  change elimFold G [u, v] = elimFold G [v, u]
  exact elimFold_eq_of_mem_iff G (fun x ↦ by simp [or_comm])

/-- The intermediate graph `elimGraph G S` on `{x : V // x ∉ S}` remaining after eliminating the
vertex set `S` from `G` (`main.tex:89, 103, 175`). -/
def elimGraph (G : SimpleGraph V) (S : Set V) : SimpleGraph {x : V // x ∉ S} where
  Adj x y := y.1 ∈ elimReachable G S x.1
  symm := ⟨fun x _ hxy ↦ elimReachable_symm x.2 hxy⟩
  loopless := ⟨fun _ h ↦ h.2.1 rfl⟩

/-- Adjacency characterization of `elimGraph`. -/
theorem elimGraph_adj {G : SimpleGraph V} {S : Set V} {x y : {x : V // x ∉ S}} :
    (elimGraph G S).Adj x y ↔ y.1 ∈ elimReachable G S x.1 := by
  rfl

/-- Inducing `elimFold G L` on the uneliminated vertices `{x | x ∉ L}` coincides with
`elimGraph G {x | x ∈ L}`. -/
theorem elimFold_induce_eq_elimGraph (G : SimpleGraph V) (L : List V) :
    (elimFold G L).induce {x | x ∉ L} = elimGraph G {x | x ∈ L} := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp only [induce_adj, elimFold_adj_iff, elimGraph_adj]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hx, hy, h⟩⟩

/-- Eliminating `∅` yields a graph canonically isomorphic to `G`. -/
def elimGraphEmptyIso (G : SimpleGraph V) : elimGraph G ∅ ≃g G where
  toEquiv := Equiv.subtypeUnivEquiv (fun _ ↦ Set.notMem_empty _)
  map_rel_iff' := by
    intro ⟨x, _⟩ ⟨y, _⟩
    simp only [elimGraph_adj, elimReachable_empty, mem_neighborSet,
      Equiv.subtypeUnivEquiv_apply]

private lemma elimGraph_walk_to_base {G : SimpleGraph V} {S : Set V} {U : Set {u : V // u ∉ S}}
    {x z : {u : V // u ∉ S}} (p : (elimGraph G S).Walk x z) (hp : ∀ w ∈ p.support, w ∈ U) :
    ∃ r : G.Walk x.1 z.1, ∀ w ∈ r.support, w ∈ S ∨ ∃ u ∈ U, u.1 = w := by
  induction p with
  | nil =>
    exact ⟨.nil, fun w hw ↦ by
      simp only [Walk.support_nil, List.mem_singleton] at hw
      exact .inr ⟨_, hp _ (by simp), hw.symm⟩⟩
  | @cons x y z hxy q ih =>
    obtain ⟨r₁, hr₁⟩ := hxy.2.2
    obtain ⟨r₂, hr₂⟩ := ih (fun w hw ↦ hp w (by simp [hw]))
    refine ⟨r₁.append r₂, fun w hw ↦ ?_⟩
    rw [Walk.mem_support_append_iff] at hw
    rcases hw with hw₁ | hw₂
    · rcases hr₁ w hw₁ with rfl | rfl | hwS
      · exact .inr ⟨x, hp x (by simp), rfl⟩
      · exact .inr ⟨y, hp y (by simp), rfl⟩
      · exact .inl hwS
    · exact hr₂ w hw₂

private lemma base_walk_to_elimGraph {G : SimpleGraph V} {S : Set V} {U : Set {u : V // u ∉ S}} :
    ∀ n : ℕ, ∀ {x y : {u : V // u ∉ S}}, x ∈ U → y ∈ U → ∀ (r : G.Walk x.1 y.1),
      r.length = n → (∀ w ∈ r.support, w ∈ S ∨ ∃ u ∈ U, u.1 = w) →
      ∃ p : (elimGraph G S).Walk x y, ∀ w ∈ p.support, w ∈ U := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x y hxU hyU r hrlen hr
    classical
    by_cases h0 : r.length = 0
    · have hxy_val : x.1 = y.1 := Walk.eq_of_length_eq_zero h0
      have hxy : x = y := Subtype.ext hxy_val
      subst hxy
      exact ⟨.nil, fun w hw ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hw
        exact hw ▸ hxU⟩
    · have hex : ∃ j, 1 ≤ j ∧ j ≤ r.length ∧ r.getVert j ∉ S :=
        ⟨r.length, by omega, le_rfl, by simpa using y.2⟩
      let j := Nat.find hex
      have hj : 1 ≤ j ∧ j ≤ r.length ∧ r.getVert j ∉ S := Nat.find_spec hex
      let z : {u : V // u ∉ S} := ⟨r.getVert j, hj.2.2⟩
      have hzU : z ∈ U := by
        rcases hr z.1 (r.getVert_mem_support j) with hS | ⟨u, huU, huz⟩
        · exact (z.2 hS).elim
        · have : u = z := Subtype.ext huz
          exact this ▸ huU
      let r₂ : G.Walk z.1 y.1 := (r.drop j).copy rfl rfl
      have hr₂_len : r₂.length < n := by
        simp only [r₂, Walk.length_copy, Walk.drop_length]; omega
      have hr₂_supp : ∀ w ∈ r₂.support, w ∈ S ∨ ∃ u ∈ U, u.1 = w := fun w hw ↦ by
        have hw' : w ∈ (r.drop j).support := by simpa [r₂] using hw
        exact hr w ((r.isSubwalk_drop j).support_subset hw')
      obtain ⟨q, hq⟩ := ih r₂.length hr₂_len hzU hyU r₂ rfl hr₂_supp
      by_cases hzx : z = x
      · exact ⟨q.copy hzx rfl, fun w hw ↦ hq w (by simpa using hw)⟩
      · have hadj : (elimGraph G S).Adj x z := by
          refine ⟨z.2, fun h ↦ hzx (Subtype.ext h), (r.take j).copy rfl rfl, fun w hw ↦ ?_⟩
          have hw' : w ∈ (r.take j).support := by simpa using hw
          obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hw'
          have htake_len : (r.take j).length = j := by
            rw [Walk.take_length]; exact Nat.min_eq_left hj.2.1
          have hi_val : w = r.getVert i := by
            rw [← hi_eq, Walk.take_getVert, inf_eq_right.mpr (by omega)]
          by_cases hi0 : i = 0
          · left; rw [hi_val, hi0, Walk.getVert_zero]
          · by_cases hij : i = j
            · right; left; rw [hi_val, hij]
            · right; right
              by_contra hwS
              have := Nat.find_min hex (show i < j by omega)
              exact this ⟨by omega, by omega, hi_val ▸ hwS⟩
        refine ⟨.cons hadj q, fun w hw ↦ ?_⟩
        simp only [Walk.support_cons, List.mem_cons] at hw
        exact hw.elim (fun h ↦ h ▸ hxU) (hq w)

/-- **Iterated elimination isomorphism**: eliminating `T` from `elimGraph G S` produces a graph
canonically isomorphic to `elimGraph G (S ∪ Subtype.val '' T)`. -/
def elimGraphUnionIso (G : SimpleGraph V) (S : Set V) (T : Set {x : V // x ∉ S}) :
    elimGraph (elimGraph G S) T ≃g elimGraph G (S ∪ Subtype.val '' T) where
  toEquiv :=
    { toFun := fun ⟨⟨x, hxS⟩, hxT⟩ ↦ ⟨x, by
        rintro (h | ⟨⟨y, hyS⟩, hyT, rfl⟩)
        · exact hxS h
        · exact hxT hyT⟩
      invFun := fun ⟨x, hx⟩ ↦
        ⟨⟨x, fun h ↦ hx (.inl h)⟩, fun h ↦ hx (.inr ⟨⟨x, fun h' ↦ hx (.inl h')⟩, h, rfl⟩)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  map_rel_iff' := by
    intro ⟨a, haT⟩ ⟨b, hbT⟩
    simp only [elimGraph_adj, Equiv.coe_fn_mk]
    let U : Set {u : V // u ∉ S} := {a, b} ∪ T
    have haU : a ∈ U := .inl (.inl rfl)
    have hbU : b ∈ U := .inl (.inr rfl)
    constructor
    · rintro ⟨_, hne, r, hr⟩
      have hrU : ∀ w ∈ r.support, w ∈ S ∨ ∃ u ∈ U, u.1 = w := fun w hw ↦ by
        rcases hr w hw with rfl | rfl | (hwS | ⟨u, huT, rfl⟩)
        · exact .inr ⟨a, haU, rfl⟩
        · exact .inr ⟨b, hbU, rfl⟩
        · exact .inl hwS
        · exact .inr ⟨u, .inr huT, rfl⟩
      obtain ⟨p, hp⟩ := base_walk_to_elimGraph r.length haU hbU r rfl hrU
      refine ⟨hbT, fun h ↦ hne (congrArg Subtype.val h), p, fun w hw ↦ ?_⟩
      rcases hp w hw with (rfl | rfl) | hwT
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr hwT)
    · rintro ⟨_, hne, p, hp⟩
      have hpU : ∀ w ∈ p.support, w ∈ U := fun w hw ↦ by
        rcases hp w hw with rfl | rfl | hwT
        · exact haU
        · exact hbU
        · exact .inr hwT
      obtain ⟨r, hr⟩ := elimGraph_walk_to_base p hpU
      refine ⟨by rintro (h | ⟨u, huT, hu⟩); exacts [b.2 h, hbT (Subtype.ext hu ▸ huT)],
        fun h ↦ hne (Subtype.ext h), r, fun w hw ↦ ?_⟩
      rcases hr w hw with hwS | ⟨u, huU, rfl⟩
      · exact .inr (.inr (.inl hwS))
      · rcases huU with (rfl | rfl) | huT
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inr ⟨u, huT, rfl⟩))

end ReachableAndElimination

section FiniteDegree

variable {V : Type*} [Fintype V]

/-- Finite version of `Q(S, v)`: the `Finset` of vertices in `elimReachable G (S : Set V) v`. -/
noncomputable def elimReachableFinset (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u ↦ u ∈ elimReachable G (S : Set V) v)

/-- Membership characterization for `elimReachableFinset`. -/
theorem mem_elimReachableFinset {G : SimpleGraph V} {S : Finset V} {v u : V} :
    u ∈ elimReachableFinset G S v ↔ u ∈ elimReachable G (S : Set V) v := by
  classical
  simp [elimReachableFinset]

/-- The elimination degree `|Q(S, v)|` of `v` after eliminating `S` (`main.tex:101, 123`). -/
noncomputable def elimDeg (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ :=
  (elimReachableFinset G S v).card

/-- Cardinality characterization of `elimReachableFinset`. -/
theorem card_elimReachableFinset (G : SimpleGraph V) (S : Finset V) (v : V) :
    (elimReachableFinset G S v).card = elimDeg G S v := by rfl

/-- Every vertex in `elimReachableFinset G S v` lies outside `insert v S`. -/
theorem elimReachableFinset_subset_sdiff_insert (G : SimpleGraph V) (S : Finset V) (v : V)
    [DecidableEq V] :
    elimReachableFinset G S v ⊆ Finset.univ \ insert v S := by
  intro u hu
  rw [mem_elimReachableFinset] at hu
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, not_or]
  exact ⟨hu.2.1, hu.1⟩

/-- Upper bound `|Q(S, v)| ≤ |V \ S| - 1` whenever `v ∉ S`. -/
theorem elimDeg_le_card_sdiff_sub_one (G : SimpleGraph V) (S : Finset V) {v : V} (hv : v ∉ S) :
    elimDeg G S v ≤ Fintype.card V - S.card - 1 := by
  classical
  have hsub := elimReachableFinset_subset_sdiff_insert G S v
  have hle := Finset.card_le_card hsub
  have hcard : (Finset.univ \ insert v S).card = Fintype.card V - (S.card + 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_insert_of_notMem hv]
  rw [elimDeg]
  omega

/-- Monotonicity of `elimDeg` in the graph `G`. -/
theorem elimDeg_mono_graph {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (S : Finset V) (v : V) :
    elimDeg G₁ S v ≤ elimDeg G₂ S v := by
  apply Finset.card_le_card
  intro u hu
  rw [mem_elimReachableFinset] at hu ⊢
  exact elimReachable_mono_graph hle hu

/-- When `S = ∅`, `elimDeg G ∅ v` equals `G.degree v`. -/
theorem elimDeg_empty (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    elimDeg G ∅ v = G.degree v := by
  rw [elimDeg, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext u
  simp [mem_elimReachableFinset]

/-- The degree of `v ∉ S` in the eliminated graph `elimGraph G (S : Set V)` equals
`elimDeg G S v = |Q(S, v)|` (`main.tex:103, 123`). -/
theorem degree_elimGraph_eq_elimDeg (G : SimpleGraph V) (S : Finset V) [DecidableEq V]
    [DecidableRel (elimGraph G (S : Set V)).Adj]
    (v : {x : V // x ∉ (S : Set V)}) :
    (elimGraph G (S : Set V)).degree v = elimDeg G S v.1 := by
  rw [← (elimGraph G (S : Set V)).card_neighborFinset_eq_degree, elimDeg]
  refine Finset.card_bij (fun (w : {x : V // x ∉ (S : Set V)}) _ ↦ w.1) ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset, elimGraph_adj] at hw
    exact mem_elimReachableFinset.mpr hw
  · intro w₁ _ w₂ _ h
    exact Subtype.ext h
  · intro u hu
    rw [mem_elimReachableFinset] at hu
    exact ⟨⟨u, hu.1⟩, by rw [mem_neighborFinset, elimGraph_adj]; exact hu, rfl⟩

end FiniteDegree

section EliminationOrderingAndTreewidth

variable {V : Type*}

/-- The prefix set `{u : V | σ.symm u < i}` of vertices eliminated strictly before step `i`
under elimination ordering `σ : Fin n ≃ V` (`main.tex:101`). -/
noncomputable def prefixSet {n : ℕ} (σ : Fin n ≃ V) (i : Fin n) : Finset V := by
  classical
  exact (Finset.univ.filter (· < i)).image σ

/-- Membership characterization for `prefixSet`. -/
theorem mem_prefixSet_iff {n : ℕ} {σ : Fin n ≃ V} {i : Fin n} {u : V} :
    u ∈ prefixSet σ i ↔ σ.symm u < i := by
  classical
  simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa using hj
  · intro h
    exact ⟨σ.symm u, h, σ.apply_symm_apply u⟩

/-- Cardinality of `prefixSet σ i` equals `i.val`. -/
theorem card_prefixSet {n : ℕ} (σ : Fin n ≃ V) (i : Fin n) :
    (prefixSet σ i).card = i.val := by
  classical
  rw [prefixSet, Finset.card_image_of_injective _ σ.injective, ← Finset.card_range i.val]
  refine Finset.card_bij (fun (j : Fin n) _ ↦ j.val) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range]
    exact (Finset.mem_filter.mp hj).2
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro k hk
    rw [Finset.mem_range] at hk
    exact ⟨⟨k, lt_trans hk i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩

/-- The elimination width of ordering `σ : Fin n ≃ V` on `G`:
`max_{i : Fin n} |Q({u | σ⁻¹(u) < i}, σ i)|` (`main.tex:101`). -/
noncomputable def elimWidth [Fintype V] (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) : ℕ :=
  Finset.univ.sup (fun i : Fin n ↦ elimDeg G (prefixSet σ i) (σ i))

/-- Upper-bound characterization of `elimWidth`. -/
theorem elimWidth_le_iff [Fintype V] {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ V} {k : ℕ} :
    elimWidth G σ ≤ k ↔ ∀ i : Fin n, elimDeg G (prefixSet σ i) (σ i) ≤ k := by
  simp [elimWidth]

/-- The fill-in graph `fillInGraph G σ` obtained by adding all fill edges created during
elimination along `σ : Fin n ≃ V`: two vertices are adjacent iff the later vertex lies in
`Q(prefixSet σ i, σ i)` where `i` is the earlier index. -/
def fillInGraph (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) : SimpleGraph V where
  Adj u v :=
    (σ.symm u < σ.symm v ∧ v ∈ elimReachable G (prefixSet σ (σ.symm u) : Set V) u) ∨
    (σ.symm v < σ.symm u ∧ u ∈ elimReachable G (prefixSet σ (σ.symm v) : Set V) v)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h₁ ↦ lt_irrefl _ h₁.1) (fun h₂ ↦ lt_irrefl _ h₂.1)⟩

/-- `G` is a spanning subgraph of its fill-in graph `fillInGraph G σ`. -/
theorem le_fillInGraph (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) : G ≤ fillInGraph G σ := by
  intro u v hadj
  rcases lt_trichotomy (σ.symm u) (σ.symm v) with hlt | heq | hgt
  · left
    refine ⟨hlt, mem_elimReachable_of_adj ?_ hadj⟩
    simp only [Finset.mem_coe, mem_prefixSet_iff, not_lt]
    exact le_of_lt hlt
  · exact (hadj.ne (σ.symm.injective heq)).elim
  · right
    refine ⟨hgt, mem_elimReachable_of_adj ?_ hadj.symm⟩
    simp only [Finset.mem_coe, mem_prefixSet_iff, not_lt]
    exact le_of_lt hgt

/-- The ordering `σ` is a perfect elimination ordering of `fillInGraph G σ`. -/
theorem isPerfectElimination_fillInGraph (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) :
    (fillInGraph G σ).IsPerfectElimination σ := by
  intro i j k hij hik hjk hadj_j hadj_k
  have hj_reach : σ j ∈ elimReachable G (prefixSet σ i : Set V) (σ i) := by
    rcases hadj_j with ⟨_, h⟩ | ⟨hlt, _⟩
    · simpa using h
    · simp only [Equiv.symm_apply_apply] at hlt; exact (lt_asymm hij hlt).elim
  have hk_reach : σ k ∈ elimReachable G (prefixSet σ i : Set V) (σ i) := by
    rcases hadj_k with ⟨_, h⟩ | ⟨hlt, _⟩
    · simpa using h
    · simp only [Equiv.symm_apply_apply] at hlt; exact (lt_asymm hik hlt).elim
  obtain ⟨_, _, p₁, hp₁⟩ := hj_reach
  obtain ⟨_, _, p₂, hp₂⟩ := hk_reach
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · left
    refine ⟨by simpa using hlt, ?_⟩
    simp only [Equiv.symm_apply_apply]
    refine ⟨by simp [mem_prefixSet_iff, not_lt.mpr (le_of_lt hlt)], σ.injective.ne hjk.symm,
      p₁.reverse.append p₂, fun w hw ↦ ?_⟩
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
    rcases hw with hw₁ | hw₂
    · rcases hp₁ w hw₁ with rfl | rfl | hwS
      · exact .inr (.inr (by simp [mem_prefixSet_iff, hij]))
      · exact .inl rfl
      · simp only [Finset.mem_coe, mem_prefixSet_iff] at hwS ⊢
        exact .inr (.inr (hwS.trans hij))
    · rcases hp₂ w hw₂ with rfl | rfl | hwS
      · exact .inr (.inr (by simp [mem_prefixSet_iff, hij]))
      · exact .inr (.inl rfl)
      · simp only [Finset.mem_coe, mem_prefixSet_iff] at hwS ⊢
        exact .inr (.inr (hwS.trans hij))
  · right
    refine ⟨by simpa using hgt, ?_⟩
    simp only [Equiv.symm_apply_apply]
    refine ⟨by simp [mem_prefixSet_iff, not_lt.mpr (le_of_lt hgt)], σ.injective.ne hjk,
      p₂.reverse.append p₁, fun w hw ↦ ?_⟩
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
    rcases hw with hw₂ | hw₁
    · rcases hp₂ w hw₂ with rfl | rfl | hwS
      · exact .inr (.inr (by simp [mem_prefixSet_iff, hik]))
      · exact .inl rfl
      · simp only [Finset.mem_coe, mem_prefixSet_iff] at hwS ⊢
        exact .inr (.inr (hwS.trans hik))
    · rcases hp₁ w hw₁ with rfl | rfl | hwS
      · exact .inr (.inr (by simp [mem_prefixSet_iff, hik]))
      · exact .inr (.inl rfl)
      · simp only [Finset.mem_coe, mem_prefixSet_iff] at hwS ⊢
        exact .inr (.inr (hwS.trans hik))

/-- The fill-in graph `fillInGraph G σ` is chordal on finite vertex types. -/
theorem isChordal_fillInGraph [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) : (fillInGraph G σ).IsChordal :=
  isChordal_iff_exists_isPerfectElimination.mpr ⟨σ, isPerfectElimination_fillInGraph G σ⟩

/-- Every clique of `fillInGraph G σ` has cardinality at most `elimWidth G σ + 1`. -/
theorem cliqueNum_fillInGraph_le [Fintype V] (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) :
    (fillInGraph G σ).cliqueNum ≤ elimWidth G σ + 1 := by
  classical
  obtain ⟨C, hC⟩ := (fillInGraph G σ).exists_isNClique_cliqueNum
  rw [← hC.card_eq]
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  · let I : Finset (Fin n) := C.image σ.symm
    have hIne : I.Nonempty := hne.image σ.symm
    let i₀ := I.min' hIne
    obtain ⟨v₀, hv₀C, hv₀_eq⟩ := Finset.mem_image.mp (I.min'_mem hIne)
    have hσi₀ : σ i₀ = v₀ := by
      change σ (I.min' hIne) = v₀
      rw [← hv₀_eq, Equiv.apply_symm_apply]
    have hsub : C.erase v₀ ⊆ elimReachableFinset G (prefixSet σ i₀) (σ i₀) := by
      intro u hu
      obtain ⟨huv₀, huC⟩ := Finset.mem_erase.mp hu
      have hi₀_le : i₀ ≤ σ.symm u := I.min'_le _ (Finset.mem_image_of_mem _ huC)
      have hi₀_lt : i₀ < σ.symm u :=
        lt_of_le_of_ne hi₀_le fun h ↦ huv₀ (by rw [← hσi₀, h, Equiv.apply_symm_apply])
      have hadj : (fillInGraph G σ).Adj v₀ u := hC.isClique hv₀C huC huv₀.symm
      rw [mem_elimReachableFinset]
      rcases hadj with ⟨_, h⟩ | ⟨hlt, _⟩
      · simpa [hv₀_eq, hσi₀] using h
      · rw [hv₀_eq] at hlt; exact (lt_asymm hi₀_lt hlt).elim
    have hcard : C.card - 1 ≤ elimDeg G (prefixSet σ i₀) (σ i₀) := by
      rw [← Finset.card_erase_of_mem hv₀C, elimDeg]
      exact Finset.card_le_card hsub
    have hle_w : elimDeg G (prefixSet σ i₀) (σ i₀) ≤ elimWidth G σ :=
      Finset.le_sup (f := fun i : Fin n ↦ elimDeg G (prefixSet σ i) (σ i)) (Finset.mem_univ i₀)
    omega

private lemma adj_of_walk_below_peo {H : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ V}
    (hσ : H.IsPerfectElimination σ) (i : Fin n) :
    ∀ len : ℕ, ∀ {a b : V}, a ≠ b → i ≤ σ.symm a → i ≤ σ.symm b →
      ∀ q : H.Walk a b, q.length = len →
        (∀ w ∈ q.support, w = a ∨ w = b ∨ σ.symm w < i) → H.Adj a b := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro a b hab ha hb q hqlen hqsupp
    classical
    let p := q.bypass
    have hp_path : p.IsPath := q.bypass_isPath
    have hp_len : p.length ≤ len := hqlen ▸ q.length_bypass_le_length
    have hp_supp : ∀ w ∈ p.support, w = a ∨ w = b ∨ σ.symm w < i :=
      fun w hw ↦ hqsupp w (q.support_bypass_subset_support hw)
    by_cases h1 : p.length ≤ 1
    · revert h1
      cases p with
      | nil => exact fun _ ↦ (hab rfl).elim
      | @cons _ w _ hadj p' =>
        cases p' with
        | nil => exact fun _ ↦ hadj
        | cons _ _ => intro h1; simp at h1
    · have h2 : 2 ≤ p.length := by omega
      let idxs : Finset ℕ := Finset.Ico 1 p.length
      have hne : idxs.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      let ranks : Finset (Fin n) := idxs.image (fun r ↦ σ.symm (p.getVert r))
      have hrne : ranks.Nonempty := hne.image _
      let m := ranks.min' hrne
      obtain ⟨r, hr_mem, hr_eq⟩ := Finset.mem_image.mp (ranks.min'_mem hrne)
      obtain ⟨hr1, hr_lt⟩ := Finset.mem_Ico.mp hr_mem
      have hr_lt_i : σ.symm (p.getVert r) < i := by
        rcases hp_supp (p.getVert r) (p.getVert_mem_support r) with h_a | h_b | h_i
        · exfalso
          have h0 : p.getVert 0 = p.getVert r := p.getVert_zero.trans h_a.symm
          have := hp_path.getVert_injOn (by simp) (by simp; omega) h0
          omega
        · exfalso
          have hl : p.getVert r = p.getVert p.length := h_b.trans p.getVert_length.symm
          have := hp_path.getVert_injOn (by simp; omega) (by simp) hl
          omega
        · exact h_i
      have h_prev_gt : σ.symm (p.getVert r) < σ.symm (p.getVert (r - 1)) := by
        by_cases hr1eq : r - 1 = 0
        · rw [hr1eq, p.getVert_zero]; exact lt_of_lt_of_le hr_lt_i ha
        · have hmem : r - 1 ∈ idxs := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hle : σ.symm (p.getVert r) ≤ σ.symm (p.getVert (r - 1)) :=
            hr_eq.trans_le (ranks.min'_le _ (Finset.mem_image_of_mem _ hmem))
          refine lt_of_le_of_ne hle fun heq ↦ ?_
          have hveq : p.getVert r = p.getVert (r - 1) := σ.symm.injective heq
          have := hp_path.getVert_injOn (by simp; omega) (by simp; omega) hveq
          omega
      have h_next_gt : σ.symm (p.getVert r) < σ.symm (p.getVert (r + 1)) := by
        by_cases hreq : r + 1 = p.length
        · rw [hreq, p.getVert_length]; exact lt_of_lt_of_le hr_lt_i hb
        · have hmem : r + 1 ∈ idxs := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hle : σ.symm (p.getVert r) ≤ σ.symm (p.getVert (r + 1)) :=
            hr_eq.trans_le (ranks.min'_le _ (Finset.mem_image_of_mem _ hmem))
          refine lt_of_le_of_ne hle fun heq ↦ ?_
          have hveq : p.getVert r = p.getVert (r + 1) := σ.symm.injective heq
          have := hp_path.getVert_injOn (by simp; omega) (by simp; omega) hveq
          omega
      have hne_pn : σ.symm (p.getVert (r - 1)) ≠ σ.symm (p.getVert (r + 1)) := fun heq ↦ by
        have hveq : p.getVert (r - 1) = p.getVert (r + 1) := σ.symm.injective heq
        have := hp_path.getVert_injOn (by simp; omega) (by simp; omega) hveq
        omega
      have hadj1 : H.Adj (p.getVert r) (p.getVert (r - 1)) := by
        have := p.adj_getVert_succ (i := r - 1) (by omega)
        rw [show r - 1 + 1 = r by omega] at this
        exact this.symm
      have hadj2 : H.Adj (p.getVert r) (p.getVert (r + 1)) := p.adj_getVert_succ hr_lt
      have hshort : H.Adj (p.getVert (r - 1)) (p.getVert (r + 1)) := by
        have := hσ h_prev_gt h_next_gt hne_pn
          (by simpa using hadj1) (by simpa using hadj2)
        simpa using this
      let p' : H.Walk a b :=
        (p.take (r - 1)).append (.cons hshort (p.drop (r + 1)))
      have hp'_len : p'.length < len := by
        simp only [p', Walk.length_append, Walk.length_cons, Walk.take_length, Walk.drop_length]
        omega
      have hp'_supp : ∀ w ∈ p'.support, w = a ∨ w = b ∨ σ.symm w < i := fun w hw ↦ by
        rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hw
        rcases hw with hw1 | rfl | hw2
        · exact hp_supp w ((p.isSubwalk_take (r - 1)).support_subset hw1)
        · exact hp_supp _ (p.getVert_mem_support (r - 1))
        · exact hp_supp w ((p.isSubwalk_drop (r + 1)).support_subset hw2)
      exact ih p'.length hp'_len hab ha hb p' rfl hp'_supp

/-- If `G ≤ H` and `σ` is a perfect elimination ordering of `H`, then `elimWidth G σ` is at most
`H.cliqueNum - 1` (hence `≤ k` whenever `H.cliqueNum ≤ k + 1`). -/
theorem elimWidth_le_of_isPerfectElimination [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H)
    {n : ℕ} {σ : Fin n ≃ V} (hσ : H.IsPerfectElimination σ) {k : ℕ}
    (hcl : H.cliqueNum ≤ k + 1) : elimWidth G σ ≤ k := by
  classical
  rw [elimWidth_le_iff]
  intro i
  have hsub_adj : ∀ u ∈ elimReachableFinset G (prefixSet σ i) (σ i),
      i < σ.symm u ∧ H.Adj (σ i) u := by
    intro u hu
    rw [mem_elimReachableFinset] at hu
    rcases hu with ⟨huS, huv, p, hp⟩
    have hi_le : i ≤ σ.symm u := by
      rw [Finset.mem_coe, mem_prefixSet_iff, not_lt] at huS; exact huS
    have hi_lt : i < σ.symm u :=
      lt_of_le_of_ne hi_le fun h ↦ huv (by rw [h, Equiv.apply_symm_apply])
    refine ⟨hi_lt, adj_of_walk_below_peo hσ i p.length huv.symm (by simp) hi_le
      (p.map (Hom.ofLE hle)) (by simp) fun w hw ↦ ?_⟩
    rw [Walk.support_map] at hw
    rcases List.mem_map.mp hw with ⟨z, hz, rfl⟩
    rcases hp z hz with rfl | rfl | hzS
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · rw [Finset.mem_coe, mem_prefixSet_iff] at hzS; exact .inr (.inr hzS)
  let K : Finset V := insert (σ i) (elimReachableFinset G (prefixSet σ i) (σ i))
  have hKcl : H.IsClique (K : Set V) := by
    rw [Finset.coe_insert, isClique_insert]
    refine ⟨?_, fun u hu _ ↦ (hsub_adj u hu).2⟩
    intro u hu w hw huw
    obtain ⟨hiu, hadju⟩ := hsub_adj u hu
    obtain ⟨hiw, hadjw⟩ := hsub_adj w hw
    have := hσ hiu hiw (σ.symm.injective.ne huw) (by simpa using hadju) (by simpa using hadjw)
    simpa using this
  have hnotMem : σ i ∉ elimReachableFinset G (prefixSet σ i) (σ i) := by
    rw [mem_elimReachableFinset]; exact fun h ↦ h.2.1 rfl
  have hcard : K.card = elimDeg G (prefixSet σ i) (σ i) + 1 := by
    rw [Finset.card_insert_of_notMem hnotMem, elimDeg]
  have hKle : K.card ≤ H.cliqueNum := hKcl.card_le_cliqueNum
  omega

/-- **Elimination-ordering characterization of treewidth (`main.tex:101-103`)**:
`G.treewidth ≤ k` if and only if there exists an elimination ordering
`σ : Fin (Fintype.card V) ≃ V` with `elimWidth G σ ≤ k`. -/
theorem treewidth_le_iff_exists_elimOrdering [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    G.treewidth ≤ k ↔ ∃ σ : Fin (Fintype.card V) ≃ V, elimWidth G σ ≤ k := by
  rw [treewidth_le_iff_exists_isChordal_supergraph]
  constructor
  · rintro ⟨H, hle, hch, hcl⟩
    obtain ⟨σ, hσ⟩ := isChordal_iff_exists_isPerfectElimination.mp hch
    exact ⟨σ, elimWidth_le_of_isPerfectElimination hle hσ hcl⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨fillInGraph G σ, le_fillInGraph G σ, isChordal_fillInGraph G σ,
      (cliqueNum_fillInGraph_le G σ).trans (Nat.add_le_add_right hσ 1)⟩

/-- Every elimination ordering gives an upper bound on `G.treewidth`. -/
theorem treewidth_le_elimWidth [Fintype V] (G : SimpleGraph V) (σ : Fin (Fintype.card V) ≃ V) :
    G.treewidth ≤ elimWidth G σ :=
  treewidth_le_iff_exists_elimOrdering.mpr ⟨σ, le_rfl⟩

/-- **Exact minimum characterization (`main.tex:101`)**: `G.treewidth` is attained by an optimal
elimination ordering `σ : Fin (Fintype.card V) ≃ V`. -/
theorem exists_elimOrdering_eq_treewidth [Fintype V] (G : SimpleGraph V) :
    ∃ σ : Fin (Fintype.card V) ≃ V, elimWidth G σ = G.treewidth := by
  obtain ⟨σ, hσ⟩ := treewidth_le_iff_exists_elimOrdering.mp (le_refl G.treewidth)
  exact ⟨σ, le_antisymm hσ (treewidth_le_elimWidth G σ)⟩

/-- **Suffix treewidth lower bound (`main.tex:173-175`)**: if an elimination ordering `σ` of `G`
of width `≤ k` eliminates all vertices of `S` before all vertices outside `S`, then the remaining
eliminated graph `elimGraph G (S : Set V)` has treewidth at most `k`. -/
theorem elimGraph_treewidth_le_of_prefix_extension [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {k : ℕ} {σ : Fin (Fintype.card V) ≃ V} (hw : elimWidth G σ ≤ k)
    (hpre : ∀ i : Fin (Fintype.card V), σ i ∈ S ↔ i.val < S.card) :
    (elimGraph G (S : Set V)).treewidth ≤ k := by
  classical
  let m := Fintype.card {x : V // x ∉ (S : Set V)}
  have hm_add : S.card + m = Fintype.card V := by
    have h1 : m = (Finset.univ \ S).card := by
      change Fintype.card {x : V // x ∉ (S : Set V)} = (Finset.univ \ S).card
      rw [← Fintype.card_coe (Finset.univ \ S)]
      exact Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨x, (Finset.mem_sdiff.mp hx).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have := Finset.card_le_univ S
    omega
  let τ : Fin m ≃ {x : V // x ∉ (S : Set V)} :=
    { toFun := fun j ↦
        ⟨σ ⟨S.card + j.val, by omega⟩, by
          simp only [Finset.mem_coe, hpre]; omega⟩
      invFun := fun x ↦
        ⟨(σ.symm x.1).val - S.card, by
          have hnotS : σ (σ.symm x.1) ∉ S := by simpa using x.2
          have hge : S.card ≤ (σ.symm x.1).val := by
            have := (hpre (σ.symm x.1)).not.mp hnotS; omega
          have hlt := (σ.symm x.1).isLt
          omega⟩
      left_inv := fun j ↦ by
        ext; simp
      right_inv := fun x ↦ by
        have hnotS : σ (σ.symm x.1) ∉ S := by simpa using x.2
        have hge : S.card ≤ (σ.symm x.1).val := by
          have := (hpre (σ.symm x.1)).not.mp hnotS; omega
        ext
        have hfin : (⟨S.card + ((σ.symm x.1).val - S.card), by omega⟩ : Fin (Fintype.card V)) =
            σ.symm x.1 := Fin.ext (by dsimp only; omega)
        simp [hfin] }
  rw [treewidth_le_iff_exists_elimOrdering]
  refine ⟨τ, elimWidth_le_iff.mpr fun j ↦ ?_⟩
  let i : Fin (Fintype.card V) := ⟨S.card + j.val, by omega⟩
  have hdeg_le : elimDeg (elimGraph G (S : Set V)) (prefixSet τ j) (τ j) ≤
      elimDeg G (prefixSet σ i) (σ i) := by
    have hset_eq : (S : Set V) ∪ Subtype.val '' (prefixSet τ j : Set {x : V // x ∉ (S : Set V)}) =
        (prefixSet σ i : Set V) := by
      ext u
      simp only [Set.mem_union, Finset.mem_coe, Set.mem_image, mem_prefixSet_iff]
      constructor
      · rintro (huS | ⟨⟨u, huS⟩, hu_lt, rfl⟩)
        · have hlt : (σ.symm u).val < S.card := (hpre (σ.symm u)).mp (by simpa using huS)
          exact Fin.mk_lt_mk.mpr (by change (σ.symm u).val < S.card + j.val; omega)
        · have hlt : (τ.symm ⟨u, huS⟩).val < j.val := hu_lt
          change (σ.symm u).val < S.card + j.val
          have hge : S.card ≤ (σ.symm u).val := by
            have := (hpre (σ.symm u)).not.mp (by simpa using huS); omega
          have hτval : (τ.symm ⟨u, huS⟩).val = (σ.symm u).val - S.card := rfl
          omega
      · intro hlt
        by_cases huS : u ∈ S
        · exact .inl huS
        · right
          refine ⟨⟨u, huS⟩, ?_, rfl⟩
          have hge : S.card ≤ (σ.symm u).val := by
            have := (hpre (σ.symm u)).not.mp (by simpa using huS); omega
          change (σ.symm u).val - S.card < j.val
          have : (σ.symm u).val < S.card + j.val := hlt
          omega
    rw [elimDeg, elimDeg]
    refine Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h)
    rw [Finset.mem_coe, mem_elimReachableFinset] at hw ⊢
    let T : Set {x : V // x ∉ (S : Set V)} := (prefixSet τ j : Set {x : V // x ∉ (S : Set V)})
    have hτj_notT : τ j ∉ T := by simp [T, mem_prefixSet_iff]
    have hw_notT : w ∉ T := hw.1
    have hadj : (elimGraph (elimGraph G (S : Set V)) T).Adj ⟨τ j, hτj_notT⟩ ⟨w, hw_notT⟩ := hw
    have hadj' := (elimGraphUnionIso G (S : Set V) T).map_rel_iff.mpr hadj
    change w.1 ∈ elimReachable G ((S : Set V) ∪ Subtype.val '' T) (τ j).1 at hadj'
    rwa [hset_eq] at hadj'
  exact hdeg_le.trans (elimWidth_le_iff.mp hw i)

end EliminationOrderingAndTreewidth

end Papers.arxiv_1709_09990
