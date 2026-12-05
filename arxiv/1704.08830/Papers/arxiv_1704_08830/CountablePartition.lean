module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "On partitioning the edges of
   an infinite digraph into directed cycles", arXiv:1704.08830 (v5),
   https://arxiv.org/abs/1704.08830. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1704_08830.DirectedCuts
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Isomorphism
public import TauCeti.Combinatorics.Graph.Orientation.Walk

import Mathlib.SetTheory.Cardinal.Arithmetic
import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut
import TauCeti.Combinatorics.Network.DirectedCycle

/-!
# Directed Cycle Partitions, Countable Case, and Isomorphism Transfer

This module develops directed cycle partitions (`IsDicycleEdgeSet`, `HasDicyclePartition`), the
necessity of cut-balance, strong connectivity of weakly connected components, dicycle deletion,
the countable dicycle-partition and Nash-Williams theorems, and graph-isomorphism invariance for
both directed and undirected partitions in Attila Joó's paper (`arXiv:1704.08830v5`,
*Advances in Combinatorics*, 2021, No. 2, `doi:10.19086/aic.18702`).

## Main declarations

* `Papers.arxiv_1704_08830.IsDicycleEdgeSet`,
  `Papers.arxiv_1704_08830.HasDicyclePartition`,
  `Papers.arxiv_1704_08830.hasDicyclePartition_iff_arrowWalk`: directed cycle edge sets and
  partitions, and equivalence with `TauCeti.ArrowWalk.IsCycle` partitions.
* `Papers.arxiv_1704_08830.HasDicyclePartition.isCutBalanced`,
  `Papers.arxiv_1704_08830.IsCutBalanced.exists_walk_followsOrientation_of_reachable`,
  `Papers.arxiv_1704_08830.IsCutBalanced.exists_isDicycleEdgeSet_mem`,
  `Papers.arxiv_1704_08830.IsCutBalanced.restrict_deleteEdges_of_isDicycleEdgeSet`,
  `Papers.arxiv_1704_08830.IsCutBalanced.hasDicyclePartition_of_countable`: easy direction,
  strong connectivity, dicycle deletion, and the countable case of Theorem 2.
* `Papers.arxiv_1704_08830.IsCutEvenOrInfinite.hasCyclePartition_of_countable`: countable case of
  Theorem 1 (Nash-Williams decomposition).
* `Papers.arxiv_1704_08830.isCutBalanced_iff_of_iso`,
  `Papers.arxiv_1704_08830.hasDicyclePartition_iff_of_iso`,
  `Papers.arxiv_1704_08830.isCutEvenOrInfinite_iff_of_iso`,
  `Papers.arxiv_1704_08830.hasCyclePartition_iff_of_iso`: isomorphism invariance.

## Source correspondence

Source file: `Dicycle_Partition.tex` (`arXiv:1704.08830v5`):

* Section 4, Proof of Theorem 2 (lines 315--328): `HasDicyclePartition.isCutBalanced`,
  `IsCutBalanced.exists_walk_followsOrientation_of_reachable`,
  `IsCutBalanced.exists_isDicycleEdgeSet_mem`,
  `IsCutBalanced.restrict_deleteEdges_of_isDicycleEdgeSet`,
  `IsCutBalanced.hasDicyclePartition_of_countable`.
* Section 1, Theorem 1 (lines 117--119, countable case):
  `IsCutEvenOrInfinite.hasCyclePartition_of_countable`.
-/

public section

namespace Papers.arxiv_1704_08830

open Cardinal Function Set
open scoped Graph

universe u v u' v'

/-! ### Private Cardinal, Peeling, and Isomorphism Helpers -/

section PrivateHelpers

private theorem mk_eq_natCast_ncard {γ : Type v} {s : Set γ} (hs : s.Finite) :
    #s = (s.ncard : Cardinal.{v}) := by
  have := hs.to_subtype; rw [← Nat.cast_card, Nat.card_coe_set_eq]

private theorem card_eq_of_add_natCast_eq {a b : Cardinal.{v}} {n : ℕ}
    (h : a + n = b + n) : a = b := by
  rcases lt_or_ge a ℵ₀ with ha | ha
  · have hb : b < ℵ₀ :=
      le_self_add.trans_lt (h ▸ Cardinal.add_lt_aleph0 ha Cardinal.natCast_lt_aleph0)
    obtain ⟨m₁, rfl⟩ := Cardinal.lt_aleph0.mp ha
    obtain ⟨m₂, rfl⟩ := Cardinal.lt_aleph0.mp hb
    norm_cast at h ⊢; omega
  · rw [Cardinal.add_nat_eq n ha] at h
    have hb : ℵ₀ ≤ b := by
      by_contra! hb'
      exact not_lt_of_ge ha (h ▸ Cardinal.add_lt_aleph0 hb' Cardinal.natCast_lt_aleph0)
    rwa [Cardinal.add_nat_eq n hb] at h

private theorem exists_partition_of_countable_peeling {β : Type v} {E₀ : Set β}
    (Inv Cyc : Set β → Prop) (hcnt : E₀.Countable) (h0 : Inv ∅)
    (hpeel : ∀ F, Inv F → ∀ e ∈ E₀ \ F, ∃ C, Cyc C ∧ e ∈ C ∧ C ⊆ E₀ \ F ∧ Inv (F ∪ C)) :
    ∃ 𝒞 : Set (Set β), 𝒞.PairwiseDisjoint id ∧ ⋃₀ 𝒞 = E₀ ∧ ∀ C ∈ 𝒞, Cyc C := by
  classical
  rcases E₀.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, pairwiseDisjoint_empty, sUnion_empty, fun _ hC ↦ absurd hC (notMem_empty _)⟩
  obtain ⟨enum, henum⟩ := hcnt.exists_eq_range hne
  let next : ℕ → {F : Set β // Inv F} → {F : Set β // Inv F} := fun n s ↦
    if h : enum n ∈ E₀ \ s.1 then
      ⟨s.1 ∪ (hpeel s.1 s.2 (enum n) h).choose, (hpeel s.1 s.2 (enum n) h).choose_spec.2.2.2⟩
    else s
  let F : ℕ → {S : Set β // Inv S} := Nat.rec ⟨∅, h0⟩ next
  have hF_succ (n : ℕ) : F (n + 1) = next n (F n) := rfl
  have hmono : Monotone fun n ↦ (F n).1 := monotone_nat_of_le_succ fun n ↦ by
    rw [hF_succ]; dsimp only [next]; split_ifs <;> [exact subset_union_left; exact Subset.rfl]
  let 𝒞 : Set (Set β) :=
    {C | ∃ (n : ℕ) (h : enum n ∈ E₀ \ (F n).1), C = (hpeel (F n).1 (F n).2 (enum n) h).choose}
  have hF_sub : ∀ n : ℕ, (F n).1 ⊆ ⋃₀ 𝒞 := Nat.rec (empty_subset _) fun n ih ↦ by
    rw [hF_succ]; dsimp only [next]
    split_ifs with h <;> [exact union_subset ih (subset_sUnion_of_mem ⟨n, h, rfl⟩); exact ih]
  have hlt_disj : ∀ {a b : ℕ} (ha : enum a ∈ E₀ \ (F a).1) (hb : enum b ∈ E₀ \ (F b).1),
      a < b → Disjoint (hpeel (F a).1 (F a).2 (enum a) ha).choose
        (hpeel (F b).1 (F b).2 (enum b) hb).choose := by
    intro a b ha hb hab
    have hsub_a : (hpeel (F a).1 (F a).2 (enum a) ha).choose ⊆ (F (a + 1)).1 := by
      rw [hF_succ]; dsimp only [next]; simp only [ha, ↓reduceDIte]; exact subset_union_right
    exact disjoint_left.mpr fun _ hxa hxb ↦ ((hpeel (F b).1 (F b).2 (enum b) hb).choose_spec.2.2.1
      hxb).2 (hmono (Nat.succ_le_of_lt hab) (hsub_a hxa))
  refine ⟨𝒞, ?_, Subset.antisymm (sUnion_subset ?_) fun e he ↦ ?_, ?_⟩
  · rintro _ ⟨n₁, h₁, rfl⟩ _ ⟨n₂, h₂, rfl⟩ hneC
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    exacts [hlt_disj h₁ h₂ hlt, absurd rfl hneC, (hlt_disj h₂ h₁ hgt).symm]
  · rintro _ ⟨n, h, rfl⟩
    exact (hpeel (F n).1 (F n).2 (enum n) h).choose_spec.2.2.1.trans sdiff_subset
  · obtain ⟨n, rfl⟩ := henum ▸ he
    by_cases h : enum n ∈ E₀ \ (F n).1
    · exact mem_sUnion.mpr ⟨_, ⟨n, h, rfl⟩, (hpeel (F n).1 (F n).2 (enum n) h).choose_spec.2.1⟩
    · exact hF_sub n (by by_contra hn; exact h ⟨henum ▸ mem_range_self n, hn⟩)
  · rintro _ ⟨n, h, rfl⟩; exact (hpeel (F n).1 (F n).2 (enum n) h).choose_spec.1

private theorem followsOrientation_mapLe {α : Type u} {β : Type v} {G H : Graph α β}
    (hHG : H ≤ G) {o : G.Orientation} {x y : α} (p : H.Walk x y) :
    (p.mapLe hHG).FollowsOrientation o ↔ p.FollowsOrientation (o.restrict hHG) := by
  induction p <;> simp [Graph.Walk.followsOrientation_cons, *]

private theorem countP_inEdgeSet_add_ite_eq {α : Type u} {β : Type v} {G : Graph α β}
    {o : G.Orientation} {x y : α} (p : G.Walk x y)
    (hp : p.FollowsOrientation o) (X : Set α) [DecidablePred (· ∈ X)]
    [DecidablePred (· ∈ inEdgeSet o X)] [DecidablePred (· ∈ outEdgeSet o X)] :
    p.edges.countP (· ∈ inEdgeSet o X) + (if x ∈ X then 1 else 0) =
      p.edges.countP (· ∈ outEdgeSet o X) + (if y ∈ X then 1 else 0) := by
  induction p with
  | nil => simp
  | @cons x w y e h q ih =>
    obtain ⟨htail, hhead, hq⟩ := (Graph.Walk.followsOrientation_cons h q).mp hp
    have hin : e ∈ inEdgeSet o X ↔ x ∉ X ∧ w ∈ X := by
      simp [mem_inEdgeSet_iff, h.edge_mem, htail, hhead]
    have hout : e ∈ outEdgeSet o X ↔ x ∈ X ∧ w ∉ X := by
      simp [mem_outEdgeSet_iff, h.edge_mem, htail, hhead]
    have ihq := ih hq
    rw [Graph.Walk.edges_cons, List.countP_cons, List.countP_cons]
    by_cases hx : x ∈ X <;> by_cases hw : w ∈ X <;> simp_all; omega

private def mapEdgeSetEquiv {α₁ : Type u} {β₁ : Type v} {α₂ : Type u'} {β₂ : Type v'}
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (Φ : G₁.Iso G₂) {F : Set β₁} (hF : F ⊆ E(G₁)) :
    F ≃ Φ.mapEdgeSet F where
  toFun e := ⟨(Φ.edgeEquiv ⟨e.1, hF e.2⟩).1,
    (Φ.mem_mapEdgeSet_iff F (Φ.edgeEquiv ⟨e.1, hF e.2⟩)).mpr (by simp)⟩
  invFun e := ⟨(Φ.edgeEquiv.symm ⟨e.1, Φ.mapEdgeSet_subset_edgeSet F e.2⟩).1,
    (Φ.mem_mapEdgeSet_iff F ⟨e.1, Φ.mapEdgeSet_subset_edgeSet F e.2⟩).mp e.2⟩
  left_inv e := Subtype.ext (by dsimp only; simp)
  right_inv e := Subtype.ext (by dsimp only; simp)

private theorem setOf_mem_edges_mapWalk_eq_mapEdgeSet {α₁ : Type u} {β₁ : Type v} {α₂ : Type u'}
    {β₂ : Type v'} {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (Φ : G₁.Iso G₂) (vx : V(G₁))
    (p : G₁.Walk vx vx) :
    {e' | e' ∈ (Φ.mapWalk (x := vx) (y := vx) p).edges} = Φ.mapEdgeSet {e | e ∈ p.edges} := by
  ext e'
  by_cases he' : e' ∈ E(G₂)
  · let eH : E(G₂) := ⟨e', he'⟩
    have h1 := Φ.edgeEquiv_mem_edges_mapWalk_iff (x := vx) (y := vx) p (Φ.edgeEquiv.symm eH)
    rw [Φ.edgeEquiv.apply_symm_apply] at h1
    exact h1.trans (Φ.mem_mapEdgeSet_iff {e | e ∈ p.edges} eH).symm
  · refine iff_of_false
      (fun hm ↦ he' ((Φ.mapWalk (x := vx) (y := vx) p).edges_subset_edgeSet hm))
      (fun hm ↦ he' (Φ.mapEdgeSet_subset_edgeSet _ hm))

private theorem mapEdgeSet_partition_of_iso {α₁ : Type u} {β₁ : Type v} {α₂ : Type u'}
    {β₂ : Type v'} {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (Φ : G₁.Iso G₂)
    {P₁ : Set β₁ → Prop} {P₂ : Set β₂ → Prop} (hmap : ∀ {C}, P₁ C → P₂ (Φ.mapEdgeSet C))
    (𝒞 : Set (Set β₁)) (hdisj : 𝒞.PairwiseDisjoint id) (hcov : ⋃₀ 𝒞 = E(G₁))
    (hP : ∀ C ∈ 𝒞, P₁ C) :
    ∃ 𝒟 : Set (Set β₂), 𝒟.PairwiseDisjoint id ∧ ⋃₀ 𝒟 = E(G₂) ∧ ∀ D ∈ 𝒟, P₂ D := by
  refine ⟨Φ.mapEdgeSet '' 𝒞, ?_, ?_, fun _ ⟨C, hC, hD⟩ ↦ hD ▸ hmap (hP C hC)⟩
  · rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hne
    refine disjoint_left.mpr fun e (he₁ : e ∈ Φ.mapEdgeSet C₁) (he₂ : e ∈ Φ.mapEdgeSet C₂) ↦ ?_
    let eH : E(G₂) := ⟨e, Φ.mapEdgeSet_subset_edgeSet C₁ he₁⟩
    exact disjoint_left.mp (hdisj hC₁ hC₂ fun h ↦ hne (congrArg _ h))
      ((Φ.mem_mapEdgeSet_iff C₁ eH).mp he₁) ((Φ.mem_mapEdgeSet_iff C₂ eH).mp he₂)
  · ext e; simp only [mem_sUnion, mem_image, exists_exists_and_eq_and]
    refine ⟨fun ⟨C, _, he⟩ ↦ Φ.mapEdgeSet_subset_edgeSet C he, fun heH ↦ ?_⟩
    have heG : (Φ.edgeEquiv.symm ⟨e, heH⟩ : β₁) ∈ ⋃₀ 𝒞 := by
      rw [hcov]; exact (Φ.edgeEquiv.symm ⟨e, heH⟩).2
    obtain ⟨C, hC, heC⟩ := mem_sUnion.mp heG
    exact ⟨C, hC, (Φ.mem_mapEdgeSet_iff C ⟨e, heH⟩).mpr heC⟩

end PrivateHelpers

/-! ### Section 1: Directed Cycle Partitions, Cut-Balance, and Countable Digraphs -/

section DicyclePartitions

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- `C : Set β` is the edge set of a directed cycle under orientation `o`. -/
def IsDicycleEdgeSet (o : G.Orientation) (C : Set β) : Prop :=
  ∃ x ∈ V(G), ∃ p : G.Walk x x, p.FollowsOrientation o ∧ p.IsCycle ∧ {e | e ∈ p.edges} = C

/-- Definitional unfolding for `IsDicycleEdgeSet`. -/
theorem isDicycleEdgeSet_def (o : G.Orientation) (C : Set β) :
    IsDicycleEdgeSet o C ↔
      ∃ x ∈ V(G), ∃ p : G.Walk x x,
        p.FollowsOrientation o ∧ p.IsCycle ∧ {e | e ∈ p.edges} = C := by
  exact Iff.rfl

@[simp, grind =]
theorem isDicycleEdgeSet_iff {o : G.Orientation} {C : Set β} :
    IsDicycleEdgeSet o C ↔
      ∃ x ∈ V(G), ∃ p : G.Walk x x,
        p.FollowsOrientation o ∧ p.IsCycle ∧ {e | e ∈ p.edges} = C := by
  rw [isDicycleEdgeSet_def]

/-- Every edge of a directed cycle edge set belongs to `E(G)`. -/
theorem IsDicycleEdgeSet.subset_edgeSet {o : G.Orientation} {C : Set β}
    (hC : IsDicycleEdgeSet o C) : C ⊆ E(G) := by
  obtain ⟨_, _, p, _, _, rfl⟩ := isDicycleEdgeSet_iff.mp hC
  exact fun _ he ↦ p.edges_subset_edgeSet he

/-- Every directed cycle edge set is finite. -/
theorem IsDicycleEdgeSet.finite {o : G.Orientation} {C : Set β}
    (hC : IsDicycleEdgeSet o C) : C.Finite := by
  classical
  obtain ⟨_, _, p, _, _, rfl⟩ := isDicycleEdgeSet_iff.mp hC
  exact p.edges.toFinset.finite_toSet.subset fun _ he ↦ List.mem_toFinset.mpr he

/-- Monotonicity of `IsDicycleEdgeSet` along subgraph inclusions `H ≤ G`. -/
theorem IsDicycleEdgeSet.of_restrict {H : Graph α β} {o : G.Orientation} {hHG : H ≤ G} {C : Set β}
    (hC : IsDicycleEdgeSet (o.restrict hHG) C) : IsDicycleEdgeSet o C := by
  obtain ⟨x, hxH, p, hp_fo, hp_cyc, rfl⟩ := isDicycleEdgeSet_iff.mp hC
  exact isDicycleEdgeSet_iff.mpr ⟨x, hHG.vertexSet_mono hxH, p.mapLe hHG,
    (followsOrientation_mapLe hHG p).mpr hp_fo, (Graph.Walk.isCycle_mapLe hHG p).mpr hp_cyc,
    by simp⟩

/-- An orientation `o` admits a dicycle partition if `E(G)` is the pairwise-disjoint union of edge
sets of directed cycles of `o`. -/
def HasDicyclePartition (o : G.Orientation) : Prop :=
  ∃ 𝒞 : Set (Set β), 𝒞.PairwiseDisjoint id ∧ ⋃₀ 𝒞 = E(G) ∧ ∀ C ∈ 𝒞, IsDicycleEdgeSet o C

/-- Definitional unfolding for `HasDicyclePartition`. -/
theorem hasDicyclePartition_def (o : G.Orientation) :
    HasDicyclePartition o ↔
      ∃ 𝒞 : Set (Set β), 𝒞.PairwiseDisjoint id ∧ ⋃₀ 𝒞 = E(G) ∧
        ∀ C ∈ 𝒞, IsDicycleEdgeSet o C := by
  exact Iff.rfl

@[simp, grind =]
theorem hasDicyclePartition_iff {o : G.Orientation} :
    HasDicyclePartition o ↔
      ∃ 𝒞 : Set (Set β), 𝒞.PairwiseDisjoint id ∧ ⋃₀ 𝒞 = E(G) ∧
        ∀ C ∈ 𝒞, IsDicycleEdgeSet o C := by
  rw [hasDicyclePartition_def]

/-- Equivalence between `HasDicyclePartition o` on `E(G)` and partitioning the total arrow type
`Σ u w : V(G), o.Hom u w` into arrow sets of `TauCeti.ArrowWalk.IsCycle`s. -/
theorem hasDicyclePartition_iff_arrowWalk {o : G.Orientation} :
    HasDicyclePartition o ↔
      ∃ 𝒜 : Set (Set (Σ u w : V(G), o.Hom u w)),
        𝒜.PairwiseDisjoint id ∧ ⋃₀ 𝒜 = Set.univ ∧
          ∀ A ∈ 𝒜, ∃ (v : V(G)) (c : TauCeti.ArrowWalk o.Hom v v),
            c.IsCycle ∧ {a | a ∈ c.arrows} = A := by
  rw [hasDicyclePartition_iff]
  let f : o.TotalHom → β := fun a ↦ a.2.2.edge.1
  have hf_inj : Injective f := o.totalHom_edge_val_injective
  have hf_range : range f = E(G) := Set.ext fun e ↦
    ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2.2.edge.2, fun he ↦ ⟨o.totalHomEquiv.symm ⟨e, he⟩, by simp [f]⟩⟩
  constructor
  · rintro ⟨𝒞, hdisj, hcov, hcyc⟩
    refine ⟨(fun C ↦ f ⁻¹' C) '' 𝒞, ?_, ?_, ?_⟩
    · rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hne
      exact (hdisj hC₁ hC₂ fun h ↦ hne (congrArg _ h)).preimage f
    · ext a; simp only [mem_sUnion, mem_image, exists_exists_and_eq_and, mem_preimage, mem_univ,
        iff_true]; exact mem_sUnion.mp (hcov ▸ a.2.2.edge.2)
    · rintro _ ⟨C, hC, rfl⟩
      obtain ⟨x, hx, p, hp_fo, hp_cyc, rfl⟩ := isDicycleEdgeSet_iff.mp (hcyc C hC)
      refine ⟨⟨x, hx⟩, p.toOriented hp_fo hx,
        (Graph.Walk.isCycle_toOriented_iff p hp_fo hx).mpr hp_cyc, Set.ext fun a ↦ ?_⟩
      rw [mem_ofPred_eq, mem_preimage, mem_ofPred_eq, ← Graph.Walk.edges_toOriented p hp_fo hx]
      exact (List.mem_map_of_injective hf_inj).symm
  · rintro ⟨𝒜, hdisj, hcov, hcyc⟩
    refine ⟨(fun A ↦ f '' A) '' 𝒜, ?_, ?_, ?_⟩
    · rintro _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩ hne
      exact disjoint_image_of_injective hf_inj (hdisj hA₁ hA₂ fun h ↦ hne (congrArg _ h))
    · ext e; simp only [mem_sUnion, mem_image, exists_exists_and_eq_and]
      refine ⟨fun ⟨_, _, a, _, heq⟩ ↦ heq ▸ a.2.2.edge.2, fun he ↦ ?_⟩
      obtain ⟨a, ha⟩ := hf_range ▸ he
      obtain ⟨A, hA, haA⟩ := mem_sUnion.mp (hcov ▸ mem_univ a)
      exact ⟨A, hA, a, haA, ha⟩
    · rintro _ ⟨A, hA, rfl⟩
      obtain ⟨v, c, hc_cyc, rfl⟩ := hcyc A hA
      exact isDicycleEdgeSet_iff.mpr ⟨v.1, v.2, o.forgetWalk c, o.followsOrientation_forgetWalk c,
        (o.isCycle_forgetWalk_iff c).mpr hc_cyc, by ext; simp [o.edges_forgetWalk c, f]⟩

/-- For any walk `p` in `G` and vertex set `X`, `{e | e ∈ p.edges} ∩ inEdgeSet o X` is finite. -/
theorem finite_setOf_mem_edges_inter_inEdgeSet (o : G.Orientation) {x y : α} (p : G.Walk x y)
    (X : Set α) : ({e | e ∈ p.edges} ∩ inEdgeSet o X).Finite := by
  classical exact p.edges.toFinset.finite_toSet.subset fun _ he ↦ List.mem_toFinset.mpr he.1

/-- For any walk `p` in `G` and vertex set `X`, `{e | e ∈ p.edges} ∩ outEdgeSet o X` is finite. -/
theorem finite_setOf_mem_edges_inter_outEdgeSet (o : G.Orientation) {x y : α} (p : G.Walk x y)
    (X : Set α) : ({e | e ∈ p.edges} ∩ outEdgeSet o X).Finite := by
  simpa only [inEdgeSet_reverse] using finite_setOf_mem_edges_inter_inEdgeSet o.reverse p X

/-- Every closed oriented trail enters and leaves any vertex set `X` the same number of times. -/
theorem ncard_setOf_mem_edges_inter_inEdgeSet_eq_outEdgeSet_of_isTrail {o : G.Orientation}
    {x : α} {p : G.Walk x x} (hp : p.FollowsOrientation o) (ht : p.IsTrail) (X : Set α) :
    ({e | e ∈ p.edges} ∩ inEdgeSet o X).ncard =
      ({e | e ∈ p.edges} ∩ outEdgeSet o X).ncard := by
  classical
  have hncard (S : Set β) : ({e | e ∈ p.edges} ∩ S).ncard = p.edges.countP (· ∈ S) := by
    have hset : ({e | e ∈ p.edges} ∩ S) = ((p.edges.filter (· ∈ S)).toFinset : Set β) := by
      ext; simp
    rw [hset, ncard_coe_finset,
      List.toFinset_card_of_nodup (((Graph.Walk.isTrail_def p).mp ht).filter _),
      ← List.countP_eq_length_filter]
  rw [hncard, hncard]; have := countP_inEdgeSet_add_ite_eq p hp X; omega

/-- Every directed cycle enters and leaves any vertex set `X` the same number of times. -/
theorem ncard_setOf_mem_edges_inter_inEdgeSet_eq_outEdgeSet_of_isCycle {o : G.Orientation}
    {x : α} {p : G.Walk x x} (hp : p.FollowsOrientation o) (hc : p.IsCycle) (X : Set α) :
    ({e | e ∈ p.edges} ∩ inEdgeSet o X).ncard =
      ({e | e ∈ p.edges} ∩ outEdgeSet o X).ncard :=
  ncard_setOf_mem_edges_inter_inEdgeSet_eq_outEdgeSet_of_isTrail hp hc.isTrail X

/-- A directed cycle edge set meets `inEdgeSet o X` and `outEdgeSet o X` in equally many edges. -/
theorem IsDicycleEdgeSet.ncard_inter_inEdgeSet_eq_outEdgeSet {o : G.Orientation} {C : Set β}
    (hC : IsDicycleEdgeSet o C) (X : Set α) :
    (C ∩ inEdgeSet o X).ncard = (C ∩ outEdgeSet o X).ncard := by
  obtain ⟨_, _, p, hp_fo, hp_cyc, rfl⟩ := isDicycleEdgeSet_iff.mp hC
  exact ncard_setOf_mem_edges_inter_inEdgeSet_eq_outEdgeSet_of_isCycle hp_fo hp_cyc X

/-- If `E(G)` admits a partition into directed cycles of `o`, then `o` is cut-balanced. -/
theorem HasDicyclePartition.isCutBalanced {o : G.Orientation} (h : HasDicyclePartition o) :
    IsCutBalanced o := by
  obtain ⟨𝒞, hdisj, hcov, hcyc⟩ := hasDicyclePartition_iff.mp h
  rw [isCutBalanced_iff_forall_card_eq]; intro X
  have hpart (S : Set β) (hSE : S ⊆ E(G)) : (⋃ C : 𝒞, C.1 ∩ S) = S := Set.ext fun e ↦ by
    simp only [mem_iUnion, mem_inter_iff, Subtype.exists]
    exact ⟨fun ⟨_, _, _, heS⟩ ↦ heS, fun heS ↦
      let ⟨C, hC, heC⟩ := mem_sUnion.mp (hcov ▸ hSE heS); ⟨C, hC, heC, heS⟩⟩
  have hdisj_inter (S : Set β) : Pairwise (Disjoint on fun C : 𝒞 ↦ C.1 ∩ S) := fun C₁ C₂ hne ↦
    (hdisj C₁.2 C₂.2 (Subtype.coe_ne_coe.mpr hne)).mono inter_subset_left inter_subset_left
  rw [← hpart _ (inEdgeSet_subset_edgeSet o X), ← hpart _ (outEdgeSet_subset_edgeSet o X),
    Cardinal.mk_iUnion_eq_sum_mk (hdisj_inter _), Cardinal.mk_iUnion_eq_sum_mk (hdisj_inter _)]
  refine congrArg Cardinal.sum (funext fun C ↦ ?_)
  have hC := hcyc C.1 C.2
  rw [mk_eq_natCast_ncard (hC.finite.subset inter_subset_left),
    mk_eq_natCast_ncard (hC.finite.subset inter_subset_left),
    hC.ncard_inter_inEdgeSet_eq_outEdgeSet X]

/-- Weakly connected components of a cut-balanced digraph are strongly connected: whenever `u` and
`v` are reachable in the underlying undirected graph, an oriented walk leads from `u` to `v`. -/
theorem IsCutBalanced.exists_walk_followsOrientation_of_reachable {o : G.Orientation}
    (ho : IsCutBalanced o) {u v : α} (huv : G.Reachable u v) :
    ∃ p : G.Walk u v, p.FollowsOrientation o := by
  let R : Set α := {x : α | ∃ p : G.Walk u x, p.FollowsOrientation o}
  have hout : outEdgeSet o R = ∅ := eq_empty_of_forall_notMem fun e he ↦ by
    obtain ⟨heG, ⟨p, hp⟩, hhead⟩ := mem_outEdgeSet_iff.mp he
    exact hhead ⟨p.append (o.isLink ⟨e, heG⟩).toWalk, (Graph.Walk.followsOrientation_append _ _).mpr
      ⟨hp, (o.isLink ⟨e, heG⟩).followsOrientation_toWalk_iff.mpr ⟨rfl, rfl⟩⟩⟩
  have hin : inEdgeSet o R = ∅ := Cardinal.mk_set_eq_zero_iff.mp <| by
    rw [isCutBalanced_iff_forall_card_eq.mp ho R, hout, Cardinal.mk_set_eq_zero_iff]
  have hcut : G.edgeCut R = ∅ := by
    rw [← outEdgeSet_union_inEdgeSet_eq_edgeCut o R, hout, hin, empty_union]
  exact huv.mem_of_edgeCut_eq_empty hcut ⟨.nil, Graph.Walk.followsOrientation_nil u⟩

/-- Every edge of a cut-balanced digraph belongs to some directed cycle edge set. -/
theorem IsCutBalanced.exists_isDicycleEdgeSet_mem {o : G.Orientation} (ho : IsCutBalanced o)
    {e : β} (he : e ∈ E(G)) : ∃ C : Set β, IsDicycleEdgeSet o C ∧ e ∈ C := by
  let e' : E(G) := ⟨e, he⟩
  obtain ⟨q, hq⟩ := ho.exists_walk_followsOrientation_of_reachable (o.isLink e').symm.reachable
  have hcyc := (TauCeti.ArrowWalk.liesOnCycle_iff_nonempty (o.arrow e')).mpr
    ((o.nonempty_arrowWalk_iff (o.head e') (o.tail e')).mpr ⟨q, hq⟩)
  rw [TauCeti.ArrowWalk.liesOnCycle_def] at hcyc; obtain ⟨v, c, hc, hec⟩ := hcyc
  refine ⟨{f | f ∈ (o.forgetWalk c).edges}, isDicycleEdgeSet_iff.mpr ⟨v.1, v.2, o.forgetWalk c,
    o.followsOrientation_forgetWalk c, (o.isCycle_forgetWalk_iff c).mpr hc, rfl⟩, ?_⟩
  rw [mem_ofPred_eq, o.edges_forgetWalk c]
  exact List.mem_map.mpr ⟨⟨o.tail e', o.head e', o.arrow e'⟩, hec, by simp [e']⟩

/-- Deleting the edges of a directed cycle from a cut-balanced orientation preserves
cut-balance. -/
theorem IsCutBalanced.restrict_deleteEdges_of_isDicycleEdgeSet {o : G.Orientation}
    (ho : IsCutBalanced o) {C : Set β} (hC : IsDicycleEdgeSet o C) :
    IsCutBalanced (o.restrict (Graph.deleteEdges_le (F := C))) := by
  rw [isCutBalanced_iff_forall_card_eq]; intro X
  rw [inEdgeSet_restrict_deleteEdges, outEdgeSet_restrict_deleteEdges]
  have hsplit (S : Set β) : #(S \ C : Set β) + #(C ∩ S : Set β) = #S := by
    rw [← Cardinal.mk_union_of_disjoint (disjoint_sdiff_left.mono_right inter_subset_left)]
    exact congrArg (fun T : Set β ↦ #T) (by ext; simp; tauto)
  refine card_eq_of_add_natCast_eq (n := (C ∩ inEdgeSet o X).ncard) ?_
  rw [← mk_eq_natCast_ncard (hC.finite.subset inter_subset_left), hsplit,
    isCutBalanced_iff_forall_card_eq.mp ho X, ← hsplit (outEdgeSet o X),
    mk_eq_natCast_ncard (hC.finite.subset inter_subset_left),
    mk_eq_natCast_ncard (hC.finite.subset inter_subset_left),
    hC.ncard_inter_inEdgeSet_eq_outEdgeSet X]

/-- Every cut-balanced orientation of a multigraph with countably many edges admits a partition of
its edge set into directed cycles. -/
theorem IsCutBalanced.hasDicyclePartition_of_countable {o : G.Orientation} (hcnt : E(G).Countable)
    (ho : IsCutBalanced o) : HasDicyclePartition o := by
  have h0 : IsCutBalanced (o.restrict (Graph.deleteEdges_le (F := (∅ : Set β)))) :=
    isCutBalanced_iff_forall_card_eq.mpr fun X ↦ by
      simp [isCutBalanced_iff_forall_card_eq.mp ho X]
  rw [hasDicyclePartition_iff]
  refine exists_partition_of_countable_peeling
    (fun F ↦ IsCutBalanced (o.restrict (Graph.deleteEdges_le (F := F))))
    (IsDicycleEdgeSet o) hcnt h0 fun F hF e he ↦ ?_
  obtain ⟨C, hC, heC⟩ := hF.exists_isDicycleEdgeSet_mem (he : e ∈ E(G.deleteEdges F))
  have hbal := isCutBalanced_iff_forall_card_eq.mp (hF.restrict_deleteEdges_of_isDicycleEdgeSet hC)
  refine ⟨C, hC.of_restrict, heC, hC.subset_edgeSet, isCutBalanced_iff_forall_card_eq.mpr fun X ↦
    by simpa only [inEdgeSet_restrict_deleteEdges, outEdgeSet_restrict_deleteEdges,
      sdiff_sdiff_left] using hbal X⟩

/-- Every multigraph with countably many edges whose cuts are all even or infinite admits a
partition of its edge set into cycles. -/
theorem IsCutEvenOrInfinite.hasCyclePartition_of_countable (hcnt : E(G).Countable)
    (hG : IsCutEvenOrInfinite G) : HasCyclePartition G := by
  have h0 : IsCutEvenOrInfinite (G.deleteEdges (∅ : Set β)) := by
    simpa only [G.deleteEdges_empty] using hG
  rw [hasCyclePartition_iff]
  refine exists_partition_of_countable_peeling
    (fun F ↦ IsCutEvenOrInfinite (G.deleteEdges F)) (IsCycleEdgeSet G) hcnt h0 fun F hF e he ↦ ?_
  obtain ⟨C, hC, heC⟩ := hF.exists_isCycleEdgeSet_mem (he : e ∈ E(G.deleteEdges F))
  exact ⟨C, hC.of_le Graph.deleteEdges_le, heC, hC.subset_edgeSet,
    by simpa only [G.deleteEdges_deleteEdges F C] using hF.deleteEdges_of_isCycleEdgeSet hC⟩

end DicyclePartitions

/-! ### Section 2: Orientation-Preserving and Undirected Isomorphism Transfer -/

section IsoTransfer

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'} {G : Graph α β} {H : Graph α' β'}

private theorem map_head_eq_of_map_tail_eq {oG : G.Orientation} {oH : H.Orientation}
    (Φ : G.Iso H) (hΦ : ∀ e : E(G), Φ.vertexEquiv (oG.tail e) = oH.tail (Φ.edgeEquiv e))
    (e : E(G)) : Φ.vertexEquiv (oG.head e) = oH.head (Φ.edgeEquiv e) := by
  have hlink : H.IsLink (Φ.edgeEquiv e) (oH.tail (Φ.edgeEquiv e)) (Φ.vertexEquiv (oG.head e)) := by
    rw [← hΦ e]; exact (Φ.map_isLink_iff e (oG.tail e) (oG.head e)).mpr (oG.isLink e)
  exact Subtype.ext (hlink.right_unique (oH.isLink (Φ.edgeEquiv e)))

private theorem symm_map_tail_eq {oG : G.Orientation} {oH : H.Orientation}
    (Φ : G.Iso H) (hΦ : ∀ e : E(G), Φ.vertexEquiv (oG.tail e) = oH.tail (Φ.edgeEquiv e))
    (e : E(H)) : Φ.symm.vertexEquiv (oH.tail e) = oG.tail (Φ.symm.edgeEquiv e) :=
  Φ.vertexEquiv.injective <| by
    rw [Φ.vertexEquiv_apply_symm_vertexEquiv, hΦ, Φ.edgeEquiv_apply_symm_edgeEquiv]

private theorem mapEdgeSet_outEdgeSet_of_iso {oG : G.Orientation} {oH : H.Orientation}
    (Φ : G.Iso H) (hΦ : ∀ e : E(G), Φ.vertexEquiv (oG.tail e) = oH.tail (Φ.edgeEquiv e))
    (X : Set α) : Φ.mapEdgeSet (outEdgeSet oG X) = outEdgeSet oH (Φ.mapVertexSet X) := by
  ext e'
  simp only [mem_outEdgeSet_iff]
  by_cases he' : e' ∈ E(H)
  · let eH : E(H) := ⟨e', he'⟩
    let eG : E(G) := Φ.edgeEquiv.symm eH
    have ht : (oH.tail eH : α') ∈ Φ.mapVertexSet X ↔ (oG.tail eG : α) ∈ X := by
      have h1 := hΦ eG; rw [Φ.edgeEquiv.apply_symm_apply] at h1
      rw [← h1, Φ.mem_mapVertexSet_iff, Equiv.symm_apply_apply]
    have hh : (oH.head eH : α') ∉ Φ.mapVertexSet X ↔ (oG.head eG : α) ∉ X := by
      have h2 := map_head_eq_of_map_tail_eq Φ hΦ eG; rw [Φ.edgeEquiv.apply_symm_apply] at h2
      rw [← h2, Φ.mem_mapVertexSet_iff, Equiv.symm_apply_apply]
    exact (Φ.mem_mapEdgeSet_iff _ eH).trans <| mem_outEdgeSet_iff.trans
      ⟨fun ⟨_, a, b⟩ ↦ ⟨he', ht.mpr a, hh.mpr b⟩,
       fun ⟨_, a, b⟩ ↦ ⟨eG.2, ht.mp a, hh.mp b⟩⟩
  · exact iff_of_false (fun hm ↦ he' (Φ.mapEdgeSet_subset_edgeSet _ hm))
      (fun ⟨hm, _⟩ ↦ he' hm)

private theorem isCutBalanced_of_iso_symm {oG : G.Orientation} {oH : H.Orientation} (Φ : G.Iso H)
    (hΦ : ∀ e : E(G), Φ.vertexEquiv (oG.tail e) = oH.tail (Φ.edgeEquiv e))
    (hoH : IsCutBalanced oH) : IsCutBalanced oG := by
  rw [isCutBalanced_iff]; intro X hX
  rw [isOverloaded_iff] at hX
  have hout := Cardinal.lift_mk_eq'.mpr ⟨mapEdgeSetEquiv Φ (outEdgeSet_subset_edgeSet oG X)⟩
  have hin := Cardinal.lift_mk_eq'.mpr ⟨mapEdgeSetEquiv Φ (inEdgeSet_subset_edgeSet oG X)⟩
  have hrev : ∀ e : E(G), Φ.vertexEquiv (oG.reverse.tail e) = oH.reverse.tail (Φ.edgeEquiv e) :=
    fun e ↦ by simpa only [Graph.Orientation.reverse_tail] using map_head_eq_of_map_tail_eq Φ hΦ e
  rw [mapEdgeSet_outEdgeSet_of_iso Φ hΦ X] at hout
  have hin_eq := mapEdgeSet_outEdgeSet_of_iso Φ hrev X
  simp only [outEdgeSet_reverse] at hin_eq; rw [hin_eq] at hin
  have hlt := Cardinal.lift_lt.mpr hX; rw [hout, hin, Cardinal.lift_lt] at hlt
  exact (isCutBalanced_iff.mp hoH) (Φ.mapVertexSet X) (isOverloaded_iff.mpr hlt)

/-- Orientation-preserving multigraph isomorphisms preserve and reflect `IsCutBalanced`. -/
theorem isCutBalanced_iff_of_iso {oG : G.Orientation} {oH : H.Orientation} (Φ : G.Iso H)
    (hΦ : ∀ e : E(G), Φ.vertexEquiv (oG.tail e) = oH.tail (Φ.edgeEquiv e)) :
    IsCutBalanced oG ↔ IsCutBalanced oH :=
  ⟨isCutBalanced_of_iso_symm Φ.symm (symm_map_tail_eq Φ hΦ), isCutBalanced_of_iso_symm Φ hΦ⟩

private theorem followsOrientation_mapWalk_aux {oG : G.Orientation} {oH : H.Orientation}
    (Φ : G.Iso H) (hΦ : ∀ e : E(G), Φ.vertexEquiv (oG.tail e) = oH.tail (Φ.edgeEquiv e))
    {x y : α} (p : G.Walk x y) (hx : x ∈ V(G)) (hy : y ∈ V(G)) :
    (Φ.mapWalk (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) p).FollowsOrientation oH ↔
      p.FollowsOrientation oG := by
  induction p with
  | nil => simp
  | @cons x w y e h q ih =>
    rw [Φ.mapWalk_cons (x := ⟨x, hx⟩) (y := ⟨w, h.right_mem⟩) (z := ⟨y, hy⟩) e h q,
      Graph.Walk.followsOrientation_cons, Graph.Walk.followsOrientation_cons, ih h.right_mem hy,
      ← hΦ ⟨e, h.edge_mem⟩, ← map_head_eq_of_map_tail_eq Φ hΦ ⟨e, h.edge_mem⟩,
      Subtype.coe_inj, Subtype.coe_inj, Φ.vertexEquiv.apply_eq_iff_eq,
      Φ.vertexEquiv.apply_eq_iff_eq, ← Subtype.coe_inj, ← Subtype.coe_inj]

/-- Orientation-preserving multigraph isomorphisms preserve `IsDicycleEdgeSet` along
`Iso.mapEdgeSet`. -/
theorem IsDicycleEdgeSet.mapEdgeSet_of_iso {oG : G.Orientation} {oH : H.Orientation} (Φ : G.Iso H)
    (hΦ : ∀ e : E(G), Φ.vertexEquiv (oG.tail e) = oH.tail (Φ.edgeEquiv e))
    {C : Set β} (hC : IsDicycleEdgeSet oG C) : IsDicycleEdgeSet oH (Φ.mapEdgeSet C) := by
  obtain ⟨x, hx, p, hp_fo, hp_cyc, rfl⟩ := isDicycleEdgeSet_iff.mp hC
  exact isDicycleEdgeSet_iff.mpr ⟨(Φ.vertexEquiv ⟨x, hx⟩).1, (Φ.vertexEquiv ⟨x, hx⟩).2,
    Φ.mapWalk (x := ⟨x, hx⟩) (y := ⟨x, hx⟩) p,
    (followsOrientation_mapWalk_aux Φ hΦ p hx hx).mpr hp_fo,
    (Φ.isCycle_mapWalk (x := ⟨x, hx⟩) p).mpr hp_cyc,
    setOf_mem_edges_mapWalk_eq_mapEdgeSet Φ ⟨x, hx⟩ p⟩

/-- Orientation-preserving multigraph isomorphisms preserve and reflect `HasDicyclePartition`. -/
theorem hasDicyclePartition_iff_of_iso {oG : G.Orientation} {oH : H.Orientation} (Φ : G.Iso H)
    (hΦ : ∀ e : E(G), Φ.vertexEquiv (oG.tail e) = oH.tail (Φ.edgeEquiv e)) :
    HasDicyclePartition oG ↔ HasDicyclePartition oH := by
  rw [hasDicyclePartition_iff, hasDicyclePartition_iff]
  exact ⟨fun ⟨𝒞, hd, hc, hp⟩ ↦
      mapEdgeSet_partition_of_iso Φ (fun hC ↦ hC.mapEdgeSet_of_iso Φ hΦ) 𝒞 hd hc hp,
    fun ⟨𝒞, hd, hc, hp⟩ ↦ mapEdgeSet_partition_of_iso Φ.symm
      (fun hC ↦ hC.mapEdgeSet_of_iso Φ.symm (symm_map_tail_eq Φ hΦ)) 𝒞 hd hc hp⟩

private theorem mapEdgeSet_edgeCut_of_iso (Φ : G.Iso H) (X : Set α) :
    Φ.mapEdgeSet (G.edgeCut X) = H.edgeCut (Φ.mapVertexSet X) := by
  ext e'
  by_cases he' : e' ∈ E(H)
  · let eH : E(H) := ⟨e', he'⟩
    let eG : E(G) := Φ.edgeEquiv.symm eH
    rw [Φ.mem_mapEdgeSet_iff _ eH]
    refine ⟨fun heX ↦ ?_, fun heX ↦ ?_⟩
    · obtain ⟨u, v, huv, huX, hvX⟩ := Graph.mem_edgeCut_iff.mp heX
      let uG : V(G) := ⟨u, huv.left_mem⟩; let vG : V(G) := ⟨v, huv.right_mem⟩
      have hl : H.IsLink e' (Φ.vertexEquiv uG) (Φ.vertexEquiv vG) := by
        simpa [eG, eH] using (Φ.map_isLink_iff eG uG vG).mpr huv
      exact Graph.mem_edgeCut_iff.mpr ⟨_, _, hl, by simpa using huX, by simpa using hvX⟩
    · obtain ⟨u, v, huv, huX, hvX⟩ := Graph.mem_edgeCut_iff.mp heX
      let uH : V(H) := ⟨u, huv.left_mem⟩; let vH : V(H) := ⟨v, huv.right_mem⟩
      have hl : G.IsLink eG (Φ.vertexEquiv.symm uH) (Φ.vertexEquiv.symm vH) := by
        simpa [eG] using (Φ.symm.map_isLink_iff eH uH vH).mpr huv
      exact Graph.mem_edgeCut_iff.mpr ⟨_, _, hl, (Φ.mem_mapVertexSet_iff X uH).mp huX,
        (Φ.mem_mapVertexSet_iff X vH).not.mp hvX⟩
  · exact iff_of_false (fun hm ↦ he' (Φ.mapEdgeSet_subset_edgeSet _ hm))
      (fun hm ↦ he' (H.edgeCut_subset_edgeSet hm))

private theorem isCutEvenOrInfinite_of_iso_symm (Φ : G.Iso H) (hH : IsCutEvenOrInfinite H) :
    IsCutEvenOrInfinite G := by
  rw [isCutEvenOrInfinite_iff] at hH ⊢; intro X
  let eqv : G.edgeCut X ≃ H.edgeCut (Φ.mapVertexSet X) :=
    mapEdgeSet_edgeCut_of_iso Φ X ▸ mapEdgeSetEquiv Φ G.edgeCut_subset_edgeSet
  have hcard : (G.edgeCut X).ncard = (H.edgeCut (Φ.mapVertexSet X)).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr eqv
  rcases hH (Φ.mapVertexSet X) with ⟨hfin, heven⟩ | hinf
  · exact .inl ⟨eqv.finite_iff.mpr hfin, hcard ▸ heven⟩
  · exact .inr fun hf ↦ hinf (eqv.finite_iff.mp hf)

/-- Multigraph isomorphisms preserve and reflect `IsCutEvenOrInfinite`. -/
theorem isCutEvenOrInfinite_iff_of_iso (Φ : G.Iso H) :
    IsCutEvenOrInfinite G ↔ IsCutEvenOrInfinite H :=
  ⟨isCutEvenOrInfinite_of_iso_symm Φ.symm, isCutEvenOrInfinite_of_iso_symm Φ⟩

/-- Multigraph isomorphisms preserve `IsCycleEdgeSet` along `Iso.mapEdgeSet`. -/
theorem isCycleEdgeSet_mapEdgeSet_of_iso (Φ : G.Iso H) {C : Set β} (hC : IsCycleEdgeSet G C) :
    IsCycleEdgeSet H (Φ.mapEdgeSet C) := by
  obtain ⟨x, hx, p, hp_cyc, rfl⟩ := isCycleEdgeSet_iff.mp hC
  exact isCycleEdgeSet_iff.mpr ⟨(Φ.vertexEquiv ⟨x, hx⟩).1, (Φ.vertexEquiv ⟨x, hx⟩).2,
    Φ.mapWalk (x := ⟨x, hx⟩) (y := ⟨x, hx⟩) p, (Φ.isCycle_mapWalk (x := ⟨x, hx⟩) p).mpr hp_cyc,
    setOf_mem_edges_mapWalk_eq_mapEdgeSet Φ ⟨x, hx⟩ p⟩

/-- Multigraph isomorphisms preserve and reflect `HasCyclePartition`. -/
theorem hasCyclePartition_iff_of_iso (Φ : G.Iso H) :
    HasCyclePartition G ↔ HasCyclePartition H := by
  rw [hasCyclePartition_iff, hasCyclePartition_iff]
  exact ⟨fun ⟨𝒞, hd, hc, hp⟩ ↦
      mapEdgeSet_partition_of_iso Φ (isCycleEdgeSet_mapEdgeSet_of_iso Φ) 𝒞 hd hc hp,
    fun ⟨𝒞, hd, hc, hp⟩ ↦ mapEdgeSet_partition_of_iso Φ.symm
      (isCycleEdgeSet_mapEdgeSet_of_iso Φ.symm) 𝒞 hd hc hp⟩

end IsoTransfer

end Papers.arxiv_1704_08830
