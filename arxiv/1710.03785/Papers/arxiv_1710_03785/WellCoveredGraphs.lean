module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriko Pitones, Enrique Reyes, Jonathan
   Toledo, "Monomial ideals of weighted oriented graphs", arXiv:1710.03785v1,
   https://arxiv.org/abs/1710.03785v1, DOI: https://doi.org/10.37236/8479. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.WellCovered
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Set.Card
public import Papers.arxiv_1710_03785.VertexCovers

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Order.Preorder.Finite

/-!
# Well-Covered Graph Characterizations for `arXiv:1710.03785v1`

This module builds on the canonical `SimpleGraph.IsWellCovered` carrier from
`PaperLib.Combinatorics.SimpleGraph.WellCovered`, `SimpleGraph.IsBipartite` from
`Mathlib.Combinatorics.SimpleGraph.Bipartite`, and `SimpleGraph.pathGraph` from
`Mathlib.Combinatorics.SimpleGraph.Hasse` to prove the specific well-coveredness characterizations
needed in Sections 4 and 5 of Pitones, Reyes, and Toledo,
*Monomial ideals of weighted oriented graphs* (`arXiv:1710.03785v1`):

1. **Minimal-vertex-cover bridge**: on finite vertex types, `G.IsWellCovered` is equivalent to all
   minimal vertex covers having the same `Set.ncard` (`isWellCovered_iff_minimalVertexCover`).
2. **Bipartite characterization** (Gitler–Villarreal, *Graphs, Rings and Polyhedra*, 2011,
   Theorem 2.5.7, cited in Theorem 4.17): a finite bipartite simple graph with no isolated
   vertices is well-covered iff it admits an unmixed bipartite matching
   (`HasUnmixedBipartiteMatching`, `isWellCovered_bipartite_iff`).
3. **Complete-graph cover cardinality**: `isMinimalVertexCover_top_iff` and
   `ncard_eq_of_isMinimalVertexCover_top` (used in Theorem 5.7).
4. **Full cycle and path characterizations**: `isWellCovered_cycleGraph_iff` (for `3 ≤ n`,
   extending `SimpleGraph.isWellCovered_cycleGraph_{four,five,seven}` and
   `not_isWellCovered_cycleGraph_six` to `n = 3` and `n ≥ 8`, cited in Theorem 4.20) and
   `isWellCovered_pathGraph_iff` (for `2 ≤ k`, extending `isVeryWellCovered_pathGraph_four` and
   `not_isWellCovered_pathGraph_three` to `k = 2` and `k ≥ 5`, used in Proposition 5.6).

## Source correspondence

- `main.tex`:
  - Theorem 4.17 (`\label{unmixed-bipartite}`): `isWellCovered_bipartite_iff`.
  - Theorem 4.20: `isWellCovered_cycleGraph_iff`.
  - Proposition 5.6 (`\label{prop-path}`): `isWellCovered_pathGraph_iff`.
  - Theorem 5.7: `ncard_eq_of_isMinimalVertexCover_top`.

See `README.md#formalization-notes` for the no-isolated-vertices (`∀ v, ∃ u, G.Adj v u`, hence
`2 ≤ k` for paths) hypothesis in Gitler–Villarreal [1, Theorem 2.5.7].
-/

public section

namespace Papers.arxiv_1710_03785

open Finset Function

/-! ### Section 1: Minimal Vertex Covers and Finite Well-Covered Bridge -/

section MinimalVertexCoverBridge
variable {V : Type*}

/-- Every vertex cover of a simple graph on a finite vertex type contains a minimal vertex
cover. -/
theorem exists_isMinimalVertexCover_subset [Finite V] {G : SimpleGraph V} {C : Set V}
    (hC : G.IsVertexCover C) : ∃ C' ⊆ C, G.IsMinimalVertexCover C' := by
  let S : Set (Set V) := {A : Set V | A ⊆ C ∧ G.IsVertexCover A}
  have hSfin : S.Finite := (Set.Finite.powerset (Set.toFinite C)).subset fun _ h ↦ h.1
  obtain ⟨C', ⟨hC'sub, hC'cov⟩, hC'min⟩ := hSfin.exists_minimal ⟨C, Set.Subset.rfl, hC⟩
  exact ⟨C', hC'sub, SimpleGraph.isMinimalVertexCover_iff.mpr
    ⟨hC'cov, fun A hAcov hAC' ↦ hC'min ⟨hAC'.trans hC'sub, hAcov⟩ hAC'⟩⟩

/-- A vertex cover `C` of a simple graph `G` is minimal if and only if every `x ∈ C` has a
neighbor outside `C`. -/
theorem isMinimalVertexCover_iff_exists_notMem {G : SimpleGraph V} {C : Set V} :
    G.IsMinimalVertexCover C ↔ G.IsVertexCover C ∧ ∀ x ∈ C, ∃ y : V, G.Adj x y ∧ y ∉ C := by
  rw [SimpleGraph.isMinimalVertexCover_iff]
  refine and_congr_right fun hC ↦ ⟨fun hmin x hx ↦ ?_, fun hex D hD hDC x hx ↦ ?_⟩
  · by_contra h
    push Not at h
    have hcov : G.IsVertexCover (C \ {x}) := by
      intro u v huv
      by_cases hu : u = x
      · subst hu; exact .inr ⟨h v huv, (G.ne_of_adj huv).symm⟩
      · by_cases hv : v = x
        · subst hv; exact .inl ⟨h u huv.symm, G.ne_of_adj huv⟩
        · exact (hC huv).imp (fun huC ↦ ⟨huC, hu⟩) (fun hvC ↦ ⟨hvC, hv⟩)
    exact (hmin hcov Set.sdiff_subset hx).2 rfl
  · obtain ⟨y, hxy, hyC⟩ := hex x hx
    exact (hD hxy).resolve_right (fun hyD ↦ hyC (hDC hyD))

/-- Minimal vertex covers of `G` correspond via complementation to maximal independent sets of
`G`. -/
theorem isMinimalVertexCover_iff_maximal_isIndepSet_compl {G : SimpleGraph V} {C : Set V} :
    G.IsMinimalVertexCover C ↔ Maximal G.IsIndepSet Cᶜ := by
  rw [SimpleGraph.isMinimalVertexCover_iff, SimpleGraph.isMaximalIndepSet_iff,
    SimpleGraph.isIndepSet_compl_iff_isVertexCover]
  refine and_congr_right fun _ ↦ ⟨fun hmin J hJ hsub ↦ ?_, fun hmax D hD hsub ↦ ?_⟩
  · exact Set.subset_compl_comm.mp
      (hmin (SimpleGraph.isVertexCover_compl.mpr hJ) (Set.compl_subset_comm.mp hsub))
  · exact Set.compl_subset_compl.mp
      (hmax Dᶜ (SimpleGraph.isIndepSet_compl_iff_isVertexCover.mpr hD)
        (Set.compl_subset_compl.mpr hsub))

/-- Complementation sends maximal independent sets of `G` to minimal vertex covers of `G`. -/
theorem isMinimalVertexCover_compl_iff_maximal_isIndepSet {G : SimpleGraph V} {I : Set V} :
    G.IsMinimalVertexCover Iᶜ ↔ Maximal G.IsIndepSet I := by
  rw [isMinimalVertexCover_iff_maximal_isIndepSet_compl, compl_compl]

/-- An independent set `I` of `G` is maximal if and only if every vertex outside `I` is adjacent
to at least one vertex in `I`. -/
theorem maximal_isIndepSet_iff_exists_adj {G : SimpleGraph V} {I : Set V} :
    Maximal G.IsIndepSet I ↔ G.IsIndepSet I ∧ ∀ x ∉ I, ∃ y ∈ I, G.Adj x y := by
  rw [← isMinimalVertexCover_compl_iff_maximal_isIndepSet,
    isMinimalVertexCover_iff_exists_notMem, SimpleGraph.isVertexCover_compl]
  simp only [Set.mem_compl_iff, not_not, and_comm]

/-- On a finite vertex type, `G.IsWellCovered` is equivalent to all maximal independent sets having
the same `Set.ncard`. -/
theorem isWellCovered_iff_maximalIndep_ncard [Finite V] {G : SimpleGraph V} :
    G.IsWellCovered ↔
      ∀ ⦃I₁ I₂ : Set V⦄, Maximal G.IsIndepSet I₁ → Maximal G.IsIndepSet I₂ →
        I₁.ncard = I₂.ncard := by
  rw [SimpleGraph.isWellCovered_def]
  constructor
  · intro hG I₁ I₂ hI₁ hI₂
    have he := hG hI₁ hI₂
    rw [(Set.toFinite I₁).encard_eq_coe, (Set.toFinite I₂).encard_eq_coe, Nat.cast_inj] at he
    exact he
  · intro h I₁ I₂ hI₁ hI₂
    rw [(Set.toFinite I₁).encard_eq_coe, (Set.toFinite I₂).encard_eq_coe]
    simpa [Set.ncard_def] using congrArg ((↑) : ℕ → ℕ∞) (h hI₁ hI₂)

/-- On a finite vertex type, `G.IsWellCovered` is equivalent to all minimal vertex covers having
the same `Set.ncard`. -/
theorem isWellCovered_iff_minimalVertexCover [Finite V] {G : SimpleGraph V} :
    G.IsWellCovered ↔
      ∀ ⦃C₁ C₂ : Set V⦄, G.IsMinimalVertexCover C₁ → G.IsMinimalVertexCover C₂ →
        C₁.ncard = C₂.ncard := by
  rw [isWellCovered_iff_maximalIndep_ncard]
  constructor
  · intro hI C₁ C₂ hC₁ hC₂
    have hc : C₁ᶜ.ncard = C₂ᶜ.ncard :=
      hI (isMinimalVertexCover_iff_maximal_isIndepSet_compl.mp hC₁)
        (isMinimalVertexCover_iff_maximal_isIndepSet_compl.mp hC₂)
    have h₁ := Set.ncard_add_ncard_compl C₁
    have h₂ := Set.ncard_add_ncard_compl C₂
    omega
  · intro hC I₁ I₂ hI₁ hI₂
    have hc : I₁ᶜ.ncard = I₂ᶜ.ncard :=
      hC (isMinimalVertexCover_compl_iff_maximal_isIndepSet.mpr hI₁)
        (isMinimalVertexCover_compl_iff_maximal_isIndepSet.mpr hI₂)
    have h₁ := Set.ncard_add_ncard_compl I₁
    have h₂ := Set.ncard_add_ncard_compl I₂
    omega

end MinimalVertexCoverBridge

/-! ### Section 2: Bipartite Characterization (Gitler–Villarreal, Theorem 2.5.7) -/

section BipartiteWellCovered
variable {V : Type*}

/-- The Gitler–Villarreal bipartite matching condition: `G` has a bipartition matched by
`e : Fin s ⊕ Fin s ≃ V` whose matching pairs are edges and whose cross-edges satisfy the
transitivity condition. -/
def HasUnmixedBipartiteMatching (G : SimpleGraph V) : Prop :=
  ∃ (s : ℕ) (e : Fin s ⊕ Fin s ≃ V),
    G.IsIndepSet (Set.range (e ∘ Sum.inl)) ∧
    G.IsIndepSet (Set.range (e ∘ Sum.inr)) ∧
    (∀ i : Fin s, G.Adj (e (Sum.inl i)) (e (Sum.inr i))) ∧
    (∀ j i k : Fin s,
      G.Adj (e (Sum.inl j)) (e (Sum.inr i)) →
      G.Adj (e (Sum.inl i)) (e (Sum.inr k)) →
      G.Adj (e (Sum.inl j)) (e (Sum.inr k)))

/-- Definitional unfolding of `HasUnmixedBipartiteMatching`. -/
lemma hasUnmixedBipartiteMatching_def (G : SimpleGraph V) :
    HasUnmixedBipartiteMatching G =
      (∃ (s : ℕ) (e : Fin s ⊕ Fin s ≃ V),
        G.IsIndepSet (Set.range (e ∘ Sum.inl)) ∧
        G.IsIndepSet (Set.range (e ∘ Sum.inr)) ∧
        (∀ i : Fin s, G.Adj (e (Sum.inl i)) (e (Sum.inr i))) ∧
        (∀ j i k : Fin s,
          G.Adj (e (Sum.inl j)) (e (Sum.inr i)) →
          G.Adj (e (Sum.inl i)) (e (Sum.inr k)) →
          G.Adj (e (Sum.inl j)) (e (Sum.inr k)))) := by rfl

/-- Characterization of `HasUnmixedBipartiteMatching`. -/
@[grind =] theorem hasUnmixedBipartiteMatching_iff {G : SimpleGraph V} :
    HasUnmixedBipartiteMatching G ↔
      ∃ (s : ℕ) (e : Fin s ⊕ Fin s ≃ V),
        G.IsIndepSet (Set.range (e ∘ Sum.inl)) ∧
        G.IsIndepSet (Set.range (e ∘ Sum.inr)) ∧
        (∀ i : Fin s, G.Adj (e (Sum.inl i)) (e (Sum.inr i))) ∧
        (∀ j i k : Fin s,
          G.Adj (e (Sum.inl j)) (e (Sum.inr i)) →
          G.Adj (e (Sum.inl i)) (e (Sum.inr k)) →
          G.Adj (e (Sum.inl j)) (e (Sum.inr k))) := by rfl

/-- Any simple graph satisfying the bipartite matching condition is well-covered. -/
theorem isWellCovered_of_hasUnmixedBipartiteMatching {G : SimpleGraph V}
    (hM : HasUnmixedBipartiteMatching G) : G.IsWellCovered := by
  classical
  obtain ⟨s, e, hL, hR, hmatch, htrans⟩ := hM
  have hfin : Finite V := Finite.of_equiv _ e
  rw [isWellCovered_iff_minimalVertexCover]
  have hcard : ∀ C : Set V, G.IsMinimalVertexCover C → C.ncard = s := by
    intro C hC
    rw [isMinimalVertexCover_iff_exists_notMem] at hC
    have hnotboth : ∀ i : Fin s, ¬ (e (Sum.inl i) ∈ C ∧ e (Sum.inr i) ∈ C) := by
      rintro i ⟨hiL, hiR⟩
      obtain ⟨y, hiy, hyC⟩ := hC.2 (e (Sum.inl i)) hiL
      obtain ⟨x, hix, hxC⟩ := hC.2 (e (Sum.inr i)) hiR
      have hy : ∃ k : Fin s, y = e (Sum.inr k) := by
        cases hzy : e.symm y with
        | inl k =>
          have hy' : y = e (Sum.inl k) := by rw [← e.apply_symm_apply y, hzy]
          subst hy'; exact (hL ⟨i, rfl⟩ ⟨k, rfl⟩ (G.ne_of_adj hiy) hiy).elim
        | inr k => exact ⟨k, by rw [← e.apply_symm_apply y, hzy]⟩
      have hx : ∃ j : Fin s, x = e (Sum.inl j) := by
        cases hzx : e.symm x with
        | inl j => exact ⟨j, by rw [← e.apply_symm_apply x, hzx]⟩
        | inr j =>
          have hx' : x = e (Sum.inr j) := by rw [← e.apply_symm_apply x, hzx]
          subst hx'; exact (hR ⟨i, rfl⟩ ⟨j, rfl⟩ (G.ne_of_adj hix) hix).elim
      obtain ⟨k, rfl⟩ := hy
      obtain ⟨j, rfl⟩ := hx
      exact (hC.1 (htrans j i k hix.symm hiy)).elim hxC hyC
    let eqv : Fin s ≃ C :=
      { toFun := fun i ↦
          if h : e (Sum.inl i) ∈ C then ⟨e (Sum.inl i), h⟩
          else ⟨e (Sum.inr i), (hC.1 (hmatch i)).resolve_left h⟩
        invFun := fun x ↦ Sum.elim id id (e.symm x.1)
        left_inv := fun i ↦ by dsimp only; split_ifs <;> simp
        right_inv := fun ⟨v, hv⟩ ↦ by
          dsimp only
          cases hz : e.symm v with
          | inl i =>
            have hv' : v = e (Sum.inl i) := by rw [← e.apply_symm_apply v, hz]
            subst hv'; simp [hv]
          | inr i =>
            have hv' : v = e (Sum.inr i) := by rw [← e.apply_symm_apply v, hz]
            subst hv'
            have hnotL : e (Sum.inl i) ∉ C := fun hL' ↦ hnotboth i ⟨hL', hv⟩
            simp [hnotL] }
    rw [← Nat.card_coe_set_eq C, ← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_fin]
  intro C₁ C₂ hC₁ hC₂
  rw [hcard C₁ hC₁, hcard C₂ hC₂]

/-- Characterization of well-coveredness for finite bipartite simple graphs with no isolated
vertices (Gitler–Villarreal, Theorem 2.5.7). -/
theorem isWellCovered_bipartite_iff [Finite V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hnoiso : ∀ v : V, ∃ u : V, G.Adj v u) :
    G.IsWellCovered ↔ HasUnmixedBipartiteMatching G := by
  refine ⟨fun hG ↦ ?_, isWellCovered_of_hasUnmixedBipartiteMatching⟩
  classical
  have hGcov := isWellCovered_iff_minimalVertexCover.mp hG
  obtain ⟨A, B, hbw⟩ := hbip.exists_isBipartiteWith
  have hdisj : Disjoint A B := hbw.disjoint
  have hunion : A ∪ B = Set.univ := Set.eq_univ_of_forall fun v ↦ by
    obtain ⟨u, huv⟩ := hnoiso v
    exact (hbw.mem_of_adj huv).elim (fun h ↦ .inl h.1) (fun h ↦ .inr h.1)
  have hAind : G.IsIndepSet A := fun u hu v hv _ huv ↦
    (hbw.mem_of_adj huv).elim
      (fun h ↦ Set.disjoint_left.mp hdisj hv h.2)
      (fun h ↦ Set.disjoint_left.mp hdisj hu h.1)
  have hBind : G.IsIndepSet B := fun u hu v hv _ huv ↦
    (hbw.mem_of_adj huv).elim
      (fun h ↦ Set.disjoint_left.mp hdisj h.1 hu)
      (fun h ↦ Set.disjoint_left.mp hdisj h.2 hv)
  have hcomplA : Aᶜ = B := by
    ext v
    exact ⟨fun hvA ↦ (hunion.symm ▸ Set.mem_univ v).resolve_left hvA,
      fun hvB hvA ↦ Set.disjoint_left.mp hdisj hvA hvB⟩
  have hcomplB : Bᶜ = A := by rw [← hcomplA, compl_compl]
  have hAmin : G.IsMinimalVertexCover A := by
    rw [isMinimalVertexCover_iff_exists_notMem]
    refine ⟨SimpleGraph.isIndepSet_compl_iff_isVertexCover.mp (hcomplA.symm ▸ hBind),
      fun a ha ↦ ?_⟩
    obtain ⟨u, hau⟩ := hnoiso a
    exact ⟨u, hau, fun huA ↦ hAind ha huA (G.ne_of_adj hau) hau⟩
  have hBmin : G.IsMinimalVertexCover B := by
    rw [isMinimalVertexCover_iff_exists_notMem]
    refine ⟨SimpleGraph.isIndepSet_compl_iff_isVertexCover.mp (hcomplB.symm ▸ hAind),
      fun b hb ↦ ?_⟩
    obtain ⟨u, hbu⟩ := hnoiso b
    exact ⟨u, hbu, fun huB ↦ hBind hb huB (G.ne_of_adj hbu) hbu⟩
  have hABcard : A.ncard = B.ncard := hGcov hAmin hBmin
  have : Fintype V := Fintype.ofFinite V
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  let t : A → Finset B := fun a ↦ Finset.univ.filter fun b : B ↦ G.Adj a.1 b.1
  have hHall : ∀ S : Finset A, #S ≤ #(S.biUnion t) := by
    intro S
    let Sset : Set V := Subtype.val '' (S : Set A)
    let Nset : Set V := Subtype.val '' ((S.biUnion t : Finset B) : Set B)
    have hSsub : Sset ⊆ A := fun _ ⟨a, _, ha⟩ ↦ ha ▸ a.2
    have hNsub : Nset ⊆ B := fun _ ⟨b, _, hb⟩ ↦ hb ▸ b.2
    have hcov : G.IsVertexCover ((A \ Sset) ∪ Nset) := by
      intro u v huv
      by_cases huA : u ∈ A
      · by_cases huS : u ∈ Sset
        · obtain ⟨a, haS, rfl⟩ := huS
          have hvB : v ∈ B := hcomplA ▸ fun hvA ↦ hAind huA hvA (G.ne_of_adj huv) huv
          refine .inr (.inr ⟨⟨v, hvB⟩, ?_, rfl⟩)
          rw [Finset.mem_coe, Finset.mem_biUnion]
          exact ⟨a, haS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
        · exact .inl (.inl ⟨huA, huS⟩)
      · have huB : u ∈ B := hcomplA ▸ huA
        have hvA : v ∈ A := hcomplB ▸ fun hvB ↦ hBind huB hvB (G.ne_of_adj huv) huv
        by_cases hvS : v ∈ Sset
        · obtain ⟨a, haS, rfl⟩ := hvS
          refine .inl (.inr ⟨⟨u, huB⟩, ?_, rfl⟩)
          rw [Finset.mem_coe, Finset.mem_biUnion]
          exact ⟨a, haS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm⟩⟩
        · exact .inr (.inl ⟨hvA, hvS⟩)
    obtain ⟨C, hCsub, hCmin⟩ := exists_isMinimalVertexCover_subset hcov
    have hCeq : C.ncard = A.ncard := hGcov hCmin hAmin
    have hC_le : C.ncard ≤ ((A \ Sset) ∪ Nset).ncard := Set.ncard_le_ncard hCsub
    rw [Set.ncard_union_eq (hdisj.mono Set.sdiff_subset hNsub)] at hC_le
    have hdiff := Set.ncard_sdiff_add_ncard_of_subset hSsub
    have hScard : Sset.ncard = #S := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    have hNcard : Nset.ncard = #(S.biUnion t) := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    omega
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  have hfadj : ∀ a : A, G.Adj a.1 (f a).1 := fun a ↦ (Finset.mem_filter.mp (hfmem a)).2
  have hcardAB : Fintype.card A = Fintype.card B := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Nat.card_coe_set_eq, hABcard]
  let ef : A ≃ B := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hfinj, hcardAB⟩)
  let s : ℕ := A.ncard
  have hcardAs : Fintype.card A = s := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let eA : Fin s ≃ A := (Fintype.equivFinOfCardEq hcardAs).symm
  let eB : Fin s ≃ B := eA.trans ef
  let eAB : A ⊕ B ≃ V :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun v ↦ if h : v ∈ A then Sum.inl ⟨v, h⟩ else Sum.inr ⟨v, hcomplA ▸ h⟩
      left_inv := fun x ↦ by
        cases x with
        | inl a => simp [a.2]
        | inr b => simp [show b.1 ∉ A from fun h ↦ Set.disjoint_left.mp hdisj h b.2]
      right_inv := fun v ↦ by dsimp only; split_ifs <;> rfl }
  let e : Fin s ⊕ Fin s ≃ V := (Equiv.sumCongr eA eB).trans eAB
  have hrangeL : Set.range (e ∘ Sum.inl) = A := by
    ext v
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eA i).2, fun hv ↦ ⟨eA.symm ⟨v, hv⟩, ?_⟩⟩
    change (eA (eA.symm ⟨v, hv⟩)).1 = v; simp
  have hrangeR : Set.range (e ∘ Sum.inr) = B := by
    ext v
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eB i).2, fun hv ↦ ⟨eB.symm ⟨v, hv⟩, ?_⟩⟩
    change (eB (eB.symm ⟨v, hv⟩)).1 = v; simp
  have hmatch : ∀ i : Fin s, G.Adj (e (Sum.inl i)) (e (Sum.inr i)) := fun i ↦ hfadj (eA i)
  refine ⟨s, e, hrangeL.symm ▸ hAind, hrangeR.symm ▸ hBind, hmatch, fun j i k hji hik ↦ ?_⟩
  by_contra hnjk
  have hindjk : G.IsIndepSet ({e (Sum.inl j), e (Sum.inr k)} : Set V) := by
    intro u hu v hv huv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · exact hnjk
    · exact fun h ↦ hnjk h.symm
    · exact (huv rfl).elim
  obtain ⟨C, hCsub, hCmin⟩ :=
    exists_isMinimalVertexCover_subset (SimpleGraph.isVertexCover_compl.mpr hindjk)
  have hiR : e (Sum.inr i) ∈ C :=
    (hCmin.isVertexCover hji).resolve_left (fun h ↦ hCsub h (.inl rfl))
  have hiL : e (Sum.inl i) ∈ C :=
    (hCmin.isVertexCover hik).resolve_right (fun h ↦ hCsub h (.inr rfl))
  let g : Option (Fin s) → V
    | none => e (Sum.inr i)
    | some r => if e (Sum.inl r) ∈ C then e (Sum.inl r) else e (Sum.inr r)
  have hgmem : Set.range g ⊆ C := by
    rintro _ ⟨o, rfl⟩
    cases o with
    | none => exact hiR
    | some r =>
      dsimp only [g]; split_ifs with h
      · exact h
      · exact (hCmin.isVertexCover (hmatch r)).resolve_left h
  have hginj : Function.Injective g := by
    intro o₁ o₂ ho
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some r =>
        dsimp only [g] at ho; split_ifs at ho with hr
        · exact (Sum.inr_ne_inl (e.injective ho)).elim
        · exact (hr (Sum.inr.inj (e.injective ho) ▸ hiL)).elim
    | some r₁ =>
      cases o₂ with
      | none =>
        dsimp only [g] at ho; split_ifs at ho with hr
        · exact (Sum.inl_ne_inr (e.injective ho)).elim
        · exact (hr ((Sum.inr.inj (e.injective ho)).symm ▸ hiL)).elim
      | some r₂ =>
        have hproj : ∀ r : Fin s, Sum.elim id id (e.symm (g (some r))) = r := fun r ↦ by
          dsimp only [g]; split_ifs <;> simp
        rw [← hproj r₁, ← hproj r₂, ho]
  have hrg : (Set.range g).ncard = s + 1 := by
    rw [Set.ncard_range_of_injective hginj, Nat.card_eq_fintype_card, Fintype.card_option,
      Fintype.card_fin]
  have hle : s + 1 ≤ C.ncard := hrg ▸ Set.ncard_le_ncard hgmem
  have hCeq : C.ncard = s := hGcov hCmin hAmin
  omega

end BipartiteWellCovered

/-! ### Section 3: Complete Graphs, Cycles, and Paths -/

section CompleteCyclesAndPaths
variable {V : Type*}

/-- On a nonempty vertex type, the minimal vertex covers of the complete graph `⊤` are precisely
the complements of singletons. -/
theorem isMinimalVertexCover_top_iff [Nonempty V] {C : Set V} :
    (⊤ : SimpleGraph V).IsMinimalVertexCover C ↔ ∃ x : V, C = ({x} : Set V)ᶜ := by
  rw [isMinimalVertexCover_iff_exists_notMem]
  constructor
  · rintro ⟨hcov, hmin⟩
    obtain ⟨x, hxC⟩ : ∃ x : V, x ∉ C := by
      by_contra h
      push Not at h
      obtain ⟨v⟩ := ‹Nonempty V›
      obtain ⟨y, _, hyC⟩ := hmin v (h v)
      exact hyC (h y)
    refine ⟨x, ?_⟩
    ext y
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun hyC hEq ↦ hxC (hEq ▸ hyC),
      fun hyx ↦ (hcov ((SimpleGraph.top_adj _ _).mpr hyx)).resolve_right hxC⟩
  · rintro ⟨x, rfl⟩
    refine ⟨fun u v huv ↦ ?_, fun y hy ↦ ⟨x, (SimpleGraph.top_adj _ _).mpr hy, by simp⟩⟩
    by_cases hux : u = x
    · subst hux; exact .inr ((SimpleGraph.top_adj _ _).mp huv).symm
    · exact .inl hux

/-- Every minimal vertex cover of a finite complete graph `⊤` has cardinality `Nat.card V - 1`. -/
theorem ncard_eq_of_isMinimalVertexCover_top [Finite V] {C : Set V}
    (hC : (⊤ : SimpleGraph V).IsMinimalVertexCover C) : C.ncard = Nat.card V - 1 := by
  by_cases hV : Nonempty V
  · obtain ⟨x, rfl⟩ := isMinimalVertexCover_top_iff.mp hC
    have hsum := Set.ncard_add_ncard_compl ({x} : Set V)
    rw [Set.ncard_singleton] at hsum
    omega
  · have hE : IsEmpty V := not_nonempty_iff.mp hV
    rw [Set.eq_empty_of_isEmpty C, Set.ncard_empty, Nat.card_eq_zero.mpr (.inl hE)]

private theorem cycleGraph_adj_iff_val {n : ℕ} (hn : 2 ≤ n) {x y : Fin n} :
    (SimpleGraph.cycleGraph n).Adj x y ↔
      x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
        (x.val = 0 ∧ y.val = n - 1) ∨ (y.val = 0 ∧ x.val = n - 1) := by
  rw [SimpleGraph.cycleGraph_adj']
  have hsub : ∀ u v : Fin n,
      (u - v).val = 1 ↔ v.val + 1 = u.val ∨ (u.val = 0 ∧ v.val = n - 1) := by
    intro u v
    by_cases hle : v.val ≤ u.val
    · rw [Fin.sub_val_of_le hle]; omega
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (Nat.lt_of_not_ge hle))]; omega
  rw [hsub x y, hsub y x]
  tauto

private theorem not_isWellCovered_cycleGraph_of_eight_le {n : ℕ} (hn : 8 ≤ n) :
    ¬ (SimpleGraph.cycleGraph n).IsWellCovered := by
  rw [isWellCovered_iff_maximalIndep_ncard]
  intro h
  let R : Set (Fin n) := {x : Fin n | x.val = 0 ∨ (6 ≤ x.val ∧ x.val % 2 = 0 ∧ x.val + 1 < n)}
  let v0 : Fin n := ⟨0, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  let v3 : Fin n := ⟨3, by omega⟩
  let v4 : Fin n := ⟨4, by omega⟩
  let v6 : Fin n := ⟨6, by omega⟩
  let I₁ : Set (Fin n) := {v2, v4} ∪ R
  let I₂ : Set (Fin n) := {v3} ∪ R
  have hI₁_mem : ∀ x : Fin n, x ∈ I₁ ↔ x.val % 2 = 0 ∧ x.val + 1 < n := fun x ↦ by
    simp only [I₁, R, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, Fin.ext_iff, v2, v4]; omega
  have hI₁ : Maximal (SimpleGraph.cycleGraph n).IsIndepSet I₁ := by
    rw [maximal_isIndepSet_iff_exists_adj]
    refine ⟨fun u hu v hv _ hadj ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hI₁_mem] at hu hv; rw [cycleGraph_adj_iff_val (by omega)] at hadj; omega
    · rw [hI₁_mem] at hx
      by_cases hlast : x.val = n - 1
      · refine ⟨v0, (hI₁_mem v0).mpr (by dsimp [v0]; omega), ?_⟩
        rw [cycleGraph_adj_iff_val (by omega)]; dsimp [v0]; omega
      · refine ⟨⟨x.val - 1, by omega⟩, (hI₁_mem _).mpr (by dsimp; omega), ?_⟩
        rw [cycleGraph_adj_iff_val (by omega)]; dsimp; omega
  have hI₂_mem : ∀ x : Fin n, x ∈ I₂ ↔
      x.val = 0 ∨ x.val = 3 ∨ (6 ≤ x.val ∧ x.val % 2 = 0 ∧ x.val + 1 < n) := fun x ↦ by
    simp only [I₂, R, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Fin.ext_iff, v3]
    omega
  have hI₂ : Maximal (SimpleGraph.cycleGraph n).IsIndepSet I₂ := by
    rw [maximal_isIndepSet_iff_exists_adj]
    refine ⟨fun u hu v hv _ hadj ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hI₂_mem] at hu hv; rw [cycleGraph_adj_iff_val (by omega)] at hadj; omega
    · rw [hI₂_mem] at hx
      by_cases h1 : x.val = 1 ∨ x.val = n - 1
      · refine ⟨v0, (hI₂_mem v0).mpr (by dsimp [v0]; omega), ?_⟩
        rw [cycleGraph_adj_iff_val (by omega)]; dsimp [v0]; omega
      · by_cases h24 : x.val = 2 ∨ x.val = 4
        · refine ⟨v3, (hI₂_mem v3).mpr (by dsimp [v3]; omega), ?_⟩
          rw [cycleGraph_adj_iff_val (by omega)]; dsimp [v3]; omega
        · by_cases h5 : x.val = 5
          · refine ⟨v6, (hI₂_mem v6).mpr (by dsimp [v6]; omega), ?_⟩
            rw [cycleGraph_adj_iff_val (by omega)]; dsimp [v6]; omega
          · refine ⟨⟨x.val - 1, by omega⟩, (hI₂_mem _).mpr (by dsimp; omega), ?_⟩
            rw [cycleGraph_adj_iff_val (by omega)]; dsimp; omega
  have hd₁ : Disjoint ({v2, v4} : Set (Fin n)) R := Set.disjoint_left.mpr fun x hx₁ hxR ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, v2, v4] at hx₁
    simp only [R, Set.mem_ofPred_eq] at hxR; omega
  have hd₂ : Disjoint ({v3} : Set (Fin n)) R := Set.disjoint_left.mpr fun x hx₂ hxR ↦ by
    simp only [Set.mem_singleton_iff, Fin.ext_iff, v3] at hx₂
    simp only [R, Set.mem_ofPred_eq] at hxR; omega
  have hcard := h hI₁ hI₂
  rw [Set.ncard_union_eq hd₁, Set.ncard_union_eq hd₂,
    Set.ncard_pair (by simp [Fin.ext_iff, v2, v4]), Set.ncard_singleton] at hcard
  omega

/-- For `3 ≤ n`, the cycle graph `SimpleGraph.cycleGraph n` is well-covered if and only if
`n ∈ {3, 4, 5, 7}` (Gitler–Villarreal, Exercise 2.4.22). -/
theorem isWellCovered_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).IsWellCovered ↔ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 7 := by
  constructor
  · intro h
    by_contra hnot
    rcases (show n = 6 ∨ 8 ≤ n by omega) with rfl | h8
    · exact SimpleGraph.not_isWellCovered_cycleGraph_six h
    · exact not_isWellCovered_cycleGraph_of_eight_le h8 h
  · rintro (rfl | rfl | rfl | rfl)
    · rw [SimpleGraph.cycleGraph_three_eq_top]; exact SimpleGraph.isWellCovered_top
    · exact SimpleGraph.isWellCovered_cycleGraph_four
    · exact SimpleGraph.isWellCovered_cycleGraph_five
    · exact SimpleGraph.isWellCovered_cycleGraph_seven

private theorem not_isWellCovered_pathGraph_of_five_le {k : ℕ} (hk : 5 ≤ k) :
    ¬ (SimpleGraph.pathGraph k).IsWellCovered := by
  rw [isWellCovered_iff_maximalIndep_ncard]
  intro h
  let R : Set (Fin k) := {i : Fin k | 4 ≤ i.1 ∧ i.1 % 2 = 0}
  let v0 : Fin k := ⟨0, by omega⟩
  let v1 : Fin k := ⟨1, by omega⟩
  let v2 : Fin k := ⟨2, by omega⟩
  let v4 : Fin k := ⟨4, by omega⟩
  let I₁ : Set (Fin k) := {v0, v2} ∪ R
  let I₂ : Set (Fin k) := {v1} ∪ R
  have hI₁_mem : ∀ i : Fin k, i ∈ I₁ ↔ i.1 % 2 = 0 := fun i ↦ by
    simp only [I₁, R, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, Fin.ext_iff, v0, v2]; omega
  have hI₁ : Maximal (SimpleGraph.pathGraph k).IsIndepSet I₁ := by
    rw [maximal_isIndepSet_iff_exists_adj]
    refine ⟨fun u hu v hv _ hadj ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hI₁_mem] at hu hv; rw [SimpleGraph.pathGraph_adj] at hadj; omega
    · rw [hI₁_mem] at hi
      refine ⟨⟨i.1 - 1, by omega⟩, (hI₁_mem _).mpr (by dsimp; omega), ?_⟩
      rw [SimpleGraph.pathGraph_adj]; dsimp; omega
  have hI₂_mem : ∀ i : Fin k, i ∈ I₂ ↔ i.1 = 1 ∨ (4 ≤ i.1 ∧ i.1 % 2 = 0) := fun i ↦ by
    simp only [I₂, R, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Fin.ext_iff, v1]
  have hI₂ : Maximal (SimpleGraph.pathGraph k).IsIndepSet I₂ := by
    rw [maximal_isIndepSet_iff_exists_adj]
    refine ⟨fun u hu v hv _ hadj ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hI₂_mem] at hu hv; rw [SimpleGraph.pathGraph_adj] at hadj; omega
    · rw [hI₂_mem] at hi
      by_cases h02 : i.1 = 0 ∨ i.1 = 2
      · refine ⟨v1, (hI₂_mem v1).mpr (by dsimp [v1]; omega), ?_⟩
        rw [SimpleGraph.pathGraph_adj]; dsimp [v1]; omega
      · by_cases h3 : i.1 = 3
        · refine ⟨v4, (hI₂_mem v4).mpr (by dsimp [v4]; omega), ?_⟩
          rw [SimpleGraph.pathGraph_adj]; dsimp [v4]; omega
        · refine ⟨⟨i.1 - 1, by omega⟩, (hI₂_mem _).mpr (by dsimp; omega), ?_⟩
          rw [SimpleGraph.pathGraph_adj]; dsimp; omega
  have hd₁ : Disjoint ({v0, v2} : Set (Fin k)) R := Set.disjoint_left.mpr fun i hi₁ hiR ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, v0, v2] at hi₁
    simp only [R, Set.mem_ofPred_eq] at hiR; omega
  have hd₂ : Disjoint ({v1} : Set (Fin k)) R := Set.disjoint_left.mpr fun i hi₂ hiR ↦ by
    simp only [Set.mem_singleton_iff, Fin.ext_iff, v1] at hi₂
    simp only [R, Set.mem_ofPred_eq] at hiR; omega
  have hcard := h hI₁ hI₂
  rw [Set.ncard_union_eq hd₁, Set.ncard_union_eq hd₂,
    Set.ncard_pair (by simp [Fin.ext_iff, v0, v2]), Set.ncard_singleton] at hcard
  omega

/-- For `2 ≤ k`, the canonical path graph `SimpleGraph.pathGraph k` is well-covered if and only if
`k = 2` or `k = 4`. -/
theorem isWellCovered_pathGraph_iff {k : ℕ} (hk : 2 ≤ k) :
    (SimpleGraph.pathGraph k).IsWellCovered ↔ k = 2 ∨ k = 4 := by
  constructor
  · intro h
    by_contra hnot
    rcases (show k = 3 ∨ 5 ≤ k by omega) with rfl | h5
    · exact SimpleGraph.not_isWellCovered_pathGraph_three h
    · exact not_isWellCovered_pathGraph_of_five_le h5 h
  · rintro (rfl | rfl)
    · rw [SimpleGraph.pathGraph_two_eq_top]; exact SimpleGraph.isWellCovered_top
    · exact SimpleGraph.isVeryWellCovered_pathGraph_four.1

end CompleteCyclesAndPaths

end Papers.arxiv_1710_03785
