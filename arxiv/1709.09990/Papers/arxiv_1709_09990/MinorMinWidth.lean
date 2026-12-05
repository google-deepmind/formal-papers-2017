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

public import CslibFrontier.DataStructure.DisjointSet.Spec
public import PaperLib.Combinatorics.GraphMinor.Contraction
public import Papers.arxiv_1709_09990.Algorithm

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination

/-!
# Minor-Min-Width (MMW), Degree Lower Bounds, and Implicit Disjoint-Set Contraction

This module formalizes Section 3.3 (`main.tex:171-179`) and the implicit contraction analysis of
Section 4.4 (`main.tex:394`) of Tom C. van der Zanden and Hans L. Bodlaender,
"Computing Treewidth on the GPU" (`arXiv:1709.09990`):

- **Degree lower bounds on treewidth (`main.tex:173`, citing Gogate–Dechter and
  Bodlaender–Koster)**:
  `minDegree_le_treewidth` (`G.minDegree ≤ G.treewidth`) and `secondMinDegree_le_treewidth`
  (`secondMinDegree G ≤ G.treewidth` whenever `2 ≤ |V|`, proved from Dirac's simplicial-vertex
  theorem in `PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination`).
- **Exact common-neighbor degree update under edge contraction (`main.tex:177, 394`)**:
  when contracting an edge `u v` in `H` (`H.contractEdge s(u, v)`), the merged vertex has degree
  `H.degree v + H.degree u - 2 - |N_H(v) ∩ N_H(u)|` (`degree_contractEdge_merged`), common
  neighbors lose degree `1` (`degree_contractEdge_other_of_common_neighbor`), and non-common
  neighbors keep their degree unchanged (`degree_contractEdge_other_of_not_common_neighbor`).
- **Disjoint-set Minor-Min-Width (MMW) heuristic (`main.tex:173-179`)**:
  using `Cslib.DataStructure.DisjointSet.Partition n` (`CslibFrontier`) and
  `SimpleGraph.quotientGraph` / `IsConnectedSetoid.isMinor_quotientGraph` (`PaperLib`), we
  define both standard `minorMinWidth` and the second-smallest-degree variant
  `minorMinWidthSecond`, proving `minorMinWidth G ≤ G.treewidth` and
  `minorMinWidthSecond G ≤ G.treewidth`.
- **Exactness of MMW state pruning (`main.tex:173-175`)**:
  discarding states `S` whose remaining graph `elimGraph G S` has MMW lower bound `> k` never
  discards any extendable state (`wavefrontPruned_early_nonempty_iff`).
- **Implicit contraction without copying `elimGraph G S` (`main.tex:175-179, 394`)**:
  defining contracted adjacency directly from the original graph `G`, eliminated set `S`, and
  disjoint-set partition `p` yields a graph canonically isomorphic to
  `(elimGraph G S).quotientGraph (activeSetoid S p)` (`implicitContractedGraphIso`).

## Main definitions

- `Papers.arxiv_1709_09990.secondMinDegree`
- `Papers.arxiv_1709_09990.mmwLoop`, `Papers.arxiv_1709_09990.minorMinWidth`,
  `Papers.arxiv_1709_09990.minorMinWidthSecond`
- `Papers.arxiv_1709_09990.wavefrontStepPruned`, `Papers.arxiv_1709_09990.wavefrontPruned`
- `Papers.arxiv_1709_09990.implicitContractedGraph`

## Main results

- `Papers.arxiv_1709_09990.minDegree_le_treewidth`,
  `Papers.arxiv_1709_09990.secondMinDegree_le_treewidth`,
  `Papers.arxiv_1709_09990.minDegree_le_secondMinDegree`
- `Papers.arxiv_1709_09990.degree_contractEdge_merged`,
  `Papers.arxiv_1709_09990.degree_contractEdge_other_of_common_neighbor`,
  `Papers.arxiv_1709_09990.degree_contractEdge_other_of_not_common_neighbor`
- `Papers.arxiv_1709_09990.minorMinWidth_le_treewidth`,
  `Papers.arxiv_1709_09990.minorMinWidthSecond_le_treewidth`
- `Papers.arxiv_1709_09990.wavefrontPruned_early_nonempty_iff`
- `Papers.arxiv_1709_09990.implicitContractedGraphIso`
-/

public section

namespace Papers.arxiv_1709_09990

open SimpleGraph
open Cslib.DataStructure.DisjointSet

section DegreeLowerBounds

variable {V : Type*} [Fintype V]

/-- **Minimum-degree lower bound on treewidth (`main.tex:173`)**:
for any finite graph `G`, `G.minDegree ≤ G.treewidth`. -/
theorem minDegree_le_treewidth (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minDegree ≤ G.treewidth := by
  classical
  rcases isEmpty_or_nonempty V with hemp | hne
  · simp [SimpleGraph.minDegree]
  · obtain ⟨H, hle, hch, hcl⟩ :=
      treewidth_le_iff_exists_isChordal_supergraph.mp (le_refl G.treewidth)
    obtain ⟨v, hv⟩ := hch.exists_isSimplicial
    let K : Finset V := insert v (H.neighborFinset v)
    have hKcl : H.IsClique (K : Set V) := by
      rw [Finset.coe_insert, isClique_insert]
      exact ⟨by simpa [SimpleGraph.isSimplicial_iff] using hv,
        fun u hu _ ↦ by simpa using hu⟩
    have hv_not : v ∉ H.neighborFinset v := by simp
    have hHdeg : H.degree v + 1 ≤ H.cliqueNum := by
      have hcard : K.card = H.degree v + 1 := by
        rw [Finset.card_insert_of_notMem hv_not, H.card_neighborFinset_eq_degree]
      exact hcard ▸ hKcl.card_le_cliqueNum
    have hGdeg : G.degree v ≤ H.degree v := by
      rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun u hu ↦ by
        rw [mem_neighborFinset] at hu ⊢; exact hle hu
    have hmin : G.minDegree ≤ G.degree v := G.minDegree_le_degree v
    omega

/-- The second-smallest vertex degree of a finite graph `G` (`main.tex:173`): the least `k` such
that at least two distinct vertices of `G` have degree `≤ k`. -/
noncomputable def secondMinDegree (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {k : ℕ | ∃ u v : V, u ≠ v ∧ G.degree u ≤ k ∧ G.degree v ≤ k}

/-- Characterization of `secondMinDegree G ≤ k` when `2 ≤ Fintype.card V`. -/
theorem secondMinDegree_le_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) {k : ℕ} :
    secondMinDegree G ≤ k ↔ ∃ u v : V, u ≠ v ∧ G.degree u ≤ k ∧ G.degree v ≤ k := by
  have hne : {m : ℕ | ∃ u v : V, u ≠ v ∧ G.degree u ≤ m ∧ G.degree v ≤ m}.Nonempty := by
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    exact ⟨Fintype.card V, u, v, huv, le_of_lt (G.degree_lt_card_verts u),
      le_of_lt (G.degree_lt_card_verts v)⟩
  constructor
  · intro hle
    obtain ⟨u, v, huv, hu, hv⟩ := Nat.sInf_mem hne
    exact ⟨u, v, huv, hu.trans hle, hv.trans hle⟩
  · intro h
    exact Nat.sInf_le h

/-- `G.minDegree ≤ secondMinDegree G` whenever `2 ≤ Fintype.card V`. -/
theorem minDegree_le_secondMinDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) : G.minDegree ≤ secondMinDegree G := by
  obtain ⟨u, _, _, hu, _⟩ := (secondMinDegree_le_iff (G := G) hcard).mp le_rfl
  exact (G.minDegree_le_degree u).trans hu

/-- **Second-smallest-degree lower bound on treewidth (`main.tex:173`, citing Bodlaender–Koster)**:
for any finite graph `G` with at least `2` vertices, `secondMinDegree G ≤ G.treewidth`. -/
theorem secondMinDegree_le_treewidth {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) : secondMinDegree G ≤ G.treewidth := by
  classical
  rw [secondMinDegree_le_iff hcard]
  obtain ⟨H, hle, hch, hcl⟩ :=
    treewidth_le_iff_exists_isChordal_supergraph.mp (le_refl G.treewidth)
  have deg_le_of_simp : ∀ v : V, H.IsSimplicial v → G.degree v ≤ G.treewidth := by
    intro v hv
    let K : Finset V := insert v (H.neighborFinset v)
    have hKcl : H.IsClique (K : Set V) := by
      rw [Finset.coe_insert, isClique_insert]
      exact ⟨by simpa [SimpleGraph.isSimplicial_iff] using hv,
        fun u hu _ ↦ by simpa using hu⟩
    have hv_not : v ∉ H.neighborFinset v := by simp
    have hHdeg : H.degree v + 1 ≤ H.cliqueNum := by
      have hc : K.card = H.degree v + 1 := by
        rw [Finset.card_insert_of_notMem hv_not, H.card_neighborFinset_eq_degree]
      exact hc ▸ hKcl.card_le_cliqueNum
    have hGdeg : G.degree v ≤ H.degree v := by
      rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun u hu ↦ by
        rw [mem_neighborFinset] at hu ⊢; exact hle hu
    omega
  by_cases htop : H = ⊤
  · have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    exact ⟨u, v, huv, deg_le_of_simp u (htop ▸ isSimplicial_top u),
      deg_le_of_simp v (htop ▸ isSimplicial_top v)⟩
  · obtain ⟨s₁, s₂, hne, -, hs₁, hs₂⟩ := hch.exists_two_not_adj_isSimplicial_of_ne_top htop
    exact ⟨s₁, s₂, hne, deg_le_of_simp s₁ hs₁, deg_le_of_simp s₂ hs₂⟩

end DegreeLowerBounds

section ContractionDegreeUpdate

variable {W : Type*} [Fintype W]

private lemma eq_of_contractProj_eq_of_ne {W : Type*} {u v a b : W}
    (ha : a ≠ u) (hb : b ≠ u) (h : contractProj s(u, v) a = contractProj s(u, v) b) : a = b := by
  rcases contractProj_eq_iff.mp h with rfl | hpair
  · rfl
  · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact (ha rfl).elim
    · exact (hb rfl).elim

private lemma eq_of_contractProj_eq_self {W : Type*} {u v x y : W}
    (hxu : x ≠ u) (hxv : x ≠ v) (h : contractProj s(u, v) y = contractProj s(u, v) x) : y = x := by
  rcases contractProj_eq_iff.mp h with rfl | hpair
  · rfl
  · rcases Sym2.eq_iff.mp hpair with ⟨_, hxv'⟩ | ⟨_, hxu'⟩
    · exact (hxv hxv').elim
    · exact (hxu hxu').elim

/-- **Merged-vertex contraction degree update (`main.tex:177, 394`)**:
when contracting an edge `u v` (`hadj : H.Adj u v`), the degree of the merged vertex
`contractProj s(u, v) v` in `H.contractEdge s(u, v)` satisfies
`deg(merged) + 2 + |N_H(v) ∩ N_H(u)| = deg(v) + deg(u)`. -/
theorem degree_contractEdge_merged [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {u v : W} (hadj : H.Adj u v)
    [Fintype (Quotient (edgeSetoid s(u, v)))]
    [DecidableRel (H.contractEdge s(u, v)).Adj] :
    (H.contractEdge s(u, v)).degree (contractProj s(u, v) v) + 2 +
        (H.neighborFinset v ∩ H.neighborFinset u).card =
      H.degree v + H.degree u := by
  classical
  let e : Sym2 W := s(u, v)
  let π : W → Quotient (edgeSetoid e) := contractProj e
  have hπuv : π u = π v := contractProj_eq_iff.mpr (.inr rfl)
  have hnb_bij :
      ((H.neighborFinset v \ {u}) ∪ (H.neighborFinset u \ {v})).card =
        ((H.contractEdge e).neighborFinset (π v)).card := by
    refine Finset.card_bij (fun w _ ↦ π w) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_singleton,
        Finset.mem_singleton, mem_neighborFinset, mem_neighborFinset] at hw
      have hne_u : w ≠ u := hw.elim (fun h ↦ h.2) (fun h ↦ h.1.ne.symm)
      have hne_v : w ≠ v := hw.elim (fun h ↦ h.1.ne.symm) (fun h ↦ h.2)
      have hne_π : π v ≠ π w := fun h ↦
        hne_v (eq_of_contractProj_eq_self hne_u hne_v h).symm
      rw [mem_neighborFinset, contractEdge_adj_iff]
      rcases hw with ⟨hvw, _⟩ | ⟨huw, _⟩
      · exact ⟨hne_π, v, w, hvw, rfl, rfl⟩
      · exact ⟨hne_π, u, w, huw, hπuv, rfl⟩
    · intro w₁ hw₁ w₂ hw₂ hEq
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_singleton,
        Finset.mem_singleton, mem_neighborFinset, mem_neighborFinset] at hw₁ hw₂
      exact eq_of_contractProj_eq_of_ne (hw₁.elim (fun h ↦ h.2) (fun h ↦ h.1.ne.symm))
        (hw₂.elim (fun h ↦ h.2) (fun h ↦ h.1.ne.symm)) hEq
    · intro c hc
      obtain ⟨hne_c, x, y, hxy, hxv, hyc⟩ :=
        contractEdge_adj_iff.mp (((H.contractEdge e).mem_neighborFinset _ _).mp hc)
      have hy_ne_v : y ≠ v := fun h ↦ hne_c ((congrArg π h.symm).trans hyc)
      have hy_ne_u : y ≠ u := fun h ↦ hne_c ((hπuv.symm.trans (congrArg π h.symm)).trans hyc)
      refine ⟨y, ?_, hyc⟩
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_singleton,
        Finset.mem_singleton, mem_neighborFinset, mem_neighborFinset]
      rcases contractProj_eq_iff.mp hxv with rfl | hpair
      · exact .inl ⟨hxy, hy_ne_u⟩
      · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact .inr ⟨hxy, hy_ne_v⟩
        · exact .inl ⟨hxy, hy_ne_u⟩
  have hinter :
      (H.neighborFinset v \ {u}) ∩ (H.neighborFinset u \ {v}) =
        H.neighborFinset v ∩ H.neighborFinset u := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton, mem_neighborFinset]
    exact ⟨fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ ↦ ⟨h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.ne.symm⟩, ⟨h2, h1.ne.symm⟩⟩⟩
  have h1 : (H.neighborFinset v \ {u}).card + 1 = H.degree v := by
    rw [← H.card_neighborFinset_eq_degree, Finset.sdiff_singleton_eq_erase]
    exact Finset.card_erase_add_one ((H.mem_neighborFinset _ _).mpr hadj.symm)
  have h2 : (H.neighborFinset u \ {v}).card + 1 = H.degree u := by
    rw [← H.card_neighborFinset_eq_degree, Finset.sdiff_singleton_eq_erase]
    exact Finset.card_erase_add_one ((H.mem_neighborFinset _ _).mpr hadj)
  have hinc := Finset.card_union_add_card_inter (H.neighborFinset v \ {u})
    (H.neighborFinset u \ {v})
  rw [hinter, hnb_bij, (H.contractEdge e).card_neighborFinset_eq_degree] at hinc
  dsimp only [e, π] at hinc
  omega

/-- **Common-neighbor contraction degree update (`main.tex:177, 394`)**:
any vertex `x ∉ {u, v}` adjacent to both `u` and `v` has its degree reduced by exactly `1`
under `H.contractEdge s(u, v)`. -/
theorem degree_contractEdge_other_of_common_neighbor {H : SimpleGraph W} [DecidableRel H.Adj]
    {u v x : W} (hadj : H.Adj u v) (hvx : H.Adj v x) (hux : H.Adj u x)
    [Fintype (Quotient (edgeSetoid s(u, v)))]
    [DecidableRel (H.contractEdge s(u, v)).Adj] :
    (H.contractEdge s(u, v)).degree (contractProj s(u, v) x) + 1 = H.degree x := by
  classical
  let e : Sym2 W := s(u, v)
  let π : W → Quotient (edgeSetoid e) := contractProj e
  have hxu : x ≠ u := hux.ne.symm
  have hxv : x ≠ v := hvx.ne.symm
  have hπuv : π u = π v := contractProj_eq_iff.mpr (.inr rfl)
  have hnb_bij :
      ((H.neighborFinset x).erase u).card = ((H.contractEdge e).neighborFinset (π x)).card := by
    refine Finset.card_bij (fun w _ ↦ π w) ?_ ?_ ?_
    · intro w hw
      obtain ⟨_, hxw⟩ := Finset.mem_erase.mp hw
      rw [mem_neighborFinset] at hxw
      have hne_π : π x ≠ π w := fun h ↦ hxw.ne (eq_of_contractProj_eq_self hxu hxv h.symm).symm
      rw [mem_neighborFinset, contractEdge_adj_iff]
      exact ⟨hne_π, x, w, hxw, rfl, rfl⟩
    · intro w₁ hw₁ w₂ hw₂ hEq
      exact eq_of_contractProj_eq_of_ne (Finset.mem_erase.mp hw₁).1
        (Finset.mem_erase.mp hw₂).1 hEq
    · intro c hc
      obtain ⟨_, a, b, hab, hax, hbc⟩ :=
        contractEdge_adj_iff.mp (((H.contractEdge e).mem_neighborFinset _ _).mp hc)
      have ha : a = x := eq_of_contractProj_eq_self hxu hxv hax
      subst ha
      by_cases hbu : b = u
      · subst hbu
        exact ⟨v, Finset.mem_erase.mpr ⟨hadj.ne.symm, (H.mem_neighborFinset _ _).mpr hvx.symm⟩,
          hπuv.symm.trans hbc⟩
      · exact ⟨b, Finset.mem_erase.mpr ⟨hbu, (H.mem_neighborFinset _ _).mpr hab⟩, hbc⟩
  rw [← (H.contractEdge e).card_neighborFinset_eq_degree, ← hnb_bij,
    Finset.card_erase_add_one ((H.mem_neighborFinset _ _).mpr hux.symm),
    H.card_neighborFinset_eq_degree]

/-- **Non-common-neighbor contraction degree preservation (`main.tex:177, 394`)**:
any vertex `x ∉ {u, v}` that is not adjacent to both `u` and `v` keeps its exact degree under
`H.contractEdge s(u, v)`. -/
theorem degree_contractEdge_other_of_not_common_neighbor {H : SimpleGraph W} [DecidableRel H.Adj]
    {u v x : W} (hxu : x ≠ u) (hxv : x ≠ v) (hnc : ¬ (H.Adj v x ∧ H.Adj u x))
    [Fintype (Quotient (edgeSetoid s(u, v)))]
    [DecidableRel (H.contractEdge s(u, v)).Adj] :
    (H.contractEdge s(u, v)).degree (contractProj s(u, v) x) = H.degree x := by
  classical
  let e : Sym2 W := s(u, v)
  let π : W → Quotient (edgeSetoid e) := contractProj e
  rw [← (H.contractEdge e).card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij (fun w _ ↦ π w) ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset] at hw
    have hne_π : π x ≠ π w := fun h ↦ hw.ne (eq_of_contractProj_eq_self hxu hxv h.symm).symm
    rw [mem_neighborFinset, contractEdge_adj_iff]
    exact ⟨hne_π, x, w, hw, rfl, rfl⟩
  · intro w₁ hw₁ w₂ hw₂ hEq
    rw [mem_neighborFinset] at hw₁ hw₂
    rcases contractProj_eq_iff.mp hEq with rfl | hpair
    · rfl
    · exfalso
      rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnc ⟨hw₂.symm, hw₁.symm⟩
      · exact hnc ⟨hw₁.symm, hw₂.symm⟩
  · intro c hc
    obtain ⟨_, a, b, hab, hax, hbc⟩ :=
      contractEdge_adj_iff.mp (((H.contractEdge e).mem_neighborFinset _ _).mp hc)
    have ha : a = x := eq_of_contractProj_eq_self hxu hxv hax
    subst ha
    exact ⟨b, (H.mem_neighborFinset _ _).mpr hab, hbc⟩

end ContractionDegreeUpdate

section DisjointSetMMW

variable {n : ℕ}

/-- The discrete partition `Partition.discrete n` is `G`-connected for every graph `G`. -/
theorem isConnectedSetoid_discrete (G : SimpleGraph (Fin n)) :
    G.IsConnectedSetoid (Partition.discrete n).toSetoid := by
  rw [isConnectedSetoid_iff]
  intro v
  rw [connected_iff]
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨v, Partition.rel_discrete_eq_true.mpr rfl⟩⟩⟩
  have hxv : x = v := Partition.rel_discrete_eq_true.mp hx
  have hyv : y = v := Partition.rel_discrete_eq_true.mp hy
  subst hxv; subst hyv; exact .refl _

/-- Merging two adjacent equivalence classes of a `G`-connected `Partition n` yields a
`G`-connected `Partition n` (`main.tex:173, 177`). -/
theorem isConnectedSetoid_merge_of_quotientAdj {G : SimpleGraph (Fin n)} {p : Partition n}
    (hp : G.IsConnectedSetoid p.toSetoid) {x y : Fin n}
    (hadj : (G.quotientGraph p.toSetoid).Adj (Quotient.mk p.toSetoid x)
      (Quotient.mk p.toSetoid y)) :
    G.IsConnectedSetoid (p.merge x y).toSetoid := by
  obtain ⟨-, a, b, hab, hax, hby⟩ := quotientGraph_adj_iff.mp hadj
  have hax_rel : p.rel a x = true := Quotient.exact hax
  have hby_rel : p.rel b y = true := Quotient.exact hby
  rw [isConnectedSetoid_iff] at hp ⊢
  intro v
  rw [connected_iff]
  refine ⟨fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ?_, ⟨⟨v, (p.merge x y).refl v⟩⟩⟩
  have lift_reach : ∀ {w₁ w₂ : Fin n} (hw₁ : (p.merge x y).rel w₁ v = true)
      (hw₂ : (p.merge x y).rel w₂ v = true),
      p.rel w₁ w₂ = true →
      (G.induce {z | (p.merge x y).toSetoid.r z v}).Reachable ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ := by
    intro w₁ w₂ hw₁ hw₂ hrel
    obtain ⟨q⟩ := (hp w₂).preconnected ⟨w₁, hrel⟩ ⟨w₂, p.refl w₂⟩
    let φ : G.induce {z | p.toSetoid.r z w₂} →g G.induce {z | (p.merge x y).toSetoid.r z v} :=
      { toFun := fun z ↦ ⟨z.1, (p.merge x y).trans
          (Partition.rel_merge_eq_true.mpr (.inl z.2)) hw₂⟩
        map_rel' := fun h ↦ h }
    exact ⟨q.map φ⟩
  by_cases hvxy : p.rel v x = true ∨ p.rel v y = true
  · have ha_mem : (p.merge x y).rel a v = true := by
      rcases hvxy with hvx | hvy
      · exact Partition.rel_merge_eq_true.mpr (.inl (p.trans hax_rel (p.symm hvx)))
      · exact Partition.rel_merge_eq_true.mpr (.inr (.inl ⟨hax_rel, p.symm hvy⟩))
    have hb_mem : (p.merge x y).rel b v = true := by
      rcases hvxy with hvx | hvy
      · exact Partition.rel_merge_eq_true.mpr (.inr (.inr ⟨hby_rel, p.symm hvx⟩))
      · exact Partition.rel_merge_eq_true.mpr (.inl (p.trans hby_rel (p.symm hvy)))
    have to_a : ∀ {w : Fin n} (hw : (p.merge x y).rel w v = true),
        (G.induce {z | (p.merge x y).toSetoid.r z v}).Reachable ⟨w, hw⟩ ⟨a, ha_mem⟩ := by
      intro w hw
      have hwx_or_wy : p.rel w x = true ∨ p.rel w y = true := by
        rcases Partition.rel_merge_eq_true.mp hw with hwv | ⟨hwx, _⟩ | ⟨hwy, _⟩
        · exact hvxy.elim (fun h ↦ .inl (p.trans hwv h)) (fun h ↦ .inr (p.trans hwv h))
        · exact .inl hwx
        · exact .inr hwy
      rcases hwx_or_wy with hwx | hwy
      · exact lift_reach hw ha_mem (p.trans hwx (p.symm hax_rel))
      · exact (lift_reach hw hb_mem (p.trans hwy (p.symm hby_rel))).trans
          (Adj.reachable (show (G.induce _).Adj ⟨b, hb_mem⟩ ⟨a, ha_mem⟩ from hab.symm))
    exact (to_a hu₁).trans (to_a hu₂).symm
  · push Not at hvxy
    have h1 : p.rel u₁ v = true := by
      rcases Partition.rel_merge_eq_true.mp hu₁ with h | ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h
      · exact absurd (p.symm h2) hvxy.2
      · exact absurd (p.symm h2) hvxy.1
    have h2 : p.rel u₂ v = true := by
      rcases Partition.rel_merge_eq_true.mp hu₂ with h | ⟨_, h2'⟩ | ⟨_, h2'⟩
      · exact h
      · exact absurd (p.symm h2') hvxy.2
      · exact absurd (p.symm h2') hvxy.1
    exact lift_reach hu₁ hu₂ (p.trans h1 (p.symm h2))

/-- Any `G`-connected partition quotient has treewidth at most `G.treewidth` (`main.tex:173`). -/
theorem treewidth_quotientGraph_le {G : SimpleGraph (Fin n)} {p : Partition n}
    (hp : G.IsConnectedSetoid p.toSetoid) :
    (G.quotientGraph p.toSetoid).treewidth ≤ G.treewidth :=
  hp.isMinor_quotientGraph.treewidth_le

/-- Degree lower bound at a single quotient state `H`: `H.minDegree`, or `secondMinDegree H`
when `useSecond = true` and `2 ≤ Fintype.card W` (`main.tex:173`). -/
noncomputable def mmwStateBound {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (useSecond : Bool) : ℕ :=
  if useSecond && decide (2 ≤ Fintype.card W) then secondMinDegree H else H.minDegree

/-- `mmwStateBound H useSecond ≤ H.treewidth` unconditionally. -/
theorem mmwStateBound_le_treewidth {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (useSecond : Bool) :
    mmwStateBound H useSecond ≤ H.treewidth := by
  dsimp only [mmwStateBound]
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact secondMinDegree_le_treewidth h.2
  · exact minDegree_le_treewidth H

/-- Helper selecting a minimum-degree vertex and a minimum-degree neighbor (if any) in
`G.quotientGraph p.toSetoid` (`main.tex:173, 177`). -/
noncomputable def pickMMWContraction (G : SimpleGraph (Fin n)) (p : Partition n) :
    Option (Fin n × Fin n) := by
  classical
  let H := G.quotientGraph p.toSetoid
  exact
    if _hne : Nonempty (Quotient p.toSetoid) then
      let c₁ := Finset.univ.filter fun c : Quotient p.toSetoid ↦ H.degree c = H.minDegree
      if hc₁ : c₁.Nonempty then
        let v₁ := hc₁.choose
        let nbrs := H.neighborFinset v₁
        if hnbr : nbrs.Nonempty then
          let minD := nbrs.inf' hnbr (fun c ↦ H.degree c)
          let mins := nbrs.filter (fun c ↦ H.degree c = minD)
          if hmin : mins.Nonempty then
            some (Quotient.out v₁, Quotient.out hmin.choose)
          else none
        else none
      else none
    else none

private lemma pickMMWContraction_spec {G : SimpleGraph (Fin n)} {p : Partition n} {x y : Fin n}
    (h : pickMMWContraction G p = some (x, y)) :
    (G.quotientGraph p.toSetoid).Adj (Quotient.mk p.toSetoid x) (Quotient.mk p.toSetoid y) ∧
    p.rel x y = false := by
  classical
  unfold pickMMWContraction at h
  dsimp only at h
  split_ifs at h with hne hc₁ hnbr hmin
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hv₂_mem : hmin.choose ∈ (G.quotientGraph p.toSetoid).neighborFinset hc₁.choose :=
      (Finset.mem_filter.mp hmin.choose_spec).1
    have hadj : (G.quotientGraph p.toSetoid).Adj hc₁.choose hmin.choose :=
      ((G.quotientGraph p.toSetoid).mem_neighborFinset _ _).mp hv₂_mem
    have hq₁ : Quotient.mk p.toSetoid (Quotient.out hc₁.choose) = hc₁.choose :=
      Quotient.out_eq _
    have hq₂ : Quotient.mk p.toSetoid (Quotient.out hmin.choose) = hmin.choose :=
      Quotient.out_eq _
    refine ⟨hq₁.symm ▸ hq₂.symm ▸ hadj, ?_⟩
    rw [Bool.eq_false_iff]
    intro hrel
    have heq : Quotient.mk p.toSetoid (Quotient.out hc₁.choose) =
        Quotient.mk p.toSetoid (Quotient.out hmin.choose) := Quotient.sound hrel
    rw [hq₁, hq₂] at heq
    exact hadj.ne heq

/-- **Minor-Min-Width (MMW) contraction loop (`main.tex:173`)**: executes up to `steps` rounds of
selecting a minimum-degree vertex in `G.quotientGraph p.toSetoid`, contracting it with a
minimum-degree neighbor in `p`, and tracking the maximum observed degree lower bound. -/
noncomputable def mmwLoop (G : SimpleGraph (Fin n)) (useSecond : Bool) :
    ℕ → Partition n → ℕ → ℕ
  | 0, p, best => by
    classical
    exact max best (mmwStateBound (G.quotientGraph p.toSetoid) useSecond)
  | steps + 1, p, best => by
    classical
    let cur := mmwStateBound (G.quotientGraph p.toSetoid) useSecond
    let best' := max best cur
    exact match pickMMWContraction G p with
      | none => best'
      | some (x, y) => mmwLoop G useSecond steps (p.merge x y) best'

/-- Standard Minor-Min-Width lower bound (`main.tex:173`, Gogate–Dechter). Since each contraction
decreases `p.numComponents` by `1` starting from `n`, `n` steps run to full completion. -/
noncomputable def minorMinWidth (G : SimpleGraph (Fin n)) : ℕ :=
  mmwLoop G false n (Partition.discrete n) 0

/-- Improved Minor-Min-Width lower bound using the second-smallest degree (`main.tex:173`,
Bodlaender–Koster). -/
noncomputable def minorMinWidthSecond (G : SimpleGraph (Fin n)) : ℕ :=
  mmwLoop G true n (Partition.discrete n) 0

private lemma mmwLoop_le_treewidth (G : SimpleGraph (Fin n)) (useSecond : Bool) :
    ∀ (steps : ℕ) (p : Partition n) (best : ℕ),
      G.IsConnectedSetoid p.toSetoid → best ≤ G.treewidth →
      mmwLoop G useSecond steps p best ≤ G.treewidth := by
  intro steps
  induction steps with
  | zero =>
    intro p best hp hbest
    classical
    dsimp only [mmwLoop]
    exact max_le hbest ((mmwStateBound_le_treewidth _ useSecond).trans
      (treewidth_quotientGraph_le hp))
  | succ steps ih =>
    intro p best hp hbest
    classical
    dsimp only [mmwLoop]
    have hbest' :
        max best (mmwStateBound (G.quotientGraph p.toSetoid) useSecond) ≤ G.treewidth :=
      max_le hbest ((mmwStateBound_le_treewidth _ useSecond).trans (treewidth_quotientGraph_le hp))
    cases hpick : pickMMWContraction G p with
    | none => exact hbest'
    | some xy =>
      rcases xy with ⟨x, y⟩
      have hspec := pickMMWContraction_spec hpick
      exact ih (p.merge x y) _ (isConnectedSetoid_merge_of_quotientAdj hp hspec.1) hbest'

/-- **Soundness of Minor-Min-Width (`main.tex:173`)**:
for every graph `G` on `Fin n`, `minorMinWidth G ≤ G.treewidth`. -/
theorem minorMinWidth_le_treewidth (G : SimpleGraph (Fin n)) :
    minorMinWidth G ≤ G.treewidth :=
  mmwLoop_le_treewidth G false n (Partition.discrete n) 0
    (isConnectedSetoid_discrete G) (Nat.zero_le _)

/-- **Soundness of improved Minor-Min-Width (`main.tex:173`)**:
for every graph `G` on `Fin n`, `minorMinWidthSecond G ≤ G.treewidth`. -/
theorem minorMinWidthSecond_le_treewidth (G : SimpleGraph (Fin n)) :
    minorMinWidthSecond G ≤ G.treewidth :=
  mmwLoop_le_treewidth G true n (Partition.discrete n) 0
    (isConnectedSetoid_discrete G) (Nat.zero_le _)

end DisjointSetMMW

section MMWPruning

variable {V : Type*} [Fintype V]

/-- A treewidth-sound heuristic lower bound on eliminated graphs `elimGraph G (S : Set V)`
(`main.tex:173-175`). -/
def IsSoundElimLowerBound (G : SimpleGraph V) (lb : Finset V → ℕ) : Prop :=
  ∀ S : Finset V, lb S ≤ (elimGraph G (S : Set V)).treewidth

/-- Instantiating `minorMinWidth` on `elimGraph G (S : Set V)` (via `Fintype.equivFin`) yields a
sound elimination lower bound (`main.tex:173-175`). -/
noncomputable def elimMMW (G : SimpleGraph V) (S : Finset V) : ℕ := by
  classical
  let e := Fintype.equivFin {x : V // x ∉ (S : Set V)}
  exact minorMinWidth ((elimGraph G (S : Set V)).map e)

/-- `elimMMW G` is a sound treewidth lower bound on `elimGraph G S`. -/
theorem isSoundElimLowerBound_elimMMW (G : SimpleGraph V) :
    IsSoundElimLowerBound G (elimMMW G) := by
  intro S
  classical
  let e := Fintype.equivFin {x : V // x ∉ (S : Set V)}
  have hiso : (elimGraph G (S : Set V)).map e ≃g elimGraph G (S : Set V) :=
    (Iso.map e (elimGraph G (S : Set V))).symm
  dsimp only [elimMMW]
  exact (minorMinWidth_le_treewidth _).trans (le_of_eq hiso.treewidth_eq)

/-- Improved `minorMinWidthSecond` instantiated on `elimGraph G (S : Set V)`. -/
noncomputable def elimMMWSecond (G : SimpleGraph V) (S : Finset V) : ℕ := by
  classical
  let e := Fintype.equivFin {x : V // x ∉ (S : Set V)}
  exact minorMinWidthSecond ((elimGraph G (S : Set V)).map e)

/-- `elimMMWSecond G` is a sound treewidth lower bound on `elimGraph G S`. -/
theorem isSoundElimLowerBound_elimMMWSecond (G : SimpleGraph V) :
    IsSoundElimLowerBound G (elimMMWSecond G) := by
  intro S
  classical
  let e := Fintype.equivFin {x : V // x ∉ (S : Set V)}
  have hiso : (elimGraph G (S : Set V)).map e ≃g elimGraph G (S : Set V) :=
    (Iso.map e (elimGraph G (S : Set V))).symm
  dsimp only [elimMMWSecond]
  exact (minorMinWidthSecond_le_treewidth _).trans (le_of_eq hiso.treewidth_eq)

/-- Lower-bound-pruned BFS wavefront step (`main.tex:173-175`): keeps `insert v S` only when
`elimDeg G S v ≤ k` and `lb (insert v S) ≤ k`. -/
noncomputable def wavefrontStepPruned (G : SimpleGraph V) (lb : Finset V → ℕ) (k : ℕ)
    (inp : Finset (Finset V)) : Finset (Finset V) := by
  classical
  exact inp.biUnion fun S ↦
    (Finset.univ.filter fun v ↦ v ∉ S ∧ elimDeg G S v ≤ k ∧ lb (insert v S) ≤ k).image
      (fun v ↦ insert v S)

/-- Level-`i` lower-bound-pruned BFS wavefront (`main.tex:173-175`). -/
noncomputable def wavefrontPruned (G : SimpleGraph V) (lb : Finset V → ℕ) (k : ℕ) :
    ℕ → Finset (Finset V)
  | 0 => if lb ∅ ≤ k then {∅} else ∅
  | i + 1 => wavefrontStepPruned G lb k (wavefrontPruned G lb k i)

/-- **Exactness of MMW-pruned wavefront search (`main.tex:173-175`)**:
for any sound elimination lower bound `lb` (in particular `elimMMW G` or `elimMMWSecond G`),
pruning states with `lb S > k` decides `G.treewidth ≤ k` with zero loss of exactness. -/
theorem wavefrontPruned_early_nonempty_iff {G : SimpleGraph V} {lb : Finset V → ℕ}
    (hlb : IsSoundElimLowerBound G lb) {k : ℕ} :
    (wavefrontPruned G lb k (Fintype.card V - 1 - k)).Nonempty ↔ G.treewidth ≤ k := by
  classical
  have hsub : ∀ i, wavefrontPruned G lb k i ⊆ wavefront G k i := by
    intro i
    induction i with
    | zero =>
      rw [wavefront_zero]
      dsimp only [wavefrontPruned]
      split_ifs
      · exact Finset.Subset.rfl
      · exact Finset.empty_subset _
    | succ i ih =>
      intro T hT
      dsimp only [wavefrontPruned, wavefrontStepPruned] at hT
      rw [Finset.mem_biUnion] at hT
      rcases hT with ⟨S, hS, hTS⟩
      rw [Finset.mem_image] at hTS
      rcases hTS with ⟨v, hv, rfl⟩
      rw [Finset.mem_filter] at hv
      have hS_wf : S ∈ wavefront G k i := ih hS
      obtain ⟨hScard, hSfeas⟩ := mem_wavefront_iff.mp hS_wf
      exact mem_wavefront_iff.mpr ⟨by rw [Finset.card_insert_of_notMem hv.2.1, hScard],
        .insert hSfeas hv.2.1 hv.2.2.1⟩
  constructor
  · intro hne
    exact wavefront_early_nonempty_iff.mp (hne.mono (hsub _))
  · intro htw
    obtain ⟨σ, hσ⟩ := treewidth_le_iff_exists_elimOrdering.mp htw
    have hprefix_in : ∀ m (hm : m ≤ Fintype.card V),
        ∃ S ∈ wavefrontPruned G lb k m, ∀ v, v ∈ S ↔ (σ.symm v).val < m := by
      intro m
      induction m with
      | zero =>
        intro _
        have hlb0 : lb ∅ ≤ k := by
          have h1 := hlb ∅
          have hiso : elimGraph G ((∅ : Finset V) : Set V) ≃g G := by
            rw [Finset.coe_empty]
            exact elimGraphEmptyIso G
          rw [hiso.treewidth_eq] at h1
          exact h1.trans htw
        exact ⟨∅, by simp [wavefrontPruned, hlb0], fun v ↦ by simp⟩
      | succ m ih =>
        intro hm
        obtain ⟨S, hS_in, hS_mem⟩ := ih (by omega)
        let i : Fin (Fintype.card V) := ⟨m, hm⟩
        have hv_notMem : σ i ∉ S := by rw [hS_mem]; simp [i]
        have hS_eq : S = prefixSet σ i := by
          ext u; rw [hS_mem, mem_prefixSet_iff]; exact Iff.rfl
        have hdeg : elimDeg G S (σ i) ≤ k := by
          rw [hS_eq]; exact elimWidth_le_iff.mp hσ i
        let S' : Finset V := insert (σ i) S
        have hS'_mem : ∀ v, v ∈ S' ↔ (σ.symm v).val < m + 1 := fun v ↦ by
          rw [Finset.mem_insert, hS_mem]
          constructor
          · rintro (rfl | hlt)
            · simp [i]
            · exact Nat.lt_succ_of_lt hlt
          · intro hlt
            by_cases hEq : (σ.symm v).val = m
            · left
              have hfin : σ.symm v = i := Fin.ext hEq
              rw [← hfin, Equiv.apply_symm_apply]
            · right; omega
        have hS'_card : S'.card = m + 1 := by
          have hScard : S.card = m := by
            rw [hS_eq, card_prefixSet]
          rw [Finset.card_insert_of_notMem hv_notMem, hScard]
        have hpre' : ∀ j : Fin (Fintype.card V), σ j ∈ S' ↔ j.val < S'.card := fun j ↦ by
          rw [hS'_card, hS'_mem]; simp
        have hlb' : lb S' ≤ k :=
          (hlb S').trans (elimGraph_treewidth_le_of_prefix_extension hσ hpre')
        refine ⟨S', ?_, hS'_mem⟩
        dsimp only [wavefrontPruned, wavefrontStepPruned]
        rw [Finset.mem_biUnion]
        refine ⟨S, hS_in, Finset.mem_image.mpr ⟨σ i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hv_notMem, hdeg, hlb'⟩, rfl⟩⟩
    obtain ⟨S, hS, _⟩ := hprefix_in (Fintype.card V - 1 - k) (by omega)
    exact ⟨S, hS⟩

end MMWPruning

section ImplicitContraction

variable {n : ℕ}

/-- Active-vertex restriction of a disjoint-set `Partition n` on `{x : Fin n // x ∉ (S : Set _)}`,
modeling the paper's 2-byte-per-vertex disjoint-set representation (`main.tex:177-179`). -/
def activeSetoid (S : Finset (Fin n)) (p : Partition n) :
    Setoid {x : Fin n // x ∉ (S : Set (Fin n))} where
  r x y := p.rel x.1 y.1 = true
  iseqv := ⟨fun x ↦ p.refl x.1, fun h ↦ p.symm h, fun h₁ h₂ ↦ p.trans h₁ h₂⟩

/-- **Implicit contracted graph (`main.tex:175-179, 394`)**: defines adjacency between contracted
active equivalence classes directly from the original graph `G`, eliminated set `S`, and
disjoint-set partition `p`, without explicitly storing `elimGraph G S`. Two distinct active classes
`c₁ ≠ c₂` are adjacent iff there is a walk in `G` between representatives whose internal vertices
all lie in `S`. -/
def implicitContractedGraph (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (p : Partition n) :
    SimpleGraph (Quotient (activeSetoid S p)) where
  Adj c₁ c₂ :=
    c₁ ≠ c₂ ∧
    ∃ (x y : {u : Fin n // u ∉ (S : Set (Fin n))}),
      Quotient.mk (activeSetoid S p) x = c₁ ∧
      Quotient.mk (activeSetoid S p) y = c₂ ∧
      ∃ w : G.Walk x.1 y.1, ∀ z ∈ w.support, z = x.1 ∨ z = y.1 ∨ z ∈ S
  symm := ⟨fun _ _ ⟨hne, x, y, hx, hy, w, hw⟩ ↦
    ⟨hne.symm, y, x, hy, hx, w.reverse, fun z hz ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hz
      rcases hw z hz with rfl | rfl | hzS
      · exact .inr (.inl rfl)
      · exact .inl rfl
      · exact .inr (.inr hzS)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- **Implicit-vs-Explicit Contraction Equivalence (`main.tex:175-179, 394`)**:
computing contracted adjacency directly on `(G, S, p)` via walks through `S` yields the exact
same graph (canonically isomorphic via `Equiv.refl`) as explicitly materializing `elimGraph G S`
and taking its quotient by `activeSetoid S p`. -/
def implicitContractedGraphIso (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (p : Partition n) :
    implicitContractedGraph G S p ≃g
      (elimGraph G (S : Set (Fin n))).quotientGraph (activeSetoid S p) where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro c₁ c₂
    simp only [Equiv.refl_apply, quotientGraph_adj_iff, elimGraph_adj, mem_elimReachable_iff]
    constructor
    · rintro ⟨hne, x, y, ⟨_, _, w, hw⟩, hx, hy⟩
      exact ⟨hne, x, y, hx, hy, w, hw⟩
    · rintro ⟨hne, x, y, hx, hy, w, hw⟩
      have hxy : y.1 ≠ x.1 := fun h ↦
        hne (hx.symm.trans ((congrArg _ (Subtype.ext h.symm)).trans hy))
      exact ⟨hne, x, y, ⟨y.2, hxy, w, hw⟩, hx, hy⟩

end ImplicitContraction

end Papers.arxiv_1709_09990
