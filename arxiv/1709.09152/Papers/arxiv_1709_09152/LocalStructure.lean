module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Dreier, Philipp Kuinke, Ba Le Xuan,
   Peter Rossmanith, "Local Structure Theorems for Erdos Renyi Graphs and their Algorithmic
   Applications", arXiv:1709.09152v1, https://arxiv.org/abs/1709.09152v1. Original paper copyright
   (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1709_09152.Defs
public import PaperLib.Combinatorics.SimpleGraph.GraphBurning
public import Mathlib.MeasureTheory.Measure.Real

import Papers.arxiv_1709_09152.FiniteBernoulli
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Interval.Finset.Nat

/-!
# Locally Simple Structure of Sparse Erdős–Rényi Graphs (`arXiv:1709.09152`, Section 3.2)

Formalizes Section 3.2 (`main.tex:410-512`) of Jan Dreier, Philipp Kuinke, Ba Le Xuan, and
Peter Rossmanith, "Local Structure Theorems for Erdős–Rényi Graphs and their Algorithmic
Application" (`arXiv:1709.09152`):

1. **Lemma 2 (`\label{lem:num_h}`, `main.tex:421-434`)**: expected number of induced subgraphs
   with `k` vertices and at least `k + m` edges in `G(n, d/n)` is at most
   `k ^ (2 * k + 2 * m) * d ^ (k + m) / n ^ m`.
2. **Sharp repaired Lemma 3 (`\label{lem:lcycles}`, `main.tex:444-474`)**: the probability that
   an `r`-neighborhood has at least `m` more edges than vertices is at most
   `lcyclesConst r m * d ^ (2 * r + 1) * (d ^ (2 * r + 1) / n) ^ m` (counting the BFS root
   vertex gives `2r(m+1) + 1` vertices rather than `2r(m+1)`; see `LCyclesCounterexample.lean`
   for the disproof of the literal `d ^ (2 * r)` bound).
3. **Theorem 2 (`main.tex:480-512`) and Nowhere Dense Corollary (`main.tex:415-417`)**:
   for every `d(n) = n^{o(1)}` with `0 ≤ d(n) ≤ n` eventually, `G(n, d(n)/n)` a.a.s. belongs
   to a deterministic graph class of locally bounded treewidth, and hence is a.a.s. nowhere
   dense.

## Main definitions

- `numDenseInducedSubgraphs`: number of `k`-vertex induced subgraphs with at least `k + m` edges.
- `neighborhoodEdgeCard`: number of edges in the induced `r`-neighborhood of a vertex `v`.
- `lcyclesConst`: explicit function `f(r, m)` for the sharp repaired Lemma 3 bound.

## Main results

- `lemma_num_h`: Lemma 2 (`\label{lem:num_h}`, `main.tex:421-434`).
- `lemma_lcycles`: sharp repaired Lemma 3 (`\label{lem:lcycles}`, `main.tex:444-474`).
- `treewidth_le_two_of_connected_card_edges_le`: connected finite graphs with `|E| ≤ |V|` have
  treewidth at most `2`.
- `thm_locally_bounded_treewidth_aas`: Theorem 2 (`main.tex:480-512`).
- `cor_nowhere_dense_aas`: a.a.s. nowhere dense corollary (`main.tex:415-417`).
-/

public section

open Filter MeasureTheory SimpleGraph
open scoped ENNReal NNReal

namespace Papers.arxiv_1709_09152

/-! ### 1. Lemma 2 (`\label{lem:num_h}`): Expected Dense Induced Subgraphs -/

section LemmaNumH

/-- Number of `k`-vertex subsets `S` of `V` whose induced subgraph `G[S]` has at least
`k + m` edges. -/
noncomputable def numDenseInducedSubgraphs {V : Type*} (G : SimpleGraph V)
    (k m : ℕ) : ℕ :=
  Set.ncard {S : Finset V | S.card = k ∧ k + m ≤ (G.induce (S : Set V)).edgeSet.ncard}

/-- Number of edges in the induced `r`-neighborhood `G[N_r(v)]` of `v` in `G`. -/
noncomputable def neighborhoodEdgeCard {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (r : ℕ) : ℕ :=
  (G.induce (G.closedBallFinset v r : Set V)).edgeSet.ncard

/-- Semantic characterization of `neighborhoodEdgeCard`. -/
theorem neighborhoodEdgeCard_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (r : ℕ) :
    neighborhoodEdgeCard G v r = (G.induce (G.closedBallFinset v r : Set V)).edgeSet.ncard := by
  rfl

/-- Explicit constant `f(r, m)` for the sharp repaired Lemma 3 (`\label{lem:lcycles}`) bound. -/
def lcyclesConst (r m : ℕ) : ℝ :=
  let K := 2 * r * (m + 1) + 1
  max ((2 : ℝ) ^ r) ((K : ℝ) * (K : ℝ) ^ (2 * K + 2 * m))

/-- Positivity of the repaired Lemma 3 constant `lcyclesConst r m`. -/
theorem lcyclesConst_pos (r m : ℕ) : 0 < lcyclesConst r m := by
  unfold lcyclesConst
  exact lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ r) (le_max_left _ _)

private lemma choose_le_pow (a b : ℕ) : a.choose b ≤ a ^ b := by
  calc a.choose b
      = a.descFactorial b / b.factorial := Nat.choose_eq_descFactorial_div_factorial a b
    _ ≤ a.descFactorial b := Nat.div_le_self _ _
    _ ≤ a ^ b := Nat.descFactorial_le_pow a b

/-- Cardinality of edges in an induced subgraph `G[S]` expressed as a filter over non-diagonal
unordered pairs in `V`. -/
theorem induced_edgeSet_ncard_eq_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (G.induce (S : Set V)).edgeSet.ncard =
      (Finset.univ.filter fun e : {e : Sym2 V // ¬ e.IsDiag} ↦
        (∀ u ∈ e.1, u ∈ S) ∧ e.1 ∈ G.edgeSet).card := by
  classical
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  refine Finset.card_bij
    (fun e he ↦ ⟨Sym2.map Subtype.val e, by
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        have hne : x ≠ y := (G.induce (S : Set V)).ne_of_adj he
        simpa [Sym2.mk_isDiag_iff] using fun h ↦ hne (Subtype.ext h)⟩) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun u hu ↦ ?_, he⟩
      change u ∈ s(x.1, y.1) at hu
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact x.2
      · exact y.2
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)
  · intro ⟨e, hnd⟩ he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨hmemS, hedge⟩ := he
    induction e using Sym2.ind with
    | _ x y =>
      have hx : x ∈ S := hmemS x (Sym2.mem_mk_left x y)
      have hy : y ∈ S := hmemS y (Sym2.mem_mk_right x y)
      refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset]
        exact hedge
      · exact Subtype.ext rfl

private lemma pairs_card_eq_choose_two {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    (Finset.univ.filter fun e : {e : Sym2 V // ¬ e.IsDiag} ↦ ∀ u ∈ e.1, u ∈ S).card =
      S.card.choose 2 := by
  have htop := induced_edgeSet_ncard_eq_filter (⊤ : SimpleGraph V) S
  have h1 : ((⊤ : SimpleGraph V).induce (S : Set V)) = ⊤ := by
    ext ⟨x, _⟩ ⟨y, _⟩; simp [Subtype.ext_iff]
  have hcard : ((⊤ : SimpleGraph S).edgeSet).ncard = S.card.choose 2 := by
    classical
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]
  have hlhs : ((⊤ : SimpleGraph V).induce (S : Set V)).edgeSet.ncard = S.card.choose 2 := by
    rw [h1]; exact hcard
  rw [hlhs] at htop
  rw [htop]
  congr 1
  ext ⟨e, hnd⟩
  simp [hnd]

private lemma prob_induced_edges_ge_le {n k m : ℕ} {d : ℝ} (hd0 : 0 ≤ d) (hdn : d ≤ n)
    (S : Finset (Fin n)) (hS : S.card = k) :
    G(Fin n, edgeProb d n).real
      {G : SimpleGraph (Fin n) | k + m ≤ (G.induce (S : Set (Fin n))).edgeSet.ncard} ≤
      (k : ℝ) ^ (2 * k + 2 * m) * (d / (n : ℝ)) ^ (k + m) := by
  let pairs : Finset {e : Sym2 (Fin n) // ¬ e.IsDiag} :=
    Finset.univ.filter fun e ↦ ∀ u ∈ e.1, u ∈ S
  have hpairs_card : pairs.card = k.choose 2 := by
    rw [← hS]; convert pairs_card_eq_choose_two S
  have hsub :
      {G : SimpleGraph (Fin n) | k + m ≤ (G.induce (S : Set (Fin n))).edgeSet.ncard} ⊆
        ⋃ T ∈ pairs.powersetCard (k + m),
          {G : SimpleGraph (Fin n) | ∀ e ∈ T, e.1 ∈ G.edgeSet} := by
    classical
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG
    rw [induced_edgeSet_ncard_eq_filter] at hG
    let present : Finset {e : Sym2 (Fin n) // ¬ e.IsDiag} :=
      pairs.filter fun e ↦ e.1 ∈ G.edgeSet
    have hpres_eq : present =
        Finset.univ.filter fun e : {e : Sym2 (Fin n) // ¬ e.IsDiag} ↦
          (∀ u ∈ e.1, u ∈ S) ∧ e.1 ∈ G.edgeSet := by
      ext e; simp [present, pairs]
    have hkm : k + m ≤ present.card := by rw [hpres_eq]; convert hG
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hkm
    refine Set.mem_biUnion (x := T)
      (Finset.mem_powersetCard.mpr ⟨hT_sub.trans (Finset.filter_subset _ _), hT_card⟩) ?_
    intro e he
    exact (Finset.mem_filter.mp (hT_sub he)).2
  have hchoose_le : ((k.choose 2).choose (k + m) : ℝ) ≤ (k : ℝ) ^ (2 * k + 2 * m) := by
    have h1 : k.choose 2 ≤ k ^ 2 := by
      rw [Nat.choose_two_right, sq]
      exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left k (Nat.sub_le k 1))
    have h2 : (k.choose 2).choose (k + m) ≤ k ^ (2 * k + 2 * m) := by
      calc (k.choose 2).choose (k + m)
          ≤ (k.choose 2) ^ (k + m) := choose_le_pow _ _
        _ ≤ (k ^ 2) ^ (k + m) := Nat.pow_le_pow_left h1 _
        _ = k ^ (2 * k + 2 * m) := by rw [← pow_mul]; congr 1; omega
    exact_mod_cast h2
  calc G(Fin n, edgeProb d n).real
        {G : SimpleGraph (Fin n) | k + m ≤ (G.induce (S : Set (Fin n))).edgeSet.ncard}
      ≤ G(Fin n, edgeProb d n).real
          (⋃ T ∈ pairs.powersetCard (k + m),
            {G : SimpleGraph (Fin n) | ∀ e ∈ T, e.1 ∈ G.edgeSet}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ T ∈ pairs.powersetCard (k + m),
          G(Fin n, edgeProb d n).real
            {G : SimpleGraph (Fin n) | ∀ e ∈ T, e.1 ∈ G.edgeSet} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ _T ∈ pairs.powersetCard (k + m), (d / (n : ℝ)) ^ (k + m) := by
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        rw [binomialRandom_real_edgeSubset, (Finset.mem_powersetCard.mp hT).2,
          coe_edgeProb hd0 hdn]
    _ = ((k.choose 2).choose (k + m) : ℝ) * (d / (n : ℝ)) ^ (k + m) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hpairs_card]
    _ ≤ (k : ℝ) ^ (2 * k + 2 * m) * (d / (n : ℝ)) ^ (k + m) :=
        mul_le_mul_of_nonneg_right hchoose_le (pow_nonneg (div_nonneg hd0 (Nat.cast_nonneg n)) _)

/-- **Lemma 2 (`\label{lem:num_h}`, `main.tex:421-434`)**:
The expected number of induced subgraphs of `G(n, d/n)` with `k` vertices and at least `k + m`
edges is at most `k ^ (2 * k + 2 * m) * d ^ (k + m) / n ^ m`. -/
theorem lemma_num_h {n k m : ℕ} {d : ℝ} (hn : 0 < n) (hd0 : 0 ≤ d) (hdn : d ≤ n) :
    ∫ G, (numDenseInducedSubgraphs G k m : ℝ) ∂G(Fin n, edgeProb d n) ≤
      (k : ℝ) ^ (2 * k + 2 * m) * d ^ (k + m) / (n : ℝ) ^ m := by
  have hcount : ∀ G : SimpleGraph (Fin n),
      (numDenseInducedSubgraphs G k m : ℝ) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ({G : SimpleGraph (Fin n) |
            k + m ≤ (G.induce (S : Set (Fin n))).edgeSet.ncard}).indicator (fun _ ↦ (1 : ℝ)) G := by
    classical
    intro G
    let F : Finset (Finset (Fin n)) :=
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun S : Finset (Fin n) ↦
        k + m ≤ (G.induce (S : Set (Fin n))).edgeSet.ncard
    have hset : {S : Finset (Fin n) |
        S.card = k ∧ k + m ≤ (G.induce (S : Set (Fin n))).edgeSet.ncard} =
        (F : Set (Finset (Fin n))) := by
      ext S
      simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, Set.mem_ofPred_eq]
    rw [numDenseInducedSubgraphs, hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    let Ev : Set (SimpleGraph (Fin n)) :=
      {G | k + m ≤ (G.induce (S : Set (Fin n))).edgeSet.ncard}
    by_cases h : G ∈ Ev
    · simp only [show k + m ≤ (G.induce (S : Set (Fin n))).edgeSet.ncard from h,
        ↓reduceIte, Nat.cast_one]
      exact (Set.indicator_of_mem (s := Ev) h (fun _ ↦ (1 : ℝ))).symm
    · simp only [show ¬ k + m ≤ (G.induce (S : Set (Fin n))).edgeSet.ncard from h,
        ↓reduceIte, Nat.cast_zero]
      exact (Set.indicator_of_notMem (s := Ev) h (fun _ ↦ (1 : ℝ))).symm
  rw [binomialRandom_integral_eq_sum_bern]
  simp_rw [hcount, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool,
        bernWeight (edgeProb d n : ℝ) ω *
          ({G : SimpleGraph (Fin n) |
            k + m ≤ (G.induce (S : Set (Fin n))).edgeSet.ncard}).indicator (fun _ ↦ (1 : ℝ))
              (graphEdgeEquiv (Fin n) ω) =
        G(Fin n, edgeProb d n).real
          {G : SimpleGraph (Fin n) |
            k + m ≤ (G.induce (S : Set (Fin n))).edgeSet.ncard} := by
    intro S _
    let Ev : Set (SimpleGraph (Fin n)) :=
      {G | k + m ≤ (G.induce (S : Set (Fin n))).edgeSet.ncard}
    rw [binomialRandom_real_eq_bernProb, bernProb_eq_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : graphEdgeEquiv (Fin n) ω ∈ Ev
    · rw [Set.indicator_of_mem (s := Ev) h, mul_one,
        Set.indicator_of_mem (s := (graphEdgeEquiv (Fin n)) ⁻¹' Ev) h]
    · rw [Set.indicator_of_notMem (s := Ev) h, mul_zero,
        Set.indicator_of_notMem (s := (graphEdgeEquiv (Fin n)) ⁻¹' Ev) h]
  rw [Finset.sum_congr rfl hterm]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hchoose_nk : ((n.choose k : ℕ) : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast choose_le_pow n k
  calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        G(Fin n, edgeProb d n).real
          {G : SimpleGraph (Fin n) |
            k + m ≤ (G.induce (S : Set (Fin n))).edgeSet.ncard}
      ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (k : ℝ) ^ (2 * k + 2 * m) * (d / (n : ℝ)) ^ (k + m) :=
        Finset.sum_le_sum fun S hS ↦
          prob_induced_edges_ge_le hd0 hdn S (Finset.mem_powersetCard.mp hS).2
    _ = ((n.choose k : ℕ) : ℝ) * ((k : ℝ) ^ (2 * k + 2 * m) * (d / (n : ℝ)) ^ (k + m)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin]
    _ ≤ (n : ℝ) ^ k * ((k : ℝ) ^ (2 * k + 2 * m) * (d / (n : ℝ)) ^ (k + m)) :=
        mul_le_mul_of_nonneg_right hchoose_nk (by positivity)
    _ = (k : ℝ) ^ (2 * k + 2 * m) * d ^ (k + m) / (n : ℝ) ^ m := by
        rw [div_pow, pow_add (n : ℝ) k m]
        field_simp [hn_ne]

end LemmaNumH

/-! ### 2. BFS Spanning Tree Extraction and Sharp Repaired Lemma 3 (`\label{lem:lcycles}`) -/

section LemmaLCycles

private lemma bfs_exists_parent {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (r : ℕ)
    {u : V} (hu : u ∈ G.closedBallFinset v r) (hne : u ≠ v) :
    ∃ p : V, p ∈ G.closedBallFinset v r ∧ G.Adj p u ∧ G.dist v p + 1 = G.dist v u := by
  have hle : G.edist v u ≤ r := SimpleGraph.mem_closedBallFinset.mp hu
  have hfin : G.edist v u ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
  have hreach : G.Reachable v u := SimpleGraph.edist_ne_top_iff_reachable.mp hfin
  have hpos : 0 < G.dist v u := hreach.pos_dist_of_ne hne.symm
  have hcoe : (G.dist v u : ℕ∞) = G.edist v u := hreach.coe_dist_eq_edist
  have hed : G.edist v u = ((G.dist v u - 1 : ℕ) + 1 : ℕ) := by
    rw [Nat.sub_add_cancel hpos, hcoe]
  obtain ⟨p, hadj, hped⟩ := SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one hed
  have hp_fin : G.edist v p ≠ ⊤ := by rw [hped]; exact ENat.natCast_ne_top _
  have hp_reach : G.Reachable v p := SimpleGraph.edist_ne_top_iff_reachable.mp hp_fin
  have hp_dist : G.dist v p = G.dist v u - 1 := by
    have := hp_reach.coe_dist_eq_edist
    rw [hped] at this
    exact Nat.cast_injective this
  have hdist_le : G.dist v u ≤ r := by
    rw [← hcoe] at hle
    exact_mod_cast hle
  refine ⟨p, ?_, hadj, by omega⟩
  rw [SimpleGraph.mem_closedBallFinset, hped]
  exact_mod_cast (Nat.sub_le _ 1).trans hdist_le

/-- BFS parent map inside `G.closedBallFinset v r`. -/
private noncomputable def bfsParent {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (r : ℕ)
    (u : V) : V := by
  classical
  exact if h : u ∈ G.closedBallFinset v r ∧ u ≠ v then
    (bfs_exists_parent G v r h.1 h.2).choose
  else v

private lemma bfsParent_spec {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (r : ℕ)
    {u : V} (hu : u ∈ G.closedBallFinset v r) (hne : u ≠ v) :
    bfsParent G v r u ∈ G.closedBallFinset v r ∧
      G.Adj (bfsParent G v r u) u ∧
      G.dist v (bfsParent G v r u) + 1 = G.dist v u := by
  have hcond : u ∈ G.closedBallFinset v r ∧ u ≠ v := ⟨hu, hne⟩
  have hpeq : bfsParent G v r u = (bfs_exists_parent G v r hu hne).choose := by
    unfold bfsParent
    exact dite_eq_left hcond
  rw [hpeq]
  exact (bfs_exists_parent G v r hu hne).choose_spec

private lemma bfsParent_self {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (r : ℕ) :
    bfsParent G v r v = v := by
  unfold bfsParent
  have hnot : ¬ (v ∈ G.closedBallFinset v r ∧ v ≠ v) := fun h ↦ h.2 rfl
  exact dite_eq_right hnot

private noncomputable def ancList {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (r : ℕ) :
    ℕ → V → List V
  | 0, u => [u]
  | k + 1, u => u :: ancList G v r k (bfsParent G v r u)

private lemma ancList_props {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (r : ℕ) :
    ∀ (k : ℕ) (u : V), u ∈ G.closedBallFinset v r → G.dist v u = k →
      u ∈ ancList G v r k u ∧
      v ∈ ancList G v r k u ∧
      (∀ w ∈ ancList G v r k u, w ∈ G.closedBallFinset v r) ∧
      (∀ w ∈ ancList G v r k u, bfsParent G v r w ∈ ancList G v r k u) ∧
      (ancList G v r k u).length = k + 1 := by
  intro k
  induction k with
  | zero =>
    intro u hu hd0
    have hfin : G.edist v u ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) (SimpleGraph.mem_closedBallFinset.mp hu)
    have hreach : G.Reachable v u := SimpleGraph.edist_ne_top_iff_reachable.mp hfin
    have huv : u = v := (hreach.dist_eq_zero_iff.mp hd0).symm
    subst huv
    refine ⟨by simp [ancList], by simp [ancList], fun w hw ↦ ?_, fun w hw ↦ ?_, by simp [ancList]⟩
    · simp only [ancList, List.mem_singleton] at hw; subst hw; exact hu
    · simp only [ancList, List.mem_singleton] at hw; subst hw; simp [ancList, bfsParent_self]
  | succ k ih =>
    intro u hu hdk
    have huv : u ≠ v := by intro h; subst h; simp at hdk
    obtain ⟨hpB, _, hpdist⟩ := bfsParent_spec G v r hu huv
    have hpk : G.dist v (bfsParent G v r u) = k := by omega
    obtain ⟨hp_self, hv_mem, hsubB, hclosed, hlen⟩ := ih (bfsParent G v r u) hpB hpk
    refine ⟨by simp [ancList], List.mem_cons_of_mem _ hv_mem, fun w hw ↦ ?_, fun w hw ↦ ?_,
      by simp [ancList, hlen]⟩
    · rcases List.mem_cons.mp hw with rfl | hw'
      · exact hu
      · exact hsubB w hw'
    · rcases List.mem_cons.mp hw with rfl | hw'
      · exact List.mem_cons_of_mem _ hp_self
      · exact List.mem_cons_of_mem _ (hclosed w hw')

/-- **BFS excess-subgraph extraction**: if the induced `r`-neighborhood `G[N_r(v)]` has at least
`|N_r(v)| + m` edges, then `G` contains a subset `W ⊆ N_r(v)` with
`1 ≤ W.card ≤ 2 * r * (m + 1) + 1` and `|E(G[W])| ≥ W.card + m`. -/
private lemma exists_small_dense_induced_of_neighborhood {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) (r m : ℕ)
    (hge : (G.closedBallFinset v r).card + m ≤ neighborhoodEdgeCard G v r) :
    ∃ W : Finset V, 1 ≤ W.card ∧ W.card ≤ 2 * r * (m + 1) + 1 ∧
      W.card + m ≤ (G.induce (W : Set V)).edgeSet.ncard := by
  classical
  let B : Finset V := G.closedBallFinset v r
  let edgesIn (S : Finset V) : Finset {e : Sym2 V // ¬ e.IsDiag} :=
    Finset.univ.filter fun e ↦ (∀ u ∈ e.1, u ∈ S) ∧ e.1 ∈ G.edgeSet
  have hedges_card : ∀ S : Finset V, (G.induce (S : Set V)).edgeSet.ncard = (edgesIn S).card :=
    fun S ↦ induced_edgeSet_ncard_eq_filter G S
  let parentEdge (u : V) (hu : u ∈ B.erase v) : {e : Sym2 V // ¬ e.IsDiag} :=
    have hmem := Finset.mem_erase.mp hu
    have hspec := bfsParent_spec G v r hmem.2 hmem.1
    ⟨s(u, bfsParent G v r u), Sym2.mk_isDiag_iff.not.mpr hspec.2.1.symm.ne⟩
  let treeEdges : Finset {e : Sym2 V // ¬ e.IsDiag} :=
    (B.erase v).attach.image fun u ↦ parentEdge u.1 u.2
  have htree_sub : treeEdges ⊆ edgesIn B := by
    intro e he
    obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_image.mp he
    have hmem := Finset.mem_erase.mp hu
    have hspec := bfsParent_spec G v r hmem.2 hmem.1
    simp only [edgesIn, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun x hx ↦ ?_, hspec.2.1.symm⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hmem.2
    · exact hspec.1
  have htree_card_le : treeEdges.card ≤ B.card - 1 := by
    calc treeEdges.card
        ≤ (B.erase v).attach.card := Finset.card_image_le
      _ = (B.erase v).card := Finset.card_attach
      _ = B.card - 1 := Finset.card_erase_of_mem (SimpleGraph.self_mem_closedBallFinset G v r)
  have hB_pos : 1 ≤ B.card := SimpleGraph.one_le_card_closedBallFinset G v r
  have hdiff_ge : m + 1 ≤ (edgesIn B \ treeEdges).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card htree_sub
    have h2 : B.card + m ≤ (edgesIn B).card := by rwa [← hedges_card B]
    omega
  obtain ⟨E₀, hE₀_sub, hE₀_card⟩ := Finset.exists_subset_card_eq hdiff_ge
  let U : Finset V := E₀.biUnion fun e ↦ {e.1.out.1, e.1.out.2}
  have hU_sub : U ⊆ B := by
    intro u hu
    obtain ⟨e, heE₀, hue⟩ := Finset.mem_biUnion.mp hu
    have heB : e ∈ edgesIn B := (Finset.mem_sdiff.mp (hE₀_sub heE₀)).1
    have hall : ∀ x ∈ e.1, x ∈ B := (Finset.mem_filter.mp heB).2.1
    have hout : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
    rw [← hout] at hall
    simp only [Finset.mem_insert, Finset.mem_singleton] at hue
    rcases hue with rfl | rfl
    · exact hall _ (Sym2.mem_mk_left _ _)
    · exact hall _ (Sym2.mem_mk_right _ _)
  have hU_card : U.card ≤ 2 * (m + 1) := by
    calc U.card
        ≤ ∑ e ∈ E₀, ({e.1.out.1, e.1.out.2} : Finset V).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ E₀, 2 := Finset.sum_le_sum fun e _ ↦ Finset.card_le_two
      _ = 2 * (m + 1) := by rw [Finset.sum_const, smul_eq_mul, hE₀_card, mul_comm]
  let ancSet (u : V) : Finset V := (ancList G v r (G.dist v u) u).toFinset
  let W : Finset V := insert v (U.biUnion ancSet)
  have hvW : v ∈ W := Finset.mem_insert_self v _
  have hW_sub : W ⊆ B := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact SimpleGraph.self_mem_closedBallFinset G w r
    · obtain ⟨u, huU, hwu⟩ := Finset.mem_biUnion.mp hw'
      have hprops := ancList_props G v r (G.dist v u) u (hU_sub huU) rfl
      exact hprops.2.2.1 w (List.mem_toFinset.mp hwu)
  have hW_closed : ∀ w ∈ W, bfsParent G v r w ∈ W := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · rw [bfsParent_self]; exact hvW
    · obtain ⟨u, huU, hwu⟩ := Finset.mem_biUnion.mp hw'
      have hprops := ancList_props G v r (G.dist v u) u (hU_sub huU) rfl
      exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨u, huU, List.mem_toFinset.mpr
          (hprops.2.2.2.1 w (List.mem_toFinset.mp hwu))⟩)
  have hW_card_le : W.card ≤ 2 * r * (m + 1) + 1 := by
    have hW_eq : W = insert v (U.biUnion fun u ↦ (ancSet u).erase v) := by
      ext w
      simp only [W, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨u, huU, hwu⟩)
        · left; rfl
        · by_cases hwv : w = v
          · left; exact hwv
          · right; exact ⟨u, huU, hwv, hwu⟩
      · rintro (rfl | ⟨u, huU, _, hwu⟩)
        · left; rfl
        · right; exact ⟨u, huU, hwu⟩
    have hanc_erase : ∀ u ∈ U, ((ancSet u).erase v).card ≤ r := by
      intro u huU
      have huB : u ∈ B := hU_sub huU
      have hprops := ancList_props G v r (G.dist v u) u huB rfl
      have hv_anc : v ∈ ancSet u := List.mem_toFinset.mpr hprops.2.1
      have hcard_le : (ancSet u).card ≤ G.dist v u + 1 := by
        calc (ancSet u).card
            ≤ (ancList G v r (G.dist v u) u).length := List.toFinset_card_le _
          _ = G.dist v u + 1 := hprops.2.2.2.2
      have hdist_le : G.dist v u ≤ r := by
        have hle : G.edist v u ≤ r := SimpleGraph.mem_closedBallFinset.mp huB
        have hfin : G.edist v u ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
        have hreach : G.Reachable v u := SimpleGraph.edist_ne_top_iff_reachable.mp hfin
        rw [← hreach.coe_dist_eq_edist] at hle
        exact_mod_cast hle
      rw [Finset.card_erase_of_mem hv_anc]
      omega
    calc W.card
        = (insert v (U.biUnion fun u ↦ (ancSet u).erase v)).card := by rw [hW_eq]
      _ ≤ (U.biUnion fun u ↦ (ancSet u).erase v).card + 1 := Finset.card_insert_le _ _
      _ ≤ (∑ u ∈ U, ((ancSet u).erase v).card) + 1 :=
          Nat.add_le_add_right Finset.card_biUnion_le 1
      _ ≤ (∑ _u ∈ U, r) + 1 := Nat.add_le_add_right (Finset.sum_le_sum hanc_erase) 1
      _ = U.card * r + 1 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * (m + 1) * r + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right r hU_card) 1
      _ = 2 * r * (m + 1) + 1 := by ring
  let treeEdgesW : Finset {e : Sym2 V // ¬ e.IsDiag} :=
    (W.erase v).attach.image fun w ↦
      parentEdge w.1 (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp w.2).1,
        hW_sub (Finset.mem_erase.mp w.2).2⟩)
  have htreeW_sub_tree : treeEdgesW ⊆ treeEdges := by
    intro e he
    obtain ⟨⟨w, hw⟩, _, rfl⟩ := Finset.mem_image.mp he
    have hwB : w ∈ B.erase v :=
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, hW_sub (Finset.mem_erase.mp hw).2⟩
    exact Finset.mem_image.mpr ⟨⟨w, hwB⟩, Finset.mem_attach _ _, rfl⟩
  have htreeW_sub_edges : treeEdgesW ⊆ edgesIn W := by
    intro e he
    obtain ⟨⟨w, hw⟩, _, rfl⟩ := Finset.mem_image.mp he
    have hmem := Finset.mem_erase.mp hw
    have hspec := bfsParent_spec G v r (hW_sub hmem.2) hmem.1
    simp only [edgesIn, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun x hx ↦ ?_, hspec.2.1.symm⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hmem.2
    · exact hW_closed w hmem.2
  have htreeW_card : treeEdgesW.card = W.card - 1 := by
    have hinj : Function.Injective (fun w : {w : V // w ∈ W.erase v} ↦
        parentEdge w.1 (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp w.2).1,
          hW_sub (Finset.mem_erase.mp w.2).2⟩)) := by
      intro w₁ w₂ heq
      have hsym := Sym2.eq_iff.mp (congrArg Subtype.val heq)
      rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · have hsp1 := (bfsParent_spec G v r
          (hW_sub (Finset.mem_erase.mp w₁.2).2) (Finset.mem_erase.mp w₁.2).1).2.2
        have hsp2 := (bfsParent_spec G v r
          (hW_sub (Finset.mem_erase.mp w₂.2).2) (Finset.mem_erase.mp w₂.2).1).2.2
        rw [h2, h1] at hsp1
        omega
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Finset.card_erase_of_mem hvW]
  have hE₀_sub_edges : E₀ ⊆ edgesIn W := by
    intro e he
    have heB : e ∈ edgesIn B := (Finset.mem_sdiff.mp (hE₀_sub he)).1
    simp only [edgesIn, Finset.mem_filter, Finset.mem_univ, true_and] at heB ⊢
    refine ⟨fun x hx ↦ ?_, heB.2⟩
    have hout : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
    rw [← hout, Sym2.mem_iff] at hx
    have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨e, he, by rcases hx with rfl | rfl <;> simp⟩
    have hprops := ancList_props G v r (G.dist v x) x (hU_sub hxU) rfl
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x, hxU, List.mem_toFinset.mpr hprops.1⟩)
  have hdisj : Disjoint treeEdgesW E₀ := by
    rw [Finset.disjoint_left]
    intro e het heE₀
    exact (Finset.mem_sdiff.mp (hE₀_sub heE₀)).2 (htreeW_sub_tree het)
  have hW_pos : 1 ≤ W.card := Finset.one_le_card.mpr ⟨v, hvW⟩
  refine ⟨W, hW_pos, hW_card_le, ?_⟩
  rw [hedges_card W]
  have hunion_sub : treeEdgesW ∪ E₀ ⊆ edgesIn W :=
    Finset.union_subset htreeW_sub_edges hE₀_sub_edges
  have hcard_union := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint hdisj, htreeW_card, hE₀_card] at hcard_union
  omega

/-- Auxiliary probability bound on the monotone superset event that `G` contains an induced
subgraph of size `1 ≤ k ≤ 2 * r * (m + 1) + 1` with at least `k + m` edges. -/
private lemma prob_exists_small_dense_induced_le {n r m : ℕ} {d : ℝ} (hn : 0 < n) (hd1 : 1 ≤ d)
    (hdn : d ≤ n) :
    G(Fin n, edgeProb d n).real
      {G : SimpleGraph (Fin n) |
        ∃ k ∈ Finset.Icc 1 (2 * r * (m + 1) + 1), 1 ≤ numDenseInducedSubgraphs G k m} ≤
      lcyclesConst r m * d ^ (2 * r + 1) * (d ^ (2 * r + 1) / (n : ℝ)) ^ m := by
  let K : ℕ := 2 * r * (m + 1) + 1
  have hK_pos : 1 ≤ K := by omega
  have hd0 : 0 ≤ d := by linarith
  have hsub :
      {G : SimpleGraph (Fin n) |
        ∃ k ∈ Finset.Icc 1 K, 1 ≤ numDenseInducedSubgraphs G k m} ⊆
      ⋃ k ∈ Finset.Icc 1 K,
        {G : SimpleGraph (Fin n) | 1 ≤ numDenseInducedSubgraphs G k m} := by
    rintro G ⟨k, hk, h1⟩
    exact Set.mem_biUnion hk h1
  have hmarkov : ∀ k : ℕ,
      G(Fin n, edgeProb d n).real
        {G : SimpleGraph (Fin n) | 1 ≤ numDenseInducedSubgraphs G k m} ≤
      ∫ G, (numDenseInducedSubgraphs G k m : ℝ) ∂G(Fin n, edgeProb d n) := by
    intro k
    rw [binomialRandom_real_eq_bernProb, bernProb_eq_sum, binomialRandom_integral_eq_sum_bern]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    by_cases h : 1 ≤ numDenseInducedSubgraphs (graphEdgeEquiv (Fin n) ω) k m
    · rw [Set.indicator_of_mem (show ω ∈ _ from h)]
      have h1 : (1 : ℝ) ≤ (numDenseInducedSubgraphs (graphEdgeEquiv (Fin n) ω) k m : ℝ) := by
        exact_mod_cast h
      calc bernWeight (edgeProb d n : ℝ) ω
          = bernWeight (edgeProb d n : ℝ) ω * 1 := (mul_one _).symm
        _ ≤ bernWeight (edgeProb d n : ℝ) ω *
              (numDenseInducedSubgraphs (graphEdgeEquiv (Fin n) ω) k m : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (bernWeight_nonneg (edgeProb d n).2.1 (edgeProb d n).2.2 ω)
    · rw [Set.indicator_of_notMem (show ω ∉ _ from h)]
      exact mul_nonneg (bernWeight_nonneg (edgeProb d n).2.1 (edgeProb d n).2.2 ω)
        (Nat.cast_nonneg _)
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      G(Fin n, edgeProb d n).real
        {G : SimpleGraph (Fin n) | 1 ≤ numDenseInducedSubgraphs G k m} ≤
      (K : ℝ) ^ (2 * K + 2 * m) * d ^ (K + m) / (n : ℝ) ^ m := by
    intro k hk
    have hk_le : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hnum := (hmarkov k).trans (lemma_num_h (k := k) (m := m) hn hd0 hdn)
    refine hnum.trans ?_
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg n) m)
    have hK_ge1 : (1 : ℝ) ≤ K := by exact_mod_cast hK_pos
    have hk_pow : (k : ℝ) ^ (2 * k + 2 * m) ≤ (K : ℝ) ^ (2 * K + 2 * m) := by
      calc (k : ℝ) ^ (2 * k + 2 * m)
          ≤ (K : ℝ) ^ (2 * k + 2 * m) :=
            pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hk_le) _
        _ ≤ (K : ℝ) ^ (2 * K + 2 * m) := pow_le_pow_right₀ hK_ge1 (by omega)
    have hd_pow : d ^ (k + m) ≤ d ^ (K + m) := pow_le_pow_right₀ hd1 (by omega)
    exact mul_le_mul hk_pow hd_pow (by positivity) (by positivity)
  have hcard_Icc : ((Finset.Icc 1 K).card : ℝ) = (K : ℝ) := by
    rw [Nat.card_Icc]; simp
  have hexp_eq : K + m = (2 * r + 1) + (2 * r + 1) * m := by
    dsimp only [K]; ring
  have hconst_le : (K : ℝ) * (K : ℝ) ^ (2 * K + 2 * m) ≤ lcyclesConst r m :=
    le_max_right _ _
  calc G(Fin n, edgeProb d n).real
        {G : SimpleGraph (Fin n) |
          ∃ k ∈ Finset.Icc 1 K, 1 ≤ numDenseInducedSubgraphs G k m}
      ≤ G(Fin n, edgeProb d n).real
          (⋃ k ∈ Finset.Icc 1 K,
            {G : SimpleGraph (Fin n) | 1 ≤ numDenseInducedSubgraphs G k m}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ k ∈ Finset.Icc 1 K,
          G(Fin n, edgeProb d n).real
            {G : SimpleGraph (Fin n) | 1 ≤ numDenseInducedSubgraphs G k m} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 K, (K : ℝ) ^ (2 * K + 2 * m) * d ^ (K + m) / (n : ℝ) ^ m :=
        Finset.sum_le_sum hterm
    _ = ((K : ℝ) * (K : ℝ) ^ (2 * K + 2 * m)) * (d ^ (K + m) / (n : ℝ) ^ m) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_Icc]; ring
    _ ≤ lcyclesConst r m * (d ^ (K + m) / (n : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_right hconst_le (by positivity)
    _ = lcyclesConst r m * d ^ (2 * r + 1) * (d ^ (2 * r + 1) / (n : ℝ)) ^ m := by
        rw [hexp_eq, pow_add, pow_mul, div_pow]; ring

/-- **Sharp repaired Lemma 3 (`\label{lem:lcycles}`, `main.tex:444-474`)**:
For `0 < n` and `1 ≤ d ≤ n`, the probability that `G(n, d/n)` contains an `r`-neighborhood
with at least `m` more edges than vertices is at most
`lcyclesConst r m * d ^ (2 * r + 1) * (d ^ (2 * r + 1) / n) ^ m`.
This sharpens the literal exponent `d ^ (2 * r)` in `main.tex:447` by one factor of `d` to
account for the BFS root vertex (`2r(m+1) + 1` vertices rather than `2r(m+1)`). -/
theorem lemma_lcycles {n r m : ℕ} {d : ℝ} (hn : 0 < n) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    G(Fin n, edgeProb d n).real
      {G : SimpleGraph (Fin n) |
        ∃ v : Fin n, (G.closedBallFinset v r).card + m ≤ neighborhoodEdgeCard G v r} ≤
      lcyclesConst r m * d ^ (2 * r + 1) * (d ^ (2 * r + 1) / (n : ℝ)) ^ m := by
  have hsub :
      {G : SimpleGraph (Fin n) |
        ∃ v : Fin n, (G.closedBallFinset v r).card + m ≤ neighborhoodEdgeCard G v r} ⊆
      {G : SimpleGraph (Fin n) |
        ∃ k ∈ Finset.Icc 1 (2 * r * (m + 1) + 1), 1 ≤ numDenseInducedSubgraphs G k m} := by
    rintro G ⟨v, hv⟩
    obtain ⟨W, hW1, hWle, hWedges⟩ := exists_small_dense_induced_of_neighborhood G v r m hv
    refine ⟨W.card, Finset.mem_Icc.mpr ⟨hW1, hWle⟩, ?_⟩
    rw [numDenseInducedSubgraphs, Nat.one_le_iff_ne_zero]
    exact ((Set.ncard_pos (s := {S : Finset (Fin n) |
      S.card = W.card ∧ W.card + m ≤ (G.induce (S : Set (Fin n))).edgeSet.ncard})
      (Set.toFinite _)).mpr ⟨W, rfl, hWedges⟩).ne'
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (prob_exists_small_dense_induced_le hn hd1 hdn)

end LemmaLCycles

/-! ### 3. Treewidth of Small-Excess Graphs and Theorem 2 (`main.tex:480-512`) -/

section TheoremLocallyBoundedTreewidth

/-- Any finite connected graph with at most as many edges as vertices has treewidth at most `2`. -/
theorem treewidth_le_two_of_connected_card_edges_le {W : Type*} [Finite W] {C : SimpleGraph W}
    (hconn : C.Connected) (hedges : C.edgeSet.ncard ≤ Nat.card W) :
    C.treewidth ≤ 2 := by
  classical
  have : Fintype W := Fintype.ofFinite W
  obtain ⟨v₀⟩ := hconn.nonempty
  let r : ℕ := Fintype.card W
  have hall_ball : ∀ w : W, w ∈ C.closedBallFinset v₀ r := by
    intro w
    rw [SimpleGraph.mem_closedBallFinset]
    obtain ⟨p⟩ := hconn v₀ w
    let q := p.toPath
    have hq_len : q.1.length < Fintype.card W := by
      have hnd := q.2.support_nodup
      have hle : q.1.support.length ≤ Fintype.card W := by
        simpa using hnd.length_le_card
      rw [Walk.length_support] at hle
      omega
    calc C.edist v₀ w ≤ q.1.length := SimpleGraph.edist_le q.1
      _ ≤ r := by exact_mod_cast hq_len.le
  let T : SimpleGraph W :=
    { Adj := fun a b ↦
        (a ≠ v₀ ∧ bfsParent C v₀ r a = b) ∨ (b ≠ v₀ ∧ bfsParent C v₀ r b = a)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun a h ↦ by
        rcases h with ⟨hne, heq⟩ | ⟨hne, heq⟩ <;>
        · have hspec := (bfsParent_spec C v₀ r (hall_ball a) hne).2.2
          rw [heq] at hspec; omega⟩ }
  have hTC : T ≤ C := by
    rintro a b (⟨hne, rfl⟩ | ⟨hne, rfl⟩)
    · exact (bfsParent_spec C v₀ r (hall_ball a) hne).2.1.symm
    · exact (bfsParent_spec C v₀ r (hall_ball b) hne).2.1
  have hT_acyc : T.IsAcyclic := by
    intro u c hc
    have hne_supp : c.support.toFinset.Nonempty :=
      ⟨u, List.mem_toFinset.mpr (Walk.start_mem_support c)⟩
    obtain ⟨w, hw_mem, hw_max⟩ :=
      Finset.exists_max_image c.support.toFinset (fun x ↦ C.dist v₀ x) hne_supp
    have hdeg2 : ∃ x y : W, x ≠ y ∧ T.Adj w x ∧ T.Adj w y ∧
        x ∈ c.support ∧ y ∈ c.support := by
      let c' := c.rotate w (List.mem_toFinset.mp hw_mem)
      have hc' : c'.IsCycle := hc.rotate _
      cases hc'def : c' with
      | nil => exact absurd (by rw [hc'def] at hc'; exact hc'.ne_nil) (by simp)
      | @cons _ x _ hwx rest =>
        cases hrest : rest with
        | nil =>
          exfalso
          have := hc'.three_le_length
          rw [hc'def, hrest] at this; simp at this
        | @cons _ z _ hxz rest' =>
          let hrev := c'.reverse
          cases hrevdef : hrev with
          | nil =>
            exfalso
            have hne : hrev ≠ Walk.nil := by
              intro hnil
              have hlen0 : hrev.length = 0 := by rw [hnil]; rfl
              have hlen_eq : hrev.length = c'.length := Walk.length_reverse c'
              have h3 := hc'.three_le_length
              omega
            exact hne hrevdef
          | @cons _ y _ hwy rrest =>
            have hxy : x ≠ y := by
              intro hxy_eq
              have hpen : y = c'.penultimate := by
                have hget : hrev.getVert 1 = y := by rw [hrevdef]; simp
                rw [← hget]
                simp [hrev, Walk.penultimate, Walk.getVert_reverse]
              have hlen3 : 3 ≤ c'.length := hc'.three_le_length
              have htail_nodup : c'.support.tail.Nodup := hc'.support_nodup
              have h1_lt : 0 < c'.support.tail.length := by
                rw [List.length_tail, Walk.length_support]; omega
              have hlast_lt : c'.length - 2 < c'.support.tail.length := by
                rw [List.length_tail, Walk.length_support]; omega
              have hget1 : c'.support.tail[0]'h1_lt = x := by
                rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem c' (by omega), hc'def]
                simp
              have hget_last : c'.support.tail[c'.length - 2]'hlast_lt = y := by
                have hsupp_len : c'.length - 1 < c'.support.length := by
                  rw [Walk.length_support]; omega
                have h1 : c'.support.tail[c'.length - 2]'hlast_lt =
                    c'.support[c'.length - 1]'hsupp_len := by
                  rw [List.getElem_tail]
                  congr 1; omega
                rw [h1, ← Walk.getVert_eq_support_getElem c' (by omega)]
                exact hpen.symm
              have hinj := (List.Nodup.getElem_inj_iff htail_nodup).mp
                (hget1.trans (hxy_eq.trans hget_last.symm))
              omega
            have hrot_e := c.rotate_edges w (List.mem_toFinset.mp hw_mem)
            refine ⟨x, y, hxy, hwx, hwy, ?_, ?_⟩
            · have hx_e : s(w, x) ∈ c'.edges := by rw [hc'def]; simp
              exact Walk.snd_mem_support_of_mem_edges c (hrot_e.mem_iff.mp hx_e)
            · have hy_e : s(w, y) ∈ hrev.edges := by rw [hrevdef]; simp
              have hy_e' : s(w, y) ∈ c'.edges := by
                simpa [hrev, Walk.edges_reverse] using hy_e
              exact Walk.snd_mem_support_of_mem_edges c (hrot_e.mem_iff.mp hy_e')
    obtain ⟨x, y, hxy, hwx, hwy, hx_supp, hy_supp⟩ := hdeg2
    have hdx_le : C.dist v₀ x ≤ C.dist v₀ w := hw_max x (List.mem_toFinset.mpr hx_supp)
    have hdy_le : C.dist v₀ y ≤ C.dist v₀ w := hw_max y (List.mem_toFinset.mpr hy_supp)
    have hpx : w ≠ v₀ ∧ bfsParent C v₀ r w = x := by
      rcases hwx with h | ⟨hyn, hpy⟩
      · exact h
      · have hsp := (bfsParent_spec C v₀ r (hall_ball x) hyn).2.2
        rw [hpy] at hsp; omega
    have hpy : w ≠ v₀ ∧ bfsParent C v₀ r w = y := by
      rcases hwy with h | ⟨hyn, hpy⟩
      · exact h
      · have hsp := (bfsParent_spec C v₀ r (hall_ball y) hyn).2.2
        rw [hpy] at hsp; omega
    exact hxy (hpx.2.symm.trans hpy.2)
  have hT_edges : T.edgeFinset.card = Fintype.card W - 1 := by
    have hinj : Function.Injective (fun u : {u : W // u ∈ Finset.univ.erase v₀} ↦
        s(u.1, bfsParent C v₀ r u.1)) := by
      intro u₁ u₂ h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · have hs1 := (bfsParent_spec C v₀ r (hall_ball u₁.1) (Finset.mem_erase.mp u₁.2).1).2.2
        have hs2 := (bfsParent_spec C v₀ r (hall_ball u₂.1) (Finset.mem_erase.mp u₂.2).1).2.2
        rw [h2, h1] at hs1
        omega
    have heq : T.edgeFinset =
        (Finset.univ.erase v₀).attach.image (fun u ↦ s(u.1, bfsParent C v₀ r u.1)) := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_erase, Finset.mem_univ,
          and_true]
        constructor
        · rintro (⟨ha, rfl⟩ | ⟨hb, rfl⟩)
          · exact ⟨a, ha, rfl⟩
          · exact ⟨b, hb, Sym2.eq_swap⟩
        · rintro ⟨u, hu, heq⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨hu, rfl⟩
          · exact Or.inr ⟨hu, rfl⟩
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_attach,
      Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
  have hT_tw : T.HasTreewidthLe 1 :=
    SimpleGraph.treewidth_le_iff.mp (SimpleGraph.treewidth_le_one_iff_isAcyclic.mpr hT_acyc)
  have hdiff_le : (C.edgeFinset \ T.edgeFinset).card ≤ 1 := by
    have hsub : T.edgeFinset ⊆ C.edgeFinset := SimpleGraph.edgeFinset_mono hTC
    have hadd := Finset.card_sdiff_add_card_eq_card hsub
    have hC_card : C.edgeFinset.card ≤ Fintype.card W := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, ← Nat.card_eq_fintype_card]
      exact hedges
    have hW_pos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr hconn.nonempty
    omega
  rw [SimpleGraph.treewidth_le_iff]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdiff_le with h0 | h1
  · have hCT : C = T := by
      have hsub : T.edgeFinset ⊆ C.edgeFinset := SimpleGraph.edgeFinset_mono hTC
      have heq : T.edgeFinset = C.edgeFinset :=
        Finset.eq_of_subset_of_card_le hsub (by
          have := Finset.card_sdiff_add_card_eq_card hsub; omega)
      ext a b
      have := Finset.ext_iff.mp heq s(a, b)
      simpa [SimpleGraph.mem_edgeFinset] using this.symm
    rw [hCT]
    exact hT_tw.mono (by omega)
  · obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp h1
    induction e using Sym2.ind with
    | _ x₀ y₀ =>
      obtain ⟨m, Tdec, X, hTD, hwidth⟩ := SimpleGraph.hasTreewidthLe_iff.mp hT_tw
      let X' : Fin m → Set W := fun t ↦ insert x₀ (X t)
      refine SimpleGraph.hasTreewidthLe_iff.mpr ⟨m, Tdec, X', ?_, ?_⟩
      · rw [SimpleGraph.isTreeDecomposition_iff]
        refine ⟨hTD.isTree, ?_, ?_, ?_⟩
        · ext w
          simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex w
          exact ⟨t, Set.mem_insert_of_mem x₀ ht⟩
        · intro u v huv
          by_cases hTuv : T.Adj u v
          · obtain ⟨t, hu, hv⟩ := hTD.exists_bag_of_adj hTuv
            exact ⟨t, Set.mem_insert_of_mem x₀ hu, Set.mem_insert_of_mem x₀ hv⟩
          · have hmem_diff : s(u, v) ∈ C.edgeFinset \ T.edgeFinset :=
              Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huv,
                fun h ↦ hTuv (SimpleGraph.mem_edgeFinset.mp h)⟩
            rw [he_eq, Finset.mem_singleton] at hmem_diff
            rcases Sym2.eq_iff.mp hmem_diff with ⟨hux, hvy⟩ | ⟨huy, hvx⟩
            · obtain ⟨t, hy⟩ := hTD.exists_mem_of_vertex y₀
              exact ⟨t, hux ▸ Set.mem_insert x₀ _, hvy ▸ Set.mem_insert_of_mem x₀ hy⟩
            · obtain ⟨t, hy⟩ := hTD.exists_mem_of_vertex y₀
              exact ⟨t, huy ▸ Set.mem_insert_of_mem x₀ hy, hvx ▸ Set.mem_insert x₀ _⟩
        · intro w
          by_cases hwx : w = x₀
          · subst hwx
            have huniv : {t : Fin m | w ∈ X' t} = Set.univ := by ext t; simp [X']
            rw [huniv]
            intro ⟨a, _⟩ ⟨b, _⟩
            obtain ⟨p⟩ := hTD.isTree.1.preconnected a b
            exact ⟨p.induce Set.univ (fun _ _ ↦ trivial)⟩
          · have heq_fib : {t : Fin m | w ∈ X' t} = {t : Fin m | w ∈ X t} := by
              ext t; simp [X', hwx]
            rw [heq_fib]
            exact hTD.preconnected_fiber w
      · intro t
        obtain ⟨hfin, hcard⟩ := hwidth t
        refine ⟨hfin.insert x₀, ?_⟩
        calc (insert x₀ (X t)).ncard
            ≤ (X t).ncard + 1 := Set.ncard_insert_le x₀ (X t)
          _ ≤ (1 + 1) + 1 := Nat.add_le_add_right hcard 1
          _ = 2 + 1 := rfl

/-- If a subgraph `H` of a finite graph `G` has radius at most `r`, then `H.coe.treewidth` is
bounded by the treewidth of some induced `r`-neighborhood `G[N_r(v)]`. -/
private lemma subgraph_treewidth_le_closedBall {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : G.Subgraph} {r : ℕ} (hrad : H.coe.radius ≤ r) :
    ∃ v : V, H.coe.treewidth ≤ (G.induce (G.closedBallFinset v r : Set V)).treewidth := by
  classical
  have hconn : H.coe.Connected := by
    by_contra hnc
    have htop := SimpleGraph.radius_eq_top_of_not_connected hnc
    rw [htop] at hrad
    exact absurd (top_le_iff.mp hrad) (ENat.natCast_ne_top r)
  have hne : Nonempty H.verts := hconn.nonempty
  obtain ⟨v, hv_ecc⟩ : ∃ v : H.verts, H.coe.eccent v ≤ r := by
    have hinf : ⨅ u : H.verts, H.coe.eccent u ≤ r := by
      simpa [SimpleGraph.radius_eq_iInf_iSup_edist, SimpleGraph.eccent_def] using hrad
    obtain ⟨v, hv⟩ := exists_eq_ciInf_of_finite (f := fun u : H.verts ↦ H.coe.eccent u)
    exact ⟨v, hv.symm ▸ hinf⟩
  refine ⟨v.1, ?_⟩
  have hsub : ∀ w : H.verts, w.1 ∈ G.closedBallFinset v.1 r := by
    intro w
    rw [SimpleGraph.mem_closedBallFinset]
    have hed : H.coe.edist v w ≤ r := (le_iSup (fun u ↦ H.coe.edist v u) w).trans (by
      simpa [SimpleGraph.eccent_def] using hv_ecc)
    have hfin : H.coe.edist v w ≠ ⊤ := ne_top_of_le_ne_top (by simp) hed
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hfin
    have hmap : G.edist v.1 w.1 ≤ (p.map H.hom).length := SimpleGraph.edist_le (p.map H.hom)
    rw [Walk.length_map, hp] at hmap
    exact hmap.trans hed
  let k := (G.induce (G.closedBallFinset v.1 r : Set V)).treewidth
  have htw : (G.induce (G.closedBallFinset v.1 r : Set V)).HasTreewidthLe k :=
    SimpleGraph.hasTreewidthLe_treewidth _
  obtain ⟨m, Tdec, X, hTD, hwidth⟩ := SimpleGraph.hasTreewidthLe_iff.mp htw
  let ι : H.verts → (G.closedBallFinset v.1 r : Set V) := fun w ↦ ⟨w.1, hsub w⟩
  have hι_inj : Function.Injective ι := fun a b h ↦
    Subtype.ext (congrArg (fun z : (G.closedBallFinset v.1 r : Set V) ↦ z.1) h)
  let X' : Fin m → Set H.verts := fun t ↦ ι ⁻¹' (X t)
  rw [SimpleGraph.treewidth_le_iff, SimpleGraph.hasTreewidthLe_iff]
  refine ⟨m, Tdec, X', ?_, ?_⟩
  · rw [SimpleGraph.isTreeDecomposition_iff]
    refine ⟨hTD.isTree, ?_, ?_, ?_⟩
    · ext w
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex (ι w)
      exact ⟨t, ht⟩
    · intro a b hab
      have hadj : (G.induce (G.closedBallFinset v.1 r : Set V)).Adj (ι a) (ι b) :=
        H.adj_sub hab
      obtain ⟨t, ha, hb⟩ := hTD.exists_bag_of_adj hadj
      exact ⟨t, ha, hb⟩
    · intro w
      exact hTD.preconnected_fiber (ι w)
  · intro t
    obtain ⟨hfin, hcard⟩ := hwidth t
    refine ⟨Set.toFinite _, ?_⟩
    have hmap_sub : ι '' (X' t) ⊆ X t := Set.image_preimage_subset ι (X t)
    calc (X' t).ncard
        = (ι '' (X' t)).ncard := (Set.ncard_image_of_injective (X' t) hι_inj).symm
      _ ≤ (X t).ncard := Set.ncard_le_ncard hmap_sub hfin
      _ ≤ k + 1 := hcard

/-- **Theorem 2 (`main.tex:480-512`)**:
Let `d(n) = n^{o(1)}` with `0 ≤ d(n) ≤ n` eventually. Then `G(n, d(n)/n)` a.a.s. belongs
to a deterministic graph class of locally bounded treewidth. -/
theorem thm_locally_bounded_treewidth_aas {d : ℕ → ℝ} (hd : IsSubpolynomial d)
    (hd_range : ∀ᶠ n : ℕ in atTop, 0 ≤ d n ∧ d n ≤ (n : ℝ)) :
    ∃ 𝒞 : ∀ ⦃V : Type⦄, SimpleGraph V → Prop,
      HasLocallyBoundedTreewidth 𝒞 ∧
      Tendsto (fun n : ℕ ↦ G(Fin n, edgeProb (d n) n).real {G : SimpleGraph (Fin n) | 𝒞 G})
        atTop (nhds 1) := by
  classical
  let D : ℕ → ℝ := fun n ↦ max (d n) 1
  have hD_sub : IsSubpolynomial D := by
    rw [isSubpolynomial_iff] at hd ⊢
    obtain ⟨g₀, hg₀_lim, hg₀_le⟩ := hd
    refine ⟨fun n ↦ max (g₀ n) 0, ?_, ?_⟩
    · simpa using hg₀_lim.max (tendsto_const_nhds (x := (0 : ℝ)))
    · filter_upwards [hg₀_le, Filter.eventually_ge_atTop 1] with n hdn hn1
      have hn1' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
      refine max_le ?_ (Real.one_le_rpow hn1' (le_max_right _ _))
      exact hdn.trans (Real.rpow_le_rpow_of_exponent_le hn1' (le_max_left _ _))
  obtain ⟨g, _, hg_pos, hg_lim, hg_bound⟩ := hD_sub.exists_antitone_pos
  have h18_top : Tendsto (fun n : ℕ ↦ 1 / (8 * g n)) atTop atTop := by
    have h8g : Tendsto (fun n : ℕ ↦ 8 * g n) atTop (nhds 0) := by
      simpa using hg_lim.const_mul 8
    have hpos : ∀ n, 0 < 8 * g n := fun n ↦ mul_pos (by norm_num) (hg_pos n)
    rw [Filter.tendsto_atTop]
    intro b
    have hinv : 0 < 1 / max b 1 := by positivity
    filter_upwards [h8g.eventually (Iio_mem_nhds hinv)] with n hn
    have hle : b ≤ max b 1 := le_max_left b 1
    have h1 : max b 1 ≤ 1 / (8 * g n) := by
      rw [le_div_iff₀ (hpos n)]
      have := (lt_div_iff₀ (show (0 : ℝ) < max b 1 by positivity)).mp hn
      linarith
    exact hle.trans h1
  have hN_exists : ∀ r : ℕ, ∃ N : ℕ, ∀ n ≥ N, (r : ℝ) < 1 / (8 * g n) := fun r ↦
    Filter.eventually_atTop.mp (h18_top.eventually (Filter.eventually_gt_atTop (r : ℝ)))
  let h : ℕ → ℕ := fun r ↦ (hN_exists r).choose
  let f : ℕ → ℕ := fun r ↦ max 2 (max (h r) (Nat.ceil ((lcyclesConst r 1) ^ 4)))
  let 𝒞 : ∀ ⦃V : Type⦄, SimpleGraph V → Prop := fun ⦃V⦄ G ↦
    ∀ [Finite V] (r : ℕ) (H : G.Subgraph), H.coe.radius ≤ (r : ℕ∞) → H.coe.treewidth ≤ f r
  have hloc : HasLocallyBoundedTreewidth 𝒞 :=
    hasLocallyBoundedTreewidth_iff.mpr ⟨f, fun r _ _ _ hG H hrad ↦ hG r H hrad⟩
  refine ⟨𝒞, hloc, ?_⟩
  have hfail : Tendsto
      (fun n : ℕ ↦ G(Fin n, edgeProb (d n) n).real {G : SimpleGraph (Fin n) | ¬ 𝒞 G})
      atTop (nhds 0) := by
    have hupper : ∀ᶠ n : ℕ in atTop,
        G(Fin n, edgeProb (d n) n).real {G : SimpleGraph (Fin n) | ¬ 𝒞 G} ≤
          (Real.log (n : ℝ) + 1) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
      filter_upwards [hd_range, hg_bound,
        hg_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num)),
        Filter.eventually_ge_atTop 2] with n ⟨_, hdn⟩ hDn hg16 hn2
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
      have hDn_le_n : D n ≤ n := max_le hdn hn1
      let Rmax : ℕ := Nat.floor (Real.log (n : ℝ)) + 1
      let goodR : Finset ℕ := (Finset.range Rmax).filter fun r ↦
        (r : ℝ) < 1 / (8 * g n) ∧ lcyclesConst r 1 < (n : ℝ) ^ ((1 : ℝ) / 4)
      have hsub : {G : SimpleGraph (Fin n) | ¬ 𝒞 G} ⊆
          ⋃ r ∈ goodR,
            {G : SimpleGraph (Fin n) |
              ∃ k ∈ Finset.Icc 1 (2 * r * 2 + 1), 1 ≤ numDenseInducedSubgraphs G k 1} := by
        intro G hG
        simp only [Set.mem_ofPred_eq, 𝒞, not_forall] at hG
        obtain ⟨_, r, H, hrad, hgt⟩ := hG
        have htw_le_n : H.coe.treewidth ≤ n := by
          calc H.coe.treewidth
              ≤ Nat.card H.verts - 1 := SimpleGraph.treewidth_le_natCard_sub_one H.coe
            _ ≤ Nat.card H.verts := Nat.sub_le _ 1
            _ ≤ Nat.card (Fin n) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
            _ = n := by simp
        have hr_lt_g : (r : ℝ) < 1 / (8 * g n) := by
          by_contra hnot
          have hhn : n < h r := by
            by_contra hge
            push Not at hge
            exact hnot ((hN_exists r).choose_spec n hge)
          have hle_f : n ≤ f r :=
            (le_of_lt hhn).trans ((le_max_left _ _).trans (le_max_right 2 _))
          exact hgt (htw_le_n.trans hle_f)
        have hlc_lt : lcyclesConst r 1 < (n : ℝ) ^ ((1 : ℝ) / 4) := by
          by_contra hnot
          push Not at hnot
          have hpow4 : (n : ℝ) ≤ (lcyclesConst r 1) ^ 4 := by
            calc (n : ℝ) = ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
                    show (1 : ℝ) / 4 * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
              _ ≤ (lcyclesConst r 1) ^ 4 := pow_le_pow_left₀ (by positivity) hnot 4
          have hnat : n ≤ Nat.ceil ((lcyclesConst r 1) ^ 4) :=
            Nat.cast_le.mp (hpow4.trans (Nat.le_ceil _))
          have hle_f : n ≤ f r := hnat.trans ((le_max_right _ _).trans (le_max_right 2 _))
          exact hgt (htw_le_n.trans hle_f)
        have hr_lt_Rmax : r < Rmax := by
          have h2r_le : (2 : ℝ) ^ r < (n : ℝ) ^ ((1 : ℝ) / 4) :=
            lt_of_le_of_lt (le_max_left _ _) hlc_lt
          have hr_log : (r : ℝ) ≤ Real.log (n : ℝ) := by
            have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
              have := Real.exp_one_lt_d9
              have h2_gt : Real.exp (1 / 2) ≤ 2 := by
                have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) ≤ 2 * 2 := by
                  rw [← Real.exp_add]; norm_num; linarith
                nlinarith [Real.exp_pos (1 / 2)]
              calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
                _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h2_gt
            have hlog_4 : (r : ℝ) * Real.log 2 < (1 / 4 : ℝ) * Real.log (n : ℝ) := by
              have hl := Real.log_lt_log (by positivity) h2r_le
              rw [Real.log_pow, Real.log_rpow hn_pos] at hl
              linarith
            nlinarith [Real.log_nonneg hn1]
          have hfl : r ≤ Nat.floor (Real.log (n : ℝ)) := Nat.le_floor hr_log
          omega
        obtain ⟨v, hv_tw⟩ := subgraph_treewidth_le_closedBall hrad
        have hv_gt2 : 2 < (G.induce (G.closedBallFinset v r : Set (Fin n))).treewidth := by
          have h2le : 2 ≤ f r := le_max_left 2 _
          omega
        have hconn_ball : (G.induce (G.closedBallFinset v r : Set (Fin n))).Connected := by
          have hv_mem : v ∈ G.closedBallFinset v r := SimpleGraph.self_mem_closedBallFinset G v r
          have : Nonempty (G.closedBallFinset v r : Set (Fin n)) := ⟨⟨v, hv_mem⟩⟩
          refine ⟨fun a b ↦ ?_⟩
          have hreach_v : ∀ x : (G.closedBallFinset v r : Set (Fin n)),
              (G.induce (G.closedBallFinset v r : Set (Fin n))).Reachable ⟨v, hv_mem⟩ x := by
            intro x
            have hle : G.edist v x.1 ≤ r := SimpleGraph.mem_closedBallFinset.mp x.2
            have hfin : G.edist v x.1 ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
            obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hfin
            have hsupp : ∀ z ∈ p.support, z ∈ G.closedBallFinset v r := by
              intro z hz
              rw [SimpleGraph.mem_closedBallFinset]
              have htake := SimpleGraph.edist_le (p.takeUntil z hz)
              have hlen_le : (p.takeUntil z hz).length ≤ p.length :=
                Walk.length_takeUntil_le_length p hz
              calc G.edist v z ≤ (p.takeUntil z hz).length := htake
                _ ≤ p.length := by exact_mod_cast hlen_le
                _ = G.edist v x.1 := hp
                _ ≤ r := hle
            exact ⟨p.induce _ hsupp⟩
          exact (hreach_v a).symm.trans (hreach_v b)
        have hexcess : (G.closedBallFinset v r).card + 1 ≤ neighborhoodEdgeCard G v r := by
          by_contra hle
          push Not at hle
          have hcard_eq : Nat.card (G.closedBallFinset v r : Set (Fin n)) =
              (G.closedBallFinset v r).card := by
            rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
          have htw2 := treewidth_le_two_of_connected_card_edges_le hconn_ball
            (by rw [hcard_eq]; exact Nat.le_of_lt_succ hle)
          omega
        obtain ⟨W, hW1, hWle, hWedges⟩ :=
          exists_small_dense_induced_of_neighborhood G v r 1 hexcess
        refine Set.mem_biUnion (x := r)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt_Rmax, hr_lt_g, hlc_lt⟩) ?_
        refine ⟨W.card, Finset.mem_Icc.mpr ⟨hW1, hWle⟩, ?_⟩
        rw [numDenseInducedSubgraphs, Nat.one_le_iff_ne_zero]
        exact ((Set.ncard_pos (s := {S : Finset (Fin n) |
          S.card = W.card ∧ W.card + 1 ≤ (G.induce (S : Set (Fin n))).edgeSet.ncard})
          (Set.toFinite _)).mpr ⟨W, rfl, hWedges⟩).ne'
      have hterm : ∀ r ∈ goodR,
          G(Fin n, edgeProb (d n) n).real
            {G : SimpleGraph (Fin n) |
              ∃ k ∈ Finset.Icc 1 (2 * r * 2 + 1), 1 ≤ numDenseInducedSubgraphs G k 1} ≤
            (n : ℝ) ^ (-(1 : ℝ) / 8) := by
        intro r hr
        obtain ⟨_, hr_lt_g, hlc_lt⟩ := Finset.mem_filter.mp hr
        let Ev : Set (SimpleGraph (Fin n)) :=
          {G | ∃ k ∈ Finset.Icc 1 (2 * r * 2 + 1), 1 ≤ numDenseInducedSubgraphs G k 1}
        have hmono_ev : ∀ ⦃G₁ G₂ : SimpleGraph (Fin n)⦄, G₁ ≤ G₂ → G₁ ∈ Ev → G₂ ∈ Ev := by
          rintro G₁ G₂ hle ⟨k, hk, h1⟩
          refine ⟨k, hk, ?_⟩
          rw [numDenseInducedSubgraphs, Nat.one_le_iff_ne_zero] at h1 ⊢
          obtain ⟨S, hSk, hSedges⟩ := (Set.ncard_pos (Set.toFinite _)).mp (Nat.pos_of_ne_zero h1)
          refine ((Set.ncard_pos (s := {S : Finset (Fin n) |
            S.card = k ∧ k + 1 ≤ (G₂.induce (S : Set (Fin n))).edgeSet.ncard})
            (Set.toFinite _)).mpr ⟨S, hSk, hSedges.trans ?_⟩).ne'
          exact Set.ncard_le_ncard
            (SimpleGraph.edgeSet_mono (show G₁.induce (S : Set (Fin n)) ≤
              G₂.induce (S : Set (Fin n)) from fun _ _ h ↦ hle h))
            (Set.toFinite _)
        have hmono_p := binomialRandom_real_mono_p (V := Fin n) (A := Ev)
          (edgeProb_mono (le_max_left (d n) 1) n) hmono_ev
        have hbd := prob_exists_small_dense_induced_le (r := r) (m := 1) (by omega)
          (le_max_right (d n) 1) hDn_le_n
        have h4r : 4 * (r : ℝ) + 2 < 1 / (2 * g n) + 2 := by
          have : 4 * (r : ℝ) < 4 * (1 / (8 * g n)) := by linarith
          have h4 : 4 * (1 / (8 * g n)) = 1 / (2 * g n) := by
            have := (hg_pos n).ne'; field_simp [this]; ring
          linarith
        have hD_pow : (D n) ^ (4 * r + 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * g n) := by
          calc (D n) ^ (4 * r + 2)
              ≤ ((n : ℝ) ^ (g n)) ^ (4 * r + 2) :=
                pow_le_pow_left₀ (by positivity) hDn _
            _ = (n : ℝ) ^ (g n * ((4 * r + 2 : ℕ) : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
            _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 2 * g n) := by
                refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
                have hgn : 0 < g n := hg_pos n
                have hcast : ((4 * r + 2 : ℕ) : ℝ) = 4 * (r : ℝ) + 2 := by push_cast; ring
                rw [hcast]
                have hmul : g n * (1 / (2 * g n) + 2) = 1 / 2 + 2 * g n := by
                  field_simp [hgn.ne']
                rw [← hmul]
                exact mul_le_mul_of_nonneg_left h4r.le hgn.le
        have hlc_prod : lcyclesConst r 1 * (D n) ^ (2 * r + 1) *
            ((D n) ^ (2 * r + 1) / (n : ℝ)) ^ 1 ≤ (n : ℝ) ^ (-(1 : ℝ) / 8) := by
          calc lcyclesConst r 1 * (D n) ^ (2 * r + 1) * ((D n) ^ (2 * r + 1) / (n : ℝ)) ^ 1
              = lcyclesConst r 1 * ((D n) ^ (4 * r + 2) / (n : ℝ)) := by
                  rw [pow_one, mul_div_assoc', mul_assoc (lcyclesConst r 1),
                    ← pow_add, show 2 * r + 1 + (2 * r + 1) = 4 * r + 2 by omega, mul_div_assoc]
            _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * ((n : ℝ) ^ ((1 : ℝ) / 2 + 2 * g n) / (n : ℝ)) :=
                  mul_le_mul hlc_lt.le (div_le_div_of_nonneg_right hD_pow hn_pos.le)
                    (by positivity) (by positivity)
            _ = (n : ℝ) ^ ((1 : ℝ) / 4 + ((1 : ℝ) / 2 + 2 * g n) - 1) := by
                  rw [← mul_div_assoc, ← Real.rpow_add hn_pos, Real.rpow_sub hn_pos,
                    Real.rpow_one]
            _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 8) :=
                  Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        exact (hmono_p.trans hbd).trans hlc_prod
      have hcard_goodR : (goodR.card : ℝ) ≤ Real.log (n : ℝ) + 1 := by
        have h1 : goodR.card ≤ Rmax := by
          calc goodR.card ≤ (Finset.range Rmax).card := Finset.card_filter_le _ _
            _ = Rmax := Finset.card_range Rmax
        have h2 : (Nat.floor (Real.log (n : ℝ)) : ℝ) ≤ Real.log (n : ℝ) :=
          Nat.floor_le (Real.log_nonneg hn1)
        have h3 : (goodR.card : ℝ) ≤ (Nat.floor (Real.log (n : ℝ)) : ℝ) + 1 := by
          exact_mod_cast h1
        linarith
      calc G(Fin n, edgeProb (d n) n).real {G : SimpleGraph (Fin n) | ¬ 𝒞 G}
          ≤ G(Fin n, edgeProb (d n) n).real (⋃ r ∈ goodR,
              {G : SimpleGraph (Fin n) |
                ∃ k ∈ Finset.Icc 1 (2 * r * 2 + 1), 1 ≤ numDenseInducedSubgraphs G k 1}) :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ ∑ r ∈ goodR,
              G(Fin n, edgeProb (d n) n).real
                {G : SimpleGraph (Fin n) |
                  ∃ k ∈ Finset.Icc 1 (2 * r * 2 + 1), 1 ≤ numDenseInducedSubgraphs G k 1} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _r ∈ goodR, (n : ℝ) ^ (-(1 : ℝ) / 8) := Finset.sum_le_sum hterm
        _ = (goodR.card : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Real.log (n : ℝ) + 1) * (n : ℝ) ^ (-(1 : ℝ) / 8) :=
            mul_le_mul_of_nonneg_right hcard_goodR (by positivity)
    have hlim_rhs : Tendsto
        (fun n : ℕ ↦ (Real.log (n : ℝ) + 1) * (n : ℝ) ^ (-(1 : ℝ) / 8)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 8)) atTop (nhds 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 8)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop)
      have hsum : Tendsto
          (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 8) +
            (1 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 8)) atTop (nhds 0) := by
        simpa using h1.add h2
      refine hsum.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [← add_div, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      ring_nf
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hupper hlim_rhs
  have heq : ∀ n : ℕ,
      G(Fin n, edgeProb (d n) n).real {G : SimpleGraph (Fin n) | 𝒞 G} =
        1 - G(Fin n, edgeProb (d n) n).real {G : SimpleGraph (Fin n) | ¬ 𝒞 G} := by
    intro n
    have hcompl : {G : SimpleGraph (Fin n) | 𝒞 G} = {G : SimpleGraph (Fin n) | ¬ 𝒞 G}ᶜ := by
      ext G; simp
    rw [hcompl, binomialRandom_real_compl]
  simp_rw [heq]
  simpa using tendsto_const_nhds.sub hfail

/-- **Nowhere Dense Corollary (`main.tex:122, 191, 415-417`)**:
For `d(n) = n^{o(1)}` with `0 ≤ d(n) ≤ n` eventually, `G(n, d(n)/n)` is a.a.s. contained in a
nowhere dense graph class. -/
theorem cor_nowhere_dense_aas {d : ℕ → ℝ} (hd : IsSubpolynomial d)
    (hd_range : ∀ᶠ n : ℕ in atTop, 0 ≤ d n ∧ d n ≤ (n : ℝ)) :
    ∃ 𝒞 : ∀ ⦃V : Type⦄, SimpleGraph V → Prop,
      IsNowhereDense 𝒞 ∧
      Tendsto (fun n : ℕ ↦ G(Fin n, edgeProb (d n) n).real {G : SimpleGraph (Fin n) | 𝒞 G})
        atTop (nhds 1) := by
  obtain ⟨𝒞, hloc, haas⟩ := thm_locally_bounded_treewidth_aas hd hd_range
  exact ⟨𝒞, hloc.isNowhereDense, haas⟩

end TheoremLocallyBoundedTreewidth

end Papers.arxiv_1709_09152
