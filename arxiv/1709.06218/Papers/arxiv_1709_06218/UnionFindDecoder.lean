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

public import Papers.arxiv_1709_06218.WeightedUnion

/-!
# Algorithm 2: Almost-Linear Time Union-Find Decoder

This module defines **Algorithm 2** (`main.tex:682-727`) from Nicolas Delfosse and Naomi H.
Nickerson, *"Almost-linear time decoding algorithm for topological codes"* (`arXiv:1709.06218`),
together with its core cluster-merging invariant (`CoreInv`), round-boundary
invariant (`RoundInv`), and initialization correctness (`ufInit_roundInv`). Round preservation,
functional equivalence with Algorithm 1, and worst-case `O((|V| + |E|) · α(|V|))` complexity bounds
are proved in `Papers.arxiv_1709_06218.UnionFindComplexity`.

## Main definitions

* `Papers.arxiv_1709_06218.GraphCSSCode.incEdgesOf`, `edgeEndpoints`, `reindexVertices`:
  incident-edge lists (with the Handshaking Lemma `sum_length_incEdgesOf`), canonical edge
  endpoints, and vertex-set reindexing onto `Fin n`.
* `Papers.arxiv_1709_06218.UFDecoderState`: concrete Algorithm 2 state pairing a
  `Cslib.DataStructure.DisjointSet.UnionFind.State n` (`Batteries.UnionFind` with path compression
  and union-by-rank), per-root cluster sizes, syndrome parities, `O(1)`-splice boundary lists
  (`BList`), the three-valued edge `SupportState` table, the deduplicated odd-root list `L`, and
  exact operation/work counters.
* `Papers.arxiv_1709_06218.GraphCSSCode.ufMergeEdge`, `ufInit`: single-edge cluster merging
  and initialization (Lines 1–2 of Algorithm 2).
* `Papers.arxiv_1709_06218.GraphCSSCode.CoreInv`, `RoundInv`: union-find, Tarjan potential,
  boundary-list, splice, fusion, and pruning-potential invariants.

## Main results

* `GraphCSSCode.sum_length_incEdgesOf`: Handshaking Lemma `∑ v, (incEdgesOf v).length = 2 * |E|`.
* `GraphCSSCode.foldl_ufMergeEdge_spec`: preservation of `CoreInv`, boundary-membership union, and
  Tarjan potential across arbitrary sequences of `ufMergeEdge` steps.
* `GraphCSSCode.ufInit_roundInv`: `ufInit` establishes `RoundInv` and initializes the half-edge
  support to `G.fullHalfEdges ε₀`.
-/

public section

namespace Papers.arxiv_1709_06218

open QuantumCoding Cslib.DataStructure Cslib.DataStructure.DisjointSet
open scoped symmDiff

/-! ### Graph Adjacency Helpers and Vertex Reindexing -/

namespace GraphCSSCode

variable {V W E F : Type*}

/-- Canonical duplicate-free list of edges incident to vertex `v`. -/
noncomputable def incEdgesOf [Fintype E] [DecidableEq V] (G : GraphCSSCode V E F) (v : V) :
    List E :=
  (Finset.univ.filter fun e : E ↦ v ∈ G.ends e).toList

theorem incEdgesOf_nodup [Fintype E] [DecidableEq V] (G : GraphCSSCode V E F) (v : V) :
    (G.incEdgesOf v).Nodup :=
  Finset.nodup_toList (Finset.univ.filter fun e : E ↦ v ∈ G.ends e)

theorem mem_incEdgesOf_iff [Fintype E] [DecidableEq V] (G : GraphCSSCode V E F) (v : V) (e : E) :
    e ∈ G.incEdgesOf v ↔ v ∈ G.ends e := by
  change (e ∈ (Finset.univ.filter fun e' : E ↦ v ∈ G.ends e').toList) ↔ v ∈ G.ends e
  simp

/-- **Handshaking Lemma**: summing incident-edge list lengths over all vertices equals `2 * |E|`. -/
theorem sum_length_incEdgesOf [Fintype V] [Fintype E] [DecidableEq V]
    (G : GraphCSSCode V E F) :
    ∑ v : V, (G.incEdgesOf v).length = 2 * Fintype.card E := by
  have hlen : ∀ v : V, (G.incEdgesOf v).length =
      (Finset.univ.filter fun e : E ↦ v ∈ G.ends e).card :=
    fun v => Finset.length_toList _
  simp only [hlen, Finset.card_filter]
  rw [Finset.sum_comm]
  have heach : ∀ e : E, ∑ v : V, (if v ∈ G.ends e then 1 else 0) = 2 := by
    intro e
    obtain ⟨u, w, huw, hend⟩ := G.exists_distinct_ends e
    rw [← Finset.card_filter]
    have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ G.ends e) = {u, w} := by
      ext v
      simp [hend, Sym2.mem_iff]
    rw [hfilt, Finset.card_pair huw]
  simp [heach, Nat.mul_comm]

/-- Canonical pair of distinct endpoints of edge `e`. -/
noncomputable def edgeEndpoints (G : GraphCSSCode V E F) (e : E) : V × V :=
  ((G.exists_distinct_ends e).choose, (G.exists_distinct_ends e).choose_spec.choose)

theorem edgeEndpoints_spec (G : GraphCSSCode V E F) (e : E) :
    (G.edgeEndpoints e).1 ≠ (G.edgeEndpoints e).2 ∧
    G.ends e = s((G.edgeEndpoints e).1, (G.edgeEndpoints e).2) :=
  (G.exists_distinct_ends e).choose_spec.choose_spec

/-- Reindex the vertex set `V` of a `GraphCSSCode` along a bijection `eV : V ≃ W`, keeping the
exact same underlying qubit set `E`, `Z`-stabilizer checks `F`, and CSS code `G.code`. -/
def reindexVertices (G : GraphCSSCode V E F) (eV : V ≃ W) : GraphCSSCode W E F where
  code :=
    { hX := Matrix.of fun w e ↦ G.code.hX (eV.symm w) e
      hZ := G.code.hZ }
  ends e := (G.ends e).map eV
  loopless e := by
    obtain ⟨u, v, huv, hend⟩ := G.exists_distinct_ends e
    rw [hend]
    change ¬ (s(eV u, eV v)).IsDiag
    rw [Sym2.mk_isDiag_iff]
    exact fun h => huv (eV.injective h)
  hX_ne_zero_iff w e := by
    change G.code.hX (eV.symm w) e ≠ 0 ↔ w ∈ (G.ends e).map eV
    rw [G.hX_ne_zero_iff, Sym2.mem_map]
    constructor
    · intro h; exact ⟨eV.symm w, h, eV.apply_symm_apply w⟩
    · rintro ⟨u, hu, rfl⟩; rwa [eV.symm_apply_apply]

theorem reindexVertices_zStabilizerCode [Fintype F] (G : GraphCSSCode V E F) (eV : V ≃ W) :
    (G.reindexVertices eV).code.zStabilizerCode = G.code.zStabilizerCode := by
  unfold GraphCSSCode.reindexVertices
  exact Eq.refl G.code.zStabilizerCode

theorem reindexVertices_zDistENat [Fintype E] [Fintype F]
    (G : GraphCSSCode V E F) (eV : V ≃ W) :
    (G.reindexVertices eV).code.zDistENat = G.code.zDistENat := by
  have hnorm : (G.reindexVertices eV).code.zNormalizerCode = G.code.zNormalizerCode := by
    ext v
    rw [CSSCode.mem_zNormalizerCode_iff, CSSCode.mem_zNormalizerCode_iff]
    constructor
    · intro h
      ext u
      have hw := congrFun h (eV u)
      simpa [reindexVertices, Matrix.mulVec, dotProduct] using hw
    · intro h
      ext w
      have hu := congrFun h (eV.symm w)
      simpa [reindexVertices, Matrix.mulVec, dotProduct] using hu
  rw [CSSCode.zDistENat_def, CSSCode.zDistENat_def, hnorm, reindexVertices_zStabilizerCode]

theorem reindexVertices_syndromeSet [Fintype V] [Fintype W] [Fintype E] [DecidableEq E]
    (G : GraphCSSCode V E F) (eV : V ≃ W) (err : Finset E) :
    (G.reindexVertices eV).syndromeSet err = (G.syndromeSet err).map eV.toEmbedding := by
  ext w
  rw [mem_syndromeSet_iff, Finset.mem_map]
  simp only [Equiv.toEmbedding_apply]
  constructor
  · intro hw
    refine ⟨eV.symm w, (G.mem_syndromeSet_iff err (eV.symm w)).mpr ?_, eV.apply_symm_apply w⟩
    simpa [reindexVertices, CSSCode.zSyndrome_def, Matrix.mulVec, dotProduct] using hw
  · rintro ⟨u, hu, rfl⟩
    rw [G.mem_syndromeSet_iff] at hu
    simpa [reindexVertices, CSSCode.zSyndrome_def, Matrix.mulVec, dotProduct] using hu

end GraphCSSCode

/-! ### Algorithm 2 Concrete State and Subroutines -/

/-- Concrete state of Algorithm 2 (`main.tex:635-727`) on `Fin n`
vertices and edge type `E`. -/
structure UFDecoderState (n : ℕ) (E : Type*) where
  /-- Concrete `Batteries.UnionFind` forest (union-by-rank + path compression). -/
  uf : UnionFind.State n
  /-- Stored cluster size at each cluster root. -/
  size : Fin n → ℕ
  /-- Stored syndrome parity (`true` iff odd) at each cluster root. -/
  parity : Fin n → Bool
  /-- `O(1)`-splice boundary vertex list at each cluster root (empty at non-roots). -/
  boundary : Fin n → BList (Fin n)
  /-- Three-valued edge support table (`unoccupied | halfGrown origin | grown`). -/
  sup : E → SupportState (Fin n)
  /-- Deduplicated list `L` of odd cluster roots with nonempty boundary. -/
  oddRoots : List (Fin n)
  /-- Cumulative concrete `Batteries.UnionFind` steps (`UnionFind.step` traces). -/
  ufSteps : ℕ
  /-- Cumulative number of `UnionFind.step` calls executed. -/
  ufOps : ℕ
  /-- Cumulative number of distinct-component merges (`BList.append` splices created). -/
  numMerges : ℕ
  /-- Cumulative number of internal `BList.append` nodes visited during flattening. -/
  appendScans : ℕ
  /-- Number of Step (i) growth rounds in which each vertex `v` was processed. -/
  growCount : Fin n → ℕ
  /-- Number of Step (v) boundary-pruning scans in which each vertex `v` was inspected. -/
  pruneCount : Fin n → ℕ
  /-- Cumulative number of fusion edges processed in Steps (ii)–(iii). -/
  fusionEdgesProcessed : ℕ
  /-- Cumulative number of root-list entries updated in Steps (iv) & (vi). -/
  rootUpdates : ℕ

namespace GraphCSSCode

variable {n : ℕ} {E F : Type*}

/-- Merge the two clusters containing the endpoints of edge `e` (Steps (ii)–(iii),
`main.tex:703-711`), maintaining size, parity, `O(1)`-splice boundary lists, and exact step
counters. -/
noncomputable def ufMergeEdge (G : GraphCSSCode (Fin n) E F) (st : UFDecoderState n E) (e : E) :
    UFDecoderState n E :=
  let (u, v) := G.edgeEndpoints e
  let res := ufUnion st.uf u v
  let st1 : UFDecoderState n E :=
    { st with
      uf := res.state
      ufSteps := st.ufSteps + res.steps
      ufOps := st.ufOps + 4 }
  if res.merged then
    let rNew := res.rootNew
    let rOld := if rNew = res.root₁ then res.root₂ else res.root₁
    { st1 with
      size := Function.update st.size rNew (st.size res.root₁ + st.size res.root₂)
      parity := Function.update st.parity rNew (xor (st.parity res.root₁) (st.parity res.root₂))
      boundary := Function.update (Function.update st.boundary rOld BList.empty) rNew
        (BList.append (st.boundary res.root₁) (st.boundary res.root₂))
      numMerges := st.numMerges + 1 }
  else
    st1

/-- Lines 1–2 of Algorithm 2 (`main.tex:691-693`): initialize the union-find forest, support
table, cluster sizes/parities/boundary lists, fuse all initially erased edges `ε₀`, and collect
the list `L` of odd cluster roots with nonempty boundary. -/
noncomputable def ufInit [Fintype E] [DecidableEq E]
    (G : GraphCSSCode (Fin n) E F) (ε₀ : Finset E) (σ : Finset (Fin n)) : UFDecoderState n E :=
  let sup₀ : E → SupportState (Fin n) := initSupport ε₀
  let st0 : UFDecoderState n E :=
    { uf := UnionFind.init n
      size := fun _ => 1
      parity := fun v => decide (v ∈ σ)
      boundary := fun v => if G.isBoundaryVertex sup₀ v then BList.chunk [v] else BList.empty
      sup := sup₀
      oddRoots := []
      ufSteps := 0
      ufOps := 0
      numMerges := 0
      appendScans := 0
      growCount := fun _ => 0
      pruneCount := fun _ => 0
      fusionEdgesProcessed := 0
      rootUpdates := 0 }
  let st1 := ε₀.toList.foldl (G.ufMergeEdge) st0
  let roots := (Finset.univ.filter fun r : Fin n ↦
    ufRoot st1.uf r = r ∧ st1.parity r = true ∧ (st1.boundary r).toList ≠ []).toList
  { st1 with oddRoots := roots }

/-! ### Invariant Framework for Algorithm 2 -/

/-- Cluster-structure and Tarjan potential invariant preserved across single-edge merges. -/
structure CoreInv [Fintype E] [DecidableEq E] (G : GraphCSSCode (Fin n) E F)
    (σ : Finset (Fin n)) (p : Partition n) (st : UFDecoderState n E) : Prop where
  /-- Underlying `Batteries.UnionFind` represents abstract partition `p`. -/
  rep : UnionFind.Rep p st.uf
  /-- Stored `size r` equals the cardinality of `r`'s equivalence class at every root `r`. -/
  size_eq : ∀ r : Fin n, ufRoot st.uf r = r → st.size r = (p.classOf r).card
  /-- Stored `parity r` equals `decide (Odd (σ ∩ p.classOf r).card)` at every root `r`. -/
  parity_eq : ∀ r : Fin n, ufRoot st.uf r = r →
    st.parity r = decide (Odd (σ ∩ p.classOf r).card)
  /-- Every non-root has empty boundary list. -/
  boundary_nonroot : ∀ r : Fin n, ufRoot st.uf r ≠ r → st.boundary r = BList.empty
  /-- Every root's boundary list is duplicate-free. -/
  boundary_nodup : ∀ r : Fin n, ufRoot st.uf r = r → (st.boundary r).toList.Nodup
  /-- Every root's boundary list is contained in `p.classOf r`. -/
  boundary_sub : ∀ r : Fin n, ufRoot st.uf r = r →
    ∀ v ∈ (st.boundary r).toList, p.rel r v = true
  /-- Tarjan potential invariant for concrete `Batteries.UnionFind` steps. -/
  uf_pot : st.ufSteps + UnionFind.tarjanPotential n p st.uf ≤
    st.ufOps * (5 * Nat.inverseAckermann n + 2)
  /-- Exact splice-node accounting: scanned appends + live appends = total merges. -/
  append_eq : st.appendScans + ∑ r : Fin n, (st.boundary r).numAppends = st.numMerges
  /-- Exact component-count accounting: merges + live components = `n`. -/
  merges_eq : st.numMerges + p.numComponents = n

/-- Full round-boundary invariant for Algorithm 2 (`ufInit`, `ufGrowRound`, `ufValidateAux`). -/
structure RoundInv [Fintype E] [DecidableEq E] (G : GraphCSSCode (Fin n) E F)
    (ε₀ : Finset E) (σ : Finset (Fin n)) (p : Partition n) (st : UFDecoderState n E) : Prop where
  /-- Core union-find and potential invariants. -/
  core : G.CoreInv σ p st
  /-- Edge support table is valid (`halfGrown v → v ∈ ends e`). -/
  validSup : G.ValidSupport st.sup
  /-- Support table is initialized to `.grown` on `ε₀`. -/
  sup_init : ∀ e ∈ ε₀, st.sup e = .grown
  /-- Partition `p` equals connected components of `G.erasureGraph (G.fullEdges H)`. -/
  part_eq : ∀ u v : Fin n,
    p.rel u v = true ↔ (G.erasureGraph (G.fullEdges (G.supportToHalfEdges st.sup))).Reachable u v
  /-- Every current boundary vertex of a cluster lies in its root's boundary list. -/
  boundary_sup : ∀ r : Fin n, ufRoot st.uf r = r → ∀ v : Fin n,
    p.rel r v = true → G.isBoundaryVertex st.sup v = true → v ∈ (st.boundary r).toList
  /-- Every surviving odd root's boundary list contains only current boundary vertices. -/
  boundary_odd_exact : ∀ r ∈ st.oddRoots, ∀ v ∈ (st.boundary r).toList,
    G.isBoundaryVertex st.sup v = true
  /-- `oddRoots` is a `Nodup` list of all odd roots containing at least one boundary vertex. -/
  oddRoots_nodup : st.oddRoots.Nodup
  oddRoots_mem : ∀ r : Fin n, r ∈ st.oddRoots ↔
    ufRoot st.uf r = r ∧ st.parity r = true ∧
      ∃ v : Fin n, p.rel r v = true ∧ G.isBoundaryVertex st.sup v = true
  /-- Exact fusion-edge accounting: processed fusion edges + non-grown edges = non-erased edges. -/
  fusion_eq : st.fusionEdgesProcessed +
    (Finset.univ.filter fun e : E ↦ st.sup e ≠ .grown).card =
    (Finset.univ.filter fun e : E ↦ e ∉ ε₀).card
  /-- Exact `ufOps` accounting. -/
  ufOps_eq : st.ufOps = 4 * ε₀.card + 4 * st.fusionEdgesProcessed + st.rootUpdates
  /-- Root-list updates bounded by total vertex growth count. -/
  rootUpdates_le : st.rootUpdates ≤ ∑ v : Fin n, st.growCount v
  /-- Two-round boundary-vertex invariant (`main.tex:664`). -/
  grow_le_two : ∀ v : Fin n, st.growCount v ≤ 2
  grow_one_ne_unocc : ∀ v : Fin n, 1 ≤ st.growCount v →
    ∀ e : E, v ∈ G.ends e → st.sup e ≠ .unoccupied
  grow_two_grown : ∀ v : Fin n, 2 ≤ st.growCount v →
    ∀ e : E, v ∈ G.ends e → st.sup e = .grown
  /-- Per-vertex boundary-pruning potential bound. -/
  prune_pot : ∀ v : Fin n, st.pruneCount v ≤ st.growCount v +
    (if ∃ r ∈ st.oddRoots, v ∈ (st.boundary r).toList then 1 else 0) +
    (if ∃ r : Fin n, ufRoot st.uf r = r ∧ v ∈ (st.boundary r).toList then 0 else 1)

/-! ### Helper Lemmas on Parities, Sums, and `ufMergeEdge` -/

private lemma xor_decide_odd_union [DecidableEq (Fin n)] {σ A B : Finset (Fin n)}
    (hdisj : Disjoint A B) :
    xor (decide (Odd (σ ∩ A).card)) (decide (Odd (σ ∩ B).card)) =
      decide (Odd (σ ∩ (A ∪ B)).card) := by
  have hdisj' : Disjoint (σ ∩ A) (σ ∩ B) :=
    Finset.disjoint_left.mpr fun x h1 h2 =>
      Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
  have hcard : (σ ∩ (A ∪ B)).card = (σ ∩ A).card + (σ ∩ B).card := by
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hdisj']
  rw [hcard]
  by_cases ha : Odd (σ ∩ A).card <;> by_cases hb : Odd (σ ∩ B).card
  · have hev : ¬ Odd ((σ ∩ A).card + (σ ∩ B).card) := by
      obtain ⟨k₁, hk₁⟩ := ha; obtain ⟨k₂, hk₂⟩ := hb
      exact Nat.not_odd_iff_even.mpr ⟨k₁ + k₂ + 1, by omega⟩
    simp [ha, hb, hev]
  · have hod : Odd ((σ ∩ A).card + (σ ∩ B).card) := by
      obtain ⟨k₁, hk₁⟩ := ha; obtain ⟨k₂, hk₂⟩ := Nat.not_odd_iff_even.mp hb
      exact ⟨k₁ + k₂, by omega⟩
    simp [ha, hb, hod]
  · have hod : Odd ((σ ∩ A).card + (σ ∩ B).card) := by
      obtain ⟨k₁, hk₁⟩ := Nat.not_odd_iff_even.mp ha; obtain ⟨k₂, hk₂⟩ := hb
      exact ⟨k₁ + k₂, by omega⟩
    simp [ha, hb, hod]
  · have hev : ¬ Odd ((σ ∩ A).card + (σ ∩ B).card) := by
      obtain ⟨k₁, hk₁⟩ := Nat.not_odd_iff_even.mp ha
      obtain ⟨k₂, hk₂⟩ := Nat.not_odd_iff_even.mp hb
      exact Nat.not_odd_iff_even.mpr ⟨k₁ + k₂, by omega⟩
    simp [ha, hb, hev]

private lemma classOf_merge_eq_union' {p : Partition n} {x y z : Fin n}
    (hz : p.rel z x = true ∨ p.rel z y = true) :
    (p.merge x y).classOf z = p.classOf x ∪ p.classOf y := by
  ext w
  simp only [Partition.mem_classOf, Finset.mem_union, Partition.rel_merge_eq_true]
  rcases hz with hzx | hzy <;> constructor
  · rintro (hzw | ⟨_, hyw⟩ | ⟨_, hxw⟩)
    exacts [Or.inl (p.trans (p.symm hzx) hzw), Or.inr hyw, Or.inl hxw]
  · rintro (hxw | hyw)
    exacts [Or.inl (p.trans hzx hxw), Or.inr (Or.inl ⟨hzx, hyw⟩)]
  · rintro (hzw | ⟨_, hyw⟩ | ⟨_, hxw⟩)
    exacts [Or.inr (p.trans (p.symm hzy) hzw), Or.inr hyw, Or.inl hxw]
  · rintro (hxw | hyw)
    exacts [Or.inr (Or.inr ⟨hzy, hxw⟩), Or.inl (p.trans hzy hyw)]

private lemma classOf_merge_of_not_rel' {p : Partition n} {x y z : Fin n}
    (hzx : p.rel z x = false) (hzy : p.rel z y = false) :
    (p.merge x y).classOf z = p.classOf z := by
  ext w
  simp only [Partition.mem_classOf, Partition.rel_merge, hzx, hzy, Bool.false_and, Bool.or_false]

private lemma ufMergeEdge_coreInv [Fintype E] [DecidableEq E]
    {G : GraphCSSCode (Fin n) E F} {σ : Finset (Fin n)} {p : Partition n}
    {st : UFDecoderState n E} (hinv : G.CoreInv σ p st) (e : E) :
    let (u, v) := G.edgeEndpoints e
    let st' := G.ufMergeEdge st e
    G.CoreInv σ (p.merge u v) st' ∧
    st'.sup = st.sup ∧
    st'.oddRoots = st.oddRoots ∧
    st'.ufOps = st.ufOps + 4 ∧
    st'.growCount = st.growCount ∧
    st'.pruneCount = st.pruneCount ∧
    st'.fusionEdgesProcessed = st.fusionEdgesProcessed ∧
    st'.rootUpdates = st.rootUpdates ∧
    (∀ w : Fin n, (∃ r : Fin n, ufRoot st'.uf r = r ∧ w ∈ (st'.boundary r).toList) ↔
      (∃ r : Fin n, ufRoot st.uf r = r ∧ w ∈ (st.boundary r).toList)) := by
  rcases hpair : G.edgeEndpoints e with ⟨u, v⟩
  set res := ufUnion st.uf u v with hres_def
  obtain ⟨hr', hr1_eq, hr2_eq, hmerged_iff, hrNew_or, hroot_all, hpot_step⟩ :=
    hres_def ▸ ufUnion_spec hinv.rep u v
  have hr1_root : ufRoot st.uf res.root₁ = res.root₁ := by rw [hr1_eq, ufRoot_idempotent]
  have hr2_root : ufRoot st.uf res.root₂ = res.root₂ := by rw [hr2_eq, ufRoot_idempotent]
  have hrel_r1 : p.rel res.root₁ u = true := by
    rw [← ufRoot_eq_iff_rel hinv.rep, hr1_root, hr1_eq]
  have hrel_r2 : p.rel res.root₂ v = true := by
    rw [← ufRoot_eq_iff_rel hinv.rep, hr2_root, hr2_eq]
  by_cases hmer : res.merged = true
  · have hne12 : res.root₁ ≠ res.root₂ := hmerged_iff.mp hmer
    have hrel_uv_false : p.rel u v = false := by
      cases h : p.rel u v
      · rfl
      · exact False.elim (hne12 (by rw [hr1_eq, hr2_eq, ufRoot_eq_iff_rel hinv.rep]; exact h))
    have hrel_r1r2_false : p.rel res.root₁ res.root₂ = false := by
      cases h : p.rel res.root₁ res.root₂
      · rfl
      · exact False.elim (hne12
          (by rw [← hr1_root, ← hr2_root, ufRoot_eq_iff_rel hinv.rep]; exact h))
    let rNew := res.rootNew
    let rOld := if rNew = res.root₁ then res.root₂ else res.root₁
    have hst' : G.ufMergeEdge st e =
        { st with
          uf := res.state
          size := Function.update st.size rNew (st.size res.root₁ + st.size res.root₂)
          parity := Function.update st.parity rNew (xor (st.parity res.root₁) (st.parity res.root₂))
          boundary := Function.update (Function.update st.boundary rOld BList.empty) rNew
            (BList.append (st.boundary res.root₁) (st.boundary res.root₂))
          ufSteps := st.ufSteps + res.steps
          ufOps := st.ufOps + 4
          numMerges := st.numMerges + 1 } := by
      simp only [ufMergeEdge, hpair, ← hres_def, hmer, ↓reduceIte, rNew, rOld]
    dsimp only
    rw [hst']
    have hnew_old_ne : rNew ≠ rOld := by
      rcases hrNew_or with h | h <;> simp [rNew, rOld, h, hne12, hne12.symm]
    have hpair_set : ∀ i : Fin n, (i = rNew ∨ i = rOld) ↔ (i = res.root₁ ∨ i = res.root₂) := by
      intro i
      rcases hrNew_or with h | h
      · simp [rNew, rOld, h]
      · simp [rNew, rOld, h, hne12.symm, or_comm]
    have hroot_rNew : ufRoot res.state rNew = rNew := by
      rw [hroot_all rNew]
      rcases hrNew_or with h | h <;> simp [rNew, h, hr1_root, hr2_root]
    have hroot_rOld : ufRoot res.state rOld = rNew := by
      rw [hroot_all rOld]
      rcases hrNew_or with h | h
      · simp [rNew, rOld, h, hr2_root]
      · simp [rNew, rOld, h, hr1_root, hne12.symm]
    have hroot_iff : ∀ r : Fin n, ufRoot res.state r = r ↔
        ufRoot st.uf r = r ∧ r ≠ rOld := by
      intro r
      rw [hroot_all r]
      by_cases h12 : ufRoot st.uf r = res.root₁ ∨ ufRoot st.uf r = res.root₂
      · simp only [h12, ↓reduceIte]
        constructor
        · rintro rfl
          refine ⟨?_, hnew_old_ne⟩
          rcases hrNew_or with h | h <;> simp [h, hr1_root, hr2_root]
        · rintro ⟨hrr, hne_old⟩
          have : r = res.root₁ ∨ r = res.root₂ := by rwa [hrr] at h12
          rcases (hpair_set r).mpr this with h | h
          · exact h.symm
          · exact absurd h hne_old
      · simp only [h12, ↓reduceIte]
        constructor
        · intro hrr
          refine ⟨hrr, fun heq => h12 ?_⟩
          rw [hrr]
          exact (hpair_set r).mp (Or.inr heq)
        · exact And.left
    have hdisj_12 : Disjoint (p.classOf res.root₁) (p.classOf res.root₂) :=
      Partition.disjoint_classOf_of_rel_eq_false hrel_r1r2_false
    have hclass_rNew : (p.merge u v).classOf rNew = p.classOf res.root₁ ∪ p.classOf res.root₂ := by
      have hcu : p.classOf u = p.classOf res.root₁ := Partition.classOf_eq_iff.mpr (p.symm hrel_r1)
      have hcv : p.classOf v = p.classOf res.root₂ := Partition.classOf_eq_iff.mpr (p.symm hrel_r2)
      rw [← hcu, ← hcv]
      apply classOf_merge_eq_union'
      rcases hrNew_or with h | h
      · exact Or.inl (by change p.rel res.rootNew u = true; rw [h]; exact hrel_r1)
      · exact Or.inr (by change p.rel res.rootNew v = true; rw [h]; exact hrel_r2)
    have hclass_other : ∀ r : Fin n, ufRoot st.uf r = r → r ≠ res.root₁ → r ≠ res.root₂ →
        (p.merge u v).classOf r = p.classOf r := by
      intro r hrr hne1 hne2
      apply classOf_merge_of_not_rel'
      · cases h : p.rel r u
        · rfl
        · exact False.elim (hne1 (by rw [← hrr, hr1_eq, ufRoot_eq_iff_rel hinv.rep]; exact h))
      · cases h : p.rel r v
        · rfl
        · exact False.elim (hne2 (by rw [← hrr, hr2_eq, ufRoot_eq_iff_rel hinv.rep]; exact h))
    -- Sum of `numAppends` increases by exactly `1`.
    have hsum_app :
        ∑ r : Fin n, (Function.update (Function.update st.boundary rOld BList.empty) rNew
          (BList.append (st.boundary res.root₁) (st.boundary res.root₂)) r).numAppends =
        (∑ r : Fin n, (st.boundary r).numAppends) + 1 := by
      have hpair_add : (st.boundary rNew).numAppends + (st.boundary rOld).numAppends =
          (st.boundary res.root₁).numAppends + (st.boundary res.root₂).numAppends := by
        rcases hrNew_or with h | h
        · simp [rNew, rOld, h]
        · simp [rNew, rOld, h, hne12.symm, Nat.add_comm]
      have hsplit : ∀ f : Fin n → ℕ, ∑ r : Fin n, f r =
          f rNew + f rOld + ∑ r ∈ (Finset.univ.erase rNew).erase rOld, f r := by
        intro f
        have hm1 : rNew ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ rNew
        have hm2 : rOld ∈ (Finset.univ : Finset (Fin n)).erase rNew :=
          Finset.mem_erase.mpr ⟨hnew_old_ne.symm, Finset.mem_univ rOld⟩
        rw [← Finset.add_sum_erase _ f hm1, ← Finset.add_sum_erase _ f hm2]
        omega
      rw [hsplit, hsplit (fun r => (st.boundary r).numAppends)]
      have hrest : ∑ r ∈ (Finset.univ.erase rNew).erase rOld,
          (Function.update (Function.update st.boundary rOld BList.empty) rNew
            (BList.append (st.boundary res.root₁) (st.boundary res.root₂)) r).numAppends =
          ∑ r ∈ (Finset.univ.erase rNew).erase rOld, (st.boundary r).numAppends := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hne_old : r ≠ rOld := (Finset.mem_erase.mp hr).1
        have hne_new : r ≠ rNew := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [Function.update_of_ne hne_new, Function.update_of_ne hne_old]
      rw [hrest, Function.update_self, Function.update_of_ne hnew_old_ne.symm,
        Function.update_self, BList.numAppends_append, BList.numAppends_empty]
      omega
    have hcomp_dec := Partition.numComponents_merge_of_not_rel hrel_uv_false
    refine ⟨⟨hr', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · intro r hr_root
      dsimp only at hr_root ⊢
      obtain ⟨hrr, hne_old⟩ := (hroot_iff r).mp hr_root
      by_cases hreq : r = rNew
      · subst hreq
        rw [Function.update_self, hclass_rNew, Finset.card_union_of_disjoint hdisj_12,
          hinv.size_eq res.root₁ hr1_root, hinv.size_eq res.root₂ hr2_root]
      · have hne1 : r ≠ res.root₁ := fun h => by
          rcases (hpair_set r).mpr (Or.inl h) with h' | h'
          · exact hreq h'
          · exact hne_old h'
        have hne2 : r ≠ res.root₂ := fun h => by
          rcases (hpair_set r).mpr (Or.inr h) with h' | h'
          · exact hreq h'
          · exact hne_old h'
        rw [Function.update_of_ne hreq, hclass_other r hrr hne1 hne2]
        exact hinv.size_eq r hrr
    · intro r hr_root
      dsimp only at hr_root ⊢
      obtain ⟨hrr, hne_old⟩ := (hroot_iff r).mp hr_root
      by_cases hreq : r = rNew
      · subst hreq
        rw [Function.update_self, hclass_rNew, hinv.parity_eq res.root₁ hr1_root,
          hinv.parity_eq res.root₂ hr2_root]
        exact xor_decide_odd_union hdisj_12
      · have hne1 : r ≠ res.root₁ := fun h => by
          rcases (hpair_set r).mpr (Or.inl h) with h' | h'
          · exact hreq h'
          · exact hne_old h'
        have hne2 : r ≠ res.root₂ := fun h => by
          rcases (hpair_set r).mpr (Or.inr h) with h' | h'
          · exact hreq h'
          · exact hne_old h'
        rw [Function.update_of_ne hreq, hclass_other r hrr hne1 hne2]
        exact hinv.parity_eq r hrr
    · intro r hnr
      dsimp only at hnr ⊢
      by_cases hreq : r = rNew
      · exact False.elim (hnr (hreq ▸ hroot_rNew))
      · rw [Function.update_of_ne hreq]
        by_cases hold : r = rOld
        · subst hold; exact Function.update_self _ _ _
        · rw [Function.update_of_ne hold]
          have hnr_old : ufRoot st.uf r ≠ r := fun hrr => hnr ((hroot_iff r).mpr ⟨hrr, hold⟩)
          exact hinv.boundary_nonroot r hnr_old
    · intro r hr_root
      dsimp only at hr_root ⊢
      obtain ⟨hrr, hne_old⟩ := (hroot_iff r).mp hr_root
      by_cases hreq : r = rNew
      · subst hreq
        rw [Function.update_self, BList.toList_append, List.nodup_append]
        refine ⟨hinv.boundary_nodup res.root₁ hr1_root, hinv.boundary_nodup res.root₂ hr2_root, ?_⟩
        intro a ha b hb heq
        subst heq
        have h1 := hinv.boundary_sub res.root₁ hr1_root a ha
        have h2 := hinv.boundary_sub res.root₂ hr2_root a hb
        exact Finset.disjoint_left.mp hdisj_12
          (Partition.mem_classOf.mpr h1) (Partition.mem_classOf.mpr h2)
      · rw [Function.update_of_ne hreq, Function.update_of_ne hne_old]
        exact hinv.boundary_nodup r hrr
    · intro r hr_root w hw
      dsimp only at hr_root hw
      obtain ⟨hrr, hne_old⟩ := (hroot_iff r).mp hr_root
      by_cases hreq : r = rNew
      · subst hreq
        rw [Function.update_self, BList.toList_append, List.mem_append] at hw
        rw [← Partition.mem_classOf, hclass_rNew, Finset.mem_union,
          Partition.mem_classOf, Partition.mem_classOf]
        rcases hw with h1 | h2
        · exact Or.inl (hinv.boundary_sub res.root₁ hr1_root w h1)
        · exact Or.inr (hinv.boundary_sub res.root₂ hr2_root w h2)
      · rw [Function.update_of_ne hreq, Function.update_of_ne hne_old] at hw
        have h1 : p.rel r w = true := hinv.boundary_sub r hrr w hw
        exact Partition.rel_merge_eq_true.mpr (Or.inl h1)
    · dsimp only
      have hpot0 := hinv.uf_pot
      have hmul : (st.ufOps + 4) * (5 * Nat.inverseAckermann n + 2) =
          st.ufOps * (5 * Nat.inverseAckermann n + 2) + 4 * (5 * Nat.inverseAckermann n + 2) := by
        ring
      rw [hmul]
      omega
    · dsimp only
      have ha0 := hinv.append_eq
      rw [hsum_app]
      omega
    · dsimp only
      have hm0 := hinv.merges_eq
      omega
    · intro w
      dsimp only
      constructor
      · rintro ⟨r, hr_root, hw⟩
        obtain ⟨hrr, hne_old⟩ := (hroot_iff r).mp hr_root
        by_cases hreq : r = rNew
        · subst hreq
          rw [Function.update_self, BList.toList_append, List.mem_append] at hw
          rcases hw with h1 | h2
          · exact ⟨res.root₁, hr1_root, h1⟩
          · exact ⟨res.root₂, hr2_root, h2⟩
        · rw [Function.update_of_ne hreq, Function.update_of_ne hne_old] at hw
          exact ⟨r, hrr, hw⟩
      · rintro ⟨r, hrr, hw⟩
        by_cases h12 : r = res.root₁ ∨ r = res.root₂
        · refine ⟨rNew, hroot_rNew, ?_⟩
          rw [Function.update_self, BList.toList_append, List.mem_append]
          exact h12.elim (fun h => Or.inl (h ▸ hw)) (fun h => Or.inr (h ▸ hw))
        · push Not at h12
          have hne_new : r ≠ rNew := fun h => by
            rcases (hpair_set r).mp (Or.inl h) with h' | h'
            · exact h12.1 h'
            · exact h12.2 h'
          have hne_old : r ≠ rOld := fun h => by
            rcases (hpair_set r).mp (Or.inr h) with h' | h'
            · exact h12.1 h'
            · exact h12.2 h'
          refine ⟨r, (hroot_iff r).mpr ⟨hrr, hne_old⟩, ?_⟩
          rw [Function.update_of_ne hne_new, Function.update_of_ne hne_old]
          exact hw
  · have hmer_f : res.merged = false := Bool.eq_false_iff.mpr hmer
    have hst' : G.ufMergeEdge st e =
        { st with
          uf := res.state
          ufSteps := st.ufSteps + res.steps
          ufOps := st.ufOps + 4 } := by
      simp only [ufMergeEdge, hpair, ← hres_def, hmer_f, Bool.false_eq_true, ↓reduceIte]
    dsimp only
    rw [hst']
    have hreq12 : res.root₁ = res.root₂ := by
      by_contra hne
      exact hmer (hmerged_iff.mpr hne)
    have hrel_uv : p.rel u v = true := by
      rw [← ufRoot_eq_iff_rel hinv.rep, ← hr1_eq, ← hr2_eq, hreq12]
    have hp_eq : p.merge u v = p := Partition.merge_of_rel hrel_uv
    have hroot_eq : ∀ i : Fin n, ufRoot res.state i = ufRoot st.uf i := by
      intro i
      rw [hroot_all i]
      have hrNew_eq : res.rootNew = res.root₁ := hrNew_or.elim id (fun h => h.trans hreq12.symm)
      rw [hreq12, hrNew_eq, hreq12]
      split_ifs with h
      · exact h.elim Eq.symm Eq.symm
      · rfl
    refine ⟨⟨hr', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · intro r hr_root; rw [hp_eq]; exact hinv.size_eq r (by rwa [hroot_eq] at hr_root)
    · intro r hr_root; rw [hp_eq]; exact hinv.parity_eq r (by rwa [hroot_eq] at hr_root)
    · intro r hnr; exact hinv.boundary_nonroot r (by rwa [hroot_eq] at hnr)
    · intro r hr_root; exact hinv.boundary_nodup r (by rwa [hroot_eq] at hr_root)
    · intro r hr_root w hw
      rw [hp_eq]
      exact hinv.boundary_sub r (by rwa [hroot_eq] at hr_root) w hw
    · dsimp only
      have hpot0 := hinv.uf_pot
      have hmul : (st.ufOps + 4) * (5 * Nat.inverseAckermann n + 2) =
          st.ufOps * (5 * Nat.inverseAckermann n + 2) + 4 * (5 * Nat.inverseAckermann n + 2) := by
        ring
      rw [hmul]
      omega
    · exact hinv.append_eq
    · rw [hp_eq]; exact hinv.merges_eq
    · intro w; simp only [hroot_eq]

/-- Preservation of `CoreInv`, boundary-membership union, and operation counts across a list of
`ufMergeEdge` operations. -/
theorem foldl_ufMergeEdge_spec [Fintype E] [DecidableEq E]
    {G : GraphCSSCode (Fin n) E F} {σ : Finset (Fin n)} (es : List E)
    {p₀ : Partition n} {st₀ : UFDecoderState n E} (hinv : G.CoreInv σ p₀ st₀) :
    let pFin := es.foldl (fun p e => p.merge (G.edgeEndpoints e).1 (G.edgeEndpoints e).2) p₀
    let stFin := es.foldl (G.ufMergeEdge) st₀
    G.CoreInv σ pFin stFin ∧
    stFin.sup = st₀.sup ∧
    stFin.oddRoots = st₀.oddRoots ∧
    stFin.ufOps = st₀.ufOps + 4 * es.length ∧
    stFin.growCount = st₀.growCount ∧
    stFin.pruneCount = st₀.pruneCount ∧
    stFin.fusionEdgesProcessed = st₀.fusionEdgesProcessed ∧
    stFin.rootUpdates = st₀.rootUpdates ∧
    (∀ w : Fin n, (∃ r : Fin n, ufRoot stFin.uf r = r ∧ w ∈ (stFin.boundary r).toList) ↔
      (∃ r : Fin n, ufRoot st₀.uf r = r ∧ w ∈ (st₀.boundary r).toList)) := by
  induction es generalizing p₀ st₀ with
  | nil =>
    exact ⟨hinv, rfl, rfl, by simp, rfl, rfl, rfl, rfl, fun _ => Iff.rfl⟩
  | cons e es ih =>
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨hinv1, hsup1, hodd1, hops1, hgrow1, hprune1, hfus1, hru1, hbnd1⟩ :=
      ufMergeEdge_coreInv hinv e
    obtain ⟨hinv', hsup', hodd', hops', hgrow', hprune', hfus', hru', hbnd'⟩ := ih hinv1
    refine ⟨hinv', hsup'.trans hsup1, hodd'.trans hodd1, ?_,
      hgrow'.trans hgrow1, hprune'.trans hprune1, hfus'.trans hfus1, hru'.trans hru1,
      fun w => (hbnd' w).trans (hbnd1 w)⟩
    omega

/-- Partition reachability after folding `Partition.merge` over a list of edges `es`. -/
theorem rel_foldl_merge_iff_eqvGen {G : GraphCSSCode (Fin n) E F}
    (es : List E) (p₀ : Partition n) (a b : Fin n) :
    (es.foldl (fun p e => p.merge (G.edgeEndpoints e).1 (G.edgeEndpoints e).2) p₀).rel a b = true ↔
      Relation.EqvGen (fun u v => p₀.rel u v = true ∨ ∃ e ∈ es, G.ends e = s(u, v)) a b := by
  induction es generalizing p₀ a b with
  | nil =>
    simp only [List.foldl_nil, List.not_mem_nil, false_and, exists_false, or_false]
    constructor
    · intro h; exact Relation.EqvGen.rel a b h
    · intro h
      induction h with
      | rel _ _ h => exact h
      | refl _ => exact p₀.refl _
      | symm _ _ _ ih => exact p₀.symm ih
      | trans _ _ _ _ _ ih1 ih2 => exact p₀.trans ih1 ih2
  | cons e es ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (p₀.merge (G.edgeEndpoints e).1 (G.edgeEndpoints e).2) a b]
    have hend_e := (G.edgeEndpoints_spec e).2
    constructor
    · intro h
      induction h with
      | rel x y hxy =>
        rcases hxy with hmerge | ⟨e', he', hend'⟩
        · have heqv := (Partition.rel_merge_iff_eqvGen).mp hmerge
          clear hmerge
          induction heqv with
          | rel u v huv =>
            rcases huv with h0 | ⟨rfl, rfl⟩
            · exact Relation.EqvGen.rel _ _ (Or.inl h0)
            · exact Relation.EqvGen.rel _ _ (Or.inr ⟨e, Or.inl rfl, hend_e⟩)
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih' => exact Relation.EqvGen.symm _ _ ih'
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        · exact Relation.EqvGen.rel _ _ (Or.inr ⟨e', Or.inr he', hend'⟩)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih' => exact Relation.EqvGen.symm _ _ ih'
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    · intro h
      induction h with
      | rel x y hxy =>
        rcases hxy with h0 | ⟨e', rfl | he', hend'⟩
        · exact Relation.EqvGen.rel _ _ (Or.inl (Partition.rel_merge_eq_true.mpr (Or.inl h0)))
        · have heq : s(x, y) = s((G.edgeEndpoints e').1, (G.edgeEndpoints e').2) :=
            hend'.symm.trans hend_e
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Relation.EqvGen.rel _ _ (Or.inl (Partition.rel_merge_eq_true.mpr
              (Or.inr (Or.inl ⟨p₀.refl _, p₀.refl _⟩))))
          · exact Relation.EqvGen.rel _ _ (Or.inl (Partition.rel_merge_eq_true.mpr
              (Or.inr (Or.inr ⟨p₀.refl _, p₀.refl _⟩))))
        · exact Relation.EqvGen.rel _ _ (Or.inr ⟨e', he', hend'⟩)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih' => exact Relation.EqvGen.symm _ _ ih'
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Equivalence between `EqvGen` of `erasureGraph ε` adjacency and `SimpleGraph.Reachable`. -/
theorem eqvGen_erasureGraph_iff_reachable (G : GraphCSSCode (Fin n) E F) (ε : Finset E)
    (a b : Fin n) :
    Relation.EqvGen (fun u v => u = v ∨ ∃ e ∈ ε, G.ends e = s(u, v)) a b ↔
      (G.erasureGraph ε).Reachable a b := by
  constructor
  · intro h
    induction h with
    | rel u v huv =>
      rcases huv with rfl | ⟨e, he, hend⟩
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ((G.erasureGraph_adj ε).mpr ⟨e, he, hend⟩)
    | refl _ => exact SimpleGraph.Reachable.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · rintro ⟨w⟩
    induction w with
    | nil => exact Relation.EqvGen.refl _
    | @cons x y z hxy _ ih =>
      obtain ⟨e, he, hend⟩ := (G.erasureGraph_adj ε).mp hxy
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel x y (Or.inr ⟨e, he, hend⟩)) ih

/-- Exact invariant established by `ufInit`. -/
theorem ufInit_roundInv [Fintype E] [DecidableEq E]
    (G : GraphCSSCode (Fin n) E F) (ε₀ : Finset E) (σ : Finset (Fin n)) :
    ∃ p : Partition n, G.RoundInv ε₀ σ p (G.ufInit ε₀ σ) ∧
      G.supportToHalfEdges (G.ufInit ε₀ σ).sup = G.fullHalfEdges ε₀ := by
  dsimp only [ufInit]
  let sup₀ : E → SupportState (Fin n) := initSupport ε₀
  let st0 : UFDecoderState n E :=
    { uf := UnionFind.init n
      size := fun _ => 1
      parity := fun v => decide (v ∈ σ)
      boundary := fun v => if G.isBoundaryVertex sup₀ v then BList.chunk [v] else BList.empty
      sup := sup₀
      oddRoots := []
      ufSteps := 0
      ufOps := 0
      numMerges := 0
      appendScans := 0
      growCount := fun _ => 0
      pruneCount := fun _ => 0
      fusionEdgesProcessed := 0
      rootUpdates := 0 }
  have hclass0 : ∀ v : Fin n, (Partition.discrete n).classOf v = {v} := fun v => by
    ext w
    rw [Partition.mem_classOf, Partition.rel_discrete_eq_true, Finset.mem_singleton, eq_comm]
  have hcore0 : G.CoreInv σ (Partition.discrete n) st0 := by
    refine ⟨UnionFind.rep_init n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r _; simp [st0, hclass0]
    · intro r _
      rw [hclass0 r]
      by_cases hr : r ∈ σ
      · have : σ ∩ {r} = {r} := by ext w; simp [hr]
        simp [st0, hr]
      · have : σ ∩ {r} = ∅ := by
          ext w
          simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
            not_and]
          rintro hw rfl
          exact hr hw
        simp [st0, hr, this]
    · intro r hnr; exact False.elim (hnr (ufRoot_init r))
    · intro r _; dsimp only [st0]; split_ifs <;> simp
    · intro r _ w hw
      dsimp only [st0] at hw
      split_ifs at hw
      · simp only [BList.toList_chunk, List.mem_singleton] at hw
        subst hw
        exact (Partition.discrete n).refl w
      · simp only [BList.toList_empty, List.not_mem_nil] at hw
    · simp [st0, UnionFind.tarjanPotential_init]
    · have h0 : ∀ r : Fin n, (st0.boundary r).numAppends = 0 := fun r => by
        dsimp only [st0]; split_ifs <;> simp
      simp [st0, h0]
    · simp [st0, Partition.numComponents_discrete]
  obtain ⟨hcore1, hsup1, _, hops1, hgrow1, hprune1, hfus1, hru1, hbnd1⟩ :=
    foldl_ufMergeEdge_spec ε₀.toList hcore0
  let p1 := ε₀.toList.foldl (fun p e => p.merge (G.edgeEndpoints e).1 (G.edgeEndpoints e).2)
    (Partition.discrete n)
  let st1 := ε₀.toList.foldl (G.ufMergeEdge) st0
  have hsup_init : st1.sup = initSupport ε₀ := hsup1
  have hH_eq : G.supportToHalfEdges st1.sup = G.fullHalfEdges ε₀ := by
    rw [hsup_init]; exact G.supportToHalfEdges_initSupport ε₀
  have hfull_eq : G.fullEdges (G.supportToHalfEdges st1.sup) = ε₀ := by
    rw [fullEdges_supportToHalfEdges, hsup_init]
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, initSupport_eq_grown_iff]
  have hpart_eq : ∀ u v : Fin n,
      p1.rel u v = true ↔
        (G.erasureGraph (G.fullEdges (G.supportToHalfEdges st1.sup))).Reachable u v := by
    intro u v
    rw [hfull_eq, ← eqvGen_erasureGraph_iff_reachable, rel_foldl_merge_iff_eqvGen]
    have hrel : (fun a b : Fin n => (Partition.discrete n).rel a b = true ∨
          ∃ e ∈ ε₀.toList, G.ends e = s(a, b)) =
        (fun a b : Fin n => a = b ∨ ∃ e ∈ ε₀, G.ends e = s(a, b)) := by
      funext a b
      simp [Finset.mem_toList]
    rw [hrel]
  have hbnd_exact : ∀ r : Fin n, ufRoot st1.uf r = r → ∀ v : Fin n,
      v ∈ (st1.boundary r).toList ↔ p1.rel r v = true ∧ G.isBoundaryVertex st1.sup v = true := by
    intro r hr_root v
    constructor
    · intro hv
      refine ⟨hcore1.boundary_sub r hr_root v hv, ?_⟩
      obtain ⟨r₀, _, hv0⟩ := (hbnd1 v).mp ⟨r, hr_root, hv⟩
      dsimp only [st0] at hv0
      split_ifs at hv0 with hb
      · simp only [BList.toList_chunk, List.mem_singleton] at hv0
        subst hv0
        rwa [hsup_init]
      · simp only [BList.toList_empty, List.not_mem_nil] at hv0
    · rintro ⟨hrel, hbnd⟩
      have hv0 : ∃ r₀ : Fin n, ufRoot st0.uf r₀ = r₀ ∧ v ∈ (st0.boundary r₀).toList := by
        refine ⟨v, ufRoot_init v, ?_⟩
        dsimp only [st0, sup₀]
        rw [hsup_init] at hbnd
        change v ∈ (if G.isBoundaryVertex (initSupport ε₀) v = true
          then BList.chunk [v] else BList.empty).toList
        simp [hbnd]
      obtain ⟨r', hr'_root, hvr'⟩ := (hbnd1 v).mpr hv0
      have hr'_rel : p1.rel r' v = true := hcore1.boundary_sub r' hr'_root v hvr'
      have hrr' : r' = r := by
        rw [← hr_root, ← hr'_root, ufRoot_eq_iff_rel hcore1.rep]
        exact p1.trans hr'_rel (p1.symm hrel)
      rwa [← hrr']
  refine ⟨p1, ?_, hH_eq⟩
  have hcore_fin : G.CoreInv σ p1 { st1 with oddRoots := (Finset.univ.filter fun r : Fin n ↦
      ufRoot st1.uf r = r ∧ st1.parity r = true ∧ (st1.boundary r).toList ≠ []).toList } :=
    ⟨hcore1.rep, hcore1.size_eq, hcore1.parity_eq, hcore1.boundary_nonroot, hcore1.boundary_nodup,
      hcore1.boundary_sub, hcore1.uf_pot, hcore1.append_eq, hcore1.merges_eq⟩
  have hval_fin : G.ValidSupport st1.sup := by
    rw [hsup_init]; exact G.validSupport_initSupport ε₀
  refine ⟨hcore_fin, hval_fin, ?_, hpart_eq, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; change st1.sup e = .grown; rw [hsup_init, initSupport_eq_grown_iff]; exact he
  · intro r hr v hrel hbnd; exact (hbnd_exact r hr v).mpr ⟨hrel, hbnd⟩
  · intro r hr v hv
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact ((hbnd_exact r hr.1 v).mp hv).2
  · exact Finset.nodup_toList _
  · intro r
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hr, hpar, hne⟩
      refine ⟨hr, hpar, ?_⟩
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
      exact ⟨v, (hbnd_exact r hr v).mp hv⟩
    · rintro ⟨hr, hpar, ⟨v, hrel, hbnd⟩⟩
      refine ⟨hr, hpar, ?_⟩
      exact List.ne_nil_of_mem ((hbnd_exact r hr v).mpr ⟨hrel, hbnd⟩)
  · change st1.fusionEdgesProcessed + (Finset.univ.filter fun e : E ↦ st1.sup e ≠ .grown).card = _
    rw [hfus1, hsup_init]
    simp only [st0, zero_add]
    congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, initSupport_eq_grown_iff]
  · change st1.ufOps = 4 * ε₀.card + 4 * st1.fusionEdgesProcessed + st1.rootUpdates
    rw [hops1, hfus1, hru1]
    simp [st0, Finset.length_toList]
  · change st1.rootUpdates ≤ ∑ v : Fin n, st1.growCount v
    rw [hru1]; simp [st0]
  · intro v; change st1.growCount v ≤ 2; rw [hgrow1]; simp [st0]
  · intro v hv; change 1 ≤ st1.growCount v at hv; rw [hgrow1] at hv; simp [st0] at hv
  · intro v hv; change 2 ≤ st1.growCount v at hv; rw [hgrow1] at hv; simp [st0] at hv
  · intro v; change st1.pruneCount v ≤ _; rw [hprune1]; simp [st0]

/-! ### Step (iv)+(vi) Root Deduplication and Step (v) Boundary Pruning -/

/-- Helper for Step (iv)+(vi): update each root `u ∈ ls` via `ufFind`, deduplicating via a
boolean `seen` table (`main.tex:627-632`) and keeping only odd roots (`main.tex:713-720`). -/
def ufDedupeOddRoots (st : UFDecoderState n E) (ls : List (Fin n)) : UFDecoderState n E :=
  let res := ls.foldl (fun (acc : UFDecoderState n E × (Fin n → Bool) × List (Fin n)) u =>
    let (cur, seen, out) := acc
    let f := ufFind cur.uf u
    let cur' : UFDecoderState n E :=
      { cur with
        uf := f.state
        ufSteps := cur.ufSteps + f.steps
        ufOps := cur.ufOps + 1
        rootUpdates := cur.rootUpdates + 1 }
    if seen f.root = false && cur'.parity f.root = true then
      (cur', Function.update seen f.root true, f.root :: out)
    else
      (cur', seen, out)) (st, fun _ => false, [])
  { res.1 with oddRoots := res.2.2 }

/-- Helper for Step (v): for each deduplicated odd root `r ∈ rs`, flatten and prune non-boundary
vertices from `boundary[r]`, replacing it with a flat `BList.chunk` and keeping `r` iff its
pruned boundary is nonempty. -/
noncomputable def ufPruneOddRoots [Fintype E] (G : GraphCSSCode (Fin n) E F)
    (st : UFDecoderState n E) (rs : List (Fin n)) : UFDecoderState n E :=
  let res := rs.foldl (fun (acc : UFDecoderState n E × List (Fin n)) r =>
    let (cur, out) := acc
    let b := cur.boundary r
    let xs := b.toList
    let xs' := xs.filter (G.isBoundaryVertex cur.sup)
    let cur' : UFDecoderState n E :=
      { cur with
        boundary := Function.update cur.boundary r (BList.chunk xs')
        appendScans := cur.appendScans + b.numAppends
        pruneCount := fun v => if v ∈ xs then cur.pruneCount v + 1 else cur.pruneCount v }
    (cur', if xs'.isEmpty then out else r :: out)) (st, [])
  { res.1 with oddRoots := res.2 }

/-- Specification of Step (iv)+(vi) root updating and deduplication (`ufDedupeOddRoots`). -/
theorem ufDedupeOddRoots_spec [Fintype E] [DecidableEq E]
    {G : GraphCSSCode (Fin n) E F} {σ : Finset (Fin n)} {p : Partition n}
    {st : UFDecoderState n E} (hcore : G.CoreInv σ p st) (ls : List (Fin n)) :
    let st' := ufDedupeOddRoots st ls
    G.CoreInv σ p st' ∧
    st'.sup = st.sup ∧
    st'.boundary = st.boundary ∧
    st'.parity = st.parity ∧
    st'.ufOps = st.ufOps + ls.length ∧
    st'.rootUpdates = st.rootUpdates + ls.length ∧
    st'.growCount = st.growCount ∧
    st'.pruneCount = st.pruneCount ∧
    st'.fusionEdgesProcessed = st.fusionEdgesProcessed ∧
    (∀ i : Fin n, ufRoot st'.uf i = ufRoot st.uf i) ∧
    st'.oddRoots.Nodup ∧
    (∀ r : Fin n, r ∈ st'.oddRoots ↔
      (∃ u ∈ ls, ufRoot st.uf u = r) ∧ st.parity r = true) := by
  suffices hgen : ∀ (st₀ : UFDecoderState n E) (seen₀ : Fin n → Bool) (out₀ : List (Fin n)),
      G.CoreInv σ p st₀ →
      out₀.Nodup →
      (∀ r : Fin n, seen₀ r = true ↔ r ∈ out₀) →
      (∀ r ∈ out₀, ufRoot st₀.uf r = r ∧ st₀.parity r = true) →
      let res := ls.foldl (fun (acc : UFDecoderState n E × (Fin n → Bool) × List (Fin n)) u =>
        let (cur, seen, out) := acc
        let f := ufFind cur.uf u
        let cur' : UFDecoderState n E :=
          { cur with
            uf := f.state
            ufSteps := cur.ufSteps + f.steps
            ufOps := cur.ufOps + 1
            rootUpdates := cur.rootUpdates + 1 }
        if seen f.root = false && cur'.parity f.root = true then
          (cur', Function.update seen f.root true, f.root :: out)
        else
          (cur', seen, out)) (st₀, seen₀, out₀)
      G.CoreInv σ p res.1 ∧
      res.1.sup = st₀.sup ∧
      res.1.boundary = st₀.boundary ∧
      res.1.parity = st₀.parity ∧
      res.1.ufOps = st₀.ufOps + ls.length ∧
      res.1.rootUpdates = st₀.rootUpdates + ls.length ∧
      res.1.growCount = st₀.growCount ∧
      res.1.pruneCount = st₀.pruneCount ∧
      res.1.fusionEdgesProcessed = st₀.fusionEdgesProcessed ∧
      (∀ i : Fin n, ufRoot res.1.uf i = ufRoot st₀.uf i) ∧
      res.2.2.Nodup ∧
      (∀ r : Fin n, r ∈ res.2.2 ↔
        r ∈ out₀ ∨ ((∃ u ∈ ls, ufRoot st₀.uf u = r) ∧ st₀.parity r = true)) by
    have h0 := hgen st (fun _ => false) [] hcore List.nodup_nil
      (fun _ => by simp) (fun _ h => by simp at h)
    dsimp only [ufDedupeOddRoots]
    obtain ⟨hc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h0
    refine ⟨⟨hc.rep, hc.size_eq, hc.parity_eq, hc.boundary_nonroot, hc.boundary_nodup,
        hc.boundary_sub, hc.uf_pot, hc.append_eq, hc.merges_eq⟩,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun r => by simpa using h11 r⟩
  induction ls with
  | nil =>
    intro st₀ seen₀ out₀ hc hnd _ _
    exact ⟨hc, rfl, rfl, rfl, by simp, by simp, rfl, rfl, rfl, fun _ => rfl, hnd,
      fun _ => by simp⟩
  | cons a ls ih =>
    intro st₀ seen₀ out₀ hc hnd hseen hout
    simp only [List.foldl_cons, List.length_cons]
    set f := ufFind st₀.uf a with hf_def
    obtain ⟨hr1, hroot_f, hroot_pres, hpot_f⟩ := hf_def ▸ ufFind_spec hc.rep a
    let st1 : UFDecoderState n E :=
      { st₀ with
        uf := f.state
        ufSteps := st₀.ufSteps + f.steps
        ufOps := st₀.ufOps + 1
        rootUpdates := st₀.rootUpdates + 1 }
    have hcore1 : G.CoreInv σ p st1 := by
      refine ⟨hr1, ?_, ?_, ?_, ?_, ?_, ?_, hc.append_eq, hc.merges_eq⟩
      · intro r hr; exact hc.size_eq r (by rwa [hroot_pres] at hr)
      · intro r hr; exact hc.parity_eq r (by rwa [hroot_pres] at hr)
      · intro r hnr; exact hc.boundary_nonroot r (by rwa [hroot_pres] at hnr)
      · intro r hr; exact hc.boundary_nodup r (by rwa [hroot_pres] at hr)
      · intro r hr; exact hc.boundary_sub r (by rwa [hroot_pres] at hr)
      · have hpot0 := hc.uf_pot
        have hmul : (st₀.ufOps + 1) * (5 * Nat.inverseAckermann n + 2) =
            st₀.ufOps * (5 * Nat.inverseAckermann n + 2) + (5 * Nat.inverseAckermann n + 2) := by
          ring
        change st₀.ufSteps + f.steps + UnionFind.tarjanPotential n p f.state ≤ _
        rw [hmul]
        omega
    by_cases hcond : seen₀ f.root = false ∧ st₀.parity f.root = true
    · have hcond_b : (seen₀ f.root = false && st₀.parity f.root = true) = true := by
        simp [hcond.1, hcond.2]
      simp only [hcond_b, ↓reduceIte]
      have hnot_mem : f.root ∉ out₀ := fun hm => by
        have := (hseen f.root).mpr hm
        rw [hcond.1] at this
        cases this
      have hnd1 : (f.root :: out₀).Nodup := List.nodup_cons.mpr ⟨hnot_mem, hnd⟩
      have hseen1 : ∀ r : Fin n,
          Function.update seen₀ f.root true r = true ↔ r ∈ f.root :: out₀ := by
        intro r
        by_cases heq : r = f.root
        · subst heq; simp
        · simp [hseen r, heq]
      have hout1 : ∀ r ∈ f.root :: out₀, ufRoot st1.uf r = r ∧ st1.parity r = true := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | htail
        · exact ⟨by rw [hroot_pres, hroot_f, ufRoot_idempotent], hcond.2⟩
        · exact ⟨by rw [hroot_pres]; exact (hout r htail).1, (hout r htail).2⟩
      obtain ⟨hc', hsup', hbnd', hpar', hops', hru', hgr', hpr', hfus', hrt', hnd', hmem'⟩ :=
        ih st1 (Function.update seen₀ f.root true) (f.root :: out₀) hcore1 hnd1 hseen1 hout1
      refine ⟨hc', hsup', hbnd', hpar', by dsimp only [st1] at hops'; omega,
        by dsimp only [st1] at hru'; omega, hgr', hpr', hfus',
        fun i => (hrt' i).trans (hroot_pres i), hnd', fun r => ?_⟩
      rw [hmem' r]
      simp only [List.mem_cons, st1, hroot_pres]
      constructor
      · rintro ((rfl | ho) | ⟨⟨u, hu, rfl⟩, hp⟩)
        · exact Or.inr ⟨⟨a, Or.inl rfl, hroot_f.symm⟩, hcond.2⟩
        · exact Or.inl ho
        · exact Or.inr ⟨⟨u, Or.inr hu, rfl⟩, hp⟩
      · rintro (ho | ⟨⟨u, rfl | hu, rfl⟩, hp⟩)
        · exact Or.inl (Or.inr ho)
        · exact Or.inl (Or.inl hroot_f.symm)
        · exact Or.inr ⟨⟨u, hu, rfl⟩, hp⟩
    · have hcond_b : (seen₀ f.root = false && st₀.parity f.root = true) = false := by
        cases hs : seen₀ f.root <;> cases hp : st₀.parity f.root <;>
          simp [hs, hp] at hcond ⊢
      simp only [hcond_b, Bool.false_eq_true, ↓reduceIte]
      have hout1 : ∀ r ∈ out₀, ufRoot st1.uf r = r ∧ st1.parity r = true := fun r hr =>
        ⟨by rw [hroot_pres]; exact (hout r hr).1, (hout r hr).2⟩
      obtain ⟨hc', hsup', hbnd', hpar', hops', hru', hgr', hpr', hfus', hrt', hnd', hmem'⟩ :=
        ih st1 seen₀ out₀ hcore1 hnd hseen hout1
      refine ⟨hc', hsup', hbnd', hpar', by dsimp only [st1] at hops'; omega,
        by dsimp only [st1] at hru'; omega, hgr', hpr', hfus',
        fun i => (hrt' i).trans (hroot_pres i), hnd', fun r => ?_⟩
      rw [hmem' r]
      simp only [List.mem_cons, st1, hroot_pres]
      constructor
      · rintro (ho | ⟨⟨u, hu, rfl⟩, hp⟩)
        · exact Or.inl ho
        · exact Or.inr ⟨⟨u, Or.inr hu, rfl⟩, hp⟩
      · rintro (ho | ⟨⟨u, rfl | hu, rfl⟩, hp⟩)
        · exact Or.inl ho
        · by_cases hsf : seen₀ f.root = false
          · exact False.elim (hcond ⟨hsf, hroot_f ▸ hp⟩)
          · have hst : seen₀ f.root = true := Bool.eq_true_of_not_eq_false hsf
            exact Or.inl (hroot_f ▸ (hseen f.root).mp hst)
        · exact Or.inr ⟨⟨u, hu, rfl⟩, hp⟩

/-- Specification of Step (v) boundary-list pruning (`ufPruneOddRoots`). -/
theorem ufPruneOddRoots_spec [Fintype E] [DecidableEq E]
    {G : GraphCSSCode (Fin n) E F} {σ : Finset (Fin n)} {p : Partition n}
    {st : UFDecoderState n E} (hcore : G.CoreInv σ p st)
    (rs : List (Fin n)) (hrs_nd : rs.Nodup) (hrs_root : ∀ r ∈ rs, ufRoot st.uf r = r) :
    let st' := G.ufPruneOddRoots st rs
    G.CoreInv σ p st' ∧
    st'.uf = st.uf ∧
    st'.sup = st.sup ∧
    st'.parity = st.parity ∧
    st'.ufOps = st.ufOps ∧
    st'.growCount = st.growCount ∧
    st'.fusionEdgesProcessed = st.fusionEdgesProcessed ∧
    st'.rootUpdates = st.rootUpdates ∧
    (∀ r : Fin n, (st'.boundary r).toList =
      if r ∈ rs then (st.boundary r).toList.filter (G.isBoundaryVertex st.sup)
      else (st.boundary r).toList) ∧
    (∀ v : Fin n, st'.pruneCount v = st.pruneCount v +
      if ∃ r ∈ rs, v ∈ (st.boundary r).toList then 1 else 0) ∧
    st'.oddRoots.Nodup ∧
    (∀ r : Fin n, r ∈ st'.oddRoots ↔
      r ∈ rs ∧ ((st.boundary r).toList.filter (G.isBoundaryVertex st.sup)) ≠ []) := by
  suffices hgen : ∀ (st₀ : UFDecoderState n E) (out₀ : List (Fin n)),
      G.CoreInv σ p st₀ →
      out₀.Nodup →
      (∀ r ∈ out₀, r ∉ rs) →
      (∀ r ∈ rs, ufRoot st₀.uf r = r) →
      let res := rs.foldl (fun (acc : UFDecoderState n E × List (Fin n)) r =>
        let (cur, out) := acc
        let b := cur.boundary r
        let xs := b.toList
        let xs' := xs.filter (G.isBoundaryVertex cur.sup)
        let cur' : UFDecoderState n E :=
          { cur with
            boundary := Function.update cur.boundary r (BList.chunk xs')
            appendScans := cur.appendScans + b.numAppends
            pruneCount := fun v => if v ∈ xs then cur.pruneCount v + 1 else cur.pruneCount v }
        (cur', if xs'.isEmpty then out else r :: out)) (st₀, out₀)
      G.CoreInv σ p res.1 ∧
      res.1.uf = st₀.uf ∧
      res.1.sup = st₀.sup ∧
      res.1.parity = st₀.parity ∧
      res.1.ufOps = st₀.ufOps ∧
      res.1.growCount = st₀.growCount ∧
      res.1.fusionEdgesProcessed = st₀.fusionEdgesProcessed ∧
      res.1.rootUpdates = st₀.rootUpdates ∧
      (∀ r : Fin n, (res.1.boundary r).toList =
        if r ∈ rs then (st₀.boundary r).toList.filter (G.isBoundaryVertex st₀.sup)
        else (st₀.boundary r).toList) ∧
      (∀ v : Fin n, res.1.pruneCount v = st₀.pruneCount v +
        if ∃ r ∈ rs, v ∈ (st₀.boundary r).toList then 1 else 0) ∧
      res.2.Nodup ∧
      (∀ r : Fin n, r ∈ res.2 ↔
        r ∈ out₀ ∨ (r ∈ rs ∧ ((st₀.boundary r).toList.filter (G.isBoundaryVertex st₀.sup)) ≠ [])) by
    have h0 := hgen st [] hcore List.nodup_nil (fun _ h => by simp at h) hrs_root
    dsimp only [ufPruneOddRoots]
    obtain ⟨hc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h0
    refine ⟨⟨hc.rep, hc.size_eq, hc.parity_eq, hc.boundary_nonroot, hc.boundary_nodup,
        hc.boundary_sub, hc.uf_pot, hc.append_eq, hc.merges_eq⟩,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun r => by simpa using h11 r⟩
  induction rs with
  | nil =>
    intro st₀ out₀ hc hnd _ _
    exact ⟨hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => by simp, fun _ => by simp, hnd,
      fun _ => by simp⟩
  | cons a rs ih =>
    intro st₀ out₀ hc hnd hout_disj hroots
    rw [List.nodup_cons] at hrs_nd
    simp only [List.foldl_cons]
    let b := st₀.boundary a
    let xs := b.toList
    let xs' := xs.filter (G.isBoundaryVertex st₀.sup)
    let st1 : UFDecoderState n E :=
      { st₀ with
        boundary := Function.update st₀.boundary a (BList.chunk xs')
        appendScans := st₀.appendScans + b.numAppends
        pruneCount := fun v => if v ∈ xs then st₀.pruneCount v + 1 else st₀.pruneCount v }
    let out1 := if xs'.isEmpty then out₀ else a :: out₀
    have hsum_app1 :
        st1.appendScans + ∑ r : Fin n, (st1.boundary r).numAppends = st1.numMerges := by
      have hsplit : ∀ f : Fin n → ℕ, ∑ r : Fin n, f r =
          f a + ∑ r ∈ Finset.univ.erase a, f r := fun f =>
        (Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)).symm
      have hrest : ∑ r ∈ Finset.univ.erase a, (st1.boundary r).numAppends =
          ∑ r ∈ Finset.univ.erase a, (st₀.boundary r).numAppends :=
        Finset.sum_congr rfl fun r hr => by
          simp [st1, Function.update_of_ne (Finset.mem_erase.mp hr).1]
      have ha0 := hc.append_eq
      rw [hsplit] at ha0
      change st₀.appendScans + b.numAppends + ∑ r : Fin n, (st1.boundary r).numAppends =
        st₀.numMerges
      rw [hsplit, hrest]
      simp only [st1, b, Function.update_self, BList.numAppends_chunk, zero_add]
      omega
    have hcore1 : G.CoreInv σ p st1 := by
      refine ⟨hc.rep, hc.size_eq, hc.parity_eq, ?_, ?_, ?_, hc.uf_pot, hsum_app1, hc.merges_eq⟩
      · intro r hnr
        have hne : r ≠ a := fun h => hnr (h ▸ hroots a List.mem_cons_self)
        rw [show st1.boundary r = st₀.boundary r from Function.update_of_ne hne _ _]
        exact hc.boundary_nonroot r hnr
      · intro r hr
        by_cases heq : r = a
        · subst heq; simp only [st1, Function.update_self, BList.toList_chunk]
          exact (hc.boundary_nodup r hr).filter _
        · rw [show st1.boundary r = st₀.boundary r from Function.update_of_ne heq _ _]
          exact hc.boundary_nodup r hr
      · intro r hr w hw
        by_cases heq : r = a
        · subst heq; simp only [st1, Function.update_self, BList.toList_chunk, xs',
            List.mem_filter] at hw
          exact hc.boundary_sub r hr w hw.1
        · rw [show st1.boundary r = st₀.boundary r from Function.update_of_ne heq _ _] at hw
          exact hc.boundary_sub r hr w hw
    have hnd1 : out1.Nodup := by
      dsimp only [out1]
      split_ifs
      · exact hnd
      · exact List.nodup_cons.mpr ⟨fun hm => hout_disj a hm List.mem_cons_self, hnd⟩
    have hout_disj1 : ∀ r ∈ out1, r ∉ rs := by
      intro r hr hmem
      dsimp only [out1] at hr
      split_ifs at hr
      · exact hout_disj r hr (List.mem_cons_of_mem a hmem)
      · rcases List.mem_cons.mp hr with rfl | htail
        · exact hrs_nd.1 hmem
        · exact hout_disj r htail (List.mem_cons_of_mem a hmem)
    obtain ⟨hc', huf', hsup', hpar', hops', hgr', hfus', hru', hbl', hpr', hnd', hmem'⟩ :=
      ih hrs_nd.2 (fun r hr => hrs_root r (List.mem_cons_of_mem a hr)) st1 out1 hcore1 hnd1
        hout_disj1 (fun r hr => hroots r (List.mem_cons_of_mem a hr))
    refine ⟨hc', huf', hsup', hpar', hops', hgr', hfus', hru', ?_, ?_, hnd', ?_⟩
    · intro r
      rw [hbl' r]
      by_cases hmem : r ∈ rs
      · have hne : r ≠ a := fun h => hrs_nd.1 (h ▸ hmem)
        simp [hmem, st1, Function.update_of_ne hne]
      · by_cases heq : r = a
        · subst heq; simp [hmem, st1, xs', xs, b]
        · simp [hmem, heq, st1]
    · intro v
      rw [hpr' v]
      have hdisj_a : ∀ r ∈ rs, v ∈ (st₀.boundary a).toList → v ∉ (st₀.boundary r).toList := by
        intro r hr hva hvr
        have ha_root := hroots a List.mem_cons_self
        have hr_root := hroots r (List.mem_cons_of_mem a hr)
        have h1 := hc.boundary_sub a ha_root v hva
        have h2 := hc.boundary_sub r hr_root v hvr
        have heq : a = r := by
          rw [← ha_root, ← hr_root, ufRoot_eq_iff_rel hc.rep]
          exact p.trans h1 (p.symm h2)
        exact hrs_nd.1 (heq ▸ hr)
      have hbl_rs : ∀ r ∈ rs, (st1.boundary r).toList = (st₀.boundary r).toList := fun r hr => by
        have hne : r ≠ a := fun h => hrs_nd.1 (h ▸ hr)
        simp [st1, Function.update_of_ne hne]
      have hex_rs : (∃ r ∈ rs, v ∈ (st1.boundary r).toList) ↔
          ∃ r ∈ rs, v ∈ (st₀.boundary r).toList :=
        exists_congr fun r => and_congr_right fun hr => by rw [hbl_rs r hr]
      simp only [hex_rs]
      dsimp only [st1]
      by_cases hva : v ∈ xs
      · have hno : ¬ ∃ r ∈ rs, v ∈ (st₀.boundary r).toList := fun ⟨r, hr, hvr⟩ =>
          hdisj_a r hr hva hvr
        have hyes : ∃ r ∈ a :: rs, v ∈ (st₀.boundary r).toList := ⟨a, List.mem_cons_self, hva⟩
        simp only [hva, hno, hyes, ↓reduceIte, add_zero]
      · have hiff : (∃ r ∈ a :: rs, v ∈ (st₀.boundary r).toList) ↔
            ∃ r ∈ rs, v ∈ (st₀.boundary r).toList := by
          constructor
          · rintro ⟨r, hr_cons, hvr⟩
            rcases List.mem_cons.mp hr_cons with rfl | hr
            · exact False.elim (hva hvr)
            · exact ⟨r, hr, hvr⟩
          · rintro ⟨r, hr, hvr⟩
            exact ⟨r, List.mem_cons_of_mem a hr, hvr⟩
        simp only [hva, hiff, ↓reduceIte]
    · intro r
      rw [hmem' r]
      have hbl_rs : ∀ r' ∈ rs, (st1.boundary r').toList = (st₀.boundary r').toList :=
        fun r' hr' => by
          have hne : r' ≠ a := fun h => hrs_nd.1 (h ▸ hr')
          simp [st1, Function.update_of_ne hne]
      have hmem_out1 : r ∈ out1 ↔ r ∈ out₀ ∨ (r = a ∧ xs' ≠ []) := by
        dsimp only [out1]
        cases hxs' : xs' with
        | nil => simp
        | cons _ _ => simp [List.isEmpty, or_comm]
      rw [hmem_out1]
      constructor
      · rintro ((ho | ⟨rfl, hne⟩) | ⟨hr, hne⟩)
        · exact Or.inl ho
        · exact Or.inr ⟨List.mem_cons_self, hne⟩
        · rw [hbl_rs r hr] at hne
          exact Or.inr ⟨List.mem_cons_of_mem a hr, hne⟩
      · rintro (ho | ⟨hr_cons, hne⟩)
        · exact Or.inl (Or.inl ho)
        · rcases List.mem_cons.mp hr_cons with rfl | hr
          · exact Or.inl (Or.inr ⟨rfl, hne⟩)
          · rw [← hbl_rs r hr] at hne
            exact Or.inr ⟨hr, hne⟩

end GraphCSSCode

end Papers.arxiv_1709_06218
