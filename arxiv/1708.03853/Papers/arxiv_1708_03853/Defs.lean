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

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Problems.Clique
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import PaperLib.Combinatorics.StructuralDecomposition.Split

import CslibFrontier.Computability.Complexity.Problems.Graph.VertexColors
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import Mathlib.Data.Finset.Card

/-!
# Core Definitions for Happy Coloring Problems

Defines happy vertices, happy edges, clique modulators, the `MaxHappyVertices` (`MHV`) and
`MaxHappyEdges` (`MHE`) decision problems, their graph-class restrictions (bipartite graphs,
split graphs, and cographs), polynomial-time encoding primitives, and `NP` membership.

## Main definitions

* `Papers.arxiv_1708_03853.IsHappyVertex`, `Papers.arxiv_1708_03853.IsHappyEdge`:
  happy vertices and happy edges of a colored `SimpleGraph`.
* `Papers.arxiv_1708_03853.happyVertexCount`, `Papers.arxiv_1708_03853.happyEdgeCount`:
  counts of happy vertices and happy edges on finite simple graphs.
* `Papers.arxiv_1708_03853.IsCliqueModulator`, `Papers.arxiv_1708_03853.cliqueModulatorNum`:
  clique modulators (`G \ X` is a clique) and distance to clique.
* `Papers.arxiv_1708_03853.HappyColoringInstance`,
  `Papers.arxiv_1708_03853.encHappyColoringInstance`:
  encoded instances `(G, ℓ, p, k)` of happy coloring problems.
* `Papers.arxiv_1708_03853.MaxHappyVertices`, `Papers.arxiv_1708_03853.MaxHappyEdges`:
  the decision problems `MHV` and `MHE` and their restrictions to bipartite graphs, split graphs,
  and cographs.

## Main results

* `Papers.arxiv_1708_03853.cliqueModulatorNum_le_iff`:
  `cliqueModulatorNum G ≤ k` iff `G.induced` has a clique modulator of size at most `k`.
* `Papers.arxiv_1708_03853.maxHappyVertices_mem_NP`,
  `Papers.arxiv_1708_03853.maxHappyEdges_mem_NP`:
  both `MHV` and `MHE` lie in `NP`.

## References

* Neeldhara Misra, I. Vinod Reddy, *The Parameterized Complexity of Happy Colorings*,
  arXiv:1708.03853 (2017).
-/

public section

namespace Papers.arxiv_1708_03853

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Graph-theoretic happy coloring definitions -/

section SimpleGraphDefs

variable {V : Type*} {α : Type*}

/-- A vertex `v` of `G` is *happy* with respect to coloring `c` if every neighbor of `v` has the
same color as `v`. -/
@[expose]
def IsHappyVertex (G : SimpleGraph V) (c : V → α) (v : V) : Prop :=
  ∀ u : V, G.Adj v u → c u = c v

theorem isHappyVertex_iff {G : SimpleGraph V} {c : V → α} {v : V} :
    IsHappyVertex G c v ↔ ∀ u : V, G.Adj v u → c u = c v :=
  Iff.rfl

/-- An undirected edge `e` of `G` is *happy* with respect to coloring `c` if `e ∈ G.edgeSet` and
both endpoints of `e` receive the same color. -/
@[expose]
def IsHappyEdge (G : SimpleGraph V) (c : V → α) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ Sym2.lift ⟨fun u v => c u = c v, fun _ _ => propext eq_comm⟩ e

theorem isHappyEdge_mk_iff {G : SimpleGraph V} {c : V → α} {u v : V} :
    IsHappyEdge G c s(u, v) ↔ G.Adj u v ∧ c u = c v := by
  simp [IsHappyEdge]

/-- Decidability of `IsHappyVertex` on finite graphs with decidable adjacency and color equality. -/
instance instDecidablePredIsHappyVertex [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq α] (c : V → α) : DecidablePred (IsHappyVertex G c) :=
  fun _ => Fintype.decidableForallFintype

/-- Decidability of `IsHappyEdge` on graphs with decidable adjacency and color equality. -/
instance instDecidablePredIsHappyEdge (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq α] (c : V → α) : DecidablePred (IsHappyEdge G c) :=
  fun e => Quot.recOnSubsingleton e fun p =>
    decidable_of_iff (G.Adj p.1 p.2 ∧ c p.1 = c p.2) isHappyEdge_mk_iff.symm

/-- The finset of happy vertices of a finite graph `G` under coloring `c`. -/
noncomputable def happyVertices [Fintype V] (G : SimpleGraph V) (c : V → α) : Finset V := by
  classical exact Finset.univ.filter (IsHappyVertex G c)

/-- The number of happy vertices of a finite graph `G` under coloring `c`. -/
noncomputable def happyVertexCount [Fintype V] (G : SimpleGraph V) (c : V → α) : ℕ :=
  (happyVertices G c).card

/-- The finset of happy edges of a finite graph `G` under coloring `c`. -/
noncomputable def happyEdges [Fintype V] (G : SimpleGraph V) (c : V → α) : Finset (Sym2 V) := by
  classical exact G.edgeFinset.filter (IsHappyEdge G c)

/-- The number of happy edges of a finite graph `G` under coloring `c`. -/
noncomputable def happyEdgeCount [Fintype V] (G : SimpleGraph V) (c : V → α) : ℕ :=
  (happyEdges G c).card

theorem card_happyVertices [Fintype V] (G : SimpleGraph V) (c : V → α) :
    (happyVertices G c).card = happyVertexCount G c := by
  rfl

theorem card_happyEdges [Fintype V] (G : SimpleGraph V) (c : V → α) :
    (happyEdges G c).card = happyEdgeCount G c := by
  rfl

@[simp]
theorem mem_happyVertices [Fintype V] {G : SimpleGraph V} {c : V → α} {v : V} :
    v ∈ happyVertices G c ↔ IsHappyVertex G c v := by
  classical simp [happyVertices]

@[simp]
theorem mem_happyEdges [Fintype V] {G : SimpleGraph V} {c : V → α} {e : Sym2 V} :
    e ∈ happyEdges G c ↔ IsHappyEdge G c e := by
  classical
  simp only [happyEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem happyVertexCount_le_card [Fintype V] (G : SimpleGraph V) (c : V → α) :
    happyVertexCount G c ≤ Fintype.card V := by
  classical
  exact (Finset.card_le_univ _).trans_eq rfl

theorem happyEdgeCount_le_card [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet] (c : V → α) :
    happyEdgeCount G c ≤ G.edgeFinset.card := by
  classical
  refine Finset.card_le_card fun e he => ?_
  rw [SimpleGraph.mem_edgeFinset]
  exact (mem_happyEdges.mp he).1

/-- Mapping colors through any function `f` never decreases happiness of vertices. -/
theorem isHappyVertex_comp {β : Type*} {G : SimpleGraph V} {c : V → α} (f : α → β) {v : V}
    (hv : IsHappyVertex G c v) : IsHappyVertex G (f ∘ c) v :=
  fun u hadj => congrArg f (hv u hadj)

/-- Mapping colors through any function `f` never decreases the happy vertex count. -/
theorem happyVertexCount_le_comp {β : Type*} [Fintype V] (G : SimpleGraph V) (c : V → α)
    (f : α → β) : happyVertexCount G c ≤ happyVertexCount G (f ∘ c) := by
  classical
  exact Finset.card_le_card fun v hv =>
    mem_happyVertices.mpr (isHappyVertex_comp f (mem_happyVertices.mp hv))

/-- Mapping colors through any function `f` never decreases happiness of edges. -/
theorem isHappyEdge_comp {β : Type*} {G : SimpleGraph V} {c : V → α} (f : α → β) {e : Sym2 V}
    (he : IsHappyEdge G c e) : IsHappyEdge G (f ∘ c) e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [isHappyEdge_mk_iff] at he ⊢
    exact ⟨he.1, congrArg f he.2⟩

/-- Mapping colors through any function `f` never decreases the happy edge count. -/
theorem happyEdgeCount_le_comp {β : Type*} [Fintype V] (G : SimpleGraph V) (c : V → α)
    (f : α → β) : happyEdgeCount G c ≤ happyEdgeCount G (f ∘ c) := by
  classical
  exact Finset.card_le_card fun e he =>
    mem_happyEdges.mpr (isHappyEdge_comp f (mem_happyEdges.mp he))

/-- A subset `X ⊆ V` is a *clique modulator* (deletion set to a clique) of `G` if `G \ X` is a
clique, i.e., `Xᶜ` is a clique in `G`. -/
@[expose]
def IsCliqueModulator (G : SimpleGraph V) (X : Set V) : Prop :=
  G.IsClique Xᶜ

theorem isCliqueModulator_iff_compl_cover {G : SimpleGraph V} {X : Set V} :
    IsCliqueModulator G X ↔ ∀ u v : V, Gᶜ.Adj u v → u ∈ X ∨ v ∈ X := by
  constructor
  · intro h u v huv
    by_contra hnot
    push Not at hnot
    have hadj : G.Adj u v := h hnot.1 hnot.2 huv.1
    exact huv.2 hadj
  · intro h u hu v hv hne
    by_contra hnot
    rcases h u v ⟨hne, hnot⟩ with huX | hvX
    · exact hu huX
    · exact hv hvX

end SimpleGraphDefs

/-! ### Clique modulator number on encoded graphs -/

/-- Distance to clique (minimum size of a clique modulator) of an encoded graph `G`, equal to the
vertex cover number of `G.compl`. -/
@[expose]
noncomputable def cliqueModulatorNum (G : Graph) : ℕ :=
  G.compl.vertexCoverNum

theorem cliqueModulatorNum_le_iff {G : Graph} {k : ℕ} :
    cliqueModulatorNum G ≤ k ↔
      ∃ X : Finset {v // v ∈ G.vertices}, X.card ≤ k ∧
        IsCliqueModulator G.induced (X : Set {v // v ∈ G.vertices}) := by
  rw [cliqueModulatorNum]
  constructor
  · intro h
    have hmem : (⟨G.compl, G.compl.vertexCoverNum⟩ : VertexCoverInstance) ∈ VertexCover :=
      G.compl.vertexCoverNum_mem_VertexCover
    obtain ⟨_, S, hSV, hScov, hScard⟩ := mem_VertexCover_iff_exists_card_le.mp hmem
    have hSV' : ∀ v ∈ S, v ∈ G.vertices := fun v hv => by
      simpa [Graph.compl] using hSV v hv
    let X : Finset {v // v ∈ G.vertices} := S.attach.map
      ⟨fun v => ⟨v.1, hSV' v.1 v.2⟩, fun _ _ hab => Subtype.ext (Subtype.mk.inj hab)⟩
    refine ⟨X, ?_, isCliqueModulator_iff_compl_cover.mpr fun u v huv => ?_⟩
    · simp only [X, Finset.card_map, Finset.card_attach]
      exact hScard.trans h
    · have hadj : G.compl.toSimpleGraph.Adj u.1 v.1 := by
        rw [Graph.compl_adj_iff u.2 v.2]
        exact ⟨fun heq => huv.1 (Subtype.ext heq), fun h => huv.2 (Graph.induced_adj.mpr h)⟩
      rcases hScov u.1 (by simpa [Graph.compl] using u.2)
          v.1 (by simpa [Graph.compl] using v.2) hadj with hu | hv
      · left
        simp only [X, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
          true_and, Subtype.exists]
        exact ⟨u.1, hu, Subtype.ext rfl⟩
      · right
        simp only [X, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
          true_and, Subtype.exists]
        exact ⟨v.1, hv, Subtype.ext rfl⟩
  · rintro ⟨X, hXcard, hXmod⟩
    let S : Finset ℕ := X.map ⟨Subtype.val, Subtype.val_injective⟩
    have hXle : X.card ≤ G.compl.vertices.toFinset.card := by
      have hcardV : Fintype.card {v // v ∈ G.vertices} = G.vertices.toFinset.card :=
        Graph.card_vertexSubtype G
      have h1 : X.card ≤ Fintype.card {v // v ∈ G.vertices} := Finset.card_le_univ X
      simpa [Graph.compl, hcardV] using h1
    have hmem : (⟨G.compl, X.card⟩ : VertexCoverInstance) ∈ VertexCover := by
      rw [mem_VertexCover_iff_exists_card_le]
      refine ⟨hXle, S, ?_, ?_, by simp [S]⟩
      · intro v hv
        simp only [S, Finset.mem_map, Function.Embedding.coeFn_mk] at hv
        obtain ⟨u, _, rfl⟩ := hv
        simpa [Graph.compl] using u.2
      · intro u hu v hv hadj
        have hu' : u ∈ G.vertices := by simpa [Graph.compl] using hu
        have hv' : v ∈ G.vertices := by simpa [Graph.compl] using hv
        rw [Graph.compl_adj_iff hu' hv'] at hadj
        have hcomp : G.inducedᶜ.Adj ⟨u, hu'⟩ ⟨v, hv'⟩ :=
          ⟨fun heq => hadj.1 (congrArg Subtype.val heq),
            fun h => hadj.2 (Graph.induced_adj.mp h)⟩
        rcases (isCliqueModulator_iff_compl_cover.mp hXmod) ⟨u, hu'⟩ ⟨v, hv'⟩ hcomp with h1 | h2
        · left
          exact Finset.mem_map.mpr ⟨⟨u, hu'⟩, h1, rfl⟩
        · right
          exact Finset.mem_map.mpr ⟨⟨v, hv'⟩, h2, rfl⟩
    exact (G.compl.vertexCoverNum_le_of_mem_VertexCover hmem).trans hXcard

/-! ### Encoded happy coloring instances and decision problems -/

/-- An instance `(G, ℓ, p, k)` of `MaxHappyVertices` or `MaxHappyEdges`:
a finite graph `graph`, palette size `numColors` (`ℓ`), partial precoloring `precolor` listed
parallel to `graph.vertices`, and target count `target` (`k`). -/
@[ext]
structure HappyColoringInstance where
  /-- The input graph `G`. -/
  graph : Graph
  /-- The number of available colors `ℓ`. -/
  numColors : ℕ
  /-- Partial precoloring parallel to `graph.vertices`: `some c` precolors the vertex with `c`,
  while `none` leaves it uncolored. -/
  precolor : List (Option ℕ)
  /-- The target number `k` of happy vertices or happy edges. -/
  target : ℕ
deriving DecidableEq, Repr

/-- Canonical binary encoding of `HappyColoringInstance`. -/
@[expose]
def encHappyColoringInstance : HappyColoringInstance ↪ List Bool where
  toFun x :=
    encPair encGraph (encPair encNat (encPair (encList (encOption encNat)) encNat))
      (x.graph, (x.numColors, (x.precolor, x.target)))
  inj' a b h := by
    let e := encPair encGraph (encPair encNat (encPair (encList (encOption encNat)) encNat))
    have h' := e.inj' h
    rcases a with ⟨g₁, l₁, p₁, k₁⟩
    rcases b with ⟨g₂, l₂, p₂, k₂⟩
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl, rfl, rfl⟩
    rfl

theorem encHappyColoringInstance_apply (x : HappyColoringInstance) :
    encHappyColoringInstance x =
      encPair encGraph (encPair encNat (encPair (encList (encOption encNat)) encNat))
        (x.graph, (x.numColors, (x.precolor, x.target))) :=
  rfl

theorem length_graph_le_encHappyColoringInstance (x : HappyColoringInstance) :
    (encGraph x.graph).length ≤ (encHappyColoringInstance x).length := by
  simp only [encHappyColoringInstance_apply, length_encPair]
  omega

theorem length_vertices_le_encHappyColoringInstance (x : HappyColoringInstance) :
    x.graph.vertices.length ≤ (encHappyColoringInstance x).length :=
  x.graph.length_vertices_le_encGraph.trans (length_graph_le_encHappyColoringInstance x)

/-- The precolor assigned to vertex `v` in `x`, read at its first occurrence in `x.graph.vertices`
(`none` if `v` is uncolored or absent). -/
@[expose]
def HappyColoringInstance.precolorAt (x : HappyColoringInstance) (v : ℕ) : Option ℕ :=
  x.precolor.getD (x.graph.vertices.idxOf v) none

theorem HappyColoringInstance.precolorAt_eq_getD (x : HappyColoringInstance) (v : ℕ) :
    x.precolorAt v = x.precolor.getD (x.graph.vertices.idxOf v) none :=
  rfl

/-- A total coloring `c : V(G) → Fin ℓ` extends the partial precoloring of `x`. -/
@[expose]
def HappyColoringInstance.ExtendsPrecoloring (x : HappyColoringInstance)
    (c : {v // v ∈ x.graph.vertices} → Fin x.numColors) : Prop :=
  ∀ v : {v // v ∈ x.graph.vertices}, ∀ col : ℕ, x.precolorAt v.1 = some col → (c v).1 = col

/-- The finset of distinct valid colors (`< x.numColors`) used by the precoloring of `x` on
vertices of `x.graph`. -/
def HappyColoringInstance.usedColorSet (x : HappyColoringInstance) : Finset ℕ :=
  (x.graph.distinctVertices.filterMap x.precolorAt).toFinset.filter (· < x.numColors)

/-- The number of distinct colors used by the precoloring of `x`. -/
def HappyColoringInstance.numUsedColors (x : HappyColoringInstance) : ℕ :=
  x.usedColorSet.card

theorem HappyColoringInstance.card_usedColorSet (x : HappyColoringInstance) :
    x.usedColorSet.card = x.numUsedColors := by
  rfl

theorem HappyColoringInstance.mem_usedColorSet {x : HappyColoringInstance} {c : ℕ} :
    c ∈ x.usedColorSet ↔
      c < x.numColors ∧ ∃ v ∈ x.graph.vertices, x.precolorAt v = some c := by
  simp only [usedColorSet, Finset.mem_filter, List.mem_toFinset, List.mem_filterMap,
    Graph.mem_distinctVertices]
  exact ⟨fun ⟨⟨v, hv, hpc⟩, hlt⟩ => ⟨hlt, v, hv, hpc⟩,
    fun ⟨hlt, v, hv, hpc⟩ => ⟨⟨v, hv, hpc⟩, hlt⟩⟩

theorem HappyColoringInstance.numUsedColors_le_numColors (x : HappyColoringInstance) :
    x.numUsedColors ≤ x.numColors := by
  have hsub : x.usedColorSet ⊆ Finset.range x.numColors := fun c hc =>
    Finset.mem_range.mpr (mem_usedColorSet.mp hc).1
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range x.numColors)

theorem HappyColoringInstance.numUsedColors_le_card_vertices (x : HappyColoringInstance) :
    x.numUsedColors ≤ x.graph.distinctVertices.length := by
  calc x.numUsedColors
      ≤ (x.graph.distinctVertices.filterMap x.precolorAt).toFinset.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ (x.graph.distinctVertices.filterMap x.precolorAt).length :=
        List.toFinset_card_le _
    _ ≤ x.graph.distinctVertices.length :=
        List.length_filterMap_le _ _

/-- **Max Happy Vertices (`MHV`)**: instances `(G, ℓ, p, k)` admitting a total coloring
`c : V(G) → Fin ℓ` extending `p` with at least `k` happy vertices. -/
@[expose]
def MaxHappyVertices : Set HappyColoringInstance :=
  {x | ∃ c : {v // v ∈ x.graph.vertices} → Fin x.numColors,
    x.ExtendsPrecoloring c ∧ x.target ≤ happyVertexCount x.graph.induced c}

/-- **Max Happy Edges (`MHE`)**: instances `(G, ℓ, p, k)` admitting a total coloring
`c : V(G) → Fin ℓ` extending `p` with at least `k` happy edges. -/
@[expose]
def MaxHappyEdges : Set HappyColoringInstance :=
  {x | ∃ c : {v // v ∈ x.graph.vertices} → Fin x.numColors,
    x.ExtendsPrecoloring c ∧ x.target ≤ happyEdgeCount x.graph.induced c}

/-- `MHV` restricted to bipartite graphs. -/
@[expose]
def MaxHappyVerticesBipartite : Set HappyColoringInstance :=
  {x | x.graph.induced.IsBipartite ∧ x ∈ MaxHappyVertices}

theorem mem_maxHappyVerticesBipartite_iff {x : HappyColoringInstance} :
    x ∈ MaxHappyVerticesBipartite ↔ x.graph.induced.IsBipartite ∧ x ∈ MaxHappyVertices :=
  Iff.rfl

/-- `MHE` restricted to bipartite graphs. -/
@[expose]
def MaxHappyEdgesBipartite : Set HappyColoringInstance :=
  {x | x.graph.induced.IsBipartite ∧ x ∈ MaxHappyEdges}

theorem mem_maxHappyEdgesBipartite_iff {x : HappyColoringInstance} :
    x ∈ MaxHappyEdgesBipartite ↔ x.graph.induced.IsBipartite ∧ x ∈ MaxHappyEdges :=
  Iff.rfl

/-- `MHV` restricted to split graphs. -/
@[expose]
def MaxHappyVerticesSplit : Set HappyColoringInstance :=
  {x | x.graph.induced.IsSplit ∧ x ∈ MaxHappyVertices}

theorem mem_maxHappyVerticesSplit_iff {x : HappyColoringInstance} :
    x ∈ MaxHappyVerticesSplit ↔ x.graph.induced.IsSplit ∧ x ∈ MaxHappyVertices :=
  Iff.rfl

/-- `MHE` restricted to split graphs. -/
@[expose]
def MaxHappyEdgesSplit : Set HappyColoringInstance :=
  {x | x.graph.induced.IsSplit ∧ x ∈ MaxHappyEdges}

theorem mem_maxHappyEdgesSplit_iff {x : HappyColoringInstance} :
    x ∈ MaxHappyEdgesSplit ↔ x.graph.induced.IsSplit ∧ x ∈ MaxHappyEdges :=
  Iff.rfl

/-- `MHV` restricted to cographs (`P₄`-free graphs). -/
@[expose]
def MaxHappyVerticesCograph : Set HappyColoringInstance :=
  {x | x.graph.induced.IsCograph ∧ x ∈ MaxHappyVertices}

theorem mem_maxHappyVerticesCograph_iff {x : HappyColoringInstance} :
    x ∈ MaxHappyVerticesCograph ↔ x.graph.induced.IsCograph ∧ x ∈ MaxHappyVertices :=
  Iff.rfl

/-! ### Polynomial-time encoding primitives for `HappyColoringInstance` -/

section PolyTimePrimitives

private abbrev RawHappyTuple : Type :=
  Graph × (ℕ × (List (Option ℕ) × ℕ))

private abbrev encRawHappyTuple : RawHappyTuple ↪ List Bool :=
  encPair encGraph (encPair encNat (encPair (encList (encOption encNat)) encNat))

private def toRaw (x : HappyColoringInstance) : RawHappyTuple :=
  (x.graph, (x.numColors, (x.precolor, x.target)))

private def ofRaw (t : RawHappyTuple) : HappyColoringInstance :=
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩

private theorem computableInPolyTime_toRaw :
    ComputableInPolyTime toRaw encHappyColoringInstance encRawHappyTuple :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_ofRaw :
    ComputableInPolyTime ofRaw encRawHappyTuple encHappyColoringInstance :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_graph :
    ComputableInPolyTime HappyColoringInstance.graph encHappyColoringInstance encGraph :=
  (ComputableInPolyTime.fst _ _).comp computableInPolyTime_toRaw

@[fun_prop]
theorem computableInPolyTime_numColors :
    ComputableInPolyTime HappyColoringInstance.numColors encHappyColoringInstance encNat :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
    computableInPolyTime_toRaw

@[fun_prop]
theorem computableInPolyTime_precolor :
    ComputableInPolyTime HappyColoringInstance.precolor encHappyColoringInstance
      (encList (encOption encNat)) :=
  ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))).comp
    computableInPolyTime_toRaw

@[fun_prop]
theorem computableInPolyTime_target :
    ComputableInPolyTime HappyColoringInstance.target encHappyColoringInstance encNat :=
  ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))).comp
    computableInPolyTime_toRaw

theorem computableInPolyTime_mkHappy {γ : Type} {enc : γ ↪ List Bool}
    {g : γ → Graph} {l : γ → ℕ} {p : γ → List (Option ℕ)} {k : γ → ℕ}
    (hg : ComputableInPolyTime g enc encGraph)
    (hl : ComputableInPolyTime l enc encNat)
    (hp : ComputableInPolyTime p enc (encList (encOption encNat)))
    (hk : ComputableInPolyTime k enc encNat) :
    ComputableInPolyTime (fun a => HappyColoringInstance.mk (g a) (l a) (p a) (k a))
      enc encHappyColoringInstance := by
  have h1 : ComputableInPolyTime (fun a => (p a, k a)) enc
      (encPair (encList (encOption encNat)) encNat) := hp.prod hk
  have h2 : ComputableInPolyTime (fun a => (l a, (p a, k a))) enc
      (encPair encNat (encPair (encList (encOption encNat)) encNat)) := hl.prod h1
  have h3 : ComputableInPolyTime (fun a => (g a, (l a, (p a, k a)))) enc encRawHappyTuple :=
    hg.prod h2
  exact (computableInPolyTime_ofRaw.comp h3).of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_precolorAt :
    ComputableInPolyTime (fun p : HappyColoringInstance × ℕ => p.1.precolorAt p.2)
      (encPair encHappyColoringInstance encNat) (encOption encNat) := by
  unfold HappyColoringInstance.precolorAt
  have hx : ComputableInPolyTime (fun p : HappyColoringInstance × ℕ => p.1)
      (encPair encHappyColoringInstance encNat) encHappyColoringInstance :=
    ComputableInPolyTime.fst _ _
  have hpre : ComputableInPolyTime (fun p : HappyColoringInstance × ℕ => p.1.precolor)
      (encPair encHappyColoringInstance encNat) (encList (encOption encNat)) :=
    computableInPolyTime_precolor.comp hx
  have hverts : ComputableInPolyTime (fun p : HappyColoringInstance × ℕ => p.1.graph.vertices)
      (encPair encHappyColoringInstance encNat) (encList encNat) :=
    (show ComputableInPolyTime Graph.vertices encGraph (encList encNat) by fun_prop).comp
      (computableInPolyTime_graph.comp hx)
  have hv : ComputableInPolyTime (fun p : HappyColoringInstance × ℕ => p.2)
      (encPair encHappyColoringInstance encNat) encNat :=
    ComputableInPolyTime.snd _ _
  have hidx : ComputableInPolyTime
      (fun p : HappyColoringInstance × ℕ => p.1.graph.vertices.idxOf p.2)
      (encPair encHappyColoringInstance encNat) encUnary :=
    (ComputableInPolyTime.idxOf encNat).comp (hverts.prod hv)
  exact ComputableInPolyTime.listGetDWithInput hpre hidx none

@[fun_prop]
theorem computableInPolyTime_precolorAt_comp {γ : Type} {enc : γ ↪ List Bool}
    {x : γ → HappyColoringInstance} {v : γ → ℕ}
    (hx : ComputableInPolyTime x enc encHappyColoringInstance)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun a => (x a).precolorAt (v a)) enc (encOption encNat) :=
  computableInPolyTime_precolorAt.comp (hx.prod hv)

end PolyTimePrimitives

/-! ### NP membership for `MHV` and `MHE` -/

section NPMembership

private def checkExtendsColors (x : HappyColoringInstance) (cs : List ℕ) : Bool :=
  x.graph.distinctVertices.all fun v =>
    let cv := colorOf x.graph cs v
    decide (cv < x.numColors) &&
      match x.precolorAt v with
      | none => true
      | some c => decide (cv = c)

private def countHappyVerticesList (x : HappyColoringInstance) (cs : List ℕ) : ℕ :=
  (x.graph.distinctVertices.filter fun v =>
    x.graph.distinctVertices.all fun u =>
      !(x.graph.adjBool v u) || decide (colorOf x.graph cs u = colorOf x.graph cs v)).length

private def countHappyEdgesList (x : HappyColoringInstance) (cs : List ℕ) : ℕ :=
  (x.graph.distinctVertices.flatMap fun u =>
    x.graph.distinctVertices.filter fun v =>
      decide (u < v) && x.graph.adjBool u v &&
        decide (colorOf x.graph cs u = colorOf x.graph cs v)).length

private def usedColorListRaw (x : HappyColoringInstance) : List ℕ :=
  x.graph.distinctVertices.filterMap fun v =>
    match x.precolorAt v with
    | none => none
    | some c => if decide (c < x.numColors) then some c else none

/-- Find the least natural number not in `l` (bounded by `l.length`). -/
def firstFreshNat (l : List ℕ) : ℕ :=
  ((List.range (l.length + 1)).filter fun c => !(l.any fun a => decide (a = c))).headD 0

private theorem freshFilter_ne_nil (l : List ℕ) :
    ((List.range (l.length + 1)).filter fun c => !(l.any fun a => decide (a = c))) ≠ [] := by
  intro hemp
  have hsub : Finset.range (l.length + 1) ⊆ l.toFinset := by
    intro c hc
    have hnot : c ∉ (List.range (l.length + 1)).filter
        (fun c => !(l.any fun a => decide (a = c))) := by
      rw [hemp]
      exact List.not_mem_nil
    rw [List.mem_filter] at hnot
    push Not at hnot
    have hc' := hnot (List.mem_range.mpr (Finset.mem_range.mp hc))
    have hany : l.any (fun a => decide (a = c)) = true := by
      cases hval : l.any (fun a => decide (a = c)) with
      | true => rfl
      | false => exfalso; exact hc' (by simp [hval])
    obtain ⟨a, ha, hd⟩ := List.any_eq_true.mp hany
    rw [of_decide_eq_true hd] at ha
    exact List.mem_toFinset.mpr ha
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have := List.toFinset_card_le l
  omega

theorem firstFreshNat_not_mem (l : List ℕ) : firstFreshNat l ∉ l := by
  unfold firstFreshNat
  cases h : ((List.range (l.length + 1)).filter fun c => !(l.any fun a => decide (a = c))) with
  | nil => exact absurd h (freshFilter_ne_nil l)
  | cons a t =>
    have ha : a ∈ (List.range (l.length + 1)).filter
        (fun c => !(l.any fun a => decide (a = c))) := by
      rw [h]; exact List.mem_cons_self
    rw [List.mem_filter] at ha
    simp only [List.headD_cons]
    intro hmem
    have := ha.2
    simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at this
    exact this a hmem rfl

theorem firstFreshNat_le_length (l : List ℕ) : firstFreshNat l ≤ l.length := by
  unfold firstFreshNat
  cases h : ((List.range (l.length + 1)).filter fun c => !(l.any fun a => decide (a = c))) with
  | nil => exact absurd h (freshFilter_ne_nil l)
  | cons a t =>
    have ha : a ∈ (List.range (l.length + 1)).filter
        (fun c => !(l.any fun a => decide (a = c))) := by
      rw [h]; exact List.mem_cons_self
    rw [List.mem_filter, List.mem_range] at ha
    simp only [List.headD_cons]
    omega

/-- If `l` has fewer than `L` distinct elements in `[0, L)`, then `firstFreshNat l < L`. -/
theorem firstFreshNat_lt_of_card_lt {l : List ℕ} {L : ℕ}
    (hlt : (l.toFinset.filter (· < L)).card < L) : firstFreshNat l < L := by
  unfold firstFreshNat
  have hex : ∃ c < L, c ∉ l := by
    by_contra h
    push Not at h
    have hsub : Finset.range L ⊆ l.toFinset.filter (· < L) := by
      intro c hc
      rw [Finset.mem_filter, List.mem_toFinset]
      exact ⟨h c (Finset.mem_range.mp hc), Finset.mem_range.mp hc⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    omega
  obtain ⟨c₀, hc₀L, hc₀not⟩ := hex
  cases h : ((List.range (l.length + 1)).filter fun c => !(l.any fun a => decide (a = c))) with
  | nil => exact absurd h (freshFilter_ne_nil l)
  | cons a t =>
    simp only [List.headD_cons]
    have hsorted : ((List.range (l.length + 1)).filter
        (fun c => !(l.any fun a => decide (a = c)))).Pairwise (· < ·) :=
      List.Pairwise.filter _ List.pairwise_lt_range
    rw [h, List.pairwise_cons] at hsorted
    by_cases hclen : c₀ ≤ l.length
    · have hc₀mem : c₀ ∈ a :: t := by
        rw [← h, List.mem_filter, List.mem_range]
        refine ⟨by omega, ?_⟩
        simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
        intro x hx heq
        exact hc₀not (heq ▸ hx)
      rcases List.mem_cons.mp hc₀mem with rfl | hc₀t
      · exact hc₀L
      · exact (hsorted.1 c₀ hc₀t).trans hc₀L
    · have ha : a ∈ List.range (l.length + 1) := by
        have : a ∈ (List.range (l.length + 1)).filter
            (fun c => !(l.any fun a => decide (a = c))) := by
          rw [h]; exact List.mem_cons_self
        exact (List.mem_filter.mp this).1
      rw [List.mem_range] at ha
      omega

theorem firstFreshNat_nil : firstFreshNat [] = 0 := by
  unfold firstFreshNat
  rfl

private def decodeWitnessColor (x : HappyColoringInstance) (idx : List ℕ) (v : ℕ) : ℕ :=
  let used := usedColorListRaw x
  let r := colorOf x.graph idx v
  if decide (r < used.length) then used.getD r 0 else firstFreshNat used

private def decodeWitnessList (x : HappyColoringInstance) (idx : List ℕ) : List ℕ :=
  x.graph.vertices.map (decodeWitnessColor x idx)

private def checkMHV (x : HappyColoringInstance) (idx : List ℕ) : Bool :=
  let cs := decodeWitnessList x idx
  checkExtendsColors x cs && decide (x.target ≤ countHappyVerticesList x cs)

private def checkMHE (x : HappyColoringInstance) (idx : List ℕ) : Bool :=
  let cs := decodeWitnessList x idx
  checkExtendsColors x cs && decide (x.target ≤ countHappyEdgesList x cs)

private theorem countHappyVerticesList_eq {x : HappyColoringInstance}
    {c : {v // v ∈ x.graph.vertices} → Fin x.numColors} {cs : List ℕ}
    (hcs : ∀ v : {v // v ∈ x.graph.vertices}, colorOf x.graph cs v.1 = (c v).1) :
    countHappyVerticesList x cs = happyVertexCount x.graph.induced c := by
  classical
  unfold countHappyVerticesList happyVertexCount
  have hnodup : (x.graph.distinctVertices.filter fun v =>
      x.graph.distinctVertices.all fun u =>
        !(x.graph.adjBool v u) || decide (colorOf x.graph cs u = colorOf x.graph cs v)).Nodup :=
    x.graph.nodup_distinctVertices.filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun v hv => ⟨v, by
      rw [List.mem_toFinset, List.mem_filter, Graph.mem_distinctVertices] at hv
      exact hv.1⟩) ?_ ?_ ?_
  · intro v hv
    rw [List.mem_toFinset, List.mem_filter, Graph.mem_distinctVertices] at hv
    rw [mem_happyVertices]
    intro u hadj
    have hu_mem : u.1 ∈ x.graph.distinctVertices := Graph.mem_distinctVertices.mpr u.2
    have hall := List.all_eq_true.mp hv.2 u.1 hu_mem
    have hadjb : x.graph.adjBool v u.1 = true :=
      (Graph.adjBool_eq_true_iff x.graph v u.1).mpr (Graph.induced_adj.mp hadj)
    simp only [hadjb, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hall
    rw [hcs u, hcs ⟨v, hv.1⟩] at hall
    exact Fin.ext hall
  · intro v₁ _ v₂ _ h
    exact congrArg Subtype.val h
  · intro ⟨v, hv⟩ hmem
    rw [mem_happyVertices] at hmem
    refine ⟨v, ?_, rfl⟩
    rw [List.mem_toFinset, List.mem_filter, Graph.mem_distinctVertices]
    refine ⟨hv, List.all_eq_true.mpr fun u hu => ?_⟩
    have hu' : u ∈ x.graph.vertices := Graph.mem_distinctVertices.mp hu
    by_cases hadj : x.graph.adjBool v u = true
    · have hadj' : x.graph.induced.Adj ⟨v, hv⟩ ⟨u, hu'⟩ :=
        Graph.induced_adj.mpr ((Graph.adjBool_eq_true_iff x.graph v u).mp hadj)
      have heq := hmem ⟨u, hu'⟩ hadj'
      simp only [hadj, Bool.not_true, Bool.false_or, decide_eq_true_eq,
        hcs ⟨u, hu'⟩, hcs ⟨v, hv⟩]
      exact congrArg Fin.val heq
    · have hf : x.graph.adjBool v u = false := Bool.eq_false_iff.mpr hadj
      simp [hf]

private theorem countHappyEdgesList_eq {x : HappyColoringInstance}
    {c : {v // v ∈ x.graph.vertices} → Fin x.numColors} {cs : List ℕ}
    (hcs : ∀ v : {v // v ∈ x.graph.vertices}, colorOf x.graph cs v.1 = (c v).1) :
    countHappyEdgesList x cs = happyEdgeCount x.graph.induced c := by
  classical
  unfold countHappyEdgesList happyEdgeCount
  let L := x.graph.distinctVertices.flatMap fun u =>
    (x.graph.distinctVertices.filter fun v =>
      decide (u < v) && x.graph.adjBool u v &&
        decide (colorOf x.graph cs u = colorOf x.graph cs v)).map fun v => (u, v)
  have hlen : (x.graph.distinctVertices.flatMap fun u =>
      x.graph.distinctVertices.filter fun v =>
        decide (u < v) && x.graph.adjBool u v &&
          decide (colorOf x.graph cs u = colorOf x.graph cs v)).length = L.length := by
    simp only [L, List.length_flatMap, List.length_map]
  rw [hlen]
  have hnodup : L.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => (x.graph.nodup_distinctVertices.filter _).map
      (fun v₁ v₂ h => (Prod.mk.inj h).2), ?_⟩
    refine x.graph.nodup_distinctVertices.imp_of_mem fun {u₁ u₂} _ _ hne p hp₁ hp₂ => ?_
    simp only [List.mem_map] at hp₁ hp₂
    obtain ⟨v₁, _, rfl⟩ := hp₁
    obtain ⟨v₂, _, heq⟩ := hp₂
    exact hne (Prod.mk.inj heq).1.symm
  rw [← List.toFinset_card_of_nodup hnodup]
  have hmemL : ∀ p : ℕ × ℕ, p ∈ L.toFinset ↔
      p.1 ∈ x.graph.vertices ∧ p.2 ∈ x.graph.vertices ∧ p.1 < p.2 ∧
      x.graph.toSimpleGraph.Adj p.1 p.2 ∧ colorOf x.graph cs p.1 = colorOf x.graph cs p.2 := by
    intro ⟨u, v⟩
    simp only [L, List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_filter,
      Graph.mem_distinctVertices, Bool.and_eq_true, decide_eq_true_eq,
      Graph.adjBool_eq_true_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨u', hu', v', ⟨hv', ⟨hlt, hadj⟩, hcol⟩, rfl, rfl⟩
      exact ⟨hu', hv', hlt, hadj, hcol⟩
    · rintro ⟨hu, hv, hlt, hadj, hcol⟩
      exact ⟨u, hu, v, ⟨hv, ⟨hlt, hadj⟩, hcol⟩, rfl, rfl⟩
  refine Finset.card_bij
    (fun p hp => s(⟨p.1, (hmemL p).mp hp |>.1⟩, ⟨p.2, (hmemL p).mp hp |>.2.1⟩)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hu, hv, _, hadj, hcol⟩ := (hmemL p).mp hp
    rw [mem_happyEdges, isHappyEdge_mk_iff]
    have hadj' : x.graph.induced.Adj ⟨p.1, hu⟩ ⟨p.2, hv⟩ := Graph.induced_adj.mpr hadj
    refine ⟨hadj', Fin.ext ?_⟩
    rwa [← hcs ⟨p.1, hu⟩, ← hcs ⟨p.2, hv⟩]
  · intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨_, _, hlt₁, _, _⟩ := (hmemL p₁).mp hp₁
    obtain ⟨_, _, hlt₂, _, _⟩ := (hmemL p₂).mp hp₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)
    · have h1' : p₁.1 = p₂.2 := congrArg Subtype.val h1
      have h2' : p₁.2 = p₂.1 := congrArg Subtype.val h2
      omega
  · intro e he
    rw [mem_happyEdges] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [isHappyEdge_mk_iff] at he
      have hadj : x.graph.toSimpleGraph.Adj u.1 v.1 := Graph.induced_adj.mp he.1
      have hne : u.1 ≠ v.1 := hadj.ne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨(u.1, v.1), (hmemL _).mpr ⟨u.2, v.2, hlt, hadj, ?_⟩, rfl⟩
        rw [hcs u, hcs v, he.2]
      · refine ⟨(v.1, u.1), (hmemL _).mpr ⟨v.2, u.2, hgt, hadj.symm, ?_⟩, Sym2.eq_swap⟩
        rw [hcs u, hcs v, he.2]

private theorem checkExtendsColors_sound {x : HappyColoringInstance} {cs : List ℕ}
    (h : checkExtendsColors x cs = true) :
    ∃ c : {v // v ∈ x.graph.vertices} → Fin x.numColors,
      x.ExtendsPrecoloring c ∧ ∀ v, colorOf x.graph cs v.1 = (c v).1 := by
  have hall : ∀ v ∈ x.graph.vertices,
      colorOf x.graph cs v < x.numColors ∧
        ∀ col, x.precolorAt v = some col → colorOf x.graph cs v = col := by
    intro v hv
    have hmem := List.all_eq_true.mp h v (Graph.mem_distinctVertices.mpr hv)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
    refine ⟨hmem.1, fun col hpc => ?_⟩
    have h2 := hmem.2
    rw [hpc] at h2
    exact of_decide_eq_true h2
  refine ⟨fun v => ⟨colorOf x.graph cs v.1, (hall v.1 v.2).1⟩,
    fun v col hpc => (hall v.1 v.2).2 col hpc, fun _ => rfl⟩

private theorem exists_witness_index_of_coloring {x : HappyColoringInstance}
    (c : {v // v ∈ x.graph.vertices} → Fin x.numColors) (hext : x.ExtendsPrecoloring c) :
    ∃ g : ℕ → ℕ, (∀ v ∈ x.graph.vertices, g v ≤ x.graph.vertices.length) ∧
      ∃ c' : {v // v ∈ x.graph.vertices} → Fin x.numColors,
        x.ExtendsPrecoloring c' ∧
        (∀ v, colorOf x.graph (decodeWitnessList x (x.graph.vertices.map g)) v.1 = (c' v).1) ∧
        happyVertexCount x.graph.induced c ≤ happyVertexCount x.graph.induced c' ∧
        happyEdgeCount x.graph.induced c ≤ happyEdgeCount x.graph.induced c' := by
  classical
  let used := usedColorListRaw x
  let fresh := firstFreshNat used
  let mapColor : Fin x.numColors → Fin x.numColors := fun col =>
    if h : col.1 ∈ used then col
    else ⟨fresh, by
      have hsub : (used.toFinset.filter (· < x.numColors)) ⊂ Finset.range x.numColors := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun a ha => Finset.mem_range.mpr (Finset.mem_filter.mp ha).2, fun heq => ?_⟩
        have hmem : col.1 ∈ used.toFinset.filter (· < x.numColors) := by
          rw [heq]; exact Finset.mem_range.mpr col.2
        exact h (List.mem_toFinset.mp (Finset.mem_filter.mp hmem).1)
      have hcard := Finset.card_lt_card hsub
      rw [Finset.card_range] at hcard
      exact firstFreshNat_lt_of_card_lt hcard⟩
  let c' : {v // v ∈ x.graph.vertices} → Fin x.numColors := mapColor ∘ c
  let g : ℕ → ℕ := fun v =>
    if hv : v ∈ x.graph.vertices then
      let col := (c ⟨v, hv⟩).1
      if col ∈ used then used.idxOf col else used.length
    else 0
  have hused_len : used.length ≤ x.graph.vertices.length := by
    calc used.length
        ≤ x.graph.distinctVertices.length := List.length_filterMap_le _ _
      _ = x.graph.vertices.toFinset.card := x.graph.length_distinctVertices
      _ ≤ x.graph.vertices.length := List.toFinset_card_le _
  have hg_le : ∀ v ∈ x.graph.vertices, g v ≤ x.graph.vertices.length := by
    intro v hv
    simp only [g, hv, ↓reduceDIte]
    split_ifs with hmem
    · exact (List.idxOf_lt_length_of_mem hmem).le.trans hused_len
    · exact hused_len
  have hext' : x.ExtendsPrecoloring c' := by
    intro v col hpc
    have hcv : (c v).1 = col := hext v col hpc
    have hcol_mem : (c v).1 ∈ used := by
      simp only [used, usedColorListRaw, List.mem_filterMap, Graph.mem_distinctVertices]
      refine ⟨v.1, v.2, ?_⟩
      simp [hpc, hcv, show col < x.numColors from hcv ▸ (c v).2]
    simp only [c', Function.comp_apply, mapColor]
    split_ifs
    exact hcv
  have hdecode : ∀ v : {v // v ∈ x.graph.vertices},
      colorOf x.graph (decodeWitnessList x (x.graph.vertices.map g)) v.1 = (c' v).1 := by
    intro v
    rw [decodeWitnessList, colorOf_map v.2, decodeWitnessColor, colorOf_map v.2]
    have hgv : g v.1 = if (c v).1 ∈ used then used.idxOf (c v).1 else used.length := by
      simp only [g, v.2, ↓reduceDIte]
    by_cases hmem : (c v).1 ∈ used
    · have hgv' : g v.1 = used.idxOf (c v).1 := by simp [hgv, hmem]
      have hlt : used.idxOf (c v).1 < used.length := List.idxOf_lt_length_of_mem hmem
      simp only [hgv', used, hlt, decide_true, ↓reduceIte,
        c', Function.comp_apply, mapColor, hmem, ↓reduceDIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
        List.getElem_idxOf]
    · have hgv' : g v.1 = used.length := by simp [hgv, hmem]
      simp only [hgv', used, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
        c', Function.comp_apply, mapColor, hmem, ↓reduceDIte, fresh]
  exact ⟨g, hg_le, c', hext', hdecode,
    happyVertexCount_le_comp x.graph.induced c mapColor,
    happyEdgeCount_le_comp x.graph.induced c mapColor⟩

private theorem computableInPolyTime_usedColorListRaw :
    ComputableInPolyTime usedColorListRaw encHappyColoringInstance (encList encNat) := by
  have heq : usedColorListRaw = fun x =>
      ((x.graph.distinctVertices.map fun v => (x.precolorAt v).getD x.numColors).filter
        fun c => decide (c < x.numColors)) := by
    funext x
    unfold usedColorListRaw
    induction x.graph.distinctVertices with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.filterMap_cons, List.map_cons, List.filter_cons, ih]
      cases hpc : x.precolorAt v with
      | none => simp
      | some c =>
        simp only [Option.getD_some]
        by_cases hlt : c < x.numColors <;> simp [hlt]
  rw [heq]
  have hmap : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        x.graph.distinctVertices.map fun v => (x.precolorAt v).getD x.numColors)
      encHappyColoringInstance (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    exact ComputableInPolyTime.optionGetDWithInput (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.filterWithInput hmap (by fun_prop)

theorem computableInPolyTime_firstFreshNat :
    ComputableInPolyTime firstFreshNat (encList encNat) encNat := by
  unfold firstFreshNat
  have hlen : ComputableInPolyTime (fun l : List ℕ => l.length + 1) (encList encNat) encUnary :=
    ComputableInPolyTime.unary_succ.comp (ComputableInPolyTime.length_list encNat)
  have hrng : ComputableInPolyTime (fun l : List ℕ => List.range (l.length + 1))
      (encList encNat) (encList encUnary) :=
    ComputableInPolyTime.range.comp hlen
  have hrngB : ComputableInPolyTime (fun l : List ℕ => List.range (l.length + 1))
      (encList encNat) (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hrng).of_enc_eq
      fun l => by simp
  have hfilt : ComputableInPolyTime
      (fun l : List ℕ =>
        (List.range (l.length + 1)).filter fun c => !(l.any fun a => decide (a = c)))
      (encList encNat) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hrngB ?_
    refine ComputableInPolyTime.bool_not.comp ?_
    refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
    have hbeq : ComputableInPolyTime
        (fun p : (List ℕ × ℕ) × ℕ => (p.2 == p.1.2))
        (encPair (encPair (encList encNat) encNat) encNat) encBool :=
      ComputableInPolyTime.beq (by fun_prop) (by fun_prop)
    exact hbeq.of_enc_eq fun _ => by simp [beq_eq_decide]
  exact (ComputableInPolyTime.headD 0).comp hfilt

private theorem computableInPolyTime_decodeWitnessList :
    ComputableInPolyTime (fun p : HappyColoringInstance × List ℕ => decodeWitnessList p.1 p.2)
      (encPair encHappyColoringInstance (encList encNat)) (encList encNat) := by
  unfold decodeWitnessList
  refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
  unfold decodeWitnessColor
  have hused : ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ => usedColorListRaw q.1.1)
      (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) (encList encNat) :=
    computableInPolyTime_usedColorListRaw.comp (by fun_prop)
  have hr : ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ => colorOf q.1.1.graph q.1.2 q.2)
      (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encNat := by fun_prop
  have hlenB : ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ => (usedColorListRaw q.1.1).length)
      (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encNat :=
    (ComputableInPolyTime.length_list_binary encNat).comp hused
  have hcond : ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ =>
        decide (colorOf q.1.1.graph q.1.2 q.2 < (usedColorListRaw q.1.1).length))
      (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encBool :=
    ComputableInPolyTime.binary_lt.comp (hr.prod hlenB)
  have hget : ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ =>
        (usedColorListRaw q.1.1).getD (colorOf q.1.1.graph q.1.2 q.2) 0)
      (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encNat :=
    ComputableInPolyTime.listGetD_binary 0 hused hr
  have hfresh : ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ => firstFreshNat (usedColorListRaw q.1.1))
      (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encNat :=
    computableInPolyTime_firstFreshNat.comp hused
  exact ComputableInPolyTime.ite hcond hget hfresh

private theorem computableInPolyTime_checkExtendsColors :
    ComputableInPolyTime (fun p : HappyColoringInstance × List ℕ => checkExtendsColors p.1 p.2)
      (encPair encHappyColoringInstance (encList encNat)) encBool := by
  unfold checkExtendsColors
  refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
  have hcv : ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ => colorOf q.1.1.graph q.1.2 q.2)
      (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encNat := by fun_prop
  have hlt : ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ =>
        decide (colorOf q.1.1.graph q.1.2 q.2 < q.1.1.numColors))
      (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encBool :=
    ComputableInPolyTime.binary_lt.comp (hcv.prod (by fun_prop))
  have hmatch : ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ =>
        match q.1.1.precolorAt q.2 with
        | none => true
        | some c => decide (colorOf q.1.1.graph q.1.2 q.2 = c))
      (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encBool := by
    have heq : (fun q : (HappyColoringInstance × List ℕ) × ℕ =>
        match q.1.1.precolorAt q.2 with
        | none => true
        | some c => decide (colorOf q.1.1.graph q.1.2 q.2 = c)) =
      fun q => Option.elim (q.1.1.precolorAt q.2) true
        (fun c => decide (colorOf q.1.1.graph q.1.2 q.2 = c)) := by
      funext q; cases q.1.1.precolorAt q.2 <;> rfl
    rw [heq]
    refine ComputableInPolyTime.optionElimWithInput (by fun_prop)
      (ComputableInPolyTime.const true) ?_
    have hbeq : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ =>
          (colorOf r.1.1.1.graph r.1.1.2 r.1.2 == r.2))
        (encPair (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encNat)
        encBool :=
      ComputableInPolyTime.beq (hcv.comp (by fun_prop)) (by fun_prop)
    exact hbeq.of_enc_eq fun _ => by simp [beq_eq_decide]
  exact ComputableInPolyTime.bool_and' hlt hmatch

private theorem computableInPolyTime_countHappyVerticesList :
    ComputableInPolyTime
      (fun p : HappyColoringInstance × List ℕ => countHappyVerticesList p.1 p.2)
      (encPair encHappyColoringInstance (encList encNat)) encNat := by
  unfold countHappyVerticesList
  have hfilt : ComputableInPolyTime
      (fun p : HappyColoringInstance × List ℕ =>
        p.1.graph.distinctVertices.filter fun v =>
          p.1.graph.distinctVertices.all fun u =>
            !(p.1.graph.adjBool v u) ||
              decide (colorOf p.1.graph p.2 u = colorOf p.1.graph p.2 v))
      (encPair encHappyColoringInstance (encList encNat)) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
    refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
    have hadj : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ =>
          !(r.1.1.1.graph.adjBool r.1.2 r.2))
        (encPair (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encNat)
        encBool :=
      ComputableInPolyTime.bool_not.comp
        (Graph.computableInPolyTime_adjBool_comp (by fun_prop) (by fun_prop) (by fun_prop))
    have hcol : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ =>
          decide (colorOf r.1.1.1.graph r.1.1.2 r.2 = colorOf r.1.1.1.graph r.1.1.2 r.1.2))
        (encPair (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encNat)
        encBool := by
      have hbeq : ComputableInPolyTime
          (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ =>
            (colorOf r.1.1.1.graph r.1.1.2 r.2 == colorOf r.1.1.1.graph r.1.1.2 r.1.2))
          (encPair (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encNat)
          encBool :=
        ComputableInPolyTime.beq (by fun_prop) (by fun_prop)
      exact hbeq.of_enc_eq fun _ => by simp [beq_eq_decide]
    exact ComputableInPolyTime.bool_or.comp (hadj.prod hcol)
  exact (ComputableInPolyTime.length_list_binary encNat).comp hfilt

private theorem computableInPolyTime_countHappyEdgesList :
    ComputableInPolyTime
      (fun p : HappyColoringInstance × List ℕ => countHappyEdgesList p.1 p.2)
      (encPair encHappyColoringInstance (encList encNat)) encNat := by
  unfold countHappyEdgesList
  have hflat : ComputableInPolyTime
      (fun p : HappyColoringInstance × List ℕ =>
        p.1.graph.distinctVertices.flatMap fun u =>
          p.1.graph.distinctVertices.filter fun v =>
            decide (u < v) && p.1.graph.adjBool u v &&
              decide (colorOf p.1.graph p.2 u = colorOf p.1.graph p.2 v))
      (encPair encHappyColoringInstance (encList encNat)) (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
    refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
    have hlt : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => decide (r.1.2 < r.2))
        (encPair (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encNat)
        encBool :=
      ComputableInPolyTime.binary_lt.comp ((by fun_prop : ComputableInPolyTime _ _ encNat).prod
        (by fun_prop))
    have hadj : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ =>
          r.1.1.1.graph.adjBool r.1.2 r.2)
        (encPair (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encNat)
        encBool :=
      Graph.computableInPolyTime_adjBool_comp (by fun_prop) (by fun_prop) (by fun_prop)
    have hcol : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ =>
          decide (colorOf r.1.1.1.graph r.1.1.2 r.1.2 = colorOf r.1.1.1.graph r.1.1.2 r.2))
        (encPair (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encNat)
        encBool := by
      have hbeq : ComputableInPolyTime
          (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ =>
            (colorOf r.1.1.1.graph r.1.1.2 r.1.2 == colorOf r.1.1.1.graph r.1.1.2 r.2))
          (encPair (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encNat)
          encBool :=
        ComputableInPolyTime.beq (by fun_prop) (by fun_prop)
      exact hbeq.of_enc_eq fun _ => by simp [beq_eq_decide]
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hlt hadj) hcol
  exact (ComputableInPolyTime.length_list_binary encNat).comp hflat

/-- **`MaxHappyVertices` is in `NP`.** -/
theorem maxHappyVertices_mem_NP : MaxHappyVertices ∈ NP encHappyColoringInstance := by
  have hcheck : ComputableInPolyTime (fun p : HappyColoringInstance × List ℕ => checkMHV p.1 p.2)
      (encPair encHappyColoringInstance (encList encNat)) encBool := by
    unfold checkMHV
    have hpair : ComputableInPolyTime
        (fun p : HappyColoringInstance × List ℕ => (p.1, decodeWitnessList p.1 p.2))
        (encPair encHappyColoringInstance (encList encNat))
        (encPair encHappyColoringInstance (encList encNat)) :=
      (ComputableInPolyTime.fst _ _).prod computableInPolyTime_decodeWitnessList
    have h1 := computableInPolyTime_checkExtendsColors.comp hpair
    have hcnt := computableInPolyTime_countHappyVerticesList.comp hpair
    have h2 : ComputableInPolyTime
        (fun p : HappyColoringInstance × List ℕ =>
          decide (p.1.target ≤ countHappyVerticesList p.1 (decodeWitnessList p.1 p.2)))
        (encPair encHappyColoringInstance (encList encNat)) encBool :=
      ComputableInPolyTime.binary_le.comp
        ((computableInPolyTime_target.comp (ComputableInPolyTime.fst _ _)).prod hcnt)
    exact ComputableInPolyTime.bool_and' h1 h2
  refine mem_NP_of_colorOf HappyColoringInstance.graph hcheck
    length_vertices_le_encHappyColoringInstance ?_ ?_
  · intro x idx h
    simp only [checkMHV, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨c, hext, hcs⟩ := checkExtendsColors_sound h.1
    refine ⟨c, hext, ?_⟩
    rw [← countHappyVerticesList_eq hcs]
    exact h.2
  · intro x ⟨c, hext, hcnt⟩
    obtain ⟨g, hgle, c', hext', hdecode, hleV, _⟩ := exists_witness_index_of_coloring c hext
    refine ⟨g, hgle, ?_⟩
    simp only [checkMHV, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · unfold checkExtendsColors
      refine List.all_eq_true.mpr fun v hv => ?_
      have hv' : v ∈ x.graph.vertices := Graph.mem_distinctVertices.mp hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, hdecode ⟨v, hv'⟩]
      refine ⟨(c' ⟨v, hv'⟩).2, ?_⟩
      cases hpc : x.precolorAt v with
      | none => rfl
      | some col => exact decide_eq_true (hext' ⟨v, hv'⟩ col hpc)
    · rw [countHappyVerticesList_eq hdecode]
      exact hcnt.trans hleV

/-- **`MaxHappyEdges` is in `NP`.** -/
theorem maxHappyEdges_mem_NP : MaxHappyEdges ∈ NP encHappyColoringInstance := by
  have hcheck : ComputableInPolyTime (fun p : HappyColoringInstance × List ℕ => checkMHE p.1 p.2)
      (encPair encHappyColoringInstance (encList encNat)) encBool := by
    unfold checkMHE
    have hpair : ComputableInPolyTime
        (fun p : HappyColoringInstance × List ℕ => (p.1, decodeWitnessList p.1 p.2))
        (encPair encHappyColoringInstance (encList encNat))
        (encPair encHappyColoringInstance (encList encNat)) :=
      (ComputableInPolyTime.fst _ _).prod computableInPolyTime_decodeWitnessList
    have h1 := computableInPolyTime_checkExtendsColors.comp hpair
    have hcnt := computableInPolyTime_countHappyEdgesList.comp hpair
    have h2 : ComputableInPolyTime
        (fun p : HappyColoringInstance × List ℕ =>
          decide (p.1.target ≤ countHappyEdgesList p.1 (decodeWitnessList p.1 p.2)))
        (encPair encHappyColoringInstance (encList encNat)) encBool :=
      ComputableInPolyTime.binary_le.comp
        ((computableInPolyTime_target.comp (ComputableInPolyTime.fst _ _)).prod hcnt)
    exact ComputableInPolyTime.bool_and' h1 h2
  refine mem_NP_of_colorOf HappyColoringInstance.graph hcheck
    length_vertices_le_encHappyColoringInstance ?_ ?_
  · intro x idx h
    simp only [checkMHE, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨c, hext, hcs⟩ := checkExtendsColors_sound h.1
    refine ⟨c, hext, ?_⟩
    rw [← countHappyEdgesList_eq hcs]
    exact h.2
  · intro x ⟨c, hext, hcnt⟩
    obtain ⟨g, hgle, c', hext', hdecode, _, hleE⟩ := exists_witness_index_of_coloring c hext
    refine ⟨g, hgle, ?_⟩
    simp only [checkMHE, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · unfold checkExtendsColors
      refine List.all_eq_true.mpr fun v hv => ?_
      have hv' : v ∈ x.graph.vertices := Graph.mem_distinctVertices.mp hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, hdecode ⟨v, hv'⟩]
      refine ⟨(c' ⟨v, hv'⟩).2, ?_⟩
      cases hpc : x.precolorAt v with
      | none => rfl
      | some col => exact decide_eq_true (hext' ⟨v, hv'⟩ col hpc)
    · rw [countHappyEdgesList_eq hdecode]
      exact hcnt.trans hleE

end NPMembership

end Papers.arxiv_1708_03853
