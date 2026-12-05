module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Koehler, "Modular decomposition of
   transitive graphs and transitively orienting their complements", arXiv:1710.04333 (v1),
   https://arxiv.org/abs/1710.04333. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.ModularDecomposition
public import PaperLib.Combinatorics.Digraph.Quotient
public import PaperLib.Logic.ProofTheory.Rewriting
public import Papers.arxiv_1710_04333.GraphOps

/-!
# Module Types, Modular Decomposition Tree Labels, and Flow Reduction Definitions

Shared definitions and foundational API for Sections 2 and 3 of `arXiv:1710.04333v1` under
standard Lean axioms:

1. **Module classification and modular decomposition tree data**:
   minimal enclosing strong module `parentStrongModule` ($M^+$), `IsSeriesModule`,
   `IsParallelModule`, `IsOrderedModule`, `IsPrimeModule`, `NodeLabel`,
   `NodeLabel.relabelSeriesToOrdered`, `HasNodeLabel`, and `ModularTreeData` / `modularTreeData`.
2. **Sequential and parallel flow reduction system**:
   `seqFlow`, `parFlow`, class-merging setoids `mergeClasses`, reduced quotient digraphs
   `reducedDigraph`, single-step rewrite relations `SeqStep`, `ParStep`, and `FlowStep` on
   `Setoid V`, `IsPrimeFree`, `IsPrimeFreeModule`, `IsTransitivelyReduced`, and ancestor /
   descendant sets `anc` and `desc`.

## Source correspondence

- `md_transitive.tex`:
  - Section 1.1 (`md_transitive.tex:169-184`) and Definition 2 (`\label{D:module-type}`,
    `md_transitive.tex:473-481`): `parentStrongModule`, `IsSeriesModule`, `IsParallelModule`,
    `IsOrderedModule`, `IsPrimeModule`, `NodeLabel`, `HasNodeLabel`, `ModularTreeData`,
    `modularTreeData`.
  - Section 3 (`\label{S:reduction}`, `md_transitive.tex:589-602, 682, 710-729`):
    Rule 1 (`seqFlow`), Rule 2 (`parFlow`), `reducedDigraph`, `mergeClasses`, `SeqStep`,
    `ParStep`, `FlowStep`, Definition 3 (`IsPrimeFree`, `IsPrimeFreeModule`),
    `IsTransitivelyReduced`, `anc`, `desc`.
-/

public section

namespace Papers.arxiv_1710_04333

open Digraph Function Relation SimpleGraph

/-! ### 1. Module Types and Modular Decomposition Tree Labels -/

section ModuleTypes
variable {V : Type*}

/-- Minimal strong module `M⁺` of `G` containing `M`, given by `Digraph.strongClosure`. -/
def parentStrongModule (G : Digraph V) (M : Set V) : Set V := G.strongClosure M

/-- Definitional unfolding of `parentStrongModule`. -/
lemma parentStrongModule_def (G : Digraph V) (M : Set V) :
    parentStrongModule G M = G.strongClosure M := by rfl

/-- Every set is contained in its enclosing strong module `parentStrongModule G M`. -/
theorem subset_parentStrongModule (G : Digraph V) (M : Set V) :
    M ⊆ parentStrongModule G M := by
  rw [parentStrongModule_def]
  exact subset_strongClosure

/-- A nontrivial module `M` of `G` is *series* if its child quotient graph is a complete
bidirected clique (`Digraph.IsSeriesQuotient`). -/
def IsSeriesModule (G : Digraph V) (M : Set V) : Prop :=
  M.Nontrivial ∧ G.IsModule M ∧ (G.childQuotient M).IsSeriesQuotient

/-- Definitional unfolding of `IsSeriesModule`. -/
lemma isSeriesModule_def (G : Digraph V) (M : Set V) :
    IsSeriesModule G M = (M.Nontrivial ∧ G.IsModule M ∧ (G.childQuotient M).IsSeriesQuotient) := by
  rfl

/-- Equivalence unfolding `IsSeriesModule`. -/
@[grind =] theorem isSeriesModule_iff {G : Digraph V} {M : Set V} :
    IsSeriesModule G M ↔ M.Nontrivial ∧ G.IsModule M ∧ (G.childQuotient M).IsSeriesQuotient := by
  rfl

/-- A nontrivial module `M` of `G` is *parallel* if its child quotient graph is edgeless
(`Digraph.IsParallelQuotient`). -/
def IsParallelModule (G : Digraph V) (M : Set V) : Prop :=
  M.Nontrivial ∧ G.IsModule M ∧ (G.childQuotient M).IsParallelQuotient

/-- Definitional unfolding of `IsParallelModule`. -/
lemma isParallelModule_def (G : Digraph V) (M : Set V) :
    IsParallelModule G M =
      (M.Nontrivial ∧ G.IsModule M ∧ (G.childQuotient M).IsParallelQuotient) := by rfl

/-- Equivalence unfolding `IsParallelModule`. -/
@[grind =] theorem isParallelModule_iff {G : Digraph V} {M : Set V} :
    IsParallelModule G M ↔
      M.Nontrivial ∧ G.IsModule M ∧ (G.childQuotient M).IsParallelQuotient := by rfl

/-- A nontrivial module `M` of `G` is *ordered* if its child quotient graph is a transitive
tournament (`Digraph.IsOrderedQuotient`). -/
def IsOrderedModule (G : Digraph V) (M : Set V) : Prop :=
  M.Nontrivial ∧ G.IsModule M ∧ (G.childQuotient M).IsOrderedQuotient

/-- Definitional unfolding of `IsOrderedModule`. -/
lemma isOrderedModule_def (G : Digraph V) (M : Set V) :
    IsOrderedModule G M =
      (M.Nontrivial ∧ G.IsModule M ∧ (G.childQuotient M).IsOrderedQuotient) := by rfl

/-- Equivalence unfolding `IsOrderedModule`. -/
@[grind =] theorem isOrderedModule_iff {G : Digraph V} {M : Set V} :
    IsOrderedModule G M ↔ M.Nontrivial ∧ G.IsModule M ∧ (G.childQuotient M).IsOrderedQuotient := by
  rfl

/-- A nontrivial strong module `N` of `G` is *prime* if its child quotient graph has at least
three children and no nontrivial modules (`Digraph.IsPrimeQuotient`). -/
def IsPrimeModule (G : Digraph V) (N : Set V) : Prop :=
  N.Nontrivial ∧ G.IsStrongModule N ∧ (G.childQuotient N).IsPrimeQuotient

/-- Definitional unfolding of `IsPrimeModule`. -/
lemma isPrimeModule_def (G : Digraph V) (N : Set V) :
    IsPrimeModule G N =
      (N.Nontrivial ∧ G.IsStrongModule N ∧ (G.childQuotient N).IsPrimeQuotient) := by rfl

/-- Equivalence unfolding `IsPrimeModule`. -/
@[grind =] theorem isPrimeModule_iff {G : Digraph V} {N : Set V} :
    IsPrimeModule G N ↔
      N.Nontrivial ∧ G.IsStrongModule N ∧ (G.childQuotient N).IsPrimeQuotient := by rfl

/-- Classification labels for internal (non-leaf) strong-module nodes in a modular decomposition
tree. -/
inductive NodeLabel : Type where
  /-- Child quotient is a prime digraph on at least three children. -/
  | prime
  /-- Child quotient is a complete bidirected clique. -/
  | series
  /-- Child quotient is an edgeless digraph. -/
  | parallel
  /-- Child quotient is a strict linear order (transitive tournament). -/
  | ordered
  deriving DecidableEq, Repr

/-- Relabelling map on modular decomposition node types sending `series` to `ordered` and leaving
`prime`, `parallel`, and `ordered` unchanged. -/
def NodeLabel.relabelSeriesToOrdered : NodeLabel → NodeLabel
  | .prime => .prime
  | .series => .ordered
  | .parallel => .parallel
  | .ordered => .ordered

@[simp] theorem NodeLabel.relabelSeriesToOrdered_prime :
    NodeLabel.relabelSeriesToOrdered .prime = .prime := by rfl
@[simp] theorem NodeLabel.relabelSeriesToOrdered_series :
    NodeLabel.relabelSeriesToOrdered .series = .ordered := by rfl
@[simp] theorem NodeLabel.relabelSeriesToOrdered_parallel :
    NodeLabel.relabelSeriesToOrdered .parallel = .parallel := by rfl
@[simp] theorem NodeLabel.relabelSeriesToOrdered_ordered :
    NodeLabel.relabelSeriesToOrdered .ordered = .ordered := by rfl

/-- Predicate assigning `NodeLabel` `lbl` to a non-leaf strong module `N` of `G` according to the
type of its child quotient graph. -/
def HasNodeLabel (G : Digraph V) (N : Set V) : NodeLabel → Prop
  | .prime => IsPrimeModule G N
  | .series => G.IsStrongModule N ∧ IsSeriesModule G N
  | .parallel => G.IsStrongModule N ∧ IsParallelModule G N
  | .ordered => G.IsStrongModule N ∧ IsOrderedModule G N

@[simp] theorem hasNodeLabel_prime_iff {G : Digraph V} {N : Set V} :
    HasNodeLabel G N .prime ↔ IsPrimeModule G N := by rfl
@[simp] theorem hasNodeLabel_series_iff {G : Digraph V} {N : Set V} :
    HasNodeLabel G N .series ↔ G.IsStrongModule N ∧ IsSeriesModule G N := by rfl
@[simp] theorem hasNodeLabel_parallel_iff {G : Digraph V} {N : Set V} :
    HasNodeLabel G N .parallel ↔ G.IsStrongModule N ∧ IsParallelModule G N := by rfl
@[simp] theorem hasNodeLabel_ordered_iff {G : Digraph V} {N : Set V} :
    HasNodeLabel G N .ordered ↔ G.IsStrongModule N ∧ IsOrderedModule G N := by rfl

/-- Canonical modular decomposition tree data on a vertex set `V`: the family `nodes` of strong
modules (ordered by subset inclusion) together with the classification relation `nodeLabel` on
non-leaf nodes. -/
@[ext]
structure ModularTreeData (V : Type*) where
  /-- The strong modules forming the nodes of the modular decomposition tree. -/
  nodes : Set (Set V)
  /-- Labelling predicate assigning each non-leaf strong module its `NodeLabel`. -/
  nodeLabel : Set V → NodeLabel → Prop

/-- The modular decomposition tree data associated to a digraph `G`. -/
def modularTreeData (G : Digraph V) : ModularTreeData V where
  nodes := {N : Set V | G.IsStrongModule N}
  nodeLabel := HasNodeLabel G

@[simp] theorem mem_modularTreeData_nodes_iff {G : Digraph V} {N : Set V} :
    N ∈ (modularTreeData G).nodes ↔ G.IsStrongModule N := by rfl

@[simp] theorem modularTreeData_nodeLabel {G : Digraph V} {N : Set V} {lbl : NodeLabel} :
    (modularTreeData G).nodeLabel N lbl ↔ HasNodeLabel G N lbl := by rfl

/-- Image of a `ModularTreeData V` under relabelling `series` nodes as `ordered` nodes. -/
def ModularTreeData.relabelSeriesToOrdered (T : ModularTreeData V) : ModularTreeData V where
  nodes := T.nodes
  nodeLabel N lbl := ∃ lbl₀, T.nodeLabel N lbl₀ ∧ lbl₀.relabelSeriesToOrdered = lbl

@[simp] theorem ModularTreeData.relabelSeriesToOrdered_nodes (T : ModularTreeData V) :
    T.relabelSeriesToOrdered.nodes = T.nodes := by rfl

@[simp] theorem ModularTreeData.relabelSeriesToOrdered_nodeLabel (T : ModularTreeData V)
    (N : Set V) (lbl : NodeLabel) :
    T.relabelSeriesToOrdered.nodeLabel N lbl ↔
      ∃ lbl₀, T.nodeLabel N lbl₀ ∧ lbl₀.relabelSeriesToOrdered = lbl := by rfl

end ModuleTypes

/-! ### 2. Sequential and Parallel Flow Rules, Prime-Free Modules, and Transitive Reduction -/

section FlowReductionDefs
variable {V : Type*}

/-- Sequential flow condition `seq(a, b)`: `b` is the unique out-neighbor (successor) of `a` in
`G`, and `a` is the unique in-neighbor (predecessor) of `b` in `G`. -/
def seqFlow (G : Digraph V) (a b : V) : Prop :=
  G.outNeighborSet a = {b} ∧ G.inNeighborSet b = {a}

/-- Definitional unfolding of `seqFlow`. -/
lemma seqFlow_def (G : Digraph V) (a b : V) :
    seqFlow G a b = (G.outNeighborSet a = {b} ∧ G.inNeighborSet b = {a}) := by rfl

/-- Equivalence unfolding `seqFlow`. -/
@[grind =] theorem seqFlow_iff {G : Digraph V} {a b : V} :
    seqFlow G a b ↔ G.outNeighborSet a = {b} ∧ G.inNeighborSet b = {a} := by rfl

/-- Explicit arc characterization of `seqFlow G a b`. -/
theorem seqFlow_iff_forall {G : Digraph V} {a b : V} :
    seqFlow G a b ↔ (∀ w, G.Adj a w ↔ w = b) ∧ (∀ u, G.Adj u b ↔ u = a) := by
  simp only [seqFlow_iff, Set.ext_iff, mem_outNeighborSet_iff, mem_inNeighborSet_iff,
    Set.mem_singleton_iff]

/-- Under `seqFlow G a b`, `(a, b)` is an arc of `G`. -/
theorem seqFlow.adj {G : Digraph V} {a b : V} (h : seqFlow G a b) : G.Adj a b :=
  (seqFlow_iff_forall.mp h).1 b |>.mpr rfl

/-- On a loopless digraph, `seqFlow G a b` forces `a ≠ b`. -/
theorem seqFlow.ne_of_isLoopless {G : Digraph V} {a b : V} (hG : G.IsLoopless)
    (h : seqFlow G a b) : a ≠ b :=
  hG.ne_of_adj h.adj

/-- Parallel flow condition `par(a, b)`: `a` and `b` are distinct vertices sharing identical
in-neighborhoods and identical out-neighborhoods in `G`. -/
def parFlow (G : Digraph V) (a b : V) : Prop :=
  a ≠ b ∧ G.inNeighborSet a = G.inNeighborSet b ∧ G.outNeighborSet a = G.outNeighborSet b

/-- Definitional unfolding of `parFlow`. -/
lemma parFlow_def (G : Digraph V) (a b : V) :
    parFlow G a b =
      (a ≠ b ∧ G.inNeighborSet a = G.inNeighborSet b ∧ G.outNeighborSet a = G.outNeighborSet b) :=
  by rfl

/-- Equivalence unfolding `parFlow`. -/
@[grind =] theorem parFlow_iff {G : Digraph V} {a b : V} :
    parFlow G a b ↔
      a ≠ b ∧ G.inNeighborSet a = G.inNeighborSet b ∧ G.outNeighborSet a = G.outNeighborSet b :=
  by rfl

/-- Equivalence between `parFlow G a b` and `a ≠ b ∧ G.SameNeighbor a b`. -/
theorem parFlow_iff_sameNeighbor {G : Digraph V} {a b : V} :
    parFlow G a b ↔ a ≠ b ∧ G.SameNeighbor a b := by
  rw [parFlow_iff, sameNeighbor_iff, sameOutNeighbor_def, sameInNeighbor_def, and_comm (a := _ = _)]

/-- Symmetry of `parFlow`. -/
@[symm] theorem parFlow.symm {G : Digraph V} {a b : V} (h : parFlow G a b) : parFlow G b a := by
  rw [parFlow_iff] at h ⊢
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- Commutativity equivalence for `parFlow`. -/
theorem parFlow_comm {G : Digraph V} {a b : V} : parFlow G a b ↔ parFlow G b a :=
  ⟨parFlow.symm, parFlow.symm⟩

/-- The loopless quotient digraph `(G.quotientSetoid s).loopless` on equivalence classes of `s`. -/
def reducedDigraph (G : Digraph V) (s : Setoid V) : Digraph (Quotient s) :=
  (G.quotientSetoid s).loopless

/-- Definitional unfolding of `reducedDigraph`. -/
lemma reducedDigraph_def (G : Digraph V) (s : Setoid V) :
    reducedDigraph G s = (G.quotientSetoid s).loopless := by rfl

/-- Adjacency in `reducedDigraph G s`. -/
@[simp, grind =] theorem reducedDigraph_adj {G : Digraph V} {s : Setoid V} {x y : Quotient s} :
    (reducedDigraph G s).Adj x y ↔
      (∃ u v : V, @Quotient.mk V s u = x ∧ @Quotient.mk V s v = y ∧ G.Adj u v) ∧ x ≠ y := by rfl

/-- Every `reducedDigraph G s` is loopless. -/
@[simp] theorem isLoopless_reducedDigraph (G : Digraph V) (s : Setoid V) :
    (reducedDigraph G s).IsLoopless := by
  rw [reducedDigraph_def]
  exact isLoopless_loopless _

/-- Coarsened setoid on `V` obtained from `s : Setoid V` by merging two equivalence classes
`x, y : Quotient s` into one class. -/
def mergeClasses (s : Setoid V) (x y : Quotient s) : Setoid V where
  r u v := @Quotient.mk V s u = @Quotient.mk V s v ∨
    (@Quotient.mk V s u = x ∧ @Quotient.mk V s v = y) ∨
    (@Quotient.mk V s u = y ∧ @Quotient.mk V s v = x)
  iseqv := by
    refine ⟨fun _ ↦ .inl rfl, ?_, ?_⟩
    · rintro u v (h | ⟨hu, hv⟩ | ⟨hu, hv⟩)
      exacts [.inl h.symm, .inr (.inr ⟨hv, hu⟩), .inr (.inl ⟨hv, hu⟩)]
    · rintro u v w (huv | ⟨hu, hv⟩ | ⟨hu, hv⟩) (hvw | ⟨hv', hw⟩ | ⟨hv', hw⟩)
      · exact .inl (huv.trans hvw)
      · exact .inr (.inl ⟨huv.trans hv', hw⟩)
      · exact .inr (.inr ⟨huv.trans hv', hw⟩)
      · exact .inr (.inl ⟨hu, hvw.symm.trans hv⟩)
      · exact .inr (.inl ⟨hu, hw⟩)
      · exact .inl (hu.trans hw.symm)
      · exact .inr (.inr ⟨hu, hvw.symm.trans hv⟩)
      · exact .inl (hu.trans hw.symm)
      · exact .inr (.inr ⟨hu, hw⟩)

/-- Membership in the merged equivalence relation `mergeClasses s x y`. -/
@[simp] theorem mergeClasses_rel {s : Setoid V} {x y : Quotient s} {u v : V} :
    (mergeClasses s x y).r u v ↔ @Quotient.mk V s u = @Quotient.mk V s v ∨
      (@Quotient.mk V s u = x ∧ @Quotient.mk V s v = y) ∨
      (@Quotient.mk V s u = y ∧ @Quotient.mk V s v = x) := by rfl

/-- Merging `x` and `y` is symmetric in `x` and `y`. -/
theorem mergeClasses_comm (s : Setoid V) (x y : Quotient s) :
    mergeClasses s x y = mergeClasses s y x := by
  ext u v; simp [or_comm]

/-- Single sequential-flow merge step on vertex partitions `Setoid V` of `G`. -/
def SeqStep (G : Digraph V) (s₁ s₂ : Setoid V) : Prop :=
  ∃ x y : Quotient s₁, seqFlow (reducedDigraph G s₁) x y ∧ s₂ = mergeClasses s₁ x y

/-- Definitional unfolding of `SeqStep`. -/
lemma seqStep_def (G : Digraph V) (s₁ s₂ : Setoid V) :
    SeqStep G s₁ s₂ =
      ∃ x y : Quotient s₁, seqFlow (reducedDigraph G s₁) x y ∧ s₂ = mergeClasses s₁ x y := by rfl

/-- Equivalence unfolding `SeqStep`. -/
@[grind =] theorem seqStep_iff {G : Digraph V} {s₁ s₂ : Setoid V} :
    SeqStep G s₁ s₂ ↔
      ∃ x y : Quotient s₁, seqFlow (reducedDigraph G s₁) x y ∧ s₂ = mergeClasses s₁ x y := by rfl

/-- Single parallel-flow merge step on vertex partitions `Setoid V` of `G`. -/
def ParStep (G : Digraph V) (s₁ s₂ : Setoid V) : Prop :=
  ∃ x y : Quotient s₁, parFlow (reducedDigraph G s₁) x y ∧ s₂ = mergeClasses s₁ x y

/-- Definitional unfolding of `ParStep`. -/
lemma parStep_def (G : Digraph V) (s₁ s₂ : Setoid V) :
    ParStep G s₁ s₂ =
      ∃ x y : Quotient s₁, parFlow (reducedDigraph G s₁) x y ∧ s₂ = mergeClasses s₁ x y := by rfl

/-- Equivalence unfolding `ParStep`. -/
@[grind =] theorem parStep_iff {G : Digraph V} {s₁ s₂ : Setoid V} :
    ParStep G s₁ s₂ ↔
      ∃ x y : Quotient s₁, parFlow (reducedDigraph G s₁) x y ∧ s₂ = mergeClasses s₁ x y := by rfl

/-- Combined single-step reduction relation `FlowStep G` applying either a sequential flow merge
or a parallel flow merge. -/
def FlowStep (G : Digraph V) (s₁ s₂ : Setoid V) : Prop :=
  SeqStep G s₁ s₂ ∨ ParStep G s₁ s₂

/-- Definitional unfolding of `FlowStep`. -/
lemma flowStep_def (G : Digraph V) (s₁ s₂ : Setoid V) :
    FlowStep G s₁ s₂ = (SeqStep G s₁ s₂ ∨ ParStep G s₁ s₂) := by rfl

/-- Equivalence unfolding `FlowStep`. -/
@[grind =] theorem flowStep_iff {G : Digraph V} {s₁ s₂ : Setoid V} :
    FlowStep G s₁ s₂ ↔ SeqStep G s₁ s₂ ∨ ParStep G s₁ s₂ := by rfl

/-- A digraph `G` is *prime-free* if it contains no prime strong module (`IsPrimeModule G N`). -/
def IsPrimeFree (G : Digraph V) : Prop := ¬ ∃ N : Set V, IsPrimeModule G N

/-- Definitional unfolding of `IsPrimeFree`. -/
lemma isPrimeFree_def (G : Digraph V) : IsPrimeFree G = ¬ ∃ N : Set V, IsPrimeModule G N := by rfl

/-- Equivalence unfolding `IsPrimeFree`. -/
@[grind =] theorem isPrimeFree_iff {G : Digraph V} :
    IsPrimeFree G ↔ ∀ N : Set V, ¬ IsPrimeModule G N := by
  rw [isPrimeFree_def, not_exists]

/-- A nonempty module `M` of `G` is *prime-free* if the induced subdigraph `G.induce M` is
prime-free. -/
def IsPrimeFreeModule (G : Digraph V) (M : Set V) : Prop :=
  M.Nonempty ∧ G.IsModule M ∧ IsPrimeFree (G.induce M)

/-- Definitional unfolding of `IsPrimeFreeModule`. -/
lemma isPrimeFreeModule_def (G : Digraph V) (M : Set V) :
    IsPrimeFreeModule G M = (M.Nonempty ∧ G.IsModule M ∧ IsPrimeFree (G.induce M)) := by rfl

/-- Equivalence unfolding `IsPrimeFreeModule`. -/
@[grind =] theorem isPrimeFreeModule_iff {G : Digraph V} {M : Set V} :
    IsPrimeFreeModule G M ↔ M.Nonempty ∧ G.IsModule M ∧ IsPrimeFree (G.induce M) := by rfl

/-- A digraph `G` is *transitively reduced* if no directed arc `(u, v)` of `G` admits a
two-or-more-step bypass through an intermediate vertex `w` (`TransGen G.Adj u w` and
`TransGen G.Adj w v`). -/
def IsTransitivelyReduced (G : Digraph V) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ¬ ∃ w : V, TransGen G.Adj u w ∧ TransGen G.Adj w v

/-- Definitional unfolding of `IsTransitivelyReduced`. -/
lemma isTransitivelyReduced_def (G : Digraph V) :
    IsTransitivelyReduced G =
      ∀ ⦃u v : V⦄, G.Adj u v → ¬ ∃ w : V, TransGen G.Adj u w ∧ TransGen G.Adj w v := by rfl

/-- Equivalence unfolding `IsTransitivelyReduced`. -/
@[grind =] theorem isTransitivelyReduced_iff {G : Digraph V} :
    IsTransitivelyReduced G ↔
      ∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, ¬ (TransGen G.Adj u w ∧ TransGen G.Adj w v) := by
  simp only [isTransitivelyReduced_def, not_exists]

/-- Every transitively reduced digraph is loopless. -/
theorem IsTransitivelyReduced.isLoopless {G : Digraph V} (h : IsTransitivelyReduced G) :
    G.IsLoopless := by
  intro v hv
  exact h hv ⟨v, .single hv, .single hv⟩

/-- Proper ancestors of `x` in `G` (predecessors of `x` in `tcl G`). -/
def anc (G : Digraph V) (x : V) : Set V := {u : V | (tcl G).Adj u x}

/-- Definitional unfolding of `anc`. -/
lemma anc_def (G : Digraph V) (x : V) : anc G x = {u : V | (tcl G).Adj u x} := by rfl

/-- Membership in `anc G x`. -/
@[simp, grind =] theorem mem_anc_iff {G : Digraph V} {u x : V} :
    u ∈ anc G x ↔ (tcl G).Adj u x := by rfl

/-- Proper descendants of `x` in `G` (successors of `x` in `tcl G`). -/
def desc (G : Digraph V) (x : V) : Set V := {y : V | (tcl G).Adj x y}

/-- Definitional unfolding of `desc`. -/
lemma desc_def (G : Digraph V) (x : V) : desc G x = {y : V | (tcl G).Adj x y} := by rfl

/-- Membership in `desc G x`. -/
@[simp, grind =] theorem mem_desc_iff {G : Digraph V} {x y : V} :
    y ∈ desc G x ↔ (tcl G).Adj x y := by rfl

end FlowReductionDefs

end Papers.arxiv_1710_04333
