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

public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation

/-!
# Digraph Operations, Simple-Graph Bridges, and Complement Linearizations

Foundational directed-graph operations, orientation and transitivity closures, and
order-dimension-two complement-linearization theorems for `arXiv:1710.04333v1` under standard Lean
axioms, built on `Digraph` and `SimpleGraph`:
1. Converse and undirected closure: `invEdge`, `invGraph`, `IsUndirected`, `ucl`, `uclSimpleGraph`.
2. Complements: `complGraph`, `ucmp`, and `ucmpSimpleGraph`.
3. Maximal orientations: `IsOrientedGraph`, `IsOrientationGraph`, `isOrientationGraph_iff_forall`,
   and `isOrientationGraph_iff_isOrientationOf`.
4. Transitive closure and complement: `IsSimpleTransitive`, `tcl`, `tcl_adj_iff`, `ucc`,
   `uccSimpleGraph`.
5. Transitive orientations and two-linear-order intersection: `IsTransitiveOrientationGraph`,
   `IsTransitivelyOrientable`, `isTournament_tcl_sup_orientation`,
   `isTransitive_tcl_sup_orientation`, `tcl_eq_inf_linearizations`, `exists_linearOrders_tcl_iff`.

## Source correspondence

- `md_transitive.tex`:
  - Definition 1(i)–(v) (`md_transitive.tex:94-108`): `invEdge`, `invGraph`, `IsUndirected`, `ucl`,
    `complGraph`, `ucmp`, `IsOrientedGraph`, `IsOrientationGraph`, `IsSimpleTransitive`, `tcl`,
    `ucc`.
  - Section 1.2 (`\label{S:TO}`, `md_transitive.tex:239-248`): `IsTransitiveOrientationGraph`,
    `IsTransitivelyOrientable`, `isTournament_tcl_sup_orientation`,
    `isTournament_tcl_sup_invGraph_orientation`, `isTransitive_tcl_sup_orientation`,
    `isTransitive_tcl_sup_invGraph_orientation`, `tcl_eq_inf_linearizations`,
    `exists_linearOrders_tcl_iff`.
-/

public section
namespace Papers.arxiv_1710_04333
open Digraph Relation SimpleGraph

section GraphOperations
variable {V : Type*}

/-! ### 1. Inverse and Undirected Closure -/

/-- The converse ordered pair `(b, a)` of a directed arc `e = (a, b)`. -/
def invEdge (e : V × V) : V × V := (e.2, e.1)
/-- Definitional unfolding of `invEdge`. -/
lemma invEdge_def (e : V × V) : invEdge e = (e.2, e.1) := by rfl
/-- First coordinate of `invEdge e`. -/
@[simp] theorem invEdge_fst (e : V × V) : (invEdge e).1 = e.2 := by rfl
/-- Second coordinate of `invEdge e`. -/
@[simp] theorem invEdge_snd (e : V × V) : (invEdge e).2 = e.1 := by rfl
/-- Evaluation of `invEdge` on an explicit pair `(a, b)`. -/
@[simp] theorem invEdge_mk (a b : V) : invEdge (a, b) = (b, a) := by rfl
/-- Applying `invEdge` twice recovers the original ordered pair. -/
@[simp] theorem invEdge_invEdge (e : V × V) : invEdge (invEdge e) = e := by rfl
/-- Compatibility of `invEdge` with `Prod.swap`. -/
theorem invEdge_eq_swap (e : V × V) : invEdge e = e.swap := by rfl

/-- The inverse digraph `G⁻¹` obtained by reversing all directed arcs of `G`. -/
def invGraph (G : Digraph V) : Digraph V := G.reverse
/-- Definitional unfolding of `invGraph`. -/
lemma invGraph_def (G : Digraph V) : invGraph G = G.reverse := by rfl
/-- Adjacency in `invGraph G` reverses the endpoints of `G`. -/
@[simp, grind =] theorem invGraph_adj (G : Digraph V) (u v : V) :
    (invGraph G).Adj u v ↔ G.Adj v u := by rfl
/-- Taking `invGraph` twice is the identity on digraphs. -/
@[simp] theorem invGraph_invGraph (G : Digraph V) : invGraph (invGraph G) = G := by rfl
/-- Arc reversal distributes over binary suprema of digraphs. -/
@[simp] theorem invGraph_sup (G₁ G₂ : Digraph V) :
    invGraph (G₁ ⊔ G₂) = invGraph G₁ ⊔ invGraph G₂ := by rfl
/-- Arc reversal distributes over binary infima of digraphs. -/
@[simp] theorem invGraph_inf (G₁ G₂ : Digraph V) :
    invGraph (G₁ ⊓ G₂) = invGraph G₁ ⊓ invGraph G₂ := by rfl
/-- Arc reversal preserves and reflects spanning subdigraph inclusion. -/
@[simp] theorem invGraph_le_invGraph_iff {G₁ G₂ : Digraph V} :
    invGraph G₁ ≤ invGraph G₂ ↔ G₁ ≤ G₂ := reverse_le_reverse_iff

/-- A digraph `G` is undirected when it coincides with its arc-reversed digraph `invGraph G`. -/
def IsUndirected (G : Digraph V) : Prop := invGraph G = G
/-- Definitional unfolding of `IsUndirected`. -/
lemma isUndirected_def (G : Digraph V) : IsUndirected G = (invGraph G = G) := by rfl
/-- Equivalence between `IsUndirected G` and symmetry of `G.Adj`. -/
@[grind =] theorem isUndirected_iff {G : Digraph V} : IsUndirected G ↔ G.IsSymmetric :=
  G.isSymmetric_iff_reverse_eq.symm
/-- In an undirected digraph, adjacency is symmetric. -/
theorem IsUndirected.symm {G : Digraph V} (h : IsUndirected G) {u v : V} (huv : G.Adj u v) :
    G.Adj v u := isUndirected_iff.mp h huv
/-- Symmetry equivalence of adjacency in an undirected digraph. -/
theorem IsUndirected.adj_comm {G : Digraph V} (h : IsUndirected G) (u v : V) :
    G.Adj u v ↔ G.Adj v u := ⟨h.symm, h.symm⟩
/-- Every bidirected simple graph `H.toDigraph` is undirected. -/
theorem isUndirected_toDigraph (H : SimpleGraph V) : IsUndirected H.toDigraph :=
  isUndirected_iff.mpr H.isSymmetric_toDigraph

/-- The undirected closure `ucl G = G ⊔ invGraph G` of a digraph `G`. -/
def ucl (G : Digraph V) : Digraph V := G ⊔ invGraph G
/-- Definitional unfolding of `ucl`. -/
lemma ucl_def (G : Digraph V) : ucl G = G ⊔ invGraph G := by rfl
/-- Adjacency in `ucl G` holds when `G` has an arc in either direction. -/
@[simp, grind =] theorem ucl_adj (G : Digraph V) (u v : V) :
    (ucl G).Adj u v ↔ G.Adj u v ∨ G.Adj v u := by rfl
/-- The undirected closure `ucl G` is always undirected. -/
theorem isUndirected_ucl (G : Digraph V) : IsUndirected (ucl G) := by
  ext u v; simp [ucl_def, or_comm]
/-- Every digraph is a spanning subdigraph of its undirected closure. -/
theorem le_ucl (G : Digraph V) : G ≤ ucl G := le_sup_left
/-- Undirected closure is monotone with respect to spanning subdigraph inclusion. -/
theorem ucl_mono : Monotone (ucl (V := V)) := fun _ _ h _ _ hadj ↦ hadj.imp (@h _ _) (@h _ _)
/-- Undirected closure is idempotent. -/
@[simp] theorem ucl_idem (G : Digraph V) : ucl (ucl G) = ucl G := by ext u v; simp [or_comm]
/-- Undirected closure preserves and reflects looplessness. -/
@[simp] theorem isLoopless_ucl_iff {G : Digraph V} : (ucl G).IsLoopless ↔ G.IsLoopless := by
  simp [Digraph.isLoopless_iff]
/-- A digraph equals its undirected closure if and only if it is undirected. -/
theorem ucl_eq_self_iff_isUndirected {G : Digraph V} : ucl G = G ↔ IsUndirected G := by
  refine ⟨fun h ↦ h ▸ isUndirected_ucl G, fun h ↦ ?_⟩; rw [ucl_def, h, sup_idem]

/-- The inclusive underlying simple graph associated with `ucl G`. -/
def uclSimpleGraph (G : Digraph V) : SimpleGraph V := G.toSimpleGraphInclusive
/-- Definitional unfolding of `uclSimpleGraph`. -/
lemma uclSimpleGraph_def (G : Digraph V) : uclSimpleGraph G = G.toSimpleGraphInclusive := by rfl
/-- Adjacency in `uclSimpleGraph G` holds between distinct vertices joined in either direction. -/
@[simp, grind =] theorem uclSimpleGraph_adj (G : Digraph V) (u v : V) :
    (uclSimpleGraph G).Adj u v ↔ u ≠ v ∧ (G.Adj u v ∨ G.Adj v u) := by
  simp [uclSimpleGraph_def, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
/-- Recovering a simple graph `H` from its bidirected digraph via `uclSimpleGraph`. -/
@[simp] theorem uclSimpleGraph_toDigraph (H : SimpleGraph V) : uclSimpleGraph H.toDigraph = H :=
  H.toSimpleGraphInclusive_toDigraph
/-- Bidirecting `uclSimpleGraph G` yields the loopless truncation of `ucl G`. -/
theorem toDigraph_uclSimpleGraph (G : Digraph V) :
    (uclSimpleGraph G).toDigraph = (ucl G).loopless := by ext u v; simp [and_comm]
/-- For a loopless digraph `G`, bidirecting `uclSimpleGraph G` equals `ucl G`. -/
theorem IsLoopless.toDigraph_uclSimpleGraph {G : Digraph V} (hG : G.IsLoopless) :
    (uclSimpleGraph G).toDigraph = ucl G := by
  rw [Papers.arxiv_1710_04333.toDigraph_uclSimpleGraph,
    isLoopless_iff_loopless_eq.mp (isLoopless_ucl_iff.mpr hG)]

/-! ### 2. Complement and Undirected Complement -/

/-- The off-diagonal complement `complGraph G` containing all distinct non-arcs of `G`. -/
def complGraph (G : Digraph V) : Digraph V := Gᶜ.loopless
/-- Definitional unfolding of `complGraph`. -/
lemma complGraph_def (G : Digraph V) : complGraph G = Gᶜ.loopless := by rfl
/-- Adjacency in `complGraph G` holds for distinct vertices with `¬ G.Adj a b`. -/
@[simp, grind =] theorem complGraph_adj (G : Digraph V) (a b : V) :
    (complGraph G).Adj a b ↔ a ≠ b ∧ ¬ G.Adj a b := by simp [complGraph_def, and_comm]
/-- The off-diagonal complement `complGraph G` is always loopless. -/
@[simp] theorem isLoopless_complGraph (G : Digraph V) : (complGraph G).IsLoopless :=
  isLoopless_loopless Gᶜ
/-- Off-diagonal complementation is involutive on loopless digraphs. -/
theorem complGraph_complGraph_of_isLoopless {G : Digraph V} (hG : G.IsLoopless) :
    complGraph (complGraph G) = G := by
  ext a b; simp only [complGraph_adj, not_and, Classical.not_not]
  exact ⟨fun ⟨hne, h⟩ ↦ h hne, fun hab ↦ ⟨hG.ne_of_adj hab, fun _ ↦ hab⟩⟩
/-- Off-diagonal complementation reverses spanning subdigraph inclusion. -/
theorem complGraph_anti : Antitone (complGraph (V := V)) := by
  intro G₁ G₂ h a b hab; rw [complGraph_adj] at hab ⊢; exact ⟨hab.1, fun h₁ ↦ hab.2 (h h₁)⟩

/-- The undirected complement `ucmp G = complGraph (ucl G)` of a digraph `G`. -/
def ucmp (G : Digraph V) : Digraph V := complGraph (ucl G)
/-- Definitional unfolding of `ucmp`. -/
lemma ucmp_def (G : Digraph V) : ucmp G = complGraph (ucl G) := by rfl
/-- Adjacency in `ucmp G` holds between distinct vertices with no arc in either direction in `G`. -/
@[simp, grind =] theorem ucmp_adj (G : Digraph V) (a b : V) :
    (ucmp G).Adj a b ↔ a ≠ b ∧ ¬ G.Adj a b ∧ ¬ G.Adj b a := by simp [ucmp_def, not_or]
/-- The undirected complement `ucmp G` is always loopless. -/
@[simp] theorem isLoopless_ucmp (G : Digraph V) : (ucmp G).IsLoopless := isLoopless_complGraph _
/-- The undirected complement `ucmp G` is always undirected. -/
theorem isUndirected_ucmp (G : Digraph V) : IsUndirected (ucmp G) := by
  rw [isUndirected_def]; ext a b; simp only [invGraph_adj, ucmp_adj, ne_comm]; tauto
/-- Undirected complementation reverses spanning subdigraph inclusion. -/
theorem ucmp_anti : Antitone (ucmp (V := V)) := fun _ _ h ↦ complGraph_anti (ucl_mono h)

/-- The simple-graph complement `(uclSimpleGraph G)ᶜ` corresponding to `ucmp G`. -/
def ucmpSimpleGraph (G : Digraph V) : SimpleGraph V := (uclSimpleGraph G)ᶜ
/-- Definitional unfolding of `ucmpSimpleGraph`. -/
lemma ucmpSimpleGraph_def (G : Digraph V) : ucmpSimpleGraph G = (uclSimpleGraph G)ᶜ := by rfl
/-- Adjacency in `ucmpSimpleGraph G` holds for distinct vertices nonadjacent in both directions. -/
@[simp, grind =] theorem ucmpSimpleGraph_adj (G : Digraph V) (a b : V) :
    (ucmpSimpleGraph G).Adj a b ↔ a ≠ b ∧ ¬ G.Adj a b ∧ ¬ G.Adj b a := by
  simp only [ucmpSimpleGraph_def, SimpleGraph.compl_adj, uclSimpleGraph_adj, not_and, not_or]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, h hne⟩, fun ⟨hne, h⟩ ↦ ⟨hne, fun _ ↦ h⟩⟩
/-- Bidirecting `ucmpSimpleGraph G` equals `ucmp G`. -/
@[simp] theorem toDigraph_ucmpSimpleGraph (G : Digraph V) :
    (ucmpSimpleGraph G).toDigraph = ucmp G := by ext a b; simp
/-- Taking the underlying simple graph of `ucmp G` recovers `ucmpSimpleGraph G`. -/
@[simp] theorem uclSimpleGraph_ucmp (G : Digraph V) :
    uclSimpleGraph (ucmp G) = ucmpSimpleGraph G := by
  rw [← toDigraph_ucmpSimpleGraph, uclSimpleGraph_toDigraph]

/-! ### 3. Oriented Digraphs and Maximal Orientations -/

/-- A digraph `G` is oriented when `G` and `invGraph G` share no arcs (`G ⊓ invGraph G = ⊥`). -/
def IsOrientedGraph (G : Digraph V) : Prop := G ⊓ invGraph G = ⊥
/-- Definitional unfolding of `IsOrientedGraph`. -/
lemma isOrientedGraph_def (G : Digraph V) : IsOrientedGraph G = (G ⊓ invGraph G = ⊥) := by rfl
/-- Equivalence between `IsOrientedGraph G` and asymmetry `G.IsOriented`. -/
@[grind =] theorem isOrientedGraph_iff {G : Digraph V} : IsOrientedGraph G ↔ G.IsOriented :=
  G.isOriented_iff_inf_reverse_eq_bot.symm
/-- Every oriented digraph is loopless. -/
theorem IsOrientedGraph.isLoopless {G : Digraph V} (h : IsOrientedGraph G) : G.IsLoopless :=
  (isOrientedGraph_iff.mp h).isLoopless

/-- A maximal oriented spanning subdigraph `G'` of `G`. -/
def IsOrientationGraph (G' G : Digraph V) : Prop :=
  Maximal (fun H : Digraph V ↦ H ≤ G ∧ IsOrientedGraph H) G'
/-- Definitional unfolding of `IsOrientationGraph`. -/
lemma isOrientationGraph_def (G' G : Digraph V) :
    IsOrientationGraph G' G = Maximal (fun H : Digraph V ↦ H ≤ G ∧ IsOrientedGraph H) G' := by rfl

/-- Explicit arc-by-arc characterization of maximal oriented subdigraphs of an arbitrary digraph
`G`: `G' ≤ G`, `G'` is oriented, and every off-diagonal arc `(u, v)` of `G` with `¬ G'.Adj v u`
belongs to `G'`. -/
theorem isOrientationGraph_iff_forall {G' G : Digraph V} :
    IsOrientationGraph G' G ↔
      G' ≤ G ∧ G'.IsOriented ∧ ∀ ⦃u v : V⦄, u ≠ v → G.Adj u v → ¬ G'.Adj v u → G'.Adj u v := by
  rw [isOrientationGraph_def]
  refine ⟨fun hmax ↦ ⟨hmax.prop.1, isOrientedGraph_iff.mp hmax.prop.2, fun u v hne huv hnvu ↦ ?_⟩,
    fun ⟨hle, hor, hall⟩ ↦ ⟨⟨hle, isOrientedGraph_iff.mpr hor⟩, ?_⟩⟩
  · let H : Digraph V := ⟨fun x y ↦ G'.Adj x y ∨ (x = u ∧ y = v)⟩
    have hHor : IsOrientedGraph H := by
      rw [isOrientedGraph_iff]; rintro x y (hxy | ⟨rfl, rfl⟩) (hyx | ⟨hyu, hxv⟩)
      exacts [(isOrientedGraph_iff.mp hmax.prop.2).not_adj_symm hxy hyx,
        hnvu (hyu ▸ hxv ▸ hxy), hnvu hyx, hne hyu.symm]
    have hHG : H ≤ G := by rintro x y (hxy | ⟨rfl, rfl⟩); exacts [hmax.prop.1 hxy, huv]
    exact hmax.le_of_ge ⟨hHG, hHor⟩ (fun _ _ h ↦ .inl h) (.inr ⟨rfl, rfl⟩)
  · intro H ⟨hHG, hHor⟩ hG'H x y hHxy
    have horH : H.IsOriented := isOrientedGraph_iff.mp hHor
    exact hall (horH.isLoopless.ne_of_adj hHxy) (hHG hHxy)
      (fun hG'yx ↦ horH.not_adj_symm hHxy (hG'H hG'yx))
/-- Reversing both `G'` and `G` preserves and reflects `IsOrientationGraph`. -/
@[simp] theorem isOrientationGraph_invGraph_invGraph_iff {G' G : Digraph V} :
    IsOrientationGraph (invGraph G') (invGraph G) ↔ IsOrientationGraph G' G := by
  simp only [isOrientationGraph_iff_forall, invGraph_def, reverse_le_reverse_iff,
    isOriented_reverse_iff, reverse_adj]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h u v hne ↦ @h v u hne.symm, fun h u v hne ↦ @h v u hne.symm⟩
/-- Reversing `G'` preserves `IsOrientationGraph` whenever `G` is undirected. -/
theorem IsOrientationGraph.invGraph {G' G : Digraph V} (h : IsOrientationGraph G' G)
    (hu : IsUndirected G) : IsOrientationGraph (invGraph G') G := by
  rw [← hu]; exact isOrientationGraph_invGraph_invGraph_iff.mpr h

/-- Canonical bridge between `IsOrientationGraph` on `H.toDigraph` and `H.IsOrientationOf`. -/
theorem isOrientationGraph_toDigraph_iff {G' : Digraph V} {H : SimpleGraph V} :
    IsOrientationGraph G' H.toDigraph ↔ G'.IsOrientationOf H := by
  rw [isOrientationGraph_iff_forall, isOrientationOf_iff]
  refine ⟨fun ⟨hle, hor, hall⟩ ↦ ⟨hor, ?_⟩, fun ⟨hor, heq⟩ ↦ ⟨?_, hor, ?_⟩⟩
  · ext u v; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun huv ↦ hle huv) (fun hvu ↦ (hle hvu).symm), fun huv ↦ ?_⟩
    by_cases hvu : G'.Adj v u
    exacts [⟨huv.ne, .inr hvu⟩, ⟨huv.ne, .inl (hall huv.ne huv hvu)⟩]
  · intro u v huv; rw [← heq]; exact ⟨hor.isLoopless.ne_of_adj huv, .inl huv⟩
  · intro u v _ huv hnvu
    rw [SimpleGraph.toDigraph_adj, ← heq] at huv; exact huv.2.resolve_right hnvu
/-- On loopless undirected `G`, `IsOrientationGraph G' G` coincides with
`G'.IsOrientationOf (uclSimpleGraph G)`. -/
theorem isOrientationGraph_iff_isOrientationOf {G' G : Digraph V} (hl : G.IsLoopless)
    (hu : IsUndirected G) : IsOrientationGraph G' G ↔ G'.IsOrientationOf (uclSimpleGraph G) := by
  have hG : (uclSimpleGraph G).toDigraph = G :=
    (IsLoopless.toDigraph_uclSimpleGraph hl).trans (ucl_eq_self_iff_isUndirected.mpr hu)
  rw [← isOrientationGraph_toDigraph_iff, hG]

/-! ### 4. Off-Diagonal Transitivity, Transitive Closure, and Complement Closure -/

/-- Off-diagonal transitivity: for all arcs `(a, b)` and `(b, c)` with `a ≠ c`, `(a, c)` is an arc.
-/
def IsSimpleTransitive (G : Digraph V) : Prop :=
  ∀ ⦃a b c : V⦄, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c
/-- Definitional unfolding of `IsSimpleTransitive`. -/
lemma isSimpleTransitive_def (G : Digraph V) :
    IsSimpleTransitive G = ∀ ⦃a b c : V⦄, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c := by rfl
/-- Equivalence unfolding `IsSimpleTransitive`. -/
@[grind =] theorem isSimpleTransitive_iff {G : Digraph V} :
    IsSimpleTransitive G ↔ ∀ ⦃a b c : V⦄, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c := by rfl
/-- Full transitivity implies off-diagonal transitivity `IsSimpleTransitive`. -/
theorem IsTransitive.isSimpleTransitive {G : Digraph V} (h : G.IsTransitive) :
    IsSimpleTransitive G := fun _ _ _ hab hbc _ ↦ h hab hbc
/-- On an oriented digraph, `IsSimpleTransitive G` is equivalent to `G.IsTransitive`. -/
theorem IsOriented.isSimpleTransitive_iff_isTransitive {G : Digraph V} (hG : G.IsOriented) :
    IsSimpleTransitive G ↔ G.IsTransitive :=
  ⟨fun hs _ _ _ hab hbc ↦ hs hab hbc (fun heq ↦ hG.not_adj_symm hab (heq ▸ hbc)),
    IsTransitive.isSimpleTransitive⟩
/-- Arc reversal preserves and reflects `IsSimpleTransitive`. -/
@[simp] theorem isSimpleTransitive_invGraph_iff {G : Digraph V} :
    IsSimpleTransitive (invGraph G) ↔ IsSimpleTransitive G :=
  ⟨fun h _ _ _ hab hbc hac ↦ h hbc hab hac.symm, fun h _ _ _ hab hbc hac ↦ h hbc hab hac.symm⟩

/-- The transitive closure `tcl G` as the least off-diagonally transitive superdigraph of `G`. -/
def tcl (G : Digraph V) : Digraph V := sInf {H : Digraph V | G ≤ H ∧ IsSimpleTransitive H}
/-- Definitional unfolding of `tcl`. -/
lemma tcl_def (G : Digraph V) :
    tcl G = sInf {H : Digraph V | G ≤ H ∧ IsSimpleTransitive H} := by rfl
/-- Every digraph is a spanning subdigraph of its transitive closure `tcl G`. -/
theorem le_tcl (G : Digraph V) : G ≤ tcl G := by
  intro u v huv; rw [tcl_def, Digraph.sInf_adj]; exact fun _ hH ↦ hH.1 huv
/-- The transitive closure `tcl G` is off-diagonally transitive. -/
theorem isSimpleTransitive_tcl (G : Digraph V) : IsSimpleTransitive (tcl G) := by
  intro a b c hab hbc hac; rw [tcl_def, Digraph.sInf_adj] at hab hbc ⊢
  exact fun H hH ↦ hH.2 (hab H hH) (hbc H hH) hac
/-- Minimality of `tcl G` among off-diagonally transitive superdigraphs of `G`. -/
theorem tcl_minimal {G H : Digraph V} (hGH : G ≤ H) (hH : IsSimpleTransitive H) : tcl G ≤ H := by
  intro a b hab; rw [tcl_def, Digraph.sInf_adj] at hab; exact hab H ⟨hGH, hH⟩
/-- Monotonicity of `tcl` under spanning subdigraph inclusion. -/
theorem tcl_mono : Monotone (tcl (V := V)) :=
  fun _ G₂ h ↦ tcl_minimal (h.trans (le_tcl G₂)) (isSimpleTransitive_tcl G₂)
/-- Idempotence of `tcl`. -/
@[simp] theorem tcl_idem (G : Digraph V) : tcl (tcl G) = tcl G :=
  le_antisymm (tcl_minimal le_rfl (isSimpleTransitive_tcl G)) (le_tcl (tcl G))

private theorem adj_of_transGen_of_isSimpleTransitive {G H : Digraph V} (hGH : G ≤ H)
    (hH : IsSimpleTransitive H) {a c : V} (hac : TransGen G.Adj a c) (hne : a ≠ c) : H.Adj a c := by
  induction hac with
  | single hac => exact hGH hac
  | @tail b c _ hbc ih =>
    rcases eq_or_ne a b with rfl | hab_ne
    exacts [hGH hbc, hH (ih hab_ne) (hGH hbc) hne]

/-- Exact reachability characterization of `tcl G`: `(tcl G).Adj a c` holds if and only if
`G.Adj a c` or `a ≠ c ∧ TransGen G.Adj a c`. -/
theorem tcl_adj_iff (G : Digraph V) (a c : V) :
    (tcl G).Adj a c ↔ G.Adj a c ∨ (a ≠ c ∧ TransGen G.Adj a c) := by
  refine ⟨fun hac ↦ ?_, fun h ↦ ?_⟩
  · let K : Digraph V := ⟨fun x z ↦ G.Adj x z ∨ (x ≠ z ∧ TransGen G.Adj x z)⟩
    have hK : IsSimpleTransitive K := fun _ _ _ hxy hyz hxz ↦
      .inr ⟨hxz, (hxy.elim .single And.right).trans (hyz.elim .single And.right)⟩
    exact tcl_minimal (H := K) (fun _ _ hxz ↦ .inl hxz) hK hac
  · rw [tcl_def, Digraph.sInf_adj]; rintro H ⟨hGH, hH⟩
    exact h.elim (fun hac ↦ hGH hac) fun ⟨hne, hac⟩ ↦
      adj_of_transGen_of_isSimpleTransitive hGH hH hac hne
/-- Between distinct vertices `a ≠ c`, adjacency in `tcl G` equals `TransGen G.Adj a c`. -/
theorem tcl_adj_iff_of_ne (G : Digraph V) {a c : V} (hne : a ≠ c) :
    (tcl G).Adj a c ↔ TransGen G.Adj a c := by
  rw [tcl_adj_iff]; exact ⟨fun h ↦ h.elim .single And.right, fun h ↦ .inr ⟨hne, h⟩⟩
/-- For loopless `G`, `(tcl G).Adj a c` holds iff `a ≠ c ∧ TransGen G.Adj a c`. -/
theorem IsLoopless.tcl_adj_iff {G : Digraph V} (hG : G.IsLoopless) (a c : V) :
    (tcl G).Adj a c ↔ a ≠ c ∧ TransGen G.Adj a c := by
  rw [Papers.arxiv_1710_04333.tcl_adj_iff]
  exact ⟨fun h ↦ h.elim (fun hac ↦ ⟨hG.ne_of_adj hac, .single hac⟩) id, .inr⟩
/-- Transitive closure preserves and reflects looplessness. -/
@[simp] theorem isLoopless_tcl_iff {G : Digraph V} : (tcl G).IsLoopless ↔ G.IsLoopless := by
  simp [Digraph.isLoopless_iff, tcl_adj_iff]
/-- Positive-length reachability in `tcl G` coincides with positive-length reachability in `G`. -/
@[simp] theorem transGen_tcl_iff {G : Digraph V} {a c : V} :
    TransGen (tcl G).Adj a c ↔ TransGen G.Adj a c := by
  refine ⟨fun h ↦ ?_, TransGen.mono (le_tcl G) a c⟩
  induction h with
  | single hstep => exact ((tcl_adj_iff G _ _).mp hstep).elim .single And.right
  | tail _ hstep ih => exact ih.trans (((tcl_adj_iff G _ _).mp hstep).elim .single And.right)
/-- Transitive closure preserves and reflects acyclicity. -/
@[simp] theorem isAcyclic_tcl_iff {G : Digraph V} : (tcl G).IsAcyclic ↔ G.IsAcyclic := by
  simp [Digraph.isAcyclic_iff]
/-- On an acyclic digraph `G`, `tcl G` is fully transitive (`Digraph.IsTransitive`). -/
theorem IsAcyclic.isTransitive_tcl {G : Digraph V} (hG : G.IsAcyclic) : (tcl G).IsTransitive :=
  (IsOriented.isSimpleTransitive_iff_isTransitive
    (isAcyclic_tcl_iff.mpr hG).isOriented).mp (isSimpleTransitive_tcl G)
/-- On an acyclic digraph `G`, adjacency in `tcl G` is equivalent to `TransGen G.Adj`. -/
theorem IsAcyclic.tcl_adj_iff {G : Digraph V} (hG : G.IsAcyclic) (a c : V) :
    (tcl G).Adj a c ↔ TransGen G.Adj a c := by
  rw [IsLoopless.tcl_adj_iff hG.isLoopless]
  exact ⟨And.right, fun hac ↦ ⟨hG.ne_of_transGen hac, hac⟩⟩

/-- The undirected complement of the transitive closure `ucc G = ucmp (tcl G)`. -/
def ucc (G : Digraph V) : Digraph V := ucmp (tcl G)
/-- Definitional unfolding of `ucc`. -/
lemma ucc_def (G : Digraph V) : ucc G = ucmp (tcl G) := by rfl
/-- The simple graph `uccSimpleGraph G = ucmpSimpleGraph (tcl G)` corresponding to `ucc G`. -/
def uccSimpleGraph (G : Digraph V) : SimpleGraph V := ucmpSimpleGraph (tcl G)
/-- Definitional unfolding of `uccSimpleGraph`. -/
lemma uccSimpleGraph_def (G : Digraph V) : uccSimpleGraph G = ucmpSimpleGraph (tcl G) := by rfl
/-- Bidirecting `uccSimpleGraph G` equals `ucc G`. -/
@[simp] theorem toDigraph_uccSimpleGraph (G : Digraph V) :
    (uccSimpleGraph G).toDigraph = ucc G := by
  rw [ucc_def, uccSimpleGraph_def, toDigraph_ucmpSimpleGraph]
/-- Taking `uclSimpleGraph` of `ucc G` recovers `uccSimpleGraph G`. -/
@[simp] theorem uclSimpleGraph_ucc (G : Digraph V) :
    uclSimpleGraph (ucc G) = uccSimpleGraph G := by
  rw [ucc_def, uccSimpleGraph_def, uclSimpleGraph_ucmp]
/-- Adjacency in `ucc G` holds between distinct vertices incomparable in `tcl G`. -/
@[simp, grind =] theorem ucc_adj (G : Digraph V) (a b : V) :
    (ucc G).Adj a b ↔ a ≠ b ∧ ¬ (tcl G).Adj a b ∧ ¬ (tcl G).Adj b a := by simp [ucc_def]
/-- Adjacency in `uccSimpleGraph G` holds between distinct vertices incomparable in `tcl G`. -/
@[simp, grind =] theorem uccSimpleGraph_adj (G : Digraph V) (a b : V) :
    (uccSimpleGraph G).Adj a b ↔ a ≠ b ∧ ¬ (tcl G).Adj a b ∧ ¬ (tcl G).Adj b a := by
  simp [uccSimpleGraph_def]
/-- Reachability characterization of adjacency in `ucc G`. -/
theorem ucc_adj_iff_not_transGen (G : Digraph V) (a b : V) :
    (ucc G).Adj a b ↔ a ≠ b ∧ ¬ TransGen G.Adj a b ∧ ¬ TransGen G.Adj b a := by
  rw [ucc_adj]; refine and_congr_right fun hne ↦ ?_
  rw [tcl_adj_iff_of_ne G hne, tcl_adj_iff_of_ne G hne.symm]
/-- The complement `ucc G` is always loopless. -/
@[simp] theorem isLoopless_ucc (G : Digraph V) : (ucc G).IsLoopless := isLoopless_ucmp (tcl G)
/-- The complement `ucc G` is always undirected. -/
theorem isUndirected_ucc (G : Digraph V) : IsUndirected (ucc G) := isUndirected_ucmp (tcl G)
/-- Every arc of `ucc G` is an arc of `ucmp G`. -/
theorem ucc_le_ucmp (G : Digraph V) : ucc G ≤ ucmp G := ucmp_anti (le_tcl G)
/-- Subgraph inclusion `uccSimpleGraph G ≤ ucmpSimpleGraph G`. -/
theorem uccSimpleGraph_le_ucmpSimpleGraph (G : Digraph V) :
    uccSimpleGraph G ≤ ucmpSimpleGraph G := by
  rw [← SimpleGraph.toDigraph_le_toDigraph_iff, toDigraph_uccSimpleGraph, toDigraph_ucmpSimpleGraph]
  exact ucc_le_ucmp G

/-! ### 5. Transitive Orientability and Two-Linear-Order Representation -/

/-- A maximal oriented subdigraph `O` of `G` that is off-diagonally transitive. -/
def IsTransitiveOrientationGraph (O G : Digraph V) : Prop :=
  IsOrientationGraph O G ∧ IsSimpleTransitive O
/-- Definitional unfolding of `IsTransitiveOrientationGraph`. -/
lemma isTransitiveOrientationGraph_def (O G : Digraph V) :
    IsTransitiveOrientationGraph O G = (IsOrientationGraph O G ∧ IsSimpleTransitive O) := by rfl
/-- Underlying maximal orientation of a transitive orientation. -/
theorem IsTransitiveOrientationGraph.isOrientationGraph {O G : Digraph V}
    (h : IsTransitiveOrientationGraph O G) : IsOrientationGraph O G := h.1
/-- Spanning-subdigraph bound `O ≤ G` for a transitive orientation `O` of `G`. -/
theorem IsTransitiveOrientationGraph.le {O G : Digraph V}
    (h : IsTransitiveOrientationGraph O G) : O ≤ G := by
  rw [isTransitiveOrientationGraph_def, isOrientationGraph_def] at h; exact h.1.prop.1
/-- Every transitive orientation `O` is oriented (`Digraph.IsOriented`). -/
theorem IsTransitiveOrientationGraph.isOriented {O G : Digraph V}
    (h : IsTransitiveOrientationGraph O G) : O.IsOriented := by
  rw [isTransitiveOrientationGraph_def, isOrientationGraph_def] at h
  exact isOrientedGraph_iff.mp h.1.prop.2
/-- Every transitive orientation `O` is loopless. -/
theorem IsTransitiveOrientationGraph.isLoopless {O G : Digraph V}
    (h : IsTransitiveOrientationGraph O G) : O.IsLoopless := h.isOriented.isLoopless
/-- Every transitive orientation `O` is fully transitive (`Digraph.IsTransitive`). -/
theorem IsTransitiveOrientationGraph.isTransitive {O G : Digraph V}
    (h : IsTransitiveOrientationGraph O G) : O.IsTransitive :=
  (IsOriented.isSimpleTransitive_iff_isTransitive h.isOriented).mp h.2
/-- Reversing `O` preserves `IsTransitiveOrientationGraph` on any undirected digraph `G`. -/
theorem IsTransitiveOrientationGraph.invGraph {O G : Digraph V}
    (h : IsTransitiveOrientationGraph O G) (hu : IsUndirected G) :
    IsTransitiveOrientationGraph (invGraph O) G :=
  ⟨h.1.invGraph hu, isSimpleTransitive_invGraph_iff.mpr h.2⟩

/-- Bridge between `IsTransitiveOrientationGraph` and `Digraph.IsTransitiveOrientationOf`. -/
theorem isTransitiveOrientationGraph_toDigraph_iff {O : Digraph V} {H : SimpleGraph V} :
    IsTransitiveOrientationGraph O H.toDigraph ↔ O.IsTransitiveOrientationOf H := by
  rw [isTransitiveOrientationGraph_def, isOrientationGraph_toDigraph_iff,
    isTransitiveOrientationOf_iff]
  exact and_congr_right fun hO ↦ IsOriented.isSimpleTransitive_iff_isTransitive hO.isOriented
/-- On loopless undirected `G`, `IsTransitiveOrientationGraph O G` coincides with
`O.IsTransitiveOrientationOf (uclSimpleGraph G)`. -/
theorem isTransitiveOrientationGraph_iff_isTransitiveOrientationOf {O G : Digraph V}
    (hl : G.IsLoopless) (hu : IsUndirected G) :
    IsTransitiveOrientationGraph O G ↔ O.IsTransitiveOrientationOf (uclSimpleGraph G) := by
  rw [isTransitiveOrientationGraph_def, isOrientationGraph_iff_isOrientationOf hl hu,
    isTransitiveOrientationOf_iff]
  exact and_congr_right fun hO ↦ IsOriented.isSimpleTransitive_iff_isTransitive hO.isOriented

/-- A digraph `G` is transitively orientable if it admits a transitive orientation `O`. -/
def IsTransitivelyOrientable (G : Digraph V) : Prop := ∃ O, IsTransitiveOrientationGraph O G
/-- Definitional unfolding of `IsTransitivelyOrientable`. -/
lemma isTransitivelyOrientable_def (G : Digraph V) :
    IsTransitivelyOrientable G = ∃ O, IsTransitiveOrientationGraph O G := by rfl
/-- Comparability-graph characterization of `IsTransitivelyOrientable` on loopless undirected `G`.
-/
theorem isTransitivelyOrientable_iff_isComparabilityGraph {G : Digraph V}
    (hl : G.IsLoopless) (hu : IsUndirected G) :
    IsTransitivelyOrientable G ↔ (uclSimpleGraph G).IsComparabilityGraph := by
  simp_rw [isTransitivelyOrientable_def,
    isTransitiveOrientationGraph_iff_isTransitiveOrientationOf hl hu,
    SimpleGraph.isComparabilityGraph_iff]
/-- `ucmp G` is transitively orientable iff `ucmpSimpleGraph G` is a comparability graph. -/
@[simp] theorem isTransitivelyOrientable_ucmp_iff {G : Digraph V} :
    IsTransitivelyOrientable (ucmp G) ↔ (ucmpSimpleGraph G).IsComparabilityGraph := by
  rw [isTransitivelyOrientable_iff_isComparabilityGraph (isLoopless_ucmp G) (isUndirected_ucmp G),
    uclSimpleGraph_ucmp]
/-- `ucc G` is transitively orientable iff `uccSimpleGraph G` is a comparability graph. -/
@[simp] theorem isTransitivelyOrientable_ucc_iff {G : Digraph V} :
    IsTransitivelyOrientable (ucc G) ↔ (uccSimpleGraph G).IsComparabilityGraph := by
  rw [isTransitivelyOrientable_iff_isComparabilityGraph (isLoopless_ucc G) (isUndirected_ucc G),
    uclSimpleGraph_ucc]

/-- Merging `tcl G` of an acyclic digraph `G` with a transitive orientation `O` of `ucc G` yields a
tournament. -/
theorem isTournament_tcl_sup_orientation {G O : Digraph V} (hG : G.IsAcyclic)
    (hO : IsTransitiveOrientationGraph O (ucc G)) : (tcl G ⊔ O).IsTournament := by
  have hT_or : (tcl G).IsOriented := (isAcyclic_tcl_iff.mpr hG).isOriented
  have hO' : O.IsTransitiveOrientationOf (uccSimpleGraph G) := by
    rwa [← uclSimpleGraph_ucc, ← isTransitiveOrientationGraph_iff_isTransitiveOrientationOf
      (isLoopless_ucc G) (isUndirected_ucc G)]
  rw [isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun v hv ↦ hv.elim (hT_or.isLoopless v) (hO.isLoopless v), fun u v hne ↦ ⟨?_, ?_⟩⟩
  · rintro (hTuv | hOuv) (hTvu | hOvu)
    exacts [hT_or.not_adj_symm hTuv hTvu, ((ucc_adj G v u).mp (hO.le hOvu)).2.2 hTuv,
      ((ucc_adj G u v).mp (hO.le hOuv)).2.2 hTvu, hO.isOriented.not_adj_symm hOuv hOvu]
  · intro hnvu; rw [Digraph.sup_adj, not_or] at hnvu
    by_cases hTuv : (tcl G).Adj u v
    exacts [.inl hTuv, .inr ((hO'.adj_or_adj_of_adj
      ((uccSimpleGraph_adj G u v).mpr ⟨hne, hTuv, hnvu.1⟩)).resolve_right hnvu.2)]
/-- Merging `tcl G` of an acyclic digraph `G` with `invGraph O` yields a tournament. -/
theorem isTournament_tcl_sup_invGraph_orientation {G O : Digraph V} (hG : G.IsAcyclic)
    (hO : IsTransitiveOrientationGraph O (ucc G)) : (tcl G ⊔ invGraph O).IsTournament :=
  isTournament_tcl_sup_orientation hG (hO.invGraph (isUndirected_ucc G))

/-- Merging `tcl G` of an acyclic digraph `G` with a transitive orientation `O` of `ucc G` yields a
transitive digraph. -/
theorem isTransitive_tcl_sup_orientation {G O : Digraph V} (hG : G.IsAcyclic)
    (hO : IsTransitiveOrientationGraph O (ucc G)) : (tcl G ⊔ O).IsTransitive := by
  have htourn := isTournament_tcl_sup_orientation hG hO
  have hT_tr := IsAcyclic.isTransitive_tcl hG; have hO_tr := hO.isTransitive
  intro a b c hab hbc
  have hac_ne : a ≠ c := fun heq ↦ htourn.isOriented.not_adj_symm hab (heq ▸ hbc)
  rcases hab with hTab | hOab <;> rcases hbc with hTbc | hObc
  · exact .inl (hT_tr.trans hTab hTbc)
  · by_contra hnac; rcases (htourn.adj_or_adj hac_ne).resolve_left hnac with hTca | hOca
    exacts [((ucc_adj G b c).mp (hO.le hObc)).2.2 (hT_tr.trans hTca hTab),
      ((ucc_adj G b a).mp (hO.le (hO_tr.trans hObc hOca))).2.2 hTab]
  · by_contra hnac; rcases (htourn.adj_or_adj hac_ne).resolve_left hnac with hTca | hOca
    exacts [((ucc_adj G a b).mp (hO.le hOab)).2.2 (hT_tr.trans hTbc hTca),
      ((ucc_adj G c b).mp (hO.le (hO_tr.trans hOca hOab))).2.2 hTbc]
  · exact .inr (hO_tr.trans hOab hObc)
/-- Merging `tcl G` of an acyclic digraph `G` with `invGraph O` yields a transitive digraph. -/
theorem isTransitive_tcl_sup_invGraph_orientation {G O : Digraph V} (hG : G.IsAcyclic)
    (hO : IsTransitiveOrientationGraph O (ucc G)) : (tcl G ⊔ invGraph O).IsTransitive :=
  isTransitive_tcl_sup_orientation hG (hO.invGraph (isUndirected_ucc G))

/-- Intersecting `tcl G ⊔ O` and `tcl G ⊔ invGraph O` recovers `tcl G` exactly. -/
theorem tcl_eq_inf_linearizations {G O : Digraph V}
    (hO : IsTransitiveOrientationGraph O (ucc G)) : (tcl G ⊔ O) ⊓ (tcl G ⊔ invGraph O) = tcl G := by
  have hor : O ⊓ invGraph O = ⊥ := by
    have h := hO.isOrientationGraph; rw [isOrientationGraph_def] at h; exact h.prop.2
  rw [← sup_inf_left, hor, sup_bot_eq]
/-- Order-dimension-two representation of `tcl G`: `tcl G ⊔ O` and `tcl G ⊔ invGraph O` induce two
linear orders on `V` whose strict-order intersection is `tcl G`. -/
theorem exists_linearOrders_tcl_iff {G O : Digraph V} (hG : G.IsAcyclic)
    (hO : IsTransitiveOrientationGraph O (ucc G)) :
    ∃ L₁ L₂ : LinearOrder V, ofLinearOrder L₁ = tcl G ⊔ O ∧
      ofLinearOrder L₂ = tcl G ⊔ invGraph O ∧
      ∀ u v : V, (tcl G).Adj u v ↔ @LT.lt V L₁.toLT u v ∧ @LT.lt V L₂.toLT u v := by
  let L₁ := (isTournament_tcl_sup_orientation hG hO).toLinearOrder
    ⟨fun _ _ _ h₁ h₂ ↦ (isTransitive_tcl_sup_orientation hG hO).trans h₁ h₂⟩
  let L₂ := (isTournament_tcl_sup_invGraph_orientation hG hO).toLinearOrder
    ⟨fun _ _ _ h₁ h₂ ↦ (isTransitive_tcl_sup_invGraph_orientation hG hO).trans h₁ h₂⟩
  exact ⟨L₁, L₂, rfl, rfl, fun u v ↦
    (congrArg (fun D : Digraph V ↦ D.Adj u v) (tcl_eq_inf_linearizations hO).symm).to_iff⟩

end GraphOperations

end Papers.arxiv_1710_04333
