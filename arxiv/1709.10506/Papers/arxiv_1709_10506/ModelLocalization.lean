module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel R. Figueiredo, Giulio Iacobelli,
   Roberto I. Oliveira, Bruce Reed, Rodrigo Ribeiro, "Building your path to escape from home",
   arXiv:1709.10506, https://arxiv.org/abs/1709.10506. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.LocalGraphTopology.RootedBall
public import Papers.arxiv_1709_10506.Model

import PaperLib.Combinatorics.GraphMinor.TreeAttachment
import PaperLib.Combinatorics.SimpleGraph.KonigRay

/-!
# Canonical BGRW Tree Constructors and Finite-Ball Localization

Formalizes (under standard Lean axioms) canonical `BGRWState` constructors for arbitrary finite
rooted trees, finite paths `Q_ℓ`, and the semi-infinite ray `Q*`, together with finite closed-ball
truncation and `n`-step ball localization of `bgrwStateLaw` under rooted ball `PointedIso`s.

## Main declarations

- `BGRWState.ofFiniteTree`, `BGRWState.ofFiniteTreeIso`, `pathBGRWState`, `rayBGRWState`.
- `truncateToFiniteBall`, `truncateToFiniteBallClosedBallIso`,
  `bgrwStateLaw_eq_of_closedBall_pointedIso`, `bgrwStateLaw_eq_truncateToFiniteBall`.

## Source correspondence

- `model.tex` (`arXiv:1709.10506`, §2): finite rooted tree, path
  `Q_ℓ`, and semi-infinite ray `Q*` states, and `n`-step ball localization of BGRW distance
  trajectories.
-/

public section

namespace Papers.arxiv_1709_10506

open MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal

/-! ### Canonical tree constructors: finite trees, paths `Q_ℓ`, and ray `Q*` -/

section Constructors

private noncomputable def finCardEquiv {V : Type*} [Fintype V] :
    V ≃ ({n : ℕ | n < Fintype.card V} : Set ℕ) where
  toFun v := ⟨(Fintype.equivFin V v).1, (Fintype.equivFin V v).2⟩
  invFun n := (Fintype.equivFin V).symm ⟨n.1, n.2⟩
  left_inv v := by simp
  right_inv n := Subtype.ext (by simp)

/-- Embed any finite rooted tree `(G, x₀)` into `BGRWState` on `{0, ..., |V| - 1}`. -/
noncomputable def BGRWState.ofFiniteTree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hTree : G.IsTree) (x₀ : V) : BGRWState where
  verts := {n | n < Fintype.card V}
  compl_infinite := Set.infinite_of_forall_exists_gt fun n ↦
    ⟨max n (Fintype.card V) + 1, ⟨trivial, by simp only [mem_ofPred_eq]; omega⟩, by omega⟩
  graph := G.map finCardEquiv.toEmbedding
  isTree := (SimpleGraph.Iso.map finCardEquiv G).isTree_iff.mp hTree
  locallyFinite := by
    have _ : Finite ({n : ℕ | n < Fintype.card V} : Set ℕ) := Finite.of_equiv V finCardEquiv
    exact SimpleGraph.IsLocallyFinite.of_finite _
  pos := finCardEquiv x₀

/-- Canonical graph isomorphism `G ≃g (BGRWState.ofFiniteTree G hTree x₀).graph`. -/
noncomputable def BGRWState.ofFiniteTreeIso {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hTree : G.IsTree) (x₀ : V) : G ≃g (BGRWState.ofFiniteTree G hTree x₀).graph :=
  SimpleGraph.Iso.map finCardEquiv G

theorem BGRWState.ofFiniteTreeIso_root {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hTree : G.IsTree) (x₀ : V) :
    BGRWState.ofFiniteTreeIso G hTree x₀ x₀ = (BGRWState.ofFiniteTree G hTree x₀).pos := by rfl

theorem BGRWState.isFiniteBGRW_ofFiniteTree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hTree : G.IsTree) (x₀ : V) : IsFiniteBGRW (BGRWState.ofFiniteTree G hTree x₀) :=
  Set.finite_lt_nat (Fintype.card V)

theorem BGRWState.distNat_ofFiniteTree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hTree : G.IsTree) (x₀ u v : V) :
    (BGRWState.ofFiniteTree G hTree x₀).distNat
      (BGRWState.ofFiniteTreeIso G hTree x₀ u).1 (BGRWState.ofFiniteTreeIso G hTree x₀ v).1 =
      G.dist u v := by
  rw [BGRWState.distNat_coe, (BGRWState.ofFiniteTreeIso G hTree x₀).dist_eq u v]

private def natRayWalk : ∀ (a d : ℕ), natRayGraph.Walk a (a + d)
  | _, 0 => .nil
  | a, d + 1 => (natRayWalk a d).concat ((natRayGraph_adj _ _).mpr (Or.inl rfl))

private lemma natRayGraph_dist (a b : ℕ) : natRayGraph.dist a b = max a b - min a b := by
  have hlen : ∀ a d, (natRayWalk a d).length = d := fun a d ↦ by
    induction d with | zero => rfl | succ d ih => rw [natRayWalk, Walk.length_concat, ih]
  have hle : ∀ {x y : ℕ} (w : natRayGraph.Walk x y), max x y - min x y ≤ w.length := by
    intro x y w; induction w with
    | nil => simp
    | cons h _ ih => rw [natRayGraph_adj] at h; rw [Walk.length_cons]; omega
  refine le_antisymm ?_ ?_
  · rcases le_total a b with hab | hba
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      have := SimpleGraph.dist_le (natRayWalk a d); rw [hlen] at this; omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
      rw [SimpleGraph.dist_comm]
      have := SimpleGraph.dist_le (natRayWalk b d); rw [hlen] at this; omega
  · obtain ⟨w, hw⟩ := natRayGraph_connected.exists_walk_length_eq_dist a b; exact hw ▸ hle w

/-- Finite path state `Q_ℓ` on `{0, ..., ℓ}` with walker at tip `ℓ`. -/
def pathBGRWState (ℓ : ℕ) : BGRWState where
  verts := {k : ℕ | k ≤ ℓ}
  compl_infinite := Set.infinite_of_forall_exists_gt fun n ↦
    ⟨max n ℓ + 1, ⟨trivial, by simp only [mem_ofPred_eq]; omega⟩, by omega⟩
  graph := natRayGraph.induce {k : ℕ | k ≤ ℓ}
  isTree := by
    have h0 : ∀ (k : ℕ) (hk : k ≤ ℓ),
        (natRayGraph.induce {k : ℕ | k ≤ ℓ}).Reachable ⟨0, Nat.zero_le ℓ⟩ ⟨k, hk⟩ := by
      intro k; induction k with
      | zero => intro _; exact Reachable.refl _
      | succ k ih =>
        intro hk
        exact (ih (by omega)).trans (Adj.reachable ((natRayGraph_adj _ _).mpr (Or.inl rfl)))
    exact ⟨{ preconnected := fun a b ↦ (h0 a.1 a.2).symm.trans (h0 b.1 b.2),
             nonempty := ⟨⟨0, Nat.zero_le ℓ⟩⟩ }, isTree_natRayGraph.isAcyclic.induce _⟩
  locallyFinite := (IsLocallyFinite.of_locallyFinite (G := natRayGraph)).induce _
  pos := ⟨ℓ, show ℓ ≤ ℓ from le_rfl⟩

@[simp, grind =] theorem verts_pathBGRWState (ℓ : ℕ) :
    (pathBGRWState ℓ).verts = {k | k ≤ ℓ} := by rfl
@[simp, grind =] theorem posNat_pathBGRWState (ℓ : ℕ) : (pathBGRWState ℓ).posNat = ℓ := by rfl
theorem isFiniteBGRW_pathBGRWState (ℓ : ℕ) : IsFiniteBGRW (pathBGRWState ℓ) := Set.finite_le_nat ℓ
@[simp, grind =] theorem adjNat_pathBGRWState (ℓ u v : ℕ) :
    (pathBGRWState ℓ).adjNat u v ↔ u ≤ ℓ ∧ v ≤ ℓ ∧ (u + 1 = v ∨ v + 1 = u) := by
  simp only [BGRWState.adjNat_def, pathBGRWState, mem_ofPred_eq, induce_adj, natRayGraph_adj]
  exact ⟨fun ⟨hu, hv, h⟩ ↦ ⟨hu, hv, h⟩, fun ⟨hu, hv, h⟩ ↦ ⟨hu, hv, h⟩⟩

/-- Distances in `pathBGRWState ℓ` equal `|u - v|` on `{0, ..., ℓ}`. -/
theorem distNat_pathBGRWState {ℓ u v : ℕ} (hu : u ≤ ℓ) (hv : v ≤ ℓ) :
    (pathBGRWState ℓ).distNat u v = max u v - min u v := by
  have hu' : u ∈ (pathBGRWState ℓ).verts := hu; have hv' : v ∈ (pathBGRWState ℓ).verts := hv
  rw [(pathBGRWState ℓ).distNat_of_mem hu' hv']
  let ι : (pathBGRWState ℓ).graph ↪g natRayGraph := SimpleGraph.Embedding.induce _
  obtain ⟨p, hp_p, hp_l⟩ := (pathBGRWState ℓ).isTree.connected.exists_path_of_dist ⟨u, hu'⟩ ⟨v, hv'⟩
  obtain ⟨q, hq_p, hq_l⟩ := natRayGraph_connected.exists_path_of_dist u v
  have heq : p.map ι.toHom = q := Subtype.mk.inj
    ((isTree_natRayGraph.isAcyclic.subsingleton_path u v).elim ⟨_, hp_p.map ι.injective⟩ ⟨_, hq_p⟩)
  calc (pathBGRWState ℓ).graph.dist ⟨u, hu'⟩ ⟨v, hv'⟩ = p.length := hp_l.symm
    _ = (p.map ι.toHom).length := (Walk.length_map ι.toHom p).symm
    _ = q.length := congrArg Walk.length heq
    _ = max u v - min u v := hq_l.trans (natRayGraph_dist u v)

private def evenEquiv : ℕ ≃ ({n : ℕ | Even n} : Set ℕ) where
  toFun k := ⟨2 * k, ⟨k, by omega⟩⟩
  invFun n := n.1 / 2
  left_inv k := by dsimp only; omega
  right_inv n := by rcases n with ⟨n, k, hk⟩; apply Subtype.ext; dsimp only; omega

/-- Semi-infinite ray state `Q*` on even naturals `{2k | k : ℕ}` with walker at `0`. -/
def rayBGRWState : BGRWState where
  verts := {n | Even n}
  compl_infinite := Set.infinite_of_forall_exists_gt fun n ↦
    ⟨2 * n + 1, ⟨trivial, fun ⟨k, hk⟩ ↦ by omega⟩, by omega⟩
  graph := natRayGraph.map evenEquiv.toEmbedding
  isTree := (SimpleGraph.Iso.map evenEquiv natRayGraph).isTree_iff.mp isTree_natRayGraph
  locallyFinite := (SimpleGraph.Iso.map evenEquiv natRayGraph).isLocallyFinite_iff.mp
    (IsLocallyFinite.of_locallyFinite (G := natRayGraph))
  pos := evenEquiv 0

@[simp, grind =] theorem verts_rayBGRWState : rayBGRWState.verts = {n | Even n} := by rfl
@[simp, grind =] theorem posNat_rayBGRWState : rayBGRWState.posNat = 0 := by rfl

/-- Adjacency in `rayBGRWState` connects consecutive even naturals `2k` and `2(k + 1)`. -/
theorem adjNat_rayBGRWState (u v : ℕ) :
    rayBGRWState.adjNat u v ↔ Even u ∧ Even v ∧ (u + 2 = v ∨ v + 2 = u) := by
  let hiso : natRayGraph ≃g rayBGRWState.graph := SimpleGraph.Iso.map evenEquiv natRayGraph
  rw [BGRWState.adjNat_def]; constructor
  · rintro ⟨hu, hv, hadj⟩
    have h := (hiso.symm.map_adj_iff (v := ⟨u, hu⟩) (w := ⟨v, hv⟩)).mpr hadj
    change natRayGraph.Adj (u / 2) (v / 2) at h; rw [natRayGraph_adj] at h
    rcases hu with ⟨k, hk⟩; rcases hv with ⟨j, hj⟩
    exact ⟨⟨k, hk⟩, ⟨j, hj⟩, by omega⟩
  · rintro ⟨⟨k, hk⟩, ⟨j, hj⟩, h⟩
    refine ⟨⟨k, hk⟩, ⟨j, hj⟩, (hiso.symm.map_adj_iff (v := ⟨u, ⟨k, hk⟩⟩) (w := ⟨v, ⟨j, hj⟩⟩)).mp ?_⟩
    change natRayGraph.Adj (u / 2) (v / 2); rw [natRayGraph_adj]; omega

/-- Distance in `rayBGRWState` between `2 * a` and `2 * b` equals `|a - b|`. -/
theorem distNat_rayBGRWState (a b : ℕ) :
    rayBGRWState.distNat (2 * a) (2 * b) = max a b - min a b := by
  let hiso : natRayGraph ≃g rayBGRWState.graph := SimpleGraph.Iso.map evenEquiv natRayGraph
  have ha : 2 * a ∈ rayBGRWState.verts := ⟨a, by omega⟩
  have hb : 2 * b ∈ rayBGRWState.verts := ⟨b, by omega⟩
  rw [rayBGRWState.distNat_of_mem ha hb]
  change rayBGRWState.graph.dist (hiso a) (hiso b) = _
  rw [hiso.dist_eq, natRayGraph_dist]

end Constructors

/-! ### Finite-ball truncation and `n`-step ball localization -/

section BallLocalization

private lemma tree_closedBallGraph_dist {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    (o : V) (R : ℕ) (u v : G.closedBallSet o R) :
    (G.closedBallGraph o R).dist u v = G.dist u.1 v.1 := by
  obtain ⟨p, hp_p, hp_l⟩ := (G.connected_closedBallGraph o R).exists_path_of_dist u v
  obtain ⟨q, hq_p, hq_l⟩ := hT.connected.exists_path_of_dist u.1 v.1
  let ι : (G.closedBallGraph o R) ↪g G := SimpleGraph.Embedding.induce _
  have heq : p.map ι.toHom = q := Subtype.mk.inj
    ((hT.isAcyclic.subsingleton_path u.1 v.1).elim ⟨_, hp_p.map ι.injective⟩ ⟨_, hq_p⟩)
  calc (G.closedBallGraph o R).dist u v = p.length := hp_l.symm
    _ = (p.map ι.toHom).length := (Walk.length_map ι.toHom p).symm
    _ = q.length := congrArg Walk.length heq
    _ = G.dist u.1 v.1 := hq_l

private noncomputable def ballValEquiv (s : BGRWState) (R : ℕ) :
    (s.graph.closedBallSet s.pos R) ≃ (Subtype.val '' s.graph.closedBallSet s.pos R : Set ℕ) where
  toFun u := ⟨u.1.1, ⟨u.1, u.2, rfl⟩⟩
  invFun n :=
    have hv : n.1 ∈ s.verts := by obtain ⟨x, _, hx⟩ := n.2; exact hx ▸ x.2
    ⟨⟨n.1, hv⟩, by obtain ⟨x, hx, heq⟩ := n.2; exact (Subtype.ext heq : x = ⟨n.1, hv⟩) ▸ hx⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- Truncate `s : BGRWState` to the finite induced tree on the closed `R`-ball around `s.pos`. -/
noncomputable def truncateToFiniteBall (s : BGRWState) (R : ℕ) : BGRWState where
  verts := Subtype.val '' s.graph.closedBallSet s.pos R
  compl_infinite :=
    Set.infinite_univ.sdiff ((s.locallyFinite.finite_closedBallSet s.pos R).image Subtype.val)
  graph := (s.graph.closedBallGraph s.pos R).map (ballValEquiv s R).toEmbedding
  isTree := (SimpleGraph.Iso.map (ballValEquiv s R) _).isTree_iff.mp
    ⟨s.graph.connected_closedBallGraph s.pos R, s.isTree.isAcyclic.induce _⟩
  locallyFinite := by
    have _ : Finite (Subtype.val '' s.graph.closedBallSet s.pos R : Set ℕ) :=
      ((s.locallyFinite.finite_closedBallSet s.pos R).image Subtype.val).to_subtype
    exact SimpleGraph.IsLocallyFinite.of_finite _
  pos := ballValEquiv s R (s.graph.closedBallRoot s.pos R)

theorem isFiniteBGRW_truncateToFiniteBall (s : BGRWState) (R : ℕ) :
    IsFiniteBGRW (truncateToFiniteBall s R) :=
  (s.locallyFinite.finite_closedBallSet s.pos R).image Subtype.val

@[simp, grind =] theorem posNat_truncateToFiniteBall (s : BGRWState) (R : ℕ) :
    (truncateToFiniteBall s R).posNat = s.posNat := by rfl

/-- Canonical label-preserving `PointedIso` between the closed `R`-balls of `s` and
`truncateToFiniteBall s R`. -/
noncomputable def truncateToFiniteBallClosedBallIso (s : BGRWState) (R : ℕ) :
    PointedIso (s.graph.closedBallGraph s.pos R) (s.graph.closedBallRoot s.pos R)
      ((truncateToFiniteBall s R).graph.closedBallGraph (truncateToFiniteBall s R).pos R)
      ((truncateToFiniteBall s R).graph.closedBallRoot (truncateToFiniteBall s R).pos R) :=
  let hiso : s.graph.closedBallGraph s.pos R ≃g (truncateToFiniteBall s R).graph :=
    SimpleGraph.Iso.map (ballValEquiv s R) _
  have hmem : ∀ u : s.graph.closedBallSet s.pos R,
      hiso u ∈ (truncateToFiniteBall s R).graph.closedBallSet (truncateToFiniteBall s R).pos R :=
    fun u ↦ by
      rw [mem_closedBallSet,
        ← ((truncateToFiniteBall s R).isTree.connected _ _).coe_dist_eq_edist]
      have hroot : (truncateToFiniteBall s R).pos = hiso (s.graph.closedBallRoot s.pos R) := rfl
      rw [hroot, hiso.dist_eq, tree_closedBallGraph_dist s.isTree s.pos R, closedBallRoot_val,
        (s.isTree.connected s.pos u.1).coe_dist_eq_edist]; exact u.2
  ⟨{ toEquiv :=
      { toFun := fun u ↦ ⟨hiso u, hmem u⟩, invFun := fun v ↦ hiso.symm v.1,
        left_inv := hiso.symm_apply_apply,
        right_inv := fun v ↦ Subtype.ext (hiso.apply_symm_apply v.1) }
     map_rel_iff' := fun {_ _} ↦ hiso.map_adj_iff }, Subtype.ext rfl⟩

@[simp, grind =] theorem truncateToFiniteBallClosedBallIso_val (s : BGRWState) (R : ℕ)
    (u : s.graph.closedBallSet s.pos R) :
    ((truncateToFiniteBallClosedBallIso s R u).1 : ℕ) = u.1.1 := by rfl

private lemma ball_mem_of_distNat_le {s : BGRWState} {o : s.verts} {u R : ℕ}
    (hu : u ∈ s.verts) (hd : s.distNat o.1 u ≤ R) : ⟨u, hu⟩ ∈ s.graph.closedBallSet o R := by
  rw [mem_closedBallSet, ← (s.isTree.connected o ⟨u, hu⟩).coe_dist_eq_edist, Nat.cast_le,
    ← s.distNat_of_mem o.2 hu]; exact hd

private lemma distNat_le_of_ball_mem {s : BGRWState} {o : s.verts} {R : ℕ}
    (u : s.graph.closedBallSet o R) : s.distNat o.1 u.1.1 ≤ R := by
  rw [s.distNat_coe]
  exact Nat.cast_le.mp ((s.isTree.connected o u.1).coe_dist_eq_edist.trans_le u.2)

private lemma addLeaf_ball_mem_iff (s : BGRWState) (o : s.verts) (R : ℕ)
    (hdist : s.distNat o.1 s.posNat + 1 ≤ R) (x : s.addLeafAtPos.verts) :
    x ∈ s.addLeafAtPos.graph.closedBallSet
        ⟨o.1, s.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ o.2⟩ R ↔
      x.1 = s.freshVertex ∨ ∃ hx : x.1 ∈ s.verts, ⟨x.1, hx⟩ ∈ s.graph.closedBallSet o R := by
  let o' : s.addLeafAtPos.verts := ⟨o.1, s.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ o.2⟩
  rw [mem_closedBallSet, ← (s.addLeafAtPos.isTree.connected o' x).coe_dist_eq_edist,
    Nat.cast_le, ← s.addLeafAtPos.distNat_coe o' x]
  rcases mem_insert_iff.mp (by rw [← s.verts_addLeafAtPos]; exact x.2) with hx_m | hx_v
  · simp only [hx_m, true_or, iff_true]
    rw [s.distNat_addLeafAtPos_freshVertex_right o.2]; exact hdist
  · have hne : x.1 ≠ s.freshVertex := fun h ↦ s.freshVertex_not_mem_verts (h ▸ hx_v)
    rw [s.distNat_addLeafAtPos_of_mem o.2 hx_v]; simp only [hne, false_or]
    exact ⟨fun h ↦ ⟨hx_v, ball_mem_of_distNat_le hx_v h⟩,
      fun ⟨_, hb⟩ ↦ distNat_le_of_ball_mem ⟨_, hb⟩⟩

private lemma ball_dist_eq_of_iso {s₁ s₂ : BGRWState} {o₁ : s₁.verts} {o₂ : s₂.verts} {R : ℕ}
    (e : PointedIso (s₁.graph.closedBallGraph o₁ R) (s₁.graph.closedBallRoot o₁ R)
      (s₂.graph.closedBallGraph o₂ R) (s₂.graph.closedBallRoot o₂ R))
    (u v : s₁.graph.closedBallSet o₁ R) :
    s₂.distNat (e u).1.1 (e v).1.1 = s₁.distNat u.1.1 v.1.1 := by
  rw [s₁.distNat_coe u.1 v.1, s₂.distNat_coe (e u).1 (e v).1,
    ← tree_closedBallGraph_dist s₁.isTree o₁ R u v,
    ← tree_closedBallGraph_dist s₂.isTree o₂ R (e u) (e v), ← e.toIso.dist_eq u v]; rfl

private noncomputable def addLeafBallIso (s : BGRWState) (o : s.verts) (R : ℕ)
    (hp : s.distNat o.1 s.posNat + 1 ≤ R) :
    SimpleGraph.attachTree (s.graph.closedBallGraph o R) (⊥ : SimpleGraph Unit)
        ⟨s.pos, ball_mem_of_distNat_le s.pos.2 (Nat.le_of_succ_le hp)⟩ () ≃g
      s.addLeafAtPos.graph.closedBallGraph
        ⟨o.1, s.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ o.2⟩ R :=
  let o' : s.addLeafAtPos.verts := ⟨o.1, s.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ o.2⟩
  let toF : s.graph.closedBallSet o R ⊕ Unit → s.addLeafAtPos.graph.closedBallSet o' R :=
    Sum.elim
      (fun u ↦ ⟨⟨u.1.1, s.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ u.1.2⟩,
        (addLeaf_ball_mem_iff s o R hp _).mpr (Or.inr ⟨u.1.2, u.2⟩)⟩)
      (fun _ ↦ ⟨⟨s.freshVertex, s.verts_addLeafAtPos.symm ▸ mem_insert _ _⟩,
        (addLeaf_ball_mem_iff s o R hp _).mpr (Or.inl rfl)⟩)
  { toFun := toF
    invFun := fun v ↦ @dite _ (v.1.1 = s.freshVertex) (Classical.dec _) (fun _ ↦ .inr ()) fun hv ↦
      have h := ((addLeaf_ball_mem_iff s o R hp v.1).mp v.2).resolve_left hv
      .inl ⟨⟨v.1.1, h.1⟩, h.2⟩
    left_inv := by
      rintro (u | ⟨⟩)
      · simp [toF, show u.1.1 ≠ s.freshVertex from fun h ↦ s.freshVertex_not_mem_verts (h ▸ u.1.2)]
      · simp [toF]
    right_inv := fun v ↦ by
      by_cases hv : v.1.1 = s.freshVertex <;>
        apply Subtype.ext <;> apply Subtype.ext <;> simp [toF, hv]
    map_rel_iff' := fun {x y} ↦ by
      rw [closedBallGraph_adj, ← s.addLeafAtPos.adjNat_coe, s.adjNat_addLeafAtPos]
      rcases x with u | ⟨⟩ <;> rcases y with v | ⟨⟩
      · have hu : u.1.1 ≠ s.freshVertex := fun h ↦ s.freshVertex_not_mem_verts (h ▸ u.1.2)
        have hv : v.1.1 ≠ s.freshVertex := fun h ↦ s.freshVertex_not_mem_verts (h ▸ v.1.2)
        simp [toF, hu, hv, s.adjNat_coe]
      · have hu : u.1.1 ≠ s.freshVertex := fun h ↦ s.freshVertex_not_mem_verts (h ▸ u.1.2)
        have hna : ¬s.adjNat u.1.1 s.freshVertex :=
          fun ha ↦ s.freshVertex_not_mem_verts (s.adjNat_mem_right ha)
        simp [toF, hu, hna, Subtype.ext_iff, BGRWState.posNat_def]
      · have hv : v.1.1 ≠ s.freshVertex := fun h ↦ s.freshVertex_not_mem_verts (h ▸ v.1.2)
        have hna : ¬s.adjNat s.freshVertex v.1.1 :=
          fun ha ↦ s.freshVertex_not_mem_verts (s.adjNat_mem_left ha)
        simp [toF, hv, hna, Subtype.ext_iff, BGRWState.posNat_def]
      · simp [toF, s.freshVertex_ne_posNat] }

private lemma nb_mem_ball {s : BGRWState} {o : s.verts} {R n z : ℕ}
    (hdist : s.distNat o.1 s.posNat + (n + 1) ≤ R) (hz : z ∈ s.neighborFinsetNat s.posNat) :
    ∃ hzv : z ∈ s.verts, ⟨z, hzv⟩ ∈ s.graph.closedBallSet o R ∧ s.distNat o.1 z + n ≤ R := by
  have ha := s.mem_neighborFinsetNat.mp hz
  have hzv := s.adjNat_mem_right ha
  have ht := s.distNat_triangle o.2 s.pos.2 hzv
  have h1 : s.distNat s.posNat z = 1 := s.distNat_eq_one_iff_adjNat.mpr ha
  rw [← s.posNat_def] at ht
  exact ⟨hzv, ball_mem_of_distNat_le hzv (by omega), by omega⟩

private lemma bgrwStateLaw_eq_dist_prefix (p : ℝ) (R : ℕ) :
    ∀ (n : ℕ) (s₁ s₂ : BGRWState) (o₁ : s₁.verts) (o₂ : s₂.verts)
      (e : PointedIso (s₁.graph.closedBallGraph o₁ R) (s₁.graph.closedBallRoot o₁ R)
        (s₂.graph.closedBallGraph o₂ R) (s₂.graph.closedBallRoot o₂ R))
      (hdist : s₁.distNat o₁.1 s₁.posNat + n ≤ R),
      (e ⟨s₁.pos, ball_mem_of_distNat_le s₁.pos.2 (Nat.le_of_add_right_le hdist)⟩).1 = s₂.pos →
      ∀ (y₁ : s₁.graph.closedBallSet o₁ R) (S : Set (Fin (n + 1) → ℕ)),
      bgrwStateLaw s₁ p ((fun ω (i : Fin (n + 1)) ↦ (ω i.1).distNat (ω i.1).posNat y₁.1.1) ⁻¹' S) =
        bgrwStateLaw s₂ p ((fun ω (i : Fin (n + 1)) ↦
          (ω i.1).distNat (ω i.1).posNat (e y₁).1.1) ⁻¹' S) := by
  classical
  intro n; induction n with
  | zero =>
    intro s₁ s₂ o₁ o₂ e hdist he_pos y₁ S
    let p₁b : s₁.graph.closedBallSet o₁ R :=
      ⟨s₁.pos, ball_mem_of_distNat_le s₁.pos.2 (Nat.le_of_add_right_le hdist)⟩
    have hd : s₂.distNat s₂.posNat (e y₁).1.1 = s₁.distNat s₁.posNat y₁.1.1 := by
      have h := ball_dist_eq_of_iso e p₁b y₁; rwa [he_pos] at h
    have hcongr : ∀ (s : BGRWState) (y : ℕ),
        bgrwStateLaw s p ((fun ω (i : Fin 1) ↦ (ω i.1).distNat (ω i.1).posNat y) ⁻¹' S) =
          if (fun _ : Fin 1 ↦ s.distNat s.posNat y) ∈ S then 1 else 0 := fun s y ↦ by
      have hm : bgrwStateLaw s p ((fun ω (i : Fin 1) ↦ (ω i.1).distNat (ω i.1).posNat y) ⁻¹' S) =
          bgrwStateLaw s p {ω | (fun _ : Fin 1 ↦ s.distNat s.posNat y) ∈ S} := measure_congr <| by
        filter_upwards [bgrwStateLaw_ae_zero s p] with ω hω
        have hf : (fun i : Fin 1 ↦ (ω i.1).distNat (ω i.1).posNat y) =
            fun _ ↦ s.distNat s.posNat y := funext fun i ↦ by rw [Fin.eq_zero i]; simp [hω]
        exact iff_of_eq (congrArg (· ∈ S) hf)
      rw [hm]; split_ifs with hS <;> simp [hS]
    rw [hcongr s₁ y₁.1.1, hcongr s₂ (e y₁).1.1, hd]
  | succ n ih =>
    intro s₁ s₂ o₁ o₂ e hdist he_pos y₁ S
    let p₁b : s₁.graph.closedBallSet o₁ R :=
      ⟨s₁.pos, ball_mem_of_distNat_le s₁.pos.2 (Nat.le_of_add_right_le hdist)⟩
    have hd0 : s₂.distNat s₂.posNat (e y₁).1.1 = s₁.distNat s₁.posNat y₁.1.1 := by
      have h := ball_dist_eq_of_iso e p₁b y₁; rwa [he_pos] at h
    let S' : Set (Fin (n + 1) → ℕ) := {u | Fin.cons (s₁.distNat s₁.posNat y₁.1.1) u ∈ S}
    let B (y : ℕ) : Set (ℕ → BGRWState) :=
      (fun ω (i : Fin (n + 1)) ↦ (ω i.1).distNat (ω i.1).posNat y) ⁻¹' S'
    have hBm : ∀ y, MeasurableSet (B y) := fun y ↦
      (Measurable.of_eval fun i : Fin (n + 1) ↦
        (measurable_distNat_posNat y).comp (measurable_pi_apply i.1))
        (MeasurableSet.of_discrete (s := S'))
    have hred : ∀ (s : BGRWState) (y : ℕ), s.distNat s.posNat y = s₁.distNat s₁.posNat y₁.1.1 →
        bgrwStateLaw s p ((fun ω (i : Fin (n + 2)) ↦ (ω i.1).distNat (ω i.1).posNat y) ⁻¹' S) =
          ∫⁻ s', bgrwStateLaw s' p (B y) ∂bgrwKernel p s := fun s y hdy ↦ by
      have hcon : bgrwStateLaw s p
            ((fun ω (i : Fin (n + 2)) ↦ (ω i.1).distNat (ω i.1).posNat y) ⁻¹' S) =
          bgrwStateLaw s p ((fun ω k ↦ ω (1 + k)) ⁻¹' B y) := measure_congr <| by
        filter_upwards [bgrwStateLaw_ae_zero s p] with ω hω
        have hf : (fun i : Fin (n + 2) ↦ (ω i.1).distNat (ω i.1).posNat y) =
            Fin.cons (s₁.distNat s₁.posNat y₁.1.1)
              (fun i : Fin (n + 1) ↦ (ω (1 + i.1)).distNat (ω (1 + i.1)).posNat y) :=
          funext fun i ↦ Fin.cases (by simp [hω, hdy]) (fun _ ↦ by simp [Nat.add_comm]) i
        exact iff_of_eq (congrArg (· ∈ S) hf)
      rw [hcon, bgrwStateLaw_shift_one s p (hBm y)]
    rw [hred s₁ y₁.1.1 rfl, hred s₂ (e y₁).1.1 hd0, lintegral_bgrwKernel, lintegral_bgrwKernel]
    have hd2_o : s₂.distNat o₂.1 s₂.posNat = s₁.distNat o₁.1 s₁.posNat := by
      have h := ball_dist_eq_of_iso e (s₁.graph.closedBallRoot o₁ R) p₁b
      rwa [e.map_root, he_pos] at h
    have hdist₂ : s₂.distNat o₂.1 s₂.posNat + (n + 1) ≤ R := by omega
    let φ : ∀ z ∈ s₁.neighborFinsetNat s₁.posNat, ℕ :=
      fun z hz ↦ (e ⟨⟨z, (nb_mem_ball hdist hz).1⟩, (nb_mem_ball hdist hz).2.1⟩).1.1
    have hφ_m : ∀ z (hz : z ∈ s₁.neighborFinsetNat s₁.posNat),
        φ z hz ∈ s₂.neighborFinsetNat s₂.posNat := fun z hz ↦ by
      rw [s₂.mem_neighborFinsetNat, BGRWState.posNat_def, ← he_pos]
      change s₂.adjNat (e p₁b).1.1 (e ⟨⟨z, (nb_mem_ball hdist hz).1⟩, _⟩).1.1
      rw [s₂.adjNat_coe]
      exact e.map_adj_iff.mpr ((s₁.adjNat_coe _ _).mp (s₁.mem_neighborFinsetNat.mp hz))
    have hφ_i : ∀ z₁ (h₁ : z₁ ∈ s₁.neighborFinsetNat s₁.posNat) z₂
        (h₂ : z₂ ∈ s₁.neighborFinsetNat s₁.posNat), φ z₁ h₁ = φ z₂ h₂ → z₁ = z₂ :=
      fun _ _ _ _ heq ↦ congrArg (fun w : s₁.graph.closedBallSet o₁ R ↦ w.1.1)
        (e.toIso.injective (Subtype.ext (Subtype.ext heq)))
    have hφ_s : ∀ w ∈ s₂.neighborFinsetNat s₂.posNat,
        ∃ z, ∃ hz : z ∈ s₁.neighborFinsetNat s₁.posNat, φ z hz = w := fun w hw ↦ by
      let wb : s₂.graph.closedBallSet o₂ R :=
        ⟨⟨w, (nb_mem_ball hdist₂ hw).1⟩, (nb_mem_ball hdist₂ hw).2.1⟩
      have ha1 : s₁.adjNat s₁.posNat (e.symm wb).1.1 := by
        rw [BGRWState.posNat_def, s₁.adjNat_coe s₁.pos (e.symm wb).1]
        have h2 : s₂.graph.Adj (e p₁b).1 (e (e.symm wb)).1 := by
          rw [he_pos, e.apply_symm_apply]
          exact (s₂.adjNat_coe _ _).mp (s₂.mem_neighborFinsetNat.mp hw)
        exact e.map_adj_iff.mp h2
      refine ⟨(e.symm wb).1.1, s₁.mem_neighborFinsetNat.mpr ha1, ?_⟩
      change (e (e.symm wb)).1.1 = w; rw [e.apply_symm_apply]
    have hdeg : s₁.degAtPos = s₂.degAtPos := by
      rw [← s₁.card_neighborFinsetNat_posNat, ← s₂.card_neighborFinsetNat_posNat]
      exact Finset.card_bij φ hφ_m hφ_i hφ_s
    have hstay : (∑ z ∈ s₁.neighborFinsetNat s₁.posNat,
          ENNReal.ofReal ((1 - clampProb p) / (s₁.degAtPos : ℝ)) *
            bgrwStateLaw (s₁.jumpTo z) p (B y₁.1.1)) =
        ∑ w ∈ s₂.neighborFinsetNat s₂.posNat,
          ENNReal.ofReal ((1 - clampProb p) / (s₂.degAtPos : ℝ)) *
            bgrwStateLaw (s₂.jumpTo w) p (B (e y₁).1.1) :=
      Finset.sum_bij φ hφ_m hφ_i hφ_s fun z hz ↦ by
        rw [hdeg]; congr 1
        have hzv := (nb_mem_ball hdist hz).1
        have hwv := s₂.mem_of_mem_neighborFinsetNat (hφ_m z hz)
        rw [s₁.jumpTo_of_mem hzv, s₂.jumpTo_of_mem hwv]
        exact ih (s₁.moveTo z hzv) (s₂.moveTo (φ z hz) hwv) o₁ o₂ e
          (by simpa using (nb_mem_ball hdist hz).2.2) (Subtype.ext rfl) y₁ S'
    have hgrow : (∑ z ∈ s₁.addLeafAtPos.neighborFinsetNat s₁.posNat,
          ENNReal.ofReal (clampProb p / (s₁.degAtPos + 1 : ℝ)) *
            bgrwStateLaw (s₁.addLeafAtPos.jumpTo z) p (B y₁.1.1)) =
        ∑ w ∈ s₂.addLeafAtPos.neighborFinsetNat s₂.posNat,
          ENNReal.ofReal (clampProb p / (s₂.degAtPos + 1 : ℝ)) *
            bgrwStateLaw (s₂.addLeafAtPos.jumpTo w) p (B (e y₁).1.1) := by
      have hm1_n : s₁.freshVertex ∉ s₁.neighborFinsetNat s₁.posNat := fun h ↦
        s₁.freshVertex_not_mem_verts (s₁.mem_of_mem_neighborFinsetNat h)
      have hm2_n : s₂.freshVertex ∉ s₂.neighborFinsetNat s₂.posNat := fun h ↦
        s₂.freshVertex_not_mem_verts (s₂.mem_of_mem_neighborFinsetNat h)
      rw [s₁.neighborFinsetNat_addLeafAtPos_posNat, s₂.neighborFinsetNat_addLeafAtPos_posNat,
        Finset.sum_insert hm1_n, Finset.sum_insert hm2_n, hdeg]
      let o₁' : s₁.addLeafAtPos.verts :=
        ⟨o₁.1, s₁.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ o₁.2⟩
      let o₂' : s₂.addLeafAtPos.verts :=
        ⟨o₂.1, s₂.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ o₂.2⟩
      let i₁ := addLeafBallIso s₁ o₁ R (by omega)
      let i₂ := addLeafBallIso s₂ o₂ R (by omega)
      let p₂b : s₂.graph.closedBallSet o₂ R :=
        ⟨s₂.pos, ball_mem_of_distNat_le s₂.pos.2 (Nat.le_of_add_right_le hdist₂)⟩
      let c : SimpleGraph.attachTree (s₁.graph.closedBallGraph o₁ R) (⊥ : SimpleGraph Unit)
            p₁b () ≃g
          SimpleGraph.attachTree (s₂.graph.closedBallGraph o₂ R) (⊥ : SimpleGraph Unit)
            p₂b () :=
        SimpleGraph.attachTreeCongr e.toIso Iso.refl (Subtype.ext he_pos) rfl
      let e' : PointedIso (s₁.addLeafAtPos.graph.closedBallGraph o₁' R)
          (s₁.addLeafAtPos.graph.closedBallRoot o₁' R)
          (s₂.addLeafAtPos.graph.closedBallGraph o₂' R)
          (s₂.addLeafAtPos.graph.closedBallRoot o₂' R) :=
        ⟨i₁.symm.trans (c.trans i₂), by
          have ho : i₁ (.inl (s₁.graph.closedBallRoot o₁ R)) =
              s₁.addLeafAtPos.graph.closedBallRoot o₁' R := Subtype.ext (Subtype.ext rfl)
          rw [← ho, RelIso.trans_apply, RelIso.trans_apply, RelIso.symm_apply_apply]
          change i₂ (.inl (e (s₁.graph.closedBallRoot o₁ R))) = _
          rw [e.map_root]; exact Subtype.ext (Subtype.ext rfl)⟩
      have he'_old : ∀ u : s₁.graph.closedBallSet o₁ R, (e' (i₁ (.inl u))).1.1 = (e u).1.1 :=
        fun u ↦ by
          change (i₂ (c (i₁.symm (i₁ (.inl u))))).1.1 = _
          rw [RelIso.symm_apply_apply]; rfl
      have he'_fresh : (e' (i₁ (.inr ()))).1.1 = s₂.freshVertex := by
        change (i₂ (c (i₁.symm (i₁ (.inr ()))))).1.1 = _
        rw [RelIso.symm_apply_apply]; rfl
      let y₁' := i₁ (.inl y₁)
      have hey' : (e' y₁').1.1 = (e y₁).1.1 := he'_old y₁
      congr 1
      · congr 1
        have hm1v : s₁.freshVertex ∈ s₁.addLeafAtPos.verts :=
          s₁.verts_addLeafAtPos.symm ▸ mem_insert _ _
        have hm2v : s₂.freshVertex ∈ s₂.addLeafAtPos.verts :=
          s₂.verts_addLeafAtPos.symm ▸ mem_insert _ _
        rw [s₁.addLeafAtPos.jumpTo_of_mem hm1v, s₂.addLeafAtPos.jumpTo_of_mem hm2v]
        have hdm : (s₁.addLeafAtPos.moveTo s₁.freshVertex hm1v).distNat o₁'.1
            (s₁.addLeafAtPos.moveTo s₁.freshVertex hm1v).posNat + n ≤ R := by
          rw [s₁.addLeafAtPos.distNat_moveTo, s₁.addLeafAtPos.posNat_moveTo,
            s₁.distNat_addLeafAtPos_freshVertex_right o₁.2]; omega
        have hrec := ih (s₁.addLeafAtPos.moveTo s₁.freshVertex hm1v)
          (s₂.addLeafAtPos.moveTo s₂.freshVertex hm2v) o₁' o₂' e' hdm
          (Subtype.ext <| (congrArg (fun u ↦ (e' u).1.1)
            (Subtype.ext (Subtype.ext rfl) : _ = i₁ (.inr ()))).trans he'_fresh) y₁' S'
        exact (show B (e' y₁').1.1 = B (e y₁).1.1 by rw [hey']) ▸ hrec
      · refine Finset.sum_bij φ hφ_m hφ_i hφ_s fun z hz ↦ ?_
        congr 1
        have hzv : z ∈ s₁.addLeafAtPos.verts :=
          s₁.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ (nb_mem_ball hdist hz).1
        have hwv : φ z hz ∈ s₂.addLeafAtPos.verts :=
          s₂.verts_addLeafAtPos.symm ▸
            mem_insert_of_mem _ (s₂.mem_of_mem_neighborFinsetNat (hφ_m z hz))
        rw [s₁.addLeafAtPos.jumpTo_of_mem hzv, s₂.addLeafAtPos.jumpTo_of_mem hwv]
        have hdz : (s₁.addLeafAtPos.moveTo z hzv).distNat o₁'.1
            (s₁.addLeafAtPos.moveTo z hzv).posNat + n ≤ R := by
          rw [s₁.addLeafAtPos.distNat_moveTo, s₁.addLeafAtPos.posNat_moveTo,
            s₁.distNat_addLeafAtPos_of_mem o₁.2 (nb_mem_ball hdist hz).1]
          exact (nb_mem_ball hdist hz).2.2
        let zb : s₁.graph.closedBallSet o₁ R :=
          ⟨⟨z, (nb_mem_ball hdist hz).1⟩, (nb_mem_ball hdist hz).2.1⟩
        have hrec := ih (s₁.addLeafAtPos.moveTo z hzv) (s₂.addLeafAtPos.moveTo (φ z hz) hwv)
          o₁' o₂' e' hdz
          (Subtype.ext <| (congrArg (fun u ↦ (e' u).1.1)
            (Subtype.ext (Subtype.ext rfl) : _ = i₁ (.inl zb))).trans (he'_old zb)) y₁' S'
        exact (show B (e' y₁').1.1 = B (e y₁).1.1 by rw [hey']) ▸ hrec
    rw [hgrow]; congr 1
    by_cases hd0_eq : s₁.degAtPos = 0
    · simp only [hd0_eq, hdeg ▸ hd0_eq, ↓reduceIte]; congr 1
      exact ih s₁ s₂ o₁ o₂ e (by omega) he_pos y₁ S'
    · simp only [hd0_eq, hdeg ▸ hd0_eq, ↓reduceIte]; exact hstay

/-- **Finite-ball localization for `n`-step distance events**: if `s₁, s₂ : BGRWState` admit a
`PointedIso` `e` between their closed `R`-balls around `s₁.pos` and `s₂.pos`, `n ≤ R`, and
`y₁ ∈ s₁.graph.closedBallSet s₁.pos R`, then `bgrwStateLaw s₁ p` and `bgrwStateLaw s₂ p` assign
the exact same measure to every `n`-step distance trajectory event `S ⊆ (Fin (n + 1) → ℕ)`
measured from `y₁` and `e y₁` respectively. -/
theorem bgrwStateLaw_eq_of_closedBall_pointedIso (p : ℝ) {R n : ℕ} (hnR : n ≤ R)
    {s₁ s₂ : BGRWState}
    (e : PointedIso (s₁.graph.closedBallGraph s₁.pos R) (s₁.graph.closedBallRoot s₁.pos R)
      (s₂.graph.closedBallGraph s₂.pos R) (s₂.graph.closedBallRoot s₂.pos R))
    (y₁ : s₁.graph.closedBallSet s₁.pos R) (S : Set (Fin (n + 1) → ℕ)) :
    bgrwStateLaw s₁ p ((fun ω (i : Fin (n + 1)) ↦ (ω i.1).distNat (ω i.1).posNat y₁.1.1) ⁻¹' S) =
      bgrwStateLaw s₂ p ((fun ω (i : Fin (n + 1)) ↦
        (ω i.1).distNat (ω i.1).posNat (e y₁).1.1) ⁻¹' S) :=
  bgrwStateLaw_eq_dist_prefix p R n s₁ s₂ s₁.pos s₂.pos e
    (by rw [BGRWState.posNat_def, s₁.distNat_self, zero_add]; exact hnR)
    (congrArg Subtype.val e.map_root) y₁ S

/-- Truncating `s : BGRWState` to its finite closed `R`-ball preserves the exact law of all
`n`-step distance trajectories from any vertex `y` within distance `R` of `s.pos` (`n ≤ R`). -/
theorem bgrwStateLaw_eq_truncateToFiniteBall (p : ℝ) {R n : ℕ} (hnR : n ≤ R) (s : BGRWState)
    {y : ℕ} (hy : y ∈ s.verts) (hdy : s.distNat s.posNat y ≤ R) (S : Set (Fin (n + 1) → ℕ)) :
    bgrwStateLaw s p ((fun ω (i : Fin (n + 1)) ↦ (ω i.1).distNat (ω i.1).posNat y) ⁻¹' S) =
      bgrwStateLaw (truncateToFiniteBall s R) p
        ((fun ω (i : Fin (n + 1)) ↦ (ω i.1).distNat (ω i.1).posNat y) ⁻¹' S) := by
  let yb : s.graph.closedBallSet s.pos R := ⟨⟨y, hy⟩, ball_mem_of_distNat_le hy hdy⟩
  have h := bgrwStateLaw_eq_of_closedBall_pointedIso p hnR
    (truncateToFiniteBallClosedBallIso s R) yb S
  rwa [truncateToFiniteBallClosedBallIso_val] at h

end BallLocalization

end Papers.arxiv_1709_10506
