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

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays
public import PaperLib.Combinatorics.LocalGraphTopology.Completeness
public import PaperLib.Combinatorics.LocalGraphTopology.LocalMetric
public import PaperLib.Combinatorics.LocalGraphTopology.RootedBall
public import PaperLib.Combinatorics.SimpleGraph.KonigRay
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Polish Space of Rooted Locally Finite Trees and Local Observables

Formalizes (under standard Lean axioms) the Polish space `𝒯_*` (`RootedTreeClass`) of rooted
isomorphism classes of countable locally finite trees under the Benjamini–Schramm local topology,
equivalence with the reciprocal-radius metric `ρ` (`paperLocalDist`), closed `r`-ball truncation
(`treeBall`), `r`-local and local functions (`IsRLocal`, `IsLocalFunction`), vertex degree
observables (`rootDeg`, `maxBallDeg`), finiteness, height, one-endedness and its countable shell
intersection characterization (`oneEndedShell`, `setOf_isOneEndedTree_eq_iInter`), and the rooted
finite path trees `[Q_ℓ, ℓ]` (`pathTreeClass`).

## Source correspondence

* `finiteinfinite.tex` (`arXiv:1709.10506`, §6.1, lines 27–85):
  `IsRLocal`, `IsLocalFunction` (Definition 6.2), `pathTreeClass` (`[Q_ℓ, ℓ]`).
* `localweak.tex` (`arXiv:1709.10506`, §7, lines 12–16, 115,
  138–146): `paperLocalDist` (`ρ`), `maxBallDeg` (`D_r`), `IsOneEndedTree`, `oneEndedShell`,
  `setOf_isOneEndedTree_eq_iInter`.
-/

public section

namespace Papers.arxiv_1709_10506
open Filter MeasureTheory Set SimpleGraph TopologicalSpace
open scoped ENNReal NNReal Topology

private lemma exists_exp_neg_lt {c : ℝ} (hc : 0 < c) : ∃ r : ℕ, Real.exp (-(r : ℝ)) < c := by
  obtain ⟨r, hr⟩ := exists_nat_gt c⁻¹; refine ⟨r, ?_⟩; rw [Real.exp_neg]
  simpa [inv_inv] using (inv_lt_inv₀ (Real.exp_pos _) (inv_pos.mpr hc)).mpr
    (hr.trans (by linarith [Real.add_one_le_exp (r : ℝ)]))

/-! ### 1. Polish Space `𝒯_*` of Rooted Locally Finite Trees -/

/-- Predicate on `SimpleGraph.RootedCountableClass` asserting that representatives are trees. -/
def IsTreeCountableClass : RootedCountableClass → Prop :=
  RootedCountableClass.lift (fun x ↦ x.graph.IsTree) (fun _ _ ⟨e⟩ ↦ propext e.toIso.isTree_iff)
/-- Evaluation of `IsTreeCountableClass` on the quotient class of a representative. -/
@[simp, grind =] theorem isTreeCountableClass_mk (x : RootedCountableGraph) :
    IsTreeCountableClass (RootedCountableClass.mk x) ↔ x.graph.IsTree := by rfl
/-- Every closed `r`-ball induced subgraph of a tree is a tree. -/
theorem isTree_closedBallGraph {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (v : V) (r : ℕ) :
    (G.closedBallGraph v r).IsTree :=
  ⟨G.connected_closedBallGraph v r, hG.isAcyclic.induce (G.closedBallSet v r)⟩
/-- Taking `ballClass r` preserves `IsTreeCountableClass`. -/
theorem IsTreeCountableClass.ballClass {c : RootedCountableClass} (hc : IsTreeCountableClass c)
    (r : ℕ) : IsTreeCountableClass (c.ballClass r) := by
  obtain ⟨x, rfl⟩ := RootedCountableClass.exists_rep c
  exact (x.closedBallPointedIso r).toIso.isTree_iff.mpr (isTree_closedBallGraph hc x.root r)
private def liftWalkCB {V : Type*} {G : SimpleGraph V} {v : V} {r : ℕ} :
    ∀ {a b : V} (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∈ G.closedBallSet v r),
      (G.closedBallGraph v r).Walk ⟨a, hp a p.start_mem_support⟩ ⟨b, hp b p.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | _, _, .cons h q, hp =>
    .cons (closedBallGraph_adj.mpr h) (liftWalkCB q fun z hz ↦ hp z (.tail _ hz))
private lemma liftWalkCB_supp {V : Type*} {G : SimpleGraph V} {v : V} {r : ℕ} {a b : V}
    (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∈ G.closedBallSet v r) :
    (liftWalkCB p hp).support.map Subtype.val = p.support := by
  induction p with | nil => rfl | cons _ _ ih => exact congrArg (_ :: ·) (ih _)
private lemma liftWalkCB_len {V : Type*} {G : SimpleGraph V} {v : V} {r : ℕ} {a b : V}
    (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∈ G.closedBallSet v r) :
    (liftWalkCB p hp).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ (ih _)
/-- A rooted countable class is a tree iff all of its closed `r`-ball classes are trees. -/
theorem isTreeCountableClass_iff_forall_ballClass (c : RootedCountableClass) :
    IsTreeCountableClass c ↔ ∀ r : ℕ, IsTreeCountableClass (c.ballClass r) := by
  refine ⟨fun hc r ↦ hc.ballClass r, fun h ↦ ?_⟩
  obtain ⟨x, rfl⟩ := RootedCountableClass.exists_rep c
  refine ⟨x.connected, isAcyclic_iff_subsingleton_path.mpr fun u v ↦ ⟨fun p q ↦ ?_⟩⟩
  classical
  let r := (p.1.support.toFinset ∪ q.1.support.toFinset).sup (x.graph.dist x.root)
  have hm : ∀ z ∈ p.1.support.toFinset ∪ q.1.support.toFinset,
      z ∈ x.graph.closedBallSet x.root r := fun z hz ↦ by
    rw [mem_closedBallSet, ← (x.connected x.root z).coe_dist_eq_edist]
    exact Nat.cast_le.mpr (Finset.le_sup hz)
  have hp : ∀ z ∈ p.1.support, z ∈ x.graph.closedBallSet x.root r :=
    fun z hz ↦ hm z (Finset.mem_union_left _ (List.mem_toFinset.mpr hz))
  have hq : ∀ z ∈ q.1.support, z ∈ x.graph.closedBallSet x.root r :=
    fun z hz ↦ hm z (Finset.mem_union_right _ (List.mem_toFinset.mpr hz))
  have mkP : ∀ {w : x.graph.Walk u v} (hw : w.IsPath)
      (hs : ∀ z ∈ w.support, z ∈ x.graph.closedBallSet x.root r), (liftWalkCB w hs).IsPath :=
    fun hw hs ↦ Walk.IsPath.mk'
      (.of_map Subtype.val ((liftWalkCB_supp _ hs).symm ▸ hw.support_nodup))
  have hbt : (x.ballGraph r).IsTree :=
    (x.closedBallPointedIso r).toIso.isTree_iff.mp (by simpa using h r)
  have heq : liftWalkCB p.1 hp = liftWalkCB q.1 hq :=
    congrArg Subtype.val <| (isAcyclic_iff_subsingleton_path.mp hbt.isAcyclic _ _).elim
      ⟨_, mkP p.2 hp⟩ ⟨_, mkP q.2 hq⟩
  exact Subtype.ext (Walk.ext_support
    (by rw [← liftWalkCB_supp p.1 hp, ← liftWalkCB_supp q.1 hq, heq]))
/-- The set of rooted locally finite trees is closed in `LocallyFiniteRootedClass`. -/
theorem isClosed_setOf_isTree :
    IsClosed {c : LocallyFiniteRootedClass | IsTreeCountableClass c.1} := by
  rw [show {c : LocallyFiniteRootedClass | IsTreeCountableClass c.1} =
      ⋂ r : ℕ, {c : LocallyFiniteRootedClass | IsTreeCountableClass (c.1.ballClass r)} by
    ext c; simpa using isTreeCountableClass_iff_forall_ballClass c.1]
  refine isClosed_iInter fun r ↦ isOpen_compl_iff.mp ?_
  rw [show {c : LocallyFiniteRootedClass | IsTreeCountableClass (c.1.ballClass r)}ᶜ =
      ⋃ (b : RootedCountableClass) (_ : ¬ IsTreeCountableClass b),
        Subtype.val ⁻¹' {c : RootedCountableClass | c.ballClass r = b} by
    ext c; simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_preimage]
    exact ⟨fun hc ↦ ⟨c.1.ballClass r, hc, rfl⟩, fun ⟨_, hb, hcb⟩ ↦ hcb ▸ hb⟩]
  exact isOpen_iUnion fun b ↦ isOpen_iUnion fun _ ↦
    (isOpen_eq_ballClass b r).preimage continuous_subtype_val
/-- The Polish space `𝒯_*` of rooted isomorphism classes of locally finite trees. -/
abbrev RootedTreeClass : Type := {c : LocallyFiniteRootedClass // IsTreeCountableClass c.1}
/-- `RootedTreeClass` is complete under the Benjamini–Schramm metric. -/
instance instCompleteSpaceRootedTreeClass : CompleteSpace RootedTreeClass :=
  isClosed_setOf_isTree.completeSpace_coe
/-- `RootedTreeClass` is a Polish space. -/
instance instPolishSpaceRootedTreeClass : PolishSpace RootedTreeClass :=
  isClosed_setOf_isTree.polishSpace
/-- `RootedTreeClass` is separable. -/
instance instSeparableSpaceRootedTreeClass : SeparableSpace RootedTreeClass := inferInstance
/-- Canonical Borel measurable space on `RootedTreeClass`. -/
noncomputable instance instMeasurableSpaceRootedTreeClass : MeasurableSpace RootedTreeClass :=
  borel RootedTreeClass
/-- `RootedTreeClass` carries the Borel `σ`-algebra of its local topology. -/
instance instBorelSpaceRootedTreeClass : BorelSpace RootedTreeClass := ⟨rfl⟩
/-- Construct a `RootedTreeClass` from any countable locally finite tree and root vertex. -/
noncomputable def mkTreeClass {V : Type*} [Countable V] (G : SimpleGraph V)
    (hTree : G.IsTree) (hlf : G.IsLocallyFinite) (o : V) : RootedTreeClass :=
  let g := RootedCountableGraph.ofCountable G hTree.connected o
  let iso := (RootedCountableGraph.ofCountablePointedIso G hTree.connected o).toIso
  ⟨⟨RootedCountableClass.mk g, (RootedCountableClass.isLocallyFinite_mk g).mpr
      (iso.isLocallyFinite_iff.mp hlf)⟩, (isTreeCountableClass_mk g).mpr (iso.isTree_iff.mp hTree)⟩
/-- Underlying `RootedCountableClass` of `mkTreeClass G hTree hlf o`. -/
@[simp, grind =] theorem mkTreeClass_val {V : Type*} [Countable V] (G : SimpleGraph V)
    (hTree : G.IsTree) (hlf : G.IsLocallyFinite) (o : V) : (mkTreeClass G hTree hlf o).1.1 =
      RootedCountableClass.mk (RootedCountableGraph.ofCountable G hTree.connected o) := by rfl
/-- Pointed-isomorphic countable locally finite trees yield the same `RootedTreeClass`. -/
theorem mkTreeClass_eq_of_pointedIso {V W : Type*} [Countable V] [Countable W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    (hlfG : G.IsLocallyFinite) (hlfH : H.IsLocallyFinite) {o₁ : V} {o₂ : W}
    (e : PointedIso G o₁ H o₂) : mkTreeClass G hG hlfG o₁ = mkTreeClass H hH hlfH o₂ :=
  Subtype.ext <| Subtype.ext <| RootedCountableClass.mk_eq_iff.mpr
    ⟨(RootedCountableGraph.ofCountablePointedIso G hG.connected o₁).symm.trans
      (e.trans (RootedCountableGraph.ofCountablePointedIso H hH.connected o₂))⟩
/-- Reciprocal-radius local metric `ρ([T, o], [T', o']) = 1 / (1 + sup {r | [T, o]_r = [T', o']_r})`
(`0` when all closed `r`-balls agree). -/
noncomputable def paperLocalDist (x y : RootedTreeClass) : ℝ := by
  classical
  exact if h : ∀ r : ℕ, x.1.1.ballClass r = y.1.1.ballClass r then 0
    else 1 / (1 + ((Nat.find (not_forall.mp h) - 1 : ℕ) : ℝ))
private lemma one_le_find_ne {x y : RootedTreeClass}
    [DecidablePred fun r : ℕ ↦ x.1.1.ballClass r ≠ y.1.1.ballClass r]
    (h : ∃ r : ℕ, x.1.1.ballClass r ≠ y.1.1.ballClass r) : 1 ≤ Nat.find h := by
  by_contra hlt; exact ((show Nat.find h = 0 by omega) ▸ Nat.find_spec h)
    (RootedCountableClass.ballClass_zero_eq x.1.1 y.1.1)
private lemma le_find_sub_iff {x y : RootedTreeClass}
    [DecidablePred fun r : ℕ ↦ x.1.1.ballClass r ≠ y.1.1.ballClass r]
    (h : ∃ r : ℕ, x.1.1.ballClass r ≠ y.1.1.ballClass r) (r : ℕ) :
    r ≤ Nat.find h - 1 ↔ x.1.1.ballClass r = y.1.1.ballClass r := by
  have h1 := one_le_find_ne h
  exact ⟨fun _ ↦ by_contra fun hne ↦ Nat.find_min h (by omega) hne, fun heq ↦ by_contra fun _ ↦
      Nat.find_spec h (RootedCountableClass.ballClass_eq_of_le (by omega) heq)⟩
/-- `paperLocalDist` is nonnegative. -/
theorem paperLocalDist_nonneg (x y : RootedTreeClass) : 0 ≤ paperLocalDist x y := by
  classical
  unfold paperLocalDist; split_ifs; exacts [le_rfl, by positivity]
/-- `paperLocalDist` vanishes on the diagonal. -/
@[simp] theorem paperLocalDist_self (x : RootedTreeClass) : paperLocalDist x x = 0 := by
  classical
  unfold paperLocalDist; simp
/-- Value of `paperLocalDist` when `x` and `y` agree at radius `r` and disagree at `r + 1`. -/
theorem paperLocalDist_eq_inv {x y : RootedTreeClass} {r : ℕ}
    (heq : x.1.1.ballClass r = y.1.1.ballClass r)
    (hne : x.1.1.ballClass (r + 1) ≠ y.1.1.ballClass (r + 1)) :
    paperLocalDist x y = 1 / (1 + (r : ℝ)) := by
  classical
  unfold paperLocalDist; split_ifs with hall
  · exact (hne (hall (r + 1))).elim
  · have hex := not_forall.mp hall; have h1 := one_le_find_ne hex
    have hm := Nat.find_min' hex hne; have hle := (le_find_sub_iff hex r).mpr heq
    simp [show Nat.find hex = r + 1 by omega]
/-- `paperLocalDist` is symmetric. -/
theorem paperLocalDist_comm (x y : RootedTreeClass) : paperLocalDist x y = paperLocalDist y x := by
  classical
  by_cases h : ∀ r : ℕ, x.1.1.ballClass r = y.1.1.ballClass r
  · have h' : ∀ r : ℕ, y.1.1.ballClass r = x.1.1.ballClass r := fun r ↦ (h r).symm
    unfold paperLocalDist; split_ifs; rfl
  · have hex := not_forall.mp h; have h1 := one_le_find_ne hex
    have hne : x.1.1.ballClass ((Nat.find hex - 1) + 1) ≠
        y.1.1.ballClass ((Nat.find hex - 1) + 1) := by
      rw [Nat.sub_add_cancel h1]; exact Nat.find_spec hex
    have heq := (le_find_sub_iff hex (Nat.find hex - 1)).mp le_rfl
    rw [paperLocalDist_eq_inv heq hne, paperLocalDist_eq_inv heq.symm hne.symm]
/-- `paperLocalDist x y = 0` holds iff `x = y`. -/
@[simp] theorem paperLocalDist_eq_zero_iff {x y : RootedTreeClass} :
    paperLocalDist x y = 0 ↔ x = y := by
  classical
  unfold paperLocalDist; split_ifs with h
  · exact ⟨fun _ ↦ Subtype.ext (Subtype.ext (eq_of_localDist_eq_zero_of_isLocallyFinite
      x.1.2 y.1.2 (localDist_eq_zero_iff.mpr h))), fun _ ↦ rfl⟩
  · refine ⟨fun h0 ↦ ?_, fun hxy ↦ (h fun r ↦ by rw [hxy]).elim⟩
    have hpos : (0 : ℝ) < 1 / (1 + ((Nat.find (not_forall.mp h) - 1 : ℕ) : ℝ)) := by positivity
    linarith
/-- Characterization of closed balls under `paperLocalDist` at radii `1 / (1 + r)`. -/
theorem paperLocalDist_le_inv_iff {x y : RootedTreeClass} {r : ℕ} :
    paperLocalDist x y ≤ 1 / (1 + (r : ℝ)) ↔ x.1.1.ballClass r = y.1.1.ballClass r := by
  classical
  unfold paperLocalDist; split_ifs with h
  · exact ⟨fun _ ↦ h r, fun _ ↦ by positivity⟩
  · rw [one_div_le_one_div (by positivity) (by positivity), add_le_add_iff_left, Nat.cast_le]
    exact le_find_sub_iff (not_forall.mp h) r
/-- `paperLocalDist` is bounded above by `1`. -/
theorem paperLocalDist_le_one (x y : RootedTreeClass) : paperLocalDist x y ≤ 1 := by
  simpa using paperLocalDist_le_inv_iff.mpr (RootedCountableClass.ballClass_zero_eq x.1.1 y.1.1)
/-- `paperLocalDist` satisfies the ultrametric inequality. -/
theorem paperLocalDist_ultrametric (x y z : RootedTreeClass) :
    paperLocalDist x z ≤ max (paperLocalDist x y) (paperLocalDist y z) := by
  classical
  have hlt_eq : ∀ {a b : RootedTreeClass} {k : ℕ}, paperLocalDist a b < 1 / (1 + (k : ℝ)) →
      a.1.1.ballClass (k + 1) = b.1.1.ballClass (k + 1) := by
    intro a b k hlt; by_contra hne
    have hge : 1 / (1 + (k : ℝ)) ≤ paperLocalDist a b := by
      unfold paperLocalDist; split_ifs with hall
      · exact (hne (hall (k + 1))).elim
      · have hex := not_forall.mp hall; have h1 := one_le_find_ne hex
        have hm := Nat.find_min' hex hne
        exact one_div_le_one_div_of_le (by positivity)
          (add_le_add_right (Nat.cast_le.mpr (by omega)) 1)
    linarith
  by_cases h : ∀ r : ℕ, x.1.1.ballClass r = z.1.1.ballClass r
  · rw [show paperLocalDist x z = 0 by unfold paperLocalDist; split_ifs; rfl]
    exact le_max_of_le_left (paperLocalDist_nonneg x y)
  · have hex := not_forall.mp h; let k := Nat.find hex - 1
    have hne : x.1.1.ballClass (k + 1) ≠ z.1.1.ballClass (k + 1) := by
      simpa [k, Nat.sub_add_cancel (one_le_find_ne hex)] using Nat.find_spec hex
    rw [paperLocalDist_eq_inv ((le_find_sub_iff hex k).mp le_rfl) hne]
    by_cases hxy : x.1.1.ballClass (k + 1) = y.1.1.ballClass (k + 1)
    · exact le_max_of_le_right (not_lt.mp fun hlt ↦ hne (hxy.trans (hlt_eq hlt)))
    · exact le_max_of_le_left (not_lt.mp fun hlt ↦ hxy (hlt_eq hlt))
/-- `paperLocalDist` satisfies the triangle inequality. -/
theorem paperLocalDist_triangle (x y z : RootedTreeClass) :
    paperLocalDist x z ≤ paperLocalDist x y + paperLocalDist y z :=
  (paperLocalDist_ultrametric x y z).trans (max_le
    (le_add_of_nonneg_right (paperLocalDist_nonneg y z))
    (le_add_of_nonneg_left (paperLocalDist_nonneg x y)))
/-- Open balls of `paperLocalDist` form a neighborhood basis for `𝓝 x` on `RootedTreeClass`. -/
theorem hasBasis_nhds_paperLocalDist (x : RootedTreeClass) :
    (𝓝 x).HasBasis (0 < ·) (fun ε : ℝ ↦ {y : RootedTreeClass | paperLocalDist x y < ε}) where
  mem_iff' s := by
    rw [Metric.nhds_basis_ball.mem_iff]; refine ⟨fun ⟨δ, hδ, hsub⟩ ↦ ?_, fun ⟨ε, hε, hsub⟩ ↦ ?_⟩
    · obtain ⟨r, hexp⟩ := exists_exp_neg_lt hδ
      refine ⟨1 / (1 + ((r + 1 : ℕ) : ℝ)), by positivity, fun y hy ↦ hsub (Metric.mem_ball.mpr ?_)⟩
      have hb := RootedCountableClass.ballClass_eq_of_le (Nat.le_succ r)
        (paperLocalDist_le_inv_iff.mp hy.le)
      exact lt_of_le_of_lt (localDist_le_exp_neg_iff.mpr hb.symm) hexp
    · obtain ⟨r, hr⟩ := exists_nat_gt ε⁻¹
      refine ⟨Real.exp (-(r : ℝ)), Real.exp_pos _, fun y hy ↦ hsub ?_⟩
      have hle := paperLocalDist_le_inv_iff.mpr
        (localDist_le_exp_neg_iff.mp (Metric.mem_ball.mp hy).le).symm
      exact hle.trans_lt (by
        simpa [one_div] using (inv_lt_inv₀ (by positivity) (inv_pos.mpr hε)).mpr (by linarith))
/-- `paperLocalDist` induces the exact same open sets as the local topology on `RootedTreeClass`. -/
theorem isOpen_iff_paperLocalDist {U : Set RootedTreeClass} :
    IsOpen U ↔ ∀ x ∈ U, ∃ ε > 0, ∀ y : RootedTreeClass, paperLocalDist x y < ε → y ∈ U := by
  rw [isOpen_iff_mem_nhds]; exact forall₂_congr fun x _ ↦ by
    rw [(hasBasis_nhds_paperLocalDist x).mem_iff]; simp only [subset_def, mem_ofPred_eq]

/-! ### 2. Rooted Balls, Local Functions, Degrees, Height, and One-Endedness -/

private lemma isLF_ballClass {c : RootedCountableClass} (hc : c.IsLocallyFinite) (r : ℕ) :
    (c.ballClass r).IsLocallyFinite := by
  obtain ⟨y, hy, hf⟩ := RootedCountableClass.ballClass_finite_rep hc r
  let _ : Finite y.verts := hf.to_subtype
  exact hy ▸ (RootedCountableClass.isLocallyFinite_mk y).mpr (IsLocallyFinite.of_finite y.graph)
/-- The single-vertex rooted tree class `[•, o]`. -/
noncomputable def rootTreeClass : RootedTreeClass :=
  mkTreeClass (⊥ : SimpleGraph Unit) .of_subsingleton (IsLocallyFinite.of_finite _) ()
/-- Closed `r`-ball truncation `x ↦ [T, o]_r` on `RootedTreeClass`. -/
noncomputable def treeBall (r : ℕ) (x : RootedTreeClass) : RootedTreeClass :=
  ⟨⟨x.1.1.ballClass r, isLF_ballClass x.1.2 r⟩, x.2.ballClass r⟩
/-- Underlying countable class of `treeBall r x`. -/
@[simp, grind =] theorem treeBall_val (r : ℕ) (x : RootedTreeClass) :
    (treeBall r x).1.1 = x.1.1.ballClass r := by rfl
/-- Two rooted trees have equal `treeBall r` iff their underlying `ballClass r` agree. -/
theorem treeBall_eq_iff {r : ℕ} {x y : RootedTreeClass} :
    treeBall r x = treeBall r y ↔ x.1.1.ballClass r = y.1.1.ballClass r :=
  ⟨congrArg (fun z : RootedTreeClass ↦ z.1.1), fun h ↦ Subtype.ext (Subtype.ext h)⟩
/-- Every closed `0`-ball equals the single-vertex rooted tree `rootTreeClass`. -/
@[simp, grind =] theorem treeBall_zero (x : RootedTreeClass) : treeBall 0 x = rootTreeClass := by
  refine Subtype.ext <| Subtype.ext <| (RootedCountableClass.ballClass_zero_eq x.1.1
    rootTreeClass.1.1).trans ?_
  have hT : (⊥ : SimpleGraph Unit).IsTree := .of_subsingleton
  let g₀ := RootedCountableGraph.ofCountable (⊥ : SimpleGraph Unit) hT.connected ()
  change (RootedCountableClass.mk g₀).ballClass 0 = RootedCountableClass.mk g₀
  rw [RootedCountableClass.ballClass_mk, RootedCountableClass.mk_eq_iff]
  let _ : Subsingleton g₀.verts := (RootedCountableGraph.ofCountablePointedIso
    (⊥ : SimpleGraph Unit) hT.connected ()).toIso.toEquiv.symm.subsingleton
  let _ : Subsingleton (g₀.graph.closedBallSet g₀.root 0) :=
    g₀.graph.closedBallGraph_zero_subsingleton g₀.root
  let iso0 : PointedIso (g₀.ballGraph 0) (g₀.ballRoot 0) g₀.graph g₀.root :=
    { toIso := { toEquiv := ⟨fun _ ↦ g₀.root, fun _ ↦ g₀.ballRoot 0,
                   fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
                 map_rel_iff' := fun {a b} ↦ by simp [Subsingleton.elim a b] }
      map_root' := rfl }
  exact ⟨(g₀.closedBallPointedIso 0).trans iso0⟩
/-- Truncating at radius `r` and then `k ≤ r` agrees with truncating at `k`. -/
theorem treeBall_treeBall {k r : ℕ} (hkr : k ≤ r) (x : RootedTreeClass) :
    treeBall k (treeBall r x) = treeBall k x :=
  treeBall_eq_iff.mpr (RootedCountableClass.ballClass_ballClass x.1.1 hkr)
/-- `treeBall r` is idempotent. -/
@[simp] theorem treeBall_idem (r : ℕ) (x : RootedTreeClass) :
    treeBall r (treeBall r x) = treeBall r x := treeBall_treeBall le_rfl x
/-- Distance bound between `x` and `treeBall r x` in the Benjamini–Schramm metric. -/
theorem dist_treeBall_le (r : ℕ) (x : RootedTreeClass) :
    dist x (treeBall r x) ≤ Real.exp (-(r : ℝ)) :=
  localDist_le_exp_neg_iff.mpr (RootedCountableClass.ballClass_ballClass x.1.1 le_rfl).symm
/-- Distance bound between `x` and `treeBall r x` in `paperLocalDist`. -/
theorem paperLocalDist_treeBall_le (r : ℕ) (x : RootedTreeClass) :
    paperLocalDist x (treeBall r x) ≤ 1 / ((r : ℝ) + 1) := by
  rw [add_comm (r : ℝ) 1]
  exact paperLocalDist_le_inv_iff.mpr (RootedCountableClass.ballClass_ballClass x.1.1 le_rfl).symm
/-- `treeBall r` is `1`-Lipschitz on `RootedTreeClass`. -/
theorem lipschitzWith_one_treeBall (r : ℕ) : LipschitzWith 1 (treeBall r) := by
  refine LipschitzWith.mk_one fun x y ↦ ?_; by_cases hxy : x.1.1.ballClass r = y.1.1.ballClass r
  · rw [treeBall_eq_iff.mpr hxy, _root_.dist_self]; exact dist_nonneg
  · classical
    have hex := not_forall.mp (show ¬ ∀ k, x.1.1.ballClass k = y.1.1.ballClass k from (· r |> hxy))
    have h1 := one_le_find_ne hex; have hm := Nat.find_min' hex hxy
    have heq := (le_find_sub_iff hex (Nat.find hex - 1)).mp le_rfl
    have hne : x.1.1.ballClass ((Nat.find hex - 1) + 1) ≠
        y.1.1.ballClass ((Nat.find hex - 1) + 1) := by
      rw [Nat.sub_add_cancel h1]; exact Nat.find_spec hex
    rw [show dist x y = Real.exp (-((Nat.find hex - 1 : ℕ) : ℝ)) from localDist_eq_exp_neg heq hne]
    refine localDist_le_exp_neg_iff.mpr ?_
    rw [treeBall_val, treeBall_val, RootedCountableClass.ballClass_ballClass x.1.1 (by omega),
      RootedCountableClass.ballClass_ballClass y.1.1 (by omega), heq]
/-- Two distinct rooted trees with equal `1`-balls have a maximal radius `r + 1` of agreement. -/
theorem exists_treeBall_eq_and_ballClass_ne {x₁ x₂ : RootedTreeClass} (hne : x₁ ≠ x₂)
    (hb1 : treeBall 1 x₁ = treeBall 1 x₂) : ∃ r : ℕ, treeBall (r + 1) x₁ = treeBall (r + 1) x₂ ∧
      x₁.1.1.ballClass ((r + 1) + 1) ≠ x₂.1.1.ballClass ((r + 1) + 1) := by
  classical
  have hex := not_forall.mp (show ¬ ∀ k, x₁.1.1.ballClass k = x₂.1.1.ballClass k from fun hall ↦
    hne (Subtype.ext (Subtype.ext (eq_of_localDist_eq_zero_of_isLocallyFinite x₁.1.2 x₂.1.2
      (localDist_eq_zero_iff.mpr hall)))))
  have hle1 := (le_find_sub_iff hex 1).mpr (treeBall_eq_iff.mp hb1); have hpos := one_le_find_ne hex
  exact ⟨Nat.find hex - 2, treeBall_eq_iff.mpr ((le_find_sub_iff hex _).mp (by omega)),
    by rw [show (Nat.find hex - 2 + 1) + 1 = Nat.find hex by omega]; exact Nat.find_spec hex⟩
/-- Cylinder sets `{x | treeBall r x = b}` are open in `RootedTreeClass`. -/
theorem isOpen_setOf_treeBall_eq (r : ℕ) (b : RootedTreeClass) :
    IsOpen {x : RootedTreeClass | treeBall r x = b} := by
  rw [show {x : RootedTreeClass | treeBall r x = b} =
      (fun x : RootedTreeClass ↦ x.1.1) ⁻¹' {c | c.ballClass r = b.1.1} by
    ext; simp [Subtype.ext_iff]]
  exact (isOpen_eq_ballClass b.1.1 r).preimage (continuous_subtype_val.comp continuous_subtype_val)
/-- Cylinder sets `{x | treeBall r x = b}` are closed in `RootedTreeClass`. -/
theorem isClosed_setOf_treeBall_eq (r : ℕ) (b : RootedTreeClass) :
    IsClosed {x : RootedTreeClass | treeBall r x = b} := by
  rw [show {x : RootedTreeClass | treeBall r x = b} =
      (fun x : RootedTreeClass ↦ x.1.1) ⁻¹' {c | c.ballClass r = b.1.1} by
    ext; simp [Subtype.ext_iff]]
  exact (isClosed_eq_ballClass b.1.1 r).preimage
    (continuous_subtype_val.comp continuous_subtype_val)
/-- Cylinder sets `{x | treeBall r x = b}` are Borel measurable in `RootedTreeClass`. -/
theorem measurableSet_setOf_treeBall_eq (r : ℕ) (b : RootedTreeClass) :
    MeasurableSet {x : RootedTreeClass | treeBall r x = b} :=
  (isOpen_setOf_treeBall_eq r b).measurableSet
/-- A function `ψ : RootedTreeClass → ℝ` is `r`-local if `ψ ([T, o]_r) = ψ [T, o]` everywhere. -/
@[expose] def IsRLocal (r : ℕ) (ψ : RootedTreeClass → ℝ) : Prop := ∀ x, ψ (treeBall r x) = ψ x
/-- Definitional expansion of `IsRLocal`. -/
theorem isRLocal_def (r : ℕ) (ψ : RootedTreeClass → ℝ) :
    IsRLocal r ψ = ∀ x, ψ (treeBall r x) = ψ x := rfl
/-- Characterization of `r`-locality via invariance under `treeBall r`. -/
@[simp, grind =] theorem isRLocal_iff {r : ℕ} {ψ : RootedTreeClass → ℝ} :
    IsRLocal r ψ ↔ ∀ x, ψ (treeBall r x) = ψ x := Iff.rfl
/-- A function `ψ : RootedTreeClass → ℝ` is local if it is `r`-local for some `r : ℕ`. -/
@[expose] def IsLocalFunction (ψ : RootedTreeClass → ℝ) : Prop := ∃ r, IsRLocal r ψ
/-- Definitional expansion of `IsLocalFunction`. -/
theorem isLocalFunction_def (ψ : RootedTreeClass → ℝ) : IsLocalFunction ψ = ∃ r, IsRLocal r ψ := rfl
/-- Characterization of `IsLocalFunction` as `IsRLocal r` for some `r`. -/
@[simp, grind =] theorem isLocalFunction_iff {ψ : RootedTreeClass → ℝ} :
    IsLocalFunction ψ ↔ ∃ r, IsRLocal r ψ := Iff.rfl
/-- Monotonicity of `IsRLocal` in the locality radius. -/
theorem IsRLocal.mono {k r : ℕ} (hkr : k ≤ r) {ψ : RootedTreeClass → ℝ} (h : IsRLocal k ψ) :
    IsRLocal r ψ := fun x ↦ by rw [← h (treeBall r x), treeBall_treeBall hkr x, h x]
/-- Every `r`-local function on `RootedTreeClass` is continuous. -/
theorem IsRLocal.continuous {r : ℕ} {ψ : RootedTreeClass → ℝ} (h : IsRLocal r ψ) :
    Continuous ψ := by
  refine continuous_iff_continuousAt.mpr fun x ↦
    ContinuousAt.congr (f := fun _ ↦ ψ x) continuousAt_const ?_
  filter_upwards [(isOpen_setOf_treeBall_eq r (treeBall r x)).mem_nhds rfl] with y hy
  rw [← h y, show treeBall r y = treeBall r x from hy, h x]
/-- Every local function on `RootedTreeClass` is continuous. -/
theorem IsLocalFunction.continuous {ψ : RootedTreeClass → ℝ} (h : IsLocalFunction ψ) :
    Continuous ψ := let ⟨_, hr⟩ := h; hr.continuous
/-- Every `r`-local function on `RootedTreeClass` is Borel measurable. -/
theorem IsRLocal.measurable {r : ℕ} {ψ : RootedTreeClass → ℝ} (h : IsRLocal r ψ) :
    Measurable ψ := h.continuous.measurable
/-- Every local function on `RootedTreeClass` is Borel measurable. -/
theorem IsLocalFunction.measurable {ψ : RootedTreeClass → ℝ} (h : IsLocalFunction ψ) :
    Measurable ψ := h.continuous.measurable
/-- Every bounded `r`-local function is Lipschitz with respect to `dist`. -/
theorem IsRLocal.lipschitzWith_of_bdd {r : ℕ} {ψ : RootedTreeClass → ℝ} (h : IsRLocal r ψ)
    {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) :
    LipschitzWith ⟨2 * max B 0 * Real.exp (r : ℝ), by positivity⟩ ψ := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_; rw [Real.dist_eq]
  change |ψ x - ψ y| ≤ (2 * max B 0 * Real.exp (r : ℝ)) * dist x y
  by_cases heq : treeBall r x = treeBall r y
  · rw [← h x, ← h y, heq, sub_self, abs_zero]; exact mul_nonneg (by positivity) dist_nonneg
  · have hexp : Real.exp (-(r : ℝ)) ≤ dist x y := le_of_not_ge fun hle ↦
      heq (treeBall_eq_iff.mpr (localDist_le_exp_neg_iff.mp hle))
    have hd : |ψ x - ψ y| ≤ 2 * max B 0 := (abs_sub _ _).trans
      (by linarith [(hB x).trans (le_max_left B 0), (hB y).trans (le_max_left B 0)])
    exact hd.trans ((show 2 * max B 0 = (2 * max B 0 * Real.exp (r : ℝ)) * Real.exp (-(r : ℝ)) by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]).trans_le
        (mul_le_mul_of_nonneg_left hexp (by positivity)))
/-- Every bounded `r`-local function is Lipschitz with respect to `paperLocalDist`. -/
theorem IsRLocal.paperLocalDist_lipschitz_of_bdd {r : ℕ} {ψ : RootedTreeClass → ℝ}
    (h : IsRLocal r ψ) {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) (x y : RootedTreeClass) :
    |ψ x - ψ y| ≤ (2 * max B 0 * (1 + (r : ℝ))) * paperLocalDist x y := by
  by_cases heq : treeBall r x = treeBall r y
  · rw [← h x, ← h y, heq, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (paperLocalDist_nonneg x y)
  · have hge : 1 / (1 + (r : ℝ)) ≤ paperLocalDist x y := le_of_not_ge fun hle ↦
      heq (treeBall_eq_iff.mpr (paperLocalDist_le_inv_iff.mp hle))
    have hd : |ψ x - ψ y| ≤ 2 * max B 0 := (abs_sub _ _).trans
      (by linarith [(hB x).trans (le_max_left B 0), (hB y).trans (le_max_left B 0)])
    have hpos : (0 : ℝ) < 1 + (r : ℝ) := by positivity
    exact hd.trans ((show 2 * max B 0 = (2 * max B 0 * (1 + (r : ℝ))) * (1 / (1 + (r : ℝ))) by
      field_simp).trans_le (mul_le_mul_of_nonneg_left hge (by positivity)))
private lemma ncard_nb_eq_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : (G.neighborSet v).ncard = (H.neighborSet (e v)).ncard := by
  have heq : e '' G.neighborSet v = H.neighborSet (e v) := by
    ext w; simp only [mem_image, mem_neighborSet]
    exact ⟨fun ⟨_, hu, he⟩ ↦ he ▸ e.map_adj_iff.mpr hu,
      fun hw ↦ ⟨e.symm w, by rwa [← e.map_adj_iff, e.apply_symm_apply], e.apply_symm_apply w⟩⟩
  rw [← heq, Set.ncard_image_of_injective _ e.injective]
/-- Root degree `d_T(o)` of `[T, o] ∈ 𝒯_*`. -/
noncomputable def rootDeg (x : RootedTreeClass) : ℕ :=
  RootedCountableClass.lift (fun y ↦ (y.graph.neighborSet y.root).ncard) (fun y₁ _ ⟨e⟩ ↦ by
    have h := ncard_nb_eq_iso e.toIso y₁.root; rwa [PointedIso.coe_toIso, e.map_root] at h) x.1.1
/-- Root degree of `mkTreeClass G hTree hlf o` equals `(G.neighborSet o).ncard`. -/
@[simp] theorem rootDeg_mkTreeClass {V : Type*} [Countable V] (G : SimpleGraph V)
    (hTree : G.IsTree) (hlf : G.IsLocallyFinite) (o : V) :
    rootDeg (mkTreeClass G hTree hlf o) = (G.neighborSet o).ncard :=
  (ncard_nb_eq_iso (RootedCountableGraph.ofCountablePointedIso G hTree.connected o).toIso o).symm
/-- Maximum vertex degree `D_r([T, o]) = max {d_T(v) : dist_T(v, o) ≤ r}` in the `r`-ball. -/
noncomputable def maxBallDeg (r : ℕ) (x : RootedTreeClass) : ℕ :=
  RootedCountableClass.lift (fun y ↦
      sSup ((fun v : y.verts ↦ (y.graph.neighborSet v).ncard) '' y.graph.closedBallSet y.root r))
    (fun _ _ ⟨e⟩ ↦ by
      congr 1; ext d; simp only [mem_image]
      refine ⟨fun ⟨v, hv, hd⟩ ↦ ⟨e v, e.toPointedCopy.mapsTo_closedBallSet r hv, ?_⟩,
        fun ⟨w, hw, hd⟩ ↦ ⟨e.symm w, e.symm.toPointedCopy.mapsTo_closedBallSet r hw, ?_⟩⟩
      · rw [← hd, ncard_nb_eq_iso e.toIso v]; rfl
      · rw [← hd, ncard_nb_eq_iso e.symm.toIso w]; rfl) x.1.1
/-- Upper-bound characterization of `maxBallDeg r x` on a concrete representative. -/
theorem maxBallDeg_le_iff_rep {r k : ℕ} {x : RootedTreeClass} {y : RootedCountableGraph}
    (hy : RootedCountableClass.mk y = x.1.1) : maxBallDeg r x ≤ k ↔
      ∀ v ∈ y.graph.closedBallSet y.root r, (y.graph.neighborSet v).ncard ≤ k := by
  have hlf : y.IsLocallyFinite := by
    have h := x.1.2; rwa [← hy, RootedCountableClass.isLocallyFinite_mk] at h
  unfold maxBallDeg; rw [← hy, RootedCountableClass.lift_mk,
    csSup_le_iff ((hlf.finite_closedBallSet y.root r).image _).bddAbove ⟨_, y.root, by simp, rfl⟩]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
/-- `maxBallDeg 0` coincides with `rootDeg`. -/
@[simp] theorem maxBallDeg_zero (x : RootedTreeClass) : maxBallDeg 0 x = rootDeg x := by
  obtain ⟨y, hy⟩ := RootedCountableClass.exists_rep x.1.1
  unfold maxBallDeg rootDeg; rw [← hy, RootedCountableClass.lift_mk, RootedCountableClass.lift_mk,
    show y.graph.closedBallSet y.root 0 = {y.root} by ext; simp, image_singleton, csSup_singleton]
/-- Function-level identity `maxBallDeg 0 = rootDeg`. -/
theorem maxBallDeg_zero_eq_rootDeg : maxBallDeg 0 = rootDeg := funext maxBallDeg_zero
/-- `maxBallDeg r x` is monotone in the radius `r`. -/
theorem maxBallDeg_mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (x : RootedTreeClass) :
    maxBallDeg r₁ x ≤ maxBallDeg r₂ x := by
  obtain ⟨y, hy⟩ := RootedCountableClass.exists_rep x.1.1
  have hlf : y.IsLocallyFinite := by
    have h := x.1.2; rwa [← hy, RootedCountableClass.isLocallyFinite_mk] at h
  unfold maxBallDeg; rw [← hy, RootedCountableClass.lift_mk, RootedCountableClass.lift_mk]
  exact csSup_le_csSup ((hlf.finite_closedBallSet y.root r₂).image _).bddAbove
    ⟨_, y.root, by simp, rfl⟩ (image_mono (closedBallSet_mono y.graph y.root hr))
/-- `maxBallDeg r` depends only on the closed `(r + 1)`-ball. -/
theorem maxBallDeg_treeBall_succ (r : ℕ) (x : RootedTreeClass) :
    maxBallDeg r (treeBall (r + 1) x) = maxBallDeg r x := by
  obtain ⟨y, hy⟩ := RootedCountableClass.exists_rep x.1.1
  have hmk : RootedCountableClass.mk (y.closedBall (r + 1)) = (treeBall (r + 1) x).1.1 := by
    rw [treeBall_val, ← hy, RootedCountableClass.ballClass_mk]
  let e := y.closedBallPointedIso (r + 1)
  have hnc : ∀ u : y.graph.closedBallSet y.root (r + 1), u.1 ∈ y.graph.closedBallSet y.root r →
      ((y.ballGraph (r + 1)).neighborSet u).ncard = (y.graph.neighborSet u.1).ncard :=
    fun u hu ↦ by
      have himg : Subtype.val '' ((y.ballGraph (r + 1)).neighborSet u) =
          y.graph.neighborSet u.1 := by
        ext w; simp only [mem_image, mem_neighborSet]
        exact ⟨fun ⟨_, hz, hw⟩ ↦ hw ▸ hz, fun hadj ↦ ⟨⟨w, y.graph.edist_triangle.trans
          (add_le_add hu (edist_eq_one_iff_adj.mpr hadj).le)⟩, hadj, rfl⟩⟩
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  refine le_antisymm ((maxBallDeg_le_iff_rep hmk).mpr fun v hv ↦ ?_)
    ((maxBallDeg_le_iff_rep hy).mpr fun v hv ↦ ?_)
  · have hv_r : (e v).1 ∈ y.graph.closedBallSet y.root r := by
      have hev : e v ∈ (y.ballGraph (r + 1)).closedBallSet (y.ballRoot (r + 1)) r := by
        simpa using e.toPointedCopy.mapsTo_closedBallSet r hv
      rw [mem_closedBallSet, ← edist_closedBallGraph_root y.graph y.root (r + 1) (e v)]
      simpa [mem_closedBallSet, RootedCountableGraph.ballGraph_def,
        RootedCountableGraph.ballRoot_def] using hev
    rw [ncard_nb_eq_iso e.toIso v, PointedIso.coe_toIso, hnc (e v) hv_r]
    exact (maxBallDeg_le_iff_rep hy).mp le_rfl (e v).1 hv_r
  · let u : y.graph.closedBallSet y.root (r + 1) := ⟨v, closedBallSet_mono _ _ (Nat.le_succ r) hv⟩
    have hu_b : u ∈ (y.ballGraph (r + 1)).closedBallSet (y.ballRoot (r + 1)) r := by
      rw [mem_closedBallSet, RootedCountableGraph.ballGraph_def,
        RootedCountableGraph.ballRoot_def, edist_closedBallGraph_root]; exact hv
    have hle := (maxBallDeg_le_iff_rep hmk).mp le_rfl (e.symm u)
      (e.symm.toPointedCopy.mapsTo_closedBallSet r hu_b)
    rwa [ncard_nb_eq_iso e.toIso (e.symm u), PointedIso.coe_toIso,
      e.apply_symm_apply, hnc u hv] at hle
/-- Real-valued `maxBallDeg r` is `(r + 1)`-local. -/
theorem isRLocal_maxBallDeg (r : ℕ) :
    IsRLocal (r + 1) (fun x : RootedTreeClass ↦ (maxBallDeg r x : ℝ)) :=
  fun x ↦ congrArg Nat.cast (maxBallDeg_treeBall_succ r x)
/-- `rootDeg` is preserved under `treeBall r` for all `r ≥ 1`. -/
theorem rootDeg_treeBall_of_one_le {r : ℕ} (hr : 1 ≤ r) (x : RootedTreeClass) :
    rootDeg (treeBall r x) = rootDeg x := by
  have h1 : ∀ z, rootDeg (treeBall 1 z) = rootDeg z := fun z ↦ by
    simpa [maxBallDeg_zero] using maxBallDeg_treeBall_succ 0 z
  rw [← h1 (treeBall r x), treeBall_treeBall hr x, h1 x]
/-- Real-valued `rootDeg` is `1`-local. -/
theorem isRLocal_rootDeg : IsRLocal 1 (fun x : RootedTreeClass ↦ (rootDeg x : ℝ)) :=
  fun x ↦ congrArg Nat.cast (rootDeg_treeBall_of_one_le le_rfl x)
/-- Predicate asserting that `[T, o] ∈ 𝒯_*` is finite. -/
def IsFiniteTree (x : RootedTreeClass) : Prop :=
  RootedCountableClass.lift (fun y ↦ y.verts.Finite) (fun _ _ ⟨e⟩ ↦ propext <| ⟨fun h ↦ by
      let _ := h.to_subtype; let _ := Finite.of_equiv _ e.toIso.toEquiv; exact Set.toFinite _,
     fun h ↦ by
      let _ := h.to_subtype; let _ := Finite.of_equiv _ e.toIso.toEquiv.symm; exact Set.toFinite _⟩)
    x.1.1
/-- Predicate asserting that `[T, o] ∈ 𝒯_*` is infinite. -/
@[expose] def IsInfiniteTree (x : RootedTreeClass) : Prop := ¬ IsFiniteTree x
/-- Definitional expansion of `IsInfiniteTree`. -/
theorem isInfiniteTree_def (x : RootedTreeClass) : IsInfiniteTree x = ¬ IsFiniteTree x := rfl
/-- Negation of `IsFiniteTree` is `IsInfiniteTree`. -/
@[simp, grind =] theorem not_isFiniteTree_iff {x : RootedTreeClass} :
    ¬ IsFiniteTree x ↔ IsInfiniteTree x := Iff.rfl
/-- Negation of `IsInfiniteTree` is `IsFiniteTree`. -/
@[simp, grind =] theorem not_isInfiniteTree_iff {x : RootedTreeClass} :
    ¬ IsInfiniteTree x ↔ IsFiniteTree x := not_not
/-- Characterization of `IsInfiniteTree` on a concrete representative. -/
theorem isInfiniteTree_iff_rep {x : RootedTreeClass} {y : RootedCountableGraph}
    (hy : RootedCountableClass.mk y = x.1.1) : IsInfiniteTree x ↔ y.verts.Infinite := by
  unfold IsInfiniteTree IsFiniteTree; rw [← hy, RootedCountableClass.lift_mk]; rfl
/-- Every closed `h`-ball of a locally finite rooted tree is finite. -/
theorem isFiniteTree_treeBall (h : ℕ) (x : RootedTreeClass) : IsFiniteTree (treeBall h x) := by
  obtain ⟨y, hy, hf⟩ := RootedCountableClass.ballClass_finite_rep x.1.2 h
  unfold IsFiniteTree; rw [treeBall_val, ← hy, RootedCountableClass.lift_mk]; exact hf
private lemma dist_eq_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {o₁ : V} {o₂ : W} (e : PointedIso G o₁ H o₂) (v : V) : H.dist o₂ (e v) = G.dist o₁ v := by
  simpa [PointedIso.coe_toIso, e.map_root] using e.toIso.dist_eq o₁ v
private lemma ballGraph_dist_root (y : RootedCountableGraph) (h : ℕ)
    (u : y.graph.closedBallSet y.root h) :
    (y.ballGraph h).dist (y.ballRoot h) u = y.graph.dist y.root u.1 :=
  Nat.cast_injective (R := ℕ∞) (by
    rw [RootedCountableGraph.ballGraph_def, RootedCountableGraph.ballRoot_def,
      ((y.graph.connected_closedBallGraph y.root h) _ u).coe_dist_eq_edist,
      edist_closedBallGraph_root, (y.connected y.root u.1).coe_dist_eq_edist])
/-- Height `sup {dist_T(o, v) : v ∈ V(T)}` of a finite rooted tree `[T, o] ∈ 𝒯_*`. -/
noncomputable def treeHeight (x : RootedTreeClass) : ℕ :=
  RootedCountableClass.lift (fun y ↦ sSup ((fun v : y.verts ↦ y.graph.dist y.root v) '' Set.univ))
    (fun _ _ ⟨e⟩ ↦ by
      congr 1; ext d; simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨v, hd⟩ ↦ ⟨e v, (dist_eq_iso e v).trans hd⟩,
        fun ⟨w, hd⟩ ↦ ⟨e.symm w, (dist_eq_iso e.symm w).trans hd⟩⟩) x.1.1
/-- Upper-bound characterization of `treeHeight x` for finite rooted trees. -/
theorem IsFiniteTree.treeHeight_le_iff_rep {x : RootedTreeClass} (hx : IsFiniteTree x) {r : ℕ}
    {y : RootedCountableGraph} (hy : RootedCountableClass.mk y = x.1.1) :
    treeHeight x ≤ r ↔ ∀ v : y.verts, y.graph.dist y.root v ≤ r := by
  have hy_fin : y.verts.Finite := by
    unfold IsFiniteTree at hx; rwa [← hy, RootedCountableClass.lift_mk] at hx
  let _ : Finite y.verts := hy_fin.to_subtype
  have hne : ((fun v : y.verts ↦ y.graph.dist y.root v) '' Set.univ).Nonempty :=
    ⟨0, ⟨y.root, trivial, SimpleGraph.dist_self⟩⟩
  unfold treeHeight
  rw [← hy, RootedCountableClass.lift_mk, csSup_le_iff (Set.toFinite _).bddAbove hne]
  simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
/-- The height of `treeBall h x` is at most `h`. -/
theorem treeHeight_treeBall_le (h : ℕ) (x : RootedTreeClass) : treeHeight (treeBall h x) ≤ h := by
  obtain ⟨y, hy⟩ := RootedCountableClass.exists_rep x.1.1
  have hmk : RootedCountableClass.mk (y.closedBall h) = (treeBall h x).1.1 := by
    rw [treeBall_val, ← hy, RootedCountableClass.ballClass_mk]
  rw [(isFiniteTree_treeBall h x).treeHeight_le_iff_rep hmk]; intro v
  rw [← dist_eq_iso (y.closedBallPointedIso h) v, ballGraph_dist_root]
  exact Nat.cast_le.mp
    ((y.connected y.root _).coe_dist_eq_edist.trans_le ((y.closedBallPointedIso h) v).2)
/-- A finite rooted tree of height at most `r` equals its own closed `r`-ball. -/
theorem IsFiniteTree.treeBall_eq_self {x : RootedTreeClass} (hx : IsFiniteTree x) {r : ℕ}
    (hr : treeHeight x ≤ r) : treeBall r x = x := by
  obtain ⟨y, hy⟩ := RootedCountableClass.exists_rep x.1.1
  have hdist := (hx.treeHeight_le_iff_rep hy).mp hr; refine Subtype.ext <| Subtype.ext ?_
  rw [treeBall_val, ← hy, RootedCountableClass.ballClass_mk, RootedCountableClass.mk_eq_iff]
  have huniv : y.graph.closedBallSet y.root r = Set.univ := by
    ext v
    simp only [mem_closedBallSet, mem_univ, iff_true, ← (y.connected y.root v).coe_dist_eq_edist]
    exact Nat.cast_le.mpr (hdist v)
  let isoFull : PointedIso (y.ballGraph r) (y.ballRoot r) y.graph y.root :=
    { toIso := { toEquiv := ⟨Subtype.val, fun v ↦ ⟨v, huniv ▸ trivial⟩,
                   fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
                 map_rel_iff' := Iff.rfl }
      map_root' := rfl }
  exact ⟨(y.closedBallPointedIso r).trans isoFull⟩
private lemma tree_path_len {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) : p.length = G.dist u v := by
  obtain ⟨q, hq, hlen⟩ := (hT.connected u v).exists_path_of_dist
  rw [(hT.existsUnique_path u v).unique hp hq, hlen]
private lemma tree_dist_getVert {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) {k : ℕ} (hk : k ≤ p.length) :
    G.dist u (p.getVert k) = k := by
  classical
  have hm := p.getVert_mem_support k
  exact (tree_path_len hT (hp.takeUntil hm)).symm.trans
    (hp.getVert_injOn hk (p.length_takeUntil_le_length hm)
      (p.getVert_length_takeUntil hm).symm).symm
/-- Every closed `h`-ball of an infinite rooted tree has exact height `h`. -/
theorem IsInfiniteTree.treeHeight_treeBall {x : RootedTreeClass} (hx : IsInfiniteTree x) (h : ℕ) :
    treeHeight (treeBall h x) = h := by
  refine le_antisymm (treeHeight_treeBall_le h x) ?_; rcases Nat.eq_zero_or_pos h with rfl | _
  · exact Nat.zero_le _
  · by_contra hlt; obtain ⟨y, hy⟩ := RootedCountableClass.exists_rep x.1.1
    have hlf : y.IsLocallyFinite := by
      have hx_lf := x.1.2; rwa [← hy, RootedCountableClass.isLocallyFinite_mk] at hx_lf
    have hyT : y.graph.IsTree := by
      have hx_t := x.2; rwa [← hy, isTreeCountableClass_mk] at hx_t
    obtain ⟨w, -, hw_not⟩ := ((Set.infinite_univ_iff.mpr
      ((isInfiniteTree_iff_rep hy).mp hx).to_subtype).sdiff
        (hlf.finite_closedBallSet y.root (h - 1))).nonempty
    have hdg : h ≤ y.graph.dist y.root w := by_contra fun _ ↦ hw_not <| by
      rw [mem_closedBallSet, ← (y.connected y.root w).coe_dist_eq_edist]
      exact Nat.cast_le.mpr (by omega)
    obtain ⟨p, hp, hpl⟩ := (y.connected y.root w).exists_path_of_dist
    have hzd := tree_dist_getVert hyT hp (hpl ▸ hdg)
    have hzm : p.getVert h ∈ y.graph.closedBallSet y.root h := by
      rw [mem_closedBallSet, ← (y.connected y.root _).coe_dist_eq_edist, hzd]
    have hmk : RootedCountableClass.mk (y.closedBall h) = (treeBall h x).1.1 := by
      rw [treeBall_val, ← hy, RootedCountableClass.ballClass_mk]
    let e := y.closedBallPointedIso h
    have h1 := ((isFiniteTree_treeBall h x).treeHeight_le_iff_rep hmk).mp
      (by omega : _ ≤ h - 1) (e.symm ⟨p.getVert h, hzm⟩)
    rw [← dist_eq_iso e (e.symm _), e.apply_symm_apply, ballGraph_dist_root, hzd] at h1; omega
/-- A locally finite rooted tree is infinite iff every closed `h`-ball has height `h`. -/
theorem isInfiniteTree_iff_forall_treeHeight_treeBall (x : RootedTreeClass) :
    IsInfiniteTree x ↔ ∀ h : ℕ, treeHeight (treeBall h x) = h :=
  ⟨fun hx h ↦ hx.treeHeight_treeBall h, fun hall hfin ↦ by
    have hH := hall (treeHeight x + 1); rw [hfin.treeBall_eq_self (Nat.le_succ _)] at hH; omega⟩
/-- The set of infinite rooted trees is Borel measurable (`G_δ`) in `RootedTreeClass`. -/
theorem measurableSet_setOf_isInfiniteTree :
    MeasurableSet {x : RootedTreeClass | IsInfiniteTree x} := by
  rw [show {x : RootedTreeClass | IsInfiniteTree x} =
      ⋂ h : ℕ, {x : RootedTreeClass | (treeHeight (treeBall h x) : ℝ) = (h : ℝ)} by
    ext x; simp [isInfiniteTree_iff_forall_treeHeight_treeBall]]
  exact MeasurableSet.iInter fun h ↦ (isClosed_eq (IsRLocal.continuous (r := h) fun x ↦
    congrArg (fun z ↦ (treeHeight z : ℝ)) (treeBall_idem h x)) continuous_const).measurableSet
private lemma iso_rayEquiv_fwd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) {q₁ q₂ : G.Ray} (hq : G.RayEquiv q₁ q₂) :
    H.RayEquiv (f.mapRay q₁) (f.mapRay q₂) := by
  intro K hK; have hpre : (f ⁻¹' K).Finite := hK.preimage f.injective.injOn
  obtain ⟨N₁, hN₁⟩ := q₁.eventually_mem_endComponent hpre
  obtain ⟨N₂, hN₂⟩ := q₂.eventually_mem_endComponent hpre
  obtain ⟨N₃, hN₃⟩ := (f.mapRay q₁).eventually_mem_endComponent hK; let M := max (max N₁ N₂) N₃
  obtain ⟨hm₁, hc₁⟩ := hN₁ M ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨hm₂, hc₂⟩ := hq hpre ▸ hN₂ M ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨w⟩ := ConnectedComponent.exact (hc₁.trans hc₂.symm)
  let hm : G.induce (f ⁻¹' K)ᶜ →g H.induce Kᶜ := ⟨fun u ↦ ⟨f u.1, u.2⟩, fun h ↦ f.map_adj_iff.mpr h⟩
  have hconn : H.componentComplMk (K := K) (show f (q₁.1 M) ∉ K from hm₁) =
      H.componentComplMk (K := K) (show f (q₂.1 M) ∉ K from hm₂) :=
    ConnectedComponent.sound ⟨(w.map hm).copy rfl rfl⟩
  refine (((f.mapRay q₂).endComponent_eq_iff hK).mpr ⟨M, fun n hn ↦ ?_⟩).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => exact ⟨hm₂, hconn.symm.trans (hN₃ M (le_max_right _ _)).2⟩
  | succ d ih => exact ⟨(hN₂ (M + d + 1) (by omega)).1, (H.componentComplMk_eq_of_adj
      (hN₂ (M + d + 1) (by omega)).1 (hN₂ (M + d) (by omega)).1
      ((f.mapRay q₂).adj (M + d)).symm).trans (ih (by omega)).2⟩
private lemma iso_isOneEnded_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsOneEnded ↔ H.IsOneEnded := by
  let φ : G.GraphEnd ≃ H.GraphEnd := ⟨Quotient.lift (fun r ↦ (e.mapRay r).toEnd)
       (fun _ _ h ↦ Ray.toEnd_eq_iff.mpr (iso_rayEquiv_fwd e h)),
     Quotient.lift (fun r ↦ (e.symm.mapRay r).toEnd)
       (fun _ _ h ↦ Ray.toEnd_eq_iff.mpr (iso_rayEquiv_fwd e.symm h)),
     GraphEnd.ind fun r ↦ congrArg Ray.toEnd (by ext; exact e.symm_apply_apply _),
     GraphEnd.ind fun r ↦ congrArg Ray.toEnd (by ext; exact e.apply_symm_apply _)⟩
  rw [isOneEnded_iff_nonempty_and_subsingleton, isOneEnded_iff_nonempty_and_subsingleton]
  exact ⟨fun ⟨⟨ω⟩, _⟩ ↦ ⟨⟨φ ω⟩, φ.symm.injective.subsingleton⟩,
    fun ⟨⟨ω⟩, _⟩ ↦ ⟨⟨φ.symm ω⟩, φ.injective.subsingleton⟩⟩
/-- Predicate asserting that `[T, o] ∈ 𝒯_*` is one-ended. -/
def IsOneEndedTree (x : RootedTreeClass) : Prop :=
  RootedCountableClass.lift (fun y ↦ y.graph.IsOneEnded)
    (fun _ _ ⟨e⟩ ↦ propext (iso_isOneEnded_iff e.toIso)) x.1.1
/-- Characterization of `IsOneEndedTree` on a concrete representative. -/
theorem isOneEndedTree_iff_rep {x : RootedTreeClass} {y : RootedCountableGraph}
    (hy : RootedCountableClass.mk y = x.1.1) : IsOneEndedTree x ↔ y.graph.IsOneEnded := by
  unfold IsOneEndedTree; rw [← hy, RootedCountableClass.lift_mk]
private def hasAncGraph {V : Type*} (G : SimpleGraph V) (o : V) (s h : ℕ) : Prop :=
  ∃ u : V, G.dist o u = s ∧ ∀ (z : V) (p : G.Walk o z), p.IsPath → h ≤ p.length → u ∈ p.support
private lemma hasAncGraph_fwd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {a : V} {b : W} (f : PointedIso G a H b) {s h : ℕ} (hs : hasAncGraph G a s h) :
    hasAncGraph H b s h := by
  obtain ⟨u, hd, hp⟩ := hs; refine ⟨f u, (dist_eq_iso f u).trans hd, fun z p hpp hl ↦ ?_⟩
  let q : G.Walk a (f.symm z) := (p.map f.symm.toIso.toHom).copy f.symm.map_root rfl
  have hsup : q.support = p.support.map f.symm := by simp [q]
  have hql : h ≤ q.length := by dsimp only [q]; rw [Walk.length_copy, Walk.length_map]; exact hl
  obtain ⟨w, hw, hfw⟩ := List.mem_map.mp (hsup ▸ hp _ q
    (Walk.IsPath.mk' (hsup ▸ hpp.support_nodup.map f.symm.toIso.injective)) hql)
  exact (show f u = w by rw [← hfw, f.apply_symm_apply]) ▸ hw
private def classHasAnc (s h : ℕ) : RootedCountableClass → Prop :=
  RootedCountableClass.lift (fun y ↦ hasAncGraph y.graph y.root s h)
    (fun _ _ ⟨e⟩ ↦ propext ⟨hasAncGraph_fwd e, hasAncGraph_fwd e.symm⟩)
/-- Shell `O(s) ⊆ 𝒯_*` of infinite trees with a common level-`s` ancestor for all paths from the
root of length at least some `h ≥ s`. -/
def oneEndedShell (s : ℕ) : Set RootedTreeClass :=
  {x : RootedTreeClass | IsInfiniteTree x ∧ ∃ h ≥ s, classHasAnc s h x.1.1}
/-- Membership characterization of `oneEndedShell s` on a concrete representative. -/
theorem mem_oneEndedShell_iff_rep {s : ℕ} {x : RootedTreeClass} {y : RootedCountableGraph}
    (hy : RootedCountableClass.mk y = x.1.1) :
    x ∈ oneEndedShell s ↔ y.verts.Infinite ∧ ∃ h ≥ s, ∃ u : y.verts, y.graph.dist y.root u = s ∧
      ∀ (z : y.verts) (p : y.graph.Walk y.root z), p.IsPath → h ≤ p.length → u ∈ p.support := by
  unfold oneEndedShell classHasAnc
  rw [mem_ofPred_eq, isInfiniteTree_iff_rep hy, ← hy]; simp [hasAncGraph]
private lemma classHasAnc_treeBall {s h : ℕ} (hsh : s ≤ h) (x : RootedTreeClass) :
    classHasAnc s h (treeBall h x).1.1 ↔ classHasAnc s h x.1.1 := by
  classical
  obtain ⟨y, hy⟩ := RootedCountableClass.exists_rep x.1.1
  have hyT : y.graph.IsTree := by have hx_t := x.2; rwa [← hy, isTreeCountableClass_mk] at hx_t
  unfold classHasAnc
  rw [treeBall_val, ← hy, RootedCountableClass.ballClass_mk,
    RootedCountableClass.lift_mk, RootedCountableClass.lift_mk]
  refine (Iff.intro (hasAncGraph_fwd (y.closedBallPointedIso h))
    (hasAncGraph_fwd (y.closedBallPointedIso h).symm)).trans ?_
  refine ⟨fun ⟨u, hd, hp⟩ ↦ ⟨u.1, (ballGraph_dist_root y h u).symm.trans hd, fun z p hpp hl ↦ ?_⟩,
    fun ⟨u, hd, hp⟩ ↦ ?_⟩
  · have hz' := p.getVert_mem_support h; let q := p.takeUntil (p.getVert h) hz'
    have hqp := hpp.takeUntil hz'
    have hql : q.length = h := (hpp.getVert_injOn hl (p.length_takeUntil_le_length hz')
      (p.getVert_length_takeUntil hz').symm).symm
    have hqs : ∀ w ∈ q.support, w ∈ y.graph.closedBallSet y.root h := fun w hw ↦ by
      rw [mem_closedBallSet, ← (y.connected y.root w).coe_dist_eq_edist,
        ← tree_path_len hyT (hqp.takeUntil hw)]
      exact Nat.cast_le.mpr ((q.length_takeUntil_le_length hw).trans_eq hql)
    let qb : (y.ballGraph h).Walk (y.ballRoot h) ⟨_, hqs _ q.end_mem_support⟩ := liftWalkCB q hqs
    have hqbp : qb.IsPath :=
      Walk.IsPath.mk' (.of_map Subtype.val ((liftWalkCB_supp q hqs).symm ▸ hqp.support_nodup))
    exact Walk.support_takeUntil_subset_support p hz' (liftWalkCB_supp q hqs ▸
      List.mem_map_of_mem (hp _ qb hqbp (hql.symm.trans (liftWalkCB_len q hqs).symm).le))
  · have hub : u ∈ y.graph.closedBallSet y.root h := by
      rw [mem_closedBallSet, ← (y.connected y.root u).coe_dist_eq_edist, hd]
      exact Nat.cast_le.mpr hsh
    refine ⟨⟨u, hub⟩, (ballGraph_dist_root y h ⟨u, hub⟩).trans hd, fun z p hpp hl ↦ ?_⟩
    let emb : y.ballGraph h →g y.graph := (Embedding.induce (y.graph.closedBallSet y.root h)).toHom
    have hstart : emb (y.ballRoot h) = y.root := y.ballRoot_val h; have hend : emb z = z.1 := by rfl
    let pm : y.graph.Walk y.root z.1 := (p.map emb).copy hstart hend
    have hpm_s : pm.support = p.support.map Subtype.val := by
      dsimp only [pm]; rw [Walk.support_copy, Walk.support_map]; rfl
    have hpml : h ≤ pm.length := by
      dsimp only [pm]; rw [Walk.length_copy, Walk.length_map]; exact hl
    obtain ⟨w, hw, heq⟩ := List.mem_map.mp (hpm_s ▸ hp z.1 pm
      (Walk.IsPath.mk' (hpm_s ▸ hpp.support_nodup.map Subtype.val_injective)) hpml)
    exact (show w = ⟨u, hub⟩ from Subtype.ext heq) ▸ hw
/-- Every shell `oneEndedShell s` is Borel measurable in `RootedTreeClass`. -/
theorem measurableSet_oneEndedShell (s : ℕ) : MeasurableSet (oneEndedShell s) := by
  rw [show oneEndedShell s = {x | IsInfiniteTree x} ∩
      ⋃ (h : ℕ) (_ : s ≤ h), {x : RootedTreeClass | classHasAnc s h x.1.1} by
    ext; simp only [oneEndedShell, mem_ofPred_eq, mem_inter_iff, mem_iUnion, exists_prop]]
  refine measurableSet_setOf_isInfiniteTree.inter
    (MeasurableSet.biUnion (Set.countable_univ.mono (subset_univ _)) fun h hsh ↦ ?_)
  classical
  let ind : RootedTreeClass → ℝ := fun x ↦ if classHasAnc s h x.1.1 then 1 else 0
  have hloc : IsRLocal h ind := fun x ↦ by dsimp [ind]; rw [classHasAnc_treeBall hsh]
  rw [show {x : RootedTreeClass | classHasAnc s h x.1.1} = {x | ind x = 1} by ext; simp [ind]]
  exact (isClosed_eq hloc.continuous continuous_const).measurableSet
private lemma exists_ray_start_eq {V : Type*} {G : SimpleGraph V} (hc : G.Connected)
    (o : V) (r : G.Ray) : ∃ r' : G.Ray, r'.1 0 = o ∧ G.RayEquiv r' r := by
  classical
  obtain ⟨q, hq⟩ := (hc o (r.1 0)).exists_isPath
  obtain ⟨N₀, hN₀⟩ := r.eventually_notMem_of_finite (List.finite_toSet q.support)
  have hSb : BddAbove {n : ℕ | r.1 n ∈ q.support} :=
    ⟨N₀, fun n hn ↦ by_contra fun _ ↦ hN₀ n (by omega) hn⟩
  let m := sSup {n : ℕ | r.1 n ∈ q.support}
  have hmm : r.1 m ∈ q.support := Nat.sSup_mem ⟨0, q.end_mem_support⟩ hSb
  let p := q.takeUntil (r.1 m) hmm; have hp := hq.takeUntil hmm; let L := p.length
  have hpn : ∀ k ≥ 1, r.1 (m + k) ∉ p.support := fun k _ hm ↦ not_le_of_gt
    (by omega : m < m + k) (le_csSup hSb (Walk.support_takeUntil_subset_support q hmm hm))
  let f : ℕ → V := fun i ↦ if i ≤ L then p.getVert i else r.1 (m + (i - L))
  have hf_a : ∀ i, G.Adj (f i) (f (i + 1)) := fun i ↦ by
    rcases lt_trichotomy i L with hlt | rfl | hgt
    · simp only [f, hlt.le, show i + 1 ≤ L by omega, ↓reduceIte]; exact p.adj_getVert_succ hlt
    · simp only [f, le_rfl, show ¬ (L + 1 ≤ L) by omega, ↓reduceIte, add_tsub_cancel_left]
      simpa [L, Walk.getVert_length] using r.adj m
    · simp only [f, show ¬ (i ≤ L) by omega, show ¬ (i + 1 ≤ L) by omega, ↓reduceIte,
        show m + (i + 1 - L) = (m + (i - L)) + 1 by omega]; exact r.adj _
  have hf_i : Function.Injective f := fun i j hij ↦ by
    by_cases hi : i ≤ L <;> by_cases hj : j ≤ L <;> simp only [f, hi, hj, ↓reduceIte] at hij
    · exact hp.getVert_injOn hi hj hij
    · exact (hpn (j - L) (by omega) (hij ▸ p.getVert_mem_support i)).elim
    · exact (hpn (i - L) (by omega) (hij.symm ▸ p.getVert_mem_support j)).elim
    · have hinj := r.injective hij; omega
  let r' : G.Ray := ⟨f, hf_i, hf_a⟩
  refine ⟨r', by simp [r', f], fun K hK ↦ ?_⟩; obtain ⟨N, hN⟩ := r.eventually_mem_endComponent hK
  refine (r'.endComponent_eq_iff hK).mpr ⟨L + 1 + N, fun i hi ↦ ?_⟩
  change f i ∈ r.endComponent hK; simp only [f, show ¬ (i ≤ L) by omega, ↓reduceIte]
  exact hN (m + (i - L)) (by omega)
private def rayWalk {V : Type*} {G : SimpleGraph V} (r : G.Ray) : ∀ n : ℕ, G.Walk (r.1 0) (r.1 n)
  | 0 => .nil
  | n + 1 => (rayWalk r n).concat (r.adj n)
private lemma rayWalk_props {V : Type*} {G : SimpleGraph V} (r : G.Ray) (n : ℕ) :
    (rayWalk r n).support = (List.range (n + 1)).map r.1 ∧ (rayWalk r n).length = n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => exact ⟨by
      rw [rayWalk, Walk.support_concat, ih.1, List.range_succ (n := n + 1),
        List.map_append, List.map_singleton],
      by rw [rayWalk, Walk.length_concat, ih.2]⟩
private lemma rayWalk_isPath {V : Type*} {G : SimpleGraph V} (r : G.Ray) (n : ℕ) :
    (rayWalk r n).IsPath :=
  Walk.IsPath.mk' ((rayWalk_props r n).1 ▸ List.nodup_range.map r.injective)
private lemma rayWalk_getVert {V : Type*} {G : SimpleGraph V} (r : G.Ray) {k n : ℕ} (hk : k ≤ n) :
    (rayWalk r n).getVert k = r.1 k := by
  rw [Walk.getVert_eq_support_getElem _ ((rayWalk_props r n).2.symm ▸ hk)]
  simp [(rayWalk_props r n).1]
/-- Countable shell intersection characterization `{IsOneEndedTree} = ⋂ s, O(s)`. -/
theorem setOf_isOneEndedTree_eq_iInter :
    {x : RootedTreeClass | IsOneEndedTree x} = ⋂ s : ℕ, oneEndedShell s := by
  classical
  ext x; simp only [mem_ofPred_eq, mem_iInter]
  obtain ⟨y, hy⟩ := RootedCountableClass.exists_rep x.1.1
  have hlf : y.IsLocallyFinite := by
    have hx_lf := x.1.2; rwa [← hy, RootedCountableClass.isLocallyFinite_mk] at hx_lf
  have hTree : y.graph.IsTree := by
    have hx_t := x.2; rwa [← hy, isTreeCountableClass_mk] at hx_t
  rw [isOneEndedTree_iff_rep hy]; simp_rw [mem_oneEndedShell_iff_rep hy]
  refine ⟨fun hone s ↦ ?_, fun hall ↦ ?_⟩
  · have hinf : y.verts.Infinite := fun hf ↦ by
      let _ := hf.to_subtype; exact not_isOneEnded_of_finite y.graph hone
    refine ⟨hinf, ?_⟩; rcases Nat.eq_zero_or_pos s with rfl | _
    · exact ⟨0, le_rfl, y.root, by simp, fun _ p _ _ ↦ p.start_mem_support⟩
    · obtain ⟨u_end⟩ := hone; obtain ⟨r_init, -⟩ : ∃ r : y.graph.Ray, r.toEnd = u_end.default :=
        GraphEnd.ind (fun r ↦ ⟨r, rfl⟩) u_end.default
      obtain ⟨r₀, hr₀_z, _⟩ := exists_ray_start_eq y.connected y.root r_init; let u := r₀.1 s
      have hu_d : y.graph.dist y.root u = s :=
        (tree_path_len hTree ((Walk.isPath_copy (rayWalk r₀ s) hr₀_z rfl).mpr
          (rayWalk_isPath r₀ s))).symm.trans (by simp [(rayWalk_props r₀ s).2])
      by_contra hnot; push Not at hnot
      let up : ∀ z : y.verts, y.graph.Walk y.root z :=
        fun z ↦ (y.connected y.root z).exists_path_of_dist.choose
      have hup : ∀ z, (up z).IsPath ∧ (up z).length = y.graph.dist y.root z :=
        fun z ↦ (y.connected y.root z).exists_path_of_dist.choose_spec
      let Bad : Set y.verts := {z | s ≤ y.graph.dist y.root z ∧ u ∉ (up z).support}
      have hBi : Bad.Infinite := fun hf ↦ by
        obtain ⟨M, hM⟩ := (hf.image (y.graph.dist y.root)).bddAbove
        obtain ⟨z, p, hp, hlen, hun⟩ := hnot (s + M + 1) (by omega) u hu_d
        have hdist_z : s + M + 1 ≤ y.graph.dist y.root z := tree_path_len hTree hp ▸ hlen
        have hleM := hM
          ⟨z, ⟨by omega, ((hTree.existsUnique_path y.root z).unique hp (hup z).1) ▸ hun⟩, rfl⟩
        omega
      let Desc : y.verts → Set y.verts :=
        fun w ↦ {z | s ≤ y.graph.dist y.root z ∧ (up z).getVert s = w}
      have hBs : Bad ⊆ ⋃ w ∈ y.graph.closedBallSet y.root s \ {u}, Desc w := fun z ⟨hzs, hzn⟩ ↦ by
          have hwd := tree_dist_getVert hTree (hup z).1 ((hup z).2.symm ▸ hzs)
          refine mem_biUnion ⟨?_, fun hwu ↦ hzn (hwu ▸ (up z).getVert_mem_support s)⟩ ⟨hzs, rfl⟩
          rw [mem_closedBallSet, ← (y.connected y.root _).coe_dist_eq_edist, hwd]
      obtain ⟨w₀, hw₀m, hw₀i⟩ : ∃ w₀ ∈ y.graph.closedBallSet y.root s \ {u},
          (Desc w₀).Infinite := by
        by_contra! hf; exact hBi (((hlf.finite_closedBallSet y.root s).sdiff.biUnion hf).subset hBs)
      obtain ⟨z₀, hz₀⟩ := hw₀i.nonempty
      have hw₀d : y.graph.dist y.root w₀ = s :=
        hz₀.2 ▸ tree_dist_getVert hTree (hup z₀).1 ((hup z₀).2.symm ▸ hz₀.1)
      have hw₀D : w₀ ∈ Desc w₀ :=
        ⟨hw₀d.symm.le, by simpa [(hup w₀).2.trans hw₀d] using (up w₀).getVert_length⟩
      have hgd : ∀ {z} (hz : z ∈ Desc w₀) {k}, s ≤ k → k ≤ (up z).length →
          (up z).getVert k ∈ Desc w₀ := by
        intro z hz k hsk hkz; let yk := (up z).getVert k; have hm := (up z).getVert_mem_support k
        have heq := (hTree.existsUnique_path y.root yk).unique ((hup z).1.takeUntil hm) (hup yk).1
        have hd := tree_dist_getVert hTree (hup z).1 hkz
        have hsk' : s ≤ ((up z).takeUntil yk hm).length :=
          ((tree_path_len hTree ((hup z).1.takeUntil hm)).trans hd).symm ▸ hsk
        exact ⟨hd.symm ▸ hsk, by rw [← heq, Walk.getVert_takeUntil hm hsk', hz.2]⟩
      have hDc : (y.graph.induce (Desc w₀)).Connected := by
        have hr : ∀ z : Desc w₀, (y.graph.induce (Desc w₀)).Reachable ⟨w₀, hw₀D⟩ z :=
          fun ⟨z, hz⟩ ↦ by
            have hs : ∀ d (hd : s + d ≤ (up z).length),
                (y.graph.induce (Desc w₀)).Reachable ⟨w₀, hw₀D⟩
                  ⟨(up z).getVert (s + d), hgd hz (Nat.le_add_right s d) hd⟩ := by
              intro d; induction d with
              | zero =>
                intro _; exact (show (⟨(up z).getVert (s + 0), _⟩ : Desc w₀) = ⟨w₀, hw₀D⟩ from
                  Subtype.ext (by simpa using hz.2)) ▸ .refl _
              | succ d ih =>
                intro hd
                exact (ih (by omega)).trans (Adj.reachable ((up z).adj_getVert_succ (by omega)))
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ((hup z).2.symm ▸ hz.1)
            have hfin := hs d hd.symm.le
            rwa [show (⟨(up z).getVert (s + d), _⟩ : Desc w₀) = ⟨z, hz⟩ from
              Subtype.ext (show (up z).getVert (s + d) = z by
                rw [← hd, Walk.getVert_length])] at hfin
        exact (connected_iff _).mpr ⟨fun a b ↦ (hr a).symm.trans (hr b), ⟨⟨w₀, hw₀D⟩⟩⟩
      let _ : Infinite (Desc w₀) := hw₀i.to_subtype
      obtain ⟨rH, hrH⟩ := hDc.exists_infinite_neighborSet_or_exists_isRay.resolve_left
        fun ⟨v, hv⟩ ↦ hv ((hlf.induce _) v)
      let r₁ : y.graph.Ray := ⟨fun n ↦ (rH n).1, Subtype.val_injective.comp hrH.1, hrH.2⟩
      let K := y.graph.closedBallSet y.root (s - 1)
      have hKf := hlf.finite_closedBallSet y.root (s - 1)
      have hstep : ∀ {a b}, y.graph.Adj a b → s ≤ y.graph.dist y.root b →
          y.graph.dist y.root a = y.graph.dist y.root b + 1 →
          (up a).getVert s = (up b).getVert s := by
        intro a b hadj hbs hab
        have han : a ∉ (up b).support := fun hm ↦ by
          have h1 := tree_path_len hTree ((hup b).1.takeUntil hm)
          have h2 := (up b).length_takeUntil_le_length hm; rw [(hup b).2] at h2; omega
        rw [(hTree.existsUnique_path y.root a).unique (hup a).1 ((hup b).1.concat han hadj.symm),
          Walk.concat_eq_append, Walk.getVert_append']
        have hslen : s ≤ (up b).length := (hup b).2.symm ▸ hbs; split_ifs; rfl
      have hwk : ∀ {a b : (Kᶜ : Set y.verts)},
          (y.graph.induce Kᶜ).Walk a b → a.1 ∈ Desc w₀ → b.1 ∈ Desc w₀ := by
        intro a b w; induction w with
        | nil => exact id
        | @cons a v _ hadj _ ih =>
          intro ha; apply ih
          have hvs : s ≤ y.graph.dist y.root v.1 := by_contra fun _ ↦ v.2 <| by
            rw [mem_closedBallSet, ← (y.connected y.root v.1).coe_dist_eq_edist]
            exact Nat.cast_le.mpr (by omega)
          rcases hTree.dist_eq_dist_add_one_of_adj y.root hadj with h1 | h2
          exacts [⟨hvs, (hstep hadj hvs h1).symm.trans ha.2⟩,
            ⟨hvs, (hstep hadj.symm ha.1 h2).trans ha.2⟩]
      have heq := (Ray.toEnd_eq_iff.mp ((u_end.uniq r₁.toEnd).trans (u_end.uniq r₀.toEnd).symm)) hKf
      obtain ⟨N₁, hN₁⟩ := r₁.eventually_mem_endComponent hKf
      obtain ⟨N₂, hN₂⟩ := r₀.eventually_mem_endComponent hKf; let M := max (max N₁ N₂) s
      obtain ⟨_, hc₁⟩ := hN₁ M ((le_max_left _ _).trans (le_max_left _ _))
      obtain ⟨_, hc₂⟩ := heq ▸ hN₂ M ((le_max_right _ _).trans (le_max_left _ _))
      obtain ⟨wK⟩ := ConnectedComponent.exact (hc₁.trans hc₂.symm)
      have hr₀M : r₀.1 M ∈ Desc w₀ := hwk wK (rH M).2
      have hpM := (hTree.existsUnique_path y.root (r₀.1 M)).unique (hup (r₀.1 M)).1
        ((Walk.isPath_copy (rayWalk r₀ M) hr₀_z rfl).mpr (rayWalk_isPath r₀ M))
      exact hw₀m.2 (hr₀M.2.symm.trans
        (by rw [hpM, Walk.getVert_copy]; exact rayWalk_getVert r₀ (le_max_right _ _)))
  · let _ : Infinite y.verts := (hall 0).1.to_subtype
    obtain ⟨r_ex, hr_ex⟩ := y.connected.exists_infinite_neighborSet_or_exists_isRay.resolve_left
      fun ⟨v, hv⟩ ↦ hv (hlf v)
    rw [isOneEnded_iff_nonempty_and_subsingleton]
    refine ⟨⟨Ray.toEnd ⟨r_ex, hr_ex⟩⟩, ⟨GraphEnd.ind fun r₁ ↦ GraphEnd.ind fun r₂ ↦ ?_⟩⟩
    obtain ⟨r₁', hz₁, he₁⟩ := exists_ray_start_eq y.connected y.root r₁
    obtain ⟨r₂', hz₂, he₂⟩ := exists_ray_start_eq y.connected y.root r₂
    have hsame : r₁' = r₂' := Subtype.ext <| funext fun s ↦ by
      obtain ⟨_, h, hsh, u, hu_d, hu_s⟩ := hall s
      have hg : ∀ (r : y.graph.Ray) (hz : r.1 0 = y.root), r.1 s = u := fun r hz ↦ by
        let p := (rayWalk r h).copy hz rfl
        have hp := (Walk.isPath_copy _ hz rfl).mpr (rayWalk_isPath r h)
        have hu := hu_s (r.1 h) p hp (by simp [p, (rayWalk_props r h).2])
        have h1 :=
          ((tree_path_len hTree (hp.takeUntil hu)).trans hu_d) ▸ p.getVert_length_takeUntil hu
        rwa [Walk.getVert_copy, rayWalk_getVert r hsh] at h1
      exact (hg r₁' hz₁).trans (hg r₂' hz₂).symm
    exact Ray.toEnd_eq_iff.mpr (he₁.symm.trans (hsame ▸ he₂))
/-- The set of one-ended rooted locally finite trees is Borel measurable in `RootedTreeClass`. -/
theorem measurableSet_setOf_isOneEndedTree :
    MeasurableSet {x : RootedTreeClass | IsOneEndedTree x} :=
  setOf_isOneEndedTree_eq_iInter ▸ MeasurableSet.iInter measurableSet_oneEndedShell

/-! ### 3. Finite Path Trees `[Q_ℓ, ℓ]` -/

/-- Finite path tree `[Q_ℓ, ℓ] ∈ 𝒯_*` on `{0, ..., ℓ}` rooted at tip `ℓ`. -/
noncomputable def pathTreeClass (ℓ : ℕ) : RootedTreeClass :=
  mkTreeClass (pathGraph (ℓ + 1)) (isTree_pathGraph_add_one ℓ)
    (IsLocallyFinite.of_finite _) (Fin.last ℓ)
/-- Every `pathTreeClass ℓ` is a finite rooted tree. -/
theorem isFiniteTree_pathTreeClass (ℓ : ℕ) : IsFiniteTree (pathTreeClass ℓ) := by
  unfold IsFiniteTree pathTreeClass mkTreeClass; rw [RootedCountableClass.lift_mk]
  let _ := Finite.of_equiv _ (RootedCountableGraph.ofCountablePointedIso (pathGraph (ℓ + 1))
    (connected_pathGraph_add_one ℓ) (Fin.last ℓ)).toIso.toEquiv; exact Set.toFinite _
/-- Root degree of `[Q_0, 0]` is `0`. -/
@[simp] theorem rootDeg_pathTreeClass_zero : rootDeg (pathTreeClass 0) = 0 := by
  rw [pathTreeClass, rootDeg_mkTreeClass]
  have hempty : (pathGraph 1).neighborSet (Fin.last 0) = ∅ := by
    ext u; simp only [mem_neighborSet, mem_empty_iff_false, iff_false]
    exact fun hadj ↦ (pathGraph 1).loopless.irrefl _ (Subsingleton.elim u (Fin.last 0) ▸ hadj)
  rw [hempty, Set.ncard_empty]
/-- Root degree of `[Q_ℓ, ℓ]` is `1` for every `ℓ ≥ 1`. -/
theorem rootDeg_pathTreeClass {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : rootDeg (pathTreeClass ℓ) = 1 := by
  rw [pathTreeClass, rootDeg_mkTreeClass]
  have hnb : (pathGraph (ℓ + 1)).neighborSet (Fin.last ℓ) = {⟨ℓ - 1, by omega⟩} := by
    ext u; simp only [mem_neighborSet, mem_singleton_iff, pathGraph_adj, Fin.ext_iff, Fin.val_last]
    omega
  rw [hnb, Set.ncard_singleton]
private def pathUpWalk (ℓ : ℕ) :
    ∀ k (hk : k ≤ ℓ), (pathGraph (ℓ + 1)).Walk ⟨0, by omega⟩ ⟨k, by omega⟩
  | 0, _ => .nil
  | k + 1, hk => (pathUpWalk ℓ k (by omega)).concat (pathGraph_adj.mpr (Or.inl rfl))
private lemma pathUpWalk_props (ℓ : ℕ) (k : ℕ) (hk : k ≤ ℓ) :
    (pathUpWalk ℓ k hk).support.map Fin.val = List.range (k + 1) ∧
      (pathUpWalk ℓ k hk).length = k := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hs, hl⟩ := ih (by omega)
    exact ⟨by rw [pathUpWalk, Walk.support_concat, List.map_append, hs,
        List.range_succ (n := k + 1), List.map_singleton],
      by rw [pathUpWalk, Walk.length_concat, hl]⟩
/-- The height of `[Q_ℓ, ℓ]` equals `ℓ`. -/
@[simp] theorem treeHeight_pathTreeClass (ℓ : ℕ) : treeHeight (pathTreeClass ℓ) = ℓ := by
  have hT := isTree_pathGraph_add_one ℓ
  let g := RootedCountableGraph.ofCountable (pathGraph (ℓ + 1)) hT.connected (Fin.last ℓ)
  let e := RootedCountableGraph.ofCountablePointedIso (pathGraph (ℓ + 1)) hT.connected (Fin.last ℓ)
  have hmk : RootedCountableClass.mk g = (pathTreeClass ℓ).1.1 := by rfl
  have hd_zero : (pathGraph (ℓ + 1)).dist (Fin.last ℓ) 0 = ℓ := by
    let w : (pathGraph (ℓ + 1)).Walk (Fin.last ℓ) 0 := (pathUpWalk ℓ ℓ le_rfl).reverse
    have hwp : w.IsPath := (Walk.IsPath.mk' (.of_map Fin.val
      ((pathUpWalk_props ℓ ℓ le_rfl).1.symm ▸ List.nodup_range))).reverse
    exact (tree_path_len hT hwp).symm.trans
      ((Walk.length_reverse _).trans (pathUpWalk_props ℓ ℓ le_rfl).2)
  refine le_antisymm ?_ ?_
  · rw [(isFiniteTree_pathTreeClass ℓ).treeHeight_le_iff_rep hmk]; intro v
    rw [← e.apply_symm_apply v, dist_eq_iso e]
    obtain ⟨q, hq, hql⟩ := (hT.connected (Fin.last ℓ) (e.symm v)).exists_path_of_dist
    have hcard : q.support.toFinset.card ≤ ℓ + 1 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin (ℓ + 1))
    rw [List.toFinset_card_of_nodup hq.support_nodup, Walk.length_support, hql] at hcard; omega
  · have hle := ((isFiniteTree_pathTreeClass ℓ).treeHeight_le_iff_rep hmk).mp le_rfl (e 0)
    rwa [dist_eq_iso e 0, hd_zero] at hle
/-- Truncating `pathTreeClass ℓ` at radius `ℓ` leaves it unchanged. -/
@[simp] theorem treeBall_self_pathTreeClass (ℓ : ℕ) :
    treeBall ℓ (pathTreeClass ℓ) = pathTreeClass ℓ :=
  (isFiniteTree_pathTreeClass ℓ).treeBall_eq_self (treeHeight_pathTreeClass ℓ).le

end Papers.arxiv_1709_10506
