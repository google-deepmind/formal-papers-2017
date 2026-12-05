module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glencora Borradaile, Morgan Shirley,
   "Time-dependent shortest paths in bounded treewidth graphs", arXiv:1706.01508,
   https://arxiv.org/abs/1706.01508. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1706_01508.BreakpointBound
public import Papers.arxiv_1706_01508.TreewidthReduction
public import Papers.arxiv_1706_01508.PLSweep

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Star-Mesh Algorithm and Runtime Bound

This module formalizes **Theorem `thm:bounds_on_algorithm`** (`arXiv:1706.01508`, Section 4.2,
`main.tex:336-347`): executing the star-mesh reduction sequence from `thm_reduction_algorithm`
using the linear-time piecewise-linear sweep primitives `plComp` and `plMin` (`PLSweep.lean`)
computes the exact end-to-end arrival function `G.endToEndArrival s d` in
`K * n ^ (O(log^2 w))` (and `n ^ (O(log^2 w))` for linear edges) operations.

It also provides an unconditional non-degenerate joint-hypothesis witness on the 4-cycle
`cycleGraph 4` (`treewidth = 2`, two-piece end-to-end arrival function with a genuine breakpoint
at `t = 2`) simultaneously witnessing the main theorems of the paper.

## Main definitions

* `Papers.arxiv_1706_01508.PLTable`: table of `PLFun` edge arrival representations.
* `Papers.arxiv_1706_01508.PLTable.Represents`: canonical `PLFun` table representation of a
  `TDGraph`.
* `Papers.arxiv_1706_01508.starMeshPairs`, `Papers.arxiv_1706_01508.starMeshStepPL`:
  one star-mesh elimination step performing `plComp` and `plMin` on all ordered pairs of distinct
  neighbors of the eliminated vertex, returning the updated table and exact step count.
* `Papers.arxiv_1706_01508.runReductionPL`: full execution of a `ReductionSeq` on a `PLTable`.

## Main results

* `Papers.arxiv_1706_01508.exists_plTable_of_isPLEdges`: every `TDGraph` with piecewise-linear
  edges admits a canonical `PLTable` representation.
* `Papers.arxiv_1706_01508.thm_bounds_on_algorithm`: exactness and explicit step bound
  `20 * (w + 1)^2 * n * max(1, K) * n ^ (1000 * (Real.log w)^2)` for all `w : ℕ`.
* `Papers.arxiv_1706_01508.thm_bounds_on_algorithm_rpow`: `max(1, K) * n ^ (1015 * (log w)^2)`
  bound for `2 ≤ G.graph.treewidth`.
* `Papers.arxiv_1706_01508.thm_bounds_on_algorithm_linear`: `n ^ (1015 * (log w)^2)` bound for
  linear edge arrival functions and `2 ≤ G.graph.treewidth`.
* `Papers.arxiv_1706_01508.nonvacuity_cycle4_witness`: unconditional non-degenerate witness on
  `Fin 4` (`cycleGraph 4`, `treewidth = 2`) with a genuine breakpoint at `t = 2`.
-/

public section

namespace Papers.arxiv_1706_01508

/-! ### Piecewise-Linear Edge Table and Star-Mesh Step -/

/-- A table storing piecewise-linear arrival functions for all ordered vertex pairs `(u, v)`. -/
abbrev PLTable (V : Type*) := V → V → PLFun

/-- `tbl` canonically represents `G` if every entry `tbl u v` is a valid `PLFun` whose semantics
equals `G.arrival u v` and whose piece count equals `(G.arrival u v).pieceCount`. -/
def PLTable.Represents {V : Type*} (tbl : PLTable V) (G : TDGraph V) : Prop :=
  ∀ u v : V,
    (tbl u v).Valid ∧
    (tbl u v).toArrivalFn = G.arrival u v ∧
    (tbl u v).numPieces = (G.arrival u v).pieceCount

/-- Every `TDGraph` with piecewise-linear edge arrival functions admits a canonical `PLTable`. -/
theorem exists_plTable_of_isPLEdges {V : Type*} (G : TDGraph V) (hPL : G.IsPLEdges) :
    ∃ tbl : PLTable V, tbl.Represents G := by
  have h : ∀ u v : V, ∃ p : PLFun,
      p.Valid ∧ p.toArrivalFn = G.arrival u v ∧ p.numPieces = (G.arrival u v).pieceCount :=
    fun u v ↦ exists_plFun_of_isPiecewiseLinear (hPL.apply u v)
  choose tbl htbl using h
  exact ⟨tbl, htbl⟩

/-- Ordered pairs `(u, v)` of distinct neighbors of `c` in `G` (`2 * deg(c).choose 2` pairs). -/
noncomputable def starMeshPairs {V : Type*} [Finite V] (G : SimpleGraph V) (c : V) :
    Finset ({x : V // x ≠ c} × {x : V // x ≠ c}) := by
  classical
  let _ : Fintype {x : V // x ≠ c} := Fintype.ofFinite _
  exact Finset.univ.filter fun p ↦ G.Adj c p.1.1 ∧ G.Adj c p.2.1 ∧ p.1 ≠ p.2

/-- Membership characterization for `starMeshPairs`. -/
theorem mem_starMeshPairs {V : Type*} [Finite V] {G : SimpleGraph V} {c : V}
    {p : {x : V // x ≠ c} × {x : V // x ≠ c}} :
    p ∈ starMeshPairs G c ↔ G.Adj c p.1.1 ∧ G.Adj c p.2.1 ∧ p.1 ≠ p.2 := by
  classical
  dsimp only [starMeshPairs]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Cardinality bound: `(starMeshPairs G c).card ≤ (G.neighborSet c).ncard ^ 2`. -/
theorem card_starMeshPairs_le {V : Type*} [Finite V] (G : SimpleGraph V) (c : V) :
    (starMeshPairs G c).card ≤ (G.neighborSet c).ncard ^ 2 := by
  classical
  let _ : Fintype {x : V // x ≠ c} := Fintype.ofFinite _
  let N : Finset {x : V // x ≠ c} := Finset.univ.filter fun x ↦ G.Adj c x.1
  have hsub : starMeshPairs G c ⊆ N ×ˢ N := by
    intro p hp
    obtain ⟨h1, h2, _⟩ := mem_starMeshPairs.mp hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
  have hN_card : N.card = (G.neighborSet c).ncard := by
    have himg : Subtype.val '' (N : Set {x : V // x ≠ c}) = G.neighborSet c := by
      ext y
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborSet, N]
      constructor
      · rintro ⟨⟨x, _⟩, hx, rfl⟩; exact hx
      · intro hy; exact ⟨⟨y, (G.ne_of_adj hy).symm⟩, hy, rfl⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  calc (starMeshPairs G c).card
      ≤ (N ×ˢ N).card := Finset.card_le_card hsub
  _ = N.card * N.card := Finset.card_product N N
  _ = (G.neighborSet c).ncard ^ 2 := by rw [hN_card, sq]

/-- One star-mesh elimination step on a `PLTable`: for every ordered pair `(u, v)` of distinct
neighbors of `c`, composes `A_{cv} ∘ A_{uc}` via `plComp` and merges it with `A_{uv}` via `plMin`;
all other entries are untouched. Returns the updated table and exact step count. -/
noncomputable def starMeshStepPL {V : Type*} [Finite V] (G : SimpleGraph V) (c : V)
    (tbl : PLTable V) : PLTable {x : V // x ≠ c} × ℕ := by
  classical
  exact
    (fun u v ↦
      if u ≠ v ∧ G.Adj c u.1 ∧ G.Adj c v.1 then
        let comp := plComp (tbl c v.1) (tbl u.1 c)
        (plMin (tbl u.1 v.1) comp.1).1
      else
        tbl u.1 v.1,
     1 + ∑ p ∈ starMeshPairs G c,
        let comp := plComp (tbl c p.2.1) (tbl p.1.1 c)
        let merged := plMin (tbl p.1.1 p.2.1) comp.1
        comp.2 + merged.2)

/-- Full concrete execution of a star-mesh reduction sequence `seq` on a `PLTable`, returning the
final canonical `PLFun` between `s` and `d` and the exact total number of sweep steps. -/
noncomputable def runReductionPL {k w : ℕ} {V : Type*} [Finite V] {G₀ : SimpleGraph V} {s d : V} :
    ReductionSeq k w G₀ s d → PLTable V → PLFun × ℕ
  | @ReductionSeq.done _ _ _ _ _ s d _ _ _, tbl => (tbl s d, 1)
  | .step c _ _ _ _ rest, tbl =>
      let step := starMeshStepPL G₀ c tbl
      let tail := runReductionPL rest step.1
      (tail.1, step.2 + tail.2)

/-! ### Induced-Subgraph Edge Invariant for Embedded Vertex Subsets -/

/-- Congruence for `endToEndArrival` on induced subgraphs along equal vertex sets and endpoints. -/
private theorem endToEndArrival_induce_congr {V : Type*} (G : TDGraph V)
    {S₁ S₂ : Set V} (hS : S₁ = S₂) {u₁ v₁ u₂ v₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (hu₁ : u₁ ∈ S₁) (hv₁ : v₁ ∈ S₁) (hu₂ : u₂ ∈ S₂) (hv₂ : v₂ ∈ S₂) :
    (G.induce S₁).endToEndArrival ⟨u₁, hu₁⟩ ⟨v₁, hv₁⟩ =
      (G.induce S₂).endToEndArrival ⟨u₂, hu₂⟩ ⟨v₂, hv₂⟩ := by
  subst hS hu hv
  rfl

/-- Base case of the induced-subgraph invariant: on `{u, v}` (`u ≠ v`), the end-to-end arrival
function equals the direct edge arrival function `G.arrival u v`. -/
private theorem arrival_eq_endToEndArrival_induce_pair {V : Type*} (G : TDGraph V)
    {u v : V} (huv : u ≠ v) :
    G.arrival u v = (G.induce ({u, v} : Set V)).endToEndArrival
      ⟨u, Set.mem_insert u {v}⟩ ⟨v, Set.mem_insert_of_mem u rfl⟩ := by
  classical
  apply le_antisymm
  · intro t
    rw [TDGraph.endToEndArrival_eq_iInf_walk, ArrivalFn.iInf_apply]
    refine le_iInf fun w ↦ ?_
    refine le_trans ?_ ((G.induce ({u, v} : Set V)).walkArrival_bypass_le w t)
    have hw := w.bypass_isPath
    cases hbp : w.bypass with
    | nil => exact (huv rfl).elim
    | @cons _ z _ huz q =>
      have hzu : z.1 ≠ u := fun h ↦ huz.ne' (Subtype.ext h)
      have hzv : z.1 = v := by
        rcases z.2 with h1 | h2
        · exact (hzu h1).elim
        · exact Set.mem_singleton_iff.mp h2
      have hzeq : z = ⟨v, Set.mem_insert_of_mem u rfl⟩ := Subtype.ext hzv
      subst hzeq
      cases q with
      | nil =>
        rw [TDGraph.walkArrival_cons, TDGraph.walkArrival_nil, ArrivalFn.id_comp]
        exact le_rfl
      | @cons _ y _ hvy _ =>
        have hyv : y.1 ≠ v := fun h ↦ hvy.ne' (Subtype.ext h)
        have hyu : y.1 = u := by
          rcases y.2 with h1 | h2
          · exact h1
          · exact (hyv (Set.mem_singleton_iff.mp h2)).elim
        have hyeq : y = ⟨u, Set.mem_insert u {v}⟩ := Subtype.ext hyu
        subst hyeq
        have hnd := hw.support_nodup
        rw [hbp] at hnd
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons,
          SimpleGraph.Walk.start_mem_support, or_true, not_true_eq_false, false_and] at hnd
  · exact (G.induce ({u, v} : Set V)).endToEndArrival_le_arrival
      ⟨u, Set.mem_insert u {v}⟩ ⟨v, Set.mem_insert_of_mem u rfl⟩

/-- Embedding-parameterized form of `TDGraph.starMeshSimple_edge_eq_induced`: avoids nested
subtypes when stepping along `ReductionSeq`. -/
private theorem starMeshSimple_edge_eq_induced_emb {V₀ V : Type*} [Finite V₀]
    (G₀ : TDGraph V₀) (G : TDGraph V) (emb : V ↪ V₀)
    (hinv : ∀ u v : V, u ≠ v →
      G.arrival u v = (G₀.induce ((Set.range emb)ᶜ ∪ {emb u, emb v})).endToEndArrival
        ⟨emb u, Or.inr (Set.mem_insert _ _)⟩ ⟨emb v, Or.inr (Set.mem_insert_of_mem _ rfl)⟩)
    (c : V) (u v : {x : V // x ≠ c}) (huv : u ≠ v) :
    (G.starMeshSimple c).arrival u v =
      (G₀.induce ((Set.range ((Function.Embedding.subtype (· ≠ c)).trans emb))ᶜ ∪
        {emb u.1, emb v.1})).endToEndArrival
        ⟨emb u.1, Or.inr (Set.mem_insert _ _)⟩ ⟨emb v.1, Or.inr (Set.mem_insert_of_mem _ rfl)⟩ := by
  let D : Set V₀ := (Set.range emb)ᶜ
  let eFun : V → {x : V₀ // x ∉ D} := fun x ↦ ⟨emb x, fun h ↦ h ⟨x, rfl⟩⟩
  have heBij : Function.Bijective eFun := by
    refine ⟨fun x y h ↦ emb.injective (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ ?_⟩
    have hy' : y ∈ Set.range emb := by
      by_contra h
      exact hy h
    obtain ⟨x, rfl⟩ := hy'
    exact ⟨x, rfl⟩
  let e : V ≃ {x : V₀ // x ∉ D} := Equiv.ofBijective eFun heBij
  have he_val : ∀ x : V, (e x).1 = emb x := fun _ ↦ rfl
  let G_D : TDGraph {x : V₀ // x ∉ D} :=
    { graph := G.graph.comap e.symm
      arrival := fun a b ↦ G.arrival (e.symm a) (e.symm b)
      arrival_eq_infty_of_not_adj := fun _ _ h ↦ G.arrival_eq_infty_of_not_adj h }
  have hinv_D : ∀ a b : {x : V₀ // x ∉ D}, a ≠ b →
      G_D.arrival a b = (G₀.induce (D ∪ {a.1, b.1})).endToEndArrival
        ⟨a.1, Or.inr (Set.mem_insert _ _)⟩ ⟨b.1, Or.inr (Set.mem_insert_of_mem _ rfl)⟩ := by
    intro a b hab
    have hne : e.symm a ≠ e.symm b := fun h ↦ hab (e.symm.injective h)
    have h1 := hinv (e.symm a) (e.symm b) hne
    have ha : emb (e.symm a) = a.1 := by rw [← he_val, Equiv.apply_symm_apply]
    have hb : emb (e.symm b) = b.1 := by rw [← he_val, Equiv.apply_symm_apply]
    exact h1.trans (endToEndArrival_induce_congr G₀ (by rw [ha, hb]) ha hb _ _ _ _)
  let uc : {x : {y : V₀ // y ∉ D} // x ≠ e c} :=
    ⟨e u.1, fun h ↦ u.2 (e.injective h)⟩
  let vc : {x : {y : V₀ // y ∉ D} // x ≠ e c} :=
    ⟨e v.1, fun h ↦ v.2 (e.injective h)⟩
  have huvc : uc ≠ vc := fun h ↦ huv (Subtype.ext (e.injective (congrArg Subtype.val h)))
  have hstep := TDGraph.starMeshSimple_edge_eq_induced G₀ D G_D hinv_D (e c) uc vc huvc
  have hlhs : (G.starMeshSimple c).arrival u v = (G_D.starMeshSimple (e c)).arrival uc vc := by
    rw [G.starMeshSimple_arrival c huv, G_D.starMeshSimple_arrival (e c) huvc]
    simp only [G_D, uc, vc, Equiv.symm_apply_apply]
  have hD_eq : insert (e c).1 D =
      (Set.range ((Function.Embedding.subtype (· ≠ c)).trans emb))ᶜ := by
    ext x
    simp only [D, he_val, Set.mem_insert_iff, Set.mem_compl_iff, Set.mem_range,
      Function.Embedding.trans_apply, Function.Embedding.coe_subtype, Subtype.exists, exists_prop]
    constructor
    · rintro (rfl | h) ⟨y, hyc, hyx⟩
      · exact hyc (emb.injective hyx)
      · exact h ⟨y, hyx⟩
    · intro h
      by_cases hx : x = emb c
      · exact Or.inl hx
      · refine Or.inr fun ⟨y, hyx⟩ ↦ h ⟨y, fun hyc ↦ hx (by rw [← hyx, hyc]), hyx⟩
  rw [hlhs, hstep]
  exact endToEndArrival_induce_congr G₀ (by rw [hD_eq]; rfl) rfl rfl _ _ _ _

/-! ### Step-Count and Exactness Analysis -/

/-- One-step specification of `starMeshStepPL`: preserves canonical `PLTable.Represents` and runs
in at most `(19 * k ^ 2 + 1) * B` sweep steps when `deg(c) ≤ k` and every edge has `≤ B` pieces. -/
private theorem starMeshStepPL_spec {V : Type*} [Finite V] (G : TDGraph V) (hPL : G.IsPLEdges)
    (c : V) {k : ℕ} (hdeg : (G.graph.neighborSet c).ncard ≤ k)
    {B : ℝ} (hB1 : 1 ≤ B) (hB : ∀ u v : V, u ≠ v → ((G.arrival u v).pieceCount : ℝ) ≤ B)
    (tbl : PLTable V) (hrep : tbl.Represents G) :
    let step := starMeshStepPL G.graph c tbl
    step.1.Represents (G.starMeshSimple c) ∧
    (step.2 : ℝ) ≤ (19 * (k : ℝ) ^ 2 + 1) * B := by
  classical
  have hrep' : (starMeshStepPL G.graph c tbl).1.Represents (G.starMeshSimple c) := by
    intro u v
    dsimp only [starMeshStepPL]
    split_ifs with hcond
    · obtain ⟨huv, hcu, hcv⟩ := hcond
      obtain ⟨hv_cv, heq_cv, _⟩ := hrep c v.1
      obtain ⟨hv_uc, heq_uc, _⟩ := hrep u.1 c
      obtain ⟨hv_uv, heq_uv, _⟩ := hrep u.1 v.1
      obtain ⟨hc_val, hc_eq, _, _⟩ := plComp_spec hv_cv hv_uc
      obtain ⟨hm_val, hm_eq, hm_num, _⟩ := plMin_spec hv_uv hc_val
      have hArr : ((tbl u.1 v.1).toArrivalFn.pointMin
          (plComp (tbl c v.1) (tbl u.1 c)).1.toArrivalFn) = (G.starMeshSimple c).arrival u v := by
        rw [hc_eq, heq_cv, heq_uc, heq_uv, G.starMeshSimple_arrival c huv]
      exact ⟨hm_val, hm_eq.trans hArr, hm_num.trans (congrArg ArrivalFn.pieceCount hArr)⟩
    · by_cases huv : u = v
      · subst huv
        have hnot1 : ¬ (G.starMeshSimple c).graph.Adj u u :=
          (G.starMeshSimple c).graph.loopless.irrefl u
        have hnot2 : ¬ G.graph.Adj u.1 u.1 := G.graph.loopless.irrefl u.1
        have hEq : (G.starMeshSimple c).arrival u u = G.arrival u.1 u.1 := by
          rw [(G.starMeshSimple c).arrival_eq_infty_of_not_adj hnot1,
            G.arrival_eq_infty_of_not_adj hnot2]
        rw [hEq]
        exact hrep u.1 u.1
      · have hnotAdj : ¬ G.graph.Adj c u.1 ∨ ¬ G.graph.Adj c v.1 := by
          by_contra h
          push Not at h
          exact hcond ⟨huv, h.1, h.2⟩
        have hEq : (G.starMeshSimple c).arrival u v = G.arrival u.1 v.1 := by
          rw [G.starMeshSimple_arrival c huv]
          rcases hnotAdj with hnu | hnv
          · have hnu' : ¬ G.graph.Adj u.1 c := fun h ↦ hnu h.symm
            rw [G.arrival_eq_infty_of_not_adj hnu', ArrivalFn.comp_infty, ArrivalFn.pointMin_infty]
          · rw [G.arrival_eq_infty_of_not_adj hnv, ArrivalFn.infty_comp, ArrivalFn.pointMin_infty]
        rw [hEq]
        exact hrep u.1 v.1
  refine ⟨hrep', ?_⟩
  dsimp only [starMeshStepPL]
  have hterm : ∀ p ∈ starMeshPairs G.graph c,
      (((plComp (tbl c p.2.1) (tbl p.1.1 c)).2 +
        (plMin (tbl p.1.1 p.2.1) (plComp (tbl c p.2.1) (tbl p.1.1 c)).1).2 : ℕ) : ℝ) ≤
        19 * B := by
    intro p hp
    obtain ⟨_, _, hpne⟩ := mem_starMeshPairs.mp hp
    have huc : p.1.1 ≠ c := p.1.2
    have hcv : c ≠ p.2.1 := p.2.2.symm
    have huv : p.1.1 ≠ p.2.1 := fun h ↦ hpne (Subtype.ext h)
    obtain ⟨hv_cv, heq_cv, hn_cv⟩ := hrep c p.2.1
    obtain ⟨hv_uc, heq_uc, hn_uc⟩ := hrep p.1.1 c
    obtain ⟨hv_uv, _, hn_uv⟩ := hrep p.1.1 p.2.1
    obtain ⟨hc_val, hc_eq, hc_num, hc_cost⟩ := plComp_spec hv_cv hv_uc
    obtain ⟨_, _, _, hm_cost⟩ := plMin_spec hv_uv hc_val
    have hB_cv : ((tbl c p.2.1).numPieces : ℝ) ≤ B := hn_cv ▸ hB c p.2.1 hcv
    have hB_uc : ((tbl p.1.1 c).numPieces : ℝ) ≤ B := hn_uc ▸ hB p.1.1 c huc
    have hB_uv : ((tbl p.1.1 p.2.1).numPieces : ℝ) ≤ B := hn_uv ▸ hB p.1.1 p.2.1 huv
    have hcomp_pc : (plComp (tbl c p.2.1) (tbl p.1.1 c)).1.numPieces ≤
        (tbl c p.2.1).numPieces + (tbl p.1.1 c).numPieces := by
      rw [hc_num, heq_cv, heq_uc, hn_cv, hn_uc, ArrivalFn.pieceCount_eq, ArrivalFn.pieceCount_eq,
        ArrivalFn.pieceCount_eq]
      have hbp := (ArrivalFn.IsPiecewiseLinear.comp_and_breakpointCount_le
        (hPL.apply c p.2.1) (hPL.apply p.1.1 c)).2
      omega
    have hB_comp : ((plComp (tbl c p.2.1) (tbl p.1.1 c)).1.numPieces : ℝ) ≤ 2 * B := by
      have h1 : ((plComp (tbl c p.2.1) (tbl p.1.1 c)).1.numPieces : ℝ) ≤
          ((tbl c p.2.1).numPieces : ℝ) + ((tbl p.1.1 c).numPieces : ℝ) := by
        exact_mod_cast hcomp_pc
      linarith
    have hc_cost_r : ((plComp (tbl c p.2.1) (tbl p.1.1 c)).2 : ℝ) ≤ 8 * B := by
      have h1 : ((plComp (tbl c p.2.1) (tbl p.1.1 c)).2 : ℝ) ≤
          3 * (((tbl c p.2.1).numPieces : ℝ) + ((tbl p.1.1 c).numPieces : ℝ)) + 2 := by
        exact_mod_cast hc_cost
      linarith
    have hm_cost_r : ((plMin (tbl p.1.1 p.2.1)
        (plComp (tbl c p.2.1) (tbl p.1.1 c)).1).2 : ℝ) ≤ 11 * B := by
      have h1 : ((plMin (tbl p.1.1 p.2.1)
          (plComp (tbl c p.2.1) (tbl p.1.1 c)).1).2 : ℝ) ≤
          3 * (((tbl p.1.1 p.2.1).numPieces : ℝ) +
            ((plComp (tbl c p.2.1) (tbl p.1.1 c)).1.numPieces : ℝ)) + 2 := by
        exact_mod_cast hm_cost
      linarith
    push_cast
    linarith
  have hsum_le : ((∑ p ∈ starMeshPairs G.graph c,
      ((plComp (tbl c p.2.1) (tbl p.1.1 c)).2 +
        (plMin (tbl p.1.1 p.2.1) (plComp (tbl c p.2.1) (tbl p.1.1 c)).1).2) : ℕ) : ℝ) ≤
      (starMeshPairs G.graph c).card * (19 * B) := by
    rw [Nat.cast_sum]
    calc ∑ p ∈ starMeshPairs G.graph c,
            (((plComp (tbl c p.2.1) (tbl p.1.1 c)).2 +
              (plMin (tbl p.1.1 p.2.1) (plComp (tbl c p.2.1) (tbl p.1.1 c)).1).2 : ℕ) : ℝ)
        ≤ ∑ _p ∈ starMeshPairs G.graph c, (19 * B) := Finset.sum_le_sum hterm
    _ = (starMeshPairs G.graph c).card * (19 * B) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : ((starMeshPairs G.graph c).card : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hnat : (starMeshPairs G.graph c).card ≤ k ^ 2 :=
      (card_starMeshPairs_le G.graph c).trans (Nat.pow_le_pow_left hdeg 2)
    exact_mod_cast hnat
  rw [Nat.cast_add, Nat.cast_one]
  have hmul : ((starMeshPairs G.graph c).card : ℝ) * (19 * B) ≤ (k : ℝ) ^ 2 * (19 * B) :=
    mul_le_mul_of_nonneg_right hcard_le (by linarith)
  nlinarith

/-- Induction specification of `runReductionPL` along any `ReductionSeq` preserving the induced-
subgraph edge invariant against `G₀`. -/
private theorem runReductionPL_spec.{u} {k w : ℕ} {V₀ : Type u} [Finite V₀]
    (G₀ : TDGraph V₀) (hPL₀ : G₀.IsPLEdges) {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ (S : Set V₀) [Fintype S] (x y : S),
      (((G₀.induce S).endToEndArrival x y).pieceCount : ℝ) ≤ B)
    {V : Type u} [Finite V] {H : SimpleGraph V} {s d : V}
    (seq : ReductionSeq k w H s d) (hsd : s ≠ d)
    (G : TDGraph V) (hG : G.graph = H)
    (emb : V ↪ V₀)
    (hinv : ∀ u v : V, u ≠ v →
      G.arrival u v = (G₀.induce ((Set.range emb)ᶜ ∪ {emb u, emb v})).endToEndArrival
        ⟨emb u, Or.inr (Set.mem_insert _ _)⟩ ⟨emb v, Or.inr (Set.mem_insert_of_mem _ rfl)⟩)
    (tbl : PLTable V) (hrep : tbl.Represents G) :
    let res := runReductionPL seq tbl
    res.1.Valid ∧
    res.1.toArrivalFn = G.endToEndArrival s d ∧
    res.1.numPieces = (G.endToEndArrival s d).pieceCount ∧
    (res.2 : ℝ) ≤ (((Nat.card V - 2 : ℕ) : ℝ) * (19 * (k : ℝ) ^ 2 + 1) + 1) * B := by
  induction seq with
  | @done V _ H s d hcard hsd_d htw =>
    have hArr : G.arrival s d = G.endToEndArrival s d := by
      classical
      let _ : Fintype V := Fintype.ofFinite V
      have hall : ∀ x : V, x = s ∨ x = d := by
        intro x
        by_contra h
        push Not at h
        have h3 : ({s, d, x} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
        have hxs : x ≠ s := h.1
        have hxd : x ≠ d := h.2
        rw [Finset.card_insert_of_notMem (by simp [hsd_d, hxs.symm]),
          Finset.card_insert_of_notMem (by simp [hxd.symm]), Finset.card_singleton] at h3
        rw [Nat.card_eq_fintype_card] at hcard
        omega
      apply le_antisymm
      · intro t
        rw [TDGraph.endToEndArrival_eq_iInf_walk, ArrivalFn.iInf_apply]
        refine le_iInf fun w ↦ ?_
        refine le_trans ?_ (G.walkArrival_bypass_le w t)
        have hp : w.bypass.IsPath := w.bypass_isPath
        cases hb : w.bypass with
        | nil => exact (hsd_d rfl).elim
        | @cons _ v _ hsv q =>
          have hvs : v ≠ s := hsv.ne'
          have hvd : v = d := (hall v).resolve_left hvs
          subst v
          cases q with
          | nil =>
            rw [TDGraph.walkArrival_cons, TDGraph.walkArrival_nil, ArrivalFn.id_comp]
          | @cons _ z _ hdz _ =>
            have hzd : z ≠ d := hdz.ne'
            have hzs : z = s := (hall z).resolve_right hzd
            subst z
            have hnd := hp.support_nodup
            rw [hb] at hnd
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons,
              SimpleGraph.Walk.start_mem_support, or_true, not_true_eq_false, false_and] at hnd
      · exact G.endToEndArrival_le_arrival s d
    obtain ⟨hv, heq, hn⟩ := hrep s d
    refine ⟨hv, heq.trans hArr, hn.trans (congrArg ArrivalFn.pieceCount hArr), ?_⟩
    simp only [runReductionPL, hcard, Nat.sub_self, Nat.cast_zero, zero_mul, zero_add,
      one_mul, Nat.cast_one]
    exact hB1
  | @step V _ H s d c hcs hcd hdeg _ rest ih =>
    subst hG
    have hPL_G : G.IsPLEdges := by
      rw [TDGraph.isPLEdges_iff]
      intro u v
      by_cases huv : u = v
      · subst huv
        rw [G.arrival_eq_infty_of_not_adj (G.graph.loopless.irrefl u)]
        exact ArrivalFn.isPiecewiseLinear_infty
      · rw [hinv u v huv]
        let _ : Fintype ((Set.range emb)ᶜ ∪ {emb u, emb v} : Set V₀) := Fintype.ofFinite _
        exact (G₀.induce _).isPiecewiseLinear_endToEndArrival (hPL₀.induce _) _ _
    have hB_G : ∀ u v : V, u ≠ v → ((G.arrival u v).pieceCount : ℝ) ≤ B := by
      intro u v huv
      rw [hinv u v huv]
      let _ : Fintype ((Set.range emb)ᶜ ∪ {emb u, emb v} : Set V₀) := Fintype.ofFinite _
      exact hB _ _ _
    obtain ⟨hrep', hstep_cost⟩ := starMeshStepPL_spec G hPL_G c hdeg hB1 hB_G tbl hrep
    let emb' : {x : V // x ≠ c} ↪ V₀ := (Function.Embedding.subtype (· ≠ c)).trans emb
    have hinv' : ∀ u v : {x : V // x ≠ c}, u ≠ v →
        (G.starMeshSimple c).arrival u v =
          (G₀.induce ((Set.range emb')ᶜ ∪ {emb' u, emb' v})).endToEndArrival
            ⟨emb' u, Or.inr (Set.mem_insert _ _)⟩ ⟨emb' v, Or.inr (Set.mem_insert_of_mem _ rfl)⟩ :=
      fun u v huv ↦ starMeshSimple_edge_eq_induced_emb G₀ G emb hinv c u v huv
    have hsd' : (⟨s, hcs.symm⟩ : {x : V // x ≠ c}) ≠ ⟨d, hcd.symm⟩ :=
      fun h ↦ hsd (congrArg Subtype.val h)
    obtain ⟨ht_val, ht_eq, ht_num, ht_cost⟩ :=
      ih hsd' (G.starMeshSimple c) rfl emb' hinv' (starMeshStepPL G.graph c tbl).1 hrep'
    have hsame : (G.starMeshSimple c).endToEndArrival ⟨s, hcs.symm⟩ ⟨d, hcd.symm⟩ =
        G.endToEndArrival s d :=
      lem_transformations_work_starMeshSimple G c ⟨s, hcs.symm⟩ ⟨d, hcd.symm⟩
    refine ⟨ht_val, ht_eq.trans hsame, ht_num.trans (congrArg ArrivalFn.pieceCount hsame), ?_⟩
    have hcard_step : Nat.card V - 2 = (Nat.card {x : V // x ≠ c} - 2) + 1 := by
      classical
      let _ : Fintype V := Fintype.ofFinite V
      have hsub : Fintype.card {x : V // x ≠ c} = Fintype.card V - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have hge2 : 2 ≤ Fintype.card {x : V // x ≠ c} := by
        have h := Finset.card_le_univ ({⟨s, hcs.symm⟩, ⟨d, hcd.symm⟩} : Finset {x : V // x ≠ c})
        rwa [Finset.card_pair hsd'] at h
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      omega
    simp only [runReductionPL]
    rw [hcard_step, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    linarith

/-! ### Theorem `thm:bounds_on_algorithm` (`main.tex:336-347`) -/

/-- **Theorem `thm:bounds_on_algorithm` (explicit form)** (`arXiv:1706.01508`, Section 4.2,
`main.tex:336-347`): for any finite `n`-vertex time-dependent graph `G` with piecewise-linear
edge arrival functions (`K = G.totalPieces` total pieces), treewidth at most `w`, distinct
terminals `s ≠ d`, and canonical initial `PLTable` `tbl`, there exists a star-mesh reduction
sequence `seq` such that `runReductionPL seq tbl` outputs the exact canonical end-to-end arrival
function `G.endToEndArrival s d` in at most
`20 * (w + 1) ^ 2 * n * max(1, K) * n ^ (1000 * (Real.log w) ^ 2)` sweep steps. -/
theorem thm_bounds_on_algorithm.{u} {V : Type u} [Fintype V] (G : TDGraph V)
    (hPL : G.IsPLEdges) {w : ℕ} (hw : G.graph.treewidth ≤ w) {s d : V} (hsd : s ≠ d)
    (tbl : PLTable V) (hrep : tbl.Represents G) :
    ∃ seq : ReductionSeq (w + 1) w G.graph s d,
      let res := runReductionPL seq tbl
      res.1.Valid ∧
      res.1.toArrivalFn = G.endToEndArrival s d ∧
      res.1.numPieces = (G.endToEndArrival s d).pieceCount ∧
      (res.2 : ℝ) ≤ 20 * (w + 1 : ℝ) ^ 2 * (Fintype.card V : ℝ) *
        (max 1 G.totalPieces : ℝ) * (Fintype.card V : ℝ) ^ (1000 * (Real.log (w : ℝ)) ^ 2) := by
  have htw : G.graph.HasTreewidthLe w := SimpleGraph.treewidth_le_iff.mp hw
  obtain ⟨⟨seq, _, _, _⟩⟩ := thm_reduction_algorithm G htw hsd
  set B : ℝ := (max 1 G.totalPieces : ℝ) * (Fintype.card V : ℝ) ^ (1000 * (Real.log (w : ℝ)) ^ 2)
  have hn2 : 2 ≤ Fintype.card V := by
    classical
    have h := Finset.card_le_univ ({s, d} : Finset V)
    rwa [Finset.card_pair hsd] at h
  have hB1 : 1 ≤ B := by
    have hK1 : (1 : ℝ) ≤ (max 1 G.totalPieces : ℝ) := le_max_left 1 _
    have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (show 1 ≤ Fintype.card V by omega)
    have hpow1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ (1000 * (Real.log (w : ℝ)) ^ 2) :=
      Real.one_le_rpow hn1 (by positivity)
    nlinarith
  have hB : ∀ (S : Set V) [Fintype S] (x y : S),
      (((G.induce S).endToEndArrival x y).pieceCount : ℝ) ≤ B := by
    intro S _ x y
    have htw_S : (G.induce S).graph.treewidth ≤ w := (treewidth_induce_le G.graph S).trans hw
    have h1 := thm_bounds_pieceCount (G.induce S) (hPL.induce S) htw_S x y
    have hK_le : (max 1 (G.induce S).totalPieces : ℝ) ≤ (max 1 G.totalPieces : ℝ) := by
      have htot : ((G.induce S).totalPieces : ℝ) ≤ (G.totalPieces : ℝ) := by
        exact_mod_cast G.totalPieces_induce_le S
      exact max_le_max_left 1 htot
    have hcard_le : (Fintype.card S : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_subtype_le (· ∈ S)
    have hpow_le : (Fintype.card S : ℝ) ^ (1000 * (Real.log (w : ℝ)) ^ 2) ≤
        (Fintype.card V : ℝ) ^ (1000 * (Real.log (w : ℝ)) ^ 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le (by positivity)
    exact h1.trans (mul_le_mul hK_le hpow_le (by positivity)
      (by linarith [le_max_left (1 : ℝ) (G.totalPieces : ℝ)]))
  have hinv0 : ∀ u v : V, u ≠ v →
      G.arrival u v = (G.induce ((Set.range (Function.Embedding.refl V))ᶜ ∪
        {Function.Embedding.refl V u, Function.Embedding.refl V v})).endToEndArrival
        ⟨u, Or.inr (Set.mem_insert _ _)⟩ ⟨v, Or.inr (Set.mem_insert_of_mem _ rfl)⟩ := by
    intro u v huv
    have hS : ({u, v} : Set V) = (Set.range (Function.Embedding.refl V))ᶜ ∪
        {Function.Embedding.refl V u, Function.Embedding.refl V v} := by
      ext x; simp
    exact (arrival_eq_endToEndArrival_induce_pair G huv).trans
      (endToEndArrival_induce_congr G hS rfl rfl _ _ _ _)
  obtain ⟨hv, heq, hn, hcost⟩ :=
    runReductionPL_spec G hPL hB1 hB seq hsd G rfl (Function.Embedding.refl V) hinv0 tbl hrep
  refine ⟨seq, hv, heq, hn, ?_⟩
  have hpref : (((Nat.card V - 2 : ℕ) : ℝ) * (19 * ((w + 1 : ℕ) : ℝ) ^ 2 + 1) + 1) ≤
      20 * (w + 1 : ℝ) ^ 2 * (Fintype.card V : ℝ) := by
    rw [Nat.card_eq_fintype_card]
    have hsub : ((Fintype.card V - 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 2 := by
      rw [Nat.cast_sub hn2, Nat.cast_ofNat]
    rw [hsub]
    push_cast
    have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    have hw1 : (1 : ℝ) ≤ (w + 1 : ℝ) ^ 2 := by nlinarith
    have hn_r : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn2
    nlinarith
  calc ((runReductionPL seq tbl).2 : ℝ)
      ≤ (((Nat.card V - 2 : ℕ) : ℝ) * (19 * ((w + 1 : ℕ) : ℝ) ^ 2 + 1) + 1) * B := hcost
  _ ≤ (20 * (w + 1 : ℝ) ^ 2 * (Fintype.card V : ℝ)) * B :=
        mul_le_mul_of_nonneg_right hpref (by linarith)
  _ = 20 * (w + 1 : ℝ) ^ 2 * (Fintype.card V : ℝ) * (max 1 G.totalPieces : ℝ) *
        (Fintype.card V : ℝ) ^ (1000 * (Real.log (w : ℝ)) ^ 2) := by
        dsimp only [B]; ring

/-- Analytic absorption lemma: for `2 ≤ w` and `w + 1 ≤ n`,
`20 * (w + 1) ^ 2 * n ≤ n ^ (15 * (Real.log w) ^ 2)`. -/
private theorem prefactor_le_rpow {w n : ℕ} (hw : 2 ≤ w) (hwn : w + 1 ≤ n) :
    (20 * (w + 1 : ℝ) ^ 2 * (n : ℝ)) ≤ (n : ℝ) ^ (15 * (Real.log (w : ℝ)) ^ 2) := by
  have hn3 : 3 ≤ n := by omega
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hw_r : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hwn_r : (w + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hwn
  have hpoly : (20 * (w + 1 : ℝ) ^ 2 * (n : ℝ)) ≤ (n : ℝ) ^ (6 : ℕ) := by
    have h20 : (20 : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) := by
      have h3 : (3 : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hn_r 3
      norm_num at h3; linarith
    have hw2 : (w + 1 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hwn_r 2
    calc (20 * (w + 1 : ℝ) ^ 2 * (n : ℝ))
        ≤ (n : ℝ) ^ (3 : ℕ) * (n : ℝ) ^ 2 * (n : ℝ) := by
          have h1 : 20 * (w + 1 : ℝ) ^ 2 ≤ (n : ℝ) ^ (3 : ℕ) * (n : ℝ) ^ 2 :=
            mul_le_mul h20 hw2 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (n : ℝ) ^ (6 : ℕ) := by ring
  refine hpoly.trans ?_
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogw : Real.log 2 ≤ Real.log (w : ℝ) := Real.log_le_log (by norm_num) hw_r
  push_cast
  nlinarith

/-- **Theorem `thm:bounds_on_algorithm` (asymptotic `K * n ^ (O(log^2 w))` form)**
(`arXiv:1706.01508`, Section 4.2, `main.tex:336-347`): for any finite `n`-vertex time-dependent
graph `G` with piecewise-linear edge arrival functions, treewidth `w = G.graph.treewidth ≥ 2`,
and distinct terminals `s ≠ d`, `runReductionPL` computes the exact canonical end-to-end arrival
function `G.endToEndArrival s d` in at most
`max(1, G.totalPieces) * n ^ (1015 * (Real.log w) ^ 2)` sweep steps. -/
theorem thm_bounds_on_algorithm_rpow.{u} {V : Type u} [Fintype V] (G : TDGraph V)
    (hPL : G.IsPLEdges) (hw2 : 2 ≤ G.graph.treewidth) {s d : V} (hsd : s ≠ d)
    (tbl : PLTable V) (hrep : tbl.Represents G) :
    ∃ seq : ReductionSeq (G.graph.treewidth + 1) G.graph.treewidth G.graph s d,
      let res := runReductionPL seq tbl
      res.1.Valid ∧
      res.1.toArrivalFn = G.endToEndArrival s d ∧
      res.1.numPieces = (G.endToEndArrival s d).pieceCount ∧
      (res.2 : ℝ) ≤ (max 1 G.totalPieces : ℝ) *
        (Fintype.card V : ℝ) ^ (1015 * (Real.log (G.graph.treewidth : ℝ)) ^ 2) := by
  obtain ⟨seq, hv, heq, hn, hcost⟩ := thm_bounds_on_algorithm G hPL le_rfl hsd tbl hrep
  refine ⟨seq, hv, heq, hn, ?_⟩
  have htw_le : G.graph.treewidth ≤ Fintype.card V - 1 := by
    simpa only [Nat.card_eq_fintype_card] using G.graph.treewidth_le_natCard_sub_one
  have hn2 : 2 ≤ Fintype.card V := by
    classical
    have h := Finset.card_le_univ ({s, d} : Finset V)
    rwa [Finset.card_pair hsd] at h
  have hwn : G.graph.treewidth + 1 ≤ Fintype.card V := by omega
  have hpref := prefactor_le_rpow hw2 hwn
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card V by omega)
  have hK_nonneg : (0 : ℝ) ≤ (max 1 G.totalPieces : ℝ) := by positivity
  calc ((runReductionPL seq tbl).2 : ℝ)
      ≤ (20 * (G.graph.treewidth + 1 : ℝ) ^ 2 * (Fintype.card V : ℝ)) *
          ((max 1 G.totalPieces : ℝ) *
            (Fintype.card V : ℝ) ^ (1000 * (Real.log (G.graph.treewidth : ℝ)) ^ 2)) := by
        linarith
  _ ≤ (Fintype.card V : ℝ) ^ (15 * (Real.log (G.graph.treewidth : ℝ)) ^ 2) *
        ((max 1 G.totalPieces : ℝ) *
          (Fintype.card V : ℝ) ^ (1000 * (Real.log (G.graph.treewidth : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_right hpref (by positivity)
  _ = (max 1 G.totalPieces : ℝ) *
        ((Fintype.card V : ℝ) ^ (15 * (Real.log (G.graph.treewidth : ℝ)) ^ 2) *
          (Fintype.card V : ℝ) ^ (1000 * (Real.log (G.graph.treewidth : ℝ)) ^ 2)) := by ring
  _ = (max 1 G.totalPieces : ℝ) *
        (Fintype.card V : ℝ) ^ (1015 * (Real.log (G.graph.treewidth : ℝ)) ^ 2) := by
        rw [← Real.rpow_add hn_pos]
        congr 2; ring

/-- **Theorem `thm:bounds_on_algorithm` (linear-edge `n ^ (O(log^2 w))` form)**
(`arXiv:1706.01508`, Section 4.2, `main.tex:336-347`): for any finite `n`-vertex time-dependent
graph `G` with linear edge arrival functions, treewidth `w = G.graph.treewidth ≥ 2`, and distinct
terminals `s ≠ d`, `runReductionPL` computes the exact canonical end-to-end arrival function
`G.endToEndArrival s d` in at most `n ^ (1015 * (Real.log w) ^ 2)` sweep steps. -/
theorem thm_bounds_on_algorithm_linear.{u} {V : Type u} [Fintype V] (G : TDGraph V)
    (hlin : G.IsLinearEdges) (hw2 : 2 ≤ G.graph.treewidth) {s d : V} (hsd : s ≠ d)
    (tbl : PLTable V) (hrep : tbl.Represents G) :
    ∃ seq : ReductionSeq (G.graph.treewidth + 1) G.graph.treewidth G.graph s d,
      let res := runReductionPL seq tbl
      res.1.Valid ∧
      res.1.toArrivalFn = G.endToEndArrival s d ∧
      res.1.numPieces = (G.endToEndArrival s d).pieceCount ∧
      (res.2 : ℝ) ≤ (Fintype.card V : ℝ) ^ (1015 * (Real.log (G.graph.treewidth : ℝ)) ^ 2) := by
  set w := G.graph.treewidth
  have htw : G.graph.HasTreewidthLe w := SimpleGraph.hasTreewidthLe_treewidth G.graph
  obtain ⟨⟨seq, _, _, _⟩⟩ := thm_reduction_algorithm G htw hsd
  set B : ℝ := (Fintype.card V : ℝ) ^ (1000 * (Real.log (w : ℝ)) ^ 2)
  have hn2 : 2 ≤ Fintype.card V := by
    classical
    have h := Finset.card_le_univ ({s, d} : Finset V)
    rwa [Finset.card_pair hsd] at h
  have hB1 : 1 ≤ B := by
    have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (show 1 ≤ Fintype.card V by omega)
    exact Real.one_le_rpow hn1 (by positivity)
  have hB : ∀ (S : Set V) [Fintype S] (x y : S),
      (((G.induce S).endToEndArrival x y).pieceCount : ℝ) ≤ B := by
    intro S _ x y
    have htw_S : (G.induce S).graph.treewidth ≤ w := treewidth_induce_le G.graph S
    have h1 := thm_bounds_linear (G.induce S) (hlin.induce S) htw_S x y
    have hcard_le : (Fintype.card S : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_subtype_le (· ∈ S)
    exact h1.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le (by positivity))
  have hinv0 : ∀ u v : V, u ≠ v →
      G.arrival u v = (G.induce ((Set.range (Function.Embedding.refl V))ᶜ ∪
        {Function.Embedding.refl V u, Function.Embedding.refl V v})).endToEndArrival
        ⟨u, Or.inr (Set.mem_insert _ _)⟩ ⟨v, Or.inr (Set.mem_insert_of_mem _ rfl)⟩ := by
    intro u v huv
    have hS : ({u, v} : Set V) = (Set.range (Function.Embedding.refl V))ᶜ ∪
        {Function.Embedding.refl V u, Function.Embedding.refl V v} := by
      ext x; simp
    exact (arrival_eq_endToEndArrival_induce_pair G huv).trans
      (endToEndArrival_induce_congr G hS rfl rfl _ _ _ _)
  obtain ⟨hv, heq, hn, hcost⟩ :=
    runReductionPL_spec G hlin.isPLEdges hB1 hB seq hsd G rfl (Function.Embedding.refl V)
      hinv0 tbl hrep
  refine ⟨seq, hv, heq, hn, ?_⟩
  have htw_le : w ≤ Fintype.card V - 1 := by
    simpa only [w, Nat.card_eq_fintype_card] using G.graph.treewidth_le_natCard_sub_one
  have hwn : w + 1 ≤ Fintype.card V := by omega
  have hpref1 : (((Nat.card V - 2 : ℕ) : ℝ) * (19 * ((w + 1 : ℕ) : ℝ) ^ 2 + 1) + 1) ≤
      20 * (w + 1 : ℝ) ^ 2 * (Fintype.card V : ℝ) := by
    rw [Nat.card_eq_fintype_card]
    have hsub : ((Fintype.card V - 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 2 := by
      rw [Nat.cast_sub hn2, Nat.cast_ofNat]
    rw [hsub]; push_cast
    have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    have hw1 : (1 : ℝ) ≤ (w + 1 : ℝ) ^ 2 := by nlinarith
    have hn_r : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn2
    nlinarith
  have hpref2 := prefactor_le_rpow hw2 hwn
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card V by omega)
  calc ((runReductionPL seq tbl).2 : ℝ)
      ≤ (((Nat.card V - 2 : ℕ) : ℝ) * (19 * ((w + 1 : ℕ) : ℝ) ^ 2 + 1) + 1) * B := hcost
  _ ≤ (Fintype.card V : ℝ) ^ (15 * (Real.log (w : ℝ)) ^ 2) * B :=
        mul_le_mul_of_nonneg_right (hpref1.trans hpref2) (by linarith)
  _ = (Fintype.card V : ℝ) ^ (1015 * (Real.log (w : ℝ)) ^ 2) := by
        dsimp only [B]; rw [← Real.rpow_add hn_pos]; congr 1; ring

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness (`cycleGraph 4`) -/

/-- Explicit 4-cycle time-dependent graph on `Fin 4` (`treewidth = 2`, linear FIFO edge arrival
functions): route `0 → 1 → 2` arrives at `2t + 1` and route `0 → 3 → 2` arrives at `t + 3`,
creating a genuine breakpoint at `t = 2`. -/
noncomputable def witnessCycle4TDGraph : TDGraph (Fin 4) where
  graph := SimpleGraph.cycleGraph 4
  arrival u v :=
    if (SimpleGraph.cycleGraph 4).Adj u v then
      if (u = 0 ∧ v = 1) then ArrivalFn.affine 2 1 (by norm_num) (by norm_num)
      else if (u = 1 ∧ v = 2) then ArrivalFn.affine 1 0 (by norm_num) (by norm_num)
      else if (u = 0 ∧ v = 3) then ArrivalFn.affine 1 2 (by norm_num) (by norm_num)
      else ArrivalFn.affine 1 1 (by norm_num) (by norm_num)
    else ArrivalFn.infty
  arrival_eq_infty_of_not_adj _ _ h := by simp [h]

/-- Exact evaluation of `witnessCycle4TDGraph.endToEndArrival 0 2` on `[0, ∞)`: equals
`min (2 * t + 1) (t + 3)`. -/
private theorem witnessCycle4_toRealFun (t : ℝ) (ht : 0 ≤ t) :
    (witnessCycle4TDGraph.endToEndArrival 0 2).toRealFun t = min (2 * t + 1) (t + 3) := by
  have h01 : witnessCycle4TDGraph.graph.Adj 0 1 := by
    change (SimpleGraph.cycleGraph 4).Adj 0 1; decide
  have h12 : witnessCycle4TDGraph.graph.Adj 1 2 := by
    change (SimpleGraph.cycleGraph 4).Adj 1 2; decide
  have h03 : witnessCycle4TDGraph.graph.Adj 0 3 := by
    change (SimpleGraph.cycleGraph 4).Adj 0 3; decide
  have h32 : witnessCycle4TDGraph.graph.Adj 3 2 := by
    change (SimpleGraph.cycleGraph 4).Adj 3 2; decide
  have ha01 : witnessCycle4TDGraph.arrival 0 1 =
      ArrivalFn.affine 2 1 (by norm_num) (by norm_num) := by
    simp [witnessCycle4TDGraph, show (SimpleGraph.cycleGraph 4).Adj 0 1 by decide]
  have ha12 : witnessCycle4TDGraph.arrival 1 2 =
      ArrivalFn.affine 1 0 (by norm_num) (by norm_num) := by
    simp [witnessCycle4TDGraph, show (SimpleGraph.cycleGraph 4).Adj 1 2 by decide]
  have ha03 : witnessCycle4TDGraph.arrival 0 3 =
      ArrivalFn.affine 1 2 (by norm_num) (by norm_num) := by
    simp [witnessCycle4TDGraph, show (SimpleGraph.cycleGraph 4).Adj 0 3 by decide]
  have ha32 : witnessCycle4TDGraph.arrival 3 2 =
      ArrivalFn.affine 1 1 (by norm_num) (by norm_num) := by
    simp [witnessCycle4TDGraph, show (SimpleGraph.cycleGraph 4).Adj 3 2 by decide]
  have hle_p1 : witnessCycle4TDGraph.endToEndArrival 0 2 (ENNReal.ofReal t) ≤
      ENNReal.ofReal (2 * t + 1) := by
    let p : witnessCycle4TDGraph.graph.Walk (0 : Fin 4) 2 := .cons h01 (.cons h12 .nil)
    have h1 := witnessCycle4TDGraph.endToEndArrival_le_walkArrival p (ENNReal.ofReal t)
    dsimp only [p] at h1
    rw [TDGraph.walkArrival_cons, TDGraph.walkArrival_cons, TDGraph.walkArrival_nil,
      ArrivalFn.id_comp, ArrivalFn.comp_apply, ha01, ha12,
      ArrivalFn.affine_apply_ofReal _ _ _ _ ht,
      ArrivalFn.affine_apply_ofReal _ _ _ _ (by linarith : (0 : ℝ) ≤ 2 * t + 1)] at h1
    simpa [one_mul, add_zero] using h1
  have hle_p2 : witnessCycle4TDGraph.endToEndArrival 0 2 (ENNReal.ofReal t) ≤
      ENNReal.ofReal (t + 3) := by
    let p : witnessCycle4TDGraph.graph.Walk (0 : Fin 4) 2 := .cons h03 (.cons h32 .nil)
    have h2 := witnessCycle4TDGraph.endToEndArrival_le_walkArrival p (ENNReal.ofReal t)
    dsimp only [p] at h2
    rw [TDGraph.walkArrival_cons, TDGraph.walkArrival_cons, TDGraph.walkArrival_nil,
      ArrivalFn.id_comp, ArrivalFn.comp_apply, ha03, ha32,
      ArrivalFn.affine_apply_ofReal _ _ _ _ ht,
      ArrivalFn.affine_apply_ofReal _ _ _ _ (by linarith : (0 : ℝ) ≤ 1 * t + 2)] at h2
    have hring : 1 * (1 * t + 2) + 1 = t + 3 := by ring
    rwa [hring] at h2
  have hle_min : witnessCycle4TDGraph.endToEndArrival 0 2 (ENNReal.ofReal t) ≤
      ENNReal.ofReal (min (2 * t + 1) (t + 3)) := by
    rcases le_total (2 * t + 1) (t + 3) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have hge_min : ENNReal.ofReal (min (2 * t + 1) (t + 3)) ≤
      witnessCycle4TDGraph.endToEndArrival 0 2 (ENNReal.ofReal t) := by
    rw [TDGraph.endToEndArrival_eq_iInf_walk, ArrivalFn.iInf_apply]
    refine le_iInf fun w ↦ ?_
    refine le_trans ?_ (witnessCycle4TDGraph.walkArrival_bypass_le w (ENNReal.ofReal t))
    have hp := w.bypass_isPath
    cases hbp : w.bypass with
    | @cons _ v _ h0v q =>
      have hv_cases : v = 1 ∨ v = 3 := by
        have h0v' : (SimpleGraph.cycleGraph 4).Adj 0 v := h0v
        revert h0v'; fin_cases v <;> decide
      rcases hv_cases with rfl | rfl
      · have h1 : ENNReal.ofReal (2 * t + 1) ≤
            witnessCycle4TDGraph.walkArrival (SimpleGraph.Walk.cons h0v q) (ENNReal.ofReal t) := by
          rw [TDGraph.walkArrival_cons, ArrivalFn.comp_apply, ha01,
            ArrivalFn.affine_apply_ofReal _ _ _ _ ht]
          exact (witnessCycle4TDGraph.walkArrival q).le_apply _
        exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans h1
      · cases q with
        | @cons _ z _ h3z q' =>
          have hz0 : z ≠ 0 := by
            have hnd := hp.support_nodup
            rw [hbp] at hnd
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
            intro h; subst h; exact hnd.1 (Or.inr q'.start_mem_support)
          have hz2 : z = 2 := by
            have h3z' : (SimpleGraph.cycleGraph 4).Adj 3 z := h3z
            revert h3z' hz0; fin_cases z <;> decide
          subst hz2
          have h2 : ENNReal.ofReal (t + 3) ≤
              witnessCycle4TDGraph.walkArrival
                (SimpleGraph.Walk.cons h0v (SimpleGraph.Walk.cons h3z q')) (ENNReal.ofReal t) := by
            rw [TDGraph.walkArrival_cons, TDGraph.walkArrival_cons, ArrivalFn.comp_apply,
              ArrivalFn.comp_apply, ha03, ha32, ArrivalFn.affine_apply_ofReal _ _ _ _ ht,
              ArrivalFn.affine_apply_ofReal _ _ _ _ (by linarith : (0 : ℝ) ≤ 1 * t + 2)]
            have hring : 1 * (1 * t + 2) + 1 = t + 3 := by ring
            rw [hring]
            exact (witnessCycle4TDGraph.walkArrival q').le_apply _
          exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans h2
  have heq : witnessCycle4TDGraph.endToEndArrival 0 2 (ENNReal.ofReal t) =
      ENNReal.ofReal (min (2 * t + 1) (t + 3)) := le_antisymm hle_min hge_min
  rw [ArrivalFn.toRealFun_apply, heq,
    ENNReal.toReal_ofReal (le_min (by linarith) (by linarith))]

/-- **Unconditional non-degenerate joint-hypothesis witness**: `witnessCycle4TDGraph` on `Fin 4`
simultaneously satisfies `IsLinearEdges`, `IsPLEdges`, `treewidth = 2`, distinct terminals
`(0 : Fin 4) ≠ 2`, admits a canonical `PLTable` and star-mesh reduction sequence `seq` whose
`runReductionPL` output equals `endToEndArrival 0 2` in `≤ 4 ^ (1015 * (Real.log 2) ^ 2)` steps,
and has a genuine breakpoint at `t = 2` (`1 ≤ breakpointCount`). -/
theorem nonvacuity_cycle4_witness :
    witnessCycle4TDGraph.IsLinearEdges ∧
    witnessCycle4TDGraph.IsPLEdges ∧
    witnessCycle4TDGraph.graph.treewidth = 2 ∧
    (0 : Fin 4) ≠ 2 ∧
    1 ≤ (witnessCycle4TDGraph.endToEndArrival 0 2).breakpointCount ∧
    ∃ (tbl : PLTable (Fin 4))
      (seq : ReductionSeq 3 2 witnessCycle4TDGraph.graph 0 2),
      tbl.Represents witnessCycle4TDGraph ∧
      (runReductionPL seq tbl).1.Valid ∧
      (runReductionPL seq tbl).1.toArrivalFn = witnessCycle4TDGraph.endToEndArrival 0 2 ∧
      ((runReductionPL seq tbl).2 : ℝ) ≤ (4 : ℝ) ^ (1015 * (Real.log 2) ^ 2) := by
  have hlin : witnessCycle4TDGraph.IsLinearEdges := by
    rw [TDGraph.isLinearEdges_iff]
    intro u v
    dsimp only [witnessCycle4TDGraph]
    split_ifs
    · exact ArrivalFn.isLinear_affine _ _ _ _
    · exact ArrivalFn.isLinear_affine _ _ _ _
    · exact ArrivalFn.isLinear_affine _ _ _ _
    · exact ArrivalFn.isLinear_affine _ _ _ _
    · exact ArrivalFn.isLinear_infty
  have htw : witnessCycle4TDGraph.graph.treewidth = 2 := SimpleGraph.treewidth_cycleGraph_four
  have hsd : (0 : Fin 4) ≠ 2 := by decide
  have hfin : (witnessCycle4TDGraph.endToEndArrival 0 2).IsFinite := by
    rw [ArrivalFn.isFinite_iff]
    intro t ht htop
    have h01 : witnessCycle4TDGraph.graph.Adj 0 1 := by
      change (SimpleGraph.cycleGraph 4).Adj 0 1; decide
    have h12 : witnessCycle4TDGraph.graph.Adj 1 2 := by
      change (SimpleGraph.cycleGraph 4).Adj 1 2; decide
    let p : witnessCycle4TDGraph.graph.Walk (0 : Fin 4) 2 := .cons h01 (.cons h12 .nil)
    have hle := witnessCycle4TDGraph.endToEndArrival_le_walkArrival p (ENNReal.ofReal t)
    have ha01 : witnessCycle4TDGraph.arrival 0 1 =
        ArrivalFn.affine 2 1 (by norm_num) (by norm_num) := by
      simp [witnessCycle4TDGraph, show (SimpleGraph.cycleGraph 4).Adj 0 1 by decide]
    have ha12 : witnessCycle4TDGraph.arrival 1 2 =
        ArrivalFn.affine 1 0 (by norm_num) (by norm_num) := by
      simp [witnessCycle4TDGraph, show (SimpleGraph.cycleGraph 4).Adj 1 2 by decide]
    dsimp only [p] at hle
    rw [TDGraph.walkArrival_cons, TDGraph.walkArrival_cons, TDGraph.walkArrival_nil,
      ArrivalFn.id_comp, ArrivalFn.comp_apply, ha01, ha12,
      ArrivalFn.affine_apply_ofReal _ _ _ _ ht,
      ArrivalFn.affine_apply_ofReal _ _ _ _ (by linarith : (0 : ℝ) ≤ 2 * t + 1), htop] at hle
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)
  have hbp2 : IsBreakpoint (witnessCycle4TDGraph.endToEndArrival 0 2).toRealFun 2 := by
    rw [isBreakpoint_of_left_right_affine_iff (u := 1) (v := 3) (a₁ := 2) (b₁ := 1)
      (a₂ := 1) (b₂ := 3) (by norm_num) (by norm_num) (by norm_num)]
    · norm_num
    · intro x hx1 hx2
      rw [witnessCycle4_toRealFun x (by linarith)]
      exact min_eq_left (by linarith)
    · intro x hx1 hx2
      rw [witnessCycle4_toRealFun x (by linarith)]
      exact (min_eq_right (by linarith)).trans (by ring)
  have hbp_ge1 : 1 ≤ (witnessCycle4TDGraph.endToEndArrival 0 2).breakpointCount := by
    have hpl := witnessCycle4TDGraph.isPiecewiseLinear_endToEndArrival hlin.isPLEdges 0 2
    rcases ArrivalFn.isPiecewiseLinear_iff.mp hpl with hinf | ⟨_, hpl_real⟩
    · exact (ArrivalFn.not_isFinite_infty (hinf ▸ hfin)).elim
    · obtain ⟨K, _, hK_eq⟩ := hpl_real.exists_exact_knots
      have hfin_set : (witnessCycle4TDGraph.endToEndArrival 0 2).breakpointSet.Finite := by
        rw [ArrivalFn.breakpointSet_of_isFinite hfin, ← hK_eq]
        exact K.finite_toSet
      have hmem : (2 : ℝ) ∈ (witnessCycle4TDGraph.endToEndArrival 0 2).breakpointSet := by
        rw [ArrivalFn.breakpointSet_of_isFinite hfin]
        exact hbp2
      rw [ArrivalFn.breakpointCount_eq_ncard]
      exact Nat.one_le_iff_ne_zero.mpr (Set.ncard_pos hfin_set |>.mpr ⟨2, hmem⟩).ne'
  obtain ⟨tbl, hrep⟩ := exists_plTable_of_isPLEdges witnessCycle4TDGraph hlin.isPLEdges
  have halg : ∃ seq : ReductionSeq 3 2 witnessCycle4TDGraph.graph 0 2,
      (runReductionPL seq tbl).1.Valid ∧
      (runReductionPL seq tbl).1.toArrivalFn = witnessCycle4TDGraph.endToEndArrival 0 2 ∧
      ((runReductionPL seq tbl).2 : ℝ) ≤ (4 : ℝ) ^ (1015 * (Real.log 2) ^ 2) := by
    obtain ⟨seq, hv, heq, _, hcost⟩ :=
      thm_bounds_on_algorithm_linear witnessCycle4TDGraph hlin (by omega) hsd tbl hrep
    rw [Fintype.card_fin] at hcost
    revert seq
    rw [htw]
    intro seq hv heq _ hcost
    exact ⟨seq, hv, heq, by simpa only [Nat.cast_ofNat] using hcost⟩
  obtain ⟨seq, hv, heq, hcost⟩ := halg
  exact ⟨hlin, hlin.isPLEdges, htw, hsd, hbp_ge1, tbl, seq, hrep, hv, heq, hcost⟩

end Papers.arxiv_1706_01508
