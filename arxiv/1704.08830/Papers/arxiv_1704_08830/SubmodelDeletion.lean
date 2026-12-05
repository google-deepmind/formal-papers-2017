module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "On partitioning the edges of
   an infinite digraph into directed cycles", arXiv:1704.08830 (v5),
   https://arxiv.org/abs/1704.08830. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1704_08830.DirectedCuts
public import Papers.arxiv_1704_08830.EdgeConnectivity
public import Papers.arxiv_1704_08830.SetFormulas

import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.ZFC.Cardinal
import Mathlib.SetTheory.ZFC.Ordinal
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps
import TauCeti.Combinatorics.Graph.Delete

/-!
# Submodel Subset Closure, Edge Deletion, Local Edge-Connectivity, and Cut Preservation

This module proves the Section 3 elementary-submodel propositions and Section 4 edge-deletion
preservation claims from Attila Joó's paper (`arXiv:1704.08830v5`, *Advances in Combinatorics*,
2021, No. 2, `doi:10.19086/aic.18702`) under standard Lean axioms: subset closure for small sets
belonging to `M` (Proposition 4), the strict local edge-connectivity bound
$\lambda_G(u, v) > |M|$ whenever $\lambda_{G \setminus M}(u, v) > 0$ (Proposition 5), Soukup's
separation lifting lemma from $G \setminus M$ to $G$ for cuts of size at most $|M|$
(Proposition 6), and preservation of directed cut-balance (`IsCutBalanced`) and the undirected
Nash-Williams cut condition (`IsCutEvenOrInfinite`) when deleting `M` (Claim 8).

## Main declarations

* `Papers.arxiv_1704_08830.IsSigmaElementary.subset_of_mem_of_card_le`: Proposition 4 — if
  `M` is `paperSigma`-elementary with `(M.card.ord).toZFSet ⊆ M` and `X ∈ M` satisfies
  `X.card ≤ M.card`, then `X ⊆ M`.
* `Papers.arxiv_1704_08830.IsSigmaElementary.separatesVertices_of_cardEdgeConn_le`: if
  `u ≠ v ∈ M` with `u ∈ V(G)` satisfy $\lambda_G(u, v) \le |M|$, then `M` separates `u` and `v` in
  `G` (contrapositive of Proposition 5).
* `Papers.arxiv_1704_08830.cardEdgeConn_gt_of_deleteEdges_cardEdgeConn_pos`: Proposition 5 — if
  `u ≠ v ∈ M` satisfy $\lambda_{G \setminus M}(u, v) > 0$, then $\lambda_G(u, v) > |M|$.
* `Papers.arxiv_1704_08830.separatesVertices_of_separatesVertices_deleteEdges`: Proposition 6
  (Soukup 2011, Lemma 5.3) — lifting separating sets `F` of size `#F ≤ |M|` from `G \ M` to `G`.
* `Papers.arxiv_1704_08830.isCutBalanced_deleteEdges_of_mem`: Claim 8 — deleting `M` from a
  cut-balanced digraph encoded in `M` preserves `IsCutBalanced`.
* `Papers.arxiv_1704_08830.isCutEvenOrInfinite_deleteEdges_of_mem`: undirected counterpart of
  Claim 8 — deleting `M` from a multigraph encoded in `M` satisfying `IsCutEvenOrInfinite`
  preserves `IsCutEvenOrInfinite`.

## Source correspondence

Source file: `Dicycle_Partition.tex` (`arXiv:1704.08830v5`):

* Section 3, Proposition 4 (lines 225--249): `IsSigmaElementary.subset_of_mem_of_card_le`.
* Section 3, Proposition 5 (lines 255--279):
  `IsSigmaElementary.separatesVertices_of_cardEdgeConn_le`,
  `cardEdgeConn_gt_of_deleteEdges_cardEdgeConn_pos`.
* Section 3, Proposition 6 (lines 283--307):
  `separatesVertices_of_separatesVertices_deleteEdges`.
* Section 4, Claim 8 (lines 422--426, 472--508): `isCutBalanced_deleteEdges_of_mem`,
  `isCutEvenOrInfinite_deleteEdges_of_mem`.
-/

public section

namespace Papers.arxiv_1704_08830

open Cardinal Function Set
open scoped Graph ZFSet

universe u

/-! ### Section 1: Minimal Separating Cut Reflection and Local Edge-Connectivity -/

section MinCutReflection

private theorem isGraphSepSet_encodeGraph_iff {G : Graph ZFSet.{u} ZFSet.{u}}
    {hG : IsSmallGraph G} {u v zE' : ZFSet.{u}} (hu : u ∈ V(G)) :
    IsGraphSepSet (encodeGraph G hG) u v zE' ↔
      (zE' : Set ZFSet.{u}) ⊆ E(G) ∧ SeparatesVertices G (zE' : Set ZFSet.{u}) u v := by
  rw [isGraphSepSet_def, encodeGraph_def, separatesVertices_iff_exists_edgeCut_subset hu]
  constructor
  · rintro ⟨zV, zL, hpair, hsubE, U, hUV, huU, hvU, hcut⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hpair
    refine ⟨fun e he ↦ ?_, (U : Set ZFSet.{u}), fun x hx ↦ mem_encodeVertexSet_iff.mp (hUV hx),
      huU, hvU, fun e he ↦ ?_⟩
    · obtain ⟨x, _, y, _, hp⟩ := hsubE e he
      exact (pair_mem_encodeLinkSet_iff.mp hp).edge_mem
    · obtain ⟨x, y, hl, hxU, hyU⟩ := Graph.mem_edgeCut_iff.mp he
      exact hcut _ (pair_mem_encodeLinkSet_iff.mpr hl) e x
        (mem_encodeVertexSet_iff.mpr hl.left_mem) y (mem_encodeVertexSet_iff.mpr hl.right_mem)
        rfl hxU hyU
  · rintro ⟨hE', S, hSV, huS, hvS, hcut⟩
    refine ⟨encodeVertexSet G hG, encodeLinkSet G hG, rfl, fun e he ↦ ?_,
      (encodeVertexSet G hG).sep (· ∈ S), fun _ hx ↦ (ZFSet.mem_sep.mp hx).1,
      ZFSet.mem_sep.mpr ⟨mem_encodeVertexSet_iff.mpr hu, huS⟩,
      fun hv ↦ hvS (ZFSet.mem_sep.mp hv).2, fun p hp e x hxV y hyV hp_eq hxU hyU ↦ ?_⟩
    · obtain ⟨x, y, hl⟩ := G.exists_isLink_of_mem_edgeSet (hE' he)
      exact ⟨x, mem_encodeVertexSet_iff.mpr hl.left_mem,
        y, mem_encodeVertexSet_iff.mpr hl.right_mem, pair_mem_encodeLinkSet_iff.mpr hl⟩
    · subst hp_eq
      have hl : G.IsLink e x y := pair_mem_encodeLinkSet_iff.mp hp
      have hxS : x ∈ S := (ZFSet.mem_sep.mp hxU).2
      have hyS : y ∉ S := fun hy ↦ hyU (ZFSet.mem_sep.mpr ⟨hyV, hy⟩)
      exact hcut (Graph.mem_edgeCut_iff.mpr ⟨x, y, hl, hxS, hyS⟩)

private theorem cardinalMk_set_coe (x : ZFSet.{u}) :
    #(x : Set ZFSet.{u}) = Cardinal.lift.{u + 1} x.card :=
  ZFSet.cardinalMk_coe_sort

private theorem exists_isZFBijection_of_equiv {A B : ZFSet.{u}}
    (eBij : ↥(A : Set ZFSet.{u}) ≃ ↥(B : Set ZFSet.{u})) :
    ∃ zf : ZFSet.{u}, IsZFBijection zf A B := by
  refine ⟨(ZFSet.prod A B).sep fun p ↦ ∃ a : ↥(A : Set ZFSet.{u}), p = ZFSet.pair a.1 (eBij a).1,
    ?_⟩
  rw [isZFBijection_def]
  refine ⟨fun p hp ↦ ?_, fun a ha ↦ ?_, fun a ha b₁ _ b₂ _ h₁ h₂ ↦ ?_,
    fun b hb ↦ ?_, fun a₁ ha₁ a₂ ha₂ b _ h₁ h₂ ↦ ?_⟩
  · obtain ⟨_, a, rfl⟩ := ZFSet.mem_sep.mp hp
    exact ⟨a.1, a.2, (eBij a).1, (eBij a).2, rfl⟩
  · exact ⟨(eBij ⟨a, ha⟩).1, (eBij ⟨a, ha⟩).2,
      ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, (eBij ⟨a, ha⟩).2⟩, ⟨a, ha⟩, rfl⟩⟩
  · obtain ⟨_, a', ha'⟩ := ZFSet.mem_sep.mp h₁
    obtain ⟨_, a'', ha''⟩ := ZFSet.mem_sep.mp h₂
    obtain ⟨ha'1, rfl⟩ := ZFSet.pair_inj.mp ha'
    obtain ⟨ha''1, rfl⟩ := ZFSet.pair_inj.mp ha''
    have heq : a' = a'' := Subtype.ext (ha'1.symm.trans ha''1)
    exact congrArg (fun x ↦ (eBij x).1) heq
  · let a := eBij.symm ⟨b, hb⟩
    refine ⟨a.1, a.2, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨a.2, hb⟩, a, ?_⟩⟩
    simp [a]
  · obtain ⟨_, a₁', h₁'⟩ := ZFSet.mem_sep.mp h₁
    obtain ⟨_, a₂', h₂'⟩ := ZFSet.mem_sep.mp h₂
    obtain ⟨h₁a, h₁b⟩ := ZFSet.pair_inj.mp h₁'
    obtain ⟨h₂a, h₂b⟩ := ZFSet.pair_inj.mp h₂'
    have heq : eBij a₁' = eBij a₂' := Subtype.ext (h₁b.symm.trans h₂b)
    exact h₁a.trans (congrArg Subtype.val (eBij.injective heq) |>.trans h₂a.symm)

private theorem cardinalMk_eq_of_isZFBijection {zf A B : ZFSet.{u}}
    (hzf : IsZFBijection zf A B) : #(A : Set ZFSet.{u}) = #(B : Set ZFSet.{u}) := by
  obtain ⟨_, htot, huniq, hsurj, hinj⟩ := (isZFBijection_def zf A B).mp hzf
  let f : ↥(A : Set ZFSet.{u}) → ↥(B : Set ZFSet.{u}) := fun a ↦
    ⟨(htot a.1 a.2).choose, (htot a.1 a.2).choose_spec.1⟩
  have hf_mem (a : ↥(A : Set ZFSet.{u})) : ZFSet.pair a.1 (f a).1 ∈ zf :=
    (htot a.1 a.2).choose_spec.2
  have hf_inj : Function.Injective f := fun a₁ a₂ h ↦ Subtype.ext <|
    hinj a₁.1 a₁.2 a₂.1 a₂.2 (f a₁).1 (f a₁).2 (hf_mem a₁) (h ▸ hf_mem a₂)
  have hf_surj : Function.Surjective f := fun b ↦ by
    obtain ⟨a, ha, hpair⟩ := hsurj b.1 b.2
    refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
    exact huniq a ha (f ⟨a, ha⟩).1 (f ⟨a, ha⟩).2 b.1 b.2 (hf_mem ⟨a, ha⟩) hpair
  exact Cardinal.mk_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)

/-- **Proposition 4**: if `M` is a `paperSigma`-elementary submodel with `(M.card.ord).toZFSet ⊆ M`
and `X ∈ M` satisfies `X.card ≤ M.card`, then `X ⊆ M`. -/
theorem IsSigmaElementary.subset_of_mem_of_card_le {M : ZFSet.{u}}
    (hM : IsSigmaElementary paperSigma M) (hord : (M.card.ord).toZFSet ⊆ M)
    {X : ZFSet.{u}} (hXM : X ∈ M) (hcard : X.card ≤ M.card) :
    X ⊆ M := by
  let μ : Ordinal.{u} := X.card.ord
  have hμ_card : #(μ.toZFSet : Set ZFSet.{u}) = #(X : Set ZFSet.{u}) := by
    rw [cardinalMk_set_coe, cardinalMk_set_coe, Ordinal.card_toZFSet, Cardinal.card_ord]
  obtain ⟨eBij⟩ := Cardinal.eq.mp hμ_card
  obtain ⟨zf₀, hzf₀⟩ := exists_isZFBijection_of_equiv eBij
  have hcb₀ : IsCardBijection X μ.toZFSet zf₀ := by
    rw [isCardBijection_def]
    refine ⟨ZFSet.isOrdinal_toZFSet μ, hzf₀, fun ν' hν' ⟨zf', hbij'⟩ ↦ ?_⟩
    obtain ⟨β, hβμ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hν'
    have hβ_lt : β.card < X.card := Cardinal.lt_ord.mp hβμ
    have heq : Cardinal.lift.{u + 1} β.card = Cardinal.lift.{u + 1} X.card := by
      rw [← Ordinal.card_toZFSet β, ← cardinalMk_set_coe, cardinalMk_eq_of_isZFBijection hbij',
        cardinalMk_set_coe]
    exact hβ_lt.ne (Cardinal.lift_inj.mp heq)
  obtain ⟨ν, _, zf, hzfM, hcb⟩ := hM.reflect_cardBijection hXM ⟨μ.toZFSet, zf₀, hcb₀⟩
  obtain ⟨hν_ord, hzf_bij, hν_min⟩ := (isCardBijection_def _ _ _).mp hcb
  obtain ⟨α, rfl⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp hν_ord
  have hα_le_μ : α ≤ μ := by
    by_contra! hμ_lt_α
    exact hν_min μ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hμ_lt_α) ⟨zf₀, hzf₀⟩
  have hα_sub_M : α.toZFSet ⊆ M :=
    (Ordinal.toZFSet_subset_toZFSet_iff.mpr
      (hα_le_μ.trans (Cardinal.ord_le_ord.mpr hcard))).trans hord
  obtain ⟨hpair_dom, _, huniq, hsurj, _⟩ := (isZFBijection_def _ _ _).mp hzf_bij
  intro x hx
  obtain ⟨i, hiα, hpair⟩ := hsurj x hx
  obtain ⟨x₁, hx₁M, hpair₁⟩ := hM.reflect_pairApp hzfM (hα_sub_M hiα) ⟨x, hpair⟩
  obtain ⟨_, _, x₁', hx₁'X, hpair_eq⟩ := hpair_dom _ hpair₁
  obtain ⟨_, rfl⟩ := ZFSet.pair_inj.mp hpair_eq
  exact (huniq i hiα x hx x₁ hx₁'X hpair hpair₁) ▸ hx₁M

/-- Contrapositive of **Proposition 5**: if `M` is `paperSigma`-elementary with
`(M.card.ord).toZFSet ⊆ M`, `encodeGraph G hG ∈ M`, and distinct vertices `u, v ∈ M` with
`u ∈ V(G)` satisfy `cardEdgeConn G u v ≤ M.card`, then `M` separates `u` and `v` in `G`. -/
theorem IsSigmaElementary.separatesVertices_of_cardEdgeConn_le {M : ZFSet.{u}}
    (hM : IsSigmaElementary paperSigma M) {G : Graph ZFSet.{u} ZFSet.{u}} {hG : IsSmallGraph G}
    (hzG : encodeGraph G hG ∈ M) (hord : (M.card.ord).toZFSet ⊆ M) {u v : ZFSet.{u}}
    (huV : u ∈ V(G)) (huM : u ∈ M) (hvM : v ∈ M) (huv : u ≠ v)
    (hconn : cardEdgeConn G u v ≤ Cardinal.lift.{u + 1} M.card) :
    SeparatesVertices G (M : Set ZFSet.{u}) u v := by
  obtain ⟨κ₀, hκ₀M, hκ₀⟩ := Cardinal.le_lift_iff.mp hconn
  let μ : Ordinal.{u} := κ₀.ord
  obtain ⟨E₀, hE₀_sub, hE₀_sep, hE₀_card⟩ :=
    exists_subset_edgeSet_separatesVertices_card_eq (G := G) huv
  let zE₀ : ZFSet.{u} := (encodeEdgeSet G hG).sep (· ∈ E₀)
  have hzE₀_coe : (zE₀ : Set ZFSet.{u}) = E₀ := by
    ext e
    simp only [zE₀, SetLike.mem_coe, ZFSet.mem_sep, mem_encodeEdgeSet_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hE₀_sub h, h⟩⟩
  have hμ_card : #(μ.toZFSet : Set ZFSet.{u}) = Cardinal.lift.{u + 1} κ₀ := by
    rw [cardinalMk_set_coe, Ordinal.card_toZFSet, Cardinal.card_ord]
  have hcard_eq : #(μ.toZFSet : Set ZFSet.{u}) = #(zE₀ : Set ZFSet.{u}) := by
    rw [hμ_card, hκ₀, hzE₀_coe, hE₀_card]
  obtain ⟨eBij⟩ := Cardinal.eq.mp hcard_eq
  obtain ⟨zf₀, hzf₀⟩ := exists_isZFBijection_of_equiv eBij
  have hzE₀_sep : IsGraphSepSet (encodeGraph G hG) u v zE₀ :=
    (isGraphSepSet_encodeGraph_iff huV).mpr ⟨hzE₀_coe ▸ hE₀_sub, hzE₀_coe ▸ hE₀_sep⟩
  have hmin₀ : IsMinSepWitness (encodeGraph G hG) u v μ.toZFSet zE₀ zf₀ := by
    rw [isMinSepWitness_def]
    refine ⟨ZFSet.isOrdinal_toZFSet μ, hzf₀, hzE₀_sep, fun ν' hν' ⟨zE'', zf', hbij', hsep'⟩ ↦ ?_⟩
    obtain ⟨β, hβμ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hν'
    have hβ_lt : β.card < κ₀ := Cardinal.lt_ord.mp hβμ
    have hle_conn : cardEdgeConn G u v ≤ #(zE'' : Set ZFSet.{u}) :=
      cardEdgeConn_le_mk_of_separatesVertices ((isGraphSepSet_encodeGraph_iff huV).mp hsep').2
    have heq_card : #(zE'' : Set ZFSet.{u}) = Cardinal.lift.{u + 1} β.card := by
      rw [← cardinalMk_eq_of_isZFBijection hbij', cardinalMk_set_coe, Ordinal.card_toZFSet]
    rw [← hκ₀, heq_card, Cardinal.lift_le] at hle_conn
    exact not_le_of_gt hβ_lt hle_conn
  obtain ⟨ν, _, zE', hzE'M, zf, _, hmin⟩ :=
    hM.reflect_minSepWitness hzG huM hvM ⟨μ.toZFSet, zE₀, zf₀, hmin₀⟩
  obtain ⟨hν_ord, hzf_bij, hzE'_sep, hν_min⟩ := (isMinSepWitness_def _ _ _ _ _ _).mp hmin
  obtain ⟨α, rfl⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp hν_ord
  have hα_le_μ : α ≤ μ := by
    by_contra! hμ_lt_α
    exact hν_min μ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hμ_lt_α)
      ⟨zE₀, zf₀, hzf₀, hzE₀_sep⟩
  have hzE'_card : zE'.card ≤ M.card := by
    have hcard_eq' : #(zE' : Set ZFSet.{u}) = Cardinal.lift.{u + 1} α.card := by
      rw [← cardinalMk_eq_of_isZFBijection hzf_bij, cardinalMk_set_coe, Ordinal.card_toZFSet]
    rw [cardinalMk_set_coe, Cardinal.lift_inj] at hcard_eq'
    exact hcard_eq'.le.trans
      ((Ordinal.card_le_card hα_le_μ).trans ((Cardinal.card_ord κ₀).le.trans hκ₀M))
  have hzE'_sub_M : (zE' : Set ZFSet.{u}) ⊆ (M : Set ZFSet.{u}) :=
    hM.subset_of_mem_of_card_le hord hzE'M hzE'_card
  exact ((isGraphSepSet_encodeGraph_iff huV).mp hzE'_sep).2.mono hzE'_sub_M

/-- **Proposition 5**: if `M` is `paperSigma`-elementary with `(M.card.ord).toZFSet ⊆ M` and
`encodeGraph G hG ∈ M`, and distinct elements `u, v ∈ M` have positive local edge-connectivity in
`G.deleteEdges M` (note that `u ∈ V(G)` and `v ∈ V(G)` follow automatically from `hpos` via
`(cardEdgeConn_pos_iff_reachable huv).mp hpos`), then `cardEdgeConn G u v` strictly exceeds
`M.card`. -/
theorem cardEdgeConn_gt_of_deleteEdges_cardEdgeConn_pos {M : ZFSet.{u}}
    (hM : IsSigmaElementary paperSigma M) {G : Graph ZFSet.{u} ZFSet.{u}} {hG : IsSmallGraph G}
    (hzG : encodeGraph G hG ∈ M) (hord : (M.card.ord).toZFSet ⊆ M) {u v : ZFSet.{u}}
    (huM : u ∈ M) (hvM : v ∈ M) (huv : u ≠ v)
    (hpos : 0 < cardEdgeConn (G.deleteEdges (M : Set ZFSet.{u})) u v) :
    Cardinal.lift.{u + 1} M.card < cardEdgeConn G u v := by
  by_contra! hle
  have hreach : (G.deleteEdges (M : Set ZFSet.{u})).Reachable u v :=
    (cardEdgeConn_pos_iff_reachable huv).mp hpos
  have huV : u ∈ V(G) := by simpa using hreach.left_mem
  exact separatesVertices_iff.mp
    (hM.separatesVertices_of_cardEdgeConn_le hzG hord huV huM hvM huv hle) hreach

end MinCutReflection

/-! ### Section 2: Soukup's Separation Lifting Lemma -/

section SeparationLifting

private theorem aleph0_le_lift_card {M : ZFSet.{u}} (hM : IsSigmaElementary paperSigma M) :
    ℵ₀ ≤ Cardinal.lift.{u + 1} M.card := by
  rw [← cardinalMk_set_coe]
  have hinj : Function.Injective (fun n : ULift.{u + 1} ℕ ↦
      (⟨((n.down : Ordinal.{u}).toZFSet), hM.natCast_toZFSet_mem n.down⟩ :
        ↥(M : Set ZFSet.{u}))) := by
    intro a b h
    have h1 : ((a.down : Ordinal.{u}).toZFSet) = ((b.down : Ordinal.{u}).toZFSet) :=
      congrArg Subtype.val h
    exact ULift.ext (Nat.cast_injective (Ordinal.toZFSet_injective h1))
  simpa only [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0] using
    Cardinal.mk_le_of_injective hinj

private theorem reachable_deleteEdges_deleteEdges_of_walk {G : Graph ZFSet.{u} ZFSet.{u}}
    {F M : Set ZFSet.{u}} {a b : ZFSet.{u}} (ha : a ∈ V(G)) (q : (G.deleteEdges F).Walk a b)
    (hqM : ∀ f ∈ q.edges, f ∉ M) :
    ((G.deleteEdges M).deleteEdges F).Reachable a b := by
  have hle : (G.deleteEdges M).deleteEdges F ≤ G.deleteEdges F := by
    rw [G.deleteEdges_deleteEdges]
    exact G.deleteEdges_anti_right subset_union_right
  have hq' := q.transfer hle fun f hf ↦ by
    have hfE : f ∈ E(G.deleteEdges F) := q.edges_subset_edgeSet hf
    rw [Graph.edgeSet_deleteEdges] at hfE
    rw [Graph.edgeSet_deleteEdges, Graph.edgeSet_deleteEdges]
    exact ⟨⟨hfE.1, hqM f hf⟩, hfE.2⟩
  exact hq'.reachable (by simpa using ha)

/-- Soukup's separation lifting lemma: if `M` is `paperSigma`-elementary with
`(M.card.ord).toZFSet ⊆ M` and `encodeGraph G hG ∈ M`, `x` and `y` lie in the same connected
component of `G.deleteEdges M`, and `F` separates `x` and `y` in `G.deleteEdges M` with
`#F ≤ M.card`, then `F` separates `x` and `y` in `G`. Note that `x, y ∈ V(G)` follow from
`hreachM`, `x ≠ y` follows from `hreachM` and `hsepF`, and `F ⊆ E(G.deleteEdges M)` is unnecessary
because `Graph.deleteEdges` ignores non-edges. -/
theorem separatesVertices_of_separatesVertices_deleteEdges {M : ZFSet.{u}}
    (hM : IsSigmaElementary paperSigma M) {G : Graph ZFSet.{u} ZFSet.{u}} {hG : IsSmallGraph G}
    (hzG : encodeGraph G hG ∈ M) (hord : (M.card.ord).toZFSet ⊆ M) {x y : ZFSet.{u}}
    (hreachM : (G.deleteEdges (M : Set ZFSet.{u})).Reachable x y)
    {F : Set ZFSet.{u}} (hF_card : #F ≤ Cardinal.lift.{u + 1} M.card)
    (hsepF : SeparatesVertices (G.deleteEdges (M : Set ZFSet.{u})) F x y) :
    SeparatesVertices G F x y := by
  by_contra hnot_sep
  have hreachF : (G.deleteEdges F).Reachable x y :=
    not_not.mp (separatesVertices_iff.not.mp hnot_sep)
  obtain ⟨p, hp⟩ := hreachF.exists_isPath
  have hxV : x ∈ V(G) := by simpa using hreachM.left_mem
  have hxVF : x ∈ V(G.deleteEdges F) := by simpa using hxV
  have hex_eM : ∃ e ∈ p.edges, e ∈ (M : Set ZFSet.{u}) := by
    by_contra! hall
    exact separatesVertices_iff.mp hsepF (reachable_deleteEdges_deleteEdges_of_walk hxV p hall)
  obtain ⟨e, he_p, heM⟩ := hex_eM
  have hS_end : ∀ ⦃f a b : ZFSet.{u}⦄, (G.deleteEdges F).IsLink f a b →
      f ∈ (M : Set ZFSet.{u}) → a ∈ (M : Set ZFSet.{u}) ∧ b ∈ (M : Set ZFSet.{u}) := by
    intro f a b hl hfM
    rw [Graph.deleteEdges_isLink] at hl
    exact hM.endpoints_mem_of_encodeGraph_mem hzG hl.1 hfM
  obtain ⟨x', y', hx'M, _, hy'M, hy'VF, hne, q₁, q₂, hq₁, hq₂⟩ :=
    exists_disjoint_segments_of_path_mem_edges hxVF hp hS_end he_p heM
  have hy'V : y' ∈ V(G) := by simpa using hy'VF
  have hq₁_reach : ((G.deleteEdges (M : Set ZFSet.{u})).deleteEdges F).Reachable x x' :=
    reachable_deleteEdges_deleteEdges_of_walk hxV q₁ fun f hf ↦ (hq₁ f hf).2
  have hq₂_reach : ((G.deleteEdges (M : Set ZFSet.{u})).deleteEdges F).Reachable y' y :=
    reachable_deleteEdges_deleteEdges_of_walk hy'V q₂ fun f hf ↦ (hq₂ f hf).2
  have hle_MF : (G.deleteEdges (M : Set ZFSet.{u})).deleteEdges F ≤
      G.deleteEdges (M : Set ZFSet.{u}) := Graph.deleteEdges_le
  have hreachM_x'y' : (G.deleteEdges (M : Set ZFSet.{u})).Reachable x' y' :=
    (hq₁_reach.mono hle_MF).symm.trans (hreachM.trans (hq₂_reach.mono hle_MF).symm)
  have hpos : 0 < cardEdgeConn (G.deleteEdges (M : Set ZFSet.{u})) x' y' :=
    (cardEdgeConn_pos_iff_reachable hne).mpr hreachM_x'y'
  have hgt : Cardinal.lift.{u + 1} M.card < cardEdgeConn G x' y' :=
    cardEdgeConn_gt_of_deleteEdges_cardEdgeConn_pos hM hzG hord hx'M hy'M hne hpos
  have hM_inf : ℵ₀ ≤ Cardinal.lift.{u + 1} M.card :=
    aleph0_le_lift_card hM
  have hunion_le : #((M : Set ZFSet.{u}) ∪ F : Set ZFSet.{u}) ≤ Cardinal.lift.{u + 1} M.card := by
    refine (Cardinal.mk_union_le _ _).trans ?_
    rw [cardinalMk_set_coe]
    exact (add_le_add le_rfl hF_card).trans_eq (Cardinal.add_eq_self hM_inf)
  have hR_reach : ((G.deleteEdges (M : Set ZFSet.{u})).deleteEdges F).Reachable x' y' := by
    rw [G.deleteEdges_deleteEdges]
    exact reachable_deleteEdges_of_card_lt_cardEdgeConn (hunion_le.trans_lt hgt)
  exact separatesVertices_iff.mp hsepF (hq₁_reach.trans (hR_reach.trans hq₂_reach))

end SeparationLifting

/-! ### Section 3: Preservation of Cut-Balance and Cut-Parity Under Submodel Deletion -/

section CutPreservation

private theorem exists_lifted_cut_of_component_partition {M : ZFSet.{u}}
    (hM : IsSigmaElementary paperSigma M) (hord : (M.card.ord).toZFSet ⊆ M)
    {G : Graph ZFSet.{u} ZFSet.{u}} {hG : IsSmallGraph G} (hzG : encodeGraph G hG ∈ M)
    {Z X Y : Set ZFSet.{u}}
    (hZ_comp : ((G.deleteEdges (M : Set ZFSet.{u})).induce Z).IsConnectedComponentOf
      (G.deleteEdges (M : Set ZFSet.{u})))
    (hZ_conn : ((G.deleteEdges (M : Set ZFSet.{u})).induce Z).Connected)
    (hZ_cut : (G.deleteEdges (M : Set ZFSet.{u})).edgeCut Z = ∅)
    (hdisj : Disjoint X Y) (hXY : X ∪ Y = Z)
    (hX_conn : ((G.deleteEdges (M : Set ZFSet.{u})).induce X).Connected)
    (hF_card : #((G.deleteEdges (M : Set ZFSet.{u})).edgeCut X) ≤ Cardinal.lift.{u + 1} M.card) :
    ∃ X' : Set ZFSet.{u},
      X ⊆ X' ∧ Disjoint X' Y ∧
        G.edgeCut X' = (G.deleteEdges (M : Set ZFSet.{u})).edgeCut X := by
  let G' := G.deleteEdges (M : Set ZFSet.{u})
  let F := G'.edgeCut X
  have hZV : Z ⊆ V(G') := hZ_comp.le.vertexSet_mono
  have hXV : X ⊆ V(G') := (subset_union_left.trans_eq hXY).trans hZV
  obtain ⟨x₀, hx₀X⟩ := hX_conn.nonempty
  let X' : Set ZFSet.{u} := {w | (G.deleteEdges F).Reachable x₀ w}
  have hle_XF : G'.induce X ≤ G.deleteEdges F := by
    refine ⟨fun x hx ↦ ?_, fun e a b hl ↦ ?_⟩
    · have hxG' : x ∈ V(G') := hXV (by simpa using hx)
      simpa [G'] using hxG'
    · rw [Graph.induce_isLink] at hl
      obtain ⟨hl', haX, hbX⟩ := hl
      have hlG : G.IsLink e a b := by
        rw [Graph.deleteEdges_isLink] at hl'; exact hl'.1
      rw [Graph.deleteEdges_isLink]
      refine ⟨hlG, fun heF ↦ ?_⟩
      obtain ⟨u, v, huv, _, hvX⟩ := Graph.mem_edgeCut_iff.mp heF
      rcases hl'.left_eq_or_eq huv with rfl | rfl
      · exact hvX ((hl'.right_unique huv) ▸ hbX)
      · exact hvX haX
  have hXX' : X ⊆ X' := fun x hx ↦ (hX_conn.reachable hx₀X hx).mono hle_XF
  have hdisjX'Y : Disjoint X' Y := disjoint_right.mpr fun y hyY hyX' ↦ by
    have hreachZ : (G'.induce Z).Reachable x₀ y :=
      hZ_conn.reachable (hXY ▸ Or.inl hx₀X) (hXY ▸ Or.inr hyY)
    have hreachM : G'.Reachable x₀ y := hreachZ.mono (G'.induce_le hZV)
    have hy_not_X : y ∉ X := disjoint_right.mp hdisj hyY
    have hsepG' : SeparatesVertices G' F x₀ y :=
      separatesVertices_iff.mpr (G'.not_reachable_deleteEdges_edgeCut hx₀X hy_not_X)
    have hsepG : SeparatesVertices G F x₀ y :=
      separatesVertices_of_separatesVertices_deleteEdges hM hzG hord hreachM hF_card hsepG'
    exact separatesVertices_iff.mp hsepG hyX'
  have hcut_eq : G.edgeCut X' = F := by
    refine Subset.antisymm (G.edgeCut_setOf_reachable_deleteEdges_subset F x₀) fun e heF ↦ ?_
    obtain ⟨u, v, huv', huX, hvX⟩ := Graph.mem_edgeCut_iff.mp heF
    have huvG : G.IsLink e u v := by
      rw [Graph.deleteEdges_isLink] at huv'; exact huv'.1
    have hvZ : v ∈ Z := huv'.reachable.mem_of_edgeCut_eq_empty hZ_cut (hXY ▸ Or.inl huX)
    have hvY : v ∈ Y := (hXY ▸ hvZ).resolve_left hvX
    exact Graph.mem_edgeCut_iff.mpr ⟨u, v, huvG, hXX' huX, disjoint_right.mp hdisjX'Y hvY⟩
  exact ⟨X', hXX', hdisjX'Y, hcut_eq⟩

/-- Deleting a `paperSigma`-elementary submodel `M` with `(M.card.ord).toZFSet ⊆ M` from a
cut-balanced oriented multigraph `(G, o)` whose encoding belongs to `M` preserves cut-balance. -/
theorem isCutBalanced_deleteEdges_of_mem {M : ZFSet.{u}}
    (hM : IsSigmaElementary paperSigma M) (hord : (M.card.ord).toZFSet ⊆ M)
    {G : Graph ZFSet.{u} ZFSet.{u}} {o : G.Orientation} {hG : IsSmallGraph G}
    (hzD : encodeDigraph o hG ∈ M) (ho : IsCutBalanced o) :
    IsCutBalanced (o.restrict (Graph.deleteEdges_le (F := (M : Set ZFSet.{u})))) := by
  by_contra hnot
  let G' := G.deleteEdges (M : Set ZFSet.{u})
  let o' := o.restrict (Graph.deleteEdges_le (F := (M : Set ZFSet.{u})))
  have hzG : encodeGraph G hG ∈ M :=
    (hM.mem_of_pair_mem (encodeDigraph_def o hG ▸ hzD)).1
  obtain ⟨Z, X, Y, hZ_comp, hZ_conn, hZ_cut, hdisj, hXY, hX_conn, _, hover⟩ :=
    exists_component_partition_isOverloaded_of_not_isCutBalanced (o := o') hnot
  have hover' : #(outEdgeSet o' X) < #(inEdgeSet o' X) := isOverloaded_iff.mp hover
  have hbalX : #(inEdgeSet o X) = #(outEdgeSet o X) :=
    isCutBalanced_iff_forall_card_eq.mp ho X
  have hout_sub : outEdgeSet o' X ⊆ outEdgeSet o X := by
    rw [outEdgeSet_restrict_deleteEdges o (M : Set ZFSet.{u}) X]
    exact sdiff_subset
  have hin_sub : inEdgeSet o' X ⊆ inEdgeSet o X := by
    rw [inEdgeSet_restrict_deleteEdges o (M : Set ZFSet.{u}) X]
    exact sdiff_subset
  have hM_inf : ℵ₀ ≤ Cardinal.lift.{u + 1} M.card :=
    aleph0_le_lift_card hM
  have hF_card : #(G'.edgeCut X) ≤ Cardinal.lift.{u + 1} M.card := by
    rw [← outEdgeSet_union_inEdgeSet_eq_edgeCut o' X]
    rcases lt_or_ge #(outEdgeSet o X) ℵ₀ with hfin | hinf
    · have hlt : #(outEdgeSet o' X ∪ inEdgeSet o' X : Set ZFSet.{u}) < ℵ₀ :=
        (Cardinal.mk_union_le _ _).trans_lt <|
          Cardinal.add_lt_aleph0 ((Cardinal.mk_le_mk_of_subset hout_sub).trans_lt hfin)
            ((Cardinal.mk_le_mk_of_subset hin_sub).trans_lt (hbalX ▸ hfin))
      exact hlt.le.trans hM_inf
    · have hout_lt : #(outEdgeSet o' X) < #(outEdgeSet o X) := by
        refine lt_of_lt_of_le hover' ?_
        exact (Cardinal.mk_le_mk_of_subset hin_sub).trans_eq hbalX
      have hout_le_inter : #(outEdgeSet o X) ≤
          #(outEdgeSet o X ∩ (M : Set ZFSet.{u}) : Set ZFSet.{u}) := by
        by_contra! hinter_lt
        have hcov : outEdgeSet o X =
            outEdgeSet o' X ∪ (outEdgeSet o X ∩ (M : Set ZFSet.{u})) := by
          rw [outEdgeSet_restrict_deleteEdges o (M : Set ZFSet.{u}) X, sdiff_union_inter]
        have hle_sum : #(outEdgeSet o X) ≤
            #(outEdgeSet o' X) + #(outEdgeSet o X ∩ (M : Set ZFSet.{u}) : Set ZFSet.{u}) := by
          conv_lhs => rw [hcov]
          exact Cardinal.mk_union_le _ _
        exact not_le_of_gt (Cardinal.add_lt_of_lt hinf hout_lt hinter_lt) hle_sum
      have hout_le_M : #(outEdgeSet o X) ≤ Cardinal.lift.{u + 1} M.card := by
        rw [← cardinalMk_set_coe]
        exact hout_le_inter.trans (Cardinal.mk_le_mk_of_subset inter_subset_right)
      refine (Cardinal.mk_union_le _ _).trans ?_
      have hsum_le : #(outEdgeSet o' X) + #(inEdgeSet o' X) ≤ #(outEdgeSet o X) := by
        refine (add_le_add (Cardinal.mk_le_mk_of_subset hout_sub)
          ((Cardinal.mk_le_mk_of_subset hin_sub).trans_eq hbalX)).trans_eq ?_
        exact Cardinal.add_eq_self hinf
      exact hsum_le.trans hout_le_M
  obtain ⟨X', hXX', hdisjX'Y, hcut_eq⟩ :=
    exists_lifted_cut_of_component_partition hM hord hzG hZ_comp hZ_conn hZ_cut
      hdisj hXY hX_conn hF_card
  have hout_sub' : outEdgeSet o' X ⊆ outEdgeSet o X' := by
    intro e he
    rw [outEdgeSet_eq_of_edgeCut_eq_empty o' hZ_cut hdisj hXY] at he
    obtain ⟨he', htX, hhY⟩ := he
    have heG : e ∈ E(G) := Graph.deleteEdges_le.edgeSet_mono he'
    rw [Graph.Orientation.coe_restrict_tail] at htX
    rw [Graph.Orientation.coe_restrict_head] at hhY
    exact mem_outEdgeSet_iff.mpr ⟨heG, hXX' htX, disjoint_right.mp hdisjX'Y hhY⟩
  have hin_sub' : inEdgeSet o' X ⊆ inEdgeSet o X' := by
    intro e he
    rw [inEdgeSet_eq_of_edgeCut_eq_empty o' hZ_cut hdisj hXY] at he
    obtain ⟨he', htY, hhX⟩ := he
    have heG : e ∈ E(G) := Graph.deleteEdges_le.edgeSet_mono he'
    rw [Graph.Orientation.coe_restrict_tail] at htY
    rw [Graph.Orientation.coe_restrict_head] at hhX
    exact mem_inEdgeSet_iff.mpr ⟨heG, disjoint_right.mp hdisjX'Y htY, hXX' hhX⟩
  have hunion_eq : outEdgeSet o X' ∪ inEdgeSet o X' = outEdgeSet o' X ∪ inEdgeSet o' X := by
    rw [outEdgeSet_union_inEdgeSet_eq_edgeCut, outEdgeSet_union_inEdgeSet_eq_edgeCut, hcut_eq]
  have hout_eq : outEdgeSet o X' = outEdgeSet o' X :=
    Subset.antisymm (fun e he ↦ by
      rcases hunion_eq ▸ mem_union_left _ he with he_out | he_in
      · exact he_out
      · exact absurd (hin_sub' he_in) (disjoint_left.mp (disjoint_outEdgeSet_inEdgeSet o X') he))
      hout_sub'
  have hin_eq : inEdgeSet o X' = inEdgeSet o' X :=
    Subset.antisymm (fun e he ↦ by
      rcases hunion_eq ▸ mem_union_right _ he with he_out | he_in
      · exact absurd (hout_sub' he_out)
          (disjoint_right.mp (disjoint_outEdgeSet_inEdgeSet o X') he)
      · exact he_in)
      hin_sub'
  exact isCutBalanced_iff.mp ho X'
    (isOverloaded_iff.mpr (by rwa [hout_eq, hin_eq]))

/-- Deleting a `paperSigma`-elementary submodel `M` with `(M.card.ord).toZFSet ⊆ M` from a
multigraph `G` whose encoding belongs to `M` and whose cuts are all even or infinite preserves
`IsCutEvenOrInfinite`. -/
theorem isCutEvenOrInfinite_deleteEdges_of_mem {M : ZFSet.{u}}
    (hM : IsSigmaElementary paperSigma M) (hord : (M.card.ord).toZFSet ⊆ M)
    {G : Graph ZFSet.{u} ZFSet.{u}} {hG : IsSmallGraph G}
    (hzG : encodeGraph G hG ∈ M) (hG_even : IsCutEvenOrInfinite G) :
    IsCutEvenOrInfinite (G.deleteEdges (M : Set ZFSet.{u})) := by
  by_contra hnot
  obtain ⟨Z, X, Y, hZ_comp, hZ_conn, hZ_cut, hdisj, hXY, hX_conn, _, hfin_F, hodd_F⟩ :=
    exists_component_partition_odd_edgeCut_of_not_isCutEvenOrInfinite hnot
  have hM_inf : ℵ₀ ≤ Cardinal.lift.{u + 1} M.card :=
    aleph0_le_lift_card hM
  have hF_card : #((G.deleteEdges (M : Set ZFSet.{u})).edgeCut X) ≤
      Cardinal.lift.{u + 1} M.card :=
    hfin_F.lt_aleph0.le.trans hM_inf
  obtain ⟨X', _, _, hcut_eq⟩ :=
    exists_lifted_cut_of_component_partition hM hord hzG hZ_comp hZ_conn hZ_cut
      hdisj hXY hX_conn hF_card
  rcases isCutEvenOrInfinite_iff.mp hG_even X' with ⟨_, heven⟩ | hinf
  · rw [hcut_eq] at heven
    exact (Nat.not_even_iff_odd.mpr hodd_F) heven
  · exact hinf (hcut_eq ▸ hfin_F)

end CutPreservation

end Papers.arxiv_1704_08830
