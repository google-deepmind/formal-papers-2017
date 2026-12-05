module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Kloster, Philipp Kuinke, Michael P.
   O'Brien, Felix Reidl, Fernando Sánchez Villaamil, Blair D. Sullivan, Andrew van der Poel, "A
   practical fpt algorithm for Flow Decomposition and transcript assembly", arXiv:1706.07851,
   https://arxiv.org/abs/1706.07851. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1706_07851.Instances

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Series Chaining of Normalized Flow DAGs

This module provides the graph-theoretic series-composition machinery for Theorem 10 and
Corollary 11 (`main.tex:986-1047`) of arXiv:1706.07851:

* `normFlowDAG`: vertex-relabelling bijection moving `source ↦ 0` and `sink ↦ numVerts - 1`
  while preserving validity, total flow, and flow decompositions.
* `chainTwo`, `chainList`, `chainNormDAGs`: series chaining of normalized flow DAGs identifying
  consecutive sinks and sources, together with exact path concatenation and path splitting.
* `gadgetDAG`: the 2-vertex `k`-parallel-arc terminal gadget forcing exact weight-multiset
  uniqueness for any `≤ k` flow decomposition.
-/

public section

namespace Papers.arxiv_1706_07851

open Finset

/-! ### Canonical source/sink normalization (`source = 0`, `sink = numVerts - 1`) -/

/-- Involutive transposition of two natural numbers `a` and `b`. -/
@[expose] def swapNat (a b v : ℕ) : ℕ :=
  if decide (v = a) then b else if decide (v = b) then a else v

private lemma swapNat_swapNat (a b v : ℕ) : swapNat a b (swapNat a b v) = v := by
  unfold swapNat
  by_cases hva : v = a
  · subst hva; by_cases hab : v = b <;> simp [hab]
  · by_cases hvb : v = b
    · subst hvb; simp [hva]
    · simp [hva, hvb]

private lemma swapNat_lt {n a b v : ℕ} (ha : a < n) (hb : b < n) (hv : v < n) :
    swapNat a b v < n := by
  unfold swapNat; split_ifs <;> assumption

/-- Vertex bijection sending `s ↦ 0` and `t ↦ n - 1` on `{0, ..., n - 1}` when `s ≠ t`. -/
@[expose] def normVert (n s t v : ℕ) : ℕ :=
  swapNat (swapNat s 0 t) (n - 1) (swapNat s 0 v)

/-- Inverse of `normVert n s t`. -/
@[expose] def normVertInv (n s t v : ℕ) : ℕ :=
  swapNat s 0 (swapNat (swapNat s 0 t) (n - 1) v)

private lemma normVertInv_normVert (n s t v : ℕ) :
    normVertInv n s t (normVert n s t v) = v := by
  simp only [normVert, normVertInv, swapNat_swapNat]

private lemma normVert_normVertInv (n s t v : ℕ) :
    normVert n s t (normVertInv n s t v) = v := by
  simp only [normVert, normVertInv, swapNat_swapNat]

private lemma normVert_inj (n s t : ℕ) : Function.Injective (normVert n s t) :=
  Function.LeftInverse.injective (normVertInv_normVert n s t)

private lemma normVert_source {n s t : ℕ} (hs : s < n) (ht : t < n) (hst : s ≠ t) :
    normVert n s t s = 0 := by
  have hn : 2 ≤ n := by omega
  have h1 : swapNat s 0 s = 0 := by simp [swapNat]
  have ht' : swapNat s 0 t ≠ 0 := by
    unfold swapNat
    by_cases hts : t = s
    · exact absurd hts.symm hst
    · by_cases ht0 : t = 0
      · subst ht0; simpa [hst.symm] using hst
      · simp [hts, ht0]
  rw [normVert, h1, swapNat]
  have h0n : (0 : ℕ) ≠ n - 1 := by omega
  simp [Ne.symm ht', h0n]

private lemma normVert_sink {n s t : ℕ} :
    normVert n s t t = n - 1 := by
  simp [normVert, swapNat]

private lemma normVert_lt {n s t v : ℕ} (hs : s < n) (ht : t < n) (hv : v < n) :
    normVert n s t v < n := by
  have h0 : 0 < n := by omega
  have hn1 : n - 1 < n := by omega
  exact swapNat_lt (swapNat_lt hs h0 ht) hn1 (swapNat_lt hs h0 hv)

private lemma normVertInv_lt {n s t v : ℕ} (hs : s < n) (ht : t < n) (hv : v < n) :
    normVertInv n s t v < n := by
  have h0 : 0 < n := by omega
  have hn1 : n - 1 < n := by omega
  exact swapNat_lt hs h0 (swapNat_lt (swapNat_lt hs h0 ht) hn1 hv)

/-- Relabel `D` so its source is `0` and its sink is `D.numVerts - 1`, preserving arc order. -/
@[expose] def normFlowDAG (D : FlowDAG) : FlowDAG :=
  ⟨D.numVerts, 0, D.numVerts - 1,
   D.arcs.map fun e =>
     ((normVert D.numVerts D.source D.sink e.1.1,
       normVert D.numVerts D.source D.sink e.1.2), e.2)⟩

private lemma list_sum_filter_fin_eq {L : List ((ℕ × ℕ) × ℕ)} (p : ((ℕ × ℕ) × ℕ) → Bool) :
    (∑ i ∈ univ.filter (fun i : Fin L.length => p L[i.val] = true), (L[i.val]).2) =
      ((L.filter p).map Prod.snd).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [sum_filter]; dsimp only [List.length_cons]; rw [Fin.sum_univ_succ]
    simp only [List.filter_cons, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ]
    rw [← sum_filter, ih]
    by_cases hx : p x = true <;> simp [hx]

private lemma flowDAG_outSum_source_eq_totalFlowNat {D : FlowDAG} (h : D.IsValid) :
    ((D.arcs.filter fun e => e.1.1 == D.source).map Prod.snd).sum = D.totalFlowNat := by
  rw [← D.totalFlow_toStFlow h, StFlow.totalFlow_eq_sum,
    ← list_sum_filter_fin_eq (L := D.arcs) (fun e => e.1.1 == D.source)]
  refine sum_congr ?_ fun a _ => (FlowDAG.toStFlow_val D h a).symm
  ext a
  simp [StDAG.mem_outArcs, FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val, Fin.ext_iff]

private lemma flowDAG_inSum_sink_eq_totalFlowNat {D : FlowDAG} (h : D.IsValid) :
    ((D.arcs.filter fun e => e.1.2 == D.sink).map Prod.snd).sum = D.totalFlowNat := by
  rw [← D.totalFlow_toStFlow h, ← (D.toStFlow h).sum_inArcs_t_eq_totalFlow,
    ← list_sum_filter_fin_eq (L := D.arcs) (fun e => e.1.2 == D.sink)]
  refine sum_congr ?_ fun a _ => (FlowDAG.toStFlow_val D h a).symm
  ext a
  simp [StDAG.mem_inArcs, FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_t_val, Fin.ext_iff]

theorem normFlowDAG_isValid {D : FlowDAG} (h : D.IsValid) : (normFlowDAG D).IsValid := by
  have hn2 : 2 ≤ D.numVerts := by
    have := h.source_lt; have := h.sink_lt; have := h.source_ne_sink; omega
  let f := normVert D.numVerts D.source D.sink
  let g := normVertInv D.numVerts D.source D.sink
  have hfs : f D.source = 0 := normVert_source h.source_lt h.sink_lt h.source_ne_sink
  have hft : f D.sink = D.numVerts - 1 := normVert_sink
  have hfg (v : ℕ) : f (g v) = v := normVert_normVertInv _ _ _ v
  have hgf (v : ℕ) : g (f v) = v := normVertInv_normVert _ _ _ v
  have hflt {v} (hv : v < D.numVerts) : f v < D.numVerts := normVert_lt h.source_lt h.sink_lt hv
  have hglt {v} (hv : v < D.numVerts) : g v < D.numVerts := normVertInv_lt h.source_lt h.sink_lt hv
  have hadj_iff (u v : ℕ) : (normFlowDAG D).Adj u v ↔ D.Adj (g u) (g v) := by
    simp only [FlowDAG.adj_iff, normFlowDAG, List.mem_map]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl, rfl⟩
      exact ⟨e, he, (hgf e.1.1).symm, (hgf e.1.2).symm⟩
    · rintro ⟨e, he, h1, h2⟩
      exact ⟨((f e.1.1, f e.1.2), e.2), ⟨e, he, rfl⟩, by rw [h1, hfg], by rw [h2, hfg]⟩
  have htr : ∀ {u v : ℕ}, Relation.TransGen (normFlowDAG D).Adj u v →
      Relation.TransGen D.Adj (g u) (g v) := by
    intro u v ht
    induction ht with
    | single h1 => exact Relation.TransGen.single ((hadj_iff _ _).1 h1)
    | tail _ h1 ih => exact ih.tail ((hadj_iff _ _).1 h1)
  refine ⟨by simp [normFlowDAG]; omega, by simp [normFlowDAG]; omega,
    by simp [normFlowDAG]; omega, ?_, ?_, fun v hv => h.acyclic (g v) (htr hv), ?_, ?_, ?_⟩
  · intro e he
    simp only [normFlowDAG, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact ⟨hflt (h.endpoints_lt e' he').1, hflt (h.endpoints_lt e' he').2⟩
  · intro e he
    simp only [normFlowDAG, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact h.flow_pos e' he'
  · intro v hv
    dsimp only [normFlowDAG] at hv ⊢
    have hiff : (∀ e ∈ D.arcs.map fun e => ((f e.1.1, f e.1.2), e.2), e.1.2 ≠ v) ↔
        ∀ e ∈ D.arcs, e.1.2 ≠ g v := by
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact ⟨fun h1 e he h2 => h1 e he (by rw [h2, hfg]),
        fun h1 e he h2 => h1 e he (by rw [← h2, hgf])⟩
    rw [hiff, h.inArcs_empty_iff (g v) (hglt hv)]
    exact ⟨fun h1 => by rw [← hfg v, h1, hfs], fun h1 => by rw [h1, ← hfs, hgf]⟩
  · intro v hv
    dsimp only [normFlowDAG] at hv ⊢
    have hiff : (∀ e ∈ D.arcs.map fun e => ((f e.1.1, f e.1.2), e.2), e.1.1 ≠ v) ↔
        ∀ e ∈ D.arcs, e.1.1 ≠ g v := by
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact ⟨fun h1 e he h2 => h1 e he (by rw [h2, hfg]),
        fun h1 e he h2 => h1 e he (by rw [← h2, hgf])⟩
    rw [hiff, h.outArcs_empty_iff (g v) (hglt hv)]
    exact ⟨fun h1 => by rw [← hfg v, h1, hft], fun h1 => by rw [h1, ← hft, hgf]⟩
  · intro v hv hv0 hvt
    dsimp only [normFlowDAG] at hv hv0 hvt ⊢
    have hgs : g v ≠ D.source := fun h1 => hv0 (by rw [← hfg v, h1, hfs])
    have hgt : g v ≠ D.sink := fun h1 => hvt (by rw [← hfg v, h1, hft])
    have hfilt_in :
        (((D.arcs.map fun e => ((f e.1.1, f e.1.2), e.2)).filter fun e => e.1.2 == v).map
          Prod.snd).sum = ((D.arcs.filter fun e => e.1.2 == g v).map Prod.snd).sum := by
      rw [List.filter_map, List.map_map]
      have hpred : (fun e : (ℕ × ℕ) × ℕ => (f e.1.2 == v)) = fun e => e.1.2 == g v := by
        funext e; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
        exact ⟨fun h1 => by rw [← h1, hgf], fun h1 => by rw [h1, hfg]⟩
      change ((D.arcs.filter (fun e => f e.1.2 == v)).map Prod.snd).sum = _
      rw [hpred]
    have hfilt_out :
        (((D.arcs.map fun e => ((f e.1.1, f e.1.2), e.2)).filter fun e => e.1.1 == v).map
          Prod.snd).sum = ((D.arcs.filter fun e => e.1.1 == g v).map Prod.snd).sum := by
      rw [List.filter_map, List.map_map]
      have hpred : (fun e : (ℕ × ℕ) × ℕ => (f e.1.1 == v)) = fun e => e.1.1 == g v := by
        funext e; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
        exact ⟨fun h1 => by rw [← h1, hgf], fun h1 => by rw [h1, hfg]⟩
      change ((D.arcs.filter (fun e => f e.1.1 == v)).map Prod.snd).sum = _
      rw [hpred]
    rw [hfilt_in, hfilt_out]
    exact h.conserve (g v) (hglt hv) hgs hgt

theorem normFlowDAG_totalFlowNat {D : FlowDAG} (h : D.IsValid) :
    (normFlowDAG D).totalFlowNat = D.totalFlowNat := by
  have hfs := normVert_source h.source_lt h.sink_lt h.source_ne_sink
  have hgf (v : ℕ) := normVertInv_normVert D.numVerts D.source D.sink v
  rw [← flowDAG_outSum_source_eq_totalFlowNat (normFlowDAG_isValid h),
    ← flowDAG_outSum_source_eq_totalFlowNat h]
  dsimp only [normFlowDAG]
  rw [List.filter_map, List.map_map]
  have hpred : (fun e : (ℕ × ℕ) × ℕ =>
      normVert D.numVerts D.source D.sink e.1.1 == 0) = fun e => e.1.1 == D.source := by
    funext e; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
    exact ⟨fun h1 => by rw [← hgf e.1.1, h1, ← hfs, hgf], fun h1 => by rw [h1, hfs]⟩
  change ((D.arcs.filter (fun e => normVert D.numVerts D.source D.sink e.1.1 == 0)).map
    Prod.snd).sum = _
  rw [hpred]

theorem normFlowDAG_decomp_iff {D : FlowDAG} (h : D.IsValid) {k : ℕ} {w : Fin k → ℕ} :
    HasPrescribedWeightFlowDecomp ((normFlowDAG D).toStDAG (normFlowDAG_isValid h))
        ((normFlowDAG D).toStFlow (normFlowDAG_isValid h)) k w ↔
      HasPrescribedWeightFlowDecomp (D.toStDAG h) (D.toStFlow h) k w := by
  let hN := normFlowDAG_isValid h
  have hlen : (normFlowDAG D).arcs.length = D.arcs.length := List.length_map _
  have hfs := normVert_source h.source_lt h.sink_lt h.source_ne_sink
  have hft : normVert D.numVerts D.source D.sink D.sink = D.numVerts - 1 := normVert_sink
  have hfinj := normVert_inj D.numVerts D.source D.sink
  let toN (a : Fin D.arcs.length) : Fin (normFlowDAG D).arcs.length := Fin.cast hlen.symm a
  let ofN (a : Fin (normFlowDAG D).arcs.length) : Fin D.arcs.length := Fin.cast hlen a
  have hsrcN (a : Fin D.arcs.length) :
      (((normFlowDAG D).toStDAG hN).src (toN a)).val =
        normVert D.numVerts D.source D.sink ((D.toStDAG h).src a).val := by
    rw [FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_src_val]
    simp only [normFlowDAG, toN, List.getElem_map]
    rfl
  have htgtN (a : Fin D.arcs.length) :
      (((normFlowDAG D).toStDAG hN).tgt (toN a)).val =
        normVert D.numVerts D.source D.sink ((D.toStDAG h).tgt a).val := by
    rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_tgt_val]
    simp only [normFlowDAG, toN, List.getElem_map]
    rfl
  have hvalN (a : Fin D.arcs.length) :
      ((normFlowDAG D).toStFlow hN).val (toN a) = (D.toStFlow h).val a := by
    rw [FlowDAG.toStFlow_val, FlowDAG.toStFlow_val]
    simp only [normFlowDAG, toN, List.getElem_map]
    rfl
  constructor
  · rintro ⟨P, hwpos, hcov⟩
    refine ⟨fun j => ⟨(P j).arcs.map ofN, by simp [(P j).ne_nil], ?_, ?_, ?_⟩, hwpos, fun a => ?_⟩
    · apply Fin.ext
      have hhd := congrArg Fin.val (P j).head_src
      rw [FlowDAG.toStDAG_s_val] at hhd
      have heq : (P j).arcs.head (P j).ne_nil =
          toN (((P j).arcs.map ofN).head (by simp [(P j).ne_nil])) := by
        rw [List.head_map]; rfl
      rw [heq, hsrcN] at hhd
      rw [FlowDAG.toStDAG_s_val]
      exact hfinj (hhd.trans hfs.symm)
    · apply Fin.ext
      have hlt := congrArg Fin.val (P j).last_tgt
      rw [FlowDAG.toStDAG_t_val] at hlt
      have heq : (P j).arcs.getLast (P j).ne_nil =
          toN (((P j).arcs.map ofN).getLast (by simp [(P j).ne_nil])) := by
        rw [List.getLast_map]; rfl
      rw [heq, htgtN] at hlt
      rw [FlowDAG.toStDAG_t_val]
      exact hfinj (hlt.trans hft.symm)
    · rw [List.isChain_map]
      refine (P j).chained.imp fun a b hab => ?_
      apply Fin.ext
      have hv := congrArg Fin.val hab
      have ha' : a = toN (ofN a) := rfl
      have hb' : b = toN (ofN b) := rfl
      rw [ha', hb', htgtN, hsrcN] at hv
      exact hfinj hv
    · have hc := hcov (toN a)
      rw [hvalN] at hc
      rw [hc]
      refine sum_congr rfl fun j _ => ?_
      have hmem : toN a ∈ (P j).arcs ↔ a ∈ (P j).arcs.map ofN := by
        simp only [List.mem_map]
        exact ⟨fun h1 => ⟨toN a, h1, rfl⟩, fun ⟨b, hb, hba⟩ => by subst hba; exact hb⟩
      simp only [hmem]
  · rintro ⟨P, hwpos, hcov⟩
    refine ⟨fun j => ⟨(P j).arcs.map toN, by simp [(P j).ne_nil], ?_, ?_, ?_⟩, hwpos, fun a => ?_⟩
    · apply Fin.ext
      have hhd := congrArg Fin.val (P j).head_src
      rw [List.head_map, hsrcN, hhd, FlowDAG.toStDAG_s_val, FlowDAG.toStDAG_s_val]
      exact hfs
    · apply Fin.ext
      have hlt := congrArg Fin.val (P j).last_tgt
      rw [List.getLast_map, htgtN, hlt, FlowDAG.toStDAG_t_val, FlowDAG.toStDAG_t_val]
      exact hft
    · rw [List.isChain_map]
      refine (P j).chained.imp fun a b hab => ?_
      apply Fin.ext
      rw [htgtN, hsrcN, congrArg Fin.val hab]
    · have ha' : a = toN (ofN a) := rfl
      rw [ha', hvalN, hcov (ofN a)]
      refine sum_congr rfl fun j _ => ?_
      have hmem : ofN a ∈ (P j).arcs ↔ toN (ofN a) ∈ (P j).arcs.map toN := by
        simp only [List.mem_map]
        exact ⟨fun h1 => ⟨ofN a, h1, rfl⟩, fun ⟨b, hb, hba⟩ => by
          have : b = ofN a := Fin.ext (by simpa [toN] using congrArg Fin.val hba)
          rwa [← this]⟩
      simp only [hmem]

/-! ### Series composition `chainTwo` and `gadgetDAG` -/

/-- Normalized `FlowDAG` property: valid, `source = 0`, and `sink = numVerts - 1`. -/
structure IsNormValid (D : FlowDAG) : Prop where
  valid : D.IsValid
  source_zero : D.source = 0
  sink_last : D.sink = D.numVerts - 1

theorem normFlowDAG_isNormValid {D : FlowDAG} (h : D.IsValid) :
    IsNormValid (normFlowDAG D) :=
  ⟨normFlowDAG_isValid h, rfl, rfl⟩

theorem IsNormValid.two_le {D : FlowDAG} (h : IsNormValid D) : 2 ≤ D.numVerts := by
  have := h.valid.source_lt; have := h.valid.sink_lt; have := h.valid.source_ne_sink
  have := h.source_zero; have := h.sink_last; omega

theorem IsNormValid.arc_bounds {D : FlowDAG} (h : IsNormValid D) {e : (ℕ × ℕ) × ℕ}
    (he : e ∈ D.arcs) : e.1.1 < D.numVerts - 1 ∧ 0 < e.1.2 ∧ e.1.2 ≤ D.numVerts - 1 := by
  have ⟨h1, h2⟩ := h.valid.endpoints_lt e he
  have hns : e.1.2 ≠ 0 := by
    rw [← h.source_zero]
    exact (h.valid.inArcs_empty_iff D.source h.valid.source_lt).2 rfl e he
  have hnt : e.1.1 ≠ D.numVerts - 1 := by
    rw [← h.sink_last]
    exact (h.valid.outArcs_empty_iff D.sink h.valid.sink_lt).2 rfl e he
  omega

/-- Series composition of two normalized `FlowDAG`s identifying `D₁.sink` with `D₂.source`. -/
@[expose] def chainTwo (D₁ D₂ : FlowDAG) : FlowDAG :=
  let off := D₁.numVerts - 1
  ⟨D₁.numVerts + D₂.numVerts - 1, 0, off + (D₂.numVerts - 1),
   D₁.arcs ++ D₂.arcs.map fun e => ((e.1.1 + off, e.1.2 + off), e.2)⟩

private lemma chainTwo_isNormValid {D₁ D₂ : FlowDAG} (h₁ : IsNormValid D₁) (h₂ : IsNormValid D₂)
    (hflow : D₁.totalFlowNat = D₂.totalFlowNat) : IsNormValid (chainTwo D₁ D₂) := by
  set off := D₁.numVerts - 1
  have h12 := h₁.two_le
  have h22 := h₂.two_le
  have hoff_pos : 0 < off := by omega
  have hnv : (chainTwo D₁ D₂).numVerts = off + D₂.numVerts := by simp [chainTwo]; omega
  have hsink : (chainTwo D₁ D₂).sink = (chainTwo D₁ D₂).numVerts - 1 := by
    simp [chainTwo]; omega
  have hD2_reach : ∀ {u v : ℕ}, Relation.TransGen (chainTwo D₁ D₂).Adj u v → off ≤ u →
      off < v ∧ Relation.TransGen D₂.Adj (u - off) (v - off) := by
    intro u v htr
    induction htr with
    | @single w h1 =>
      intro hu
      obtain ⟨e, he, hsrc, htgt⟩ := h1
      simp only [chainTwo, List.mem_append, List.mem_map] at he
      rcases he with he1 | ⟨e', he', rfl⟩
      · have := (h₁.arc_bounds he1).1; omega
      · have ⟨_, hb2, _⟩ := h₂.arc_bounds he'
        have hu' : e'.1.1 = u - off := by dsimp at hsrc; omega
        have hv' : e'.1.2 = w - off := by dsimp at htgt; omega
        exact ⟨by dsimp at htgt; omega, Relation.TransGen.single ⟨e', he', hu', hv'⟩⟩
    | @tail mid w _ h1 ih =>
      intro hu
      obtain ⟨hmid, htr2⟩ := ih hu
      obtain ⟨e, he, hsrc, htgt⟩ := h1
      simp only [chainTwo, List.mem_append, List.mem_map] at he
      rcases he with he1 | ⟨e', he', rfl⟩
      · have := (h₁.arc_bounds he1).1; omega
      · have ⟨_, hb2, _⟩ := h₂.arc_bounds he'
        have hu' : e'.1.1 = mid - off := by dsimp at hsrc; omega
        have hv' : e'.1.2 = w - off := by dsimp at htgt; omega
        exact ⟨by dsimp at htgt; omega, htr2.tail ⟨e', he', hu', hv'⟩⟩
  have hD1_reach : ∀ {u v : ℕ}, Relation.TransGen (chainTwo D₁ D₂).Adj u v → v < off →
      Relation.TransGen D₁.Adj u v := by
    intro u v htr
    induction htr with
    | single h1 =>
      intro hv
      obtain ⟨e, he, hsrc, htgt⟩ := h1
      simp only [chainTwo, List.mem_append, List.mem_map] at he
      rcases he with he1 | ⟨e', he', rfl⟩
      · exact Relation.TransGen.single ⟨e, he1, hsrc, htgt⟩
      · have := (h₂.arc_bounds he').2.1; dsimp at htgt; omega
    | tail _ h1 ih =>
      intro hv
      obtain ⟨e, he, hsrc, htgt⟩ := h1
      simp only [chainTwo, List.mem_append, List.mem_map] at he
      rcases he with he1 | ⟨e', he', rfl⟩
      · have hmid : e.1.1 < off := (h₁.arc_bounds he1).1
        rw [hsrc] at hmid
        exact (ih hmid).tail ⟨e, he1, hsrc, htgt⟩
      · have := (h₂.arc_bounds he').2.1; dsimp at htgt; omega
  refine ⟨⟨by simp [chainTwo]; omega, by simp [chainTwo]; omega, by simp [chainTwo]; omega,
    ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, hsink⟩
  · intro e he
    simp only [chainTwo, List.mem_append, List.mem_map] at he
    rcases he with he1 | ⟨e', he', rfl⟩
    · have ⟨a, b⟩ := h₁.valid.endpoints_lt e he1; simp [chainTwo]; omega
    · have ⟨a, b⟩ := h₂.valid.endpoints_lt e' he'; simp [chainTwo]; omega
  · intro e he
    simp only [chainTwo, List.mem_append, List.mem_map] at he
    rcases he with he1 | ⟨e', he', rfl⟩
    · exact h₁.valid.flow_pos e he1
    · exact h₂.valid.flow_pos e' he'
  · intro v hv
    by_cases hvo : off ≤ v
    · exact h₂.valid.acyclic (v - off) (hD2_reach hv hvo).2
    · exact h₁.valid.acyclic v (hD1_reach hv (by omega))
  · intro v hv
    constructor
    · intro hall
      by_cases hvo : v ≤ off
      · have h1 : ∀ e ∈ D₁.arcs, e.1.2 ≠ v := fun e he => hall e (List.mem_append_left _ he)
        have := (h₁.valid.inArcs_empty_iff v (by omega)).1 h1
        rw [this, h₁.source_zero]; rfl
      · have h2 : ∀ e ∈ D₂.arcs, e.1.2 ≠ v - off := fun e he hEq =>
          hall ((e.1.1 + off, e.1.2 + off), e.2)
            (List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩)) (by dsimp; omega)
        have hv2 : v - off < D₂.numVerts := by rw [hnv] at hv; omega
        have := (h₂.valid.inArcs_empty_iff (v - off) hv2).1 h2
        rw [h₂.source_zero] at this; omega
    · rintro rfl e he
      simp only [chainTwo, List.mem_append, List.mem_map] at he ⊢
      rcases he with he1 | ⟨e', he', rfl⟩
      · have := (h₁.arc_bounds he1).2.1; omega
      · have := (h₂.arc_bounds he').2.1; dsimp; omega
  · intro v hv
    constructor
    · intro hall
      by_cases hvo : v < off
      · have h1 : ∀ e ∈ D₁.arcs, e.1.1 ≠ v := fun e he => hall e (List.mem_append_left _ he)
        have := (h₁.valid.outArcs_empty_iff v (by omega)).1 h1
        rw [h₁.sink_last] at this; omega
      · have h2 : ∀ e ∈ D₂.arcs, e.1.1 ≠ v - off := fun e he hEq =>
          hall ((e.1.1 + off, e.1.2 + off), e.2)
            (List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩)) (by dsimp; omega)
        have hv2 : v - off < D₂.numVerts := by rw [hnv] at hv; omega
        have := (h₂.valid.outArcs_empty_iff (v - off) hv2).1 h2
        rw [h₂.sink_last] at this
        simp only [chainTwo]; omega
    · rintro rfl e he
      simp only [chainTwo, List.mem_append, List.mem_map] at he ⊢
      rcases he with he1 | ⟨e', he', rfl⟩
      · have := (h₁.arc_bounds he1).1; simp; omega
      · have := (h₂.arc_bounds he').1; dsimp; omega
  · intro v hv hv0 hvt
    simp only [chainTwo, List.filter_append, List.map_append, List.sum_append]
    by_cases hlt : v < off
    · have h2in : ((D₂.arcs.map fun e => ((e.1.1 + off, e.1.2 + off), e.2)).filter
          fun e => e.1.2 == v) = [] := by
        rw [List.filter_eq_nil_iff]; intro e he; simp only [List.mem_map] at he
        obtain ⟨e', he', rfl⟩ := he; have := (h₂.arc_bounds he').2.1; simp; omega
      have h2out : ((D₂.arcs.map fun e => ((e.1.1 + off, e.1.2 + off), e.2)).filter
          fun e => e.1.1 == v) = [] := by
        rw [List.filter_eq_nil_iff]; intro e he; simp only [List.mem_map] at he
        obtain ⟨e', _, rfl⟩ := he; simp; omega
      rw [h2in, h2out]; simp only [List.map_nil, List.sum_nil, add_zero]
      exact h₁.valid.conserve v (by omega) (by rw [h₁.source_zero]; exact hv0)
        (by rw [h₁.sink_last]; omega)
    · by_cases heq : v = off
      · subst heq
        have h2in : ((D₂.arcs.map fun e => ((e.1.1 + off, e.1.2 + off), e.2)).filter
            fun e => e.1.2 == off) = [] := by
          rw [List.filter_eq_nil_iff]; intro e he; simp only [List.mem_map] at he
          obtain ⟨e', he', rfl⟩ := he; have := (h₂.arc_bounds he').2.1; simp; omega
        have h1out : (D₁.arcs.filter fun e => e.1.1 == off) = [] := by
          rw [List.filter_eq_nil_iff]; intro e he; have := (h₁.arc_bounds he).1; simp; omega
        rw [h2in, h1out]; simp only [List.map_nil, List.sum_nil, add_zero, zero_add]
        have h1sum : ((D₁.arcs.filter fun e => e.1.2 == off).map Prod.snd).sum =
            D₁.totalFlowNat := by
          have hs := h₁.sink_last
          change ((D₁.arcs.filter fun e => e.1.2 == D₁.numVerts - 1).map Prod.snd).sum = _
          rw [← hs]; exact flowDAG_inSum_sink_eq_totalFlowNat h₁.valid
        have h2sum : (((D₂.arcs.map fun e => ((e.1.1 + off, e.1.2 + off), e.2)).filter
            fun e => e.1.1 == off).map Prod.snd).sum = D₂.totalFlowNat := by
          rw [← flowDAG_outSum_source_eq_totalFlowNat h₂.valid, h₂.source_zero,
            List.filter_map, List.map_map]
          have hpred : (fun e : (ℕ × ℕ) × ℕ => e.1.1 + off == off) = fun e => e.1.1 == 0 := by
            funext e; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
          change ((D₂.arcs.filter (fun e => e.1.1 + off == off)).map Prod.snd).sum = _
          rw [hpred]
        rw [h1sum, h2sum, hflow]
      · have hgt : off < v := by omega
        have h1in : (D₁.arcs.filter fun e => e.1.2 == v) = [] := by
          rw [List.filter_eq_nil_iff]; intro e he; have := (h₁.arc_bounds he).2.2; simp; omega
        have h1out : (D₁.arcs.filter fun e => e.1.1 == v) = [] := by
          rw [List.filter_eq_nil_iff]; intro e he; have := (h₁.arc_bounds he).1; simp; omega
        rw [h1in, h1out]; simp only [List.map_nil, List.sum_nil, zero_add]
        have h2in : (((D₂.arcs.map fun e => ((e.1.1 + off, e.1.2 + off), e.2)).filter
            fun e => e.1.2 == v).map Prod.snd).sum =
            ((D₂.arcs.filter fun e => e.1.2 == v - off).map Prod.snd).sum := by
          rw [List.filter_map, List.map_map]
          have hpred : (fun e : (ℕ × ℕ) × ℕ => e.1.2 + off == v) = fun e => e.1.2 == v - off := by
            funext e; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
          change ((D₂.arcs.filter (fun e => e.1.2 + off == v)).map Prod.snd).sum = _
          rw [hpred]
        have h2out : (((D₂.arcs.map fun e => ((e.1.1 + off, e.1.2 + off), e.2)).filter
            fun e => e.1.1 == v).map Prod.snd).sum =
            ((D₂.arcs.filter fun e => e.1.1 == v - off).map Prod.snd).sum := by
          rw [List.filter_map, List.map_map]
          have hpred : (fun e : (ℕ × ℕ) × ℕ => e.1.1 + off == v) = fun e => e.1.1 == v - off := by
            funext e; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
          change ((D₂.arcs.filter (fun e => e.1.1 + off == v)).map Prod.snd).sum = _
          rw [hpred]
        rw [h2in, h2out]
        exact h₂.valid.conserve (v - off) (by rw [hnv] at hv; omega)
          (by rw [h₂.source_zero]; omega) (by rw [h₂.sink_last]; simp [chainTwo] at hvt; omega)

private lemma chainTwo_totalFlowNat {D₁ D₂ : FlowDAG} (h₁ : IsNormValid D₁) (h₂ : IsNormValid D₂)
    (hflow : D₁.totalFlowNat = D₂.totalFlowNat) :
    (chainTwo D₁ D₂).totalFlowNat = D₁.totalFlowNat := by
  have h12 := h₁.two_le
  have hC := chainTwo_isNormValid h₁ h₂ hflow
  rw [← flowDAG_outSum_source_eq_totalFlowNat hC.valid,
    ← flowDAG_outSum_source_eq_totalFlowNat h₁.valid]
  simp only [chainTwo, List.filter_append, List.map_append, List.sum_append]
  have hzero : ((D₂.arcs.map fun e => ((e.1.1 + (D₁.numVerts - 1),
      e.1.2 + (D₁.numVerts - 1)), e.2)).filter fun e => e.1.1 == 0) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    simp only [List.mem_map] at he
    obtain ⟨e', _, rfl⟩ := he
    simp; omega
  rw [hzero, h₁.source_zero]; simp

private lemma chainTwo_decomp_of {D₁ D₂ : FlowDAG} (h₁ : IsNormValid D₁) (h₂ : IsNormValid D₂)
    (hflow : D₁.totalFlowNat = D₂.totalFlowNat) {k : ℕ} {w : Fin k → ℕ}
    (hd₁ : HasPrescribedWeightFlowDecomp (D₁.toStDAG h₁.valid) (D₁.toStFlow h₁.valid) k w)
    (hd₂ : HasPrescribedWeightFlowDecomp (D₂.toStDAG h₂.valid) (D₂.toStFlow h₂.valid) k w) :
    let hC := chainTwo_isNormValid h₁ h₂ hflow
    HasPrescribedWeightFlowDecomp ((chainTwo D₁ D₂).toStDAG hC.valid)
      ((chainTwo D₁ D₂).toStFlow hC.valid) k w := by
  intro hC
  obtain ⟨P₁, hwpos, hcov₁⟩ := hd₁
  obtain ⟨P₂, _, hcov₂⟩ := hd₂
  let C := chainTwo D₁ D₂
  let L₁ := D₁.arcs.length
  let off := D₁.numVerts - 1
  have hlenC : C.arcs.length = L₁ + D₂.arcs.length := by simp [C, chainTwo, L₁]
  let inL (a : Fin L₁) : Fin C.arcs.length := ⟨a.val, by omega⟩
  let inR (b : Fin D₂.arcs.length) : Fin C.arcs.length := ⟨L₁ + b.val, by omega⟩
  have hgetL (a : Fin L₁) : C.arcs[(inL a).val] = D₁.arcs[a.val] := by
    simp [C, chainTwo, inL, List.getElem_append_left a.isLt]
  have hgetR (b : Fin D₂.arcs.length) :
      C.arcs[(inR b).val] = (((D₂.arcs[b.val]).1.1 + off, (D₂.arcs[b.val]).1.2 + off),
        (D₂.arcs[b.val]).2) := by
    simp only [C, chainTwo, inR, L₁, off]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [List.getElem_map, Nat.add_sub_cancel_left]
  refine ⟨fun j => ⟨(P₁ j).arcs.map inL ++ (P₂ j).arcs.map inR,
      List.append_ne_nil_of_left_ne_nil (by simp [(P₁ j).ne_nil]) _, ?_, ?_, ?_⟩,
    hwpos, fun a => ?_⟩
  · apply Fin.ext
    rw [List.head_append_of_ne_nil (by simp [(P₁ j).ne_nil]), List.head_map,
      FlowDAG.toStDAG_src_val, hgetL, FlowDAG.toStDAG_s_val]
    have := congrArg Fin.val (P₁ j).head_src
    rwa [FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val, h₁.source_zero] at this
  · apply Fin.ext
    rw [List.getLast_append_of_ne_nil _ (by simp [(P₂ j).ne_nil]), List.getLast_map,
      FlowDAG.toStDAG_tgt_val, hgetR, FlowDAG.toStDAG_t_val]
    have := congrArg Fin.val (P₂ j).last_tgt
    rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_t_val, h₂.sink_last] at this
    dsimp [C, chainTwo, off]; omega
  · rw [List.isChain_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.isChain_map]
      exact (P₁ j).chained.imp fun a b hab => Fin.ext (by
        rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_src_val, hgetL, hgetL]
        simpa [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_src_val] using congrArg Fin.val hab)
    · rw [List.isChain_map]
      exact (P₂ j).chained.imp fun a b hab => Fin.ext (by
        rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_src_val, hgetR, hgetR]
        have := congrArg Fin.val hab
        rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_src_val] at this
        dsimp; omega)
    · intro x hx y hy
      rw [List.getLast?_eq_some_getLast (by simp [(P₁ j).ne_nil]), Option.mem_some_iff] at hx
      rw [List.head?_eq_some_head (by simp [(P₂ j).ne_nil]), Option.mem_some_iff] at hy
      subst hx; subst hy
      apply Fin.ext
      rw [List.getLast_map, List.head_map, FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_src_val,
        hgetL, hgetR]
      have h1 := congrArg Fin.val (P₁ j).last_tgt
      have h2 := congrArg Fin.val (P₂ j).head_src
      rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_t_val, h₁.sink_last] at h1
      rw [FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val, h₂.source_zero] at h2
      dsimp [off]; omega
  · by_cases ha : a.val < L₁
    · let a₁ : Fin L₁ := ⟨a.val, ha⟩
      have ha_eq : a = inL a₁ := Fin.ext rfl
      rw [ha_eq, FlowDAG.toStFlow_val, hgetL]
      have hc := hcov₁ a₁
      rw [FlowDAG.toStFlow_val] at hc
      rw [hc]
      refine sum_congr rfl fun j _ => ?_
      have hmem : inL a₁ ∈ (P₁ j).arcs.map inL ++ (P₂ j).arcs.map inR ↔ a₁ ∈ (P₁ j).arcs := by
        simp only [List.mem_append, List.mem_map]
        constructor
        · rintro (⟨b, hb, hba⟩ | ⟨b, _, hba⟩)
          · have : b = a₁ := Fin.ext (by simpa [inL] using congrArg Fin.val hba); rwa [← this]
          · have h1 := congrArg Fin.val hba; dsimp [inL, inR] at h1; omega
        · intro h1; exact Or.inl ⟨a₁, h1, rfl⟩
      simp only [hmem]
    · let a₂ : Fin D₂.arcs.length :=
        ⟨a.val - L₁, by have haLt : a.val < L₁ + D₂.arcs.length := hlenC ▸ a.isLt; omega⟩
      have ha_eq : a = inR a₂ := Fin.ext (by dsimp [inR, a₂]; omega)
      rw [ha_eq, FlowDAG.toStFlow_val, hgetR]
      have hc := hcov₂ a₂
      rw [FlowDAG.toStFlow_val] at hc
      rw [hc]
      refine sum_congr rfl fun j _ => ?_
      have hmem : inR a₂ ∈ (P₁ j).arcs.map inL ++ (P₂ j).arcs.map inR ↔ a₂ ∈ (P₂ j).arcs := by
        simp only [List.mem_append, List.mem_map]
        constructor
        · rintro (⟨b, _, hba⟩ | ⟨b, hb, hba⟩)
          · have h1 := congrArg Fin.val hba; dsimp [inL, inR] at h1; omega
          · have : b = a₂ := Fin.ext (by
              have h1 := congrArg Fin.val hba; dsimp [inR] at h1; omega)
            rwa [← this]
        · intro h2; exact Or.inr ⟨a₂, h2, rfl⟩
      simp only [hmem]

private lemma chainTwo_decomp_split {D₁ D₂ : FlowDAG} (h₁ : IsNormValid D₁) (h₂ : IsNormValid D₂)
    (hflow : D₁.totalFlowNat = D₂.totalFlowNat) {k : ℕ} {P : Fin k →
      StPath ((chainTwo D₁ D₂).toStDAG (chainTwo_isNormValid h₁ h₂ hflow).valid)}
    {w : Fin k → ℕ}
    (hdec : IsFlowDecomp ((chainTwo D₁ D₂).toStDAG (chainTwo_isNormValid h₁ h₂ hflow).valid)
      ((chainTwo D₁ D₂).toStFlow (chainTwo_isNormValid h₁ h₂ hflow).valid) k P w) :
    HasPrescribedWeightFlowDecomp (D₁.toStDAG h₁.valid) (D₁.toStFlow h₁.valid) k w ∧
    HasPrescribedWeightFlowDecomp (D₂.toStDAG h₂.valid) (D₂.toStFlow h₂.valid) k w := by
  let hC := chainTwo_isNormValid h₁ h₂ hflow
  let C := chainTwo D₁ D₂
  let L₁ := D₁.arcs.length
  let off := D₁.numVerts - 1
  have hlenC : C.arcs.length = L₁ + D₂.arcs.length := by simp [C, chainTwo, L₁]
  have hgetL (a : Fin C.arcs.length) (ha : a.val < L₁) :
      C.arcs[a.val] = D₁.arcs[a.val]'ha := by
    simp [C, chainTwo, List.getElem_append_left ha]
  have hgetR (a : Fin C.arcs.length) (ha : L₁ ≤ a.val) :
      C.arcs[a.val] = (((D₂.arcs[a.val - L₁]'(by omega)).1.1 + off,
        (D₂.arcs[a.val - L₁]'(by omega)).1.2 + off), (D₂.arcs[a.val - L₁]'(by omega)).2) := by
    simp only [C, chainTwo, L₁, off]
    rw [List.getElem_append_right ha, List.getElem_map]
  have hleft_src_tgt (a : Fin C.arcs.length) (ha : a.val < L₁) :
      ((C.toStDAG hC.valid).src a).val < off ∧ ((C.toStDAG hC.valid).tgt a).val ≤ off := by
    rw [FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_tgt_val, hgetL a ha]
    have hb := h₁.arc_bounds (List.getElem_mem ha)
    exact ⟨hb.1, hb.2.2⟩
  have hright_src_tgt (a : Fin C.arcs.length) (ha : L₁ ≤ a.val) :
      off ≤ ((C.toStDAG hC.valid).src a).val ∧ off < ((C.toStDAG hC.valid).tgt a).val := by
    rw [FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_tgt_val, hgetR a ha]
    have hb := h₂.arc_bounds (List.getElem_mem (by omega : a.val - L₁ < D₂.arcs.length))
    exact ⟨Nat.le_add_left _ _, by dsimp; omega⟩
  -- For any `StPath` `p` in `C`, `p.arcs = pL ++ pR` where `pL` are left arcs and `pR` right arcs.
  have hsplit_path (p : StPath (C.toStDAG hC.valid)) :
      ∃ (p₁ : StPath (D₁.toStDAG h₁.valid)) (p₂ : StPath (D₂.toStDAG h₂.valid)),
        (∀ a : Fin L₁, a ∈ p₁.arcs ↔ (⟨a.val, by omega⟩ : Fin C.arcs.length) ∈ p.arcs) ∧
        (∀ b : Fin D₂.arcs.length,
          b ∈ p₂.arcs ↔ (⟨L₁ + b.val, by omega⟩ : Fin C.arcs.length) ∈ p.arcs) := by
    let isL (a : Fin C.arcs.length) : Bool := decide (a.val < L₁)
    let pL := p.arcs.takeWhile isL
    let pR := p.arcs.dropWhile isL
    have happ : pL ++ pR = p.arcs := List.takeWhile_append_dropWhile
    have hL_lt : ∀ a ∈ pL, a.val < L₁ := by
      have htw : ∀ (xs : List (Fin C.arcs.length)) (a : Fin C.arcs.length),
          a ∈ xs.takeWhile isL → isL a = true := by
        intro xs
        induction xs with
        | nil => intro _ h; simp at h
        | cons x rest ih =>
          intro a ha
          simp only [List.takeWhile_cons] at ha
          cases hix : isL x
          · simp [hix] at ha
          · simp only [hix] at ha
            rcases List.mem_cons.1 ha with rfl | ha'
            · exact hix
            · exact ih a ha'
      exact fun a ha => of_decide_eq_true (htw p.arcs a ha)
    have hR_ge : ∀ a ∈ pR, L₁ ≤ a.val := by
      -- Since `p.arcs` is chained, once `isL` becomes false it stays false.
      have hmono : ∀ {xs : List (Fin C.arcs.length)},
          xs.IsChain (fun a b => (C.toStDAG hC.valid).tgt a = (C.toStDAG hC.valid).src b) →
          ∀ {a : Fin C.arcs.length}, xs.head? = some a → L₁ ≤ a.val →
          ∀ b ∈ xs, L₁ ≤ b.val := by
        intro xs hch
        induction xs with
        | nil => intro _ h; simp at h
        | cons x rest ih =>
          intro a ha hxa b hb
          simp only [List.head?_cons, Option.some.injEq] at ha
          subst ha
          rcases List.mem_cons.1 hb with rfl | hb'
          · exact hxa
          · cases rest with
            | nil => simp at hb'
            | cons y rest' =>
              rw [List.isChain_cons_cons] at hch
              have hyt : off < ((C.toStDAG hC.valid).tgt x).val := (hright_src_tgt x hxa).2
              have hys : off < ((C.toStDAG hC.valid).src y).val := by
                rw [← congrArg Fin.val hch.1]; exact hyt
              have hyge : L₁ ≤ y.val := by
                by_contra hlt
                have := (hleft_src_tgt y (by omega)).1; omega
              exact ih hch.2 rfl hyge b hb'
      cases hpr : pR with
      | nil => intro a ha; simp at ha
      | cons r rs =>
        have hr_false : isL r = false := by
          have := List.head?_dropWhile_not (p := isL) (l := p.arcs)
          rw [show p.arcs.dropWhile isL = r :: rs from hpr] at this
          simpa using this
        have hr_ge : L₁ ≤ r.val := by
          simp only [isL, decide_eq_false_iff_not, not_lt] at hr_false; exact hr_false
        have hch_R : (r :: rs).IsChain
            (fun a b => (C.toStDAG hC.valid).tgt a = (C.toStDAG hC.valid).src b) := by
          have hch := p.chained
          rw [← happ, hpr, List.isChain_append] at hch
          exact hch.2.1
        exact hmono hch_R rfl hr_ge
    have hpL_ne : pL ≠ [] := by
      intro hemp
      have : pR = p.arcs := by simpa [hemp] using happ
      have hhd_mem : p.arcs.head p.ne_nil ∈ pR := by rw [this]; exact List.head_mem p.ne_nil
      have hhd_ge := hR_ge _ hhd_mem
      have hhd_src := (hright_src_tgt _ hhd_ge).1
      have h0 := congrArg Fin.val p.head_src
      rw [FlowDAG.toStDAG_s_val] at h0
      have := h₁.two_le; dsimp [C, chainTwo, off] at h0 hhd_src; omega
    have hpR_ne : pR ≠ [] := by
      intro hemp
      have : pL = p.arcs := by simpa [hemp] using happ
      have hlt_mem : p.arcs.getLast p.ne_nil ∈ pL := by rw [this]; exact List.getLast_mem p.ne_nil
      have hlt_lt := hL_lt _ hlt_mem
      have hlt_tgt := (hleft_src_tgt _ hlt_lt).2
      have ht := congrArg Fin.val p.last_tgt
      rw [FlowDAG.toStDAG_t_val] at ht
      have := h₂.two_le; dsimp [C, chainTwo, off] at ht hlt_tgt; omega
    have hch_all := p.chained
    rw [← happ, List.isChain_append] at hch_all
    have hbd_eq : ((C.toStDAG hC.valid).tgt (pL.getLast hpL_ne)).val = off ∧
        ((C.toStDAG hC.valid).src (pR.head hpR_ne)).val = off := by
      have hlink := hch_all.2.2 _ (List.getLast?_eq_some_getLast hpL_ne) _
        (List.head?_eq_some_head hpR_ne)
      have hv := congrArg Fin.val hlink
      have h1 := (hleft_src_tgt _ (hL_lt _ (List.getLast_mem hpL_ne))).2
      have h2 := (hright_src_tgt _ (hR_ge _ (List.head_mem hpR_ne))).1
      omega
    let p₁_arcs : List (Fin L₁) := pL.attach.map fun ⟨a, ha⟩ => ⟨a.val, hL_lt a ha⟩
    let p₂_arcs : List (Fin D₂.arcs.length) :=
      pR.attach.map fun ⟨a, ha⟩ => ⟨a.val - L₁, by have := hR_ge a ha; omega⟩
    have hp₁_ne : p₁_arcs ≠ [] := by simp [p₁_arcs, hpL_ne]
    have hp₂_ne : p₂_arcs ≠ [] := by simp [p₂_arcs, hpR_ne]
    let hp₁ : StPath (D₁.toStDAG h₁.valid) :=
      ⟨p₁_arcs, hp₁_ne, by
        apply Fin.ext
        have hhd_eq : pL.head hpL_ne = p.arcs.head p.ne_nil := by
          have h1 : (pL ++ pR).head (happ.symm ▸ p.ne_nil) = pL.head hpL_ne := by
            simp [List.head_append_of_ne_nil, hpL_ne]
          simpa [happ] using h1.symm
        have hhd_a : p₁_arcs.head hp₁_ne =
            ⟨(pL.head hpL_ne).val, hL_lt _ (List.head_mem hpL_ne)⟩ := by
          simp [p₁_arcs, List.head_map, List.head_attach]
        rw [hhd_a, FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val, h₁.source_zero]
        have h0 := congrArg Fin.val p.head_src
        rw [← hhd_eq, FlowDAG.toStDAG_src_val, hgetL _ (hL_lt _ (List.head_mem hpL_ne)),
          FlowDAG.toStDAG_s_val] at h0
        exact h0,
       by
        apply Fin.ext
        have hlt_a : p₁_arcs.getLast hp₁_ne =
            ⟨(pL.getLast hpL_ne).val, hL_lt _ (List.getLast_mem hpL_ne)⟩ := by
          simp [p₁_arcs, List.getLast_map, List.getLast_attach]
        rw [hlt_a, FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_t_val, h₁.sink_last]
        have hbd := hbd_eq.1
        rwa [FlowDAG.toStDAG_tgt_val, hgetL _ (hL_lt _ (List.getLast_mem hpL_ne))] at hbd,
       by
        rw [List.isChain_iff_getElem]
        intro i hi
        have hiL : i + 1 < pL.length := by simpa [p₁_arcs] using hi
        have hchL := (List.isChain_iff_getElem.1 hch_all.1) i hiL
        have hv := congrArg Fin.val hchL
        rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_src_val,
          hgetL _ (hL_lt _ (List.getElem_mem (by omega))),
          hgetL _ (hL_lt _ (List.getElem_mem hiL))] at hv
        apply Fin.ext
        simpa [p₁_arcs, FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_src_val] using hv⟩
    let hp₂ : StPath (D₂.toStDAG h₂.valid) :=
      ⟨p₂_arcs, hp₂_ne, by
        apply Fin.ext
        have hhd_a : p₂_arcs.head hp₂_ne =
            ⟨(pR.head hpR_ne).val - L₁, by have := hR_ge _ (List.head_mem hpR_ne); omega⟩ := by
          simp [p₂_arcs, List.head_map, List.head_attach]
        rw [hhd_a, FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val, h₂.source_zero]
        have hbd := hbd_eq.2
        rw [FlowDAG.toStDAG_src_val, hgetR _ (hR_ge _ (List.head_mem hpR_ne))] at hbd
        dsimp at hbd ⊢; omega,
       by
        apply Fin.ext
        have hlt_eq : pR.getLast hpR_ne = p.arcs.getLast p.ne_nil := by
          have h1 : (pL ++ pR).getLast (happ.symm ▸ p.ne_nil) = pR.getLast hpR_ne := by
            simp [List.getLast_append_of_ne_nil, hpR_ne]
          simpa [happ] using h1.symm
        have hlt_a : p₂_arcs.getLast hp₂_ne =
            ⟨(pR.getLast hpR_ne).val - L₁,
              by have := hR_ge _ (List.getLast_mem hpR_ne); omega⟩ := by
          simp [p₂_arcs, List.getLast_map, List.getLast_attach]
        rw [hlt_a, FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_t_val, h₂.sink_last]
        have ht := congrArg Fin.val p.last_tgt
        rw [← hlt_eq, FlowDAG.toStDAG_tgt_val, hgetR _ (hR_ge _ (List.getLast_mem hpR_ne)),
          FlowDAG.toStDAG_t_val] at ht
        dsimp [C, chainTwo, off] at ht ⊢; omega,
       by
        rw [List.isChain_iff_getElem]
        intro i hi
        have hiR : i + 1 < pR.length := by simpa [p₂_arcs] using hi
        have hchR := (List.isChain_iff_getElem.1 hch_all.2.1) i hiR
        have hv := congrArg Fin.val hchR
        rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_src_val,
          hgetR _ (hR_ge _ (List.getElem_mem (by omega))),
          hgetR _ (hR_ge _ (List.getElem_mem hiR))] at hv
        apply Fin.ext
        simp only [p₂_arcs, List.getElem_map, List.getElem_attach,
          FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_src_val]
        dsimp at hv; omega⟩
    refine ⟨hp₁, hp₂, fun a => ?_, fun b => ?_⟩
    · simp only [hp₁, p₁_arcs, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨x, hx, hxa⟩
        have hx' : x = ⟨a.val, by omega⟩ := Fin.ext (by simpa using congrArg Fin.val hxa)
        rw [← happ]; exact List.mem_append_left _ (hx' ▸ hx)
      · intro hmem
        rw [← happ, List.mem_append] at hmem
        rcases hmem with h1 | h2
        · exact ⟨⟨a.val, by omega⟩, h1, Fin.ext rfl⟩
        · have := hR_ge _ h2; dsimp at this; omega
    · simp only [hp₂, p₂_arcs, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨x, hx, hxb⟩
        have hge := hR_ge x hx
        have hx' : x = ⟨L₁ + b.val, by omega⟩ := Fin.ext (by
          have := congrArg Fin.val hxb; dsimp at this ⊢; omega)
        rw [← happ]; exact List.mem_append_right _ (hx' ▸ hx)
      · intro hmem
        rw [← happ, List.mem_append] at hmem
        rcases hmem with h1 | h2
        · have := hL_lt _ h1; dsimp at this; omega
        · exact ⟨⟨L₁ + b.val, by omega⟩, h2, Fin.ext (by simp)⟩
  choose P₁ P₂ hmem₁ hmem₂ using fun j => hsplit_path (P j)
  refine ⟨⟨P₁, hdec.1, fun a => ?_⟩, ⟨P₂, hdec.1, fun b => ?_⟩⟩
  · have hc := hdec.2 ⟨a.val, by have := a.isLt; rw [hlenC]; omega⟩
    rw [FlowDAG.toStFlow_val, hgetL _ a.isLt] at hc
    rw [FlowDAG.toStFlow_val, hc]
    exact sum_congr rfl fun j _ => by simp only [hmem₁ j a]
  · have hc := hdec.2 ⟨L₁ + b.val, by have := b.isLt; rw [hlenC]; omega⟩
    rw [FlowDAG.toStFlow_val, hgetR _ (Nat.le_add_right _ _)] at hc
    simp only [Nat.add_sub_cancel_left] at hc
    rw [FlowDAG.toStFlow_val, hc]
    exact sum_congr rfl fun j _ => by simp only [hmem₂ j b]

/-- The final 2-vertex `k`-parallel-arc gadget `G_{ℓ+1}` carrying weights `ws`
(`main.tex:1003-1009`). -/
@[expose] def gadgetDAG (ws : List ℕ) : FlowDAG :=
  ⟨2, 0, 1, ws.map fun w => ((0, 1), w)⟩

theorem gadgetDAG_numVerts (ws : List ℕ) : (gadgetDAG ws).numVerts = 2 := rfl

theorem gadgetDAG_isNormValid {ws : List ℕ} (hne : 0 < ws.length)
    (hpos : ∀ w ∈ ws, 0 < w) : IsNormValid (gadgetDAG ws) := by
  refine ⟨⟨by simp [gadgetDAG], by simp [gadgetDAG], by simp [gadgetDAG],
    ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro e he
    simp only [gadgetDAG, List.mem_map] at he ⊢
    obtain ⟨_, _, rfl⟩ := he; dsimp; omega
  · intro e he
    simp only [gadgetDAG, List.mem_map] at he
    obtain ⟨w, hw, rfl⟩ := he; exact hpos w hw
  · intro v hv
    cases hv with
    | single h1 =>
      obtain ⟨e, he, h1, h2⟩ := h1; simp only [gadgetDAG, List.mem_map] at he
      obtain ⟨_, _, rfl⟩ := he; dsimp at h1 h2; omega
    | tail hprev h1 =>
      obtain ⟨e, he, h1a, h2⟩ := h1; simp only [gadgetDAG, List.mem_map] at he
      obtain ⟨_, _, rfl⟩ := he; dsimp at h1a h2; subst h2
      cases hprev with
      | single h3 =>
        obtain ⟨e', he', h3a, _⟩ := h3; simp only [gadgetDAG, List.mem_map] at he'
        obtain ⟨_, _, rfl⟩ := he'; dsimp at h3a; omega
      | tail _ h3 =>
        obtain ⟨e', he', _, h3b⟩ := h3; simp only [gadgetDAG, List.mem_map] at he'
        obtain ⟨_, _, rfl⟩ := he'; dsimp at h3b; omega
  · intro v hv
    dsimp only [gadgetDAG] at hv ⊢
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil ws (List.ne_nil_of_length_pos hne)
    constructor
    · intro hall
      by_contra hv0
      have hv1 : v = 1 := by omega
      exact hall ((0, 1), w) (List.mem_map.2 ⟨w, hw, rfl⟩) hv1.symm
    · rintro rfl e he; simp only [List.mem_map] at he
      obtain ⟨_, _, rfl⟩ := he; simp
  · intro v hv
    dsimp only [gadgetDAG] at hv ⊢
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil ws (List.ne_nil_of_length_pos hne)
    constructor
    · intro hall
      by_contra hv1
      have hv0 : v = 0 := by omega
      exact hall ((0, 1), w) (List.mem_map.2 ⟨w, hw, rfl⟩) hv0.symm
    · rintro rfl e he; simp only [List.mem_map] at he
      obtain ⟨_, _, rfl⟩ := he; simp
  · intro v hv hv0 hv1
    dsimp only [gadgetDAG] at hv hv0 hv1; omega

theorem gadgetDAG_totalFlowNat {ws : List ℕ} (hne : 0 < ws.length)
    (hpos : ∀ w ∈ ws, 0 < w) : (gadgetDAG ws).totalFlowNat = ws.sum := by
  rw [← flowDAG_outSum_source_eq_totalFlowNat (gadgetDAG_isNormValid hne hpos).valid]
  simp [gadgetDAG, List.filter_map, Function.comp_def]

theorem gadgetDAG_decomp_self {ws : List ℕ} (hne : 0 < ws.length)
    (hpos : ∀ w ∈ ws, 0 < w) :
    let hG := gadgetDAG_isNormValid hne hpos
    HasPrescribedWeightFlowDecomp ((gadgetDAG ws).toStDAG hG.valid)
      ((gadgetDAG ws).toStFlow hG.valid) ws.length (fun j => ws[j.val]) := by
  intro hG
  have hlen : (gadgetDAG ws).arcs.length = ws.length := List.length_map _
  refine ⟨fun j => ⟨[Fin.cast hlen.symm j], by simp,
      Fin.ext (by rw [FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val]; simp [gadgetDAG]),
      Fin.ext (by rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_t_val]; simp [gadgetDAG]),
      by simp⟩,
    fun j => hpos _ (List.getElem_mem j.isLt), fun a => ?_⟩
  rw [FlowDAG.toStFlow_val]
  have hval : ((gadgetDAG ws).arcs[a.val]).2 = ws[(Fin.cast hlen a).val] := by
    simp only [gadgetDAG, List.getElem_map]
    rfl
  rw [hval, Finset.sum_eq_single (Fin.cast hlen a)]
  · simp
  · intro j _ hne'
    have : a ≠ Fin.cast hlen.symm j := fun h => hne' (Fin.ext (congrArg Fin.val h).symm)
    simp [this]
  · intro h; exact absurd (mem_univ _) h

/-- Any `≤ ws.length` flow decomposition of `gadgetDAG ws` has exactly `ws.length` paths whose
weight tuple is a permutation of `ws`. -/
theorem gadgetDAG_decomp_unique {ws : List ℕ} (hne : 0 < ws.length)
    (hpos : ∀ w ∈ ws, 0 < w) {k' : ℕ} (hk' : k' ≤ ws.length)
    {P : Fin k' → StPath ((gadgetDAG ws).toStDAG (gadgetDAG_isNormValid hne hpos).valid)}
    {w : Fin k' → ℕ}
    (hdec : IsFlowDecomp ((gadgetDAG ws).toStDAG (gadgetDAG_isNormValid hne hpos).valid)
      ((gadgetDAG ws).toStFlow (gadgetDAG_isNormValid hne hpos).valid) k' P w) :
    ∃ (hk_eq : k' = ws.length) (e : Fin k' ≃ Fin ws.length),
      ∀ j : Fin k', w j = ws[(e j).val] := by
  let hG := gadgetDAG_isNormValid hne hpos
  have hlen : (gadgetDAG ws).arcs.length = ws.length := List.length_map _
  -- Every `s`-`t`-path in `gadgetDAG ws` consists of a single arc `φ j`.
  have hsingle (j : Fin k') : ∃ a : Fin (gadgetDAG ws).arcs.length, (P j).arcs = [a] := by
    cases hL : (P j).arcs with
    | nil => exact absurd hL (P j).ne_nil
    | cons a rest =>
      cases rest with
      | nil => exact ⟨a, rfl⟩
      | cons b rest' =>
        have hch := (P j).chained
        rw [hL, List.isChain_cons_cons] at hch
        have h1 : (((gadgetDAG ws).toStDAG hG.valid).tgt a).val = 1 := by
          rw [FlowDAG.toStDAG_tgt_val]; simp [gadgetDAG]
        have h2 : (((gadgetDAG ws).toStDAG hG.valid).src b).val = 0 := by
          rw [FlowDAG.toStDAG_src_val]; simp [gadgetDAG]
        have := congrArg Fin.val hch.1
        omega
  choose φ hφ using hsingle
  have hsurj : Function.Surjective φ := by
    intro a
    have hcov := hdec.2 a
    have hpos_a : 0 < ((gadgetDAG ws).toStFlow hG.valid).val a :=
      ((gadgetDAG ws).toStFlow hG.valid).pos a
    by_contra hnone
    push Not at hnone
    have h0 : ∑ j : Fin k', (if a ∈ (P j).arcs then w j else 0) = 0 :=
      sum_eq_zero fun j _ => by simp [hφ j, Ne.symm (hnone j)]
    omega
  have hge : ws.length ≤ k' := by
    have := Fintype.card_le_of_surjective φ hsurj
    simpa [Fintype.card_fin, hlen] using this
  have hk_eq : k' = ws.length := le_antisymm hk' hge
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_surjective_and_card φ).2 ⟨hsurj, by simp [Fintype.card_fin, hlen, hk_eq]⟩
  let e : Fin k' ≃ Fin ws.length := (Equiv.ofBijective φ hbij).trans (finCongr hlen)
  refine ⟨hk_eq, e, fun j => ?_⟩
  have hcov := hdec.2 (φ j)
  rw [FlowDAG.toStFlow_val] at hcov
  have hsum : ∑ i : Fin k', (if φ j ∈ (P i).arcs then w i else 0) = w j := by
    rw [Finset.sum_eq_single j]
    · simp [hφ j]
    · intro i _ hij
      have hne' : φ j ≠ φ i := fun h => hij (hbij.1 h).symm
      simp [hφ i, hne']
    · intro h; exact absurd (mem_univ j) h
  rw [hsum] at hcov
  rw [← hcov]
  simp only [e, gadgetDAG, List.getElem_map, Equiv.trans_apply]
  rfl

/-! ### Chaining a list of normalized DAGs and equivalence with flat `zipIdx` form -/

/-- Recursive series composition of a list of normalized `FlowDAG`s ending in `G_tail`. -/
@[expose] def chainList (Ds : List FlowDAG) (G_tail : FlowDAG) : FlowDAG :=
  match Ds with
  | [] => G_tail
  | D :: rest => chainTwo D (chainList rest G_tail)

/-- Prefix sum of `D.numVerts - 1` for the first `i` DAGs in `Ds`. -/
@[expose] def prefixOffset (Ds : List FlowDAG) (i : ℕ) : ℕ :=
  ((Ds.take i).map fun D => D.numVerts - 1).sum

/-- Flat non-recursive form of chaining `Ds` (direct polynomial-time compilation). -/
@[expose] def chainNormDAGs (Ds : List FlowDAG) : FlowDAG :=
  let totalOff := (Ds.map fun D => D.numVerts - 1).sum
  ⟨1 + totalOff, 0, totalOff,
   (Ds.zipIdx).flatMap fun p =>
     let off := prefixOffset Ds p.2
     p.1.arcs.map fun e => ((e.1.1 + off, e.1.2 + off), e.2)⟩

theorem chainList_eq_chainNormDAGs (Ds : List FlowDAG) (G_tail : FlowDAG)
    (hDs : ∀ D ∈ Ds, 1 ≤ D.numVerts) (hG : 1 ≤ G_tail.numVerts) (hG0 : G_tail.source = 0)
    (hGt : G_tail.sink = G_tail.numVerts - 1) :
    chainList Ds G_tail = chainNormDAGs (Ds ++ [G_tail]) := by
  induction Ds with
  | nil =>
    cases G_tail with
    | mk n s t arcs =>
      dsimp at hG hG0 hGt
      subst hG0; subst hGt
      simp only [chainList, List.nil_append, chainNormDAGs, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, List.zipIdx_cons, List.zipIdx_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, prefixOffset, List.take_zero]
      congr 1
      · omega
      · rw [List.map_id']
  | cons D rest ih =>
    have hD : 1 ≤ D.numVerts := hDs D (List.mem_cons_self ..)
    have hrest : ∀ D' ∈ rest, 1 ≤ D'.numVerts := fun D' h' => hDs D' (List.mem_cons_of_mem _ h')
    rw [chainList, ih hrest]
    simp only [chainNormDAGs, chainTwo, List.cons_append, List.map_cons, List.sum_cons,
      List.zipIdx_cons, List.flatMap_cons]
    have hnv : D.numVerts + (1 + ((rest ++ [G_tail]).map fun D => D.numVerts - 1).sum) - 1 =
        1 + ((D.numVerts - 1) + ((rest ++ [G_tail]).map fun D => D.numVerts - 1).sum) := by omega
    have hsk : D.numVerts - 1 + (1 + ((rest ++ [G_tail]).map fun D => D.numVerts - 1).sum - 1) =
        D.numVerts - 1 + ((rest ++ [G_tail]).map fun D => D.numVerts - 1).sum := by omega
    have harcs0 : (D.arcs.map fun e => ((e.1.1 + prefixOffset (D :: (rest ++ [G_tail])) 0,
        e.1.2 + prefixOffset (D :: (rest ++ [G_tail])) 0), e.2)) = D.arcs := by
      simp [prefixOffset]
    have harcs_rest :
        (((rest ++ [G_tail]).zipIdx).flatMap fun p =>
            let off := prefixOffset (rest ++ [G_tail]) p.2
            p.1.arcs.map fun e => ((e.1.1 + off, e.1.2 + off), e.2)).map
          (fun e => ((e.1.1 + (D.numVerts - 1), e.1.2 + (D.numVerts - 1)), e.2)) =
        ((rest ++ [G_tail]).zipIdx 1).flatMap fun p =>
          let off := prefixOffset (D :: (rest ++ [G_tail])) p.2
          p.1.arcs.map fun e => ((e.1.1 + off, e.1.2 + off), e.2) := by
      have hzip : (rest ++ [G_tail]).zipIdx 1 =
          ((rest ++ [G_tail]).zipIdx).map fun p => (p.1, p.2 + 1) := by
        rw [List.zipIdx_eq_map_add]
        congr 1; funext p; simp [Nat.add_comm]
      rw [hzip, List.map_flatMap, List.flatMap_map]
      refine List.flatMap_congr fun p _ => ?_
      rw [List.map_map]
      refine List.map_congr_left fun e _ => ?_
      simp only [Function.comp_apply, prefixOffset, List.take_succ_cons, List.map_cons,
        List.sum_cons]
      refine Prod.ext (Prod.ext ?_ ?_) rfl <;> (dsimp only; omega)
    simp only [hnv, hsk, harcs0, harcs_rest]

theorem chainList_isNormValid {Ds : List FlowDAG} {G_tail : FlowDAG} {F : ℕ}
    (hDs : ∀ D ∈ Ds, IsNormValid D ∧ D.totalFlowNat = F)
    (hG : IsNormValid G_tail) (hGF : G_tail.totalFlowNat = F) :
    IsNormValid (chainList Ds G_tail) ∧ (chainList Ds G_tail).totalFlowNat = F := by
  induction Ds with
  | nil => exact ⟨hG, hGF⟩
  | cons D rest ih =>
    obtain ⟨hD, hDF⟩ := hDs D (List.mem_cons_self ..)
    obtain ⟨hR, hRF⟩ := ih fun D' h' => hDs D' (List.mem_cons_of_mem _ h')
    exact ⟨chainTwo_isNormValid hD hR (hDF.trans hRF.symm),
      (chainTwo_totalFlowNat hD hR (hDF.trans hRF.symm)).trans hDF⟩

theorem chainList_decomp_of {Ds : List FlowDAG} {G_tail : FlowDAG} {F k : ℕ}
    {w : Fin k → ℕ}
    (hDs : ∀ D ∈ Ds, IsNormValid D ∧ D.totalFlowNat = F)
    (hG : IsNormValid G_tail) (hGF : G_tail.totalFlowNat = F)
    (hdecDs : ∀ D (hD : D ∈ Ds),
      HasPrescribedWeightFlowDecomp (D.toStDAG (hDs D hD).1.valid)
        (D.toStFlow (hDs D hD).1.valid) k w)
    (hdecG : HasPrescribedWeightFlowDecomp (G_tail.toStDAG hG.valid)
      (G_tail.toStFlow hG.valid) k w) :
    let hC := (chainList_isNormValid hDs hG hGF).1
    HasPrescribedWeightFlowDecomp ((chainList Ds G_tail).toStDAG hC.valid)
      ((chainList Ds G_tail).toStFlow hC.valid) k w := by
  induction Ds with
  | nil => exact hdecG
  | cons D rest ih =>
    have hD := hDs D (List.mem_cons_self ..)
    have hrest : ∀ D' ∈ rest, IsNormValid D' ∧ D'.totalFlowNat = F :=
      fun D' h' => hDs D' (List.mem_cons_of_mem _ h')
    have hR := chainList_isNormValid hrest hG hGF
    exact chainTwo_decomp_of hD.1 hR.1 (hD.2.trans hR.2.symm)
      (hdecDs D (List.mem_cons_self ..))
      (ih hrest fun D' h' => hdecDs D' (List.mem_cons_of_mem _ h'))

theorem chainList_decomp_split {Ds : List FlowDAG} {G_tail : FlowDAG} {F k' : ℕ}
    (hDs : ∀ D ∈ Ds, IsNormValid D ∧ D.totalFlowNat = F)
    (hG : IsNormValid G_tail) (hGF : G_tail.totalFlowNat = F)
    {P : Fin k' → StPath ((chainList Ds G_tail).toStDAG (chainList_isNormValid hDs hG hGF).1.valid)}
    {w : Fin k' → ℕ}
    (hdec : IsFlowDecomp ((chainList Ds G_tail).toStDAG (chainList_isNormValid hDs hG hGF).1.valid)
      ((chainList Ds G_tail).toStFlow (chainList_isNormValid hDs hG hGF).1.valid) k' P w) :
    (∀ D (hD : D ∈ Ds),
      HasPrescribedWeightFlowDecomp (D.toStDAG (hDs D hD).1.valid)
        (D.toStFlow (hDs D hD).1.valid) k' w) ∧
    HasPrescribedWeightFlowDecomp (G_tail.toStDAG hG.valid) (G_tail.toStFlow hG.valid) k' w := by
  induction Ds with
  | nil => exact ⟨fun _ h => absurd h (List.not_mem_nil), ⟨P, hdec⟩⟩
  | cons D rest ih =>
    have hD := hDs D (List.mem_cons_self ..)
    have hrest : ∀ D' ∈ rest, IsNormValid D' ∧ D'.totalFlowNat = F :=
      fun D' h' => hDs D' (List.mem_cons_of_mem _ h')
    have hR := chainList_isNormValid hrest hG hGF
    obtain ⟨hdD, ⟨PR, hdecR⟩⟩ := chainTwo_decomp_split hD.1 hR.1 (hD.2.trans hR.2.symm) hdec
    obtain ⟨hdRest, hdG⟩ := ih hrest hdecR
    refine ⟨fun D' hD' => ?_, hdG⟩
    rcases List.mem_cons.1 hD' with rfl | h'
    · exact hdD
    · exact hdRest D' h'


end Papers.arxiv_1706_07851
