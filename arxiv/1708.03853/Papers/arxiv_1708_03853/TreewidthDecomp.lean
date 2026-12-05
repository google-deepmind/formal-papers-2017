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

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Papers.arxiv_1708_03853.TreewidthDecompCore

import Mathlib.Data.Finset.Card
import Papers.arxiv_1708_03853.NPCompleteness
import Papers.arxiv_1708_03853.TreewidthCentroid
import Papers.arxiv_1708_03853.TreewidthSep
import Papers.arxiv_1708_03853.VertexCoverMHVHelpers

/-!
# Soundness and Completeness of `buildTreeDecomp`

Proves that every flat decomposition returned by `buildTreeDecomp G w B` satisfies `FlatTDValid`
with bag size at most `4 * (w + 1) + 3` (`buildTreeDecomp_sound`), and that whenever
`G.induced.HasTreewidthLe w` and `2 ^ (3 * (w + 1) + 3) ≤ B`, `buildTreeDecomp G w B` succeeds
(`buildTreeDecomp_complete`).

## Main results

* `Papers.«arxiv-1708.03853».buildTreeDecomp_sound`:
  every output of `buildTreeDecomp G w B` is a valid flat rooted tree decomposition of bag size
  at most `4 * (w + 1) + 3`.
* `Papers.«arxiv-1708.03853».buildTreeDecomp_complete`:
  if `G.induced.HasTreewidthLe w` and `2 ^ (3 * (w + 1) + 3) ≤ B`, then `buildTreeDecomp G w B`
  returns `some nodes`.
-/

namespace Papers.arxiv_1708_03853

open Cslib.Complexity

public section

/-! ### 1. Mask-partition and balanced-separator completeness helpers -/

private theorem mem_of_mem_zipIdx_local {l : List ℕ} {a j : ℕ} (h : (a, j) ∈ l.zipIdx) :
    a ∈ l := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp h
  simp only [List.length_zipIdx] at hk
  rw [List.getElem_zipIdx] at hget
  exact (Prod.mk.inj hget).1 ▸ List.getElem_mem hk

private theorem nodup_maskSide {S : List ℕ} (hS : S.Nodup) (mask : ℕ) (side : Bool) :
    (maskSide S mask side).Nodup := by
  rw [maskSide_eq_map_filter]
  have hsub : (S.zipIdx.filter fun p => decide (bitAt mask p.2 = side)).Sublist S.zipIdx :=
    List.filter_sublist
  have hmap : ((S.zipIdx.filter fun p => decide (bitAt mask p.2 = side)).map Prod.fst).Sublist
      (S.zipIdx.map Prod.fst) := hsub.map Prod.fst
  have hfst : S.zipIdx.map Prod.fst = S :=
    List.ext_getElem (by simp) fun j hj _ => by simp
  rw [hfst] at hmap
  exact hS.sublist hmap

private theorem mem_maskSide_iff (S : List ℕ) (mask : ℕ) (side : Bool) (u : ℕ) :
    u ∈ maskSide S mask side ↔
      ∃ j < S.length, S.getD j 0 = u ∧ bitAt mask j = side := by
  rw [maskSide_eq_map_filter]
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, j⟩, ⟨hzip, hbit⟩, rfl⟩
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hzip
    simp only [List.length_zipIdx] at hk
    rw [List.getElem_zipIdx] at hget
    obtain ⟨h1, h2⟩ := Prod.mk.inj hget
    have hj : j = k := by omega
    subst hj
    exact ⟨j, hk, by rw [list_getD_eq_getElem _ _ _ hk, h1], hbit⟩
  · rintro ⟨j, hj, hget, hbit⟩
    refine ⟨(u, j), ⟨?_, hbit⟩, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨j, by simpa using hj, ?_⟩
    rw [List.getElem_zipIdx]
    rw [list_getD_eq_getElem _ _ _ hj] at hget
    exact Prod.ext hget (by omega)

private theorem maskSide_len_add (S : List ℕ) (mask : ℕ) :
    (maskSide S mask true).length + (maskSide S mask false).length = S.length := by
  simp only [maskSide_eq_map_filter, List.length_map]
  have hpart : ∀ L : List (ℕ × ℕ), ∀ Q : ℕ × ℕ → Bool,
      (L.filter fun x => decide (Q x = true)).length +
        (L.filter fun x => decide (Q x = false)).length = L.length := by
    intro L Q
    induction L with
    | nil => simp
    | cons a as ih =>
      cases hQ : Q a <;>
        simp only [List.filter_cons, hQ, decide_true, decide_false,
          Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  simpa only [List.length_zipIdx] using hpart S.zipIdx (fun p => bitAt mask p.2)

private theorem findBalancedSep_complete {G : Graph} {w B : ℕ} {S W : List ℕ}
    (htw : G.induced.HasTreewidthLe w) (hB : 2 ^ (3 * (w + 1) + 3) ≤ B)
    (hS_nd : S.Nodup) (hS_len : S.length = 3 * (w + 1) + 3) (hW_nd : W.Nodup)
    (hdisj : ∀ s ∈ S, s ∉ W) (hSV : ∀ v ∈ S, v ∈ G.vertices) (hWV : ∀ v ∈ W, v ∈ G.vertices) :
    (findBalancedSep G S W (w + 1) B).isSome = true := by
  have hSU : ∀ v ∈ S, v ∈ S ++ W := fun v hv => List.mem_append.mpr (Or.inl hv)
  have hUV : ∀ v ∈ S ++ W, v ∈ G.vertices := fun v hv =>
    (List.mem_append.mp hv).elim (hSV v) (hWV v)
  obtain ⟨A, B₀, hA_nd, _, hAB_cov, hAB_disj, hAlo, hAhi, Z₀, hZ₀_len, hZ₀_sep⟩ :=
    exists_balanced_sep_of_hasTreewidthLe htw hS_nd hS_len hSU hUV
  obtain ⟨mask, hmask_lt, hmask_bit⟩ := exists_mask_for_pred S.length fun j => S.getD j 0 ∈ A
  have hmask_B : mask < B := lt_of_lt_of_le (hS_len ▸ hmask_lt) hB
  have hA_eq : ∀ u, u ∈ maskSide S mask true ↔ u ∈ A := by
    intro u
    rw [mem_maskSide_iff S]
    constructor
    · rintro ⟨j, hj, hget, hbit⟩
      exact hget ▸ (hmask_bit j hj).mp hbit
    · intro huA
      have huS : u ∈ S := (hAB_cov u).mpr (Or.inl huA)
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp huS
      have hget' : S.getD j 0 = u := by rw [list_getD_eq_getElem _ _ _ hj, hget]
      exact ⟨j, hj, hget', (hmask_bit j hj).mpr (hget'.symm ▸ huA)⟩
  have hB_eq : ∀ u, u ∈ maskSide S mask false ↔ u ∈ B₀ := by
    intro u
    rw [mem_maskSide_iff S]
    constructor
    · rintro ⟨j, hj, hget, hbit⟩
      have huS : u ∈ S := by
        rw [list_getD_eq_getElem _ _ _ hj] at hget
        exact hget ▸ List.getElem_mem hj
      have hnotA : u ∉ A := fun huA => by
        have ht := (hmask_bit j hj).mpr (hget.symm ▸ huA)
        rw [hbit] at ht; cases ht
      exact ((hAB_cov u).mp huS).resolve_left hnotA
    · intro huB
      have huS : u ∈ S := (hAB_cov u).mpr (Or.inr huB)
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp huS
      have hget' : S.getD j 0 = u := by rw [list_getD_eq_getElem _ _ _ hj, hget]
      refine ⟨j, hj, hget', ?_⟩
      cases hb : bitAt mask j with
      | false => rfl
      | true =>
        have huA : u ∈ A := hget' ▸ (hmask_bit j hj).mp hb
        exact absurd huB (hAB_disj u huA)
  have hAlen_eq : (maskSide S mask true).length = A.length := by
    rw [← List.toFinset_card_of_nodup (nodup_maskSide hS_nd mask true),
      ← List.toFinset_card_of_nodup hA_nd]
    congr 1; ext u; simp only [List.mem_toFinset, hA_eq]
  have hSW_nd : (S ++ W).Nodup :=
    List.nodup_append.mpr ⟨hS_nd, hW_nd, fun s hs w hw heq => hdisj s hs (heq ▸ hw)⟩
  have hZ₀_sep' : IsVertexSep G (S ++ W) (maskSide S mask true) (maskSide S mask false) Z₀ :=
    ⟨hZ₀_sep.1, fun u v hu hv p hpU =>
      hZ₀_sep.2 u v ((hA_eq u).mp hu) ((hB_eq v).mp hv) p hpU⟩
  have hsep_ok :
      (findVertexSep G (S ++ W) (maskSide S mask true) (maskSide S mask false) (w + 1)).isSome =
        true := findVertexSep_complete hSW_nd hZ₀_sep' hZ₀_len
  rw [findBalancedSep_eq_match]
  set pred : ℕ → Bool := fun m =>
    decide (w + 1 + 1 ≤ (maskSide S m true).length) &&
      decide ((maskSide S m true).length ≤ 2 * (w + 1) + 2) &&
      (findVertexSep G (S ++ W) (maskSide S m true) (maskSide S m false) (w + 1)).isSome
  have hpred_mask : pred mask = true := by
    simp only [pred, Bool.and_eq_true, decide_eq_true_eq, hAlen_eq]
    exact ⟨⟨by omega, by omega⟩, hsep_ok⟩
  cases hfind : (List.range B).find? pred with
  | none =>
    have hnone := List.find?_eq_none.mp hfind mask (List.mem_range.mpr hmask_B)
    exact absurd hpred_mask hnone
  | some m =>
    have hm := List.find?_some hfind
    simp only [pred, Bool.and_eq_true] at hm
    exact hm.2

/-! ### 2. Full history invariant for soundness and completeness -/

private def itemPot (w : ℕ) (sw : TDWork) : ℕ :=
  3 * sw.2.length + if sw.1.length = 3 * (w + 1) + 3 then 1 else 0

private def workV (sw : TDWork) : Finset ℕ :=
  (sw.1 ++ sw.2).toFinset

private theorem tdStep_full_inv (G : Graph) (w B : ℕ) :
    ∀ i : ℕ,
      let V0 := G.distinctVertices
      let st := (tdStep G w B)^[i] (([([], V0)], []), false)
      (G.induced.HasTreewidthLe w → 2 ^ (3 * (w + 1) + 3) ≤ B → st.2 = false) ∧
      (st.1.1 = [] ∨ st.2 = true ∨ (st.1.1.map (itemPot w)).sum + i ≤ 3 * V0.length + 1) ∧
      (∀ sw ∈ st.1.1, i = 0 ∨ 1 ≤ sw.2.length) ∧
      (st.2 = false → ∃ hist : List TDWork,
        hist.length = st.1.2.length + st.1.1.length ∧
        0 < hist.length ∧
        hist.getD 0 ([], []) = ([], V0) ∧
        (∀ p < st.1.1.length, hist.getD (st.1.2.length + p) ([], []) = st.1.1.getD p ([], [])) ∧
        (∀ j < hist.length,
          let sw := hist.getD j ([], [])
          sw.1.Nodup ∧ sw.1.length ≤ 3 * (w + 1) + 3 ∧ sw.2.Nodup ∧
          (∀ s ∈ sw.1, s ∉ sw.2) ∧
          (∀ v ∈ sw.1, v ∈ G.vertices) ∧ (∀ v ∈ sw.2, v ∈ G.vertices) ∧
          (∀ x ∈ sw.2, ∀ u ∈ G.vertices, G.toSimpleGraph.Adj x u → u ∈ sw.1 ∨ u ∈ sw.2)) ∧
        (∀ j < st.1.2.length,
          let sw := hist.getD j ([], [])
          let nd := st.1.2.getD j ([], [])
          let bag := nd.1
          let ch := nd.2
          (∀ s ∈ sw.1, s ∈ bag) ∧
          bag.Nodup ∧ bag.length ≤ 4 * (w + 1) + 3 ∧
          (∀ v ∈ bag, v ∈ G.vertices) ∧
          bag.toFinset ⊆ workV sw ∧
          ch.Nodup ∧
          (∀ c ∈ ch, j < c ∧ c < hist.length) ∧
          (∀ c ∈ ch, (hist.getD c ([], [])).1.toFinset ⊆ bag.toFinset ∧
            Disjoint (hist.getD c ([], [])).2.toFinset bag.toFinset) ∧
          (∀ c₁ ∈ ch, ∀ c₂ ∈ ch, c₁ ≠ c₂ →
            Disjoint (workV (hist.getD c₁ ([], [])) \ bag.toFinset)
              (workV (hist.getD c₂ ([], [])) \ bag.toFinset)) ∧
          (workV sw \ bag.toFinset =
            ch.toFinset.biUnion fun c => workV (hist.getD c ([], [])) \ bag.toFinset) ∧
          (∀ c ∈ ch, ∀ x ∈ workV (hist.getD c ([], [])) \ bag.toFinset, ∀ u ∈ G.vertices,
            G.toSimpleGraph.Adj x u → u ∈ workV (hist.getD c ([], []))))) := by
  intro i
  induction i with
  | zero =>
    dsimp only
    simp only [Function.iterate_zero, id_eq]
    refine ⟨fun _ _ => trivial, Or.inr (Or.inr ?_), fun _ _ => Or.inl trivial, fun _ =>
      ⟨[([], G.distinctVertices)], by simp, by simp, rfl, ?_, ?_, ?_⟩⟩
    · simp [itemPot]
    · intro p hp
      have hp0 : p = 0 := by simp only [List.length_singleton] at hp; omega
      subst hp0; rfl
    · intro j hj
      have hj0 : j = 0 := by simp only [List.length_singleton] at hj; omega
      subst hj0
      refine ⟨List.nodup_nil, Nat.zero_le _, G.nodup_distinctVertices,
        fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
        fun v hv => G.mem_distinctVertices.mp hv,
        fun _ _ u hu _ => Or.inr (G.mem_distinctVertices.mpr hu)⟩
    · intro j hj; simp at hj
  | succ i ihi =>
    dsimp only at ihi ⊢
    rw [Function.iterate_succ_apply']
    set st := (tdStep G w B)^[i] (([([], G.distinctVertices)], []), false)
    obtain ⟨hnofail, hpot, hpos, hhist_imp⟩ := ihi
    have hget_append_left : ∀ {α : Type} (l₁ l₂ : List α) (d : α) (j : ℕ),
        j < l₁.length → (l₁ ++ l₂).getD j d = l₁.getD j d := by
      intro α l₁ l₂ d j hj
      rw [list_getD_eq_getElem _ _ _ (by simp only [List.length_append]; omega),
        list_getD_eq_getElem _ _ _ hj, List.getElem_append_left hj]
    have hget_append_right : ∀ {α : Type} (l₁ l₂ : List α) (d : α) (j : ℕ),
        j < l₂.length → (l₁ ++ l₂).getD (l₁.length + j) d = l₂.getD j d := by
      intro α l₁ l₂ d j hj
      rw [list_getD_eq_getElem _ _ _ (by simp only [List.length_append]; omega),
        list_getD_eq_getElem _ _ _ hj, List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
    rw [tdStep_eq_ite]
    cases hfail : st.2 with
    | true =>
      simp only [↓reduceIte]
      have hi_ne : i ≠ 0 := fun h0 => by subst h0; cases hfail
      refine ⟨fun htw hB => hnofail htw hB,
        Or.inr (Or.inl hfail), fun sw hsw => (hpos sw hsw).elim (fun h0 => absurd h0 hi_ne) Or.inr,
        fun hf => by rw [hfail] at hf; cases hf⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hist, hhist_len, hhist_pos, hhist0, hhist_wk, hhist_all, hnodes_all⟩ :=
        hhist_imp hfail
      cases hwk : st.1.1 with
      | nil =>
        dsimp only
        rw [hwk] at hhist_len hhist_wk ⊢
        refine ⟨fun _ _ => hfail, Or.inl rfl, fun _ h => absurd h List.not_mem_nil, fun _ =>
          ⟨hist, hhist_len, hhist_pos, hhist0, hhist_wk, hhist_all, hnodes_all⟩⟩
      | cons sw rest =>
        rcases sw with ⟨S, W⟩
        dsimp only
        have hlen_wk : st.1.1.length = rest.length + 1 := by rw [hwk, List.length_cons]
        have hm_lt : st.1.2.length < hist.length := by omega
        have hhist_m : hist.getD st.1.2.length ([], []) = (S, W) := by
          have := hhist_wk 0 (by omega)
          rw [add_zero, hwk] at this
          exact this
        have hsw_inv := hhist_all st.1.2.length hm_lt
        rw [hhist_m] at hsw_inv
        dsimp only at hsw_inv
        obtain ⟨hS_nd, hS_le, hW_nd, hSW_disj, hS_V, hW_V, hW_sep⟩ := hsw_inv
        have hrest_pos : ∀ x ∈ rest, 1 ≤ x.2.length := by
          intro x hx
          rcases hpos x (hwk ▸ List.mem_cons_of_mem _ hx) with rfl | h1
          · change [([], G.distinctVertices)] = (S, W) :: rest at hwk
            have hr : rest = [] := (List.cons.inj hwk.symm).2
            rw [hr] at hx; cases hx
          · exact h1
        have hpot_cur : (st.1.1.map (itemPot w)).sum + i ≤ 3 * G.distinctVertices.length + 1 := by
          rcases hpot with hnil | hf | hle
          · rw [hwk] at hnil; cases hnil
          · rw [hfail] at hf; cases hf
          · exact hle
        rw [hwk, List.map_cons, List.sum_cons] at hpot_cur
        -- Helper to lift `hnodes_all` across `nodes ++ [newNode]` and `hist ++ newWork`.
        have hlift_old : ∀ (newNode : TDNode) (newWork : List TDWork),
            ∀ j < st.1.2.length,
              let hist' := hist ++ newWork
              let nodes' := st.1.2 ++ [newNode]
              let sw := hist'.getD j ([], [])
              let nd := nodes'.getD j ([], [])
              let bag := nd.1
              let ch := nd.2
              (∀ s ∈ sw.1, s ∈ bag) ∧
              bag.Nodup ∧ bag.length ≤ 4 * (w + 1) + 3 ∧
              (∀ v ∈ bag, v ∈ G.vertices) ∧
              bag.toFinset ⊆ workV sw ∧
              ch.Nodup ∧
              (∀ c ∈ ch, j < c ∧ c < hist'.length) ∧
              (∀ c ∈ ch, (hist'.getD c ([], [])).1.toFinset ⊆ bag.toFinset ∧
                Disjoint (hist'.getD c ([], [])).2.toFinset bag.toFinset) ∧
              (∀ c₁ ∈ ch, ∀ c₂ ∈ ch, c₁ ≠ c₂ →
                Disjoint (workV (hist'.getD c₁ ([], [])) \ bag.toFinset)
                  (workV (hist'.getD c₂ ([], [])) \ bag.toFinset)) ∧
              (workV sw \ bag.toFinset =
                ch.toFinset.biUnion fun c => workV (hist'.getD c ([], [])) \ bag.toFinset) ∧
              (∀ c ∈ ch, ∀ x ∈ workV (hist'.getD c ([], [])) \ bag.toFinset, ∀ u ∈ G.vertices,
                G.toSimpleGraph.Adj x u → u ∈ workV (hist'.getD c ([], []))) := by
          intro newNode newWork j hj
          have hjh : j < hist.length := lt_trans hj hm_lt
          have h1 := hnodes_all j hj
          have hgj : (hist ++ newWork).getD j ([], []) = hist.getD j ([], []) :=
            hget_append_left hist newWork _ j hjh
          have hnj : (st.1.2 ++ [newNode]).getD j ([], []) = st.1.2.getD j ([], []) :=
            hget_append_left st.1.2 [newNode] _ j hj
          have hgc : ∀ c ∈ (st.1.2.getD j ([], [])).2,
              (hist ++ newWork).getD c ([], []) = hist.getD c ([], []) := fun c hc =>
            hget_append_left hist newWork _ c (h1.2.2.2.2.2.2.1 c hc).2
          dsimp only
          rw [hgj, hnj]
          refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
            fun c hc => ⟨(h1.2.2.2.2.2.2.1 c hc).1,
              by simp only [List.length_append]; have := (h1.2.2.2.2.2.2.1 c hc).2; omega⟩,
            fun c hc => by rw [hgc c hc]; exact h1.2.2.2.2.2.2.2.1 c hc,
            fun c₁ hc₁ c₂ hc₂ hne => by
              rw [hgc c₁ hc₁, hgc c₂ hc₂]; exact h1.2.2.2.2.2.2.2.2.1 c₁ hc₁ c₂ hc₂ hne,
            ?_,
            fun c hc => by rw [hgc c hc]; exact h1.2.2.2.2.2.2.2.2.2.2 c hc⟩
          rw [h1.2.2.2.2.2.2.2.2.2.1]
          refine Finset.biUnion_congr rfl fun c hc => ?_
          rw [hgc c (List.mem_toFinset.mp hc)]
        by_cases h1 : W.length ≤ w + 1
        · -- Case 1: leaf `(S ++ W, [])`
          simp only [h1, ↓reduceIte]
          have hpot' : rest = [] ∨ false = true ∨
              (rest.map (itemPot w)).sum + (i + 1) ≤ 3 * G.distinctVertices.length + 1 := by
            by_cases hr : rest = []
            · exact Or.inl hr
            · right; right
              have hWpos : 1 ≤ W.length := by
                rcases hpos (S, W) (hwk ▸ List.mem_cons_self) with rfl | hge
                · change [([], G.distinctVertices)] = (S, W) :: rest at hwk
                  exact absurd (List.cons.inj hwk.symm).2 hr
                · exact hge
              have : 3 ≤ itemPot w (S, W) := by unfold itemPot; dsimp only; omega
              omega
          refine ⟨fun _ _ => trivial, hpot', fun x hx => Or.inr (hrest_pos x hx), fun _ =>
            ⟨hist, by simp only [List.length_append, List.length_singleton]; omega,
            hhist_pos, hhist0, ?_, hhist_all, ?_⟩⟩
          · intro p hp
            have hstep := hhist_wk (p + 1) (by omega)
            rw [hwk] at hstep
            have heq_idx : (st.1.2 ++ [(S ++ W, [])]).length + p = st.1.2.length + (p + 1) := by
              simp only [List.length_append, List.length_singleton]; omega
            rw [heq_idx, hstep]
            rfl
          · intro j hj
            simp only [List.length_append, List.length_singleton] at hj
            by_cases hjlt : j < st.1.2.length
            · simpa only [List.append_nil] using hlift_old (S ++ W, []) [] j hjlt
            · have hjeq : j = st.1.2.length := by omega
              subst hjeq
              have hnj : (st.1.2 ++ [(S ++ W, [])]).getD st.1.2.length ([], []) = (S ++ W, []) := by
                have := hget_append_right st.1.2 [(S ++ W, [])] ([], []) 0 (by simp)
                simp only [add_zero] at this
                exact this
              rw [hhist_m, hnj]
              dsimp only
              have hSW_nd : (S ++ W).Nodup :=
                List.nodup_append.mpr ⟨hS_nd, hW_nd, fun s hs x hx heq => hSW_disj s hs (heq ▸ hx)⟩
              refine ⟨fun s hs => List.mem_append.mpr (Or.inl hs), hSW_nd,
                by simp only [List.length_append]; omega,
                fun v hv => (List.mem_append.mp hv).elim (hS_V v) (hW_V v),
                Finset.Subset.refl _, List.nodup_nil,
                fun _ h => absurd h List.not_mem_nil,
                fun _ h => absurd h List.not_mem_nil,
                fun _ h => absurd h List.not_mem_nil,
                by simp [workV],
                fun _ h => absurd h List.not_mem_nil⟩
        · simp only [h1, ↓reduceIte]
          by_cases h2 : S.length < 3 * (w + 1) + 3
          · -- Case 2: pull vertex `v` from `W = v :: W'` into `S`
            simp only [h2, ↓reduceIte]
            cases hWeq : W with
            | nil => rw [hWeq] at h1; simp at h1
            | cons v W' =>
              dsimp only
              rw [hWeq] at hW_nd hSW_disj hW_V hW_sep h1 hpot_cur hhist_m
              have hW'_pos : 1 ≤ W'.length := by simp only [List.length_cons] at h1; omega
              have hv_notS : v ∉ S := fun hvS => hSW_disj v hvS List.mem_cons_self
              obtain ⟨hv_notW', hW'_nd⟩ := List.nodup_cons.mp hW_nd
              have hpot' : (rest ++ [(v :: S, W')]) = [] ∨ false = true ∨
                  ((rest ++ [(v :: S, W')]).map (itemPot w)).sum + (i + 1) ≤
                    3 * G.distinctVertices.length + 1 := by
                right; right
                rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
                have hpot_old : itemPot w (S, v :: W') = 3 * (W'.length + 1) := by
                  unfold itemPot; dsimp only; simp only [List.length_cons]
                  have : S.length ≠ 3 * (w + 1) + 3 := by omega
                  simp [this]
                have hpot_new : itemPot w (v :: S, W') ≤ 3 * W'.length + 1 := by
                  unfold itemPot; dsimp only; split_ifs <;> omega
                omega
              let nextId := st.1.2.length + 1 + rest.length
              have hnextId : nextId = hist.length := by omega
              refine ⟨fun _ _ => rfl, hpot', ?_, fun _ =>
                ⟨hist ++ [(v :: S, W')],
                by simp only [List.length_append, List.length_singleton]; omega,
                by simp only [List.length_append, List.length_singleton]; omega,
                by rw [hget_append_left hist _ _ 0 hhist_pos, hhist0], ?_, ?_, ?_⟩⟩
              · intro x hx
                rcases List.mem_append.mp hx with hr | hnew
                · exact Or.inr (hrest_pos x hr)
                · simp only [List.mem_singleton] at hnew; subst hnew; exact Or.inr hW'_pos
              · intro p hp
                simp only [List.length_append, List.length_singleton] at hp ⊢
                by_cases hpr : p < rest.length
                · have hstep := hhist_wk (p + 1) (by omega)
                  rw [hwk] at hstep
                  rw [hget_append_left hist _ _ _ (by omega),
                    show st.1.2.length + 1 + p = st.1.2.length + (p + 1) by omega, hstep,
                    hget_append_left rest _ _ p hpr]
                  rfl
                · have hpeq : p = rest.length := by omega
                  subst hpeq
                  have heq1 : st.1.2.length + 1 + rest.length = hist.length + 0 := by omega
                  rw [heq1, hget_append_right hist [(v :: S, W')] _ 0 (by simp)]
                  have h2' := hget_append_right rest [(v :: S, W')] ([], []) 0 (by simp)
                  simp only [add_zero] at h2'
                  exact h2'.symm
              · intro j hj
                simp only [List.length_append, List.length_singleton] at hj
                by_cases hjlt : j < hist.length
                · rw [hget_append_left hist _ _ j hjlt]; exact hhist_all j hjlt
                · have hjeq : j = hist.length := by omega
                  subst hjeq
                  have hget' :
                      (hist ++ [(v :: S, W')]).getD hist.length ([], []) = (v :: S, W') := by
                    have := hget_append_right hist [(v :: S, W')] ([], []) 0 (by simp)
                    simp only [add_zero] at this
                    exact this
                  rw [hget']
                  dsimp only
                  refine ⟨List.nodup_cons.mpr ⟨hv_notS, hS_nd⟩,
                    by simp only [List.length_cons]; omega, hW'_nd, ?_,
                    fun u hu => (List.mem_cons.mp hu).elim
                      (fun h => h ▸ hW_V v List.mem_cons_self) (hS_V u),
                    fun u hu => hW_V u (List.mem_cons_of_mem _ hu), ?_⟩
                  · intro s hs hsW'
                    rcases List.mem_cons.mp hs with rfl | hsS
                    · exact hv_notW' hsW'
                    · exact hSW_disj s hsS (List.mem_cons_of_mem _ hsW')
                  · intro x hx u hu hadj
                    rcases hW_sep x (List.mem_cons_of_mem _ hx) u hu hadj with huS | huW
                    · exact Or.inl (List.mem_cons_of_mem _ huS)
                    · rcases List.mem_cons.mp huW with rfl | huW'
                      · exact Or.inl List.mem_cons_self
                      · exact Or.inr huW'
              · intro j hj
                simp only [List.length_append, List.length_singleton] at hj
                by_cases hjlt : j < st.1.2.length
                · exact hlift_old (v :: S, [nextId]) [(v :: S, W')] j hjlt
                · have hjeq : j = st.1.2.length := by omega
                  subst hjeq
                  have hgj : (hist ++ [(v :: S, W')]).getD st.1.2.length ([], []) =
                      (S, v :: W') := by
                    rw [hget_append_left hist _ _ _ hm_lt, hhist_m]
                  have hnj : (st.1.2 ++ [(v :: S, [nextId])]).getD st.1.2.length ([], []) =
                      (v :: S, [nextId]) := by
                    have := hget_append_right st.1.2 [(v :: S, [nextId])] ([], []) 0 (by simp)
                    simp only [add_zero] at this
                    exact this
                  have hgc : (hist ++ [(v :: S, W')]).getD nextId ([], []) = (v :: S, W') := by
                    rw [hnextId]
                    have := hget_append_right hist [(v :: S, W')] ([], []) 0 (by simp)
                    simp only [add_zero] at this
                    exact this
                  have hVeq : workV (v :: S, W') = workV (S, v :: W') := by
                    ext u
                    simp only [workV, List.mem_toFinset, List.mem_append, List.mem_cons]
                    constructor
                    · rintro ((rfl | huS) | huW')
                      · exact Or.inr (Or.inl rfl)
                      · exact Or.inl huS
                      · exact Or.inr (Or.inr huW')
                    · rintro (huS | rfl | huW')
                      · exact Or.inl (Or.inr huS)
                      · exact Or.inl (Or.inl rfl)
                      · exact Or.inr huW'
                  rw [hgj, hnj]
                  dsimp only
                  refine ⟨fun s hs => List.mem_cons_of_mem _ hs,
                    List.nodup_cons.mpr ⟨hv_notS, hS_nd⟩,
                    by simp only [List.length_cons]; omega,
                    fun u hu => (List.mem_cons.mp hu).elim
                      (fun h => h ▸ hW_V v List.mem_cons_self) (hS_V u),
                    fun u hu => by
                      simp only [List.mem_toFinset, List.mem_cons] at hu
                      simp only [workV, List.mem_toFinset, List.mem_append, List.mem_cons]
                      rcases hu with rfl | huS
                      · exact Or.inr (Or.inl rfl)
                      · exact Or.inl huS,
                    List.nodup_singleton _,
                    fun c hc => by
                      simp only [List.mem_singleton] at hc; subst hc
                      simp only [List.length_append, List.length_singleton]; omega,
                    fun c hc => by
                      simp only [List.mem_singleton] at hc; subst hc
                      rw [hgc]
                      refine ⟨Finset.Subset.refl _, Finset.disjoint_left.mpr fun u hu1 hu2 => ?_⟩
                      rw [List.mem_toFinset] at hu1 hu2
                      rcases List.mem_cons.mp hu2 with rfl | huS
                      · exact hv_notW' hu1
                      · exact hSW_disj u huS (List.mem_cons_of_mem _ hu1),
                    fun c₁ hc₁ c₂ hc₂ hne => by
                      simp only [List.mem_singleton] at hc₁ hc₂
                      exact absurd (hc₁.trans hc₂.symm) hne,
                    by simp only [List.toFinset_cons, List.toFinset_nil, Finset.biUnion_insert,
                      Finset.biUnion_empty, Finset.union_empty, hgc, hVeq],
                    fun c hc x hx u hu hadj => by
                      simp only [List.mem_singleton] at hc; subst hc
                      rw [hgc] at hx ⊢
                      obtain ⟨hxV, hxnot⟩ := Finset.mem_sdiff.mp hx
                      have hxW' : x ∈ W' := by
                        simp only [workV, List.mem_toFinset, List.mem_append] at hxV
                        exact hxV.resolve_left (fun hxB => hxnot (List.mem_toFinset.mpr hxB))
                      rcases hW_sep x (List.mem_cons_of_mem _ hxW') u hu hadj with huS | huW
                      · simp only [workV, List.mem_toFinset, List.mem_append, List.mem_cons]
                        exact Or.inl (Or.inr huS)
                      · simp only [workV, List.mem_toFinset, List.mem_append, List.mem_cons]
                        rcases List.mem_cons.mp huW with rfl | huW'
                        · exact Or.inl (Or.inl rfl)
                        · exact Or.inr huW'⟩
          · -- Case 3: `S.length = 3 * (w + 1) + 3` and `W.length > w + 1`
            simp only [h2, ↓reduceIte]
            have hS_eq : S.length = 3 * (w + 1) + 3 := by omega
            cases hbal : findBalancedSep G S W (w + 1) B with
            | none =>
              dsimp only
              refine ⟨fun htw hB => (by
                have hsome := findBalancedSep_complete htw hB hS_nd hS_eq hW_nd hSW_disj hS_V hW_V
                rw [hbal] at hsome; cases hsome),
                Or.inr (Or.inl rfl), fun x hx => Or.inr (hrest_pos x hx), fun hf => by cases hf⟩
            | some Z =>
              dsimp only
              rw [findBalancedSep_eq_match] at hbal
              cases hgm : (List.range B).find? (fun mask =>
                  decide (w + 1 + 1 ≤ (maskSide S mask true).length) &&
                  decide ((maskSide S mask true).length ≤ 2 * (w + 1) + 2) &&
                  (findVertexSep G (S ++ W) (maskSide S mask true)
                    (maskSide S mask false) (w + 1)).isSome) with
              | none => rw [hgm] at hbal; cases hbal
              | some mask =>
                rw [hgm] at hbal
                have hpred := List.find?_some hgm
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
                obtain ⟨⟨hAlo, hAhi⟩, _⟩ := hpred
                let A := maskSide S mask true
                let Bset := maskSide S mask false
                have hAlo' : w + 1 + 1 ≤ A.length := hAlo
                have hAhi' : A.length ≤ 2 * (w + 1) + 2 := hAhi
                have hAB_len : A.length + Bset.length = S.length := maskSide_len_add S mask
                have hBhi : Bset.length ≤ 2 * (w + 1) + 2 := by omega
                obtain ⟨hZ_nd, hZ_len, hZ_sep⟩ := findVertexSep_sound hbal
                let W' := W.filter fun u => !(Z.any fun z => decide (z = u))
                let comps := connComps G W'
                let bag := S ++ (Z.filter fun z => !(S.any fun s => decide (s = z)))
                let nextId := st.1.2.length + 1 + rest.length
                have hnextId : nextId = hist.length := by omega
                let children := (List.range comps.length).map (nextId + ·)
                let newWork := comps.map fun C =>
                  (bag.filter fun u => C.any fun c => G.adjBool u c, C)
                have hW'_nd : W'.Nodup := hW_nd.filter _
                obtain ⟨hC_all, hC_cov, hC_disj, hC_sum, hC_len⟩ := connComps_spec G W' hW'_nd
                have hW'_le : W'.length ≤ W.length := List.length_filter_le _ _
                have hW'_iff : ∀ u, u ∈ W' ↔ u ∈ W ∧ u ∉ Z := by
                  intro u
                  simp only [W', List.mem_filter, Bool.not_eq_true', List.any_eq_false,
                    decide_eq_true_eq]
                  exact ⟨fun ⟨h1', h2'⟩ => ⟨h1', fun huZ => h2' u huZ rfl⟩,
                    fun ⟨h1', h2'⟩ => ⟨h1', fun z hz hzu => h2' (hzu ▸ hz)⟩⟩
                have hbag_iff : ∀ u, u ∈ bag ↔ u ∈ S ∨ u ∈ Z := by
                  intro u
                  simp only [bag, List.mem_append, List.mem_filter, Bool.not_eq_true',
                    List.any_eq_false, decide_eq_true_eq]
                  constructor
                  · rintro (hS | ⟨hZ, _⟩)
                    · exact Or.inl hS
                    · exact Or.inr hZ
                  · rintro (hS | hZ)
                    · exact Or.inl hS
                    · by_cases h : u ∈ S
                      · exact Or.inl h
                      · exact Or.inr ⟨hZ, fun s hs hsu => h (hsu ▸ hs)⟩
                have hbag_nd : bag.Nodup := by
                  rw [List.nodup_append]
                  refine ⟨hS_nd, hZ_nd.filter _, fun s hs z hz heq => ?_⟩
                  subst heq
                  have hns := (List.mem_filter.mp hz).2
                  simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hns
                  exact hns s hs rfl
                have hbag_V : ∀ v ∈ bag, v ∈ G.vertices := fun v hv => by
                  rcases (hbag_iff v).mp hv with hvS | hvZ
                  · exact hS_V v hvS
                  · exact (List.mem_append.mp (hZ_sep.1 v hvZ)).elim (hS_V v) (hW_V v)
                have hbag_le : bag.length ≤ 4 * (w + 1) + 3 := by
                  have h1' : (Z.filter fun z => !(S.any fun s => decide (s = z))).length ≤
                      Z.length := List.length_filter_le _ _
                  simp only [bag, List.length_append]; omega
                have hS_cov : ∀ u ∈ S, u ∈ A ∨ u ∈ Bset := by
                  intro u hu
                  obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.mp hu
                  have hget' : S.getD j 0 = u := by rw [list_getD_eq_getElem _ _ _ hj, hju]
                  cases hb : bitAt mask j with
                  | true => exact Or.inl ((mem_maskSide_iff S mask true u).mpr ⟨j, hj, hget', hb⟩)
                  | false => exact Or.inr ((mem_maskSide_iff S mask false u).mpr ⟨j, hj, hget', hb⟩)
                -- Key bound: every child separator `SC` has `SC.length < 3 * (w + 1) + 3`.
                have hSC_lt : ∀ C ∈ comps,
                    (bag.filter fun u => C.any fun c => G.adjBool u c).length <
                      3 * (w + 1) + 3 := by
                  intro C hC
                  set SC := bag.filter fun u => C.any fun c => G.adjBool u c
                  have hnot_both :
                      ¬ ((∃ a ∈ SC, a ∈ A ∧ a ∉ Z) ∧ (∃ b ∈ SC, b ∈ Bset ∧ b ∉ Z)) := by
                    rintro ⟨⟨a, haSC, haA, haZ⟩, ⟨b, hbSC, hbB, hbZ⟩⟩
                    obtain ⟨c₁, hc₁, hadj₁⟩ := List.any_eq_true.mp (List.mem_filter.mp haSC).2
                    obtain ⟨c₂, hc₂, hadj₂⟩ := List.any_eq_true.mp (List.mem_filter.mp hbSC).2
                    obtain ⟨q, hq⟩ := (hC_all C hC).2.2.2.2 c₁ hc₁ c₂ hc₂
                    have hadj₁' := (G.adjBool_eq_true_iff _ _).mp hadj₁
                    have hadj₂' := ((G.adjBool_eq_true_iff _ _).mp hadj₂).symm
                    let p := SimpleGraph.Walk.cons hadj₁' (q.concat hadj₂')
                    have hpU : ∀ x ∈ p.support, x ∈ S ++ W := by
                      intro x hx
                      rcases List.mem_cons.mp hx with rfl | hx1
                      · exact List.mem_append.mpr (Or.inl (by
                          obtain ⟨⟨a', j⟩, hmem, rfl⟩ := List.mem_map.mp haA
                          exact mem_of_mem_zipIdx_local (List.mem_filter.mp hmem).1))
                      · rw [SimpleGraph.Walk.support_concat] at hx1
                        rcases List.mem_append.mp hx1 with hxq | hxb
                        · exact List.mem_append.mpr
                            (Or.inr ((hW'_iff x).mp ((hC_all C hC).2.2.1 x (hq x hxq))).1)
                        · simp only [List.mem_singleton] at hxb; subst hxb
                          exact List.mem_append.mpr (Or.inl (by
                            obtain ⟨⟨b', j⟩, hmem, rfl⟩ := List.mem_map.mp hbB
                            exact mem_of_mem_zipIdx_local (List.mem_filter.mp hmem).1))
                    obtain ⟨z, hz, hzZ⟩ := hZ_sep.2 a b haA hbB p hpU
                    rcases List.mem_cons.mp hz with rfl | hz1
                    · exact haZ hzZ
                    · rw [SimpleGraph.Walk.support_concat] at hz1
                      rcases List.mem_append.mp hz1 with hzq | hzb
                      · exact ((hW'_iff z).mp ((hC_all C hC).2.2.1 z (hq z hzq))).2 hzZ
                      · simp only [List.mem_singleton] at hzb; exact hbZ (hzb ▸ hzZ)
                  have hSC_len : SC.length = SC.toFinset.card :=
                    (List.toFinset_card_of_nodup (hbag_nd.filter _)).symm
                  by_cases hA_hit : ∃ a ∈ SC, a ∈ A ∧ a ∉ Z
                  · have hB_no : ∀ b ∈ SC, b ∈ Bset → b ∈ Z := fun b hbSC hbB => by
                      by_contra hbZ; exact hnot_both ⟨hA_hit, b, hbSC, hbB, hbZ⟩
                    have hsub : SC.toFinset ⊆ A.toFinset ∪ Z.toFinset := by
                      intro u hu
                      have huSC := List.mem_toFinset.mp hu
                      simp only [Finset.mem_union, List.mem_toFinset]
                      rcases (hbag_iff u).mp (List.mem_filter.mp huSC).1 with huS | huZ
                      · rcases hS_cov u huS with huA | huB
                        · exact Or.inl huA
                        · exact Or.inr (hB_no u huSC huB)
                      · exact Or.inr huZ
                    have hcard : SC.toFinset.card ≤ A.length + Z.length :=
                      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
                        (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)))
                    omega
                  · have hA_no : ∀ a ∈ SC, a ∈ A → a ∈ Z := fun a haSC haA => by
                      by_contra haZ; exact hA_hit ⟨a, haSC, haA, haZ⟩
                    have hsub : SC.toFinset ⊆ Bset.toFinset ∪ Z.toFinset := by
                      intro u hu
                      have huSC := List.mem_toFinset.mp hu
                      simp only [Finset.mem_union, List.mem_toFinset]
                      rcases (hbag_iff u).mp (List.mem_filter.mp huSC).1 with huS | huZ
                      · rcases hS_cov u huS with huA | huB
                        · exact Or.inr (hA_no u huSC huA)
                        · exact Or.inl huB
                      · exact Or.inr huZ
                    have hcard : SC.toFinset.card ≤ Bset.length + Z.length :=
                      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
                        (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)))
                    omega
                -- Potential strictly decreases by at least 1!
                have hpot_newWork : (newWork.map (itemPot w)).sum = 3 * W'.length := by
                  have hmap_eq : newWork.map (itemPot w) = comps.map (fun C => 3 * C.length) := by
                    simp only [newWork, List.map_map]
                    refine List.map_congr_left fun C hC => ?_
                    dsimp only [Function.comp_apply, itemPot]
                    have hne : (bag.filter fun u => C.any fun c => G.adjBool u c).length ≠
                        3 * (w + 1) + 3 := ne_of_lt (hSC_lt C hC)
                    simp [hne]
                  rw [hmap_eq]
                  have hmul : ∀ L : List (List ℕ),
                      (L.map fun C => 3 * C.length).sum = 3 * (L.map List.length).sum := by
                    intro L
                    induction L with
                    | nil => simp
                    | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; omega
                  rw [hmul, hC_sum]
                have hpot' : (rest ++ newWork) = [] ∨ false = true ∨
                    ((rest ++ newWork).map (itemPot w)).sum + (i + 1) ≤
                      3 * G.distinctVertices.length + 1 := by
                  right; right
                  rw [List.map_append, List.sum_append, hpot_newWork]
                  have hpot_old : itemPot w (S, W) = 3 * W.length + 1 := by
                    unfold itemPot; dsimp only; simp [hS_eq]
                  omega
                have hget_newWork : ∀ q < comps.length,
                    newWork.getD q ([], []) =
                      (bag.filter fun u => (comps.getD q []).any fun c => G.adjBool u c,
                        comps.getD q []) := by
                  intro q hq
                  have hq' : q < newWork.length := by simp only [newWork, List.length_map]; exact hq
                  rw [list_getD_eq_getElem _ _ _ hq', list_getD_eq_getElem _ _ _ hq]
                  simp [newWork]
                have hget_hist_child : ∀ q < comps.length,
                    (hist ++ newWork).getD (nextId + q) ([], []) = newWork.getD q ([], []) := by
                  intro q hq
                  rw [hnextId]
                  exact hget_append_right hist newWork _ q
                    (by simp only [newWork, List.length_map]; exact hq)
                have hhist_len' : hist.length = st.1.2.length + (rest.length + 1) := by
                  rw [hhist_len, hwk, List.length_cons]
                refine ⟨fun _ _ => rfl, hpot', ?_, fun _ =>
                  ⟨hist ++ newWork,
                  by
                    change (hist ++ newWork).length =
                      (st.1.2 ++ [(bag, children)]).length + (rest ++ newWork).length
                    simp only [List.length_append, List.length_singleton]
                    omega,
                  by simp only [List.length_append]; omega,
                  by rw [hget_append_left hist _ _ 0 hhist_pos, hhist0], ?_, ?_, ?_⟩⟩
                · intro x hx
                  rcases List.mem_append.mp hx with hr | hn
                  · exact Or.inr (hrest_pos x hr)
                  · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hn
                    exact Or.inr (List.length_pos_iff.mpr (hC_all C hC).1)
                · intro p hp
                  change p < (rest ++ newWork).length at hp
                  simp only [List.length_append, List.length_singleton] at hp ⊢
                  by_cases hpr : p < rest.length
                  · have hstep := hhist_wk (p + 1) (by omega)
                    rw [hwk] at hstep
                    rw [hget_append_left hist _ _ _ (by omega),
                      show st.1.2.length + 1 + p = st.1.2.length + (p + 1) by omega, hstep,
                      hget_append_left rest _ _ p hpr]
                    rfl
                  · have hq : p - rest.length < newWork.length := by omega
                    have heq1 : st.1.2.length + 1 + p = hist.length + (p - rest.length) := by omega
                    have heq2 : p = rest.length + (p - rest.length) := by omega
                    rw [heq1, hget_append_right hist newWork _ _ hq]
                    conv_rhs => rw [heq2, hget_append_right rest newWork _ _ hq]
                · intro j hj
                  simp only [List.length_append] at hj
                  by_cases hjlt : j < hist.length
                  · rw [hget_append_left hist _ _ j hjlt]; exact hhist_all j hjlt
                  · have hq : j - hist.length < comps.length := by
                      simp only [newWork, List.length_map] at hj; omega
                    have heq : j = hist.length + (j - hist.length) := by omega
                    rw [heq, hget_append_right hist newWork _ _
                      (by simp only [newWork, List.length_map]; exact hq),
                      hget_newWork _ hq]
                    set C := comps.getD (j - hist.length) []
                    have hC : C ∈ comps := by
                      change comps.getD (j - hist.length) [] ∈ comps
                      rw [list_getD_eq_getElem _ _ _ hq]; exact List.getElem_mem hq
                    dsimp only
                    refine ⟨hbag_nd.filter _, (hSC_lt C hC).le, (hC_all C hC).2.1, ?_,
                      fun v hv => hbag_V v (List.mem_filter.mp hv).1,
                      fun v hv => hW_V v ((hW'_iff v).mp ((hC_all C hC).2.2.1 v hv)).1, ?_⟩
                    · intro s hs hsC
                      have hsW' := (hW'_iff s).mp ((hC_all C hC).2.2.1 s hsC)
                      rcases (hbag_iff s).mp (List.mem_filter.mp hs).1 with hsS | hsZ
                      · exact hSW_disj s hsS hsW'.1
                      · exact hsW'.2 hsZ
                    · intro x hx u hu hadj
                      have hxW' := (hC_all C hC).2.2.1 x hx
                      have hxW := ((hW'_iff x).mp hxW').1
                      rcases hW_sep x hxW u hu hadj with huS | huW
                      · left
                        exact List.mem_filter.mpr ⟨(hbag_iff u).mpr (Or.inl huS),
                          List.any_eq_true.mpr ⟨x, hx, (G.adjBool_eq_true_iff _ _).mpr hadj.symm⟩⟩
                      · by_cases huZ : u ∈ Z
                        · left
                          exact List.mem_filter.mpr ⟨(hbag_iff u).mpr (Or.inr huZ),
                            List.any_eq_true.mpr ⟨x, hx, (G.adjBool_eq_true_iff _ _).mpr hadj.symm⟩⟩
                        · right
                          exact (hC_all C hC).2.2.2.1 x hx u ((hW'_iff u).mpr ⟨huW, huZ⟩) hadj
                · intro j hj
                  simp only [List.length_append, List.length_singleton] at hj
                  by_cases hjlt : j < st.1.2.length
                  · exact hlift_old (bag, children) newWork j hjlt
                  · have hjeq : j = st.1.2.length := by omega
                    subst hjeq
                    have hgj : (hist ++ newWork).getD st.1.2.length ([], []) = (S, W) := by
                      rw [hget_append_left hist _ _ _ hm_lt, hhist_m]
                    have hnj : (st.1.2 ++ [(bag, children)]).getD st.1.2.length ([], []) =
                        (bag, children) := by
                      have := hget_append_right st.1.2 [(bag, children)] ([], []) 0 (by simp)
                      simp only [add_zero] at this
                      exact this
                    rw [hgj, hnj]
                    dsimp only
                    have hchild_mem : ∀ c ∈ children, ∃ q < comps.length, c = nextId + q := by
                      intro c hc
                      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
                      exact ⟨q, List.mem_range.mp hq, rfl⟩
                    have hchild_sdiff : ∀ q < comps.length,
                        workV ((hist ++ newWork).getD (nextId + q) ([], [])) \ bag.toFinset =
                          (comps.getD q []).toFinset := by
                      intro q hq
                      rw [hget_hist_child q hq, hget_newWork q hq]
                      set C := comps.getD q []
                      have hC : C ∈ comps := by
                        change comps.getD q [] ∈ comps
                        rw [list_getD_eq_getElem _ _ _ hq]; exact List.getElem_mem hq
                      ext u
                      simp only [workV, Finset.mem_sdiff, List.mem_toFinset, List.mem_append]
                      constructor
                      · rintro ⟨hSC | huC, hnbag⟩
                        · exact absurd (List.mem_filter.mp hSC).1 hnbag
                        · exact huC
                      · intro huC
                        have huW' := (hW'_iff u).mp ((hC_all C hC).2.2.1 u huC)
                        refine ⟨Or.inr huC, fun hubag => ?_⟩
                        rcases (hbag_iff u).mp hubag with huS | huZ
                        · exact hSW_disj u huS huW'.1
                        · exact huW'.2 huZ
                    refine ⟨fun s hs => (hbag_iff s).mpr (Or.inl hs), hbag_nd, hbag_le, hbag_V,
                      fun u hu => ?_,
                      List.nodup_range.map (fun _ _ h => by omega),
                      fun c hc => by
                        obtain ⟨q, hq, rfl⟩ := hchild_mem c hc
                        simp only [List.length_append, newWork, List.length_map]; omega,
                      fun c hc => ?_, fun c₁ hc₁ c₂ hc₂ hne => ?_, ?_, fun c hc => ?_⟩
                    · simp only [workV, List.mem_toFinset, List.mem_append] at hu ⊢
                      rcases (hbag_iff u).mp hu with huS | huZ
                      · exact Or.inl huS
                      · exact List.mem_append.mp (hZ_sep.1 u huZ)
                    · obtain ⟨q, hq, rfl⟩ := hchild_mem c hc
                      rw [hget_hist_child q hq, hget_newWork q hq]
                      set C := comps.getD q []
                      have hC : C ∈ comps := by
                        change comps.getD q [] ∈ comps
                        rw [list_getD_eq_getElem _ _ _ hq]; exact List.getElem_mem hq
                      refine ⟨fun u hu => List.mem_toFinset.mpr
                        (List.mem_filter.mp (List.mem_toFinset.mp hu)).1,
                        Finset.disjoint_left.mpr fun u huC hubag => ?_⟩
                      have huW' := (hW'_iff u).mp ((hC_all C hC).2.2.1 u (List.mem_toFinset.mp huC))
                      rcases (hbag_iff u).mp (List.mem_toFinset.mp hubag) with huS | huZ
                      · exact hSW_disj u huS huW'.1
                      · exact huW'.2 huZ
                    · obtain ⟨q₁, hq₁, rfl⟩ := hchild_mem c₁ hc₁
                      obtain ⟨q₂, hq₂, rfl⟩ := hchild_mem c₂ hc₂
                      rw [hchild_sdiff q₁ hq₁, hchild_sdiff q₂ hq₂, Finset.disjoint_left]
                      intro u hu1 hu2
                      rw [List.mem_toFinset, list_getD_eq_getElem _ _ _ hq₁] at hu1
                      rw [List.mem_toFinset, list_getD_eq_getElem _ _ _ hq₂] at hu2
                      exact hC_disj q₁ q₂ hq₁ hq₂ (by omega) u hu1 hu2
                    · ext u
                      rw [Finset.mem_biUnion]
                      constructor
                      · intro hu
                        simp only [workV, Finset.mem_sdiff, List.mem_toFinset,
                          List.mem_append] at hu
                        rcases hu with ⟨huS | huW, hnbag⟩
                        · exact absurd ((hbag_iff u).mpr (Or.inl huS)) hnbag
                        · have huZ : u ∉ Z := fun h => hnbag ((hbag_iff u).mpr (Or.inr h))
                          obtain ⟨C, hC, huC⟩ := hC_cov u ((hW'_iff u).mpr ⟨huW, huZ⟩)
                          obtain ⟨q, hq, hCq⟩ := List.mem_iff_getElem.mp hC
                          refine ⟨nextId + q, List.mem_toFinset.mpr
                            (List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩), ?_⟩
                          rw [hchild_sdiff q hq, List.mem_toFinset, list_getD_eq_getElem _ _ _ hq,
                            hCq]
                          exact huC
                      · rintro ⟨c, hc, hu⟩
                        obtain ⟨q, hq, rfl⟩ := hchild_mem c (List.mem_toFinset.mp hc)
                        rw [hchild_sdiff q hq, List.mem_toFinset] at hu
                        have hC : comps.getD q [] ∈ comps := by
                          rw [list_getD_eq_getElem _ _ _ hq]; exact List.getElem_mem hq
                        have huW' := (hW'_iff u).mp ((hC_all _ hC).2.2.1 u hu)
                        simp only [workV, Finset.mem_sdiff, List.mem_toFinset, List.mem_append]
                        refine ⟨Or.inr huW'.1, fun hubag => ?_⟩
                        rcases (hbag_iff u).mp hubag with huS | huZ
                        · exact hSW_disj u huS huW'.1
                        · exact huW'.2 huZ
                    · obtain ⟨q, hq, rfl⟩ := hchild_mem c hc
                      intro x hx u hu hadj
                      rw [hchild_sdiff q hq, List.mem_toFinset] at hx
                      rw [hget_hist_child q hq, hget_newWork q hq]
                      set C := comps.getD q []
                      have hC : C ∈ comps := by
                        change comps.getD q [] ∈ comps
                        rw [list_getD_eq_getElem _ _ _ hq]; exact List.getElem_mem hq
                      have hxW := ((hW'_iff x).mp ((hC_all C hC).2.2.1 x hx)).1
                      simp only [workV, List.mem_toFinset, List.mem_append]
                      rcases hW_sep x hxW u hu hadj with huS | huW
                      · left
                        exact List.mem_filter.mpr ⟨(hbag_iff u).mpr (Or.inl huS),
                          List.any_eq_true.mpr ⟨x, hx, (G.adjBool_eq_true_iff _ _).mpr hadj.symm⟩⟩
                      · by_cases huZ : u ∈ Z
                        · left
                          exact List.mem_filter.mpr ⟨(hbag_iff u).mpr (Or.inr huZ),
                            List.any_eq_true.mpr ⟨x, hx, (G.adjBool_eq_true_iff _ _).mpr hadj.symm⟩⟩
                        · right
                          exact (hC_all C hC).2.2.2.1 x hx u ((hW'_iff u).mpr ⟨huW, huZ⟩) hadj

/-- **Soundness of `buildTreeDecomp`**: every flat decomposition returned by
`buildTreeDecomp G w B` satisfies `FlatTDValid G nodes (4 * (w + 1) + 3)`. -/
theorem buildTreeDecomp_sound {G : Graph} {w B : ℕ} {nodes : List TDNode}
    (h : buildTreeDecomp G w B = some nodes) :
    FlatTDValid G nodes (4 * (w + 1) + 3) := by
  rw [buildTreeDecomp_eq_ite] at h
  dsimp only at h
  have hinv := tdStep_full_inv G w B (3 * G.distinctVertices.length + 1)
  dsimp only at hinv
  set st := (tdStep G w B)^[3 * G.distinctVertices.length + 1]
    (([([], G.distinctVertices)], []), false)
  cases hcond : (!st.2 && st.1.1.isEmpty) with
  | false => rw [hcond] at h; simp at h
  | true =>
    rw [hcond] at h
    simp only [↓reduceIte, Option.some.injEq] at h
    obtain ⟨hfail_not, hemp⟩ := Bool.and_eq_true _ _ |>.mp hcond
    have hfail_f : st.2 = false := by cases hst2 : st.2 <;> simp_all
    have hwk_nil : st.1.1 = [] := List.isEmpty_iff.mp hemp
    obtain ⟨_, _, _, hhist_imp⟩ := hinv
    obtain ⟨hist, hhist_len, hhist_pos, hhist0, _, _, hnodes_all⟩ := hhist_imp hfail_f
    have hnodes_eq : st.1.2 = nodes := h
    have hhist_eq_len : hist.length = nodes.length := by
      rw [← hnodes_eq, hhist_len, hwk_nil, List.length_nil, add_zero]
    refine ⟨by omega, fun j => workV (hist.getD j ([], [])), ?_, ?_⟩
    · dsimp only
      rw [hhist0]; ext v; simp [workV, Graph.mem_distinctVertices]
    · intro j hj
      have hj' : j < st.1.2.length := hnodes_eq ▸ hj
      have hnd := hnodes_all j hj'
      rw [hnodes_eq] at hnd
      refine ⟨hnd.2.1, hnd.2.2.1, hnd.2.2.2.1, hnd.2.2.2.2.1, hnd.2.2.2.2.2.1,
        fun c hc => ⟨(hnd.2.2.2.2.2.2.1 c hc).1, by have := (hnd.2.2.2.2.2.2.1 c hc).2; omega⟩,
        hnd.2.2.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.2.2.2.1, ?_,
        hnd.2.2.2.2.2.2.2.2.2.2⟩
      intro c hc u hu
      obtain ⟨huVc, hubag⟩ := Finset.mem_inter.mp hu
      have hc_lt : c < st.1.2.length := by
        have := (hnd.2.2.2.2.2.2.1 c hc).2
        rw [hnodes_eq]
        omega
      have hch_inv := hnd.2.2.2.2.2.2.2.1 c hc
      have huSc : u ∈ (hist.getD c ([], [])).1 := by
        simp only [workV, List.mem_toFinset, List.mem_append] at huVc
        exact huVc.resolve_right fun huWc =>
          Finset.disjoint_left.mp hch_inv.2 (List.mem_toFinset.mpr huWc) hubag
      have hcn := hnodes_all c hc_lt
      rw [hnodes_eq] at hcn
      exact List.mem_toFinset.mpr (hcn.1 u huSc)

/-- **Completeness of `buildTreeDecomp`**: if `G.induced.HasTreewidthLe w` and
`2 ^ (3 * (w + 1) + 3) ≤ B`, then `buildTreeDecomp G w B` succeeds and returns `some nodes`. -/
theorem buildTreeDecomp_complete {G : Graph} {w B : ℕ}
    (htw : G.induced.HasTreewidthLe w) (hB : 2 ^ (3 * (w + 1) + 3) ≤ B) :
    (buildTreeDecomp G w B).isSome = true := by
  rw [buildTreeDecomp_eq_ite]
  dsimp only
  have hinv := tdStep_full_inv G w B (3 * G.distinctVertices.length + 1)
  dsimp only at hinv
  set st := (tdStep G w B)^[3 * G.distinctVertices.length + 1]
    (([([], G.distinctVertices)], []), false)
  obtain ⟨hnofail, hpot, hpos, _⟩ := hinv
  have hf : st.2 = false := hnofail htw hB
  have hwk_nil : st.1.1 = [] := by
    rcases hpot with hnil | htr | hle
    · exact hnil
    · rw [hf] at htr; cases htr
    · cases hwk : st.1.1 with
      | nil => rfl
      | cons sw rest =>
        have hsw_pos : 1 ≤ sw.2.length := by
          rcases hpos sw (hwk ▸ List.mem_cons_self) with h0 | h1
          · omega
          · exact h1
        have hpot_ge : 3 ≤ (st.1.1.map (itemPot w)).sum := by
          rw [hwk, List.map_cons, List.sum_cons]
          have : 3 ≤ itemPot w sw := by unfold itemPot; omega
          omega
        omega
  simp only [hf, Bool.not_false, hwk_nil, List.isEmpty_nil, Bool.and_self, ↓reduceIte,
    Option.isSome_some]

end

end Papers.arxiv_1708_03853
