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

public import Papers.arxiv_1706_07851.FPTLinearAlg

import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Executable Pure-`ℕ` Dynamic Programming Table for Algorithm 1

This module defines the pure-`ℕ`, explicitly capped executable dynamic programming table
`dpTableExec` corresponding to Algorithm 1 (`dpTable` in `DPAlgorithm.lean`), and proves exact
soundness and completeness (`dpTableExec_correct`).

## Main definitions

* `arcMask`, `sameState`, `dpInitExec`, `dpStepExec`, `dpTableExec`.

## Main results

* `dpTableExec_correct`: for `k ≥ 1`, `cap ≥ 2 ^ ((k + 1) ^ 2)`, and every `steps + 1 < D.numVerts`,
  `dpTableExec D (kahnOrder D) k cap steps` matches `dpTable G (kahnTopOrder D hval) f k (steps+1)`
  with full-row-rank systems.
-/

public section

namespace Papers.arxiv_1706_07851

open Finset

/-- Bitmask of path indices `j < k` routed onto arc index `a` by routing list `g`. -/
@[expose] def arcMask (k : ℕ) (g : List ℕ) (a : ℕ) : ℕ :=
  maskOfList ((List.range k).filter fun j => g.getD j (a + 1) == a)

/-- Equivalence test on executable DP states `(g, L)`. -/
@[expose] def sameState (k cap : ℕ) (st₁ st₂ : List ℕ × List (ℕ × ℕ)) : Bool :=
  st₁.1 == st₂.1 && sameSolSet k cap st₁.2 st₂.2

/-- Initial DP table `T_1` at stage `1` (right after `D.source`). -/
@[expose] def dpInitExec (D : FlowDAG) (k cap : ℕ) : List (List ℕ × List (ℕ × ℕ)) :=
  let outS := (List.range D.arcs.length).filter fun a => (D.arcs.getD a ((0, 0), 0)).1.1 == D.source
  if k < outS.length then []
  else
    let initEq : ℕ × ℕ := (2 ^ k - 1, D.totalFlowNat)
    let raw := (allTuples outS k cap).flatMap fun g =>
      if outS.all fun a => g.contains a then
        let eqs := outS.map fun a => (arcMask k g a, (D.arcs.getD a ((0, 0), 0)).2)
        match addEqs k cap [initEq] eqs with
        | some L => [(g, L)]
        | none => []
      else []
    (raw.eraseDupsBy (sameState k cap)).take (cap * cap)

/-- One DP transition across vertex `v = ord[stage]` (from stage `stage` to `stage + 1`). -/
@[expose] def dpStepExec (D : FlowDAG) (k cap : ℕ) (T : List (List ℕ × List (ℕ × ℕ))) (v : ℕ) :
    List (List ℕ × List (ℕ × ℕ)) :=
  let inV := (List.range D.arcs.length).filter fun a => (D.arcs.getD a ((0, 0), 0)).1.2 == v
  let outV := (List.range D.arcs.length).filter fun a => (D.arcs.getD a ((0, 0), 0)).1.1 == v
  if k < outV.length then []
  else
    let raw := T.flatMap fun st =>
      let g := st.1
      let L := st.2
      let enterIdx := (List.range k).filter fun j => inV.contains (g.getD j D.arcs.length)
      (allTuples outV enterIdx.length cap).flatMap fun assign =>
        if outV.all fun a => assign.contains a then
          let g' := (List.range k).map fun j =>
            if enterIdx.contains j then assign.getD (enterIdx.idxOf j) 0 else g.getD j 0
          let eqs := outV.map fun a => (arcMask k g' a, (D.arcs.getD a ((0, 0), 0)).2)
          match addEqs k cap L eqs with
          | some L' => [(g', L')]
          | none => []
        else []
    (raw.eraseDupsBy (sameState k cap)).take (cap * cap)

/-- Full executable DP table after `steps` transitions (`steps = D.numVerts - 2` reaches
stage `D.numVerts - 1`, matching `dpFinalTable`). -/
@[expose] def dpTableExec (D : FlowDAG) (ord : List ℕ) (k cap steps : ℕ) :
    List (List ℕ × List (ℕ × ℕ)) :=
  (List.range steps).foldl (fun T idx => dpStepExec D k cap T (ord.getD (idx + 1) 0))
    (dpInitExec D k cap)

/-- Representation of an abstract routing `g : Routing (D.toStDAG hval) ord i k` as a list of
arc indices `[g 0, ..., g (k - 1)]`. -/
@[expose] def routingToList {D : FlowDAG} {hval : D.IsValid} {ord : (D.toStDAG hval).TopOrder}
    {i k : ℕ} (g : Routing (D.toStDAG hval) ord i k) : List ℕ :=
  (List.finRange k).map fun j => (g.toFun j).val.val

private lemma testBit_arcMask {k : ℕ} (g : List ℕ) (hg : g.length = k) (a : ℕ) (j : Fin k) :
    (arcMask k g a).testBit j.val = decide (g[j.val]'(by omega) = a) := by
  rw [arcMask, testBit_maskOfList]
  simp only [List.mem_filter, List.mem_range, j.isLt, true_and, beq_iff_eq]
  rw [List.getD_eq_getElem _ _ (by omega)]

private lemma initEq_fullRowRank {k : ℕ} (hk : 1 ≤ k) (F : ℕ) :
    HasFullRowRank k [(2 ^ k - 1, F)] := by
  rw [hasFullRowRank_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro c hc i
  have hi : i = ⟨0, by simp⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.1 i.isLt))
  subst hi
  have h0 := congrFun hc ⟨0, by omega⟩
  have hbit : (2 ^ k - 1).testBit 0 = true := by
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
  simpa [binVec_apply, toBinEq_mask, hbit] using h0

private lemma initEq_solSet {k : ℕ} (F : ℕ) :
    BinSystem.solSet ([(2 ^ k - 1, F)].map (toBinEq k)) =
      {w | (⟨fun _ => true, F⟩ : BinEq k).Satisfies w} := by
  ext w
  simp only [BinSystem.mem_solSet, List.map_cons, List.map_nil, List.mem_singleton, forall_eq,
    BinEq.satisfies_iff_dotProduct, toBinEq_rhs, Set.mem_ofPred_eq]
  have heq : binVec (toBinEq k (2 ^ k - 1, F)).mask = binVec (fun _ => true) := by
    funext j
    have hb : (2 ^ k - 1).testBit j.val = true := by
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true j.isLt
    simp only [binVec_apply, toBinEq_mask, hb]
  rw [heq]

theorem dpInitExec_eq_ite (D : FlowDAG) (k cap : ℕ) :
    dpInitExec D k cap =
      let outS := (List.range D.arcs.length).filter fun a =>
        (D.arcs.getD a ((0, 0), 0)).1.1 == D.source
      if k < outS.length then []
      else
        let initEq : ℕ × ℕ := (2 ^ k - 1, D.totalFlowNat)
        let raw := (allTuples outS k cap).flatMap fun g =>
          if outS.all fun a => g.contains a then
            let eqs := outS.map fun a => (arcMask k g a, (D.arcs.getD a ((0, 0), 0)).2)
            match addEqs k cap [initEq] eqs with
            | some L => [(g, L)]
            | none => []
          else []
        (raw.eraseDupsBy (sameState k cap)).take (cap * cap) := rfl

theorem dpStepExec_eq_ite (D : FlowDAG) (k cap : ℕ) (T : List (List ℕ × List (ℕ × ℕ))) (v : ℕ) :
    dpStepExec D k cap T v =
      let inV := (List.range D.arcs.length).filter fun a => (D.arcs.getD a ((0, 0), 0)).1.2 == v
      let outV := (List.range D.arcs.length).filter fun a => (D.arcs.getD a ((0, 0), 0)).1.1 == v
      if k < outV.length then []
      else
        let raw := T.flatMap fun st =>
          let g := st.1
          let L := st.2
          let enterIdx := (List.range k).filter fun j => inV.contains (g.getD j D.arcs.length)
          (allTuples outV enterIdx.length cap).flatMap fun assign =>
            if outV.all fun a => assign.contains a then
              let g' := (List.range k).map fun j =>
                if enterIdx.contains j then assign.getD (enterIdx.idxOf j) 0 else g.getD j 0
              let eqs := outV.map fun a => (arcMask k g' a, (D.arcs.getD a ((0, 0), 0)).2)
              match addEqs k cap L eqs with
              | some L' => [(g', L')]
              | none => []
            else []
        (raw.eraseDupsBy (sameState k cap)).take (cap * cap) := rfl

/-- **Exact correctness of `dpTableExec`**: for every `k ≥ 1`, `cap ≥ 2 ^ ((k + 1) ^ 2)`, and every
step count `steps ≤ D.numVerts - 2`, `dpTableExec D (kahnOrder D) k cap steps` represents
precisely the abstract DP table `dpTable G (kahnTopOrder D hval) f k (steps + 1)` with every
stored system having full row rank. -/
theorem dpTableExec_correct {D : FlowDAG} (hval : D.IsValid) {k cap : ℕ}
    (hk : 1 ≤ k) (hcap : 2 ^ ((k + 1) ^ 2) ≤ cap) :
    let G := D.toStDAG hval
    let ord := kahnTopOrder D hval
    let f := D.toStFlow hval
    ∀ steps, steps + 1 < D.numVerts →
      (∀ st ∈ dpTableExec D (kahnOrder D) k cap steps,
        HasFullRowRank k st.2 ∧ st.2.length ≤ k ∧
        ∃ g : Routing G ord (steps + 1) k,
          st.1 = routingToList g ∧
          (g, BinSystem.solSet (st.2.map (toBinEq k))) ∈ dpTable G ord f k (steps + 1)) ∧
      (∀ (g : Routing G ord (steps + 1) k) (S : Set (Fin k → ℚ)),
        (g, S) ∈ dpTable G ord f k (steps + 1) →
        ∃ st ∈ dpTableExec D (kahnOrder D) k cap steps,
          st.1 = routingToList g ∧ BinSystem.solSet (st.2.map (toBinEq k)) = S) := by
  intro G ord f
  have hcap0 : 1 ≤ cap := Nat.one_le_two_pow.trans hcap
  have hcap1 : 2 ^ (k + 1) ≤ cap := (two_pow_succ_le_cap k).trans hcap
  have hcap2 : (k + 1).factorial ≤ cap := (factorial_le_two_pow_sq (k + 1)).trans hcap
  have hcap_kk : k ^ k ≤ cap := (pow_self_le_cap k).trans hcap
  have hcap_sq : 4 ^ (k ^ 2) ≤ cap * cap :=
    (four_pow_sq_le_cap_sq k).trans (Nat.mul_le_mul hcap hcap)
  have hdedup_take : ∀ (stage : ℕ) (raw : List (List ℕ × List (ℕ × ℕ))),
      (∀ st ∈ raw, HasFullRowRank k st.2 ∧
        ∃ g : Routing G ord stage k,
          st.1 = routingToList g ∧
          (g, BinSystem.solSet (st.2.map (toBinEq k))) ∈ dpTable G ord f k stage) →
      (raw.eraseDupsBy (sameState k cap)).length ≤ cap * cap := by
    intro stage raw hraw
    let ded := raw.eraseDupsBy (sameState k cap)
    have hsub_ded : ∀ st ∈ ded, st ∈ raw := fun st hst =>
      (List.eraseDupsBy_sublist raw).subset hst
    have hpw : ded.Pairwise (fun x y => sameState k cap y x = false) :=
      List.pairwise_eraseDupsBy raw
    have hmap_ex : ∀ i : Fin ded.length, ∃ p : Routing G ord stage k × Set (Fin k → ℚ),
        p ∈ dpTable G ord f k stage ∧ ded[i.val].1 = routingToList p.1 ∧
        BinSystem.solSet (ded[i.val].2.map (toBinEq k)) = p.2 := fun i => by
      obtain ⟨_, g, hg1, hg2⟩ := hraw ded[i.val] (hsub_ded _ (List.getElem_mem _))
      exact ⟨(g, BinSystem.solSet (ded[i.val].2.map (toBinEq k))), hg2, hg1, rfl⟩
    choose φ hφ_mem hφ1 hφ2 using hmap_ex
    have hφ_inj : Function.Injective φ := by
      intro i j hij
      by_contra hne
      have hi_fr := (hraw ded[i.val] (hsub_ded _ (List.getElem_mem _))).1
      have hj_fr := (hraw ded[j.val] (hsub_ded _ (List.getElem_mem _))).1
      have heq1 : ded[i.val].1 = ded[j.val].1 := by rw [hφ1 i, hφ1 j, hij]
      have heq2 : BinSystem.solSet (ded[i.val].2.map (toBinEq k)) =
          BinSystem.solSet (ded[j.val].2.map (toBinEq k)) := by rw [hφ2 i, hφ2 j, hij]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hfalse := (List.pairwise_iff_getElem.1 hpw) i.val j.val i.isLt j.isLt hlt
        have htrue : sameState k cap ded[j.val] ded[i.val] = true := by
          simp only [sameState, Bool.and_eq_true, beq_iff_eq,
            sameSolSet_iff hj_fr hi_fr hcap1 hcap2]
          exact ⟨heq1.symm, heq2.symm⟩
        rw [htrue] at hfalse; cases hfalse
      · have hfalse := (List.pairwise_iff_getElem.1 hpw) j.val i.val j.isLt i.isLt hgt
        have htrue : sameState k cap ded[i.val] ded[j.val] = true := by
          simp only [sameState, Bool.and_eq_true, beq_iff_eq,
            sameSolSet_iff hi_fr hj_fr hcap1 hcap2]
          exact ⟨heq1, heq2⟩
        rw [htrue] at hfalse; cases hfalse
    have hcard_le_tab : ded.length ≤ (dpTable G ord f k stage).ncard := by
      have hsub_img : Set.range φ ⊆ dpTable G ord f k stage := by
        rintro _ ⟨i, rfl⟩; exact hφ_mem i
      have hnc := Set.ncard_le_ncard hsub_img (dpTable_finite G ord f k stage)
      rw [Set.ncard_range_of_injective hφ_inj, Nat.card_eq_fintype_card, Fintype.card_fin] at hnc
      exact hnc
    have hcard_rout : Fintype.card (Routing G ord stage k) ≤ k ^ k := by
      by_cases hne : Nonempty (Routing G ord stage k)
      · obtain ⟨g0⟩ := hne
        have hcut_le : Fintype.card (ord.topCut stage) ≤ k := by
          simpa using Fintype.card_le_of_surjective g0.toFun g0.surjective
        have hinj : Function.Injective (fun g : Routing G ord stage k => g.toFun) :=
          fun a b h => Routing.ext h
        calc Fintype.card (Routing G ord stage k)
            ≤ Fintype.card (Fin k → ord.topCut stage) := Fintype.card_le_of_injective _ hinj
          _ = Fintype.card (ord.topCut stage) ^ k := by simp
          _ ≤ k ^ k := Nat.pow_le_pow_left hcut_le k
      · rw [Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 hne)]; exact Nat.zero_le _
    have hsys := ncard_dpSystems_mul_le G ord f hk stage
    have h1 : ded.length ≤
        Fintype.card (Routing G ord stage k) * (dpSystems G ord f k stage).ncard :=
      hcard_le_tab.trans (ncard_dpTable_le G ord f k stage)
    have h2 : Fintype.card (Routing G ord stage k) * (dpSystems G ord f k stage).ncard ≤
        4 ^ (k ^ 2) := by
      have hfact_pos : 1 ≤ k.factorial := Nat.factorial_pos k
      calc Fintype.card (Routing G ord stage k) * (dpSystems G ord f k stage).ncard
          ≤ k ^ k * (dpSystems G ord f k stage).ncard := Nat.mul_le_mul_right _ hcard_rout
        _ ≤ (dpSystems G ord f k stage).ncard * k.factorial * k ^ k := by
            have : 1 * ((dpSystems G ord f k stage).ncard * k ^ k) ≤
                k.factorial * ((dpSystems G ord f k stage).ncard * k ^ k) :=
              Nat.mul_le_mul_right _ hfact_pos
            linarith
        _ ≤ 4 ^ (k ^ 2) := hsys
    exact (h1.trans h2).trans hcap_sq
  have hdedup_complete : ∀ (raw : List (List ℕ × List (ℕ × ℕ))),
      (∀ st ∈ raw, HasFullRowRank k st.2) →
      ∀ st ∈ raw, ∃ st' ∈ raw.eraseDupsBy (sameState k cap),
        st'.1 = st.1 ∧
        BinSystem.solSet (st'.2.map (toBinEq k)) = BinSystem.solSet (st.2.map (toBinEq k)) := by
    intro raw hraw st hst
    obtain ⟨st', hst', heq | hsame⟩ :=
      List.exists_mem_eraseDupsBy (r := sameState k cap) hst
    · subst heq; exact ⟨st, hst', rfl, rfl⟩
    · have hst'_fr := hraw st' ((List.eraseDupsBy_sublist raw).subset hst')
      have hst_fr := hraw st hst
      simp only [sameState, Bool.and_eq_true, beq_iff_eq,
        sameSolSet_iff hst_fr hst'_fr hcap1 hcap2] at hsame
      exact ⟨st', hst', hsame.1.symm, hsame.2.symm⟩
  intro steps
  induction steps with
  | zero =>
    intro _
    simp only [dpTableExec, List.range_zero, List.foldl_nil]
    set outS := (List.range D.arcs.length).filter fun a =>
      (D.arcs.getD a ((0, 0), 0)).1.1 == D.source
    have houtS_mem : ∀ a : ℕ, a ∈ outS ↔
        ∃ ha : a < D.arcs.length, (⟨a, ha⟩ : Fin D.arcs.length) ∈ ord.topCut 1 := by
      intro a
      rw [ord.topCut_one]
      simp only [outS, List.mem_filter, List.mem_range, beq_iff_eq, StDAG.mem_outArcs,
        Fin.ext_iff, FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val]
      constructor
      · rintro ⟨ha, hsrc⟩
        rw [List.getD_eq_getElem _ _ ha] at hsrc; exact ⟨ha, hsrc⟩
      · rintro ⟨ha, hsrc⟩
        exact ⟨ha, by rw [List.getD_eq_getElem _ _ ha]; exact hsrc⟩
    have houtS_card : outS.length = Fintype.card (ord.topCut 1) := by
      have hnd : outS.Nodup := List.nodup_range.filter _
      rw [← List.toFinset_card_of_nodup hnd, Fintype.card_coe]
      refine Finset.card_bij (fun a ha => ⟨a, ((houtS_mem a).1 (List.mem_toFinset.1 ha)).1⟩)
        (fun a ha => ((houtS_mem a).1 (List.mem_toFinset.1 ha)).2)
        (fun _ _ _ _ h => congrArg Fin.val h)
        (fun a ha => ⟨a.val, List.mem_toFinset.2 ((houtS_mem a.val).2 ⟨a.isLt, ha⟩), Fin.ext rfl⟩)
    by_cases hgt : k < outS.length
    · have hinit_nil : dpInitExec D k cap = [] := by
        unfold dpInitExec; dsimp only
        split_ifs with h
        · rfl
        · exact absurd hgt h
      rw [hinit_nil]
      refine ⟨fun _ h => (by cases h), fun g S hmem => ?_⟩
      exfalso
      have hle := Fintype.card_le_of_surjective g.toFun g.surjective
      rw [Fintype.card_fin, ← houtS_card] at hle
      omega
    · have hle_k : outS.length ≤ k := by omega
      have hcap_out : outS.length ^ k ≤ cap := (Nat.pow_le_pow_left hle_k k).trans hcap_kk
      let initEq : ℕ × ℕ := (2 ^ k - 1, D.totalFlowNat)
      let raw := (allTuples outS k cap).flatMap fun g =>
        if outS.all fun a => g.contains a then
          let eqs := outS.map fun a => (arcMask k g a, (D.arcs.getD a ((0, 0), 0)).2)
          match addEqs k cap [initEq] eqs with
          | some L => [(g, L)]
          | none => []
        else []
      have hinit_eq : dpInitExec D k cap =
          (raw.eraseDupsBy (sameState k cap)).take (cap * cap) := by
        unfold dpInitExec; dsimp only
        split_ifs with h
        · exact absurd h hgt
        · rfl
      have htot_eq : D.totalFlowNat = f.totalFlow := (D.totalFlow_toStFlow hval).symm
      have hraw_sound : ∀ st ∈ raw, HasFullRowRank k st.2 ∧ st.2.length ≤ k ∧
          ∃ g : Routing G ord 1 k,
            st.1 = routingToList g ∧
            (g, BinSystem.solSet (st.2.map (toBinEq k))) ∈ dpTable G ord f k 1 := by
        intro st hst
        simp only [raw, List.mem_flatMap] at hst
        obtain ⟨gl, hgl_mem, hst'⟩ := hst
        split_ifs at hst' with hsurj
        · obtain ⟨hgl_len, hgl_in⟩ := (mem_allTuples_iff hcap0 hcap_out gl).1 hgl_mem
          let eqs := outS.map fun a => (arcMask k gl a, (D.arcs.getD a ((0, 0), 0)).2)
          have hadd := addEqs_correct hcap1 hcap2 [initEq] (initEq_fullRowRank hk _) eqs
          cases hres : addEqs k cap [initEq] eqs with
          | none =>
            rw [hres] at hst'
            simp at hst'
          | some L =>
            rw [hres] at hadd
            rw [hres] at hst'
            simp only [List.mem_singleton] at hst'
            subst hst'
            obtain ⟨hLfr, hLlen, hLsol⟩ := hadd
            have hgl_cut : ∀ j : Fin k, ∃ ha : gl[j.val]'(by omega) < D.arcs.length,
                (⟨gl[j.val]'(by omega), ha⟩ : Fin D.arcs.length) ∈ ord.topCut 1 := fun j =>
              (houtS_mem _).1 (hgl_in _ (List.getElem_mem _))
            let g : Routing G ord 1 k :=
              { toFun := fun j => ⟨⟨gl[j.val]'(by omega), (hgl_cut j).1⟩, (hgl_cut j).2⟩
                surjective := fun ⟨a, ha⟩ => by
                  have ha_out : a.val ∈ outS := (houtS_mem a.val).2 ⟨a.isLt, ha⟩
                  have hmem_gl : a.val ∈ gl := by
                    have := (List.all_eq_true.1 hsurj) a.val ha_out
                    simpa [List.contains_eq_mem] using this
                  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.1 hmem_gl
                  exact ⟨⟨j, by omega⟩, Subtype.ext (Fin.ext hget)⟩ }
            have hg_list : gl = routingToList g := by
              refine List.ext_getElem (by simp [routingToList, hgl_len]) fun j hj1 hj2 => ?_
              simp [routingToList, g]
            have hsol_eq : BinSystem.solSet (L.map (toBinEq k)) =
                initConstraintSet f k ∩ vertexConstraintSet ord f G.s g := by
              rw [hLsol, initEq_solSet, htot_eq]
              ext w
              simp only [Set.mem_inter_iff, mem_initConstraintSet, mem_vertexConstraintSet,
                Set.mem_ofPred_eq, and_congr_right_iff]
              intro _
              constructor
              · intro hw a ha
                have ha_out : a.val ∈ outS := (houtS_mem a.val).2 ⟨a.isLt, ord.topCut_one ▸ ha⟩
                have hwe := hw (arcMask k gl a.val, (D.arcs.getD a.val ((0, 0), 0)).2)
                  (List.mem_map.2 ⟨a.val, ha_out, rfl⟩)
                have heq_b : toBinEq k (arcMask k gl a.val, (D.arcs.getD a.val ((0, 0), 0)).2) =
                    routingArcEq ord f g a := by
                  ext j
                  · simp [toBinEq_mask, routingArcEq_mask, testBit_arcMask gl hgl_len a.val j,
                      g, Fin.ext_iff]
                  · simp only [toBinEq_rhs, routingArcEq_rhs, f, FlowDAG.toStFlow_val]
                    rw [List.getD_eq_getElem _ _ a.isLt]
                rwa [← heq_b]
              · intro hw e he
                obtain ⟨a, ha_out, rfl⟩ := List.mem_map.1 he
                obtain ⟨ha_lt, ha_cut⟩ := (houtS_mem a).1 ha_out
                have hwa := hw ⟨a, ha_lt⟩ (ord.topCut_one ▸ ha_cut)
                have heq_b : toBinEq k (arcMask k gl a, (D.arcs.getD a ((0, 0), 0)).2) =
                    routingArcEq ord f g ⟨a, ha_lt⟩ := by
                  ext j
                  · simp [toBinEq_mask, routingArcEq_mask, testBit_arcMask gl hgl_len a j,
                      g, Fin.ext_iff]
                  · simp only [toBinEq_rhs, routingArcEq_rhs, f, FlowDAG.toStFlow_val]
                    rw [List.getD_eq_getElem _ _ ha_lt]
                rwa [heq_b]
            refine ⟨hLfr, hLlen, g, hg_list, ?_⟩
            exact (mem_dpTable_one ord f k g _).2 ⟨hsol_eq, solSet_nonempty_of_fullRowRank hLfr⟩
        · simp at hst'
      have htake_eq : (raw.eraseDupsBy (sameState k cap)).take (cap * cap) =
          raw.eraseDupsBy (sameState k cap) :=
        List.take_of_length_le (hdedup_take 1 raw fun st hst =>
          let ⟨hfr, _, hg⟩ := hraw_sound st hst; ⟨hfr, hg⟩)
      rw [hinit_eq, htake_eq]
      constructor
      · intro st hst
        exact hraw_sound st ((List.eraseDupsBy_sublist raw).subset hst)
      · intro g S hmem
        obtain ⟨hS_eq, hS_ne⟩ := (mem_dpTable_one ord f k g S).1 hmem
        let gl := routingToList g
        have hgl_len : gl.length = k := by simp [gl, routingToList]
        have hgl_in : ∀ a ∈ gl, a ∈ outS := by
          intro a ha
          obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
          exact (houtS_mem _).2 ⟨(g.toFun j).val.isLt, (g.toFun j).property⟩
        have hgl_mem : gl ∈ allTuples outS k cap :=
          (mem_allTuples_iff hcap0 hcap_out gl).2 ⟨hgl_len, hgl_in⟩
        have hsurj : (outS.all fun a => gl.contains a) = true := by
          simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq]
          intro a ha
          obtain ⟨ha_lt, ha_cut⟩ := (houtS_mem a).1 ha
          obtain ⟨j, hj⟩ := g.surjective ⟨⟨a, ha_lt⟩, ha_cut⟩
          exact List.mem_map.2 ⟨j, List.mem_finRange j, congrArg (fun x => x.val.val) hj⟩
        let eqs := outS.map fun a => (arcMask k gl a, (D.arcs.getD a ((0, 0), 0)).2)
        have hadd := addEqs_correct hcap1 hcap2 [initEq] (initEq_fullRowRank hk _) eqs
        have hinter_eq : BinSystem.solSet ([initEq].map (toBinEq k)) ∩
            {w | ∀ e ∈ eqs, (toBinEq k e).Satisfies w} = S := by
          rw [hS_eq, initEq_solSet, htot_eq]
          ext w
          simp only [Set.mem_inter_iff, mem_initConstraintSet, mem_vertexConstraintSet,
            Set.mem_ofPred_eq, and_congr_right_iff]
          intro _
          constructor
          · intro hw a ha
            have ha_out : a.val ∈ outS := (houtS_mem a.val).2 ⟨a.isLt, ord.topCut_one ▸ ha⟩
            have hwe := hw (arcMask k gl a.val, (D.arcs.getD a.val ((0, 0), 0)).2)
              (List.mem_map.2 ⟨a.val, ha_out, rfl⟩)
            have heq_b : toBinEq k (arcMask k gl a.val, (D.arcs.getD a.val ((0, 0), 0)).2) =
                routingArcEq ord f g a := by
              ext j
              · simp only [toBinEq_mask, routingArcEq_mask]
                rw [testBit_arcMask gl hgl_len a.val j]
                simp [gl, routingToList, Fin.ext_iff]
              · simp only [toBinEq_rhs, routingArcEq_rhs, f, FlowDAG.toStFlow_val]
                rw [List.getD_eq_getElem _ _ a.isLt]
            rwa [← heq_b]
          · intro hw e he
            obtain ⟨a, ha_out, rfl⟩ := List.mem_map.1 he
            obtain ⟨ha_lt, ha_cut⟩ := (houtS_mem a).1 ha_out
            have hwa := hw ⟨a, ha_lt⟩ (ord.topCut_one ▸ ha_cut)
            have heq_b : toBinEq k (arcMask k gl a, (D.arcs.getD a ((0, 0), 0)).2) =
                routingArcEq ord f g ⟨a, ha_lt⟩ := by
              ext j
              · simp only [toBinEq_mask, routingArcEq_mask]
                rw [testBit_arcMask gl hgl_len a j]
                simp [gl, routingToList, Fin.ext_iff]
              · simp only [toBinEq_rhs, routingArcEq_rhs, f, FlowDAG.toStFlow_val]
                rw [List.getD_eq_getElem _ _ ha_lt]
            rwa [heq_b]
        cases hres : addEqs k cap [initEq] eqs with
        | none =>
          rw [hres, hinter_eq] at hadd
          exact absurd hadd hS_ne.ne_empty
        | some L =>
          rw [hres, hinter_eq] at hadd
          have hmem_raw : (gl, L) ∈ raw := by
            simp only [raw, List.mem_flatMap]
            refine ⟨gl, hgl_mem, ?_⟩
            rw [hsurj]
            simp only [↓reduceIte]
            rw [hres]
            simp
          obtain ⟨st', hst', hst1, hst2⟩ :=
            hdedup_complete raw (fun st h => (hraw_sound st h).1) (gl, L) hmem_raw
          exact ⟨st', hst', hst1, hst2.trans hadd.2.2⟩
  | succ steps ih =>
    intro hlt
    obtain ⟨ih_sound, ih_complete⟩ := ih (by omega)
    have hstep_eq : dpTableExec D (kahnOrder D) k cap (steps + 1) =
        dpStepExec D k cap (dpTableExec D (kahnOrder D) k cap steps)
          ((kahnOrder D).getD (steps + 1) 0) := by
      simp [dpTableExec, List.range_succ, List.foldl_append]
    rw [hstep_eq]
    have hkl : (kahnOrder D).length = D.numVerts := kahnOrder_length hval
    have hget_v : (kahnOrder D).getD (steps + 1) 0 =
        (ord.vertex ⟨steps + 1, by simpa using (show steps + 1 < D.numVerts by omega)⟩).val := by
      rw [List.getD_eq_getElem _ _ (by omega), kahnTopOrder_vertex_val]
    set v : Fin D.numVerts :=
      ord.vertex ⟨steps + 1, by simpa using (show steps + 1 < D.numVerts by omega)⟩
    rw [hget_v]
    set T := dpTableExec D (kahnOrder D) k cap steps
    set inV := (List.range D.arcs.length).filter fun a => (D.arcs.getD a ((0, 0), 0)).1.2 == v.val
    set outV := (List.range D.arcs.length).filter fun a => (D.arcs.getD a ((0, 0), 0)).1.1 == v.val
    have hinV_mem : ∀ a : ℕ, a ∈ inV ↔
        ∃ ha : a < D.arcs.length, (⟨a, ha⟩ : Fin D.arcs.length) ∈ G.inArcs v := by
      intro a
      simp only [inV, List.mem_filter, List.mem_range, beq_iff_eq, StDAG.mem_inArcs,
        Fin.ext_iff, G, FlowDAG.toStDAG_tgt_val]
      constructor
      · rintro ⟨ha, htgt⟩; rw [List.getD_eq_getElem _ _ ha] at htgt; exact ⟨ha, htgt⟩
      · rintro ⟨ha, htgt⟩; exact ⟨ha, by rw [List.getD_eq_getElem _ _ ha]; exact htgt⟩
    have houtV_mem : ∀ a : ℕ, a ∈ outV ↔
        ∃ ha : a < D.arcs.length, (⟨a, ha⟩ : Fin D.arcs.length) ∈ G.outArcs v := by
      intro a
      simp only [outV, List.mem_filter, List.mem_range, beq_iff_eq, StDAG.mem_outArcs,
        Fin.ext_iff, G, FlowDAG.toStDAG_src_val]
      constructor
      · rintro ⟨ha, hsrc⟩; rw [List.getD_eq_getElem _ _ ha] at hsrc; exact ⟨ha, hsrc⟩
      · rintro ⟨ha, hsrc⟩; exact ⟨ha, by rw [List.getD_eq_getElem _ _ ha]; exact hsrc⟩
    have houtV_card : outV.length = (G.outArcs v).card := by
      have hnd : outV.Nodup := List.nodup_range.filter _
      rw [← List.toFinset_card_of_nodup hnd]
      refine Finset.card_bij (fun a ha => ⟨a, ((houtV_mem a).1 (List.mem_toFinset.1 ha)).1⟩)
        (fun a ha => ((houtV_mem a).1 (List.mem_toFinset.1 ha)).2)
        (fun _ _ _ _ h => congrArg Fin.val h)
        (fun a ha => ⟨a.val, List.mem_toFinset.2 ((houtV_mem a.val).2 ⟨a.isLt, ha⟩), Fin.ext rfl⟩)
    have hstage_lt : steps + 2 < Fintype.card (Fin D.numVerts) := by simpa using hlt
    by_cases hgt : k < outV.length
    · have hnil : dpStepExec D k cap T v.val = [] := by
        unfold dpStepExec; dsimp only
        split_ifs with h
        · rfl
        · exact absurd hgt h
      rw [hnil]
      refine ⟨fun _ h => (by cases h), fun g' S' hmem => ?_⟩
      exfalso
      have hout_sub : ∀ a ∈ G.outArcs v, a ∈ ord.topCut (steps + 2) := fun a ha => by
        rw [ord.mem_topCut]
        have hsrc : (ord.ord ((D.toStDAG hval).src a)).val = steps + 1 := by
          change (ord.ord (G.src a)).val = steps + 1
          rw [StDAG.mem_outArcs.1 ha, ord.ord_vertex]
        have hlt_a : (ord.ord ((D.toStDAG hval).src a)).val <
            (ord.ord ((D.toStDAG hval).tgt a)).val := ord.lt_of_arc a
        exact ⟨by omega, by omega⟩
      have hsurj_le := Fintype.card_le_of_surjective g'.toFun g'.surjective
      have hle_k : outV.length ≤ k := by
        rw [houtV_card]
        exact (Finset.card_le_card hout_sub).trans
          (by simpa only [Fintype.card_coe, Fintype.card_fin] using hsurj_le)
      omega
    · have hle_k : outV.length ≤ k := by omega
      let raw := T.flatMap fun st =>
        let g := st.1
        let L := st.2
        let enterIdx := (List.range k).filter fun j => inV.contains (g.getD j D.arcs.length)
        (allTuples outV enterIdx.length cap).flatMap fun assign =>
          if outV.all fun a => assign.contains a then
            let g' := (List.range k).map fun j =>
              if enterIdx.contains j then assign.getD (enterIdx.idxOf j) 0 else g.getD j 0
            let eqs := outV.map fun a => (arcMask k g' a, (D.arcs.getD a ((0, 0), 0)).2)
            match addEqs k cap L eqs with
            | some L' => [(g', L')]
            | none => []
          else []
      have hstep_raw : dpStepExec D k cap T v.val =
          (raw.eraseDupsBy (sameState k cap)).take (cap * cap) := by
        unfold dpStepExec; dsimp only
        split_ifs with h
        · exact absurd h hgt
        · rfl
      have hraw_sound : ∀ st' ∈ raw, HasFullRowRank k st'.2 ∧ st'.2.length ≤ k ∧
          ∃ g' : Routing G ord (steps + 2) k,
            st'.1 = routingToList g' ∧
            (g', BinSystem.solSet (st'.2.map (toBinEq k))) ∈ dpTable G ord f k (steps + 2) := by
        intro st' hst'
        simp only [raw, List.mem_flatMap] at hst'
        obtain ⟨st, hstT, assign, hassign, hst''⟩ := hst'
        obtain ⟨hLfr, _, g, hg_list, hg_tab⟩ := ih_sound st hstT
        set enterIdx := (List.range k).filter fun j => inV.contains (st.1.getD j D.arcs.length)
        have hent_le : enterIdx.length ≤ k := (List.length_filter_le _ _).trans (by simp)
        have hcap_ent : outV.length ^ enterIdx.length ≤ cap := by
          rcases Nat.eq_zero_or_pos outV.length with h0 | hpos
          · cases enterIdx.length with
            | zero => simp only [pow_zero]; exact hcap0
            | succ _ => simp [h0]
          · exact ((Nat.pow_le_pow_right hpos hent_le).trans (Nat.pow_le_pow_left hle_k k)).trans
              hcap_kk
        obtain ⟨hass_len, hass_in⟩ := (mem_allTuples_iff hcap0 hcap_ent assign).1 hassign
        split_ifs at hst'' with hsurj
        · let g'l := (List.range k).map fun j =>
            if enterIdx.contains j then assign.getD (enterIdx.idxOf j) 0 else st.1.getD j 0
          let eqs := outV.map fun a => (arcMask k g'l a, (D.arcs.getD a ((0, 0), 0)).2)
          have hadd := addEqs_correct hcap1 hcap2 st.2 hLfr eqs
          cases hres : addEqs k cap st.2 eqs with
          | none =>
            rw [hres] at hst''
            simp at hst''
          | some L' =>
            rw [hres] at hadd
            rw [hres] at hst''
            simp only [List.mem_singleton] at hst''
            subst hst''
            obtain ⟨hL'fr, hL'len, hL'sol⟩ := hadd
            have hent_iff : ∀ j : Fin k, j.val ∈ enterIdx ↔ G.tgt (g.toFun j).val = v := fun j => by
              simp only [enterIdx, List.mem_filter, List.mem_range, j.isLt, true_and,
                List.contains_eq_mem, decide_eq_true_eq, hinV_mem]
              have hget : st.1.getD j.val D.arcs.length = (g.toFun j).val.val := by
                rw [hg_list, List.getD_eq_getElem _ _ (by simp [routingToList])]
                simp [routingToList]
              rw [hget]
              constructor
              · rintro ⟨_, hin⟩; exact StDAG.mem_inArcs.1 hin
              · intro htgt; exact ⟨(g.toFun j).val.isLt, StDAG.mem_inArcs.2 htgt⟩
            have hg'l_len : g'l.length = k := by simp [g'l]
            have hg'l_cut : ∀ j : Fin k, ∃ ha : g'l[j.val]'(by omega) < D.arcs.length,
                (⟨g'l[j.val]'(by omega), ha⟩ : Fin D.arcs.length) ∈ ord.topCut (steps + 2) := by
              intro j
              by_cases hj : j.val ∈ enterIdx
              · have hidx_lt : enterIdx.idxOf j.val < assign.length := by
                  rw [hass_len]; exact List.idxOf_lt_length_of_mem hj
                have hg'j : g'l[j.val]'(by omega) = assign[enterIdx.idxOf j.val] := by
                  simp only [g'l, List.getElem_map, List.getElem_range, List.contains_eq_mem,
                    hj, decide_true, ↓reduceIte]
                  exact List.getD_eq_getElem _ _ hidx_lt
                obtain ⟨ha_lt, ha_out⟩ := (houtV_mem _).1 (hass_in _ (List.getElem_mem _))
                refine ⟨hg'j ▸ ha_lt, ?_⟩
                have hfin : (⟨g'l[j.val]'(by omega), hg'j ▸ ha_lt⟩ : Fin D.arcs.length) =
                    ⟨assign[enterIdx.idxOf j.val], ha_lt⟩ := Fin.ext hg'j
                rw [hfin, ord.mem_topCut]
                have hsrc : (ord.ord ((D.toStDAG hval).src
                    ⟨assign[enterIdx.idxOf j.val], ha_lt⟩)).val = steps + 1 := by
                  change (ord.ord (G.src _)).val = steps + 1
                  rw [StDAG.mem_outArcs.1 ha_out, ord.ord_vertex]
                have hlt_a : (ord.ord ((D.toStDAG hval).src
                    ⟨assign[enterIdx.idxOf j.val], ha_lt⟩)).val <
                    (ord.ord ((D.toStDAG hval).tgt
                      ⟨assign[enterIdx.idxOf j.val], ha_lt⟩)).val := ord.lt_of_arc _
                exact ⟨by omega, by omega⟩
              · have hget : st.1.getD j.val 0 = (g.toFun j).val.val := by
                  rw [hg_list, List.getD_eq_getElem _ _ (by simp [routingToList])]
                  simp [routingToList]
                have hg'j : g'l[j.val]'(by omega) = (g.toFun j).val.val := by
                  simp only [g'l, List.getElem_map, List.getElem_range, List.contains_eq_mem,
                    hj, decide_false, Bool.false_eq_true, ↓reduceIte, hget]
                refine ⟨hg'j ▸ (g.toFun j).val.isLt, ?_⟩
                have hfin : (⟨g'l[j.val]'(by omega), hg'j ▸ (g.toFun j).val.isLt⟩ :
                    Fin D.arcs.length) = (g.toFun j).val := Fin.ext hg'j
                rw [hfin, ord.mem_topCut]
                obtain ⟨hcut_s, hcut_t⟩ := ord.mem_topCut.1 (g.toFun j).property
                have hne_tgt : G.tgt (g.toFun j).val ≠ v := fun h => hj ((hent_iff j).2 h)
                have hne_ord : (ord.ord ((D.toStDAG hval).tgt (g.toFun j).val)).val ≠ steps + 1 :=
                  fun h => hne_tgt (ord.ord.injective (by rw [ord.ord_vertex]; exact Fin.ext h))
                exact ⟨by omega, by omega⟩
            let g' : Routing G ord (steps + 2) k :=
              { toFun := fun j => ⟨⟨g'l[j.val]'(by omega), (hg'l_cut j).1⟩, (hg'l_cut j).2⟩
                surjective := fun ⟨a, ha⟩ => by
                  by_cases hsrc : G.src a = v
                  · have ha_out : a.val ∈ outV :=
                      (houtV_mem a.val).2 ⟨a.isLt, StDAG.mem_outArcs.2 hsrc⟩
                    have hmem_a : a.val ∈ assign := by
                      have := (List.all_eq_true.1 hsurj) a.val ha_out
                      simpa [List.contains_eq_mem] using this
                    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hmem_a
                    have hidx_ent : idx < enterIdx.length := by omega
                    set jv := enterIdx[idx]
                    have hjv_mem : jv ∈ enterIdx := List.getElem_mem _
                    have hjv_lt : jv < k := List.mem_range.1 (List.mem_filter.1 hjv_mem).1
                    refine ⟨⟨jv, hjv_lt⟩, Subtype.ext (Fin.ext ?_)⟩
                    have hnd_ent : enterIdx.Nodup := List.nodup_range.filter _
                    have hidx_of : enterIdx.idxOf jv = idx :=
                      list_idxOf_getElem hnd_ent idx hidx_ent
                    simp only [g'l, List.getElem_map, List.getElem_range, List.contains_eq_mem,
                      hjv_mem, decide_true, ↓reduceIte, hidx_of, List.getD_eq_getElem _ _ hidx,
                      hget]
                  · have ha_cut1 : a ∈ ord.topCut (steps + 1) := by
                      obtain ⟨hcut_s, hcut_t⟩ := ord.mem_topCut.1 ha
                      have hne_ord : (ord.ord ((D.toStDAG hval).src a)).val ≠ steps + 1 := fun h =>
                        hsrc (ord.ord.injective (by rw [ord.ord_vertex]; exact Fin.ext h))
                      exact ord.mem_topCut.2 ⟨by omega, by omega⟩
                    obtain ⟨j, hj⟩ := g.surjective ⟨a, ha_cut1⟩
                    have hnot_ent : j.val ∉ enterIdx := by
                      intro hmem
                      have htgt := (hent_iff j).1 hmem
                      have ha_eq : (g.toFun j).val = a := congrArg Subtype.val hj
                      have ha_tgt : G.tgt a = v := by rw [← ha_eq]; exact htgt
                      have hord_t : (ord.ord ((D.toStDAG hval).tgt a)).val = steps + 1 := by
                        change (ord.ord (G.tgt a)).val = steps + 1
                        rw [ha_tgt, ord.ord_vertex]
                      obtain ⟨_, hcut_t⟩ := ord.mem_topCut.1 ha
                      omega
                    refine ⟨j, Subtype.ext (Fin.ext ?_)⟩
                    have hget : st.1.getD j.val 0 = (g.toFun j).val.val := by
                      rw [hg_list, List.getD_eq_getElem _ _ (by simp [routingToList])]
                      simp [routingToList]
                    simp only [g'l, List.getElem_map, List.getElem_range, List.contains_eq_mem,
                      hnot_ent, decide_false, Bool.false_eq_true, ↓reduceIte, hget]
                    exact congrArg (fun x => x.val.val) hj }
            have hg'_list : g'l = routingToList g' := by
              refine List.ext_getElem (by simp [routingToList, hg'l_len]) fun j hj1 hj2 => ?_
              simp [routingToList, g']
            have hext :
                IsExtension ord (by simpa using (show steps + 1 < D.numVerts by omega)) g g' := by
              intro j
              by_cases hj : j.val ∈ enterIdx
              · have hsrc_eq : G.src (g'.toFun j).val = v := by
                  have hidx_lt : enterIdx.idxOf j.val < assign.length := by
                    rw [hass_len]; exact List.idxOf_lt_length_of_mem hj
                  have hget : (g'.toFun j).val.val = assign[enterIdx.idxOf j.val] := by
                    simp only [g', g'l, List.getElem_map, List.getElem_range, List.contains_eq_mem,
                      hj, decide_true, ↓reduceIte]
                    exact List.getD_eq_getElem _ _ hidx_lt
                  obtain ⟨ha_lt, ha_out⟩ := (houtV_mem _).1 (hass_in _ (List.getElem_mem _))
                  have hfin : (g'.toFun j).val = ⟨assign[enterIdx.idxOf j.val], ha_lt⟩ :=
                    Fin.ext hget
                  rw [hfin]; exact StDAG.mem_outArcs.1 ha_out
                exact ⟨fun hne => absurd hsrc_eq hne, fun _ => (hent_iff j).1 hj⟩
              · have heq_arc : (g'.toFun j).val = (g.toFun j).val := by
                  apply Fin.ext
                  have hget : st.1.getD j.val 0 = (g.toFun j).val.val := by
                    rw [hg_list, List.getD_eq_getElem _ _ (by simp [routingToList])]
                    simp [routingToList]
                  simp only [g', g'l, List.getElem_map, List.getElem_range, List.contains_eq_mem,
                    hj, decide_false, Bool.false_eq_true, ↓reduceIte, hget]
                have hsrc_ne : G.src (g'.toFun j).val ≠ v := by
                  rw [heq_arc]
                  intro hs
                  have hord_s : (ord.ord ((D.toStDAG hval).src (g.toFun j).val)).val =
                      steps + 1 := by
                    change (ord.ord (G.src (g.toFun j).val)).val = steps + 1
                    rw [hs, ord.ord_vertex]
                  obtain ⟨hcut_s, _⟩ := ord.mem_topCut.1 (g.toFun j).property
                  omega
                exact ⟨fun _ => heq_arc, fun hs => absurd hs hsrc_ne⟩
            have hsol_eq : BinSystem.solSet (L'.map (toBinEq k)) =
                BinSystem.solSet (st.2.map (toBinEq k)) ∩ vertexConstraintSet ord f v g' := by
              rw [hL'sol]
              ext w
              simp only [Set.mem_inter_iff, mem_vertexConstraintSet, Set.mem_ofPred_eq,
                and_congr_right_iff]
              intro _
              constructor
              · intro hw a ha
                have ha_out : a.val ∈ outV := (houtV_mem a.val).2 ⟨a.isLt, ha⟩
                have hwe := hw (arcMask k g'l a.val, (D.arcs.getD a.val ((0, 0), 0)).2)
                  (List.mem_map.2 ⟨a.val, ha_out, rfl⟩)
                have heq_b : toBinEq k (arcMask k g'l a.val, (D.arcs.getD a.val ((0, 0), 0)).2) =
                    routingArcEq ord f g' a := by
                  ext j
                  · simp [toBinEq_mask, routingArcEq_mask, testBit_arcMask g'l hg'l_len a.val j,
                      g', Fin.ext_iff]
                  · simp only [toBinEq_rhs, routingArcEq_rhs, f, FlowDAG.toStFlow_val]
                    rw [List.getD_eq_getElem _ _ a.isLt]
                rwa [← heq_b]
              · intro hw e he
                obtain ⟨a, ha_out, rfl⟩ := List.mem_map.1 he
                obtain ⟨ha_lt, ha_outG⟩ := (houtV_mem a).1 ha_out
                have hwa := hw ⟨a, ha_lt⟩ ha_outG
                have heq_b : toBinEq k (arcMask k g'l a, (D.arcs.getD a ((0, 0), 0)).2) =
                    routingArcEq ord f g' ⟨a, ha_lt⟩ := by
                  ext j
                  · simp [toBinEq_mask, routingArcEq_mask, testBit_arcMask g'l hg'l_len a j,
                      g', Fin.ext_iff]
                  · simp only [toBinEq_rhs, routingArcEq_rhs, f, FlowDAG.toStFlow_val]
                    rw [List.getD_eq_getElem _ _ ha_lt]
                rwa [heq_b]
            refine ⟨hL'fr, hL'len, g', hg'_list, ?_⟩
            exact (mem_dpTable_succ_succ ord f k steps hstage_lt g' _).2
              ⟨g, BinSystem.solSet (st.2.map (toBinEq k)), hg_tab, hext, hsol_eq,
                solSet_nonempty_of_fullRowRank hL'fr⟩
        · simp at hst''
      have htake_eq : (raw.eraseDupsBy (sameState k cap)).take (cap * cap) =
          raw.eraseDupsBy (sameState k cap) :=
        List.take_of_length_le (hdedup_take (steps + 2) raw fun st' hst' =>
          let ⟨hfr, _, hg'⟩ := hraw_sound st' hst'; ⟨hfr, hg'⟩)
      rw [hstep_raw, htake_eq]
      constructor
      · intro st' hst'
        exact hraw_sound st' ((List.eraseDupsBy_sublist raw).subset hst')
      · intro g' S' hmem
        obtain ⟨g, S, hg_tab, hext, hS'_eq, hS'_ne⟩ :=
          (mem_dpTable_succ_succ ord f k steps hstage_lt g' S').1 hmem
        obtain ⟨st, hstT, hst1, hst2⟩ := ih_complete g S hg_tab
        obtain ⟨hLfr, _, _, _, _⟩ := ih_sound st hstT
        set enterIdx := (List.range k).filter fun j => inV.contains (st.1.getD j D.arcs.length)
        have hent_iff : ∀ j : Fin k, j.val ∈ enterIdx ↔ G.tgt (g.toFun j).val = v := fun j => by
          simp only [enterIdx, List.mem_filter, List.mem_range, j.isLt, true_and,
            List.contains_eq_mem, decide_eq_true_eq, hinV_mem]
          have hget : st.1.getD j.val D.arcs.length = (g.toFun j).val.val := by
            rw [hst1, List.getD_eq_getElem _ _ (by simp [routingToList])]
            simp [routingToList]
          rw [hget]
          constructor
          · rintro ⟨_, hin⟩; exact StDAG.mem_inArcs.1 hin
          · intro htgt; exact ⟨(g.toFun j).val.isLt, StDAG.mem_inArcs.2 htgt⟩
        have hent_src : ∀ j : Fin k, j.val ∈ enterIdx ↔ G.src (g'.toFun j).val = v := fun j => by
          rw [hent_iff j]
          constructor
          · intro htgt
            by_contra hne
            have heq := (hext j).1 hne
            have hord_t : (ord.ord (G.tgt (g'.toFun j).val)).val = steps + 1 := by
              rw [heq, htgt, ord.ord_vertex]
            obtain ⟨_, hcut_t⟩ := ord.mem_topCut.1 (g'.toFun j).property
            rw [hord_t] at hcut_t
            omega
          · exact (hext j).2
        let assign : List ℕ := enterIdx.map fun j => (routingToList g').getD j 0
        have hent_le : enterIdx.length ≤ k := (List.length_filter_le _ _).trans (by simp)
        have hcap_ent : outV.length ^ enterIdx.length ≤ cap := by
          rcases Nat.eq_zero_or_pos outV.length with h0 | hpos
          · cases enterIdx.length with
            | zero => simp only [pow_zero]; exact hcap0
            | succ _ => simp [h0]
          · exact ((Nat.pow_le_pow_right hpos hent_le).trans (Nat.pow_le_pow_left hle_k k)).trans
              hcap_kk
        have hass_mem : assign ∈ allTuples outV enterIdx.length cap := by
          refine (mem_allTuples_iff hcap0 hcap_ent assign).2 ⟨by simp [assign], fun a ha => ?_⟩
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
          have hj_lt : j < k := List.mem_range.1 (List.mem_filter.1 hj).1
          have hget : (routingToList g').getD j 0 = (g'.toFun ⟨j, hj_lt⟩).val.val := by
            rw [List.getD_eq_getElem _ _
              (by simp only [routingToList, List.length_map, List.length_finRange]; exact hj_lt)]
            simp [routingToList]
          rw [hget]
          exact (houtV_mem _).2 ⟨(g'.toFun ⟨j, hj_lt⟩).val.isLt,
            StDAG.mem_outArcs.2 ((hent_src ⟨j, hj_lt⟩).1 hj)⟩
        have hsurj : (outV.all fun a => assign.contains a) = true := by
          simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq]
          intro a ha
          obtain ⟨ha_lt, ha_out⟩ := (houtV_mem a).1 ha
          have ha_cut2 : (⟨a, ha_lt⟩ : Fin D.arcs.length) ∈ ord.topCut (steps + 2) := by
            rw [ord.mem_topCut]
            have hsrc : (ord.ord ((D.toStDAG hval).src ⟨a, ha_lt⟩)).val = steps + 1 := by
              change (ord.ord (G.src ⟨a, ha_lt⟩)).val = steps + 1
              rw [StDAG.mem_outArcs.1 ha_out, ord.ord_vertex]
            have hlt_a : (ord.ord ((D.toStDAG hval).src ⟨a, ha_lt⟩)).val <
                (ord.ord ((D.toStDAG hval).tgt ⟨a, ha_lt⟩)).val := ord.lt_of_arc ⟨a, ha_lt⟩
            exact ⟨by omega, by omega⟩
          obtain ⟨j, hj⟩ := g'.surjective ⟨⟨a, ha_lt⟩, ha_cut2⟩
          have hj_ent : j.val ∈ enterIdx := (hent_src j).2 (by
            rw [congrArg Subtype.val hj]; exact StDAG.mem_outArcs.1 ha_out)
          refine List.mem_map.2 ⟨j.val, hj_ent, ?_⟩
          rw [List.getD_eq_getElem _ _ (by simp [routingToList])]
          simp [routingToList, congrArg (fun x => x.val.val) hj]
        have hg'l_eq : ((List.range k).map fun j =>
            if enterIdx.contains j then assign.getD (enterIdx.idxOf j) 0 else st.1.getD j 0) =
            routingToList g' := by
          refine List.ext_getElem (by simp [routingToList]) fun j hj1 hj2 => ?_
          have hj_lt : j < k := by simpa using hj1
          simp only [List.getElem_map, List.getElem_range, List.contains_eq_mem, routingToList,
            List.getElem_finRange]
          by_cases hj : j ∈ enterIdx
          · simp only [hj, decide_true, ↓reduceIte]
            have hidx_lt : enterIdx.idxOf j < assign.length := by
              simp [assign, List.idxOf_lt_length_of_mem hj]
            rw [List.getD_eq_getElem _ _ hidx_lt]
            simp only [assign, List.getElem_map, List.getElem_idxOf]
            rw [List.getD_eq_getElem _ _
              (by simp only [routingToList, List.length_map, List.length_finRange]; exact hj_lt)]
            simp [routingToList]
          · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hget : st.1.getD j 0 = (g.toFun ⟨j, hj_lt⟩).val.val := by
              rw [hst1, List.getD_eq_getElem _ _
                (by simp only [routingToList, List.length_map, List.length_finRange]; exact hj_lt)]
              simp [routingToList]
            rw [hget]
            have hsrc_ne : G.src (g'.toFun ⟨j, hj_lt⟩).val ≠ v := fun h =>
              hj ((hent_src ⟨j, hj_lt⟩).2 h)
            exact (congrArg Fin.val ((hext ⟨j, hj_lt⟩).1 hsrc_ne)).symm
        let eqs := outV.map fun a => (arcMask k (routingToList g') a, (D.arcs.getD a ((0, 0), 0)).2)
        have hadd := addEqs_correct hcap1 hcap2 st.2 hLfr eqs
        have hinter_eq : BinSystem.solSet (st.2.map (toBinEq k)) ∩
            {w | ∀ e ∈ eqs, (toBinEq k e).Satisfies w} = S' := by
          rw [hS'_eq, hst2]
          ext w
          simp only [Set.mem_inter_iff, mem_vertexConstraintSet, Set.mem_ofPred_eq,
            and_congr_right_iff]
          intro _
          constructor
          · intro hw a ha
            have ha_out : a.val ∈ outV := (houtV_mem a.val).2 ⟨a.isLt, ha⟩
            have hwe := hw (arcMask k (routingToList g') a.val, (D.arcs.getD a.val ((0, 0), 0)).2)
              (List.mem_map.2 ⟨a.val, ha_out, rfl⟩)
            have heq_b : toBinEq k (arcMask k (routingToList g') a.val,
                (D.arcs.getD a.val ((0, 0), 0)).2) = routingArcEq ord f g' a := by
              ext j
              · simp only [toBinEq_mask, routingArcEq_mask]
                rw [testBit_arcMask (routingToList g') (by simp [routingToList]) a.val j]
                simp [routingToList, Fin.ext_iff]
              · simp only [toBinEq_rhs, routingArcEq_rhs, f, FlowDAG.toStFlow_val]
                rw [List.getD_eq_getElem _ _ a.isLt]
            rwa [← heq_b]
          · intro hw e he
            obtain ⟨a, ha_out, rfl⟩ := List.mem_map.1 he
            obtain ⟨ha_lt, ha_outG⟩ := (houtV_mem a).1 ha_out
            have hwa := hw ⟨a, ha_lt⟩ ha_outG
            have heq_b : toBinEq k (arcMask k (routingToList g') a, (D.arcs.getD a ((0, 0), 0)).2) =
                routingArcEq ord f g' ⟨a, ha_lt⟩ := by
              ext j
              · simp only [toBinEq_mask, routingArcEq_mask]
                rw [testBit_arcMask (routingToList g') (by simp [routingToList]) a j]
                simp [routingToList, Fin.ext_iff]
              · simp only [toBinEq_rhs, routingArcEq_rhs, f, FlowDAG.toStFlow_val]
                rw [List.getD_eq_getElem _ _ ha_lt]
            rwa [heq_b]
        cases hres : addEqs k cap st.2 eqs with
        | none =>
          rw [hres, hinter_eq] at hadd
          exact absurd hadd hS'_ne.ne_empty
        | some L' =>
          rw [hres, hinter_eq] at hadd
          have hmem_raw : (routingToList g', L') ∈ raw := by
            simp only [raw, List.mem_flatMap]
            refine ⟨st, hstT, assign, hass_mem, ?_⟩
            rw [hsurj]
            simp only [↓reduceIte]
            change (routingToList g', L') ∈ match addEqs k cap st.2 (outV.map fun a =>
              (arcMask k ((List.range k).map fun j =>
                if enterIdx.contains j then assign.getD (enterIdx.idxOf j) 0 else st.1.getD j 0) a,
                (D.arcs.getD a ((0, 0), 0)).2)) with
              | some L' => [((List.range k).map fun j =>
                  if enterIdx.contains j then assign.getD (enterIdx.idxOf j) 0
                  else st.1.getD j 0, L')]
              | none => []
            rw [hg'l_eq]
            change (routingToList g', L') ∈ match addEqs k cap st.2 eqs with
              | some L' => [(routingToList g', L')]
              | none => []
            rw [hres]
            simp
          obtain ⟨st', hst', hst'1, hst'2⟩ :=
            hdedup_complete raw (fun x hx => (hraw_sound x hx).1) (routingToList g', L') hmem_raw
          exact ⟨st', hst', hst'1, hst'2.trans hadd.2.2⟩

end Papers.arxiv_1706_07851
