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

public import Papers.arxiv_1706_01508.NiceTreeDecomp
public import Papers.arxiv_1706_01508.TDGraph

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Star-Mesh Reduction of Bounded-Treewidth Graphs (`lem:kplusone_transform`,
`thm:reduction_algorithm`)

This module completes Section 4.2 of Borradaile and Shirley (`arXiv:1706.01508`,
`main.tex:277-335`) unconditionally under standard Lean axioms:

1. **Counterexample to literal `lem:kplusone_transform` without non-terminals**
   (`lem_kplusone_transform_counterexample_two_terminals`): `Fin 2` with `⊥`, `s = 0`, `d = 1`,
   `T = pathGraph 3`, `X = ![{0}, ∅, {1}]`, `w = 0` satisfies nice + width `0` + A1–A3 yet has no
   non-terminal vertex.
2. **Lemma `lem:kplusone_transform`** (`lem_kplusone_transform`, `main.tex:310-330`): given
   `hnonterm : ∃ v, v ≠ s ∧ v ≠ d`, there exists a non-terminal vertex `v` of degree at most
   `w + 1` whose star-mesh elimination preserves `HasTreewidthLe w`.
3. **Theorem `thm:reduction_algorithm`** (`ReductionSeq`, `thm_reduction_algorithm`,
   `main.tex:283-285`): any two-terminal `n`-vertex graph of treewidth at most `w` admits a
   star-mesh reduction sequence to `{s, d}` using `n - 2` star-mesh transformations of degree at
   most `w + 1` and at most `(n - 2) * (w + 1).choose 2` parallel reductions while preserving
   `HasTreewidthLe w` and `endToEndArrival s d`.

## Main definitions

* `Papers.arxiv_1706_01508.ReductionSeq`, `Papers.arxiv_1706_01508.ReductionSeq.numStarMesh`,
  `Papers.arxiv_1706_01508.ReductionSeq.numParallelReductions`,
  `Papers.arxiv_1706_01508.ReductionSeq.reducedArrival`.

## Main results

* `Papers.arxiv_1706_01508.lem_kplusone_transform_counterexample_two_terminals`.
* `Papers.arxiv_1706_01508.lem_kplusone_transform`.
* `Papers.arxiv_1706_01508.thm_reduction_algorithm`.
-/

public section

namespace Papers.arxiv_1706_01508

/-! ### Path-Graph Walk Helpers -/

/-- Any walk in `pathGraph m` from `α` to `β` hits every vertex `t` with `α ≤ t ≤ β`. -/
private theorem pathGraph_mem_support_of_le {m : ℕ} :
    ∀ {α β : Fin m} (r : (SimpleGraph.pathGraph m).Walk α β) (t : Fin m),
      α.1 ≤ t.1 → t.1 ≤ β.1 → t ∈ r.support := by
  intro α β r
  induction r with
  | @nil u =>
    intro t h1 h2
    have ht : t = u := Fin.ext (by omega)
    subst ht; simp
  | @cons α₁ α₂ α₃ hadj r' ihr =>
    intro t h1 h2
    rw [SimpleGraph.Walk.support_cons, List.mem_cons]
    by_cases ht : t = α₁
    · exact Or.inl ht
    · right
      rw [SimpleGraph.pathGraph_adj] at hadj
      exact ihr t (by omega) h2

/-- Along a simple path `q` from `p₁` to `p₂` (`p₁ ≤ p₂`) in `pathGraph m`, every vertex `z` in
`q.support` satisfies `p₁ ≤ z ≤ p₂`. -/
private theorem pathGraph_isPath_between_of_le {m : ℕ} {p₁ p₂ : Fin m}
    (q : (SimpleGraph.pathGraph m).Walk p₁ p₂) (hq : q.IsPath) (h12 : p₁.1 ≤ p₂.1)
    {z : Fin m} (hz : z ∈ q.support) : p₁.1 ≤ z.1 ∧ z.1 ≤ p₂.1 := by
  constructor
  · by_contra hlt
    have hsplit := SimpleGraph.Walk.take_spec q hz
    have hcross : p₁ ∈ (q.dropUntil z hz).support :=
      pathGraph_mem_support_of_le (q.dropUntil z hz) p₁ (by omega) h12
    have hz_ne : z ≠ p₁ := fun h ↦ by omega
    have hsupp : q.support =
        (q.takeUntil z hz).support.dropLast ++ (q.dropUntil z hz).support := by
      conv_lhs => rw [← hsplit]
      rw [SimpleGraph.Walk.support_append]
      have hne1 := SimpleGraph.Walk.support_ne_nil (q.takeUntil z hz)
      have hne2 := SimpleGraph.Walk.support_ne_nil (q.dropUntil z hz)
      have hlast : (q.takeUntil z hz).support.dropLast ++ [z] = (q.takeUntil z hz).support := by
        simpa only [SimpleGraph.Walk.getLast_support] using List.dropLast_append_getLast hne1
      have hhead : z :: (q.dropUntil z hz).support.tail = (q.dropUntil z hz).support := by
        simpa only [SimpleGraph.Walk.head_support] using List.cons_head_tail hne2
      conv_lhs => rw [← hlast]
      rw [List.append_assoc, List.singleton_append, hhead]
    have hp1_dl : p₁ ∈ (q.takeUntil z hz).support.dropLast := by
      cases htu : q.takeUntil z hz with
      | nil => exact (hz_ne rfl).elim
      | @cons _ _ _ _ r' =>
        simp only [SimpleGraph.Walk.support_cons,
          List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil r'),
          List.mem_cons, true_or]
    have hnd := hq.support_nodup
    rw [hsupp, List.nodup_append] at hnd
    exact hnd.2.2 p₁ hp1_dl p₁ hcross rfl
  · by_contra hgt
    have hsplit := SimpleGraph.Walk.take_spec q hz
    have hcross : p₂ ∈ (q.takeUntil z hz).support :=
      pathGraph_mem_support_of_le (q.takeUntil z hz) p₂ h12 (by omega)
    have hz_ne : z ≠ p₂ := fun h ↦ by omega
    have hsupp : q.support =
        (q.takeUntil z hz).support ++ (q.dropUntil z hz).support.tail := by
      conv_lhs => rw [← hsplit]
      rw [SimpleGraph.Walk.support_append]
    have hp2_tl : p₂ ∈ (q.dropUntil z hz).support.tail := by
      cases hdu : q.dropUntil z hz with
      | nil => exact (hz_ne rfl).elim
      | @cons _ _ _ _ r' =>
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
        exact r'.end_mem_support
    have hnd := hq.support_nodup
    rw [hsupp, List.nodup_append] at hnd
    exact hnd.2.2 p₂ hcross p₂ hp2_tl rfl

/-- In `pathGraph m`, every vertex on a simple path lies between its endpoints. -/
private theorem pathGraph_isPath_between {m : ℕ} {p₁ p₂ : Fin m}
    (q : (SimpleGraph.pathGraph m).Walk p₁ p₂) (hq : q.IsPath)
    {z : Fin m} (hz : z ∈ q.support) :
    (p₁.1 ≤ z.1 ∧ z.1 ≤ p₂.1) ∨ (p₂.1 ≤ z.1 ∧ z.1 ≤ p₁.1) := by
  by_cases h12 : p₁.1 ≤ p₂.1
  · exact Or.inl (pathGraph_isPath_between_of_le q hq h12 hz)
  · right
    have hrev_mem : z ∈ q.reverse.support := by
      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
    exact pathGraph_isPath_between_of_le q.reverse hq.reverse (by omega) hrev_mem

/-- In `pathGraph m`, a preconnected induced subset is an interval. -/
private theorem pathGraph_mem_of_between {m : ℕ} {F : Set (Fin m)}
    (hconn : ((SimpleGraph.pathGraph m).induce F).Preconnected)
    {a b c : Fin m} (ha : a ∈ F) (hc : c ∈ F) (hab : a.1 ≤ b.1) (hbc : b.1 ≤ c.1) :
    b ∈ F := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt (Nat.pos_of_ne_zero (by omega))
  have hT : (SimpleGraph.pathGraph m).IsTree := SimpleGraph.isTree_pathGraph.mpr hm0
  have hfib := (SimpleGraph.IsTree.preconnected_induce_iff_forall_isPath_subset hT).mp hconn
  obtain ⟨p, hp⟩ := (hT.1.preconnected a c).exists_isPath
  exact hfib ha hc hp (pathGraph_mem_support_of_le p b hab hbc)

/-! ### Lemma `lem:kplusone_transform` and Counterexample (`main.tex:310-330`) -/

/-- **Counterexample to the literal statement of Lemma `lem:kplusone_transform` (`main.tex:310-313`)
without a non-terminal vertex hypothesis**: the edgeless 2-terminal graph on `Fin 2` with
`s = 0`, `d = 1` admits a 3-bag adjacent-step nice tree decomposition of width `0`
(`X = ![{0}, ∅, {1}]` on `pathGraph 3`) satisfying Assumptions A1–A3, yet has NO non-terminal
vertex to eliminate. -/
theorem lem_kplusone_transform_counterexample_two_terminals :
    let G : SimpleGraph (Fin 2) := ⊥
    let T : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
    let X : Fin 3 → Set (Fin 2) := ![{0}, ∅, {1}]
    IsAdjacentStepNice G T X 0 ∧
      LeafStrictSuperset T X ∧
      2 ≤ Fintype.card (Fin 3) ∧
      ¬ ∃ v : Fin 2, v ≠ (0 : Fin 2) ∧ v ≠ (1 : Fin 2) := by
  intro G T X
  have hT : T.IsTree := SimpleGraph.isTree_pathGraph.mpr (by decide)
  refine ⟨?_, ?_, by decide, ?_⟩
  · rw [isAdjacentStepNice_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [SimpleGraph.isTreeDecomposition_iff]
      refine ⟨hT, ?_, ?_, ?_⟩
      · ext v
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        fin_cases v
        · exact ⟨0, by simp [X]⟩
        · exact ⟨2, by simp [X]⟩
      · intro u v huv; exact huv.elim
      · intro v
        rw [SimpleGraph.IsTree.preconnected_induce_iff_forall_isPath_subset hT]
        intro a b ha hb p hp c hc
        fin_cases v
        · have ha0 : a = 0 := by fin_cases a <;> simp [X] at ha; rfl
          have hb0 : b = 0 := by fin_cases b <;> simp [X] at hb; rfl
          subst ha0; subst hb0
          have hp_nil : p = SimpleGraph.Walk.nil :=
            congrArg Subtype.val
              ((hT.2.subsingleton_path 0 0).elim ⟨p, hp⟩ ⟨.nil, SimpleGraph.Walk.IsPath.nil⟩)
          subst hp_nil
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hc
          subst hc; exact ha
        · have ha2 : a = 2 := by fin_cases a <;> simp [X] at ha; rfl
          have hb2 : b = 2 := by fin_cases b <;> simp [X] at hb; rfl
          subst ha2; subst hb2
          have hp_nil : p = SimpleGraph.Walk.nil :=
            congrArg Subtype.val
              ((hT.2.subsingleton_path 2 2).elim ⟨p, hp⟩ ⟨.nil, SimpleGraph.Walk.IsPath.nil⟩)
          subst hp_nil
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hc
          subst hc; exact ha
    · intro i
      fin_cases i
      · exact ⟨Set.finite_singleton _, by simp [X]⟩
      · exact ⟨Set.finite_empty, by simp [X]⟩
      · exact ⟨Set.finite_singleton _, by simp [X]⟩
    · intro i j hij
      rw [SimpleGraph.pathGraph_adj] at hij
      fin_cases i <;> fin_cases j <;> simp_all [X]
  · rw [leafStrictSuperset_iff]
    intro i j hij huniq hsub
    rw [SimpleGraph.pathGraph_adj] at hij
    fin_cases i
    · have hj : j = 1 := by fin_cases j <;> simp_all
      subst hj
      have h0 : (0 : Fin 2) ∈ X 0 := by simp [X]
      have h0' := hsub h0
      simp [X] at h0'
    · have h0 : T.Adj 1 0 := by rw [SimpleGraph.pathGraph_adj]; right; decide
      have h2 : T.Adj 1 2 := by rw [SimpleGraph.pathGraph_adj]; left; decide
      have : (0 : Fin 3) = 2 := (huniq 0 h0).trans (huniq 2 h2).symm
      exact absurd this (by decide)
    · have hj : j = 1 := by fin_cases j <;> simp_all
      subst hj
      have h1 : (1 : Fin 2) ∈ X 2 := by simp [X]
      have h1' := hsub h1
      simp [X] at h1'
  · rintro ⟨v, h0, h1⟩
    fin_cases v
    · exact h0 rfl
    · exact h1 rfl

/-- **Lemma `lem:kplusone_transform`** (`arXiv:1706.01508`, `main.tex:310-330`, repaired with the
necessary non-terminal hypothesis `∃ v, v ≠ s ∧ v ≠ d`): given an adjacent-step nice tree
decomposition `(T, X)` of width `w` satisfying A2 and A3 on a graph `G` with terminals `s, d` and
at least one non-terminal vertex, there exists a non-terminal vertex `v` of degree at most `w + 1`
such that `starMeshSimpleGraph G v` still has treewidth at most `w`. -/
theorem lem_kplusone_transform {V I : Type*} [Finite V] [Fintype I]
    {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V} {w : ℕ}
    (hnice : IsAdjacentStepNice G T X w) (hA2 : LeafStrictSuperset T X)
    (hA3 : 2 ≤ Fintype.card I) {s d : V} (hnonterm : ∃ v : V, v ≠ s ∧ v ≠ d) :
    ∃ v : V, v ≠ s ∧ v ≠ d ∧ (G.neighborSet v).ncard ≤ w + 1 ∧
      (starMeshSimpleGraph G v).HasTreewidthLe w := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨⟨hTD, hW⟩, hstep_nice⟩ := isAdjacentStepNice_iff.mp hnice
  have hleaf_case : ∀ {i j : I} {v : V}, T.Adj i j → (∀ k, T.Adj i k → k = j) →
      v ∉ X j → X i = insert v (X j) → v ≠ s → v ≠ d →
      ∃ v' : V, v' ≠ s ∧ v' ≠ d ∧ (G.neighborSet v').ncard ≤ w + 1 ∧
        (starMeshSimpleGraph G v').HasTreewidthLe w := by
    intro i j v hij huniq hvj hXi hvs hvd
    have honly : ∀ t : I, t ≠ i → v ∉ X t := by
      obtain ⟨v', hv'j, hXi', honly'⟩ := leaf_exclusive_vertex hnice hA2 hij huniq
      have hvv' : v = v' := by
        have hv_in : v ∈ insert v' (X j) := by rw [← hXi', hXi]; exact Set.mem_insert _ _
        rcases Set.mem_insert_iff.mp hv_in with rfl | hmem
        · rfl
        · exact (hvj hmem).elim
      subst hvv'; exact honly'
    have hnbr_sub : G.neighborSet v ⊆ X i \ {v} := by
      intro u hu
      obtain ⟨t, hvt, hut⟩ := hTD.exists_bag_of_adj hu
      have hti : t = i := by by_contra hne; exact honly t hne hvt
      subst hti
      exact ⟨hut, hu.ne'⟩
    have hdeg : (G.neighborSet v).ncard ≤ w + 1 :=
      (Set.ncard_le_ncard hnbr_sub (hW i).1.sdiff).trans
        ((Set.ncard_le_ncard Set.sdiff_subset (hW i).1).trans (hW i).2)
    have htw' : (starMeshSimpleGraph G v).HasTreewidthLe w := by
      refine SimpleGraph.HasTreewidthLe.of_finite (I := I) (T := T)
        (X := fun t ↦ (Subtype.val : {x : V // x ≠ v} → V) ⁻¹' X t) ⟨?_, ?_⟩
      · rw [SimpleGraph.isTreeDecomposition_iff]
        refine ⟨hTD.isTree, ?_, ?_, ?_⟩
        · ext ⟨u, hu⟩
          simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
          exact hTD.exists_mem_of_vertex u
        · intro ⟨u, hu⟩ ⟨y, hy⟩ hadj
          rcases hadj.2 with huv | ⟨huv, hvy⟩
          · exact hTD.exists_bag_of_adj huv
          · exact ⟨i, (hnbr_sub huv.symm).1, (hnbr_sub hvy).1⟩
        · intro ⟨u, hu⟩
          exact hTD.preconnected_fiber u
      · intro t
        refine ⟨(hW t).1.preimage Subtype.val_injective.injOn, ?_⟩
        have hEq : ((Subtype.val : {x : V // x ≠ v} → V) ⁻¹' X t).ncard =
            ((Subtype.val : {x : V // x ≠ v} → V) ''
              ((Subtype.val : {x : V // x ≠ v} → V) ⁻¹' X t)).ncard :=
          (Set.ncard_image_of_injective _ Subtype.val_injective).symm
        rw [hEq]
        exact (Set.ncard_le_ncard (Set.image_preimage_subset _ _) (hW t).1).trans (hW t).2
    exact ⟨v, hvs, hvd, hdeg, htw'⟩
  rcases lem_path hnice hA2 hA3 s d with hne_iso | ⟨i, j, v, hij, huniq, hvj, hXi, hvs, hvd⟩
  · obtain ⟨e⟩ := hne_iso
    set m := Fintype.card I
    let Y : Fin m → Set V := fun k ↦ X (e.symm k)
    have hY_dec : G.IsTreeDecompositionOfWidthLe (SimpleGraph.pathGraph m) Y w :=
      ⟨hTD.comap_treeIso e.symm, fun k ↦ hW (e.symm k)⟩
    have hY_nice : IsAdjacentStepNice G (SimpleGraph.pathGraph m) Y w :=
      isAdjacentStepNice_iff.mpr ⟨hY_dec, fun a b hab ↦ hstep_nice ((e.symm.map_rel_iff).mpr hab)⟩
    have hY_A2 : LeafStrictSuperset (SimpleGraph.pathGraph m) Y := by
      rw [leafStrictSuperset_iff]
      intro a b hab huniq
      exact (leafStrictSuperset_iff.mp hA2) ((e.symm.map_rel_iff).mpr hab) fun k hk ↦ by
        have hk' : (SimpleGraph.pathGraph m).Adj a (e k) :=
          (e.symm.map_rel_iff (a := a) (b := e k)).mp (by simpa using hk)
        have := huniq (e k) hk'
        simpa using congrArg e.symm this
    have h0_adj : (SimpleGraph.pathGraph m).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      rw [SimpleGraph.pathGraph_adj]; left; rfl
    have h0_uniq : ∀ k : Fin m, (SimpleGraph.pathGraph m).Adj ⟨0, by omega⟩ k →
        k = ⟨1, by omega⟩ := by
      intro k hk; rw [SimpleGraph.pathGraph_adj] at hk; ext; dsimp only at hk ⊢; omega
    obtain ⟨x, hx1, hY0, hx_only⟩ := leaf_exclusive_vertex hY_nice hY_A2 h0_adj h0_uniq
    by_cases hx_nt : x ≠ s ∧ x ≠ d
    · exact hleaf_case ((e.symm.map_rel_iff).mpr h0_adj)
        (fun k hk ↦ by
          have := h0_uniq (e k) ((e.symm.map_rel_iff (a := ⟨0, by omega⟩) (b := e k)).mp
            (by simpa using hk))
          simpa using congrArg e.symm this)
        hx1 hY0 hx_nt.1 hx_nt.2
    · have hm_adj : (SimpleGraph.pathGraph m).Adj ⟨m - 1, by omega⟩ ⟨m - 2, by omega⟩ := by
        rw [SimpleGraph.pathGraph_adj]; right; dsimp only; omega
      have hm_uniq : ∀ k : Fin m, (SimpleGraph.pathGraph m).Adj ⟨m - 1, by omega⟩ k →
          k = ⟨m - 2, by omega⟩ := by
        intro k hk; rw [SimpleGraph.pathGraph_adj] at hk; ext; dsimp only at hk ⊢; omega
      obtain ⟨y, hym2, hYm1, hy_only⟩ := leaf_exclusive_vertex hY_nice hY_A2 hm_adj hm_uniq
      by_cases hy_nt : y ≠ s ∧ y ≠ d
      · exact hleaf_case ((e.symm.map_rel_iff).mpr hm_adj)
          (fun k hk ↦ by
            have := hm_uniq (e k) ((e.symm.map_rel_iff (a := ⟨m - 1, by omega⟩) (b := e k)).mp
              (by simpa using hk))
            simpa using congrArg e.symm this)
          hym2 hYm1 hy_nt.1 hy_nt.2
      · have hxy_ne : x ≠ y := by
          intro hxy
          have hx_in : x ∈ Y ⟨m - 1, by omega⟩ := hxy ▸ (hYm1 ▸ Set.mem_insert _ _)
          exact hx_only ⟨m - 1, by omega⟩
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega) hx_in
        have hterm_eq : ∀ z : V, z ≠ x → z ≠ y → z ≠ s ∧ z ≠ d := by
          intro z hzx hzy
          have hx_sd : x = s ∨ x = d := by tauto
          have hy_sd : y = s ∨ y = d := by tauto
          rcases hx_sd with rfl | rfl <;> rcases hy_sd with h1 | h1
          · exact (hxy_ne h1.symm).elim
          · subst h1; exact ⟨hzx, hzy⟩
          · subst h1; exact ⟨hzy, hzx⟩
          · exact (hxy_ne h1.symm).elim
        let S_drop : Finset (Fin m) :=
          Finset.univ.filter fun k : Fin m ↦
            1 ≤ k.1 ∧ ∃ hk : k.1 + 1 < m, ¬ (Y k ⊆ Y ⟨k.1 + 1, hk⟩)
        by_cases hdrop : S_drop.Nonempty
        · let j : Fin m := S_drop.min' hdrop
          have hj_mem : j ∈ S_drop := Finset.min'_mem S_drop hdrop
          have hj_spec := (Finset.mem_filter.mp hj_mem).2
          have hj_ge1 : 1 ≤ j.1 := hj_spec.1
          obtain ⟨hj_lt, hj_notsub⟩ := hj_spec.2
          have hj_adj : (SimpleGraph.pathGraph m).Adj j ⟨j.1 + 1, hj_lt⟩ := by
            rw [SimpleGraph.pathGraph_adj]; left; rfl
          have hv_ex : ∃ v : V, v ∉ Y ⟨j.1 + 1, hj_lt⟩ ∧ Y j = insert v (Y ⟨j.1 + 1, hj_lt⟩) := by
            rcases (isAdjacentStepNice_iff.mp hY_nice).2 hj_adj with
              heq | ⟨v, hv1, hYj⟩ | ⟨v, _, hYj1⟩
            · exact (hj_notsub heq.subset).elim
            · exact ⟨v, hv1, hYj⟩
            · exact (hj_notsub (hYj1 ▸ Set.subset_insert v (Y j))).elim
          obtain ⟨v, hv_not_j1, hYj_eq⟩ := hv_ex
          have hv_in_j : v ∈ Y j := hYj_eq ▸ Set.mem_insert _ _
          have hv_ne_x : v ≠ x := fun h ↦
            hx_only j (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
              (h ▸ hv_in_j)
          have hv_ne_y : v ≠ y := fun h ↦
            hy_only j (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
              (h ▸ hv_in_j)
          have hv_nt := hterm_eq v hv_ne_x hv_ne_y
          have hmono : ∀ (k : Fin m), 1 ≤ k.1 → k.1 ≤ j.1 → Y k ⊆ Y j := by
            suffices ∀ (d : ℕ) (k : Fin m), 1 ≤ k.1 → k.1 + d = j.1 → Y k ⊆ Y j by
              intro k hk1 hkj; exact this (j.1 - k.1) k hk1 (by omega)
            intro d
            induction d with
            | zero =>
              intro k _ hkj
              have hkj' : k = j := Fin.ext (by omega)
              rw [hkj']
            | succ d ih =>
              intro k hk1 hkd
              have hk_lt : k.1 + 1 < m := by omega
              have hk_not_drop : k ∉ S_drop := by
                intro hmem
                have hle : j ≤ k := Finset.min'_le S_drop k hmem
                have : j.1 ≤ k.1 := hle
                omega
              have hstep : Y k ⊆ Y ⟨k.1 + 1, hk_lt⟩ := by
                by_contra hns
                exact hk_not_drop (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk1, hk_lt, hns⟩)
              exact hstep.trans (ih ⟨k.1 + 1, hk_lt⟩ (by dsimp; omega) (by dsimp; omega))
          have hle_j : ∀ k : Fin m, k.1 ≤ j.1 → Y k ⊆ insert x (Y j) := by
            intro k hkj
            by_cases hk0 : k.1 = 0
            · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
              rw [hk_eq, hY0]
              exact Set.insert_subset_insert (hmono ⟨1, by omega⟩ (by simp) hj_ge1)
            · exact (hmono k (by omega) hkj).trans (Set.subset_insert x (Y j))
          have hv_not_gt : ∀ k : Fin m, j.1 < k.1 → v ∉ Y k := by
            intro k hjk hvk
            have hv_j1 := pathGraph_mem_of_between (hY_dec.1.preconnected_fiber v)
              hv_in_j hvk (b := ⟨j.1 + 1, hj_lt⟩) (by dsimp; omega) (by dsimp; omega)
            exact hv_not_j1 hv_j1
          have hnbr_sub : G.neighborSet v ⊆ insert x (Y j) \ {v} := by
            intro u hu
            obtain ⟨k, hvk, huk⟩ := hY_dec.1.exists_bag_of_adj hu
            have hkj : k.1 ≤ j.1 := by
              by_contra hgt; exact hv_not_gt k (by omega) hvk
            exact ⟨hle_j k hkj huk, hu.ne'⟩
          have hbag_size : (insert x (Y j) \ {v}).ncard ≤ w + 1 := by
            have hfin := (hY_dec.2 j).1
            have hx_not_j : x ∉ Y j :=
              hx_only j (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            have heq : insert x (Y j) \ {v} = insert x (Y j \ {v}) := by
              ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨rfl | hz, hzv⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hz, hzv⟩
              · rintro (rfl | ⟨hz, hzv⟩)
                · exact ⟨Or.inl rfl, hv_ne_x.symm⟩
                · exact ⟨Or.inr hz, hzv⟩
            have hdiff_card : (Y j \ {v}).ncard + 1 = (Y j).ncard := by
              have h1 := Set.ncard_insert_of_notMem (a := v) (s := Y j \ {v}) (by simp) hfin.sdiff
              have h2 : insert v (Y j \ {v}) = Y j := by
                ext z
                rcases eq_or_ne z v with rfl | hne
                · simp [hv_in_j]
                · simp [hne]
              rw [h2] at h1; exact h1.symm
            rw [heq, Set.ncard_insert_of_notMem (fun (h : x ∈ Y j \ {v}) ↦ hx_not_j h.1) hfin.sdiff]
            have h2 := (hY_dec.2 j).2
            omega
          have hdeg : (G.neighborSet v).ncard ≤ w + 1 :=
            (Set.ncard_le_ncard hnbr_sub ((hY_dec.2 j).1.insert x).sdiff).trans hbag_size
          let m' := m - j.1
          have hm'_ne : m' ≠ 0 := by omega
          let Z : Fin m' → Set {u : V // u ≠ v} := fun r ↦
            if r.1 = 0 then
              (Subtype.val : {u : V // u ≠ v} → V) ⁻¹' (insert x (Y j) \ {v})
            else
              (Subtype.val : {u : V // u ≠ v} → V) ⁻¹' (Y ⟨j.1 + r.1, by omega⟩)
          have htw' : (starMeshSimpleGraph G v).HasTreewidthLe w := by
            refine SimpleGraph.HasTreewidthLe.of_finite (I := Fin m')
              (T := SimpleGraph.pathGraph m') (X := Z) ⟨?_, ?_⟩
            · rw [SimpleGraph.isTreeDecomposition_iff]
              refine ⟨SimpleGraph.isTree_pathGraph.mpr hm'_ne, ?_, ?_, ?_⟩
              · ext ⟨u, huv⟩
                simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
                obtain ⟨k, huk⟩ := hY_dec.1.exists_mem_of_vertex u
                by_cases hkj : k.1 ≤ j.1
                · refine ⟨⟨0, by omega⟩, ?_⟩
                  simp only [Z, ↓reduceIte, Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff]
                  exact ⟨hle_j k hkj huk, huv⟩
                · refine ⟨⟨k.1 - j.1, by omega⟩, ?_⟩
                  have hne0 : k.1 - j.1 ≠ 0 := by omega
                  simp only [Z, hne0, ↓reduceIte, Set.mem_preimage]
                  have heq : (⟨j.1 + (k.1 - j.1), by omega⟩ : Fin m) = k :=
                    Fin.ext (by dsimp only; omega)
                  rwa [heq]
              · intro ⟨u, huv⟩ ⟨z, hzv⟩ hadj
                rcases hadj.2 with huz | ⟨huv', hvz⟩
                · obtain ⟨k, huk, hzk⟩ := hY_dec.1.exists_bag_of_adj huz
                  by_cases hkj : k.1 ≤ j.1
                  · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
                    · simp only [Z, ↓reduceIte, Set.mem_preimage, Set.mem_sdiff,
                        Set.mem_singleton_iff]
                      exact ⟨hle_j k hkj huk, huv⟩
                    · simp only [Z, ↓reduceIte, Set.mem_preimage, Set.mem_sdiff,
                        Set.mem_singleton_iff]
                      exact ⟨hle_j k hkj hzk, hzv⟩
                  · refine ⟨⟨k.1 - j.1, by omega⟩, ?_, ?_⟩
                    · have hne0 : k.1 - j.1 ≠ 0 := by omega
                      simp only [Z, hne0, ↓reduceIte, Set.mem_preimage]
                      have heq : (⟨j.1 + (k.1 - j.1), by omega⟩ : Fin m) = k :=
                        Fin.ext (by dsimp only; omega)
                      rwa [heq]
                    · have hne0 : k.1 - j.1 ≠ 0 := by omega
                      simp only [Z, hne0, ↓reduceIte, Set.mem_preimage]
                      have heq : (⟨j.1 + (k.1 - j.1), by omega⟩ : Fin m) = k :=
                        Fin.ext (by dsimp only; omega)
                      rwa [heq]
                · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
                  · simp only [Z, ↓reduceIte, Set.mem_preimage]; exact hnbr_sub huv'.symm
                  · simp only [Z, ↓reduceIte, Set.mem_preimage]; exact hnbr_sub hvz
              · intro ⟨u, huv⟩
                have hTm' : (SimpleGraph.pathGraph m').IsTree :=
                  SimpleGraph.isTree_pathGraph.mpr hm'_ne
                rw [SimpleGraph.IsTree.preconnected_induce_iff_forall_isPath_subset hTm']
                intro a b ha hb p hp c hc
                have hcheck : ∀ {p₁ p₂ : Fin m'}, ⟨u, huv⟩ ∈ Z p₁ → ⟨u, huv⟩ ∈ Z p₂ →
                    p₁.1 ≤ c.1 → c.1 ≤ p₂.1 → ⟨u, huv⟩ ∈ Z c := by
                  intro p₁ p₂ hp₁ hp₂ h1c hc2
                  by_cases hc0 : c.1 = 0
                  · have : p₁ = c := Fin.ext (by omega)
                    rwa [← this]
                  · have hp₂0 : p₂.1 ≠ 0 := by omega
                    have hu_p₂ : u ∈ Y ⟨j.1 + p₂.1, by omega⟩ := by
                      simpa only [Z, hp₂0, ↓reduceIte, Set.mem_preimage] using hp₂
                    have hu_p₁ : u ∈ Y ⟨j.1 + p₁.1, by omega⟩ := by
                      by_cases hp₁0 : p₁.1 = 0
                      · simp only [Z, hp₁0, ↓reduceIte, Set.mem_preimage, Set.mem_sdiff,
                          Set.mem_singleton_iff] at hp₁
                        rcases Set.mem_insert_iff.mp hp₁.1 with rfl | huYj
                        · exfalso
                          exact hx_only ⟨j.1 + p₂.1, by omega⟩
                            (by intro h; have := congrArg Fin.val h; dsimp at this; omega) hu_p₂
                        · simpa only [hp₁0, add_zero] using huYj
                      · simpa only [Z, hp₁0, ↓reduceIte, Set.mem_preimage] using hp₁
                    simp only [Z, hc0, ↓reduceIte, Set.mem_preimage]
                    exact pathGraph_mem_of_between (hY_dec.1.preconnected_fiber u)
                      hu_p₁ hu_p₂ (by dsimp; omega) (by dsimp; omega)
                rcases pathGraph_isPath_between p hp hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact hcheck ha hb h1 h2
                · exact hcheck hb ha h1 h2
            · intro r
              by_cases hr0 : r.1 = 0
              · simp only [Z, hr0, ↓reduceIte]
                have hfin : (insert x (Y j) \ {v}).Finite := ((hY_dec.2 j).1.insert x).sdiff
                refine ⟨hfin.preimage Subtype.val_injective.injOn, ?_⟩
                have hEq : ((Subtype.val : {u : V // u ≠ v} → V) ⁻¹' (insert x (Y j) \ {v})).ncard =
                    ((Subtype.val : {u : V // u ≠ v} → V) ''
                      ((Subtype.val : {u : V // u ≠ v} → V) ⁻¹' (insert x (Y j) \ {v}))).ncard :=
                  (Set.ncard_image_of_injective _ Subtype.val_injective).symm
                rw [hEq]
                exact (Set.ncard_le_ncard (Set.image_preimage_subset _ _) hfin).trans hbag_size
              · simp only [Z, hr0, ↓reduceIte]
                have hfin := (hY_dec.2 ⟨j.1 + r.1, by omega⟩).1
                refine ⟨hfin.preimage Subtype.val_injective.injOn, ?_⟩
                have hEq : ((Subtype.val : {u : V // u ≠ v} → V) ⁻¹'
                      Y ⟨j.1 + r.1, by omega⟩).ncard =
                    ((Subtype.val : {u : V // u ≠ v} → V) ''
                      ((Subtype.val : {u : V // u ≠ v} → V) ⁻¹'
                        Y ⟨j.1 + r.1, by omega⟩)).ncard :=
                  (Set.ncard_image_of_injective _ Subtype.val_injective).symm
                rw [hEq]
                exact (Set.ncard_le_ncard (Set.image_preimage_subset _ _) hfin).trans
                  (hY_dec.2 ⟨j.1 + r.1, by omega⟩).2
          exact ⟨v, hv_nt.1, hv_nt.2, hdeg, htw'⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hdrop
          have hmono : ∀ (k : Fin m), 1 ≤ k.1 → Y k ⊆ Y ⟨m - 1, by omega⟩ := by
            suffices ∀ (d : ℕ) (k : Fin m), 1 ≤ k.1 → k.1 + d = m - 1 →
                Y k ⊆ Y ⟨m - 1, by omega⟩ by
              intro k hk1; exact this (m - 1 - k.1) k hk1 (by omega)
            intro d
            induction d with
            | zero =>
              intro k _ hkm
              have hkeq : k = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hkeq]
            | succ d ih =>
              intro k hk1 hkd
              have hk_lt : k.1 + 1 < m := by omega
              have hstep : Y k ⊆ Y ⟨k.1 + 1, hk_lt⟩ := by
                by_contra hns
                have hmem : k ∈ S_drop := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk1, hk_lt, hns⟩
                rw [hdrop] at hmem; exact Finset.notMem_empty k hmem
              exact hstep.trans (ih ⟨k.1 + 1, hk_lt⟩ (by dsimp; omega) (by dsimp; omega))
          have hall : (Set.univ : Set V) ⊆ insert x (Y ⟨m - 1, by omega⟩) := by
            intro u _
            obtain ⟨k, huk⟩ := hY_dec.1.exists_mem_of_vertex u
            by_cases hk0 : k.1 = 0
            · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
              rw [hk_eq, hY0] at huk
              exact Set.insert_subset_insert (hmono ⟨1, by omega⟩ (by simp)) huk
            · exact Set.subset_insert x _ (hmono k (by omega) huk)
          have hV_le : Fintype.card V ≤ w + 2 := by
            rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
            have h1 := Set.ncard_le_ncard hall ((hY_dec.2 ⟨m - 1, by omega⟩).1.insert x)
            have h2 := Set.ncard_insert_le x (Y ⟨m - 1, by omega⟩)
            have h3 := (hY_dec.2 ⟨m - 1, by omega⟩).2
            omega
          obtain ⟨v, hvs, hvd⟩ := hnonterm
          have hcard_rem : Fintype.card {u : V // u ≠ v} ≤ w + 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
            have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
            omega
          have hdeg : (G.neighborSet v).ncard ≤ w + 1 := by
            have hsub : G.neighborSet v ⊆ {u : V | u ≠ v} := fun u hu ↦ hu.ne'
            have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
            have hEq : ({u : V | u ≠ v} : Set V).ncard = Fintype.card {u : V // u ≠ v} := by
              rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
              exact Fintype.card_congr (Equiv.refl _)
            rw [hEq] at hle
            exact hle.trans hcard_rem
          have htw' : (starMeshSimpleGraph G v).HasTreewidthLe w := by
            refine SimpleGraph.HasTreewidthLe.of_finite (I := Fin 1)
              (T := (⊥ : SimpleGraph (Fin 1))) (X := fun _ ↦ Set.univ)
              ⟨SimpleGraph.isTreeDecomposition_trivial _, fun _ ↦ ⟨Set.toFinite _, ?_⟩⟩
            rw [Set.ncard_univ, Nat.card_eq_fintype_card]
            exact hcard_rem
          exact ⟨v, hvs, hvd, hdeg, htw'⟩
  · exact hleaf_case hij huniq hvj hXi hvs hvd

/-! ### Reduction Sequence and Theorem `thm:reduction_algorithm` (`main.tex:283-285`) -/

/-- A star-mesh reduction sequence eliminating all vertices other than terminals `s, d` in a finite
graph `G`, recording each eliminated vertex `c` of degree at most `k` and preserving treewidth at
most `w` at every step (`main.tex:283-285`). -/
inductive ReductionSeq.{u} (k w : ℕ) :
    ∀ {V : Type u} [Finite V], SimpleGraph V → V → V → Type (u + 1)
  /-- Base case: only the two distinct terminals `s` and `d` remain. -/
  | done {V : Type u} [Finite V] {G : SimpleGraph V} {s d : V}
      (hcard : Nat.card V = 2) (hsd : s ≠ d) (htw : G.HasTreewidthLe w) :
      ReductionSeq k w G s d
  /-- Inductive step: perform a degree-`≤ k` star-mesh transformation on a non-terminal `c` while
  preserving `HasTreewidthLe w`, then continue reducing `starMeshSimpleGraph G c`. -/
  | step {V : Type u} [Finite V] {G : SimpleGraph V} {s d : V} (c : V)
      (hcs : c ≠ s) (hcd : c ≠ d)
      (hdeg : (G.neighborSet c).ncard ≤ k)
      (htw : G.HasTreewidthLe w)
      (rest : ReductionSeq k w (starMeshSimpleGraph G c) ⟨s, hcs.symm⟩ ⟨d, hcd.symm⟩) :
      ReductionSeq k w G s d

namespace ReductionSeq

/-- Number of star-mesh transformations performed in a reduction sequence. -/
def numStarMesh {k w : ℕ} {V : Type*} [Finite V] {G : SimpleGraph V} {s d : V} :
    ReductionSeq k w G s d → ℕ
  | .done _ _ _ => 0
  | .step _ _ _ _ _ rest => rest.numStarMesh + 1

/-- Upper bound on the number of parallel reductions (at most `deg(c).choose 2` per step, A1). -/
noncomputable def numParallelReductions {k w : ℕ} {V : Type*} [Finite V]
    {G : SimpleGraph V} {s d : V} : ReductionSeq k w G s d → ℕ
  | .done _ _ _ => 0
  | @ReductionSeq.step _ _ _ _ G _ _ c _ _ _ _ rest =>
      (G.neighborSet c).ncard.choose 2 + rest.numParallelReductions

/-- Exact count of star-mesh steps: `numStarMesh = Nat.card V - 2`. -/
theorem numStarMesh_eq {k w : ℕ} {V : Type*} [Finite V] {G : SimpleGraph V} {s d : V}
    (seq : ReductionSeq k w G s d) : seq.numStarMesh = Nat.card V - 2 := by
  induction seq with
  | done hcard _ _ => simp [numStarMesh, hcard]
  | @step V _ G s d c _ _ _ _ rest ih =>
    simp only [numStarMesh, ih]
    let _ : Fintype V := Fintype.ofFinite V
    classical
    have hcard_sub : Nat.card {x : V // x ≠ c} + 1 = Nat.card V := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨c⟩
      omega
    have hge2 : 2 ≤ Nat.card {x : V // x ≠ c} := by
      cases rest with
      | done hc _ _ => omega
      | step c' hca _ _ _ _ =>
        let _ : Fintype {x : V // x ≠ c} := Fintype.ofFinite _
        have h2 : 2 ≤ Fintype.card {x : V // x ≠ c} := by
          have : ({⟨s, ‹c ≠ s›.symm⟩, c'} : Finset {x : V // x ≠ c}).card ≤
              Fintype.card {x : V // x ≠ c} := Finset.card_le_univ _
          rw [Finset.card_pair hca.symm] at this; exact this
        rwa [Nat.card_eq_fintype_card]
    omega

/-- Parallel-reduction bound: `numParallelReductions ≤ (Nat.card V - 2) * k.choose 2`. -/
theorem numParallelReductions_le {k w : ℕ} {V : Type*} [Finite V] {G : SimpleGraph V} {s d : V}
    (seq : ReductionSeq k w G s d) :
    seq.numParallelReductions ≤ (Nat.card V - 2) * k.choose 2 := by
  rw [← seq.numStarMesh_eq]
  induction seq with
  | done _ _ _ => simp [numParallelReductions, numStarMesh]
  | @step V _ G s d c _ _ hdeg _ rest ih =>
    simp only [numParallelReductions, numStarMesh]
    have hch : (G.neighborSet c).ncard.choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 hdeg
    calc (G.neighborSet c).ncard.choose 2 + rest.numParallelReductions
        ≤ k.choose 2 + rest.numStarMesh * k.choose 2 := Nat.add_le_add hch ih
    _ = (rest.numStarMesh + 1) * k.choose 2 := by ring

/-- Semantic execution of a reduction sequence on a `TDGraph`, returning the single final edge
arrival function between `s` and `d` (`main.tex:279, 334`). -/
noncomputable def reducedArrival {k w : ℕ} {V : Type*} [Finite V] {G₀ : SimpleGraph V} {s d : V} :
    ReductionSeq k w G₀ s d → ∀ (G : TDGraph V), G.graph = G₀ → ArrivalFn
  | @ReductionSeq.done _ _ _ _ _ s d _ _ _, G, _ => G.arrival s d
  | .step c _ _ _ _ rest, G, hG =>
      rest.reducedArrival (G.starMeshSimple c) (by subst hG; rfl)

/-- On a 2-vertex graph `{s, d}` (`s ≠ d`), `G.endToEndArrival s d = G.arrival s d`. -/
private theorem endToEndArrival_eq_arrival_of_card_two {V : Type*} [Finite V] (G : TDGraph V)
    {s d : V} (hcard : Nat.card V = 2) (hsd : s ≠ d) :
    G.endToEndArrival s d = G.arrival s d := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have hall : ∀ x : V, x = s ∨ x = d := by
    intro x
    by_contra h
    push Not at h
    have h3 : ({s, d, x} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    have hxs : x ≠ s := h.1
    have hxd : x ≠ d := h.2
    rw [Finset.card_insert_of_notMem (by simp [hsd, hxs.symm]),
      Finset.card_insert_of_notMem (by simp [hxd.symm]), Finset.card_singleton] at h3
    rw [Nat.card_eq_fintype_card] at hcard
    omega
  apply le_antisymm
  · exact G.endToEndArrival_le_arrival s d
  · intro t
    rw [TDGraph.endToEndArrival_eq_iInf_walk, ArrivalFn.iInf_apply]
    refine le_iInf fun w ↦ ?_
    refine le_trans ?_ (G.walkArrival_bypass_le w t)
    have hp : w.bypass.IsPath := w.bypass_isPath
    cases hb : w.bypass with
    | nil => exact (hsd rfl).elim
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

/-- Executing any `ReductionSeq` via `starMeshSimple` computes `G.endToEndArrival s d` exactly. -/
theorem reducedArrival_eq_endToEndArrival {k w : ℕ} {V : Type*} [Finite V]
    {G₀ : SimpleGraph V} {s d : V} (seq : ReductionSeq k w G₀ s d)
    (G : TDGraph V) (hG : G.graph = G₀) :
    seq.reducedArrival G hG = G.endToEndArrival s d := by
  induction seq with
  | done hcard hsd _ =>
    simp only [reducedArrival]
    exact (endToEndArrival_eq_arrival_of_card_two G hcard hsd).symm
  | @step V _ G₀ s d c hcs hcd _ _ rest ih =>
    simp only [reducedArrival]
    rw [ih (G.starMeshSimple c) (by subst hG; rfl)]
    exact lem_transformations_work_starMeshSimple G c ⟨s, hcs.symm⟩ ⟨d, hcd.symm⟩

end ReductionSeq

/-- **Theorem `thm:reduction_algorithm`** (`arXiv:1706.01508`, Section 4.2, `main.tex:283-285`):
any finite two-terminal graph `G` with `n` vertices (`s ≠ d`) and treewidth at most `w` admits a
star-mesh reduction sequence to `{s, d}` using `n - 2` star-mesh transformations of degree at most
`w + 1` and at most `(n - 2) * (w + 1).choose 2` parallel reductions, preserving `HasTreewidthLe w`
and `endToEndArrival s d`. -/
theorem thm_reduction_algorithm.{u} {V : Type u} [Fintype V] (G : TDGraph V)
    {w : ℕ} (hw : G.graph.HasTreewidthLe w) {s d : V} (hsd : s ≠ d) :
    Nonempty { seq : ReductionSeq (w + 1) w G.graph s d //
      seq.numStarMesh = Fintype.card V - 2 ∧
      seq.numParallelReductions ≤ (Fintype.card V - 2) * (w + 1).choose 2 ∧
      seq.reducedArrival G rfl = G.endToEndArrival s d } := by
  have hbuild : ∀ (n : ℕ) {W : Type u} [Fintype W] (H : SimpleGraph W) (a b : W),
      Fintype.card W = n → a ≠ b → H.HasTreewidthLe w →
      Nonempty (ReductionSeq (w + 1) w H a b) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro W _ H a b hn hab htw
      classical
      have hge2 : 2 ≤ n := by
        rw [← hn]
        have : ({a, b} : Finset W).card ≤ Fintype.card W := Finset.card_le_univ _
        rwa [Finset.card_pair hab] at this
      by_cases hn2 : n = 2
      · exact ⟨ReductionSeq.done (by rw [Nat.card_eq_fintype_card, hn, hn2]) hab htw⟩
      · have hnonterm : ∃ v : W, v ≠ a ∧ v ≠ b := by
          by_contra hall
          push Not at hall
          have hsub : (Finset.univ : Finset W) ⊆ {a, b} := by
            intro x _
            by_cases hxa : x = a
            · simp [hxa]
            · simp [hall x hxa]
          have hle : Fintype.card W ≤ 2 :=
            (Finset.card_le_card hsub).trans Finset.card_le_two
          omega
        have hstep : ∃ v : W, v ≠ a ∧ v ≠ b ∧ (H.neighborSet v).ncard ≤ w + 1 ∧
            (starMeshSimpleGraph H v).HasTreewidthLe w := by
          obtain ⟨m, T, X, hnice⟩ := exists_isAdjacentStepNice_of_hasTreewidthLe htw
          obtain ⟨m', T', X', hnice', hA2⟩ := exists_nice_leafStrictSuperset hnice
          by_cases hm2 : 2 ≤ m'
          · exact lem_kplusone_transform hnice' hA2 (by simpa using hm2) hnonterm
          · obtain ⟨⟨hTD', hW'⟩, _⟩ := isAdjacentStepNice_iff.mp hnice'
            have hm1 : 1 ≤ m' := by
              obtain ⟨t₀⟩ := hTD'.isTree.1.nonempty
              exact Nat.pos_of_ne_zero (Nat.ne_of_gt (Fin.pos t₀))
            have hm_eq : m' = 1 := by omega
            subst hm_eq
            have hW_le : Fintype.card W ≤ w + 1 := by
              rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
              have hall_sub : (Set.univ : Set W) ⊆ X' 0 := by
                intro x _
                obtain ⟨t, ht⟩ := hTD'.exists_mem_of_vertex x
                rwa [Subsingleton.elim t 0] at ht
              exact (Set.ncard_le_ncard hall_sub (hW' 0).1).trans (hW' 0).2
            obtain ⟨v, hva, hvb⟩ := hnonterm
            have hcard_rem : Fintype.card {x : W // x ≠ v} ≤ w + 1 := by
              rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
            have hdeg : (H.neighborSet v).ncard ≤ w + 1 := by
              have hsub : H.neighborSet v ⊆ {u : W | u ≠ v} := fun u hu ↦ hu.ne'
              have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
              have hEq : ({u : W | u ≠ v} : Set W).ncard = Fintype.card {x : W // x ≠ v} := by
                rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
                exact Fintype.card_congr (Equiv.refl _)
              rw [hEq] at hle
              exact hle.trans hcard_rem
            have htw' : (starMeshSimpleGraph H v).HasTreewidthLe w := by
              refine SimpleGraph.HasTreewidthLe.of_finite (I := Fin 1)
                (T := (⊥ : SimpleGraph (Fin 1))) (X := fun _ ↦ Set.univ)
                ⟨SimpleGraph.isTreeDecomposition_trivial _, fun _ ↦ ⟨Set.toFinite _, ?_⟩⟩
              rw [Set.ncard_univ, Nat.card_eq_fintype_card]
              exact hcard_rem
            exact ⟨v, hva, hvb, hdeg, htw'⟩
        obtain ⟨v, hva, hvb, hdeg, htw'⟩ := hstep
        have hcard_lt : Fintype.card {x : W // x ≠ v} < n := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hn]
          omega
        have hab' : (⟨a, hva.symm⟩ : {x : W // x ≠ v}) ≠ ⟨b, hvb.symm⟩ :=
          fun h ↦ hab (congrArg Subtype.val h)
        obtain ⟨rest⟩ := ih _ hcard_lt (starMeshSimpleGraph H v) ⟨a, hva.symm⟩ ⟨b, hvb.symm⟩
          rfl hab' htw'
        exact ⟨ReductionSeq.step v hva hvb hdeg htw rest⟩
  obtain ⟨seq⟩ := hbuild (Fintype.card V) G.graph s d rfl hsd hw
  refine ⟨⟨seq, ?_, ?_, seq.reducedArrival_eq_endToEndArrival G rfl⟩⟩
  · rw [seq.numStarMesh_eq, Nat.card_eq_fintype_card]
  · simpa only [Nat.card_eq_fintype_card] using seq.numParallelReductions_le

end Papers.arxiv_1706_01508
