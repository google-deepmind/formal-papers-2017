module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moses Ganardi, Markus Lohrey, "A universal
   tree balancing theorem", arXiv:1704.08705, https://arxiv.org/abs/1704.08705. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1704_08705.HierDef
import Mathlib.Tactic.Linarith

/-!
# Parallel Tree Contraction and Binary Hierarchical Definitions (Lemma 4.2, Proposition 4.3)

Formalizes Section 4.1 of `arXiv:1704.08705` (Abrahamson–Dadoun–Kirkpatrick–Przytycka parallel tree
contraction and the contraction-pattern hierarchical definition `CP(T)`):

* Left-to-right leaf enumeration (`leafRank`), internal leaves (`IsInternalLeaf`), full binary tree
  size identity `n = 2 |leaves| - 1`, and round bound `contractRounds T < n`.
* General parallel prune-and-bypass step (`parallelPruneStep`) on induced binary trees `T_L`.
* The contraction sequence `contractLeaves T i` / `contractTree T i` and its FOM computability
  (**Lemma 4.2 `lem:tree-contract-seq`**, `treeContract_fomComputable`).
* The contraction-pattern hierarchical definition `cpHierDef T hFB` (`CP(T)`) of depth
  `≤ 2 (⌊log₂ n⌋ + 1)` and width `≤ 5`, and its FOM computability
  (**Proposition 4.3 `prop:hierarchical-def-binary`**, `cpHierDef_fomComputable`).
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure

/-! ### Leaf ordering, full binary size identity, and round count -/

namespace KOrderedTree

variable {k n : ℕ} {A : Type*}

/-- Left-to-right 0-based DFS rank of a leaf among all leaves of `T`. -/
noncomputable def leafRank (T : KOrderedTree k A n) (l : Fin n) : ℕ :=
  (@Finset.filter _ (fun x => T.DfsLt x l) (Classical.decPred _) T.leaves).card

theorem leafRank_eq_filter_card (T : KOrderedTree k A n) (l : Fin n) :
    T.leafRank l =
      (@Finset.filter _ (fun x => T.IsLeaf x ∧ T.DfsLt x l) (Classical.decPred _)
        Finset.univ).card := by
  unfold leafRank
  congr 1; ext x
  simp [mem_leaves_iff]

/-- An internal leaf is a leaf strictly between the leftmost (`leafRank = 0`) and rightmost
(`leafRank = |leaves| - 1`) leaves. -/
@[expose] def IsInternalLeaf (T : KOrderedTree k A n) (l : Fin n) : Prop :=
  T.IsLeaf l ∧ 0 < T.leafRank l ∧ T.leafRank l + 1 < T.leaves.card

theorem isInternalLeaf_iff (T : KOrderedTree k A n) (l : Fin n) :
    T.IsInternalLeaf l ↔ T.IsLeaf l ∧ 0 < T.leafRank l ∧ T.leafRank l + 1 < T.leaves.card := by rfl

theorem leafRank_lt_iff_dfsLt (T : KOrderedTree k A n) {l₁ l₂ : Fin n}
    (h1 : l₁ ∈ T.leaves) (h2 : l₂ ∈ T.leaves) :
    T.leafRank l₁ < T.leafRank l₂ ↔ T.DfsLt l₁ l₂ := by
  classical
  have hlt_of_dfs : ∀ {a b : Fin n}, a ∈ T.leaves → T.DfsLt a b → T.leafRank a < T.leafRank b := by
    intro a b ha hab
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, T.dfsLt_trans hx.2 hab⟩
    · have ha_mem : a ∈ T.leaves.filter fun x => T.DfsLt x b :=
        Finset.mem_filter.mpr ⟨ha, hab⟩
      rw [← heq] at ha_mem
      exact T.dfsLt_irrefl a (Finset.mem_filter.mp ha_mem).2
  constructor
  · intro hlt
    rcases T.dfsLt_trichotomy l₁ l₂ with h | rfl | h
    · exact h
    · omega
    · have := hlt_of_dfs h2 h; omega
  · exact hlt_of_dfs h1

theorem leafRank_lt_card (T : KOrderedTree k A n) {l : Fin n} (hl : l ∈ T.leaves) :
    T.leafRank l < T.leaves.card := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
  have hm := hl; rw [← heq] at hm
  exact T.dfsLt_irrefl l (Finset.mem_filter.mp hm).2

theorem leafRank_inj (T : KOrderedTree k A n) {l₁ l₂ : Fin n}
    (h1 : l₁ ∈ T.leaves) (h2 : l₂ ∈ T.leaves) (heq : T.leafRank l₁ = T.leafRank l₂) : l₁ = l₂ := by
  rcases T.dfsLt_trichotomy l₁ l₂ with h | rfl | h
  · have := (T.leafRank_lt_iff_dfsLt h1 h2).mpr h; omega
  · rfl
  · have := (T.leafRank_lt_iff_dfsLt h2 h1).mpr h; omega

theorem exists_leaf_of_rank_lt (T : KOrderedTree k A n) {r : ℕ} (hr : r < T.leaves.card) :
    ∃ l ∈ T.leaves, T.leafRank l = r := by
  classical
  let f : {l // l ∈ T.leaves} → Fin T.leaves.card :=
    fun l => ⟨T.leafRank l.1, T.leafRank_lt_card l.2⟩
  have hinj : Function.Injective f := fun a b hab =>
    Subtype.ext (T.leafRank_inj a.2 b.2 (congrArg Fin.val hab))
  have hsurj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩ |>.2
  obtain ⟨⟨l, hl⟩, hfl⟩ := hsurj ⟨r, hr⟩
  exact ⟨l, hl, congrArg Fin.val hfl⟩

theorem isInternalLeaf_iff_between (T : KOrderedTree k A n) (l : Fin n) :
    T.IsInternalLeaf l ↔
      T.IsLeaf l ∧ (∃ l₁, T.IsLeaf l₁ ∧ T.DfsLt l₁ l) ∧ (∃ l₂, T.IsLeaf l₂ ∧ T.DfsLt l l₂) := by
  classical
  constructor
  · rintro ⟨hl, hpos, hlt⟩
    have hl_mem := (T.mem_leaves_iff l).mpr hl
    obtain ⟨l₁, hl1, hr1⟩ := T.exists_leaf_of_rank_lt (r := 0) (by omega)
    obtain ⟨l₂, hl2, hr2⟩ := T.exists_leaf_of_rank_lt (r := T.leaves.card - 1) (by omega)
    refine ⟨hl,
      ⟨l₁, (T.mem_leaves_iff l₁).mp hl1, (T.leafRank_lt_iff_dfsLt hl1 hl_mem).mp (by omega)⟩,
      ⟨l₂, (T.mem_leaves_iff l₂).mp hl2, (T.leafRank_lt_iff_dfsLt hl_mem hl2).mp (by omega)⟩⟩
  · rintro ⟨hl, ⟨l₁, hl1, hd1⟩, ⟨l₂, hl2, hd2⟩⟩
    have hl_mem := (T.mem_leaves_iff l).mpr hl
    have hl1_mem := (T.mem_leaves_iff l₁).mpr hl1
    have hl2_mem := (T.mem_leaves_iff l₂).mpr hl2
    have h1 := (T.leafRank_lt_iff_dfsLt hl1_mem hl_mem).mpr hd1
    have h2 := (T.leafRank_lt_iff_dfsLt hl_mem hl2_mem).mpr hd2
    have h3 := T.leafRank_lt_card hl2_mem
    exact ⟨hl, by omega, by omega⟩

/-- Full binary tree size identity: `n = 2 * |leaves| - 1` (equivalently `n + 1 = 2 * |leaves|`). -/
theorem fullBinary_size_add_one (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary) :
    n + 1 = 2 * T.leaves.card := by
  classical
  let nonLeaves := Finset.univ.filter fun v : Fin n => ¬ T.IsLeaf v
  have hsum_part : T.leaves.card + nonLeaves.card = n := by
    have hleaves_eq : T.leaves = Finset.univ.filter T.IsLeaf := by
      ext v; simp [mem_leaves_iff]
    rw [hleaves_eq]
    simpa [nonLeaves] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) T.IsLeaf
  -- Count directed edges in two ways: each non-leaf has 2 outgoing edges, each non-root has 1
  -- incoming edge.
  let edges := (Finset.univ : Finset (Fin n × Fin 2)).filter fun p => (T.succ p.1 p.2).isSome
  have hedges_out : edges.card = 2 * nonLeaves.card := by
    have hbij : edges = nonLeaves.biUnion fun u => {(u, 0), (u, 1)} := by
      ext ⟨u, d⟩
      simp only [edges, nonLeaves, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hs
        have hnl : ¬ T.IsLeaf u := fun hl => by rw [hl d] at hs; simp at hs
        refine ⟨u, hnl, ?_⟩
        fin_cases d <;> simp
      · rintro ⟨u', hnl, hmem⟩
        rcases hmem with h | h <;> cases h
        · exact (hFB u).resolve_left hnl |>.1
        · exact (hFB u).resolve_left hnl |>.2
    rw [hbij, Finset.card_biUnion]
    · simp [mul_comm]
    · intro u _ v _ huv
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;> cases h <;> exact huv rfl
  have hedges_in : edges.card = n - 1 := by
    let nonRoots := Finset.univ.erase T.root
    have hcard_nr : nonRoots.card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [← hcard_nr]
    refine Finset.card_bij (fun p hp => (T.succ p.1 p.2).get (Finset.mem_filter.mp hp).2)
      (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fun v hv => ?_)
    · rw [Finset.mem_erase]
      refine ⟨fun h => ?_, Finset.mem_univ _⟩
      have hs := Option.some_get (Finset.mem_filter.mp hp).2
      exact T.root_no_parent p.1 p.2 (hs.symm.trans (congrArg some h))
    · have h1 := (Option.some_get (Finset.mem_filter.mp hp₁).2).symm
      have h2 := (Option.some_get (Finset.mem_filter.mp hp₂).2).symm
      rw [← heq] at h2
      have hv_ne : (T.succ p₁.1 p₁.2).get (Finset.mem_filter.mp hp₁).2 ≠ T.root := fun h =>
        T.root_no_parent p₁.1 p₁.2 (h1.trans (congrArg some h))
      obtain ⟨_, _, huniq⟩ := T.unique_parent _ hv_ne
      have hu_eq : p₁.1 = p₂.1 :=
        (huniq p₁.1 ⟨p₁.2, h1⟩).trans (huniq p₂.1 ⟨p₂.2, h2⟩).symm
      have hd_eq : p₁.2 = p₂.2 := T.edge_disjoint p₂.1 p₁.2 p₂.2 _ (hu_eq ▸ h1) h2
      exact Prod.ext hu_eq hd_eq
    · have hv_ne : v ≠ T.root := (Finset.mem_erase.mp hv).1
      obtain ⟨u, ⟨d, hd⟩, _⟩ := T.unique_parent v hv_ne
      refine ⟨(u, d), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hd]⟩, ?_⟩
      simp [hd]
  have hn := T.size_pos
  omega

/-- Number of parallel tree-contraction rounds `m = 2(⌊log₂(|leaves| - 2)⌋ + 1)` (or `0` when
`|leaves| ≤ 2`). -/
noncomputable def contractRounds (T : KOrderedTree 2 A n) : ℕ :=
  if T.leaves.card ≤ 2 then 0 else 2 * (Nat.log 2 (T.leaves.card - 2) + 1)

theorem contractRounds_eq (T : KOrderedTree 2 A n) :
    T.contractRounds =
      if T.leaves.card ≤ 2 then 0 else 2 * (Nat.log 2 (T.leaves.card - 2) + 1) := by
  rfl

theorem contractRounds_lt (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary) :
    T.contractRounds < n := by
  have hsz := T.fullBinary_size_add_one hFB
  have hn := T.size_pos
  unfold contractRounds
  split_ifs with hle
  · exact hn
  · have hpos : 1 ≤ T.leaves.card - 2 := by omega
    have hlog : Nat.log 2 (T.leaves.card - 2) < T.leaves.card - 2 :=
      Nat.log_lt_self 2 (by omega)
    omega

theorem contractRounds_le (T : KOrderedTree 2 A n) :
    T.contractRounds ≤ 2 * (Nat.log 2 n + 1) := by
  unfold contractRounds
  split_ifs with hle
  · exact Nat.zero_le _
  · have hcard : T.leaves.card ≤ n :=
      (Finset.card_le_univ _).trans (by simp [Fintype.card_fin])
    have hlog : Nat.log 2 (T.leaves.card - 2) ≤ Nat.log 2 n :=
      Nat.log_mono_right (by omega)
    omega

/-! ### General parallel prune-and-bypass step on induced binary trees -/

/-- Flip a binary child direction (`0 ↔ 1`). -/
@[expose] def otherDir (d : Fin 2) : Fin 2 := if d = 0 then 1 else 0

@[simp] theorem otherDir_zero : otherDir 0 = 1 := rfl
@[simp] theorem otherDir_one : otherDir 1 = 0 := rfl

theorem otherDir_ne (d : Fin 2) : otherDir d ≠ d := by fin_cases d <;> decide

theorem otherDir_otherDir (d : Fin 2) : otherDir (otherDir d) = d := by fin_cases d <;> decide

theorem eq_otherDir_of_ne {a b : Fin 2} (h : a ≠ b) : a = otherDir b := by
  fin_cases a <;> fin_cases b <;> simp_all

theorem ne_root_of_properAnc {T : KOrderedTree k A n} {u v : Fin n}
    (h : T.ProperAnc u v) : v ≠ T.root := by
  rintro rfl
  exact T.acyclic T.root (T.properAnc_of_anc_of_properAnc (T.root_anc u) h)

theorem ne_root_of_inducedChild {T : KOrderedTree 2 A n} {L : Finset (Fin n)}
    {u v : Fin n} {d : Fin 2} (h : T.InducedChild L u d v) : v ≠ T.root := by
  obtain ⟨_, _, c, huc, hcv, _⟩ := h
  exact ne_root_of_properAnc (T.properAnc_of_edge_anc ⟨d, huc⟩ hcv)

/-- If `L ⊆ T.leaves` contains every non-internal leaf, then `L` is nonempty and
`T.root ∈ T.inducedVerts L`. -/
theorem root_mem_inducedVerts_of_extrema {T : KOrderedTree 2 A n} (hFB : T.IsFullBinary)
    {L : Finset (Fin n)} (hL_ext : ∀ l ∈ T.leaves, ¬ T.IsInternalLeaf l → l ∈ L) :
    L.Nonempty ∧ T.root ∈ T.inducedVerts L := by
  obtain ⟨l₀, _, hl₀⟩ := T.exists_leaf_descendant T.root
  have hne_leaves : 0 < T.leaves.card :=
    Finset.card_pos.mpr ⟨l₀, (T.mem_leaves_iff l₀).mpr hl₀⟩
  obtain ⟨lmin, hlmin, hrmin⟩ := T.exists_leaf_of_rank_lt hne_leaves
  have hlmin_L : lmin ∈ L := hL_ext lmin hlmin (fun h => by have := h.2.1; omega)
  refine ⟨⟨lmin, hlmin_L⟩, ?_⟩
  by_cases hrl : T.IsLeaf T.root
  · have hreq : T.root = lmin := by
      by_cases heq : T.root = lmin
      · exact heq
      · exact False.elim (heq (T.eq_of_leaf_anc hrl (T.root_anc lmin)).symm)
    exact mem_inducedVerts.mpr (Or.inl (hreq ▸ hlmin_L))
  · obtain ⟨c₀, c₁, h0, h1⟩ := exists_children_of_not_leaf hFB hrl
    obtain ⟨lmax, hlmax, hrmax⟩ := T.exists_leaf_of_rank_lt (r := T.leaves.card - 1) (by omega)
    have hlmax_L : lmax ∈ L := hL_ext lmax hlmax (fun h => by have := h.2.2; omega)
    obtain ⟨a₀, ha₀, hla₀⟩ := T.exists_leaf_descendant c₀
    obtain ⟨a₁, ha₁, hla₁⟩ := T.exists_leaf_descendant c₁
    have hc0_min : T.Anc c₀ lmin := by
      rcases T.anc_cases_fullBinary h0 h1 (T.root_anc lmin) with heq | hleft | hright
      · exact absurd (heq ▸ (T.mem_leaves_iff lmin).mp hlmin) hrl
      · exact hleft
      · have hd : T.DfsLt a₀ lmin := Or.inr ⟨T.root, 0, 1, c₀, c₁, by decide, h0, h1, ha₀, hright⟩
        have := (T.leafRank_lt_iff_dfsLt ((T.mem_leaves_iff a₀).mpr hla₀) hlmin).mpr hd
        omega
    have hc1_max : T.Anc c₁ lmax := by
      rcases T.anc_cases_fullBinary h0 h1 (T.root_anc lmax) with heq | hleft | hright
      · exact absurd (heq ▸ (T.mem_leaves_iff lmax).mp hlmax) hrl
      · have hd : T.DfsLt lmax a₁ := Or.inr ⟨T.root, 0, 1, c₀, c₁, by decide, h0, h1, hleft, ha₁⟩
        have := (T.leafRank_lt_iff_dfsLt hlmax ((T.mem_leaves_iff a₁).mpr hla₁)).mpr hd
        have := T.leafRank_lt_card ((T.mem_leaves_iff a₁).mpr hla₁)
        omega
      · exact hright
    exact mem_inducedVerts.mpr (Or.inr ⟨c₀, c₁, h0, h1, ⟨lmin, hlmin_L, hc0_min⟩,
      ⟨lmax, hlmax_L, hc1_max⟩⟩)

/-- Every internal vertex `v ∈ inducedVerts T L \ L` has both a left and a right `InducedChild`. -/
theorem exists_inducedChild_of_mem_sdiff {T : KOrderedTree 2 A n} (hFB : T.IsFullBinary)
    {L : Finset (Fin n)} {v : Fin n} (hv : v ∈ T.inducedVerts L) (hvL : v ∉ L) (d : Fin 2) :
    ∃ w, T.InducedChild L v d w := by
  rcases mem_inducedVerts.mp hv with hL | ⟨c₀, c₁, h0, h1, hd0, hd1⟩
  · exact absurd hL hvL
  · fin_cases d
    · obtain ⟨w, ⟨hwV, hcw, hmin⟩, _⟩ := T.exists_unique_min_inducedVert hFB hd0
      exact ⟨w, hv, hwV, c₀, h0, hcw, hmin⟩
    · obtain ⟨w, ⟨hwV, hcw, hmin⟩, _⟩ := T.exists_unique_min_inducedVert hFB hd1
      exact ⟨w, hv, hwV, c₁, h1, hcw, hmin⟩

/-- Every non-root vertex `v ∈ inducedVerts T L` has a unique parent and direction in `T_L`. -/
theorem exists_unique_inducedParent {T : KOrderedTree 2 A n} (hFB : T.IsFullBinary)
    {L : Finset (Fin n)} (hL_sub : ∀ l ∈ L, T.IsLeaf l) (hL_ne : L.Nonempty)
    (hr : T.root ∈ T.inducedVerts L) {v : Fin n} (hv : v ∈ T.inducedVerts L) (hvne : v ≠ T.root) :
    ∃! p : Fin n × Fin 2, T.InducedChild L p.1 p.2 v := by
  let T' := T.inducedBinaryTree hFB L hL_sub hL_ne
  obtain ⟨j, hj⟩ := T.exists_inducedEmb_eq L hv
  have hjne : j ≠ T'.root := fun h => hvne (hj.symm.trans (h ▸ T.inducedBinaryTree_root_eq hFB
    hL_sub hL_ne hr))
  obtain ⟨i, ⟨d, hd⟩, huniq⟩ := T'.unique_parent j hjne
  refine ⟨(T.inducedEmb L i, d),
    hj ▸ (T.inducedBinaryTree_succ_iff hFB hL_sub hL_ne i j d).mp hd, ?_⟩
  rintro ⟨u', d'⟩ hic'
  obtain ⟨i', hi'⟩ := T.exists_inducedEmb_eq L hic'.1
  have hs' : T'.succ i' d' = some j := (T.inducedBinaryTree_succ_iff hFB hL_sub hL_ne i' j d').mpr
    (hi'.symm ▸ hj.symm ▸ hic')
  have hi_eq : i' = i := huniq i' ⟨d', hs'⟩
  subst hi_eq
  have hd_eq : d' = d := T'.edge_disjoint i' d' d j hs' hd
  exact Prod.ext hi'.symm hd_eq

/-- If `w` is an internal leaf of `T` and a `d`-child of `v` in `T_L` (where `L` contains the
extremal leaves), then `v ≠ T.root`. -/
theorem inducedParent_ne_root_of_internal {T : KOrderedTree 2 A n}
    {L : Finset (Fin n)} (hL_ext : ∀ l ∈ T.leaves, ¬ T.IsInternalLeaf l → l ∈ L)
    {v w : Fin n} {d : Fin 2} (hw_int : T.IsInternalLeaf w) (hic : T.InducedChild L v d w) :
    v ≠ T.root := by
  rintro rfl
  obtain ⟨_, _, c, hrc, hcw, hmin⟩ := hic
  have hw_leaf := hw_int.1
  have hpos : 0 < T.leaves.card := by have := hw_int.2.2; omega
  rcases (by fin_cases d <;> simp : d = 0 ∨ d = 1) with rfl | rfl
  · obtain ⟨lmin, hlmin, hrmin⟩ := T.exists_leaf_of_rank_lt (r := 0) hpos
    have hlmin_L : lmin ∈ L := hL_ext lmin hlmin (fun h => by have := h.2.1; omega)
    have hclmin : T.Anc c lmin := by
      have hroot_nl : ¬ T.IsLeaf T.root := fun hl => by rw [hl 0] at hrc; cases hrc
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp (T.root_anc lmin) with heq | hpa
      · exact absurd (heq ▸ (T.mem_leaves_iff lmin).mp hlmin) hroot_nl
      · obtain ⟨j, c', hj, hc'l⟩ := T.exists_first_child_of_properAnc hpa
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
        · exact Option.some.inj (hj.symm.trans hrc) ▸ hc'l
        · have hd : T.DfsLt w lmin :=
            Or.inr ⟨T.root, 0, 1, c, c', by decide, hrc, hj, hcw, hc'l⟩
          have := (T.leafRank_lt_iff_dfsLt ((T.mem_leaves_iff w).mpr hw_leaf) hlmin).mpr hd
          omega
    have hwl : T.Anc w lmin := hmin lmin (mem_inducedVerts.mpr (Or.inl hlmin_L)) hclmin
    have heq := T.eq_of_leaf_anc hw_leaf hwl
    subst heq; have := hw_int.2.1; omega
  · obtain ⟨lmax, hlmax, hrmax⟩ := T.exists_leaf_of_rank_lt (r := T.leaves.card - 1) (by omega)
    have hlmax_L : lmax ∈ L := hL_ext lmax hlmax (fun h => by have := h.2.2; omega)
    have hclmax : T.Anc c lmax := by
      have hroot_nl : ¬ T.IsLeaf T.root := fun hl => by rw [hl 1] at hrc; cases hrc
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp (T.root_anc lmax) with heq | hpa
      · exact absurd (heq ▸ (T.mem_leaves_iff lmax).mp hlmax) hroot_nl
      · obtain ⟨j, c', hj, hc'l⟩ := T.exists_first_child_of_properAnc hpa
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
        · have hd : T.DfsLt lmax w :=
            Or.inr ⟨T.root, 0, 1, c', c, by decide, hj, hrc, hc'l, hcw⟩
          have := (T.leafRank_lt_iff_dfsLt hlmax ((T.mem_leaves_iff w).mpr hw_leaf)).mpr hd
          have := T.leafRank_lt_card ((T.mem_leaves_iff w).mpr hw_leaf)
          omega
        · exact Option.some.inj (hj.symm.trans hrc) ▸ hc'l
    have hwl : T.Anc w lmax := hmin lmax (mem_inducedVerts.mpr (Or.inl hlmax_L)) hclmax
    have heq := T.eq_of_leaf_anc hw_leaf hwl
    subst heq; have := hw_int.2.2; omega

/-- Helper: if `w` is a `d`-child leaf of `v` in `T_L`, and `z` is a `d`-child leaf of `u` in `T_L`
where `u` is either `v`'s parent (with `v` the `otherDir d`-child of `u`) or `v`'s
`otherDir d`-child, then no leaf in `L` lies strictly between `w` and `z` in DFS order. -/
private theorem no_leaf_between_adjacent_sameDir {T : KOrderedTree 2 A n} (hFB : T.IsFullBinary)
    {L : Finset (Fin n)} (hL_sub : ∀ l ∈ L, T.IsLeaf l)
    {a b w₁ w₂ : Fin n} {d : Fin 2}
    (hw1 : w₁ ∈ L) (hw2 : w₂ ∈ L)
    (h1 : T.InducedChild L a d w₁) (h2 : T.InducedChild L a (otherDir d) b)
    (h3 : T.InducedChild L b d w₂) :
    (d = 0 ∧ T.DfsLt w₁ w₂ ∧ ∀ l ∈ L, ¬ (T.DfsLt w₁ l ∧ T.DfsLt l w₂)) ∨
    (d = 1 ∧ T.DfsLt w₂ w₁ ∧ ∀ l ∈ L, ¬ (T.DfsLt w₂ l ∧ T.DfsLt l w₁)) := by
  obtain ⟨_, _, ca, hca, hca_w1, hmin_w1⟩ := h1
  obtain ⟨_, _, cb, hcb, hcb_b, hmin_b⟩ := h2
  obtain ⟨_, _, c2, hc2, hc2_w2, hmin_w2⟩ := h3
  have hb_nl : ¬ T.IsLeaf b := fun hl => by rw [hl d] at hc2; cases hc2
  obtain ⟨b₀, b₁, hb0, hb1⟩ := exists_children_of_not_leaf hFB hb_nl
  have hcb_w2 : T.Anc cb w₂ :=
    T.anc_trans hcb_b (T.anc_trans (Relation.ReflTransGen.single ⟨d, hc2⟩) hc2_w2)
  rcases (by fin_cases d <;> simp : d = 0 ∨ d = 1) with rfl | rfl
  · left
    have hlt : T.DfsLt w₁ w₂ := Or.inr ⟨a, 0, 1, ca, cb, by decide, hca, hcb, hca_w1, hcb_w2⟩
    refine ⟨rfl, hlt, fun l hl ⟨h1l, hl2⟩ => ?_⟩
    have hal : T.Anc a l := by
      rcases (T.dfsLt_iff_properAnc_or_lca w₁ l).mp h1l with hp | ⟨i, j, ci, cj, hij, hi, hj, hai,
        haj⟩
      · exact absurd (T.eq_of_leaf_anc (hL_sub w₁ hw1) (T.properAnc_iff.mp hp).1).symm
          (T.properAnc_iff.mp hp).2
      · have hcmp := T.anc_total_of_anc
          (T.anc_trans (Relation.ReflTransGen.single ⟨0, hca⟩) hca_w1)
          (T.anc_trans (Relation.ReflTransGen.single ⟨i, hi⟩) hai)
        rcases hcmp with ha_le | hlca_le
        · exact T.anc_trans ha_le (T.anc_trans (Relation.ReflTransGen.single ⟨j, hj⟩) haj)
        · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hlca_le with rfl | hpa
          · exact T.anc_trans (Relation.ReflTransGen.single ⟨j, hj⟩) haj
          · obtain ⟨r, cr, hcr, hcra⟩ := T.exists_first_child_of_properAnc hpa
            have hri := (T.first_child_unique hcr hi
              (T.anc_trans hcra (T.anc_trans (Relation.ReflTransGen.single ⟨0, hca⟩) hca_w1)) hai)
            have h2l : T.DfsLt w₂ l := Or.inr ⟨T.lca w₁ l, i, j, ci, cj, hij, hi, hj,
              hri.2 ▸ T.anc_trans hcra (T.anc_trans (Relation.ReflTransGen.single ⟨1, hcb⟩) hcb_w2),
              haj⟩
            exact False.elim (T.dfsLt_irrefl l (T.dfsLt_trans hl2 h2l))
    rcases T.anc_cases_fullBinary hca hcb hal with hrl | hcal | hcbl
    · subst hrl
      exact T.dfsLt_irrefl w₁ (T.dfsLt_trans h1l (Or.inl (T.properAnc_of_edge_anc ⟨0, hca⟩ hca_w1)))
    · have hwl := hmin_w1 l (mem_inducedVerts.mpr (Or.inl hl)) hcal
      have heq := T.eq_of_leaf_anc (hL_sub w₁ hw1) hwl
      exact T.dfsLt_irrefl w₁ (heq ▸ h1l)
    · have hbl := hmin_b l (mem_inducedVerts.mpr (Or.inl hl)) hcbl
      rcases T.anc_cases_fullBinary hb0 hb1 hbl with hlb | hb0l | hb1l
      · exact hb_nl (hlb ▸ hL_sub l hl)
      · have hw2l := hmin_w2 l (mem_inducedVerts.mpr (Or.inl hl))
          (Option.some.inj (hb0.symm.trans hc2) ▸ hb0l)
        have heq := T.eq_of_leaf_anc (hL_sub w₂ hw2) hw2l
        exact T.dfsLt_irrefl w₂ (heq ▸ hl2)
      · have h2l : T.DfsLt w₂ l :=
          Or.inr ⟨b, 0, 1, b₀, b₁, by decide, hb0, hb1,
            Option.some.inj (hc2.symm.trans hb0) ▸ hc2_w2, hb1l⟩
        exact T.dfsLt_irrefl l (T.dfsLt_trans hl2 h2l)
  · right
    have hlt : T.DfsLt w₂ w₁ := Or.inr ⟨a, 0, 1, cb, ca, by decide, hcb, hca, hcb_w2, hca_w1⟩
    refine ⟨rfl, hlt, fun l hl ⟨h2l, hl1⟩ => ?_⟩
    have hal : T.Anc a l := by
      rcases (T.dfsLt_iff_properAnc_or_lca l w₁).mp hl1 with hp | ⟨i, j, ci, cj, hij, hi, hj, hai,
        haj⟩
      · exact absurd (T.eq_of_leaf_anc (hL_sub l hl) (T.properAnc_iff.mp hp).1).symm
          (T.properAnc_iff.mp hp).2
      · have hcmp := T.anc_total_of_anc
          (T.anc_trans (Relation.ReflTransGen.single ⟨1, hca⟩) hca_w1)
          (T.anc_trans (Relation.ReflTransGen.single ⟨j, hj⟩) haj)
        rcases hcmp with ha_le | hlca_le
        · exact T.anc_trans ha_le (T.anc_trans (Relation.ReflTransGen.single ⟨i, hi⟩) hai)
        · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hlca_le with rfl | hpa
          · exact T.anc_trans (Relation.ReflTransGen.single ⟨i, hi⟩) hai
          · obtain ⟨r, cr, hcr, hcra⟩ := T.exists_first_child_of_properAnc hpa
            have hrj := (T.first_child_unique hcr hj
              (T.anc_trans hcra (T.anc_trans (Relation.ReflTransGen.single ⟨1, hca⟩) hca_w1)) haj)
            have hl2 : T.DfsLt l w₂ := Or.inr ⟨T.lca l w₁, i, j, ci, cj, hij, hi, hj, hai,
              hrj.2 ▸ T.anc_trans hcra (T.anc_trans (Relation.ReflTransGen.single ⟨0, hcb⟩) hcb_w2)⟩
            exact False.elim (T.dfsLt_irrefl l (T.dfsLt_trans hl2 h2l))
    rcases T.anc_cases_fullBinary hcb hca hal with hrl | hcbl | hcal
    · subst hrl
      rw [hL_sub l hl 1] at hca; cases hca
    · have hbl := hmin_b l (mem_inducedVerts.mpr (Or.inl hl)) hcbl
      rcases T.anc_cases_fullBinary hb0 hb1 hbl with hlb | hb0l | hb1l
      · exact hb_nl (hlb ▸ hL_sub l hl)
      · have hl2 : T.DfsLt l w₂ :=
          Or.inr ⟨b, 0, 1, b₀, b₁, by decide, hb0, hb1, hb0l,
            Option.some.inj (hc2.symm.trans hb1) ▸ hc2_w2⟩
        exact T.dfsLt_irrefl l (T.dfsLt_trans hl2 h2l)
      · have hw2l := hmin_w2 l (mem_inducedVerts.mpr (Or.inl hl))
          (Option.some.inj (hb1.symm.trans hc2) ▸ hb1l)
        have heq := T.eq_of_leaf_anc (hL_sub w₂ hw2) hw2l
        exact T.dfsLt_irrefl w₂ (heq ▸ h2l)
    · have hwl := hmin_w1 l (mem_inducedVerts.mpr (Or.inl hl)) hcal
      have heq := T.eq_of_leaf_anc (hL_sub w₁ hw1) hwl
      exact T.dfsLt_irrefl w₁ (heq ▸ hl1)

/-- Abstract parallel prune-and-bypass step: given a non-adjacent subset `W ⊆ L` of internal leaves
that are all `d`-children in `T_L`, characterizes `inducedVerts (L \ W)`, `InducedChild (L \ W)`,
and the 5-piece disjoint partition of each contraction pattern `(u', w')`. -/
theorem parallelPruneStep {T : KOrderedTree 2 A n} (hFB : T.IsFullBinary)
    {L W : Finset (Fin n)} (hL_sub : ∀ l ∈ L, T.IsLeaf l)
    (hL_ext : ∀ l ∈ T.leaves, ¬ T.IsInternalLeaf l → l ∈ L)
    (d : Fin 2) (hWL : W ⊆ L) (hW_int : ∀ w ∈ W, T.IsInternalLeaf w)
    (hW_dir : ∀ w ∈ W, ∃ v, T.InducedChild L v d w)
    (hW_nonadj : ∀ w₁ ∈ W, ∀ w₂ ∈ W, T.DfsLt w₁ w₂ → ∃ l ∈ L, T.DfsLt w₁ l ∧ T.DfsLt l w₂) :
    let L' := L \ W
    let isPrunedParent : Fin n → Prop := fun v => ∃ w ∈ W, T.InducedChild L v d w
    (∀ x, x ∈ T.inducedVerts L' ↔ x ∈ T.inducedVerts L ∧ x ∉ W ∧ ¬ isPrunedParent x) ∧
    (∀ w ∈ W, ∃ v u d_u w' u',
      T.InducedChild L u d_u v ∧ T.InducedChild L v d w ∧ T.InducedChild L v (otherDir d) w' ∧
      T.succ u d_u = some u' ∧ T.InducedChild L' u d_u w' ∧
      (Pattern.context u' w').IsValid T ∧
      (∀ x, (Pattern.context u' w').Covers T x ↔ T.EdgeRegion u d_u w' x) ∧
      (∀ x, T.EdgeRegion u d_u w' x ↔
        x = v ∨ x = w ∨ T.EdgeRegion u d_u v x ∨ T.EdgeRegion v d w x ∨
          T.EdgeRegion v (otherDir d) w' x)) ∧
    (∀ a d_a b, T.InducedChild L' a d_a b ↔
      (T.InducedChild L a d_a b ∧ ¬ isPrunedParent a ∧ b ∉ W ∧ ¬ isPrunedParent b) ∨
      (∃ w ∈ W, ∃ v, T.InducedChild L a d_a v ∧ T.InducedChild L v d w ∧
        T.InducedChild L v (otherDir d) b)) := by
  intro L' isPrunedParent
  obtain ⟨hL_ne, hrL⟩ := T.root_mem_inducedVerts_of_extrema hFB hL_ext
  have hL'_ext : ∀ l ∈ T.leaves, ¬ T.IsInternalLeaf l → l ∈ L' := fun l hl hni =>
    Finset.mem_sdiff.mpr ⟨hL_ext l hl hni, fun hw => hni (hW_int l hw)⟩
  obtain ⟨hL'_ne, hrL'⟩ := T.root_mem_inducedVerts_of_extrema hFB hL'_ext
  -- Step 1: characterize `inducedVerts L'`
  have hvis : ∀ x, x ∈ T.inducedVerts L' ↔ x ∈ T.inducedVerts L ∧ x ∉ W ∧ ¬ isPrunedParent x := by
    intro x
    constructor
    · intro hx'
      rcases mem_inducedVerts.mp hx' with hxL' | ⟨c₀, c₁, h0, h1, ⟨l₀, hl0', ha0⟩, ⟨l₁, hl1', ha1⟩⟩
      · have hxL : x ∈ L := (Finset.mem_sdiff.mp hxL').1
        have hxW : x ∉ W := (Finset.mem_sdiff.mp hxL').2
        refine ⟨mem_inducedVerts.mpr (Or.inl hxL), hxW, fun ⟨w, _, _, _, c, hxc, _, _⟩ => ?_⟩
        rw [hL_sub x hxL d] at hxc; cases hxc
      · have hl0 : l₀ ∈ L := (Finset.mem_sdiff.mp hl0').1
        have hl1 : l₁ ∈ L := (Finset.mem_sdiff.mp hl1').1
        have hxV : x ∈ T.inducedVerts L :=
          mem_inducedVerts.mpr (Or.inr ⟨c₀, c₁, h0, h1, ⟨l₀, hl0, ha0⟩, ⟨l₁, hl1, ha1⟩⟩)
        have hxW : x ∉ W := fun h => by rw [hL_sub x (hWL h) 0] at h0; cases h0
        refine ⟨hxV, hxW, fun ⟨w, hwW, _, _, c, hxc, hcw, hmin⟩ => ?_⟩
        fin_cases d
        · have hce : c = c₀ := Option.some.inj (hxc.symm.trans h0)
          have hwl0 := hmin l₀ (mem_inducedVerts.mpr (Or.inl hl0)) (hce.symm ▸ ha0)
          have heq := T.eq_of_leaf_anc (hL_sub w (hWL hwW)) hwl0
          exact (Finset.mem_sdiff.mp hl0').2 (heq ▸ hwW)
        · have hce : c = c₁ := Option.some.inj (hxc.symm.trans h1)
          have hwl1 := hmin l₁ (mem_inducedVerts.mpr (Or.inl hl1)) (hce.symm ▸ ha1)
          have heq := T.eq_of_leaf_anc (hL_sub w (hWL hwW)) hwl1
          exact (Finset.mem_sdiff.mp hl1').2 (heq ▸ hwW)
    · rintro ⟨hxV, hxW, hxP⟩
      rcases mem_inducedVerts.mp hxV with hxL | ⟨c₀, c₁, h0, h1, hd0, hd1⟩
      · exact mem_inducedVerts.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hxL, hxW⟩))
      · -- Show both `T[c₀]` and `T[c₁]` contain a leaf of `L'`
        have hsub_nonempty : ∀ (r : Fin 2) (cr : Fin n),
            T.succ x r = some cr → (∃ l ∈ L, T.Anc cr l) → ∃ l ∈ L', T.Anc cr l := by
          intro r cr hxr hdesc
          obtain ⟨v, ⟨hvV, hcrv, hmin⟩, _⟩ := T.exists_unique_min_inducedVert hFB hdesc
          have hic_xv : T.InducedChild L x r v := ⟨hxV, hvV, cr, hxr, hcrv, hmin⟩
          by_cases hvW : v ∈ W
          · have hr_ne : r ≠ d := fun heq => hxP ⟨v, hvW, heq ▸ hic_xv⟩
            obtain ⟨vp, hvp⟩ := hW_dir v hvW
            have hvne : v ≠ T.root := ne_root_of_inducedChild hic_xv
            obtain ⟨_, _, huniq⟩ := T.exists_unique_inducedParent hFB hL_sub hL_ne hrL hvV hvne
            have hp_eq : (vp, d) = (x, r) := (huniq (vp, d) hvp).trans (huniq (x, r) hic_xv).symm
            exact absurd (congrArg Prod.snd hp_eq).symm hr_ne
          · have hwalk : ∀ z, z ∈ T.inducedVerts L → z ∉ W → ∃ l ∈ L', T.Anc z l := by
              classical
              have hwf2 : WellFounded (fun a b : Fin n => T.ProperAnc b a) := by
                refine Subrelation.wf (fun {a b} h => ?_) (InvImage.wf (fun u : Fin n =>
                  (Finset.univ.filter fun q => T.ProperAnc u q).card) Nat.lt_wfRel.wf)
                apply Finset.card_lt_card
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨fun q hq => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
                  exact T.properAnc_trans h hq, fun heq => by
                  have hm : a ∈ Finset.univ.filter fun q => T.ProperAnc b q := by simp [h]
                  rw [← heq] at hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
                  exact T.acyclic a hm⟩
              intro z
              induction z using hwf2.induction with
              | h z ihz =>
                  intro hzV hz_nW
                  by_cases hzL : z ∈ L
                  · exact ⟨z, Finset.mem_sdiff.mpr ⟨hzL, hz_nW⟩, T.anc_refl z⟩
                  · obtain ⟨z', hz'⟩ := T.exists_inducedChild_of_mem_sdiff hFB hzV hzL (otherDir d)
                    have ⟨_, hz'V, cz', hcz', hcz'z', _⟩ := hz'
                    have hz'_notW : z' ∉ W := by
                      intro hz'W
                      obtain ⟨zp, hzp⟩ := hW_dir z' hz'W
                      have hz'ne : z' ≠ T.root := ne_root_of_inducedChild hz'
                      obtain ⟨_, _, huniq⟩ :=
                        T.exists_unique_inducedParent hFB hL_sub hL_ne hrL hz'V hz'ne
                      have := congrArg Prod.snd ((huniq (zp, d) hzp).trans
                        (huniq (z, otherDir d) hz').symm)
                      exact (otherDir_ne d) this.symm
                    have hzz' : T.ProperAnc z z' :=
                      T.properAnc_of_edge_anc ⟨otherDir d, hcz'⟩ hcz'z'
                    obtain ⟨l, hl', hz'l⟩ := ihz z' hzz' hz'V hz'_notW
                    exact ⟨l, hl', T.anc_trans (Relation.TransGen.to_reflTransGen hzz') hz'l⟩
            obtain ⟨l, hl', hvl⟩ := hwalk v hvV hvW
            exact ⟨l, hl', T.anc_trans hcrv hvl⟩
        exact mem_inducedVerts.mpr (Or.inr ⟨c₀, c₁, h0, h1, hsub_nonempty 0 c₀ h0 hd0,
          hsub_nonempty 1 c₁ h1 hd1⟩)
  -- Step 2: no-collision lemmas for pruned parents
  have hno_coll : ∀ w ∈ W, ∀ v u d_u w',
      T.InducedChild L u d_u v → T.InducedChild L v d w → T.InducedChild L v (otherDir d) w' →
      ¬ isPrunedParent u ∧ ¬ isPrunedParent w' ∧ w' ∉ W := by
    intro w hwW v u d_u w' huv hvw hvw'
    have hw'_notW : w' ∉ W := by
      intro hw'W
      obtain ⟨vp, hvp⟩ := hW_dir w' hw'W
      have hw'ne : w' ≠ T.root := ne_root_of_inducedChild hvw'
      obtain ⟨_, _, huniq⟩ := T.exists_unique_inducedParent hFB hL_sub hL_ne hrL hvw'.2.1 hw'ne
      have := congrArg Prod.snd ((huniq (vp, d) hvp).trans (huniq (v, otherDir d) hvw').symm)
      exact (otherDir_ne d) this.symm
    refine ⟨?_, ?_, hw'_notW⟩
    · rintro ⟨w₂, hw2W, huw2⟩
      have hdu_eq : d_u = otherDir d := by
        by_contra hne
        have hdu_d : d_u = d := eq_otherDir_of_ne (by simpa [otherDir_otherDir] using hne) |>
          fun h => by rwa [otherDir_otherDir] at h
        rw [hdu_d] at huv
        have hv_eq := T.inducedChild_unique huv huw2
        subst hv_eq
        obtain ⟨_, _, c, hvc, _, _⟩ := hvw
        rw [hL_sub v (hWL hw2W) d] at hvc; cases hvc
      subst hdu_eq
      rcases no_leaf_between_adjacent_sameDir hFB hL_sub (hWL hw2W) (hWL hwW) huw2 huv hvw with
        ⟨_, hlt, hno⟩ | ⟨_, hlt, hno⟩
      · obtain ⟨l, hlL, h1, h2⟩ := hW_nonadj w₂ hw2W w hwW hlt
        exact hno l hlL ⟨h1, h2⟩
      · obtain ⟨l, hlL, h1, h2⟩ := hW_nonadj w hwW w₂ hw2W hlt
        exact hno l hlL ⟨h1, h2⟩
    · rintro ⟨w₂, hw2W, hw'w2⟩
      rcases no_leaf_between_adjacent_sameDir hFB hL_sub (hWL hwW) (hWL hw2W) hvw hvw' hw'w2 with
        ⟨_, hlt, hno⟩ | ⟨_, hlt, hno⟩
      · obtain ⟨l, hlL, h1, h2⟩ := hW_nonadj w hwW w₂ hw2W hlt
        exact hno l hlL ⟨h1, h2⟩
      · obtain ⟨l, hlL, h1, h2⟩ := hW_nonadj w₂ hw2W w hwW hlt
        exact hno l hlL ⟨h1, h2⟩
  -- Step 3: new bypass edge `T.InducedChild L' u d_u w'`
  have hnew_edge : ∀ w ∈ W, ∀ v u d_u w',
      T.InducedChild L u d_u v → T.InducedChild L v d w → T.InducedChild L v (otherDir d) w' →
      T.InducedChild L' u d_u w' := by
    intro w hwW v u d_u w' huv hvw hvw'
    obtain ⟨hu_np, hw'_np, hw'_nW⟩ := hno_coll w hwW v u d_u w' huv hvw hvw'
    have hu_nW : u ∉ W := fun h => by
      obtain ⟨_, _, c, huc, _, _⟩ := huv; rw [hL_sub u (hWL h) d_u] at huc; cases huc
    have huV' : u ∈ T.inducedVerts L' := (hvis u).mpr ⟨huv.1, hu_nW, hu_np⟩
    have hw'V' : w' ∈ T.inducedVerts L' := (hvis w').mpr ⟨hvw'.2.1, hw'_nW, hw'_np⟩
    have ⟨_, _, u', huu', hu'v, hmin_v⟩ := huv
    have ⟨_, _, v1, hvv1, hv1w', hmin_w'⟩ := hvw'
    have ⟨_, _, v0, hvv0, hv0w, hmin_w⟩ := hvw
    refine ⟨huV', hw'V', u', huu',
      T.anc_trans hu'v (T.anc_trans (Relation.ReflTransGen.single ⟨otherDir d, hvv1⟩) hv1w'),
      fun x hxV' hu'x => ?_⟩
    have hxV := ((hvis x).mp hxV').1
    have hx_nW := ((hvis x).mp hxV').2.1
    have hx_np := ((hvis x).mp hxV').2.2
    have hvx : T.Anc v x := hmin_v x hxV hu'x
    have hv_ne : x ≠ v := fun heq => hx_np ⟨w, hwW, heq ▸ hvw⟩
    have hv_nl : ¬ T.IsLeaf v := fun hl => by rw [hl d] at hvv0; cases hvv0
    obtain ⟨c₀, c₁, hc0, hc1⟩ := exists_children_of_not_leaf hFB hv_nl
    rcases T.anc_cases_fullBinary hc0 hc1 hvx with heq | hleft | hright
    · exact absurd heq hv_ne
    · rcases (by fin_cases d <;> simp : d = 0 ∨ d = 1) with rfl | rfl
      · have hwx := hmin_w x hxV (Option.some.inj (hc0.symm.trans hvv0) ▸ hleft)
        exact absurd (T.eq_of_leaf_anc (hL_sub w (hWL hwW)) hwx ▸ hwW) hx_nW
      · exact hmin_w' x hxV (Option.some.inj (hc0.symm.trans hvv1) ▸ hleft)
    · rcases (by fin_cases d <;> simp : d = 0 ∨ d = 1) with rfl | rfl
      · exact hmin_w' x hxV (Option.some.inj (hc1.symm.trans hvv1) ▸ hright)
      · have hwx := hmin_w x hxV (Option.some.inj (hc1.symm.trans hvv0) ▸ hright)
        exact absurd (T.eq_of_leaf_anc (hL_sub w (hWL hwW)) hwx ▸ hwW) hx_nW
  -- Step 4: untouched edge preservation
  have huntouched : ∀ a d_a b,
      T.InducedChild L a d_a b → ¬ isPrunedParent a → b ∉ W → ¬ isPrunedParent b →
      T.InducedChild L' a d_a b := by
    intro a d_a b hab ha_np hb_nW hb_np
    have ha_nW : a ∉ W := fun h => by
      obtain ⟨_, _, c, hac, _, _⟩ := hab; rw [hL_sub a (hWL h) d_a] at hac; cases hac
    obtain ⟨haV, hbV, c, hac, hcb, hmin⟩ := hab
    exact ⟨(hvis a).mpr ⟨haV, ha_nW, ha_np⟩, (hvis b).mpr ⟨hbV, hb_nW, hb_np⟩,
      c, hac, hcb, fun x hxV' hcx => hmin x ((hvis x).mp hxV').1 hcx⟩
  refine ⟨hvis, ?_, ?_⟩
  · intro w hwW
    obtain ⟨v, hvw⟩ := hW_dir w hwW
    have hvne : v ≠ T.root := T.inducedParent_ne_root_of_internal hL_ext (hW_int w hwW) hvw
    obtain ⟨⟨u, d_u⟩, huv, _⟩ := T.exists_unique_inducedParent hFB hL_sub hL_ne hrL hvw.1 hvne
    have hv_nL : v ∉ L := fun h => by
      obtain ⟨_, _, c, hvc, _, _⟩ := hvw; rw [hL_sub v h d] at hvc; cases hvc
    obtain ⟨w', hvw'⟩ := T.exists_inducedChild_of_mem_sdiff hFB hvw.1 hv_nL (otherDir d)
    have ⟨_, _, u', huu', hu'v, hmin_v⟩ := huv
    have ⟨_, _, v0, hvv0, hv0w, hmin_w⟩ := hvw
    have ⟨_, _, v1, hvv1, hv1w', hmin_w'⟩ := hvw'
    have hpa : T.ProperAnc u' w' :=
      T.properAnc_of_anc_of_properAnc hu'v (T.properAnc_of_edge_anc ⟨otherDir d, hvv1⟩ hv1w')
    have hcov_er : ∀ x, (Pattern.context u' w').Covers T x ↔ T.EdgeRegion u d_u w' x := by
      intro x; constructor
      · rintro ⟨h1, h2⟩; exact ⟨u', huu', h1, h2⟩
      · rintro ⟨c, huc, h1, h2⟩
        exact ⟨Option.some.inj (huc.symm.trans huu') ▸ h1, h2⟩
    have hpart : ∀ x, T.EdgeRegion u d_u w' x ↔
        x = v ∨ x = w ∨ T.EdgeRegion u d_u v x ∨ T.EdgeRegion v d w x ∨
          T.EdgeRegion v (otherDir d) w' x := by
      intro x; constructor
      · rintro ⟨c, huc, hcx, hnotw'⟩
        have hce : c = u' := Option.some.inj (huc.symm.trans huu')
        rw [hce] at hcx
        by_cases hvx : T.Anc v x
        · by_cases hxv : x = v
          · exact Or.inl hxv
          · have hv_nl : ¬ T.IsLeaf v := fun hl => by rw [hl d] at hvv0; cases hvv0
            obtain ⟨c₀, c₁, hc0, hc1⟩ := exists_children_of_not_leaf hFB hv_nl
            rcases T.anc_cases_fullBinary hc0 hc1 hvx with rfl | hleft | hright
            · exact absurd rfl hxv
            · rcases (by fin_cases d <;> simp : d = 0 ∨ d = 1) with rfl | rfl
              · have hv0x : T.Anc v0 x := Option.some.inj (hc0.symm.trans hvv0) ▸ hleft
                by_cases hwx : T.Anc w x
                · exact Or.inr (Or.inl (T.eq_of_leaf_anc (hL_sub w (hWL hwW)) hwx))
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v0, hvv0, hv0x, hwx⟩)))
              · have hv1x : T.Anc v1 x := Option.some.inj (hc0.symm.trans hvv1) ▸ hleft
                exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v1, hvv1, hv1x, hnotw'⟩)))
            · rcases (by fin_cases d <;> simp : d = 0 ∨ d = 1) with rfl | rfl
              · have hv1x : T.Anc v1 x := Option.some.inj (hc1.symm.trans hvv1) ▸ hright
                exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v1, hvv1, hv1x, hnotw'⟩)))
              · have hv0x : T.Anc v0 x := Option.some.inj (hc1.symm.trans hvv0) ▸ hright
                by_cases hwx : T.Anc w x
                · exact Or.inr (Or.inl (T.eq_of_leaf_anc (hL_sub w (hWL hwW)) hwx))
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v0, hvv0, hv0x, hwx⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨u', huu', hcx, hvx⟩))
      · rintro (hxv | hxw | ⟨c, huc, hcx, hnotv⟩ | ⟨c, hvc, hcx, _⟩ | ⟨c, hvc, hcx, hnotw'⟩)
        · rw [hxv]
          exact ⟨u', huu', hu'v, fun hw'v =>
            T.acyclic v (T.properAnc_of_properAnc_of_anc
              (T.properAnc_of_edge_anc ⟨otherDir d, hvv1⟩ hv1w') hw'v)⟩
        · rw [hxw]
          exact ⟨u', huu', T.anc_trans hu'v (T.anc_trans (Relation.ReflTransGen.single ⟨d, hvv0⟩)
            hv0w), fun hw'w => T.succ_anc_disjoint (otherDir_ne d) hvv1 hvv0
              (T.anc_trans hv1w' hw'w) hv0w⟩
        · have hce : c = u' := Option.some.inj (huc.symm.trans huu'); rw [hce] at hcx
          refine ⟨u', huu', hcx, fun hw'x => hnotv ?_⟩
          exact T.anc_trans (T.anc_trans (Relation.ReflTransGen.single ⟨otherDir d,
            hvv1⟩) hv1w') hw'x
        · have hce : c = v0 := Option.some.inj (hvc.symm.trans hvv0); rw [hce] at hcx
          refine ⟨u', huu', T.anc_trans hu'v (T.anc_trans (Relation.ReflTransGen.single ⟨d, hvv0⟩)
            hcx), fun hw'x => T.succ_anc_disjoint (otherDir_ne d) hvv1 hvv0
              (T.anc_trans hv1w' hw'x) hcx⟩
        · have hce : c = v1 := Option.some.inj (hvc.symm.trans hvv1); rw [hce] at hcx
          exact ⟨u', huu', T.anc_trans hu'v (T.anc_trans
            (Relation.ReflTransGen.single ⟨otherDir d, hvv1⟩) hcx), hnotw'⟩
    exact ⟨v, u, d_u, w', u', huv, hvw, hvw', huu',
      hnew_edge w hwW v u d_u w' huv hvw hvw', hpa, hcov_er, hpart⟩
  · intro a d_a b
    constructor
    · intro hab'
      obtain ⟨haV', hbV', c, hac, hcb, hmin'⟩ := hab'
      have haV := ((hvis a).mp haV').1
      have ha_np := ((hvis a).mp haV').2.2
      have hbV := ((hvis b).mp hbV').1
      have hb_nW := ((hvis b).mp hbV').2.1
      have hb_np := ((hvis b).mp hbV').2.2
      have ha_nL : a ∉ L := fun h => by rw [hL_sub a h d_a] at hac; cases hac
      obtain ⟨v, hav⟩ := T.exists_inducedChild_of_mem_sdiff hFB haV ha_nL d_a
      by_cases hv_eq : v = b
      · subst hv_eq; exact Or.inl ⟨hav, ha_np, hb_nW, hb_np⟩
      · right
        have hv_nV' : v ∉ T.inducedVerts L' := by
          intro hvV'
          obtain ⟨_, _, c', hac', hc'v, hmin_v⟩ := hav
          have hce : c' = c := Option.some.inj (hac'.symm.trans hac); subst hce
          exact hv_eq (T.anc_antisymm (hmin_v b hbV hcb) (hmin' v hvV' hc'v))
        by_cases hvW : v ∈ W
        · obtain ⟨vp, hvp⟩ := hW_dir v hvW
          have hvne : v ≠ T.root := ne_root_of_inducedChild hav
          obtain ⟨_, _, huniq⟩ := T.exists_unique_inducedParent hFB hL_sub hL_ne hrL hav.2.1 hvne
          have hp_eq := (huniq (vp, d) hvp).trans (huniq (a, d_a) hav).symm
          have hda_eq : d_a = d := (congrArg Prod.snd hp_eq).symm
          exact False.elim (ha_np ⟨v, hvW, hda_eq ▸ hav⟩)
        · have hv_pp : isPrunedParent v := by
            by_contra hnp; exact hv_nV' ((hvis v).mpr ⟨hav.2.1, hvW, hnp⟩)
          obtain ⟨w, hwW, hvw⟩ := hv_pp
          have hv_nL : v ∉ L := fun h => by
            obtain ⟨_, _, cv, hvc, _, _⟩ := hvw; rw [hL_sub v h d] at hvc; cases hvc
          obtain ⟨w', hvw'⟩ := T.exists_inducedChild_of_mem_sdiff hFB hav.2.1 hv_nL (otherDir d)
          have hnew := hnew_edge w hwW v a d_a w' hav hvw hvw'
          have hbw' : b = w' := T.inducedChild_unique ⟨haV', hbV', c, hac, hcb, hmin'⟩ hnew
          subst hbw'
          exact ⟨w, hwW, v, hav, hvw, hvw'⟩
    · rintro (⟨hab, ha_np, hb_nW, hb_np⟩ | ⟨w, hwW, v, hav, hvw, hvw'⟩)
      · exact huntouched a d_a b hab ha_np hb_nW hb_np
      · exact hnew_edge w hwW v a d_a b hav hvw hvw'

/-! ### Parallel tree-contraction sequence and `CP(T)` -/

/-- Leaves remaining at even round `2 * r`: extremal leaves plus internal leaves whose 1-based rank
is divisible by `2 ^ r`. -/
noncomputable def contractLeavesEven (T : KOrderedTree 2 A n) (r : ℕ) : Finset (Fin n) :=
  let _ := Classical.decPred fun l => ¬ T.IsInternalLeaf l ∨ 2 ^ r ∣ T.leafRank l
  T.leaves.filter fun l => ¬ T.IsInternalLeaf l ∨ 2 ^ r ∣ T.leafRank l

theorem mem_contractLeavesEven (T : KOrderedTree 2 A n) (r : ℕ) (l : Fin n) :
    l ∈ T.contractLeavesEven r ↔ l ∈ T.leaves ∧ (¬ T.IsInternalLeaf l ∨ 2 ^ r ∣ T.leafRank l) := by
  classical simp [contractLeavesEven]

/-- Leaves pruned in round `i`: odd-ranked internal leaves in `L_{2*(i/2)}` that are left children
(when `i` is even) or right children (when `i` is odd) in `T_{2*(i/2)}`. -/
@[expose] def PrunedAt (T : KOrderedTree 2 A n) (i : ℕ) (w : Fin n) : Prop :=
  let r := i / 2
  let d : Fin 2 := if i % 2 = 0 then 0 else 1
  T.IsInternalLeaf w ∧ w ∈ T.contractLeavesEven r ∧ ¬ (2 ^ (r + 1) ∣ T.leafRank w) ∧
    ∃ v, T.InducedChild (T.contractLeavesEven r) v d w

theorem prunedAt_iff (T : KOrderedTree 2 A n) (i : ℕ) (w : Fin n) :
    T.PrunedAt i w ↔
      T.IsInternalLeaf w ∧ w ∈ T.contractLeavesEven (i / 2) ∧
        ¬ (2 ^ (i / 2 + 1) ∣ T.leafRank w) ∧
        ∃ v, T.InducedChild (T.contractLeavesEven (i / 2)) v (if i % 2 = 0 then 0 else 1) w := by
  rfl

/-- Leaves remaining at round `i`: `L_{2r}` when `i = 2r`, and `L_{2r} \ PrunedAt (2r)` when
`i = 2r + 1`. -/
noncomputable def contractLeaves (T : KOrderedTree 2 A n) (i : ℕ) : Finset (Fin n) :=
  let _ := Classical.decPred (T.PrunedAt (2 * (i / 2)))
  if i % 2 = 0 then T.contractLeavesEven (i / 2)
  else (T.contractLeavesEven (i / 2)).filter fun w => ¬ T.PrunedAt (2 * (i / 2)) w

theorem mem_contractLeaves (T : KOrderedTree 2 A n) (i : ℕ) (w : Fin n) :
    w ∈ T.contractLeaves i ↔
      if i % 2 = 0 then w ∈ T.contractLeavesEven (i / 2)
      else w ∈ T.contractLeavesEven (i / 2) ∧ ¬ T.PrunedAt (2 * (i / 2)) w := by
  classical
  unfold contractLeaves
  split_ifs <;> simp

theorem contractLeaves_sub_leaves (T : KOrderedTree 2 A n) (i : ℕ) :
    ∀ l ∈ T.contractLeaves i, T.IsLeaf l := by
  classical
  intro l hl
  unfold contractLeaves at hl
  split_ifs at hl
  · exact (T.mem_leaves_iff l).mp ((T.mem_contractLeavesEven _ l).mp hl).1
  · exact (T.mem_leaves_iff l).mp ((T.mem_contractLeavesEven _ l).mp (Finset.mem_filter.mp hl).1).1

theorem contractLeaves_extrema (T : KOrderedTree 2 A n) (i : ℕ) :
    ∀ l ∈ T.leaves, ¬ T.IsInternalLeaf l → l ∈ T.contractLeaves i := by
  classical
  intro l hl hni
  unfold contractLeaves
  split_ifs
  · exact (T.mem_contractLeavesEven _ l).mpr ⟨hl, Or.inl hni⟩
  · exact Finset.mem_filter.mpr ⟨(T.mem_contractLeavesEven _ l).mpr ⟨hl, Or.inl hni⟩,
      fun hp => hni hp.1⟩

theorem contractLeaves_zero (T : KOrderedTree 2 A n) : T.contractLeaves 0 = T.leaves := by
  classical
  ext l; simp [contractLeaves, mem_contractLeavesEven]

/-- The `i`-th contracted binary tree `T_i := inducedBinaryTree T (contractLeaves T i)`. -/
@[expose] noncomputable def contractTree (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary) (i : ℕ) :
    KOrderedTree 2 A (T.inducedVerts (T.contractLeaves i)).card :=
  T.inducedBinaryTree hFB (T.contractLeaves i) (T.contractLeaves_sub_leaves i)
    (T.root_mem_inducedVerts_of_extrema hFB (T.contractLeaves_extrema i)).1

theorem contractTree_eq (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary) (i : ℕ) :
    T.contractTree hFB i = T.inducedBinaryTree hFB (T.contractLeaves i)
      (T.contractLeaves_sub_leaves i)
      (T.root_mem_inducedVerts_of_extrema hFB (T.contractLeaves_extrema i)).1 := by rfl

/-- Verification that each round `i → i + 1` satisfies all hypotheses of `parallelPruneStep`. -/
theorem contractStep_hyps (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary) (i : ℕ) :
    let W := let _ := Classical.decPred (T.PrunedAt i); Finset.univ.filter (T.PrunedAt i)
    let d : Fin 2 := if i % 2 = 0 then 0 else 1
    W ⊆ T.contractLeaves i ∧
    (∀ w ∈ W, T.IsInternalLeaf w) ∧
    (∀ w ∈ W, ∃ v, T.InducedChild (T.contractLeaves i) v d w) ∧
    (∀ w₁ ∈ W, ∀ w₂ ∈ W, T.DfsLt w₁ w₂ →
      ∃ l ∈ T.contractLeaves i, T.DfsLt w₁ l ∧ T.DfsLt l w₂) ∧
    T.contractLeaves (i + 1) = T.contractLeaves i \ W := by
  classical
  intro W d
  let r := i / 2
  have hnonadj_even : ∀ w₁ w₂, T.IsInternalLeaf w₁ → T.IsInternalLeaf w₂ →
      w₁ ∈ T.contractLeavesEven r → w₂ ∈ T.contractLeavesEven r →
      ¬ (2 ^ (r + 1) ∣ T.leafRank w₁) → ¬ (2 ^ (r + 1) ∣ T.leafRank w₂) →
      T.DfsLt w₁ w₂ → ∃ l ∈ T.contractLeavesEven (r + 1), T.DfsLt w₁ l ∧ T.DfsLt l w₂ := by
    intro w₁ w₂ hi1 hi2 hm1 hm2 hnd1 hnd2 hlt
    have hd1 : 2 ^ r ∣ T.leafRank w₁ :=
      ((T.mem_contractLeavesEven r w₁).mp hm1).2.resolve_left (not_not.mpr hi1)
    have hd2 : 2 ^ r ∣ T.leafRank w₂ :=
      ((T.mem_contractLeavesEven r w₂).mp hm2).2.resolve_left (not_not.mpr hi2)
    obtain ⟨q₁, hq1⟩ := hd1
    obtain ⟨q₂, hq2⟩ := hd2
    have hq1_odd : q₁ % 2 = 1 := by
      by_contra h
      have h0 : q₁ % 2 = 0 := by omega
      obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h0
      exact hnd1 ⟨t, by rw [hq1, ht, pow_succ]; ring⟩
    have hq2_odd : q₂ % 2 = 1 := by
      by_contra h
      have h0 : q₂ % 2 = 0 := by omega
      obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h0
      exact hnd2 ⟨t, by rw [hq2, ht, pow_succ]; ring⟩
    have hpow_pos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
    have hr12 : T.leafRank w₁ < T.leafRank w₂ :=
      (T.leafRank_lt_iff_dfsLt ((T.mem_leaves_iff w₁).mpr hi1.1)
        ((T.mem_leaves_iff w₂).mpr hi2.1)).mpr hlt
    have hq1_lt_q2 : q₁ < q₂ := Nat.lt_of_mul_lt_mul_left (hq1 ▸ hq2 ▸ hr12)
    have hq12 : q₁ + 1 < q₂ := by omega
    have hlt_card : (q₁ + 1) * 2 ^ r < T.leaves.card := by
      have := T.leafRank_lt_card ((T.mem_leaves_iff w₂).mpr hi2.1)
      nlinarith
    obtain ⟨l, hl, hlr⟩ := T.exists_leaf_of_rank_lt hlt_card
    have hd_next : 2 ^ (r + 1) ∣ T.leafRank l := by
      have heven : 2 ∣ q₁ + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      obtain ⟨t, ht⟩ := heven
      exact ⟨t, by rw [hlr, ht, pow_succ]; ring⟩
    refine ⟨l, (T.mem_contractLeavesEven (r + 1) l).mpr ⟨hl, Or.inr hd_next⟩, ?_, ?_⟩
    · exact (T.leafRank_lt_iff_dfsLt ((T.mem_leaves_iff w₁).mpr hi1.1) hl).mp (by nlinarith)
    · exact (T.leafRank_lt_iff_dfsLt hl ((T.mem_leaves_iff w₂).mpr hi2.1)).mp (by nlinarith)
  have hsub_next : ∀ l ∈ T.contractLeavesEven (r + 1), l ∈ T.contractLeaves i := by
    intro l hl
    obtain ⟨hll, hcond⟩ := (T.mem_contractLeavesEven (r + 1) l).mp hl
    have hl_even : l ∈ T.contractLeavesEven r := by
      refine (T.mem_contractLeavesEven r l).mpr ⟨hll, ?_⟩
      rcases hcond with hni | hd
      · exact Or.inl hni
      · exact Or.inr (dvd_trans (pow_dvd_pow 2 (Nat.le_succ r)) hd)
    unfold contractLeaves
    split_ifs
    · exact hl_even
    · refine Finset.mem_filter.mpr ⟨hl_even, fun hp => ?_⟩
      rcases hcond with hni | hd
      · exact hni hp.1
      · exact hp.2.2.1 (by simpa [r] using hd)
  by_cases heven : i % 2 = 0
  · have hd0 : d = 0 := by simp [d, heven]
    have hcl_i : T.contractLeaves i = T.contractLeavesEven r := by simp [contractLeaves, heven, r]
    have hcl_succ : T.contractLeaves (i + 1) =
        (T.contractLeavesEven r).filter fun w => ¬ T.PrunedAt (2 * r) w := by
      have h1 : (i + 1) % 2 = 1 := by omega
      have h2 : (i + 1) / 2 = r := by omega
      simp [contractLeaves, h1, h2]
    have h2r : 2 * r = i := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro w hw; rw [hcl_i]; exact (Finset.mem_filter.mp hw).2.2.1
    · intro w hw; exact (Finset.mem_filter.mp hw).2.1
    · intro w hw; rw [hcl_i, hd0]; simpa [PrunedAt, heven,
      r] using (Finset.mem_filter.mp hw).2.2.2.2
    · intro w₁ hw1 w₂ hw2 hlt
      have p1 := (Finset.mem_filter.mp hw1).2
      have p2 := (Finset.mem_filter.mp hw2).2
      obtain ⟨l, hl, h1, h2⟩ := hnonadj_even w₁ w₂ p1.1 p2.1 p1.2.1 p2.2.1 p1.2.2.1 p2.2.2.1 hlt
      exact ⟨l, hsub_next l hl, h1, h2⟩
    · ext w
      simp only [hcl_succ, hcl_i, W, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        h2r]
  · have hodd : i % 2 = 1 := by omega
    have hne0 : i % 2 ≠ 0 := by omega
    have hd1 : d = 1 := by simp [d, hne0]
    have h2r : 2 * r = i - 1 := by omega
    have h2r_div : 2 * r / 2 = r := by omega
    have h2r_mod : 2 * r % 2 = 0 := by omega
    have hcl_i : T.contractLeaves i =
        (T.contractLeavesEven r).filter fun w => ¬ T.PrunedAt (2 * r) w := by
      simp [contractLeaves, hne0, r]
    have hcl_succ : T.contractLeaves (i + 1) = T.contractLeavesEven (r + 1) := by
      have h1 : (i + 1) % 2 = 0 := by omega
      have h2 : (i + 1) / 2 = r + 1 := by omega
      simp [contractLeaves, h1, h2]
    let W0 := Finset.univ.filter (T.PrunedAt (2 * r))
    have hW0_sub : W0 ⊆ T.contractLeavesEven r := fun w hw => by
      rw [← h2r_div]; exact (Finset.mem_filter.mp hw).2.2.1
    have hW0_int : ∀ w ∈ W0, T.IsInternalLeaf w := fun w hw => (Finset.mem_filter.mp hw).2.1
    have hW0_dir : ∀ w ∈ W0, ∃ v, T.InducedChild (T.contractLeavesEven r) v 0 w := fun w hw => by
      have := (Finset.mem_filter.mp hw).2.2.2.2
      simpa [h2r_mod, h2r_div] using this
    have hW0_nonadj : ∀ w₁ ∈ W0, ∀ w₂ ∈ W0, T.DfsLt w₁ w₂ →
        ∃ l ∈ T.contractLeavesEven r, T.DfsLt w₁ l ∧ T.DfsLt l w₂ := by
      intro w₁ hw1 w₂ hw2 hlt
      have p1 := (Finset.mem_filter.mp hw1).2
      have p2 := (Finset.mem_filter.mp hw2).2
      simp only [PrunedAt, h2r_div] at p1 p2
      obtain ⟨l, hl, h1, h2⟩ := hnonadj_even w₁ w₂ p1.1 p2.1 p1.2.1 p2.2.1 p1.2.2.1 p2.2.2.1 hlt
      have hl' : l ∈ T.contractLeavesEven r := by
        obtain ⟨hll, hc⟩ := (T.mem_contractLeavesEven (r + 1) l).mp hl
        refine (T.mem_contractLeavesEven r l).mpr ⟨hll, ?_⟩
        rcases hc with hni | hd
        · exact Or.inl hni
        · exact Or.inr (dvd_trans (pow_dvd_pow 2 (Nat.le_succ r)) hd)
      exact ⟨l, hl', h1, h2⟩
    have hL_eq_sdiff : T.contractLeaves i = T.contractLeavesEven r \ W0 := by
      ext x; simp [hcl_i, W0]
    have hstep0 := T.parallelPruneStep hFB (T.contractLeaves_sub_leaves (2 * r))
      (T.contractLeaves_extrema (2 * r)) 0
      (by simpa [contractLeaves] using hW0_sub) hW0_int
      (by simpa [contractLeaves] using hW0_dir) (by simpa [contractLeaves] using hW0_nonadj)
    have hcl2r : T.contractLeaves (2 * r) = T.contractLeavesEven r := by simp [contractLeaves]
    simp only [hcl2r] at hstep0
    have hW_disj_W0 : ∀ w ∈ W, w ∉ W0 := by
      intro w hw hw0
      obtain ⟨v1, hv1⟩ := (Finset.mem_filter.mp hw).2.2.2.2
      simp only [hne0, ↓reduceIte] at hv1
      obtain ⟨v0, hv0⟩ := hW0_dir w hw0
      have hr0 := (T.root_mem_inducedVerts_of_extrema hFB (T.contractLeaves_extrema (2 * r)))
      simp only [hcl2r] at hr0
      have hwne : w ≠ T.root := ne_root_of_inducedChild hv0
      obtain ⟨_, _, huniq⟩ := T.exists_unique_inducedParent hFB
        (by simpa [hcl2r] using T.contractLeaves_sub_leaves (2 * r)) hr0.1 hr0.2 hv0.2.1 hwne
      have := congrArg Prod.snd ((huniq (v1, 1) hv1).trans (huniq (v0, 0) hv0).symm)
      cases this
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rw [hL_eq_sdiff]
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).2.2.1, hW_disj_W0 w hw⟩
    · intro w hw; exact (Finset.mem_filter.mp hw).2.1
    · intro w hw
      rw [hd1, hL_eq_sdiff]
      have hwP := (Finset.mem_filter.mp hw).2
      unfold PrunedAt at hwP
      simp only [hne0, ↓reduceIte] at hwP
      obtain ⟨v, hvw⟩ := hwP.2.2.2
      have hv_not_pp : ¬ ∃ w₀ ∈ W0, T.InducedChild (T.contractLeavesEven r) v 0 w₀ := by
        rintro ⟨w₀, hw0, hvw0⟩
        have hw0_P := (Finset.mem_filter.mp hw0).2
        simp only [PrunedAt, h2r_div] at hw0_P
        obtain ⟨_, _, c0, hv0, hc0w0, hmin0⟩ := hvw0
        obtain ⟨_, _, c1, hv1, hc1w, hmin1⟩ := hvw
        have hlt : T.DfsLt w₀ w := Or.inr ⟨v, 0, 1, c0, c1, by decide, hv0, hv1, hc0w0, hc1w⟩
        obtain ⟨l, hl, h1, h2⟩ := hnonadj_even w₀ w hw0_P.1 hwP.1 hw0_P.2.1 hwP.2.1
          hw0_P.2.2.1 hwP.2.2.1 hlt
        have hl_even : l ∈ T.contractLeavesEven r := by
          obtain ⟨hll, hc⟩ := (T.mem_contractLeavesEven (r + 1) l).mp hl
          exact (T.mem_contractLeavesEven r l).mpr
            ⟨hll, hc.imp id (dvd_trans (pow_dvd_pow 2 (Nat.le_succ r)))⟩
        have hvl : T.Anc v l := by
          rcases (T.dfsLt_iff_properAnc_or_lca w₀ l).mp h1 with hp | ⟨a, b, ca, cb, hab, ha, hb,
            ha0, hbl⟩
          · exact absurd (T.eq_of_leaf_anc hw0_P.1.1 (T.properAnc_iff.mp hp).1).symm
              (T.properAnc_iff.mp hp).2
          · have hcmp := T.anc_total_of_anc
              (T.anc_trans (Relation.ReflTransGen.single ⟨0, hv0⟩) hc0w0)
              (T.anc_trans (Relation.ReflTransGen.single ⟨a, ha⟩) ha0)
            rcases hcmp with hv_le | hlca_le
            · exact T.anc_trans hv_le (T.anc_trans (Relation.ReflTransGen.single ⟨b, hb⟩) hbl)
            · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hlca_le with rfl | hpa
              · exact T.anc_trans (Relation.ReflTransGen.single ⟨b, hb⟩) hbl
              · obtain ⟨j, cj, hj, hjv⟩ := T.exists_first_child_of_properAnc hpa
                have hja := T.first_child_unique hj ha
                  (T.anc_trans hjv (T.anc_trans (Relation.ReflTransGen.single ⟨0, hv0⟩) hc0w0)) ha0
                have hwl : T.DfsLt w l := Or.inr ⟨T.lca w₀ l, a, b, ca, cb, hab, ha, hb,
                  hja.2 ▸ T.anc_trans hjv (T.anc_trans (Relation.ReflTransGen.single ⟨1,
                    hv1⟩) hc1w),
                  hbl⟩
                exact False.elim (T.dfsLt_irrefl l (T.dfsLt_trans h2 hwl))
        rcases T.anc_cases_fullBinary hv0 hv1 hvl with rfl | hc0l | hc1l
        · exact T.dfsLt_irrefl w₀ (T.dfsLt_trans h1 (Or.inl (T.properAnc_of_edge_anc ⟨0,
          hv0⟩ hc0w0)))
        · have heq := T.eq_of_leaf_anc hw0_P.1.1
            (hmin0 l (mem_inducedVerts.mpr (Or.inl hl_even)) hc0l)
          exact T.dfsLt_irrefl w₀ (heq ▸ h1)
        · have heq := T.eq_of_leaf_anc hwP.1.1
            (hmin1 l (mem_inducedVerts.mpr (Or.inl hl_even)) hc1l)
          exact T.dfsLt_irrefl w (heq ▸ h2)
      have hw_not_pp : ¬ ∃ w₀ ∈ W0, T.InducedChild (T.contractLeavesEven r) w 0 w₀ := by
        rintro ⟨w₀, _, _, _, c, hwc, _, _⟩
        rw [hwP.1.1 0] at hwc; cases hwc
      exact ⟨v, (hstep0.2.2 v 1 w).mpr (Or.inl ⟨hvw, hv_not_pp, hW_disj_W0 w hw, hw_not_pp⟩)⟩
    · intro w₁ hw1 w₂ hw2 hlt
      have p1 := (Finset.mem_filter.mp hw1).2
      have p2 := (Finset.mem_filter.mp hw2).2
      obtain ⟨l, hl, h1, h2⟩ := hnonadj_even w₁ w₂ p1.1 p2.1 p1.2.1 p2.2.1 p1.2.2.1 p2.2.2.1 hlt
      exact ⟨l, hsub_next l hl, h1, h2⟩
    · ext w
      rw [hcl_succ, hL_eq_sdiff]
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, W, W0,
        mem_contractLeavesEven, PrunedAt, h2r_mod, ↓reduceIte, h2r_div, hne0]
      constructor
      · rintro ⟨hwl, hni | hd⟩
        · exact ⟨⟨⟨hwl, Or.inl hni⟩, fun h => hni h.1⟩, fun h => hni h.1⟩
        · exact ⟨⟨⟨hwl, Or.inr (dvd_trans (pow_dvd_pow 2 (Nat.le_succ r)) hd)⟩,
            fun h => h.2.2.1 hd⟩, fun h => h.2.2.1 hd⟩
      · rintro ⟨⟨⟨hwl, hcond⟩, hnot0⟩, hnot1⟩
        refine ⟨hwl, ?_⟩
        by_cases hni : ¬ T.IsInternalLeaf w
        · exact Or.inl hni
        · right
          by_contra hnd
          have hint : T.IsInternalLeaf w := not_not.mp hni
          have hr0 := T.root_mem_inducedVerts_of_extrema hFB (T.contractLeaves_extrema (2 * r))
          simp only [hcl2r] at hr0
          have hwV : w ∈ T.inducedVerts (T.contractLeavesEven r) :=
            mem_inducedVerts.mpr (Or.inl ((T.mem_contractLeavesEven r w).mpr ⟨hwl, hcond⟩))
          have hwne : w ≠ T.root := by
            rintro rfl
            have h0 : T.leaves = {T.root} := by
              ext x; simp only [mem_leaves_iff, Finset.mem_singleton]
              exact ⟨fun _ => T.eq_of_leaf_anc hint.1 (T.root_anc x), fun h => h ▸ hint.1⟩
            have := hint.2.2; rw [h0, Finset.card_singleton] at this; omega
          obtain ⟨⟨v, dv⟩, hvw, _⟩ := T.exists_unique_inducedParent hFB
            (by simpa [hcl2r] using T.contractLeaves_sub_leaves (2 * r)) hr0.1 hr0.2 hwV hwne
          rcases (by fin_cases dv <;> simp : dv = 0 ∨ dv = 1) with rfl | rfl
          · exact hnot0 ⟨hint, ⟨hwl, hcond⟩, hnd, v, hvw⟩
          · exact hnot1 ⟨hint, ⟨hwl, hcond⟩, hnd, v, hvw⟩

/-- Predicate stating that `p` is the contraction pattern introduced in round `i` for some pruned
leaf `w`. -/
@[expose] def IsContractionPatternAt (T : KOrderedTree 2 A n) (i : ℕ) (p : Pattern n) : Prop :=
  let d : Fin 2 := if i % 2 = 0 then 0 else 1
  ∃ w v u d_u w' u',
    T.PrunedAt i w ∧ T.InducedChild (T.contractLeaves i) u d_u v ∧
    T.InducedChild (T.contractLeaves i) v d w ∧
    T.InducedChild (T.contractLeaves i) v (otherDir d) w' ∧
    T.succ u d_u = some u' ∧ p = Pattern.context u' w'

theorem isContractionPatternAt_iff (T : KOrderedTree 2 A n) (i : ℕ) (p : Pattern n) :
    T.IsContractionPatternAt i p ↔
      let d : Fin 2 := if i % 2 = 0 then 0 else 1
      ∃ w v u d_u w' u',
        T.PrunedAt i w ∧ T.InducedChild (T.contractLeaves i) u d_u v ∧
        T.InducedChild (T.contractLeaves i) v d w ∧
        T.InducedChild (T.contractLeaves i) v (otherDir d) w' ∧
        T.succ u d_u = some u' ∧ p = Pattern.context u' w' := by rfl

/-- Finset of all contraction patterns introduced strictly before round `r`. -/
noncomputable def cpPatternsUpTo (T : KOrderedTree 2 A n) (r : ℕ) : Finset (Pattern n) :=
  let _ := Classical.decPred fun p : Pattern n => ∃ i < r, T.IsContractionPatternAt i p
  Finset.univ.filter fun p => ∃ i < r, T.IsContractionPatternAt i p

theorem mem_cpPatternsUpTo (T : KOrderedTree 2 A n) (r : ℕ) (p : Pattern n) :
    p ∈ T.cpPatternsUpTo r ↔ ∃ i < r, T.IsContractionPatternAt i p := by
  classical simp [cpPatternsUpTo]

/-- Round-by-round invariant for `cpPatternsUpTo T r`: validity, well-nestedness, edge-region
containment, and maximality of non-original edges of `T_r`. -/
theorem cpPatternsUpTo_invariant (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary) :
    ∀ r : ℕ,
      (∀ p ∈ T.cpPatternsUpTo r, p.IsValid T) ∧
      (∀ p ∈ T.cpPatternsUpTo r, ∀ q ∈ T.cpPatternsUpTo r,
        p.Disjoint T q ∨ p.Subpat T q ∨ q.Subpat T p) ∧
      (∀ p ∈ T.cpPatternsUpTo r, ∃ u d v, T.InducedChild (T.contractLeaves r) u d v ∧
        ∀ x, p.Covers T x → T.EdgeRegion u d v x) ∧
      (∀ u d v u', T.InducedChild (T.contractLeaves r) u d v → T.succ u d = some u' →
        u' ≠ v → Pattern.context u' v ∈ T.cpPatternsUpTo r) := by
  classical
  intro r
  induction r with
  | zero =>
      refine ⟨fun p hp => by simp [cpPatternsUpTo] at hp,
        fun p hp => by simp [cpPatternsUpTo] at hp,
        fun p hp => by simp [cpPatternsUpTo] at hp, ?_⟩
      intro u d v u' huv hu' hne
      exfalso
      obtain ⟨_, _, c, huc, hcv, hmin⟩ := huv
      have hce : c = u' := Option.some.inj (huc.symm.trans hu')
      rw [hce] at hcv hmin
      have hall : ∀ x : Fin n, x ∈ T.inducedVerts (T.contractLeaves 0) := by
        intro x
        rw [T.contractLeaves_zero]
        by_cases hxl : T.IsLeaf x
        · exact mem_inducedVerts.mpr (Or.inl ((T.mem_leaves_iff x).mpr hxl))
        · obtain ⟨c₀, c₁, h0, h1⟩ := exists_children_of_not_leaf hFB hxl
          obtain ⟨l₀, ha0, hl0⟩ := T.exists_leaf_descendant c₀
          obtain ⟨l₁, ha1, hl1⟩ := T.exists_leaf_descendant c₁
          exact mem_inducedVerts.mpr (Or.inr ⟨c₀, c₁, h0, h1,
            ⟨l₀, (T.mem_leaves_iff l₀).mpr hl0, ha0⟩, ⟨l₁, (T.mem_leaves_iff l₁).mpr hl1, ha1⟩⟩)
      exact hne (T.anc_antisymm hcv (hmin u' (hall u') (T.anc_refl u')))
  | succ r ih =>
      obtain ⟨hval, hwn, hcov_e, hmax_e⟩ := ih
      obtain ⟨hW_sub, hW_int, hW_dir, hW_nonadj, hL_succ⟩ := T.contractStep_hyps hFB r
      let W := Finset.univ.filter (T.PrunedAt r)
      let d : Fin 2 := if r % 2 = 0 then 0 else 1
      have hstep := T.parallelPruneStep hFB (T.contractLeaves_sub_leaves r)
        (T.contractLeaves_extrema r) d hW_sub hW_int hW_dir hW_nonadj
      rw [← hL_succ] at hstep
      have hnew_prop : ∀ p, T.IsContractionPatternAt r p →
          p.IsValid T ∧
          ∃ w ∈ W, ∃ v u d_u w' u',
            T.InducedChild (T.contractLeaves r) u d_u v ∧
            T.InducedChild (T.contractLeaves r) v d w ∧
            T.InducedChild (T.contractLeaves r) v (otherDir d) w' ∧
            T.succ u d_u = some u' ∧ T.InducedChild (T.contractLeaves (r + 1)) u d_u w' ∧
            p = Pattern.context u' w' ∧
            (∀ x, p.Covers T x ↔ T.EdgeRegion u d_u w' x) ∧
            (∀ x, T.EdgeRegion u d_u w' x ↔
              x = v ∨ x = w ∨ T.EdgeRegion u d_u v x ∨ T.EdgeRegion v d w x ∨
                T.EdgeRegion v (otherDir d) w' x) := by
        rintro p ⟨w, v, u, d_u, w', u', hpw, huv, hvw, hvw', huu', rfl⟩
        have hwW : w ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpw⟩
        obtain ⟨v₂, u₂, du₂, w₂', u₂', huv2, hvw2, hvw'2, huu2, hnew2, hval2, hce2, hpart2⟩ :=
          hstep.2.1 w hwW
        have hr_r := T.root_mem_inducedVerts_of_extrema hFB (T.contractLeaves_extrema r)
        have hv_eq : v₂ = v := by
          have hwne : w ≠ T.root := ne_root_of_inducedChild hvw
          obtain ⟨_, _, hu⟩ := T.exists_unique_inducedParent hFB (T.contractLeaves_sub_leaves r)
            hr_r.1 hr_r.2 hvw.2.1 hwne
          exact congrArg Prod.fst ((hu (v₂, d) hvw2).trans (hu (v, d) hvw).symm)
        have hu_eq : u₂ = u ∧ du₂ = d_u := by
          have hvne := T.inducedParent_ne_root_of_internal (T.contractLeaves_extrema r)
            (hW_int w hwW) hvw
          obtain ⟨_, _, hu⟩ := T.exists_unique_inducedParent hFB (T.contractLeaves_sub_leaves r)
            hr_r.1 hr_r.2 huv.2.1 hvne
          have h := (hu (u₂, du₂) (hv_eq ▸ huv2)).trans (hu (u, d_u) huv).symm
          exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        have hw'_eq : w₂' = w' := T.inducedChild_unique (hv_eq ▸ hvw'2) hvw'
        have hu'_eq : u₂' = u' := Option.some.inj ((hu_eq.1 ▸ hu_eq.2 ▸ huu2).symm.trans huu')
        rcases hv_eq with rfl; rcases hu_eq with ⟨rfl, rfl⟩; rcases hw'_eq with rfl
        rcases hu'_eq with rfl
        exact ⟨hval2, w, hwW, v₂, u₂, du₂, w₂', u₂', huv, hvw, hvw', huu', hnew2, rfl, hce2, hpart2⟩
      have hmem_succ : ∀ p, p ∈ T.cpPatternsUpTo (r + 1) ↔
          p ∈ T.cpPatternsUpTo r ∨ T.IsContractionPatternAt r p := by
        intro p; simp only [cpPatternsUpTo, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, hp⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
          · exact Or.inl ⟨i, h, hp⟩
          · exact Or.inr hp
        · rintro (⟨i, hi, hp⟩ | hp)
          · exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩
          · exact ⟨r, Nat.lt_succ_self r, hp⟩
      -- Helper: any edge-region of `T_r` either sits inside one new contraction pattern or stays
      -- an edge-region of `T_{r+1}`
      have hr_r := T.root_mem_inducedVerts_of_extrema hFB (T.contractLeaves_extrema r)
      have hr_r1 := T.root_mem_inducedVerts_of_extrema hFB (T.contractLeaves_extrema (r + 1))
      have her_disj_r : ∀ a₁ d₁ b₁ a₂ d₂ b₂ x,
          T.InducedChild (T.contractLeaves r) a₁ d₁ b₁ →
          T.InducedChild (T.contractLeaves r) a₂ d₂ b₂ →
          T.EdgeRegion a₁ d₁ b₁ x → T.EdgeRegion a₂ d₂ b₂ x →
          a₁ = a₂ ∧ d₁ = d₂ ∧ b₁ = b₂ := by
        intro a₁ d₁ b₁ a₂ d₂ b₂ x h1 h2 he1 he2
        rcases T.inducedBinaryTree_partition hFB (T.contractLeaves_sub_leaves r) hr_r.2 x with
          ⟨_, hno⟩ | ⟨_, ⟨p₀, _, huniq⟩⟩
        · exact False.elim (hno a₁ d₁ b₁ h1 he1)
        · have h := (huniq (a₁, d₁, b₁) ⟨h1, he1⟩).trans (huniq (a₂, d₂, b₂) ⟨h2, he2⟩).symm
          exact ⟨congrArg Prod.fst h, congrArg (fun z => z.2.1) h, congrArg (fun z => z.2.2) h⟩
      have her_disj_r1 : ∀ a₁ d₁ b₁ a₂ d₂ b₂ x,
          T.InducedChild (T.contractLeaves (r + 1)) a₁ d₁ b₁ →
          T.InducedChild (T.contractLeaves (r + 1)) a₂ d₂ b₂ →
          T.EdgeRegion a₁ d₁ b₁ x → T.EdgeRegion a₂ d₂ b₂ x →
          a₁ = a₂ ∧ d₁ = d₂ ∧ b₁ = b₂ := by
        intro a₁ d₁ b₁ a₂ d₂ b₂ x h1 h2 he1 he2
        rcases T.inducedBinaryTree_partition hFB (T.contractLeaves_sub_leaves (r +
          1)) hr_r1.2 x with
          ⟨_, hno⟩ | ⟨_, ⟨p₀, _, huniq⟩⟩
        · exact False.elim (hno a₁ d₁ b₁ h1 he1)
        · have h := (huniq (a₁, d₁, b₁) ⟨h1, he1⟩).trans (huniq (a₂, d₂, b₂) ⟨h2, he2⟩).symm
          exact ⟨congrArg Prod.fst h, congrArg (fun z => z.2.1) h, congrArg (fun z => z.2.2) h⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases (hmem_succ p).mp hp with hold | hnew
        · exact hval p hold
        · exact (hnew_prop p hnew).1
      · intro p hp q hq
        rcases (hmem_succ p).mp hp with hp_old | hp_new <;>
          rcases (hmem_succ q).mp hq with hq_old | hq_new
        · exact hwn p hp_old q hq_old
        · obtain ⟨_, w, hwW, v, u, d_u, w', u', huv, hvw, hvw', _, _, _, hce, hpart⟩ :=
            hnew_prop q hq_new
          obtain ⟨a, d_a, b, hab, hpa⟩ := hcov_e p hp_old
          by_cases hcov : (a = u ∧ d_a = d_u ∧ b = v) ∨ (a = v ∧ d_a = d ∧ b = w) ∨
              (a = v ∧ d_a = otherDir d ∧ b = w')
          · right; left
            intro x hx
            rw [hce, hpart]
            rcases hcov with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · exact Or.inr (Or.inr (Or.inl (hpa x hx)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (hpa x hx))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (hpa x hx))))
          · left
            intro x ⟨hpx, hqx⟩
            have hax := hpa x hpx
            rw [hce, hpart] at hqx
            rcases hqx with hxv | hxw | he1 | he2 | he3
            · rcases T.inducedBinaryTree_partition hFB (T.contractLeaves_sub_leaves r) hr_r.2 x with
                ⟨_, hno⟩ | ⟨hv_nV, _⟩
              · exact hno a d_a b hab hax
              · exact hv_nV (hxv ▸ huv.2.1)
            · rcases T.inducedBinaryTree_partition hFB (T.contractLeaves_sub_leaves r) hr_r.2 x with
                ⟨_, hno⟩ | ⟨hw_nV, _⟩
              · exact hno a d_a b hab hax
              · exact hw_nV (hxw ▸ hvw.2.1)
            · exact hcov (Or.inl (her_disj_r a d_a b u d_u v x hab huv hax he1))
            · exact hcov (Or.inr (Or.inl (her_disj_r a d_a b v d w x hab hvw hax he2)))
            · exact hcov (Or.inr (Or.inr (her_disj_r a d_a b v (otherDir d) w' x hab hvw' hax he3)))
        · obtain ⟨_, w, hwW, v, u, d_u, w', u', huv, hvw, hvw', _, _, _, hce, hpart⟩ :=
            hnew_prop p hp_new
          obtain ⟨a, d_a, b, hab, hqa⟩ := hcov_e q hq_old
          by_cases hcov : (a = u ∧ d_a = d_u ∧ b = v) ∨ (a = v ∧ d_a = d ∧ b = w) ∨
              (a = v ∧ d_a = otherDir d ∧ b = w')
          · right; right
            intro x hx
            rw [hce, hpart]
            rcases hcov with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · exact Or.inr (Or.inr (Or.inl (hqa x hx)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (hqa x hx))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (hqa x hx))))
          · left
            intro x ⟨hpx, hqx⟩
            have hax := hqa x hqx
            rw [hce, hpart] at hpx
            rcases hpx with hxv | hxw | he1 | he2 | he3
            · rcases T.inducedBinaryTree_partition hFB (T.contractLeaves_sub_leaves r) hr_r.2 x with
                ⟨_, hno⟩ | ⟨hv_nV, _⟩
              · exact hno a d_a b hab hax
              · exact hv_nV (hxv ▸ huv.2.1)
            · rcases T.inducedBinaryTree_partition hFB (T.contractLeaves_sub_leaves r) hr_r.2 x with
                ⟨_, hno⟩ | ⟨hw_nV, _⟩
              · exact hno a d_a b hab hax
              · exact hw_nV (hxw ▸ hvw.2.1)
            · exact hcov (Or.inl (her_disj_r a d_a b u d_u v x hab huv hax he1))
            · exact hcov (Or.inr (Or.inl (her_disj_r a d_a b v d w x hab hvw hax he2)))
            · exact hcov (Or.inr (Or.inr (her_disj_r a d_a b v (otherDir d) w' x hab hvw' hax he3)))
        · obtain ⟨_, _, _, _, u₁, d₁, w₁', u₁', _, _, _, hu1, hne1, rfl, hce1, _⟩ :=
            hnew_prop p hp_new
          obtain ⟨_, _, _, _, u₂, d₂, w₂', u₂', _, _, _, hu2, hne2, rfl, hce2, _⟩ :=
            hnew_prop q hq_new
          by_cases hsame : u₁ = u₂ ∧ d₁ = d₂ ∧ w₁' = w₂'
          · rcases hsame with ⟨rfl, rfl, rfl⟩
            have : u₁' = u₂' := Option.some.inj (hu1.symm.trans hu2)
            subst this; exact Or.inr (Or.inl (Pattern.subpat_refl T _))
          · left
            intro x ⟨h1, h2⟩
            exact hsame (her_disj_r1 u₁ d₁ w₁' u₂ d₂ w₂' x hne1 hne2
              ((hce1 x).mp h1) ((hce2 x).mp h2))
      · intro p hp
        rcases (hmem_succ p).mp hp with hp_old | hp_new
        · obtain ⟨a, d_a, b, hab, hpa⟩ := hcov_e p hp_old
          by_cases ha_pp : ∃ w ∈ W, T.InducedChild (T.contractLeaves r) a d w
          · obtain ⟨w, hwW, haw⟩ := ha_pp
            obtain ⟨v₂, u₂, du₂, w₂', u₂', huv2, hvw2, hvw'2, _, hnew2, _, _, hpart2⟩ :=
              hstep.2.1 w hwW
            have hv_eq : v₂ = a := by
              have hwne : w ≠ T.root := ne_root_of_inducedChild haw
              obtain ⟨_, _, hu⟩ := T.exists_unique_inducedParent hFB (T.contractLeaves_sub_leaves r)
                hr_r.1 hr_r.2 haw.2.1 hwne
              exact congrArg Prod.fst ((hu (v₂, d) hvw2).trans (hu (a, d) haw).symm)
            subst hv_eq
            refine ⟨u₂, du₂, w₂', hnew2, fun x hx => (hpart2 x).mpr ?_⟩
            by_cases hda : d_a = d
            · subst hda
              have : b = w := T.inducedChild_unique hab haw; subst this
              exact Or.inr (Or.inr (Or.inr (Or.inl (hpa x hx))))
            · have : d_a = otherDir d := eq_otherDir_of_ne hda
              subst this
              have : b = w₂' := T.inducedChild_unique hab hvw'2; subst this
              exact Or.inr (Or.inr (Or.inr (Or.inr (hpa x hx))))
          · by_cases hb_pp : ∃ w ∈ W, T.InducedChild (T.contractLeaves r) b d w
            · obtain ⟨w, hwW, hbw⟩ := hb_pp
              obtain ⟨v₂, u₂, du₂, w₂', u₂', huv2, hvw2, hvw'2, _, hnew2, _, _, hpart2⟩ :=
                hstep.2.1 w hwW
              have hv_eq : v₂ = b := by
                have hwne : w ≠ T.root := ne_root_of_inducedChild hbw
                obtain ⟨_, _, hu⟩ := T.exists_unique_inducedParent hFB
                  (T.contractLeaves_sub_leaves r) hr_r.1 hr_r.2 hbw.2.1 hwne
                exact congrArg Prod.fst ((hu (v₂, d) hvw2).trans (hu (b, d) hbw).symm)
              subst hv_eq
              have hu_eq : u₂ = a ∧ du₂ = d_a := by
                have hbne := T.inducedParent_ne_root_of_internal (T.contractLeaves_extrema r)
                  (hW_int w hwW) hbw
                obtain ⟨_, _, hu⟩ := T.exists_unique_inducedParent hFB
                  (T.contractLeaves_sub_leaves r) hr_r.1 hr_r.2 hab.2.1 hbne
                have h := (hu (u₂, du₂) huv2).trans (hu (a, d_a) hab).symm
                exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
              rcases hu_eq with ⟨rfl, rfl⟩
              exact ⟨u₂, du₂, w₂', hnew2, fun x hx =>
                (hpart2 x).mpr (Or.inr (Or.inr (Or.inl (hpa x hx))))⟩
            · have hb_nW : b ∉ W := fun hbW => by
                obtain ⟨vp, hvp⟩ := hW_dir b hbW
                have hbne : b ≠ T.root := ne_root_of_inducedChild hab
                obtain ⟨_, _, hu⟩ := T.exists_unique_inducedParent hFB
                  (T.contractLeaves_sub_leaves r) hr_r.1 hr_r.2 hab.2.1 hbne
                have h := (hu (vp, d) hvp).trans (hu (a, d_a) hab).symm
                have hd_eq : d = d_a := congrArg Prod.snd h
                exact ha_pp ⟨b, hbW, hd_eq.symm ▸ hab⟩
              exact ⟨a, d_a, b, (hstep.2.2 a d_a b).mpr (Or.inl ⟨hab, ha_pp, hb_nW, hb_pp⟩), hpa⟩
        · obtain ⟨_, _, _, _, u, d_u, w', _, _, _, _, _, hnew, _, hce, _⟩ := hnew_prop p hp_new
          exact ⟨u, d_u, w', hnew, fun x hx => (hce x).mp hx⟩
      · intro u d_u v u' huv' huu' hne
        rw [hmem_succ]
        rcases (hstep.2.2 u d_u v).mp huv' with ⟨huv, _, _, _⟩ | ⟨w, hwW, pv, hupv, hpvw, hpvv⟩
        · exact Or.inl (hmax_e u d_u v u' huv huu' hne)
        · exact Or.inr ⟨w, pv, u, d_u, v, u', (Finset.mem_filter.mp hwW).2, hupv, hpvw, hpvv, huu',
            rfl⟩

end KOrderedTree

end Papers.arxiv_1704_08705
