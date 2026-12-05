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

public import Papers.arxiv_1704_08705.CritTree
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Small-Size Binary Tree Decomposition (`O(n / log n)` Inequivalent Patterns)

Constructs the combined hierarchical definition `smallHierDef = CP(T_C) ∪ Q` on top of the
critical binary tree `T_C` (`CritTree`) and proves its constant width `≤ 15`, depth `O(log n)`,
and `O(n / log n)` inequivalent-pattern bound (Section 4.2 of `arXiv:1704.08705`).
-/

public section

namespace Papers.arxiv_1704_08705

namespace KOrderedTree

variable {n : ℕ} {A : Type*}

/-! ### Combined hierarchical definition `P = CP(T_C) ∪ Q` -/

/-- The maximal subpattern of `p` rooted at `v` (Section 4.2). -/
@[expose] noncomputable def maxSubpat (T : KOrderedTree 2 A n) (p : Pattern n) (v : Fin n) :
    Pattern n :=
  match p with
  | .subtree _ => .subtree v
  | .context _ w =>
      let _ := Classical.dec (T.ProperAnc v w)
      if T.ProperAnc v w then .context v w else .subtree v

theorem maxSubpat_context (T : KOrderedTree 2 A n) (r w v : Fin n) :
    T.maxSubpat (.context r w) v =
      @ite _ (T.ProperAnc v w) (Classical.dec _) (.context v w) (.subtree v) := by rfl

theorem maxSubpat_isValid (T : KOrderedTree 2 A n) (p : Pattern n) (v : Fin n) :
    (T.maxSubpat p v).IsValid T := by
  classical
  cases p with
  | subtree _ => trivial
  | context _ w =>
      simp only [maxSubpat]
      split_ifs with h
      · exact h
      · trivial

theorem maxSubpat_covers_iff (T : KOrderedTree 2 A n) {p : Pattern n} {v : Fin n}
    (hv : p.Covers T v) (x : Fin n) :
    (T.maxSubpat p v).Covers T x ↔ T.Anc v x ∧ p.Covers T x := by
  classical
  cases p with
  | subtree r =>
      simp only [maxSubpat, Pattern.covers_subtree]
      exact ⟨fun h => ⟨h, T.anc_trans hv h⟩, fun h => h.1⟩
  | context r w =>
      simp only [maxSubpat]
      split_ifs with hvw
      · simp only [Pattern.covers_context]
        exact ⟨fun ⟨hvx, hnwx⟩ => ⟨hvx, T.anc_trans hv.1 hvx, hnwx⟩, fun ⟨hvx, _, hnwx⟩ => ⟨hvx,
          hnwx⟩⟩
      · simp only [Pattern.covers_subtree, Pattern.covers_context]
        refine ⟨fun hvx => ⟨hvx, T.anc_trans hv.1 hvx, fun hwx => ?_⟩, fun h => h.1⟩
        rcases T.anc_total_of_anc hvx hwx with hvw' | hwv
        · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hvw' with rfl | hpa
          · exact hv.2 (T.anc_refl w)
          · exact hvw hpa
        · exact hv.2 hwv

theorem maxSubpat_subpat (T : KOrderedTree 2 A n) {p : Pattern n} {v : Fin n}
    (hv : p.Covers T v) : (T.maxSubpat p v).Subpat T p :=
  fun x hx => ((T.maxSubpat_covers_iff hv x).mp hx).2

theorem maxSubpat_root (T : KOrderedTree 2 A n) {p : Pattern n} (hp : p.IsValid T) :
    T.maxSubpat p p.root = p := by
  classical
  cases p with
  | subtree _ => rfl
  | context v w =>
      have hpa : T.ProperAnc v w := hp
      simp [maxSubpat, Pattern.root_context, hpa]

theorem maxSubpat_idemp (T : KOrderedTree 2 A n) {p : Pattern n} {u v : Fin n}
    (hu : p.Covers T u) (hv : (T.maxSubpat p u).Covers T v) :
    T.maxSubpat (T.maxSubpat p u) v = T.maxSubpat p v := by
  apply Pattern.covers_ext (T.maxSubpat_isValid _ v) (T.maxSubpat_isValid _ v)
  intro x
  rw [T.maxSubpat_covers_iff hv x, T.maxSubpat_covers_iff hu x,
    T.maxSubpat_covers_iff (T.maxSubpat_subpat hu v hv) x]
  have huv : T.Anc u v := ((T.maxSubpat_covers_iff hu v).mp hv).1
  exact ⟨fun ⟨hvx, _, hpx⟩ => ⟨hvx, hpx⟩, fun ⟨hvx, hpx⟩ => ⟨hvx, T.anc_trans huv hvx, hpx⟩⟩

/-- Lift a pattern of `T_C` to a pattern of `T` via `e = T.inducedEmb (T.critLeaves m)`. -/
@[expose] noncomputable def liftCritPat (T : KOrderedTree 2 A n) (m : ℕ)
    (pC : Pattern (T.inducedVerts (T.critLeaves m)).card) : Pattern n :=
  match pC with
  | .subtree i => .subtree (T.inducedEmb (T.critLeaves m) i)
  | .context i j => .context (T.inducedEmb (T.critLeaves m) i) (T.inducedEmb (T.critLeaves m) j)

theorem liftCritPat_subtree (T : KOrderedTree 2 A n) (m : ℕ)
    (i : Fin (T.inducedVerts (T.critLeaves m)).card) :
    T.liftCritPat m (.subtree i) = .subtree (T.inducedEmb (T.critLeaves m) i) := by rfl

theorem liftCritPat_context (T : KOrderedTree 2 A n) (m : ℕ)
    (i j : Fin (T.inducedVerts (T.critLeaves m)).card) :
    T.liftCritPat m (.context i j) =
      .context (T.inducedEmb (T.critLeaves m) i) (T.inducedEmb (T.critLeaves m) j) := by rfl

/-- Exact coverage characterization of `liftCritPat`: `x ∈ V[liftCritPat pC]` iff either `x = e i`
with `i ∈ V[pC]` or `x ∈ EdgeRegion (e i) d (e j)` for an edge `(i, d, j)` of `T_C` with
`i ∈ V[pC]`. -/
theorem liftCritPat_covers_iff (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary)
    {m : ℕ} (hm : 0 < m)
    (pC : Pattern (T.inducedVerts (T.critLeaves m)).card) (x : Fin n) :
    (T.liftCritPat m pC).Covers T x ↔
      (∃ i, T.inducedEmb (T.critLeaves m) i = x ∧ pC.Covers (T.critTree hFB m) i) ∨
      (∃ i d j, (T.critTree hFB m).succ i d = some j ∧ pC.Covers (T.critTree hFB m) i ∧
        T.EdgeRegion (T.inducedEmb (T.critLeaves m) i) d (T.inducedEmb (T.critLeaves m) j) x) := by
  let L := T.critLeaves m
  let e := T.inducedEmb L
  let TC := T.critTree hFB m
  have hr : T.root ∈ T.inducedVerts L := T.root_mem_inducedVerts_critLeaves hFB hm
  have hanc_iff := T.inducedBinaryTree_anc_iff hFB (T.critLeaves_sub_leaves m)
    (T.critLeaves_nonempty hFB m)
  have hsucc_iff := T.inducedBinaryTree_succ_iff hFB (T.critLeaves_sub_leaves m)
    (T.critLeaves_nonempty hFB m)
  have hcov_vert : ∀ i, (T.liftCritPat m pC).Covers T (e i) ↔ pC.Covers TC i := by
    intro i
    cases pC with
    | subtree a => exact (hanc_iff a i).symm
    | context a b => exact and_congr (hanc_iff a i).symm (not_congr (hanc_iff b i).symm)
  constructor
  · intro hx
    rcases T.inducedBinaryTree_partition hFB (T.critLeaves_sub_leaves m) hr x with
      ⟨hxV, _⟩ | ⟨_, ⟨⟨u, d, v⟩, ⟨hic, her⟩, _⟩⟩
    · obtain ⟨i, hi⟩ := T.exists_inducedEmb_eq L hxV
      exact Or.inl ⟨i, hi, (hcov_vert i).mp (hi.symm ▸ hx)⟩
    · obtain ⟨i, hi⟩ := T.exists_inducedEmb_eq L hic.1
      obtain ⟨j, hj⟩ := T.exists_inducedEmb_eq L hic.2.1
      have hsucc : TC.succ i d = some j := (hsucc_iff i j d).mpr (hi.symm ▸ hj.symm ▸ hic)
      have hcov_i : pC.Covers TC i := by
        obtain ⟨c, huc, hcx, hnvx⟩ := her
        have hux : T.Anc (e i) x :=
          hi.symm ▸ T.anc_trans (Relation.ReflTransGen.single ⟨d, huc⟩) hcx
        have hcov_ei : (T.liftCritPat m pC).Covers T (e i) := by
          cases pC with
          | subtree a =>
              rcases T.anc_total_of_anc hx hux with ha_ei | hei_a
              · exact ha_ei
              · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hei_a with heq | hpa
                · change T.Anc _ _; rw [heq]; exact T.anc_refl _
                · obtain ⟨r, cr, hr, hcra⟩ := T.exists_first_child_of_properAnc hpa
                  have hrc := T.first_child_unique hr (hi ▸ huc) (T.anc_trans hcra hx) hcx
                  obtain ⟨_, _, c', hc', _, hmin⟩ := hic
                  have hce : c' = c := Option.some.inj (hc'.symm.trans huc)
                  have hvea := hmin (e a) (T.inducedEmb_mem L a) (hce.symm ▸ hrc.2 ▸ hcra)
                  exact False.elim (hnvx (T.anc_trans hvea hx))
          | context a b =>
              refine ⟨?_, fun hbei => hx.2 (T.anc_trans hbei hux)⟩
              rcases T.anc_total_of_anc hx.1 hux with ha_ei | hei_a
              · exact ha_ei
              · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hei_a with heq | hpa
                · rw [heq]; exact T.anc_refl _
                · obtain ⟨r, cr, hr, hcra⟩ := T.exists_first_child_of_properAnc hpa
                  have hrc := T.first_child_unique hr (hi ▸ huc) (T.anc_trans hcra hx.1) hcx
                  obtain ⟨_, _, c', hc', _, hmin⟩ := hic
                  have hce : c' = c := Option.some.inj (hc'.symm.trans huc)
                  have hvea := hmin (e a) (T.inducedEmb_mem L a) (hce.symm ▸ hrc.2 ▸ hcra)
                  exact False.elim (hnvx (T.anc_trans hvea hx.1))
        exact (hcov_vert i).mp hcov_ei
      exact Or.inr ⟨i, d, j, hsucc, hcov_i, hi.symm ▸ hj.symm ▸ her⟩
  · rintro (⟨i, rfl, hcov⟩ | ⟨i, d, j, hsucc, hcov, c, huc, hcx, hnvx⟩)
    · exact (hcov_vert i).mpr hcov
    · have hux : T.Anc (e i) x := T.anc_trans (Relation.ReflTransGen.single ⟨d, huc⟩) hcx
      have hcov_ei := (hcov_vert i).mpr hcov
      have hic := (hsucc_iff i j d).mp hsucc
      cases pC with
      | subtree a => exact T.anc_trans hcov_ei hux
      | context a b =>
          refine ⟨T.anc_trans hcov_ei.1 hux, fun hbx => ?_⟩
          rcases T.anc_total_of_anc hux hbx with hei_b | hb_ei
          · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hei_b with heq | hpa
            · exact hcov_ei.2 (heq ▸ T.anc_refl _)
            · obtain ⟨r, cr, hr, hcrb⟩ := T.exists_first_child_of_properAnc hpa
              have hrc := T.first_child_unique hr huc (T.anc_trans hcrb hbx) hcx
              obtain ⟨_, _, c', hc', _, hmin⟩ := hic
              have hce : c' = c := Option.some.inj (hc'.symm.trans huc)
              have hejb := hmin (e b) (T.inducedEmb_mem L b) (hce.symm ▸ hrc.2 ▸ hcrb)
              exact hnvx (T.anc_trans hejb hbx)
          · exact hcov_ei.2 hb_ei

/-- The set of lifted contraction patterns `CP(T_C)` in `T`. -/
noncomputable def cpCritPatterns (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary) (m : ℕ) :
    Finset (Pattern n) :=
  ((T.critTree hFB m).cpHierDef (T.critTree_isFullBinary hFB m)).patterns.image (T.liftCritPat m)

/-- A pattern `b` is a bridge pattern of `T_C` if `b = Pattern.context c v` for an induced edge
`(u, d, v)` of `T_C` with `T.succ u d = some c` and `c ≠ v`. -/
@[expose] def IsBridgePattern (T : KOrderedTree 2 A n) (m : ℕ) (b : Pattern n) : Prop :=
  ∃ u d v c, T.InducedChild (T.critLeaves m) u d v ∧ T.succ u d = some c ∧ c ≠ v ∧
    b = Pattern.context c v

/-- The set `Q = ⋃_{b ∈ B} Q_b` of canonical bridge subpatterns (Section 4.2). -/
noncomputable def bridgeSubpats (T : KOrderedTree 2 A n) (m : ℕ) : Finset (Pattern n) :=
  let _ := Classical.decPred fun q : Pattern n =>
    ∃ b, T.IsBridgePattern m b ∧ ∃ v, b.Covers T v ∧ q = T.maxSubpat b v
  Finset.univ.filter fun q =>
    ∃ b, T.IsBridgePattern m b ∧ ∃ v, b.Covers T v ∧ q = T.maxSubpat b v

theorem mem_bridgeSubpats {T : KOrderedTree 2 A n} {m : ℕ} {q : Pattern n} :
    q ∈ T.bridgeSubpats m ↔
      ∃ b, T.IsBridgePattern m b ∧ ∃ v, b.Covers T v ∧ q = T.maxSubpat b v := by
  classical simp [bridgeSubpats]

theorem bridgePattern_covers_iff {T : KOrderedTree 2 A n} {u v c : Fin n} {d : Fin 2}
    (huc : T.succ u d = some c) (x : Fin n) :
    (Pattern.context c v).Covers T x ↔ T.EdgeRegion u d v x :=
  ⟨fun ⟨hcx, hnvx⟩ => ⟨c, huc, hcx, hnvx⟩,
   fun ⟨_, hc', hc'x, hnvx⟩ => ⟨Option.some.inj (hc'.symm.trans huc) ▸ hc'x, hnvx⟩⟩

theorem bridgePattern_isValid {T : KOrderedTree 2 A n} {m : ℕ} {b : Pattern n}
    (hb : T.IsBridgePattern m b) : b.IsValid T := by
  obtain ⟨u, d, v, c, hic, huc, hne, rfl⟩ := hb
  obtain ⟨_, _, c', hc', hc'v, _⟩ := hic
  have hce : c' = c := Option.some.inj (hc'.symm.trans huc)
  exact T.properAnc_iff.mpr ⟨hce ▸ hc'v, hne⟩

/-- Every bridge subpattern `q ∈ bridgeSubpats m` is disjoint from `inducedVerts (critLeaves m)`,
has size `< m`, and has its `P`-subpatterns equal to `{ maxSubpat q v | v ∈ V[q] }`. -/
theorem bridgeSubpat_props (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary)
    {m : ℕ} (hm : 0 < m) {q : Pattern n} (hq : q ∈ T.bridgeSubpats m) :
    q.IsValid T ∧ q.size T < m ∧
    (∀ x, q.Covers T x → x ∉ T.inducedVerts (T.critLeaves m)) := by
  classical
  obtain ⟨b, hb, v, hbv, rfl⟩ := mem_bridgeSubpats.mp hq
  obtain ⟨u, d, w, c, hic, huc, hne, rfl⟩ := hb
  have hval := T.maxSubpat_isValid (Pattern.context c w) v
  have hsub_er : ∀ x, (T.maxSubpat (Pattern.context c w) v).Covers T x → T.EdgeRegion u d w x :=
    fun x hx => (T.bridgePattern_covers_iff huc x).mp (T.maxSubpat_subpat hbv x hx)
  have hsz : (T.maxSubpat (Pattern.context c w) v).size T < m := by
    have hle : (T.maxSubpat (Pattern.context c w) v).size T ≤
        (Finset.univ.filter (T.EdgeRegion u d w)).card := by
      rw [Pattern.size_eq_card]
      apply Finset.card_le_card
      intro x hx
      rw [Pattern.mem_coveredSet] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub_er x hx⟩
    exact lt_of_le_of_lt hle (T.edgeRegion_critTree_card_lt hFB hm hic huc).2
  have hdisj : ∀ x, (T.maxSubpat (Pattern.context c w) v).Covers T x →
      x ∉ T.inducedVerts (T.critLeaves m) := by
    intro x hx hxV
    rcases T.inducedBinaryTree_partition hFB (T.critLeaves_sub_leaves m)
      (T.root_mem_inducedVerts_critLeaves hFB hm) x with ⟨_, hno⟩ | ⟨hnV, _⟩
    · exact hno u d w hic (hsub_er x hx)
    · exact hnV hxV
  exact ⟨hval, hsz, hdisj⟩

/-- Every lifted `CP(T_C)` pattern covers a vertex of `inducedVerts (critLeaves m)`. -/
theorem cpCritPattern_covers_vert (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary)
    {m : ℕ} (hm : 0 < m) {p : Pattern n} (hp : p ∈ T.cpCritPatterns hFB m) :
    p.IsValid T ∧ ∃ x ∈ T.inducedVerts (T.critLeaves m), p.Covers T x := by
  obtain ⟨pC, hpC, rfl⟩ := Finset.mem_image.mp hp
  have hpCv := ((T.critTree hFB m).cpHierDef (T.critTree_isFullBinary hFB m)).all_valid pC hpC
  have hanc_iff := T.inducedBinaryTree_anc_iff hFB (T.critLeaves_sub_leaves m)
    (T.critLeaves_nonempty hFB m)
  have hval : (T.liftCritPat m pC).IsValid T := by
    cases pC with
    | subtree _ => trivial
    | context a b =>
        have hab := (T.critTree hFB m).properAnc_iff.mp hpCv
        exact T.properAnc_iff.mpr ⟨(hanc_iff a b).mp hab.1,
          fun h => hab.2 ((T.inducedEmb (T.critLeaves m)).injective h)⟩
  have hcov : (T.liftCritPat m pC).Covers T (T.inducedEmb (T.critLeaves m) pC.root) :=
    (T.liftCritPat_covers_iff hFB hm pC _).mpr
      (Or.inl ⟨pC.root, rfl, Pattern.covers_root hpCv⟩)
  exact ⟨hval, T.inducedEmb (T.critLeaves m) pC.root,
    T.inducedEmb_mem (T.critLeaves m) pC.root, hcov⟩

/-- The combined `O(n / log n)`-size hierarchical definition `P = CP(T_C) ∪ Q` (Section 4.2). -/
noncomputable def smallHierDef (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary)
    {m : ℕ} (hm : 0 < m) : HierarchicalDef T where
  patterns := T.cpCritPatterns hFB m ∪ T.bridgeSubpats m
  all_valid := fun p hp => by
    rcases Finset.mem_union.mp hp with hcp | hbr
    · exact (T.cpCritPattern_covers_vert hFB hm hcp).1
    · exact (T.bridgeSubpat_props hFB hm hbr).1
  root_mem := by
    apply Finset.mem_union_left
    refine Finset.mem_image.mpr ⟨.subtree (T.critTree hFB m).root,
      ((T.critTree hFB m).cpHierDef (T.critTree_isFullBinary hFB m)).root_mem, ?_⟩
    simp only [liftCritPat]
    congr 1
    exact T.inducedBinaryTree_root_eq hFB (T.critLeaves_sub_leaves m)
      (T.critLeaves_nonempty hFB m) (T.root_mem_inducedVerts_critLeaves hFB hm)
  well_nested := by
    let TC := T.critTree hFB m
    let hFBC := T.critTree_isFullBinary hFB m
    let PC := TC.cpHierDef hFBC
    let L := T.critLeaves m
    let e := T.inducedEmb L
    have hr := T.root_mem_inducedVerts_critLeaves hFB hm
    have hsucc_iff := T.inducedBinaryTree_succ_iff hFB (T.critLeaves_sub_leaves m)
      (T.critLeaves_nonempty hFB m)
    -- Helper: bridge pattern vs lifted CP pattern
    have hbr_vs_cp : ∀ {q p}, q ∈ T.bridgeSubpats m → p ∈ T.cpCritPatterns hFB m →
        q.Disjoint T p ∨ q.Subpat T p := by
      intro q p hq hp
      obtain ⟨b, ⟨u, d, w, c, hic, huc, hne, rfl⟩, v, hbv, rfl⟩ := mem_bridgeSubpats.mp hq
      obtain ⟨pC, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨i, hi⟩ := T.exists_inducedEmb_eq L hic.1
      obtain ⟨j, hj⟩ := T.exists_inducedEmb_eq L hic.2.1
      have hsucc : TC.succ i d = some j := (hsucc_iff i j d).mpr (hi.symm ▸ hj.symm ▸ hic)
      by_cases hiC : pC.Covers TC i
      · right
        intro x hx
        have her := (T.bridgePattern_covers_iff huc x).mp (T.maxSubpat_subpat hbv x hx)
        exact (T.liftCritPat_covers_iff hFB hm pC x).mpr
          (Or.inr ⟨i, d, j, hsucc, hiC, hi.symm ▸ hj.symm ▸ her⟩)
      · left
        intro x ⟨hxq, hxp⟩
        have her := (T.bridgePattern_covers_iff huc x).mp (T.maxSubpat_subpat hbv x hxq)
        rcases T.inducedBinaryTree_partition hFB (T.critLeaves_sub_leaves m) hr x with
          ⟨_, hno⟩ | ⟨_, ⟨_, _, huniq⟩⟩
        · exact hno u d w hic her
        · rcases (T.liftCritPat_covers_iff hFB hm pC x).mp hxp with
            ⟨i', hi', _⟩ | ⟨i', d', j', hsucc', hi'C, her'⟩
          · exact (T.bridgeSubpat_props hFB hm hq).2.2 x hxq (hi' ▸ T.inducedEmb_mem L i')
          · have hic' := (hsucc_iff i' j' d').mp hsucc'
            have heq := (huniq (e i', d', e j') ⟨hic', her'⟩).trans
              (huniq (u, d, w) ⟨hic, her⟩).symm
            have hiu : e i' = u := congrArg Prod.fst heq
            have hi'i : i' = i := e.injective (hiu.trans hi.symm)
            exact hiC (hi'i ▸ hi'C)
    intro p hp q hq
    rcases Finset.mem_union.mp hp with hp_cp | hp_br <;>
    rcases Finset.mem_union.mp hq with hq_cp | hq_br
    · -- Both in `CP(T_C)`
      obtain ⟨pC, hpC, rfl⟩ := Finset.mem_image.mp hp_cp
      obtain ⟨qC, hqC, rfl⟩ := Finset.mem_image.mp hq_cp
      rcases PC.well_nested pC hpC qC hqC with hdisj | hle | hge
      · left
        intro x ⟨hx1, hx2⟩
        rcases (T.liftCritPat_covers_iff hFB hm pC x).mp hx1 with
          ⟨i, hi, hp1⟩ | ⟨i, d, j, hsucc, hp1, her1⟩ <;>
        rcases (T.liftCritPat_covers_iff hFB hm qC x).mp hx2 with
          ⟨i', hi', hq1⟩ | ⟨i', d', j', hsucc', hq1, her2⟩
        · exact hdisj i ⟨hp1, e.injective (hi.trans hi'.symm) ▸ hq1⟩
        · rcases T.inducedBinaryTree_partition hFB (T.critLeaves_sub_leaves m) hr x with
            ⟨_, hno⟩ | ⟨hnV, _⟩
          · exact hno (e i') d' (e j') ((hsucc_iff i' j' d').mp hsucc') her2
          · exact hnV (hi ▸ T.inducedEmb_mem L i)
        · rcases T.inducedBinaryTree_partition hFB (T.critLeaves_sub_leaves m) hr x with
            ⟨_, hno⟩ | ⟨hnV, _⟩
          · exact hno (e i) d (e j) ((hsucc_iff i j d).mp hsucc) her1
          · exact hnV (hi' ▸ T.inducedEmb_mem L i')
        · rcases T.inducedBinaryTree_partition hFB (T.critLeaves_sub_leaves m) hr x with
            ⟨_, hno⟩ | ⟨_, ⟨_, _, huniq⟩⟩
          · exact hno (e i) d (e j) ((hsucc_iff i j d).mp hsucc) her1
          · have heq := (huniq (e i, d, e j) ⟨(hsucc_iff i j d).mp hsucc, her1⟩).trans
              (huniq (e i', d', e j') ⟨(hsucc_iff i' j' d').mp hsucc', her2⟩).symm
            have hii' : i = i' := e.injective (congrArg Prod.fst heq)
            exact hdisj i ⟨hp1, hii' ▸ hq1⟩
      · right; left
        intro x hx
        rcases (T.liftCritPat_covers_iff hFB hm pC x).mp hx with
          ⟨i, hi, hpi⟩ | ⟨i, d, j, hs, hpi, her⟩
        · exact (T.liftCritPat_covers_iff hFB hm qC x).mpr (Or.inl ⟨i, hi, hle i hpi⟩)
        · exact (T.liftCritPat_covers_iff hFB hm qC x).mpr (Or.inr ⟨i, d, j, hs, hle i hpi, her⟩)
      · right; right
        intro x hx
        rcases (T.liftCritPat_covers_iff hFB hm qC x).mp hx with
          ⟨i, hi, hqi⟩ | ⟨i, d, j, hs, hqi, her⟩
        · exact (T.liftCritPat_covers_iff hFB hm pC x).mpr (Or.inl ⟨i, hi, hge i hqi⟩)
        · exact (T.liftCritPat_covers_iff hFB hm pC x).mpr (Or.inr ⟨i, d, j, hs, hge i hqi, her⟩)
    · rcases hbr_vs_cp hq_br hp_cp with hd | hle
      · exact Or.inl (Pattern.disjoint_symm hd)
      · exact Or.inr (Or.inr hle)
    · rcases hbr_vs_cp hp_br hq_cp with hd | hle
      · exact Or.inl hd
      · exact Or.inr (Or.inl hle)
    · -- Both in `Q`: either from distinct bridges (disjoint) or same bridge (by `Anc` comparison)
      obtain ⟨b₁, hb1, v₁, hbv1, rfl⟩ := mem_bridgeSubpats.mp hp_br
      obtain ⟨b₂, hb2, v₂, hbv2, rfl⟩ := mem_bridgeSubpats.mp hq_br
      by_cases hbb : b₁ = b₂
      · subst hbb
        by_cases h12 : T.Anc v₁ v₂
        · right; right
          intro x hx
          have h := (T.maxSubpat_covers_iff hbv2 x).mp hx
          exact (T.maxSubpat_covers_iff hbv1 x).mpr ⟨T.anc_trans h12 h.1, h.2⟩
        · by_cases h21 : T.Anc v₂ v₁
          · right; left
            intro x hx
            have h := (T.maxSubpat_covers_iff hbv1 x).mp hx
            exact (T.maxSubpat_covers_iff hbv2 x).mpr ⟨T.anc_trans h21 h.1, h.2⟩
          · left
            intro x ⟨hx1, hx2⟩
            have h1 := ((T.maxSubpat_covers_iff hbv1 x).mp hx1).1
            have h2 := ((T.maxSubpat_covers_iff hbv2 x).mp hx2).1
            rcases T.anc_total_of_anc h1 h2 with h | h
            · exact h12 h
            · exact h21 h
      · left
        obtain ⟨u₁, d₁, w₁, c₁, hic1, huc1, _, rfl⟩ := hb1
        obtain ⟨u₂, d₂, w₂, c₂, hic2, huc2, _, rfl⟩ := hb2
        intro x ⟨hx1, hx2⟩
        have her1 := (T.bridgePattern_covers_iff huc1 x).mp (T.maxSubpat_subpat hbv1 x hx1)
        have her2 := (T.bridgePattern_covers_iff huc2 x).mp (T.maxSubpat_subpat hbv2 x hx2)
        rcases T.inducedBinaryTree_partition hFB (T.critLeaves_sub_leaves m) hr x with
          ⟨_, hno⟩ | ⟨_, ⟨_, _, huniq⟩⟩
        · exact hno u₁ d₁ w₁ hic1 her1
        · have heq := (huniq (u₁, d₁, w₁) ⟨hic1, her1⟩).trans
            (huniq (u₂, d₂, w₂) ⟨hic2, her2⟩).symm
          have hu : u₁ = u₂ := congrArg Prod.fst heq
          have hd : d₁ = d₂ := congrArg (fun t => t.2.1) heq
          have hw : w₁ = w₂ := congrArg (fun t => t.2.2) heq
          subst hu; subst hd; subst hw
          have hc : c₁ = c₂ := Option.some.inj (huc1.symm.trans huc2)
          exact hbb (hc ▸ rfl)

theorem smallHierDef_patterns (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary)
    {m : ℕ} (hm : 0 < m) :
    (T.smallHierDef hFB hm).patterns = T.cpCritPatterns hFB m ∪ T.bridgeSubpats m := by rfl

theorem mem_cpCritPatterns {T : KOrderedTree 2 A n} {hFB : T.IsFullBinary} {m : ℕ}
    {p : Pattern n} :
    p ∈ T.cpCritPatterns hFB m ↔
      ∃ pC ∈ ((T.critTree hFB m).cpHierDef (T.critTree_isFullBinary hFB m)).patterns,
        T.liftCritPat m pC = p := by
  unfold cpCritPatterns; exact Finset.mem_image

theorem mem_smallHierDef_patterns {T : KOrderedTree 2 A n} {hFB : T.IsFullBinary}
    {m : ℕ} (hm : 0 < m) {p : Pattern n} :
    p ∈ (T.smallHierDef hFB hm).patterns ↔
      p ∈ T.cpCritPatterns hFB m ∨ p ∈ T.bridgeSubpats m := by
  rw [smallHierDef_patterns, Finset.mem_union]

/-! ### Depth, width, and inequivalent-pattern bounds of `smallHierDef` -/

theorem liftCritPat_injective (T : KOrderedTree 2 A n) (m : ℕ) :
    Function.Injective (T.liftCritPat m) := by
  intro p₁ p₂ h
  cases p₁ <;> cases p₂ <;> simp only [liftCritPat, reduceCtorEq] at h
  · injection h with h1; exact congrArg Pattern.subtree ((T.inducedEmb _).injective h1)
  · injection h with h1 h2
    exact congrArg₂ Pattern.context ((T.inducedEmb _).injective h1) ((T.inducedEmb _).injective h2)

theorem liftCritPat_subpat_iff (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary)
    {m : ℕ} (hm : 0 < m)
    {pC qC : Pattern (T.inducedVerts (T.critLeaves m)).card} :
    (T.liftCritPat m pC).Subpat T (T.liftCritPat m qC) ↔
      pC.Subpat (T.critTree hFB m) qC := by
  let L := T.critLeaves m
  let e := T.inducedEmb L
  let TC := T.critTree hFB m
  have hcov_vert : ∀ (rC : Pattern (T.inducedVerts L).card) i,
      (T.liftCritPat m rC).Covers T (e i) ↔ rC.Covers TC i := fun rC i => by
    have hanc := T.inducedBinaryTree_anc_iff hFB (T.critLeaves_sub_leaves m)
      (T.critLeaves_nonempty hFB m)
    cases rC with
    | subtree a => exact (hanc a i).symm
    | context a b => exact and_congr (hanc a i).symm (not_congr (hanc b i).symm)
  constructor
  · intro h i hi
    exact (hcov_vert qC i).mp (h (e i) ((hcov_vert pC i).mpr hi))
  · intro h x hx
    rcases (T.liftCritPat_covers_iff hFB hm pC x).mp hx with
      ⟨i, hi, hpi⟩ | ⟨i, d, j, hs, hpi, her⟩
    · exact (T.liftCritPat_covers_iff hFB hm qC x).mpr (Or.inl ⟨i, hi, h i hpi⟩)
    · exact (T.liftCritPat_covers_iff hFB hm qC x).mpr (Or.inr ⟨i, d, j, hs, h i hpi, her⟩)

theorem smallHierDef_depth_le (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary)
    {m : ℕ} (hm : 0 < m) :
    (T.smallHierDef hFB hm).depth ≤ m + 2 * (Nat.log 2 n + 1) := by
  classical
  let P := T.smallHierDef hFB hm
  let TC := T.critTree hFB m
  let hFBC := T.critTree_isFullBinary hFB m
  let PC := TC.cpHierDef hFBC
  let rank : Pattern n → ℕ := fun p =>
    if h : ∃ pC ∈ PC.patterns, T.liftCritPat m pC = p then
      m + PC.patDepth (Classical.choose h)
    else p.size T
  have hdisj_cp_br : ∀ {p q}, p ∈ T.cpCritPatterns hFB m → q ∈ T.bridgeSubpats m →
      ¬ p.Subpat T q := by
    intro p q hp hq hsub
    obtain ⟨_, x, hxV, hpx⟩ := T.cpCritPattern_covers_vert hFB hm hp
    exact (T.bridgeSubpat_props hFB hm hq).2.2 x (hsub x hpx) hxV
  have hmono : ∀ q p, P.DirectSubpat q p → rank q < rank p := by
    intro q p hdir
    rcases Finset.mem_union.mp hdir.1 with hq_cp | hq_br <;>
    rcases Finset.mem_union.mp hdir.2.1 with hp_cp | hp_br
    · have hqex : ∃ qC ∈ PC.patterns, T.liftCritPat m qC = q := Finset.mem_image.mp hq_cp
      have hpex : ∃ pC ∈ PC.patterns, T.liftCritPat m pC = p := Finset.mem_image.mp hp_cp
      simp only [rank, hqex, hpex, ↓reduceDIte]
      have hqspec := Classical.choose_spec hqex
      have hpspec := Classical.choose_spec hpex
      have hsubC : (Classical.choose hqex).Subpat TC (Classical.choose hpex) :=
        (T.liftCritPat_subpat_iff hFB hm).mp (hqspec.2.symm ▸ hpspec.2.symm ▸ hdir.2.2.1.1)
      have hneC : Classical.choose hqex ≠ Classical.choose hpex := fun h =>
        hdir.2.2.1.2 (hqspec.2.symm.trans ((congrArg (T.liftCritPat m) h).trans hpspec.2))
      exact Nat.add_lt_add_left (PC.patDepth_lt_of_strictSubpat hqspec.1 hpspec.1 ⟨hsubC, hneC⟩) m
    · exact False.elim (hdisj_cp_br hq_cp hp_br hdir.2.2.1.1)
    · have hqnot : ¬ ∃ qC ∈ PC.patterns, T.liftCritPat m qC = q := by
        rintro ⟨qC, hqC, rfl⟩
        exact hdisj_cp_br (Finset.mem_image_of_mem _ hqC) hq_br (Pattern.subpat_refl T _)
      have hpex : ∃ pC ∈ PC.patterns, T.liftCritPat m pC = p := Finset.mem_image.mp hp_cp
      simp only [rank, hqnot, hpex, ↓reduceDIte]
      have hsz := (T.bridgeSubpat_props hFB hm hq_br).2.1
      omega
    · have hqnot : ¬ ∃ qC ∈ PC.patterns, T.liftCritPat m qC = q := by
        rintro ⟨qC, hqC, rfl⟩
        exact hdisj_cp_br (Finset.mem_image_of_mem _ hqC) hq_br (Pattern.subpat_refl T _)
      have hpnot : ¬ ∃ pC ∈ PC.patterns, T.liftCritPat m pC = p := by
        rintro ⟨pC, hpC, rfl⟩
        exact hdisj_cp_br (Finset.mem_image_of_mem _ hpC) hp_br (Pattern.subpat_refl T _)
      simp only [rank, hqnot, hpnot, ↓reduceDIte]
      exact Pattern.strictSubpat_card_lt (P.all_valid q hdir.1) (P.all_valid p hdir.2.1) hdir.2.2.1
  have hrt_le := P.patDepth_le_of_rank rank hmono (.subtree T.root) P.root_mem
  have hrt_ex : ∃ pC ∈ PC.patterns, T.liftCritPat m pC = Pattern.subtree T.root :=
    ⟨.subtree TC.root, PC.root_mem, by
      simp only [liftCritPat]
      congr 1
      exact T.inducedBinaryTree_root_eq hFB (T.critLeaves_sub_leaves m)
        (T.critLeaves_nonempty hFB m) (T.root_mem_inducedVerts_critLeaves hFB hm)⟩
  simp only [rank, hrt_ex, ↓reduceDIte] at hrt_le
  have hspec := Classical.choose_spec hrt_ex
  have hchoose_rt : Classical.choose hrt_ex = Pattern.subtree TC.root := by
    apply T.liftCritPat_injective m
    rw [hspec.2]
    simp only [liftCritPat]
    congr 1
    exact (T.inducedBinaryTree_root_eq hFB (T.critLeaves_sub_leaves m)
      (T.critLeaves_nonempty hFB m) (T.root_mem_inducedVerts_critLeaves hFB hm)).symm
  rw [hchoose_rt] at hrt_le
  have hcp_d : PC.depth ≤ 2 * (Nat.log 2 (T.inducedVerts (T.critLeaves m)).card + 1) :=
    TC.cpHierDef_depth_le hFBC
  have hcard_le : (T.inducedVerts (T.critLeaves m)).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (T.inducedVerts (T.critLeaves m))
  have hlog_le : Nat.log 2 (T.inducedVerts (T.critLeaves m)).card ≤ Nat.log 2 n :=
    Nat.log_mono_right hcard_le
  rw [HierarchicalDef.depth_eq_patDepth_root]
  rw [HierarchicalDef.depth_eq_patDepth_root] at hcp_d
  change P.patDepth (.subtree T.root) ≤ m + 2 * (Nat.log 2 n + 1)
  omega

theorem smallHierDef_width_le (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary)
    {m : ℕ} (hm : 0 < m) :
    (T.smallHierDef hFB hm).width ≤ 15 := by
  classical
  let P := T.smallHierDef hFB hm
  let TC := T.critTree hFB m
  let hFBC := T.critTree_isFullBinary hFB m
  let PC := TC.cpHierDef hFBC
  let L := T.critLeaves m
  let e := T.inducedEmb L
  have hr := T.root_mem_inducedVerts_critLeaves hFB hm
  have hsucc_iff := T.inducedBinaryTree_succ_iff hFB (T.critLeaves_sub_leaves m)
    (T.critLeaves_nonempty hFB m)
  have hdisj_cp_br : ∀ {p q}, p ∈ T.cpCritPatterns hFB m → q ∈ T.bridgeSubpats m →
      ¬ p.Subpat T q := by
    intro p q hp hq hsub
    obtain ⟨_, x, hxV, hpx⟩ := T.cpCritPattern_covers_vert hFB hm hp
    exact (T.bridgeSubpat_props hFB hm hq).2.2 x (hsub x hpx) hxV
  rw [HierarchicalDef.width_le_iff]
  intro p hp
  rcases Finset.mem_union.mp hp with hp_cp | hp_br
  · -- Case 1: `p = liftCritPat m pC` for `pC ∈ PC.patterns`
    obtain ⟨pC, hpC, rfl⟩ := Finset.mem_image.mp hp_cp
    -- Boundary `P.boundary (liftCritPat pC) ⊆ e '' (PC.boundary pC)`
    have hbd_sub : P.boundary (T.liftCritPat m pC) ⊆ (PC.boundary pC).image e := by
      intro x hx
      obtain ⟨hpx, hnodir⟩ := P.mem_boundary.mp hx
      rcases (T.liftCritPat_covers_iff hFB hm pC x).mp hpx with
        ⟨i, rfl, hpi⟩ | ⟨i, d, j, hsucc, hpi, c, huc, hcx, hnvx⟩
      · refine Finset.mem_image_of_mem e (PC.mem_boundary.mpr ⟨hpi, fun qC hqC hqi => ?_⟩)
        have hqP : T.liftCritPat m qC ∈ P.patterns :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hqC.1)
        have hlt : (T.liftCritPat m qC).StrictSubpat T (T.liftCritPat m pC) :=
          ⟨(T.liftCritPat_subpat_iff hFB hm).mpr hqC.2.2.1.1,
           fun h => hqC.2.2.1.2 (T.liftCritPat_injective m h)⟩
        obtain ⟨r, hrp, hqr⟩ := P.exists_directSubpat_of_strictSubpat hqP hp hlt
        exact hnodir r hrp (hqr (e i) ((T.liftCritPat_covers_iff hFB hm qC (e i)).mpr
          (Or.inl ⟨i, rfl, hqi⟩)))
      · exfalso
        have hne : c ≠ e j := fun h => hnvx (h ▸ hcx)
        have hb : T.IsBridgePattern m (Pattern.context c (e j)) :=
          ⟨e i, d, e j, c, (hsucc_iff i j d).mp hsucc, huc, hne, rfl⟩
        have hbP : Pattern.context c (e j) ∈ P.patterns :=
          Finset.mem_union_right _ (mem_bridgeSubpats.mpr
            ⟨Pattern.context c (e j), hb, c, Pattern.covers_root (T.bridgePattern_isValid hb),
              (T.maxSubpat_root (T.bridgePattern_isValid hb)).symm⟩)
        have hb_lt : (Pattern.context c (e j)).StrictSubpat T (T.liftCritPat m pC) :=
          ⟨fun z hz => (T.liftCritPat_covers_iff hFB hm pC z).mpr
              (Or.inr ⟨i, d, j, hsucc, hpi, (T.bridgePattern_covers_iff huc z).mp hz⟩),
           fun h => hdisj_cp_br hp_cp (mem_bridgeSubpats.mpr
              ⟨Pattern.context c (e j), hb, c, Pattern.covers_root (T.bridgePattern_isValid hb),
                (T.maxSubpat_root (T.bridgePattern_isValid hb)).symm⟩)
                  (h ▸ Pattern.subpat_refl T _)⟩
        obtain ⟨r, hrp, hbr⟩ := P.exists_directSubpat_of_strictSubpat hbP hp hb_lt
        exact hnodir r hrp (hbr x ⟨hcx, hnvx⟩)
    -- Direct subpatterns of `liftCritPat pC`: split into `cpCritPatterns` vs `bridgeSubpats`
    have hdir_cp : (P.directSubpats (T.liftCritPat m pC) ∩ T.cpCritPatterns hFB m).card ≤
        (PC.directSubpats pC).card := by
      have hsub : P.directSubpats (T.liftCritPat m pC) ∩ T.cpCritPatterns hFB m ⊆
          (PC.directSubpats pC).image (T.liftCritPat m) := by
        intro q hq
        obtain ⟨hqd, hqcp⟩ := Finset.mem_inter.mp hq
        have hdir := P.mem_directSubpats.mp hqd
        obtain ⟨qC, hqC, rfl⟩ := Finset.mem_image.mp hqcp
        refine Finset.mem_image_of_mem _ (PC.mem_directSubpats.mpr ⟨hqC, hpC,
          ⟨(T.liftCritPat_subpat_iff hFB hm).mp hdir.2.2.1.1,
           fun h => hdir.2.2.1.2 (h ▸ rfl)⟩, fun rC hrC hqr hrp => ?_⟩)
        exact hdir.2.2.2 (T.liftCritPat m rC)
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hrC))
          ⟨(T.liftCritPat_subpat_iff hFB hm).mpr hqr.1,
           fun h => hqr.2 (T.liftCritPat_injective m h)⟩
          ⟨(T.liftCritPat_subpat_iff hFB hm).mpr hrp.1,
           fun h => hrp.2 (T.liftCritPat_injective m h)⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hdir_br : (P.directSubpats (T.liftCritPat m pC) ∩ T.bridgeSubpats m).card ≤
        2 * (PC.boundary pC).card := by
      -- Map each direct bridge subpattern `q` to the unique `(i, d) ∈ PC.boundary pC × Fin 2`
      -- whose edge-region covers `q` (in fact `q` equals that bridge pattern).
      have hex : ∀ q ∈ P.directSubpats (T.liftCritPat m pC) ∩ T.bridgeSubpats m,
          ∃ p_id : Fin (T.inducedVerts L).card × Fin 2,
            p_id.1 ∈ PC.boundary pC ∧
            ∃ j c, TC.succ p_id.1 p_id.2 = some j ∧ T.succ (e p_id.1) p_id.2 = some c ∧
              q = Pattern.context c (e j) := by
        intro q hq
        obtain ⟨hqd, hqbr⟩ := Finset.mem_inter.mp hq
        have hdir := P.mem_directSubpats.mp hqd
        obtain ⟨b, hb, v, hbv, hqv⟩ := mem_bridgeSubpats.mp hqbr
        obtain ⟨u, d, w, c, hic, huc, hne, rfl⟩ := hb
        obtain ⟨i, hi⟩ := T.exists_inducedEmb_eq L hic.1
        obtain ⟨j, hj⟩ := T.exists_inducedEmb_eq L hic.2.1
        have hsucc : TC.succ i d = some j := (hsucc_iff i j d).mpr (hi.symm ▸ hj.symm ▸ hic)
        have hqr := Pattern.covers_root (P.all_valid q hdir.1)
        have hher := (T.bridgePattern_covers_iff huc q.root).mp
          (T.maxSubpat_subpat hbv q.root (hqv ▸ hqr))
        have hpi : pC.Covers TC i := by
          rcases (T.liftCritPat_covers_iff hFB hm pC q.root).mp (hdir.2.2.1.1 q.root hqr) with
            ⟨i', hi', _⟩ | ⟨i', d', j', hsucc', hi'C, her'⟩
          · exact False.elim ((T.bridgeSubpat_props hFB hm hqbr).2.2 q.root hqr
              (hi' ▸ T.inducedEmb_mem L i'))
          · rcases T.inducedBinaryTree_partition hFB (T.critLeaves_sub_leaves m) hr q.root with
              ⟨_, hno⟩ | ⟨_, ⟨_, _, huniq⟩⟩
            · exact False.elim (hno u d w hic hher)
            · have heq := (huniq (e i', d', e j') ⟨(hsucc_iff i' j' d').mp hsucc', her'⟩).trans
                (huniq (u, d, w) ⟨hic, hher⟩).symm
              exact e.injective ((congrArg Prod.fst heq).trans hi.symm) ▸ hi'C
        have hbd_i : i ∈ PC.boundary pC := by
          refine PC.mem_boundary.mpr ⟨hpi, fun rC hrC hri => ?_⟩
          have hrP : T.liftCritPat m rC ∈ P.patterns :=
            Finset.mem_union_left _ (Finset.mem_image_of_mem _ hrC.1)
          have hqr_sub : q.Subpat T (T.liftCritPat m rC) := fun x hx =>
            (T.liftCritPat_covers_iff hFB hm pC x |> fun _ =>
              (T.liftCritPat_covers_iff hFB hm rC x).mpr
                (Or.inr ⟨i, d, j, hsucc, hri, hi.symm ▸ hj.symm ▸
                  (T.bridgePattern_covers_iff huc x).mp (T.maxSubpat_subpat hbv x (hqv ▸ hx))⟩))
          have hqr_ne : q ≠ T.liftCritPat m rC := fun h =>
            hdisj_cp_br (Finset.mem_image_of_mem _ hrC.1) hqbr (h ▸ Pattern.subpat_refl T _)
          have hrp_lt : (T.liftCritPat m rC).StrictSubpat T (T.liftCritPat m pC) :=
            ⟨(T.liftCritPat_subpat_iff hFB hm).mpr hrC.2.2.1.1,
             fun h => hrC.2.2.1.2 (T.liftCritPat_injective m h)⟩
          exact hdir.2.2.2 _ hrP ⟨hqr_sub, hqr_ne⟩ hrp_lt
        -- Furthermore `q = Pattern.context c (e j)` because the full bridge is in `P` and `< p`.
        have hb_mem : Pattern.context c w ∈ P.patterns :=
          Finset.mem_union_right _ (mem_bridgeSubpats.mpr
            ⟨Pattern.context c w, ⟨u, d, w, c, hic, huc, hne, rfl⟩, c,
              Pattern.covers_root (T.bridgePattern_isValid ⟨u, d, w, c, hic, huc, hne, rfl⟩),
              (T.maxSubpat_root (T.bridgePattern_isValid ⟨u, d, w, c, hic, huc, hne, rfl⟩)).symm⟩)
        have hqb_sub : q.Subpat T (Pattern.context c w) := hqv ▸ T.maxSubpat_subpat hbv
        have hbp_lt : (Pattern.context c w).StrictSubpat T (T.liftCritPat m pC) :=
          ⟨fun x hx => (T.liftCritPat_covers_iff hFB hm pC x).mpr
              (Or.inr ⟨i, d, j, hsucc, hpi, hi.symm ▸ hj.symm ▸
                (T.bridgePattern_covers_iff huc x).mp hx⟩),
           fun h => hdisj_cp_br hp_cp (mem_bridgeSubpats.mpr
              ⟨Pattern.context c w, ⟨u, d, w, c, hic, huc, hne, rfl⟩, c,
                Pattern.covers_root (T.bridgePattern_isValid ⟨u, d, w, c, hic, huc, hne, rfl⟩),
                (T.maxSubpat_root (T.bridgePattern_isValid ⟨u, d, w, c, hic, huc, hne, rfl⟩)).symm⟩)
              (h ▸ Pattern.subpat_refl T _)⟩
        have hqb_eq : q = Pattern.context c w := by
          by_contra hne_b
          exact hdir.2.2.2 _ hb_mem ⟨hqb_sub, hne_b⟩ hbp_lt
        exact ⟨(i, d), hbd_i, j, c, hsucc, hi ▸ huc, hj ▸ hqb_eq⟩
      choose f hfbd hfeq using hex
      have hinj : Set.InjOn
          (fun q => if hq : q ∈ P.directSubpats (T.liftCritPat m pC) ∩ T.bridgeSubpats m
            then f q hq else (TC.root, 0))
          ((P.directSubpats (T.liftCritPat m pC) ∩ T.bridgeSubpats m : Finset _) :
            Set (Pattern n)) := by
        intro q₁ hq1 q₂ hq2 heq
        have h1 : q₁ ∈ P.directSubpats (T.liftCritPat m pC) ∩ T.bridgeSubpats m := hq1
        have h2 : q₂ ∈ P.directSubpats (T.liftCritPat m pC) ∩ T.bridgeSubpats m := hq2
        simp only [h1, h2, ↓reduceDIte] at heq
        obtain ⟨j₁, c₁, hs1, huc1, hq1e⟩ := hfeq q₁ h1
        obtain ⟨j₂, c₂, hs2, huc2, hq2e⟩ := hfeq q₂ h2
        rw [heq] at hs1 huc1
        have hj : j₁ = j₂ := Option.some.inj (hs1.symm.trans hs2)
        have hc : c₁ = c₂ := Option.some.inj (huc1.symm.trans huc2)
        rw [hq1e, hq2e, hj, hc]
      calc (P.directSubpats (T.liftCritPat m pC) ∩ T.bridgeSubpats m).card
          ≤ (PC.boundary pC ×ˢ (Finset.univ : Finset (Fin 2))).card :=
            Finset.card_le_card_of_injOn _ (fun q hq => by
              have hq' : q ∈ P.directSubpats (T.liftCritPat m pC) ∩ T.bridgeSubpats m := hq
              simp only [hq', ↓reduceDIte, Finset.mem_coe, Finset.mem_product, Finset.mem_univ,
                and_true]
              exact hfbd q hq') hinj
        _ = 2 * (PC.boundary pC).card := by simp [Finset.card_product, mul_comm]
    have hdir_split : (P.directSubpats (T.liftCritPat m pC)).card ≤
        (P.directSubpats (T.liftCritPat m pC) ∩ T.cpCritPatterns hFB m).card +
        (P.directSubpats (T.liftCritPat m pC) ∩ T.bridgeSubpats m).card := by
      have hsub : P.directSubpats (T.liftCritPat m pC) ⊆
          (P.directSubpats (T.liftCritPat m pC) ∩ T.cpCritPatterns hFB m) ∪
          (P.directSubpats (T.liftCritPat m pC) ∩ T.bridgeSubpats m) := by
        intro q hq
        rcases Finset.mem_union.mp (P.mem_directSubpats.mp hq).1 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hq, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hq, h2⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hbd_card : (P.boundary (T.liftCritPat m pC)).card ≤ (PC.boundary pC).card :=
      (Finset.card_le_card hbd_sub).trans Finset.card_image_le
    have hpc_w : PC.branchingSize pC ≤ 5 :=
      (PC.branchingSize_le_width hpC).trans (TC.cpHierDef_width_le hFBC)
    change P.branchingSize (T.liftCritPat m pC) ≤ 15
    rw [HierarchicalDef.branchingSize_eq] at hpc_w ⊢
    omega
  · -- Case 2: `p ∈ bridgeSubpats m` has `|boundary p| ≤ 1` and `|directSubpats p| ≤ 2`
    obtain ⟨b, hb, v, hbv, rfl⟩ := mem_bridgeSubpats.mp hp_br
    have hrt_eq : (T.maxSubpat b v).root = v := by
      cases b with | subtree _ => rfl | context _ w => simp only [maxSubpat]; split_ifs <;> rfl
    have hrt_cov : (T.maxSubpat b v).Covers T v := by
      have h := Pattern.covers_root (T.maxSubpat_isValid b v)
      rwa [hrt_eq] at h
    have hbd_sub : P.boundary (T.maxSubpat b v) ⊆ {v} := by
      intro x hx
      obtain ⟨hpx, hnodir⟩ := P.mem_boundary.mp hx
      by_contra hxv
      have hxv' : x ≠ v := Finset.mem_singleton.not.mp hxv
      have hpa : T.ProperAnc v x :=
        T.properAnc_iff.mpr ⟨((T.maxSubpat_covers_iff hbv x).mp hpx).1, Ne.symm hxv'⟩
      obtain ⟨d, c, hvc, hcx⟩ := T.exists_first_child_of_properAnc hpa
      have hpc : (T.maxSubpat b v).Covers T c :=
        Pattern.covers_convex hrt_cov (Relation.ReflTransGen.single ⟨d, hvc⟩) hcx hpx
      have hbc : b.Covers T c := T.maxSubpat_subpat hbv c hpc
      have hcP : T.maxSubpat b c ∈ P.patterns :=
        Finset.mem_union_right _ (mem_bridgeSubpats.mpr ⟨b, hb, c, hbc, rfl⟩)
      have hc_lt : (T.maxSubpat b c).StrictSubpat T (T.maxSubpat b v) := by
        refine ⟨fun z hz => ?_, fun h => ?_⟩
        · have hz' := (T.maxSubpat_covers_iff hbc z).mp hz
          exact (T.maxSubpat_covers_iff hbv z).mpr
            ⟨T.anc_trans (Relation.ReflTransGen.single ⟨d, hvc⟩) hz'.1, hz'.2⟩
        · have hcv : (T.maxSubpat b c).Covers T v := h.symm ▸ hrt_cov
          exact T.acyclic v (Relation.TransGen.head' ⟨d, hvc⟩
            ((T.maxSubpat_covers_iff hbc v).mp hcv).1)
      obtain ⟨r, hrp, hcr⟩ := P.exists_directSubpat_of_strictSubpat hcP hp hc_lt
      exact hnodir r hrp (hcr x ((T.maxSubpat_covers_iff hbc x).mpr
        ⟨hcx, T.maxSubpat_subpat hbv x hpx⟩))
    have hdir_sub : P.directSubpats (T.maxSubpat b v) ⊆
        (Finset.univ : Finset (Fin 2)).image (fun d =>
          match T.succ v d with | none => Pattern.subtree v | some c => T.maxSubpat b c) := by
      intro q hq
      have hdir := P.mem_directSubpats.mp hq
      have hqr := Pattern.covers_root (P.all_valid q hdir.1)
      have hqrv := hdir.2.2.1.1 q.root hqr
      have hq_ne_v : q.root ≠ v := by
        intro hrv
        have hq_br : q ∈ T.bridgeSubpats m :=
          (Finset.mem_union.mp hdir.1).resolve_left fun hcp =>
            hdisj_cp_br hcp hp_br hdir.2.2.1.1
        obtain ⟨b', hb', v', hbv', hqv'⟩ := mem_bridgeSubpats.mp hq_br
        have hv'_eq : v' = v := by
          rw [← hrv, hqv']
          cases b' with
          | subtree _ => rfl
          | context _ w' => simp only [maxSubpat]; split_ifs <;> rfl
        have hb'_eq : b' = b := by
          obtain ⟨u₁, d₁, w₁, c₁, hic1, huc1, _, rfl⟩ := hb'
          obtain ⟨u₂, d₂, w₂, c₂, hic2, huc2, _, rfl⟩ := hb
          have her1 := (T.bridgePattern_covers_iff huc1 q.root).mp
            (T.maxSubpat_subpat hbv' q.root (hqv' ▸ hqr))
          have her2 := (T.bridgePattern_covers_iff huc2 q.root).mp
            (T.maxSubpat_subpat hbv q.root hqrv)
          rcases T.inducedBinaryTree_partition hFB (T.critLeaves_sub_leaves m) hr q.root with
            ⟨_, hno⟩ | ⟨_, ⟨_, _, huniq⟩⟩
          · exact False.elim (hno u₁ d₁ w₁ hic1 her1)
          · have heq := (huniq (u₁, d₁, w₁) ⟨hic1, her1⟩).trans
              (huniq (u₂, d₂, w₂) ⟨hic2, her2⟩).symm
            have hu : u₁ = u₂ := congrArg Prod.fst heq
            have hd : d₁ = d₂ := congrArg (fun t => t.2.1) heq
            have hw : w₁ = w₂ := congrArg (fun t => t.2.2) heq
            subst hu; subst hd; subst hw
            rw [Option.some.inj (huc1.symm.trans huc2)]
        exact hdir.2.2.1.2 (hqv'.trans (by rw [hb'_eq, hv'_eq]))
      have hpa : T.ProperAnc v q.root :=
        T.properAnc_iff.mpr ⟨((T.maxSubpat_covers_iff hbv q.root).mp hqrv).1, Ne.symm hq_ne_v⟩
      obtain ⟨d, c, hvc, hcqr⟩ := T.exists_first_child_of_properAnc hpa
      have hpc : (T.maxSubpat b v).Covers T c :=
        Pattern.covers_convex hrt_cov (Relation.ReflTransGen.single ⟨d, hvc⟩) hcqr hqrv
      have hbc : b.Covers T c := T.maxSubpat_subpat hbv c hpc
      have hcP : T.maxSubpat b c ∈ P.patterns :=
        Finset.mem_union_right _ (mem_bridgeSubpats.mpr ⟨b, hb, c, hbc, rfl⟩)
      have hqc_sub : q.Subpat T (T.maxSubpat b c) := fun x hx =>
        (T.maxSubpat_covers_iff hbc x).mpr
          ⟨T.anc_trans hcqr (Pattern.anc_root_of_covers hx),
            T.maxSubpat_subpat hbv x (hdir.2.2.1.1 x hx)⟩
      have hcp_lt : (T.maxSubpat b c).StrictSubpat T (T.maxSubpat b v) := by
        refine ⟨fun z hz => ?_, fun h => ?_⟩
        · have hz' := (T.maxSubpat_covers_iff hbc z).mp hz
          exact (T.maxSubpat_covers_iff hbv z).mpr
            ⟨T.anc_trans (Relation.ReflTransGen.single ⟨d, hvc⟩) hz'.1, hz'.2⟩
        · have hcv : (T.maxSubpat b c).Covers T v := h.symm ▸ hrt_cov
          exact T.acyclic v (Relation.TransGen.head' ⟨d, hvc⟩
            ((T.maxSubpat_covers_iff hbc v).mp hcv).1)
      have hqc_eq : q = T.maxSubpat b c := by
        by_contra hne_c
        exact hdir.2.2.2 _ hcP ⟨hqc_sub, hne_c⟩ hcp_lt
      refine Finset.mem_image.mpr ⟨d, Finset.mem_univ d, ?_⟩
      simp [hvc, hqc_eq]
    have hbd_c : (P.boundary (T.maxSubpat b v)).card ≤ 1 :=
      (Finset.card_le_card hbd_sub).trans (by simp)
    have hdir_c : (P.directSubpats (T.maxSubpat b v)).card ≤ 2 :=
      (Finset.card_le_card hdir_sub).trans (Finset.card_image_le.trans (by simp))
    change P.branchingSize (T.maxSubpat b v) ≤ 15
    rw [HierarchicalDef.branchingSize_eq]
    omega

/-- Number of contraction patterns in `CP(T)` is at most `n`. -/
theorem cpHierDef_patterns_card_le (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary) :
    (T.cpHierDef hFB).patterns.card ≤ n := by
  classical
  -- Each contraction pattern `(u', w')` is uniquely determined by its root `u' : Fin n`!
  -- Wait: two distinct contraction patterns could share `u'` only if they have distinct holes `w'`,
  -- impossible because `CP(T)` is well-nested (wait: if `u'` is the root of two patterns, one is a
  -- subpattern of the other). Instead map each contraction pattern to its pruned leaf `w`, which is
  -- pruned in a unique round `r` and uniquely determines the pattern!
  let CP := T.cpPatternsUpTo T.contractRounds
  have hcp_le : CP.card ≤ T.leaves.card := by
    have hex : ∀ p ∈ CP, ∃ w ∈ T.leaves, ∃ i < T.contractRounds,
        T.PrunedAt i w ∧
        ∃ v u d_u w' u',
          T.InducedChild (T.contractLeaves i) u d_u v ∧
          T.InducedChild (T.contractLeaves i) v (if i % 2 = 0 then 0 else 1) w ∧
          T.InducedChild (T.contractLeaves i) v (otherDir (if i % 2 = 0 then 0 else 1)) w' ∧
          T.succ u d_u = some u' ∧ p = Pattern.context u' w' := by
      intro p hp
      obtain ⟨i, hi, w, v, u, d_u, w', u', hpw, huv, hvw, hvw', huu', rfl⟩ :=
        (T.mem_cpPatternsUpTo _ _).mp hp
      exact ⟨w, (T.mem_leaves_iff w).mpr hpw.1.1, i, hi, hpw, v, u, d_u, w', u', huv, hvw, hvw',
        huu', rfl⟩
    choose f hfl hfi using hex
    have hinj : Set.InjOn (fun p => if hp : p ∈ CP then f p hp else T.root)
        (CP : Set (Pattern n)) := by
      intro p₁ hp1 p₂ hp2 heq
      have h1 : p₁ ∈ CP := hp1; have h2 : p₂ ∈ CP := hp2
      simp only [h1, h2, ↓reduceDIte] at heq
      obtain ⟨i₁, _, hpw1, v₁, u₁, du₁, w₁', u₁', huv1, hvw1, hvw'1, huu1, hp1e⟩ := hfi p₁ h1
      obtain ⟨i₂, _, hpw2, v₂, u₂, du₂, w₂', u₂', huv2, hvw2, hvw'2, huu2, hp2e⟩ := hfi p₂ h2
      rw [heq] at hpw1 hvw1
      -- A leaf `w` can be pruned at a unique round `i` (`i / 2` is the 2-adic valuation of
      -- `leafRank w`, and `i % 2` is its direction in `T_{2 * (i / 2)}`).
      have hdiv_eq : i₁ / 2 = i₂ / 2 := by
        have h1_mem := (T.mem_contractLeavesEven (i₁ / 2) _).mp hpw1.2.1
        have h2_mem := (T.mem_contractLeavesEven (i₂ / 2) _).mp hpw2.2.1
        have h1_dvd : 2 ^ (i₁ / 2) ∣ T.leafRank (f p₂ h2) :=
          h1_mem.2.resolve_left (not_not.mpr hpw1.1)
        have h2_dvd : 2 ^ (i₂ / 2) ∣ T.leafRank (f p₂ h2) :=
          h2_mem.2.resolve_left (not_not.mpr hpw2.1)
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hpw1.2.2.1 (dvd_trans (pow_dvd_pow 2 hlt) h2_dvd)
        · exact hpw2.2.2.1 (dvd_trans (pow_dvd_pow 2 hgt) h1_dvd)
      have hmod_eq : i₁ % 2 = i₂ % 2 := by
        obtain ⟨vp1, hvp1⟩ := hpw1.2.2.2
        obtain ⟨vp2, hvp2⟩ := hpw2.2.2.2
        rw [hdiv_eq] at hvp1
        have hr0 := T.root_mem_inducedVerts_of_extrema hFB
          (T.contractLeaves_extrema (2 * (i₂ / 2)))
        have hcl : T.contractLeaves (2 * (i₂ / 2)) = T.contractLeavesEven (i₂ / 2) := by
          ext x; rw [T.mem_contractLeaves]; simp
        simp only [hcl] at hr0
        obtain ⟨_, _, huniq⟩ := T.exists_unique_inducedParent hFB
          (by simpa [hcl] using T.contractLeaves_sub_leaves (2 * (i₂ / 2)))
          hr0.1 hr0.2 hvp2.2.1 (ne_root_of_inducedChild hvp2)
        have hd_eq := congrArg Prod.snd
          ((huniq (vp1, if i₁ % 2 = 0 then 0 else 1) hvp1).trans
           (huniq (vp2, if i₂ % 2 = 0 then 0 else 1) hvp2).symm)
        rcases Nat.mod_two_eq_zero_or_one i₁ with h1m | h1m <;>
        rcases Nat.mod_two_eq_zero_or_one i₂ with h2m | h2m <;> simp_all
      have hi_eq : i₁ = i₂ := by omega
      subst hi_eq
      have hr_i := T.root_mem_inducedVerts_of_extrema hFB (T.contractLeaves_extrema i₁)
      have hv_eq : v₁ = v₂ := by
        obtain ⟨_, _, huniq⟩ := T.exists_unique_inducedParent hFB
          (T.contractLeaves_sub_leaves i₁) hr_i.1 hr_i.2 hvw2.2.1 (ne_root_of_inducedChild hvw2)
        exact congrArg Prod.fst
          ((huniq (v₁, if i₁ % 2 = 0 then 0 else 1) hvw1).trans
           (huniq (v₂, if i₁ % 2 = 0 then 0 else 1) hvw2).symm)
      subst hv_eq
      have hw'_eq : w₁' = w₂' := T.inducedChild_unique hvw'1 hvw'2
      have hu_eq : u₁ = u₂ ∧ du₁ = du₂ := by
        have hvne := T.inducedParent_ne_root_of_internal (T.contractLeaves_extrema i₁) hpw2.1 hvw2
        obtain ⟨_, _, huniq⟩ := T.exists_unique_inducedParent hFB
          (T.contractLeaves_sub_leaves i₁) hr_i.1 hr_i.2 huv2.2.1 hvne
        have h := (huniq (u₁, du₁) huv1).trans (huniq (u₂, du₂) huv2).symm
        exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      rcases hu_eq with ⟨rfl, rfl⟩
      have hu'_eq : u₁' = u₂' := Option.some.inj (huu1.symm.trans huu2)
      rw [hp1e, hp2e, hu'_eq, hw'_eq]
    exact Finset.card_le_card_of_injOn _ (fun p hp => by
      have hp' : p ∈ CP := hp
      simp only [hp', ↓reduceDIte]
      exact hfl p hp') hinj
  have hsz := T.fullBinary_size_add_one hFB
  have hle : (T.cpHierDef hFB).patterns.card ≤ 1 + CP.card := by
    rw [T.cpHierDef_patterns hFB]
    exact (Finset.card_insert_le _ _).trans (by dsimp only [CP]; omega)
  have hpos := T.size_pos
  -- If `n = 1`, `CP = ∅` so `patterns.card = 1 ≤ 1`; if `n ≥ 2`, `leaves.card = (n + 1) / 2 ≤ n -
  -- 1`
  by_cases hn1 : n = 1
  · have hcr0 : T.contractRounds = 0 := by
      have : T.leaves.card = 1 := by omega
      rw [T.contractRounds_eq]; simp [this]
    have hemp : CP = ∅ := by ext p; simp [CP, T.mem_cpPatternsUpTo, hcr0]
    rw [T.cpHierDef_patterns hFB, show T.cpPatternsUpTo T.contractRounds = ∅ from hemp]
    simp [hn1]
  · omega

/-- Upper bound on the number of inequivalent patterns in `smallHierDef` in terms of `m` and
`|A|`: `inequivCount ≤ |critAugVerts m| + (9 · 2^|A| + 1)^m`. -/
theorem smallHierDef_inequivCount_le [Fintype A] (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary)
    {m : ℕ} (hm : 0 < m) :
    (T.smallHierDef hFB hm).inequivCount ≤
      (3 + 6 * ((n - 1) / m)) + (9 * 2 ^ Fintype.card A + 1) ^ m := by
  classical
  let P := T.smallHierDef hFB hm
  let ι := {p : Pattern n // p ∈ T.cpCritPatterns hFB m} ⊕ (Fin m → Option (PatCodeSym A))
  let classify : {p : Pattern n // p ∈ P.patterns} → ι := fun p =>
    if hcp : p.1 ∈ T.cpCritPatterns hFB m then Sum.inl ⟨p.1, hcp⟩
    else Sum.inr (T.paddedPreorderCode m p.1)
  have hcls : ∀ a b : {p : Pattern n // p ∈ P.patterns}, classify a = classify b →
      P.PatternIso a.1 b.1 := by
    intro a b hab
    dsimp only [classify] at hab
    by_cases ha : a.1 ∈ T.cpCritPatterns hFB m <;> by_cases hb : b.1 ∈ T.cpCritPatterns hFB m
    · simp only [ha, hb, ↓reduceDIte] at hab
      injection hab with hsub
      have : a.1 = b.1 :=
        congrArg (Subtype.val : {p // p ∈ T.cpCritPatterns hFB m} → Pattern n) hsub
      rw [this]; exact P.patternIso_refl b.1
    · simp only [ha, hb, ↓reduceDIte] at hab; cases hab
    · simp only [ha, hb, ↓reduceDIte] at hab; cases hab
    · simp only [ha, hb, ↓reduceDIte] at hab
      -- Both `a.1, b.1 ∈ bridgeSubpats m` with equal padded preorder codes
      have ha_br : a.1 ∈ T.bridgeSubpats m := (Finset.mem_union.mp a.2).resolve_left ha
      have hb_br : b.1 ∈ T.bridgeSubpats m := (Finset.mem_union.mp b.2).resolve_left hb
      have hpa := P.all_valid a.1 a.2
      have hpb := P.all_valid b.1 b.2
      have hsa := (T.bridgeSubpat_props hFB hm ha_br).2.1
      have hsb := (T.bridgeSubpat_props hFB hm hb_br).2.1
      have hcode := T.preorderCode_eq_of_padded_eq hpa hpb (le_of_lt hsa) (le_of_lt hsb)
        (Sum.inr.inj hab)
      obtain ⟨_, e0, he0r, he0s, he0l, he0h⟩ :=
        T.preorderCodeAux_prefix_iso hpa hpb (Pattern.covers_root hpa) (Pattern.covers_root hpb)
          (r₁ := []) (r₂ := []) (by simpa [KOrderedTree.preorderCode_eq] using hcode)
      -- Convert `{y // T.Anc r y ∧ p.Covers T y}` to `{y // p.Covers T y}`
      let covEquiv (p : Pattern n) : {y // p.Covers T y} ≃ {y // T.Anc p.root y ∧ p.Covers T y} :=
        { toFun := fun y => ⟨y.1, Pattern.anc_root_of_covers y.2, y.2⟩
          invFun := fun y => ⟨y.1, y.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let e : {y // a.1.Covers T y} ≃ {y // b.1.Covers T y} :=
        (covEquiv a.1).trans (e0.trans (covEquiv b.1).symm)
      have he_succ : ∀ x y d, T.succ x.1 d = some y.1 ↔ T.succ (e x).1 d = some (e y).1 :=
        fun x y d => he0s (covEquiv a.1 x) (covEquiv a.1 y) d
      have he_lab : ∀ x s, T.label x.1 s ↔ T.label (e x).1 s :=
        fun x s => he0l (covEquiv a.1 x) s
      have he_hole : ∀ x d, a.1.HoleEdge T x.1 d ↔ b.1.HoleEdge T (e x).1 d :=
        fun x d => he0h (covEquiv a.1 x) d
      -- Ancestor preservation on covered sets (by convexity of covered sets!)
      have he_anc : ∀ x y : {z // a.1.Covers T z}, T.Anc x.1 y.1 ↔ T.Anc (e x).1 (e y).1 := by
        have hfwd : ∀ {p₁ p₂ : Pattern n} (f : {z // p₁.Covers T z} → {z // p₂.Covers T z})
            (_hfs : ∀ u v d, T.succ u.1 d = some v.1 → T.succ (f u).1 d = some (f v).1)
            (u v : {z // p₁.Covers T z}), T.Anc u.1 v.1 → T.Anc (f u).1 (f v).1 := by
          intro p₁ p₂ f hfs u v huv
          have hwf := T.isAcyclic_iff_wf.mp T.acyclic
          induction u using (InvImage.wf Subtype.val hwf).induction with
          | h u ih =>
              rcases Relation.reflTransGen_iff_eq_or_transGen.mp huv with heq | hpa'
              · rw [Subtype.ext heq]; exact T.anc_refl _
              · obtain ⟨d, c, hudc, hcv⟩ := T.exists_first_child_of_properAnc hpa'
                have hpc : p₁.Covers T c :=
                  Pattern.covers_convex u.2 (Relation.ReflTransGen.single ⟨d, hudc⟩) hcv v.2
                have hstep := hfs u ⟨c, hpc⟩ d hudc
                exact T.anc_trans (Relation.ReflTransGen.single ⟨d, hstep⟩)
                  (ih ⟨c, hpc⟩ ⟨d, hudc⟩ hcv)
        intro x y
        refine ⟨hfwd e (fun u v d => (he_succ u v d).mp) x y, fun h => ?_⟩
        simpa using hfwd e.symm (fun u v d hu => by
          simpa using (he_succ (e.symm u) (e.symm v) d).mpr (by simpa using hu)) (e x) (e y) h
      -- `isContext` equality via `exists_unique_holeEdge`
      have hisCtx : a.1.isContext = b.1.isContext := by
        have hctx_iff : ∀ {p : Pattern n}, p.IsValid T →
            (p.isContext = true ↔ ∃ x : {z // p.Covers T z}, ∃ d, p.HoleEdge T x.1 d) := by
          intro p hp
          cases p with
          | subtree _ => simp [Pattern.isContext_subtree, Pattern.holeEdge_subtree]
          | context v w =>
              simp only [Pattern.isContext_context, true_iff]
              obtain ⟨⟨u, d⟩, ⟨hcov, hsu⟩, _⟩ := Pattern.exists_unique_holeEdge hp
              exact ⟨⟨u, hcov⟩, d, hsu⟩
        rw [Bool.eq_iff_iff, hctx_iff hpa, hctx_iff hpb]
        constructor
        · rintro ⟨x, d, hh⟩; exact ⟨e x, d, (he_hole x d).mp hh⟩
        · rintro ⟨y, d, hh⟩; exact ⟨e.symm y, d, (he_hole (e.symm y) d).mpr (by simpa using hh)⟩
      -- Characterization of `P`-subpatterns of any `q ∈ bridgeSubpats m`:
      -- `r ∈ P ∧ r ≤ q ↔ ∃ x ∈ V[q], r = maxSubpat q x`!
      have hbr_subpats : ∀ {q : Pattern n}, q ∈ T.bridgeSubpats m →
          ∀ {r : Pattern n}, (r ∈ P.patterns ∧ r.Subpat T q) ↔
            ∃ x : {z // q.Covers T z}, r = T.maxSubpat q x.1 := by
        intro q hq r
        obtain ⟨br, hbr, v0, hbrv0, hq_eq⟩ := mem_bridgeSubpats.mp hq
        constructor
        · rintro ⟨hrP, hrq⟩
          have hr_br : r ∈ T.bridgeSubpats m := by
            refine (Finset.mem_union.mp hrP).resolve_left fun hcp => ?_
            obtain ⟨_, x, hxV, hrx⟩ := T.cpCritPattern_covers_vert hFB hm hcp
            exact (T.bridgeSubpat_props hFB hm hq).2.2 x (hrq x hrx) hxV
          obtain ⟨br', hbr', v', hbr'v', rfl⟩ := mem_bridgeSubpats.mp hr_br
          have hrt_v' : (T.maxSubpat br' v').root = v' := by
            cases br' with
            | subtree _ => rfl
            | context _ w => simp only [maxSubpat]; split_ifs <;> rfl
          have hrv' : (T.maxSubpat br' v').Covers T v' := by
            have h := Pattern.covers_root (T.maxSubpat_isValid br' v')
            rwa [hrt_v'] at h
          have hqv' : q.Covers T v' := hrq v' hrv'
          have hbr_eq : br' = br := by
            obtain ⟨u₁, d₁, w₁, c₁, hic1, huc1, _, rfl⟩ := hbr'
            obtain ⟨u₂, d₂, w₂, c₂, hic2, huc2, _, rfl⟩ := hbr
            have her1 := (T.bridgePattern_covers_iff huc1 v').mp hbr'v'
            have her2 := (T.bridgePattern_covers_iff huc2 v').mp
              (T.maxSubpat_subpat hbrv0 v' (hq_eq ▸ hqv'))
            rcases T.inducedBinaryTree_partition hFB (T.critLeaves_sub_leaves m)
              (T.root_mem_inducedVerts_critLeaves hFB hm) v' with ⟨_, hno⟩ | ⟨_, ⟨_, _, huniq⟩⟩
            · exact False.elim (hno u₁ d₁ w₁ hic1 her1)
            · have heq := (huniq (u₁, d₁, w₁) ⟨hic1, her1⟩).trans
                (huniq (u₂, d₂, w₂) ⟨hic2, her2⟩).symm
              have hu : u₁ = u₂ := congrArg Prod.fst heq
              have hd : d₁ = d₂ := congrArg (fun t => t.2.1) heq
              have hw : w₁ = w₂ := congrArg (fun t => t.2.2) heq
              subst hu; subst hd; subst hw
              rw [Option.some.inj (huc1.symm.trans huc2)]
          subst hbr_eq
          refine ⟨⟨v', hqv'⟩, ?_⟩
          dsimp only
          rw [hq_eq, T.maxSubpat_idemp hbrv0 (hq_eq ▸ hqv')]
        · rintro ⟨x, rfl⟩
          have hmax_eq : T.maxSubpat q x.1 = T.maxSubpat br x.1 := by
            set xv := x.1
            have hxv : (T.maxSubpat br v0).Covers T xv := hq_eq ▸ x.2
            rw [hq_eq, T.maxSubpat_idemp hbrv0 hxv]
          refine ⟨Finset.mem_union_right _ (mem_bridgeSubpats.mpr
            ⟨br, hbr, x.1, T.maxSubpat_subpat hbrv0 x.1 (hq_eq ▸ x.2), hmax_eq⟩),
            T.maxSubpat_subpat x.2⟩
      -- Hole-ancestor criterion in terms of `HoleEdge` and `Anc` inside `V[q]`
      have hhasHoleBelow : ∀ {q : Pattern n} (hq : q.IsValid T) (x : {z // q.Covers T z}),
          (∃ w, q = Pattern.context q.root w ∧ T.ProperAnc x.1 w) ↔
            ∃ u : {z // q.Covers T z}, ∃ d, q.HoleEdge T u.1 d ∧ T.Anc x.1 u.1 := by
        intro q hq x
        cases q with
        | subtree _ => simp [Pattern.holeEdge_subtree]
        | context r w =>
            constructor
            · rintro ⟨w', heq, hxw'⟩
              injection heq with _ hw'; subst hw'
              obtain ⟨⟨u, d⟩, ⟨hcov, hsu⟩, _⟩ := Pattern.exists_unique_holeEdge hq
              exact ⟨⟨u, hcov⟩, d, hsu, T.anc_parent_of_properAnc hxw' ⟨d, hsu⟩⟩
            · rintro ⟨u, d, hsu, hxu⟩
              exact ⟨w, rfl, T.properAnc_of_anc_of_properAnc hxu (Relation.TransGen.single ⟨d,
                hsu⟩)⟩
      -- Note: in `q ∈ bridgeSubpats`, `Pattern.context x.1 y.1` with `x, y ∈ V[q]` can NEVER equal
      -- `maxSubpat q x` because the hole of `maxSubpat q x` (if any) is the hole of `q`, which is
      -- NOT covered by `q`!
      have hno_ctx_inside : ∀ {q : Pattern n}, q ∈ T.bridgeSubpats m →
          ∀ x y : {z // q.Covers T z},
            ¬ (Pattern.context x.1 y.1 ∈ P.patterns ∧ (Pattern.context x.1 y.1).Subpat T q) := by
        intro q hq x y h
        obtain ⟨z, hz⟩ := (hbr_subpats hq).mp h
        cases q with
        | subtree _ => simp [maxSubpat] at hz
        | context r w =>
            simp only [maxSubpat] at hz
            split_ifs at hz with hzw
            injection hz with _ hyw
            exact y.2.2 (by rw [hyw]; exact T.anc_refl w)
      refine ⟨e, hisCtx, he_succ, he_lab, he_hole, ?_, ?_, ?_⟩
      · intro x
        rw [hbr_subpats ha_br, hbr_subpats hb_br]
        have hsub_iff : ∀ {q : Pattern n} (hq : q.IsValid T) (x : {z // q.Covers T z}),
            (∃ z : {u // q.Covers T u}, Pattern.subtree x.1 = T.maxSubpat q z.1) ↔
              ¬ ∃ u : {u // q.Covers T u}, ∃ d, q.HoleEdge T u.1 d ∧ T.Anc x.1 u.1 := by
          intro q hq x
          rw [← hhasHoleBelow hq x]
          cases q with
          | subtree r =>
              simp only [maxSubpat, Pattern.subtree.injEq, reduceCtorEq, false_and, exists_false,
                not_false_eq_true, iff_true]
              exact ⟨x, rfl⟩
          | context r w =>
              constructor
              · rintro ⟨z, hz⟩ ⟨w', heq, hxw'⟩
                injection heq with _ hw'; subst hw'
                simp only [maxSubpat] at hz
                split_ifs at hz with hzw
                injection hz with hxz
                exact hzw (by rw [← hxz]; exact hxw')
              · intro hno
                have hnpa : ¬ T.ProperAnc x.1 w := fun h => hno ⟨w, rfl, h⟩
                exact ⟨x, by simp [maxSubpat, hnpa]⟩
        rw [hsub_iff hpa x, hsub_iff hpb (e x)]
        refine not_congr ⟨fun ⟨u, d, hh, ha'⟩ => ⟨e u, d, (he_hole u d).mp hh, (he_anc x u).mp ha'⟩,
          fun ⟨u, d, hh, ha'⟩ => ⟨e.symm u, d, (he_hole (e.symm u) d).mpr (by simpa using hh),
            (he_anc x (e.symm u)).mpr (by simpa using ha')⟩⟩
      · intro x y
        simp only [hno_ctx_inside ha_br x y, hno_ctx_inside hb_br (e x) (e y)]
      · intro x
        have hctxh_iff : ∀ {q : Pattern n} (hq : q.IsValid T) (hqbr : q ∈ T.bridgeSubpats m)
            (x : {z // q.Covers T z}),
            (∃ w, q = Pattern.context q.root w ∧
                Pattern.context x.1 w ∈ P.patterns ∧ (Pattern.context x.1 w).Subpat T q) ↔
              ∃ u : {u // q.Covers T u}, ∃ d, q.HoleEdge T u.1 d ∧ T.Anc x.1 u.1 := by
          intro q hq hqbr x
          rw [← hhasHoleBelow hq x]
          constructor
          · rintro ⟨w, hqw, hmem, _⟩
            exact ⟨w, hqw, P.all_valid _ hmem⟩
          · rintro ⟨w, hqw, hpa⟩
            refine ⟨w, hqw, (hbr_subpats hqbr).mpr ⟨x, ?_⟩⟩
            set xv := x.1
            have hmax : T.maxSubpat q xv = Pattern.context xv w := by
              rw [hqw]; simp [maxSubpat, hpa]
            exact hmax.symm
        rw [hctxh_iff hpa ha_br x, hctxh_iff hpb hb_br (e x)]
        exact ⟨fun ⟨u, d, hh, ha'⟩ => ⟨e u, d, (he_hole u d).mp hh, (he_anc x u).mp ha'⟩,
          fun ⟨u, d, hh, ha'⟩ => ⟨e.symm u, d, (he_hole (e.symm u) d).mpr (by simpa using hh),
            (he_anc x (e.symm u)).mpr (by simpa using ha')⟩⟩
  have hcard := P.inequivCount_le_of_classifier classify hcls
  have hι : Fintype.card ι = (T.cpCritPatterns hFB m).card + (9 * 2 ^ Fintype.card A + 1) ^ m := by
    simp only [ι, Fintype.card_sum, Fintype.card_coe, Fintype.card_fun, Fintype.card_option,
      Fintype.card_fin, card_patCodeSym]
    ring_nf
  have hcp_card : (T.cpCritPatterns hFB m).card ≤ 3 + 6 * ((n - 1) / m) := by
    calc (T.cpCritPatterns hFB m).card
        ≤ ((T.critTree hFB m).cpHierDef (T.critTree_isFullBinary hFB m)).patterns.card :=
          Finset.card_image_le
      _ ≤ (T.inducedVerts (T.critLeaves m)).card :=
          (T.critTree hFB m).cpHierDef_patterns_card_le (T.critTree_isFullBinary hFB m)
      _ = (T.critAugVerts m).card := by rw [T.inducedVerts_critLeaves_eq hFB hm]
      _ ≤ 3 + 6 * ((n - 1) / m) := T.critAugVerts_card_le hFB hm
  change P.inequivCount ≤ (3 + 6 * ((n - 1) / m)) + (9 * 2 ^ Fintype.card A + 1) ^ m
  omega

/-! ### Explicit `m(n)` choice and `O(n / log n)` asymptotic bound -/

/-- Base constant `L_A = 9 · 2^|A| + 1` for the preorder tree-counting bound. -/
@[expose] def patCodeBase (A : Type*) [Fintype A] : ℕ :=
  9 * 2 ^ Fintype.card A + 1

/-- Bit-width constant `b_A = ⌊log₂ L_A⌋ + 1` satisfying `L_A < 2 ^ b_A`. -/
@[expose] def patCodeBits (A : Type*) [Fintype A] : ℕ :=
  Nat.log 2 (patCodeBase A) + 1

theorem patCodeBits_pos (A : Type*) [Fintype A] : 0 < patCodeBits A := by
  unfold patCodeBits; omega

/-- FOM-definable threshold `m(n) = max 2 (⌊log₂ (n - 1)⌋ / (2 · b_A))`. -/
@[expose] def critParam (A : Type*) [Fintype A] (n : ℕ) : ℕ :=
  max 2 (Nat.log 2 (n - 1) / (2 * patCodeBits A))

theorem critParam_eq (A : Type*) [Fintype A] (n : ℕ) :
    critParam A n = max 2 (Nat.log 2 (n - 1) / (2 * patCodeBits A)) := by rfl

theorem critParam_pos (A : Type*) [Fintype A] (n : ℕ) : 0 < critParam A n := by
  unfold critParam; omega

theorem critParam_le_log_add_two (A : Type*) [Fintype A] (n : ℕ) :
    critParam A n ≤ Nat.log 2 n + 2 := by
  unfold critParam
  have h1 : Nat.log 2 (n - 1) / (2 * patCodeBits A) ≤ Nat.log 2 (n - 1) := Nat.div_le_self _ _
  have h2 : Nat.log 2 (n - 1) ≤ Nat.log 2 n := Nat.log_mono_right (Nat.sub_le n 1)
  omega

theorem patCodeBase_lt_two_pow_bits (A : Type*) [Fintype A] :
    patCodeBase A < 2 ^ patCodeBits A :=
  Nat.lt_pow_succ_log_self (by decide) _

/-- Elementary inequality `k ≤ 2 ^ (k / 2 + 1)` for all `k : ℕ`. -/
private theorem le_two_pow_half_succ (k : ℕ) : k ≤ 2 ^ (k / 2 + 1) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> decide
      · have h1 := ih (k - 2) (by omega)
        have hdiv : (k - 2) / 2 + 1 + 1 = k / 2 + 1 := by omega
        rw [← hdiv, pow_succ]
        omega

/-- Elementary inequality `√n · max 1 (⌊log₂ n⌋) ≤ 4 · n` for all `n ≥ 1`. -/
private theorem sqrt_mul_log_le (n : ℕ) (hn : 1 ≤ n) :
    Nat.sqrt n * max 1 (Nat.log 2 n) ≤ 4 * n := by
  by_cases hn1 : n = 1
  · subst hn1; decide
  · have hlog_pos : 1 ≤ Nat.log 2 n := Nat.log_pos (by decide) (by omega)
    have hmax : max 1 (Nat.log 2 n) = Nat.log 2 n := max_eq_right hlog_pos
    rw [hmax]
    set k := Nat.log 2 n
    have h2k : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hhalf_sq : 2 ^ (k / 2) * 2 ^ (k / 2) ≤ n := by
      have : 2 ^ (k / 2) * 2 ^ (k / 2) = 2 ^ (k / 2 + k / 2) := (pow_add 2 _ _).symm
      rw [this]
      exact le_trans (Nat.pow_le_pow_right (by decide) (by omega : k / 2 + k / 2 ≤ k)) h2k
    have h2_le_sqrt : 2 ^ (k / 2) ≤ Nat.sqrt n := Nat.le_sqrt.mpr hhalf_sq
    have hk_le : k ≤ 2 * Nat.sqrt n := by
      have h := le_two_pow_half_succ k
      rw [pow_succ, mul_comm] at h
      omega
    have hsq_le : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    calc Nat.sqrt n * k
        ≤ Nat.sqrt n * (2 * Nat.sqrt n) := Nat.mul_le_mul_left _ hk_le
      _ = 2 * (Nat.sqrt n * Nat.sqrt n) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 hsq_le
      _ ≤ 4 * n := by omega

/-- Asymptotic bound for Proposition 4.4: with `m = critParam A n`, `smallHierDef` has depth
`≤ 3 · ⌊log₂ n⌋ + 4`, width `≤ 15`, and at most `C_A · (n / max 1 ⌊log₂ n⌋)` inequivalent
patterns, for an explicit constant `C_A` depending only on `|A|`. -/
theorem smallHierDef_bounds [Fintype A] (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary) :
    let P := T.smallHierDef hFB (critParam_pos A n)
    P.depth ≤ 3 * Nat.log 2 n + 4 ∧
    P.width ≤ 15 ∧
    P.inequivCount ≤ (36 * patCodeBits A + 16) * (n / max 1 (Nat.log 2 n)) := by
  let m := critParam A n
  let P := T.smallHierDef hFB (critParam_pos A n)
  have hd : P.depth ≤ 3 * Nat.log 2 n + 4 := by
    have h1 := T.smallHierDef_depth_le hFB (critParam_pos A n)
    have h2 := critParam_le_log_add_two A n
    change (T.smallHierDef hFB (critParam_pos A n)).depth ≤ 3 * Nat.log 2 n + 4
    omega
  have hw : P.width ≤ 15 := T.smallHierDef_width_le hFB (critParam_pos A n)
  refine ⟨hd, hw, ?_⟩
  have hn_pos : 1 ≤ n := T.size_pos
  have hlog_le_n : max 1 (Nat.log 2 n) ≤ n := by
    have : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
    omega
  have hq_pos : 1 ≤ n / max 1 (Nat.log 2 n) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hlog_le_n)
  have hlog_step : ∀ (_hn1 : n ≠ 1), Nat.log 2 n ≤ Nat.log 2 (n - 1) + 1 := by
    intro hn1
    have hlt : n - 1 < 2 ^ (Nat.log 2 (n - 1) + 1) := Nat.lt_pow_succ_log_self (by decide) _
    by_cases heq : n = 2 ^ (Nat.log 2 (n - 1) + 1)
    · have h1 : Nat.log 2 n = Nat.log 2 (n - 1) + 1 := by
        conv_lhs => rw [heq]
        exact Nat.log_pow (by decide) _
      omega
    · exact le_trans (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) (by omega)))
        (Nat.le_succ _)
  by_cases hsmall : Nat.log 2 (n - 1) < 4 * patCodeBits A
  · -- Small-`n` regime: `max 1 (log₂ n) ≤ 4 * patCodeBits A`, and `P.inequivCount ≤ 2 * n`.
    have hlogn : max 1 (Nat.log 2 n) ≤ 4 * patCodeBits A := by
      have hbits_pos : 1 ≤ patCodeBits A := by unfold patCodeBits; omega
      by_cases hn1 : n = 1
      · subst hn1; simp; omega
      · have hle := hlog_step hn1; omega
    have hP_le : P.inequivCount ≤ 2 * n := by
      have h1 := P.inequivCount_le_card
      have hcp_le : (T.cpCritPatterns hFB m).card ≤ n := by
        calc (T.cpCritPatterns hFB m).card
            ≤ ((T.critTree hFB m).cpHierDef (T.critTree_isFullBinary hFB m)).patterns.card :=
              Finset.card_image_le
          _ ≤ (T.inducedVerts (T.critLeaves m)).card :=
              (T.critTree hFB m).cpHierDef_patterns_card_le (T.critTree_isFullBinary hFB m)
          _ ≤ n := by
              simpa [Fintype.card_fin] using Finset.card_le_univ (T.inducedVerts (T.critLeaves m))
      have hbr_le : (T.bridgeSubpats m).card ≤ n := by
        -- Each `q ∈ bridgeSubpats m` is uniquely determined by its root `q.root : Fin n`
        have hinj : Set.InjOn Pattern.root (T.bridgeSubpats m : Set (Pattern n)) := by
          intro q₁ hq1 q₂ hq2 heq
          obtain ⟨b₁, hb1, v₁, hbv1, rfl⟩ := mem_bridgeSubpats.mp hq1
          obtain ⟨b₂, hb2, v₂, hbv2, rfl⟩ := mem_bridgeSubpats.mp hq2
          have hr1 : (T.maxSubpat b₁ v₁).root = v₁ := by
            cases b₁ with
            | subtree _ => rfl
            | context _ w => simp only [maxSubpat]; split_ifs <;> rfl
          have hr2 : (T.maxSubpat b₂ v₂).root = v₂ := by
            cases b₂ with
            | subtree _ => rfl
            | context _ w => simp only [maxSubpat]; split_ifs <;> rfl
          rw [hr1, hr2] at heq; subst heq
          obtain ⟨u₁, d₁, w₁, c₁, hic1, huc1, _, rfl⟩ := hb1
          obtain ⟨u₂, d₂, w₂, c₂, hic2, huc2, _, rfl⟩ := hb2
          have her1 := (T.bridgePattern_covers_iff huc1 v₁).mp hbv1
          have her2 := (T.bridgePattern_covers_iff huc2 v₁).mp hbv2
          rcases T.inducedBinaryTree_partition hFB (T.critLeaves_sub_leaves m)
            (T.root_mem_inducedVerts_critLeaves hFB (critParam_pos A n)) v₁ with
            ⟨_, hno⟩ | ⟨_, ⟨_, _, huniq⟩⟩
          · exact False.elim (hno u₁ d₁ w₁ hic1 her1)
          · have h := (huniq (u₁, d₁, w₁) ⟨hic1, her1⟩).trans
              (huniq (u₂, d₂, w₂) ⟨hic2, her2⟩).symm
            have hu : u₁ = u₂ := congrArg Prod.fst h
            have hd : d₁ = d₂ := congrArg (fun t => t.2.1) h
            have hw : w₁ = w₂ := congrArg (fun t => t.2.2) h
            subst hu; subst hd; subst hw
            rw [Option.some.inj (huc1.symm.trans huc2)]
        calc (T.bridgeSubpats m).card
            ≤ (Finset.univ : Finset (Fin n)).card :=
              Finset.card_le_card_of_injOn Pattern.root (fun _ _ => Finset.mem_univ _) hinj
          _ = n := by simp
      have hunion : P.patterns.card ≤ (T.cpCritPatterns hFB m).card + (T.bridgeSubpats m).card :=
        Finset.card_union_le _ _
      omega
    have hdiv_bound : n ≤ max 1 (Nat.log 2 n) * (n / max 1 (Nat.log 2 n) + 1) := by
      have hmod := Nat.div_add_mod n (max 1 (Nat.log 2 n))
      have hlt := Nat.mod_lt n (by omega : 0 < max 1 (Nat.log 2 n))
      rw [Nat.mul_add, mul_one]; omega
    have h2n : 2 * n ≤ 16 * patCodeBits A * (n / max 1 (Nat.log 2 n)) := by
      have h1 : n ≤ (4 * patCodeBits A) * (n / max 1 (Nat.log 2 n) + 1) :=
        hdiv_bound.trans (Nat.mul_le_mul_right _ hlogn)
      have h2 : n / max 1 (Nat.log 2 n) + 1 ≤ 2 * (n / max 1 (Nat.log 2 n)) := by omega
      nlinarith
    have hbits_pos : 1 ≤ patCodeBits A := by unfold patCodeBits; omega
    have h3 : 16 * patCodeBits A * (n / max 1 (Nat.log 2 n)) ≤
        (36 * patCodeBits A + 16) * (n / max 1 (Nat.log 2 n)) :=
      Nat.mul_le_mul_right _ (by omega)
    change P.inequivCount ≤ (36 * patCodeBits A + 16) * (n / max 1 (Nat.log 2 n))
    omega
  · -- Asymptotic regime: `Nat.log 2 (n - 1) ≥ 4 * patCodeBits A`, so `m = log₂(n-1) / (2 b_A) ≥ 2`
    push Not at hsmall
    have hbits_pos : 1 ≤ patCodeBits A := by unfold patCodeBits; omega
    have hm_ge2 : 2 ≤ Nat.log 2 (n - 1) / (2 * patCodeBits A) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hm_eq : m = Nat.log 2 (n - 1) / (2 * patCodeBits A) := max_eq_right hm_ge2
    have hmain := T.smallHierDef_inequivCount_le hFB (critParam_pos A n)
    have hterm1 : (n - 1) / m ≤ 6 * patCodeBits A * (n / max 1 (Nat.log 2 n)) := by
      have h1 : (n - 1) / m ≤ n / m := Nat.div_le_div_right (Nat.sub_le n 1)
      have h2 : n / m * m ≤ n := Nat.div_mul_le_self n m
      have h3 : n ≤ max 1 (Nat.log 2 n) * (n / max 1 (Nat.log 2 n) + 1) := by
        have hmod := Nat.div_add_mod n (max 1 (Nat.log 2 n))
        have hlt := Nat.mod_lt n (by omega : 0 < max 1 (Nat.log 2 n))
        rw [Nat.mul_add, mul_one]; omega
      have hm_pos : 0 < m := critParam_pos A n
      have h6 : n / max 1 (Nat.log 2 n) + 1 ≤ 2 * (n / max 1 (Nat.log 2 n)) := by omega
      have hlogn_tight : max 1 (Nat.log 2 n) ≤ 3 * patCodeBits A * m := by
        have hkn_le : Nat.log 2 (n - 1) < (2 * patCodeBits A) * (m + 1) := by
          rw [hm_eq]
          have := Nat.lt_mul_div_succ (Nat.log 2 (n - 1)) (by omega : 0 < 2 * patCodeBits A)
          simpa [mul_comm] using this
        have hn_gt1 : 1 < n := by
          by_contra h; push Not at h
          have : n - 1 = 0 := by omega
          rw [this] at hsmall; simp at hsmall; omega
        have hle := hlog_step (by omega)
        have hm2 : 2 ≤ m := by omega
        rcases max_cases 1 (Nat.log 2 n) with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> rw [hmax] <;> nlinarith
      have h4' : n / m * m ≤ (3 * patCodeBits A * (n / max 1 (Nat.log 2 n) + 1)) * m := by
        calc n / m * m ≤ n := h2
          _ ≤ max 1 (Nat.log 2 n) * (n / max 1 (Nat.log 2 n) + 1) := h3
          _ ≤ (3 * patCodeBits A * m) * (n / max 1 (Nat.log 2 n) + 1) :=
              Nat.mul_le_mul_right _ hlogn_tight
          _ = (3 * patCodeBits A * (n / max 1 (Nat.log 2 n) + 1)) * m := by ring
      have h5' := Nat.le_of_mul_le_mul_right h4' hm_pos
      nlinarith
    -- Bound 2: `(9 * 2^|A| + 1)^m ≤ Nat.sqrt n ≤ 8 * (n / max 1 (Nat.log 2 n))`
    have hpow_le_sqrt : (9 * 2 ^ Fintype.card A + 1) ^ m ≤ Nat.sqrt n := by
      have hbase : 9 * 2 ^ Fintype.card A + 1 ≤ 2 ^ patCodeBits A :=
        le_of_lt (patCodeBase_lt_two_pow_bits A)
      have h1 : (9 * 2 ^ Fintype.card A + 1) ^ m ≤ 2 ^ (patCodeBits A * m) := by
        calc (9 * 2 ^ Fintype.card A + 1) ^ m
            ≤ (2 ^ patCodeBits A) ^ m := Nat.pow_le_pow_left hbase m
          _ = 2 ^ (patCodeBits A * m) := (pow_mul 2 _ _).symm
      have h2m : 2 * patCodeBits A * m ≤ Nat.log 2 (n - 1) := by
        rw [hm_eq, mul_comm]; exact Nat.div_mul_le_self _ _
      have hsq : (2 ^ (patCodeBits A * m)) * (2 ^ (patCodeBits A * m)) ≤ n := by
        rw [← pow_add]
        have heq : patCodeBits A * m + patCodeBits A * m = 2 * patCodeBits A * m := by ring
        rw [heq]
        have hn1_pos : n - 1 ≠ 0 := by
          intro h; rw [h] at hsmall; simp at hsmall; omega
        exact (Nat.pow_le_pow_right (by decide) h2m).trans
          ((Nat.pow_log_le_self 2 hn1_pos).trans (Nat.sub_le n 1))
      exact h1.trans (Nat.le_sqrt.mpr hsq)
    have hsqrt_le : Nat.sqrt n ≤ 8 * (n / max 1 (Nat.log 2 n)) := by
      have h := sqrt_mul_log_le n hn_pos
      have hdiv : Nat.sqrt n ≤ 4 * n / max 1 (Nat.log 2 n) :=
        (Nat.le_div_iff_mul_le (by omega)).mpr h
      have h4n : 4 * n / max 1 (Nat.log 2 n) ≤ 4 * (n / max 1 (Nat.log 2 n)) + 4 := by
        have hmod := Nat.div_add_mod n (max 1 (Nat.log 2 n))
        have hlt := Nat.mod_lt n (by omega : 0 < max 1 (Nat.log 2 n))
        have h4 : 4 * n < max 1 (Nat.log 2 n) * (4 * (n / max 1 (Nat.log 2 n)) + 4) := by
          nlinarith
        exact le_of_lt ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [mul_comm] using h4))
      omega
    have hfinal : (3 + 6 * ((n - 1) / m)) + (9 * 2 ^ Fintype.card A + 1) ^ m ≤
        (36 * patCodeBits A + 16) * (n / max 1 (Nat.log 2 n)) := by
      nlinarith
    exact hmain.trans hfinal

end KOrderedTree

end Papers.arxiv_1704_08705
