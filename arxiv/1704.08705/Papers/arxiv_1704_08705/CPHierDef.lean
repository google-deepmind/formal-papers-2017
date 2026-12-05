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

public import Papers.arxiv_1704_08705.TreeContraction
import Mathlib.Tactic.Linarith

/-!
# Contraction-Pattern Hierarchical Definition `CP(T)` (Proposition 4.3 Bounds)

Defines the contraction-pattern hierarchical definition `cpHierDef` (`CP(T)`) of a full binary
tree `T` and proves its logarithmic depth bound (`cpHierDef_depth_le`) and constant width bound
`≤ 5` (`cpHierDef_width_le`) from Section 4.1 of `arXiv:1704.08705`.
-/

public section

namespace Papers.arxiv_1704_08705

namespace KOrderedTree

variable {n : ℕ} {A : Type*}

/-- The contraction-pattern hierarchical definition `CP(T)` of a full binary tree `T`
(Section 4.1). -/
noncomputable def cpHierDef (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary) :
    HierarchicalDef T where
  patterns := insert (.subtree T.root) (T.cpPatternsUpTo T.contractRounds)
  all_valid := fun p hp => by
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · trivial
    · exact (T.cpPatternsUpTo_invariant hFB T.contractRounds).1 p hp'
  root_mem := Finset.mem_insert_self _ _
  well_nested := fun p hp q hq => by
    rcases Finset.mem_insert.mp hp with rfl | hp' <;>
      rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact Or.inr (Or.inl (Pattern.subpat_refl T _))
    · exact Or.inr (Or.inr (Pattern.subpat_subtree_root T q))
    · exact Or.inr (Or.inl (Pattern.subpat_subtree_root T p))
    · exact (T.cpPatternsUpTo_invariant hFB T.contractRounds).2.1 p hp' q hq'

theorem cpHierDef_patterns (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary) :
    (T.cpHierDef hFB).patterns = insert (.subtree T.root) (T.cpPatternsUpTo T.contractRounds) := by
  rfl

/-- Helper: the first round `i < contractRounds T` in which `p` was created as a contraction
pattern, or `contractRounds T` for the root pattern. -/
private noncomputable def cpRoundOf (T : KOrderedTree 2 A n) (p : Pattern n) : ℕ := by
  classical
  exact if h : ∃ i < T.contractRounds, T.IsContractionPatternAt i p then Nat.find h
    else T.contractRounds

private theorem cpRoundOf_lt_of_directSubpat (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary)
    {q p : Pattern n} (hdir : (T.cpHierDef hFB).DirectSubpat q p) :
    T.cpRoundOf q < T.cpRoundOf p := by
  classical
  let P := T.cpHierDef hFB
  have hqP := hdir.1; have hpP := hdir.2.1; have hqp := hdir.2.2.1
  have hq_nr : q ≠ .subtree T.root := fun h => hqp.2 (Pattern.subpat_antisymm
    (P.all_valid q hqP) (P.all_valid p hpP) hqp.1 (h ▸ Pattern.subpat_subtree_root T p))
  have hq_ex : ∃ i < T.contractRounds, T.IsContractionPatternAt i q :=
    (T.mem_cpPatternsUpTo _ _).mp ((Finset.mem_insert.mp hqP).resolve_left hq_nr)
  by_cases hp_rt : p = .subtree T.root
  · subst hp_rt
    have hp_not : ¬ ∃ i < T.contractRounds, T.IsContractionPatternAt i (.subtree T.root) := by
      rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
    simp only [cpRoundOf, hq_ex, ↓reduceDIte, hp_not]
    exact (Nat.find_spec hq_ex).1
  · have hp_ex : ∃ i < T.contractRounds, T.IsContractionPatternAt i p :=
      (T.mem_cpPatternsUpTo _ _).mp ((Finset.mem_insert.mp hpP).resolve_left hp_rt)
    simp only [cpRoundOf, hq_ex, hp_ex, ↓reduceDIte]
    set iq := Nat.find hq_ex; set ip := Nat.find hp_ex
    have hiq := Nat.find_spec hq_ex; have hip := Nat.find_spec hp_ex
    by_contra hle
    have hge : ip ≤ iq := by omega
    rcases lt_or_eq_of_le hge with hlt | heq
    · have hp_in : p ∈ T.cpPatternsUpTo iq := (T.mem_cpPatternsUpTo _ _).mpr ⟨ip, hlt, hip.2⟩
      obtain ⟨a, d_a, b, hab, hpa⟩ := (T.cpPatternsUpTo_invariant hFB iq).2.2.1 p hp_in
      obtain ⟨w, v, u, d_u, w', u', _, huv, hvw, hvw', huu', hq_eq⟩ := hiq.2
      have hv_cov : q.Covers T v := by
        rw [hq_eq]
        obtain ⟨_, _, u'2, huu2, hu'v, _⟩ := huv
        obtain ⟨_, _, v1, hvv1, hv1w', _⟩ := hvw'
        have : u'2 = u' := Option.some.inj (huu2.symm.trans huu')
        exact ⟨this ▸ hu'v, fun hw'v =>
          T.acyclic v (T.properAnc_of_properAnc_of_anc
            (T.properAnc_of_edge_anc ⟨otherDir _, hvv1⟩ hv1w') hw'v)⟩
      have hax := hpa v (hqp.1 v hv_cov)
      have hr_iq := T.root_mem_inducedVerts_of_extrema hFB (T.contractLeaves_extrema iq)
      rcases T.inducedBinaryTree_partition hFB (T.contractLeaves_sub_leaves iq) hr_iq.2 v with
        ⟨_, hno⟩ | ⟨hv_nV, _⟩
      · exact hno a d_a b hab hax
      · exact hv_nV huv.2.1
    · have hr1 := T.root_mem_inducedVerts_of_extrema hFB (T.contractLeaves_extrema (iq + 1))
      obtain ⟨hW_sub, hW_int, hW_dir, hW_nonadj, hL_succ⟩ := T.contractStep_hyps hFB iq
      have hstep := T.parallelPruneStep hFB (T.contractLeaves_sub_leaves iq)
        (T.contractLeaves_extrema iq) (if iq % 2 = 0 then 0 else 1) hW_sub hW_int hW_dir hW_nonadj
      rw [← hL_succ] at hstep
      have hcov_r1 : ∀ pat, T.IsContractionPatternAt iq pat →
          ∃ u d_u w', T.InducedChild (T.contractLeaves (iq + 1)) u d_u w' ∧
            ∀ x, pat.Covers T x ↔ T.EdgeRegion u d_u w' x := by
        rintro pat ⟨w, v, u, d_u, w', u', hpw, huv, hvw, hvw', huu', rfl⟩
        have hwW : w ∈ Finset.univ.filter (T.PrunedAt iq) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpw⟩
        obtain ⟨v₂, u₂, du₂, w₂', u₂', huv2, hvw2, hvw'2, huu2, hnew2, _, hce2, _⟩ :=
          hstep.2.1 w hwW
        have hr_iq := T.root_mem_inducedVerts_of_extrema hFB (T.contractLeaves_extrema iq)
        have hv_eq : v₂ = v := by
          obtain ⟨_, _, hu⟩ := T.exists_unique_inducedParent hFB (T.contractLeaves_sub_leaves iq)
            hr_iq.1 hr_iq.2 hvw.2.1 (ne_root_of_inducedChild hvw)
          exact congrArg Prod.fst ((hu (v₂, _) hvw2).trans (hu (v, _) hvw).symm)
        have hu_eq : u₂ = u ∧ du₂ = d_u := by
          have hvne := T.inducedParent_ne_root_of_internal (T.contractLeaves_extrema iq)
            (hW_int w hwW) hvw
          obtain ⟨_, _, hu⟩ := T.exists_unique_inducedParent hFB (T.contractLeaves_sub_leaves iq)
            hr_iq.1 hr_iq.2 huv.2.1 hvne
          have h := (hu (u₂, du₂) (hv_eq ▸ huv2)).trans (hu (u, d_u) huv).symm
          exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        have hw'_eq : w₂' = w' := T.inducedChild_unique (hv_eq ▸ hvw'2) hvw'
        have hu'_eq : u₂' = u' := Option.some.inj ((hu_eq.1 ▸ hu_eq.2 ▸ huu2).symm.trans huu')
        rcases hv_eq with rfl; rcases hu_eq with ⟨rfl, rfl⟩; rcases hw'_eq with rfl
        rcases hu'_eq with rfl
        exact ⟨u₂, du₂, w₂', hnew2, hce2⟩
      obtain ⟨u₁, d₁, w₁', h1, hc1⟩ := hcov_r1 q hiq.2
      obtain ⟨u₂, d₂, w₂', h2, hc2⟩ := hcov_r1 p (heq ▸ hip.2)
      have hqr := Pattern.covers_root (P.all_valid q hqP)
      have hpr := hqp.1 q.root hqr
      rcases T.inducedBinaryTree_partition hFB (T.contractLeaves_sub_leaves (iq + 1)) hr1.2
          q.root with ⟨_, hno⟩ | ⟨_, ⟨_, _, huniq⟩⟩
      · exact hno u₁ d₁ w₁' h1 ((hc1 q.root).mp hqr)
      · have h := (huniq (u₁, d₁, w₁') ⟨h1, (hc1 q.root).mp hqr⟩).trans
          (huniq (u₂, d₂, w₂') ⟨h2, (hc2 q.root).mp hpr⟩).symm
        have hu : u₁ = u₂ := congrArg Prod.fst h
        have hd : d₁ = d₂ := congrArg (fun z => z.2.1) h
        have hw : w₁' = w₂' := congrArg (fun z => z.2.2) h
        subst hu; subst hd; subst hw
        exact hqp.2 (Pattern.covers_ext (P.all_valid q hqP) (P.all_valid p hpP) fun x =>
          (hc1 x).trans (hc2 x).symm)

/-- **Depth bound of Proposition 4.3**: `depth (CP(T)) ≤ contractRounds T ≤ 2 (⌊log₂ n⌋ + 1)`. -/
theorem cpHierDef_depth_le (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary) :
    (T.cpHierDef hFB).depth ≤ 2 * (Nat.log 2 n + 1) := by
  classical
  let P := T.cpHierDef hFB
  have h1 := P.patDepth_le_of_rank T.cpRoundOf (fun _ _ h => T.cpRoundOf_lt_of_directSubpat hFB h)
    (.subtree T.root) P.root_mem
  have hnot_rt : ¬ ∃ i < T.contractRounds, T.IsContractionPatternAt i (.subtree T.root) := by
    rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
  have h2 : T.cpRoundOf (.subtree T.root) = T.contractRounds := by simp [cpRoundOf, hnot_rt]
  rw [h2] at h1
  rw [HierarchicalDef.depth_eq_patDepth_root]
  exact h1.trans T.contractRounds_le

/-- **Width bound of Proposition 4.3**: `width (CP(T)) ≤ 5`. -/
theorem cpHierDef_width_le (T : KOrderedTree 2 A n) (hFB : T.IsFullBinary) :
    (T.cpHierDef hFB).width ≤ 5 := by
  classical
  let P := T.cpHierDef hFB
  rw [HierarchicalDef.width_le_iff]
  intro p hp
  have hbound_of_decomp : ∀ (r : ℕ) (hr : r ≤ T.contractRounds)
      (B : Finset (Fin n)) (E : Finset (Fin n × Fin 2 × Fin n)),
      (∃ b ∈ B, p.Covers T b) →
      (∀ e ∈ E, T.InducedChild (T.contractLeaves r) e.1 e.2.1 e.2.2) →
      (∀ x, p.Covers T x → x ∈ B ∨ ∃ e ∈ E, T.EdgeRegion e.1 e.2.1 e.2.2 x) →
      (∀ e ∈ E, ∀ x, T.EdgeRegion e.1 e.2.1 e.2.2 x → p.Covers T x ∧ x ∉ B) →
      (∀ q, P.DirectSubpat q p → ∃ e ∈ E, ∀ x, q.Covers T x → T.EdgeRegion e.1 e.2.1 e.2.2 x) →
      P.branchingSize p ≤ B.card + E.card := by
    intro r hr B E ⟨b0, hb0B, hb0_cov⟩ hE_edge hcov_union hE_in hdir_in
    have hmax_mem : ∀ e ∈ E, ∀ u', T.succ e.1 e.2.1 = some u' → u' ≠ e.2.2 →
        Pattern.context u' e.2.2 ∈ P.patterns ∧
          (Pattern.context u' e.2.2).StrictSubpat T p := by
      intro e he u' hu' hne
      have hm_r := (T.cpPatternsUpTo_invariant hFB r).2.2.2 e.1 e.2.1 e.2.2 u'
        (hE_edge e he) hu' hne
      have hm_P : Pattern.context u' e.2.2 ∈ P.patterns := by
        apply Finset.mem_insert_of_mem
        rw [T.mem_cpPatternsUpTo] at hm_r ⊢
        obtain ⟨i, hi, hip⟩ := hm_r
        exact ⟨i, lt_of_lt_of_le hi hr, hip⟩
      have hsub : (Pattern.context u' e.2.2).Subpat T p := fun x hx =>
        (hE_in e he x ⟨u', hu', hx.1, hx.2⟩).1
      have hne_p : Pattern.context u' e.2.2 ≠ p := by
        rintro rfl
        exact (hE_in e he b0 ⟨u', hu', hb0_cov.1, hb0_cov.2⟩).2 hb0B
      exact ⟨hm_P, hsub, hne_p⟩
    have hbd_sub : P.boundary p ⊆ B := by
      intro x hx
      obtain ⟨hpx, hnodir⟩ := P.mem_boundary.mp hx
      rcases hcov_union x hpx with hxB | ⟨e, heE, c, huc, hcx, hnotex⟩
      · exact hxB
      · have hne : c ≠ e.2.2 := fun h => hnotex (h ▸ hcx)
        obtain ⟨hmP, hm_lt⟩ := hmax_mem e heE c huc hne
        obtain ⟨q, hqp, hmq⟩ := P.exists_directSubpat_of_strictSubpat hmP hp hm_lt
        exact False.elim (hnodir q hqp (hmq x ⟨hcx, hnotex⟩))
    have hdir_le : (P.directSubpats p).card ≤ E.card := by
      have hex : ∀ q ∈ P.directSubpats p, ∃ e ∈ E,
          ∀ x, q.Covers T x → T.EdgeRegion e.1 e.2.1 e.2.2 x := fun q hq =>
        hdir_in q (P.mem_directSubpats.mp hq)
      choose f hfE hfcov using hex
      refine Finset.card_le_card_of_injOn (fun q => if hq : q ∈ P.directSubpats p then f q hq else
          (T.root, 0, T.root)) (fun q hq => by
            have hq' : q ∈ P.directSubpats p := hq
            simp [hq', hfE q hq']) ?_
      intro q₁ hq1 q₂ hq2 hfeq
      have h1 : q₁ ∈ P.directSubpats p := hq1
      have h2 : q₂ ∈ P.directSubpats p := hq2
      simp only [h1, h2, ↓reduceDIte] at hfeq
      set e := f q₁ h1
      have hdir1 := P.mem_directSubpats.mp h1
      have hdir2 := P.mem_directSubpats.mp h2
      have hcov1 : ∀ x, q₁.Covers T x → T.EdgeRegion e.1 e.2.1 e.2.2 x := hfcov q₁ h1
      have hcov2 : ∀ x, q₂.Covers T x → T.EdgeRegion e.1 e.2.1 e.2.2 x := hfeq ▸ hfcov q₂ h2
      obtain ⟨u', hu', hu'r, hnoter⟩ := hcov1 q₁.root (Pattern.covers_root (P.all_valid q₁ hdir1.1))
      have hne : u' ≠ e.2.2 := fun h => hnoter (h ▸ hu'r)
      obtain ⟨hmP, hm_lt⟩ := hmax_mem e (hfE q₁ h1) u' hu' hne
      have hq1_le : q₁.Subpat T (Pattern.context u' e.2.2) := fun x hx => by
        obtain ⟨c, huc, hcx, hnot⟩ := hcov1 x hx
        exact ⟨Option.some.inj (huc.symm.trans hu') ▸ hcx, hnot⟩
      have hq2_le : q₂.Subpat T (Pattern.context u' e.2.2) := fun x hx => by
        obtain ⟨c, huc, hcx, hnot⟩ := hcov2 x hx
        exact ⟨Option.some.inj (huc.symm.trans hu') ▸ hcx, hnot⟩
      have hq1_eq : q₁ = Pattern.context u' e.2.2 := by
        by_contra hne1; exact hdir1.2.2.2 _ hmP ⟨hq1_le, hne1⟩ hm_lt
      have hq2_eq : q₂ = Pattern.context u' e.2.2 := by
        by_contra hne2; exact hdir2.2.2.2 _ hmP ⟨hq2_le, hne2⟩ hm_lt
      exact hq1_eq.trans hq2_eq.symm
    rw [P.branchingSize_eq]
    exact Nat.add_le_add (Finset.card_le_card hbd_sub) hdir_le
  -- Split into `p = Pattern.subtree T.root` vs contraction pattern at round `r < contractRounds T`
  rcases Finset.mem_insert.mp hp with rfl | hp'
  · -- Root pattern: inspect `T_m` at `m = T.contractRounds`
    let m := T.contractRounds
    have hm_noint : ∀ l ∈ T.contractLeaves m, ¬ T.IsInternalLeaf l := by
      intro l hl hint
      rw [show m = T.contractRounds from rfl, T.contractRounds_eq] at hl
      split_ifs at hl with hle
      · have := hint.2.1; have := hint.2.2; omega
      · have hmod : (2 * (Nat.log 2 (T.leaves.card - 2) + 1)) % 2 = 0 := by omega
        have hdiv : (2 * (Nat.log 2 (T.leaves.card - 2) + 1)) / 2 =
            Nat.log 2 (T.leaves.card - 2) + 1 := by omega
        rw [T.mem_contractLeaves] at hl
        simp only [hmod, ↓reduceIte, hdiv, T.mem_contractLeavesEven] at hl
        rcases hl.2 with hni | hdvd
        · exact hni hint
        · have hle_rk : T.leafRank l ≤ T.leaves.card - 2 := by have := hint.2.2; omega
          have hlt_pow : T.leaves.card - 2 < 2 ^ (Nat.log 2 (T.leaves.card - 2) + 1) :=
            Nat.lt_pow_succ_log_self (by decide) _
          have hle_div := Nat.le_of_dvd hint.2.1 hdvd
          omega
    have hr_m := T.root_mem_inducedVerts_of_extrema hFB (T.contractLeaves_extrema m)
    by_cases hrl : T.IsLeaf T.root
    · have h1 := hbound_of_decomp m le_rfl {T.root} ∅
        ⟨T.root, Finset.mem_singleton_self _, T.anc_refl T.root⟩
        (fun e he => by simp at he)
        (fun x _ => Or.inl (Finset.mem_singleton.mpr (T.eq_of_leaf_anc hrl (T.root_anc x))))
        (fun e he => by simp at he)
        (fun q hq => by
          exfalso
          have hsz := Pattern.strictSubpat_card_lt (P.all_valid q hq.1) (P.all_valid _ hp) hq.2.2.1
          have hpos := Pattern.size_pos (P.all_valid q hq.1)
          have hrt_sz : (Pattern.subtree T.root).size T = 1 := by
            have : (Pattern.subtree T.root).coveredSet T = {T.root} := by
              ext x
              simp only [Pattern.mem_coveredSet, Pattern.covers_subtree, Finset.mem_singleton]
              exact ⟨fun h => T.eq_of_leaf_anc hrl h, fun h => h ▸ T.anc_refl T.root⟩
            rw [Pattern.size_eq_card, this, Finset.card_singleton]
          omega)
      change P.branchingSize _ ≤ 5
      simpa using h1.trans (by decide : 1 + 0 ≤ 5)
    · have hr_nL : T.root ∉ T.contractLeaves m := fun h => hrl (T.contractLeaves_sub_leaves m _ h)
      obtain ⟨l₀, hl0⟩ := T.exists_inducedChild_of_mem_sdiff hFB hr_m.2 hr_nL 0
      obtain ⟨l₁, hl1⟩ := T.exists_inducedChild_of_mem_sdiff hFB hr_m.2 hr_nL 1
      -- Show `l₀, l₁ ∈ T.contractLeaves m` and `T.inducedVerts (T.contractLeaves m) = {T.root, l₀,
      -- l₁}`
      have hcard_Lm : (T.contractLeaves m).card ≤ 2 := by
        have hsub : T.contractLeaves m ⊆
            T.leaves.filter (fun l => T.leafRank l = 0 ∨ T.leafRank l + 1 = T.leaves.card) := by
          intro l hl
          have hll := (T.mem_leaves_iff l).mpr (T.contractLeaves_sub_leaves m l hl)
          have hni := hm_noint l hl
          refine Finset.mem_filter.mpr ⟨hll, ?_⟩
          have := T.leafRank_lt_card hll
          by_contra h
          push Not at h
          exact hni ⟨(T.mem_leaves_iff l).mp hll, by omega, by omega⟩
        have hcard2 : (T.leaves.filter fun l =>
            T.leafRank l = 0 ∨ T.leafRank l + 1 = T.leaves.card).card ≤ 2 := by
          let f : {l // l ∈ T.leaves.filter fun l =>
              T.leafRank l = 0 ∨ T.leafRank l + 1 = T.leaves.card} → Bool :=
            fun l => decide (T.leafRank l.1 = 0)
          have hinj : Function.Injective f := by
            intro a b hab
            have ha := Finset.mem_filter.mp a.2; have hb := Finset.mem_filter.mp b.2
            apply Subtype.ext; apply T.leafRank_inj ha.1 hb.1
            by_cases h0 : T.leafRank a.1 = 0
            · have h0b : T.leafRank b.1 = 0 := by simpa [f, h0] using hab.symm
              omega
            · have h0b : T.leafRank b.1 ≠ 0 := by simpa [f, h0] using hab.symm
              have h1a := ha.2.resolve_left h0; have h1b := hb.2.resolve_left h0b; omega
          have hle_b := Fintype.card_le_of_injective f hinj
          rw [Fintype.card_coe, Fintype.card_bool] at hle_b
          exact hle_b
        exact (Finset.card_le_card hsub).trans hcard2
      obtain ⟨a₀, ha0Lm, hl0a0⟩ := T.exists_desc_in_L_of_mem_inducedVerts hl0.2.1
      obtain ⟨a₁, ha1Lm, hl1a1⟩ := T.exists_desc_in_L_of_mem_inducedVerts hl1.2.1
      have ha01_ne : a₀ ≠ a₁ := fun heq => by
        obtain ⟨_, _, c₀, h0, hc0l0, _⟩ := hl0
        obtain ⟨_, _, c₁, h1, hc1l1, _⟩ := hl1
        exact T.succ_anc_disjoint (by decide : (0 : Fin 2) ≠ 1) h0 h1
          (T.anc_trans hc0l0 hl0a0) (heq ▸ T.anc_trans hc1l1 hl1a1)
      have hLm_eq : T.contractLeaves m = {a₀, a₁} := by
        have hsub : ({a₀, a₁} : Finset (Fin n)) ⊆ T.contractLeaves m := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact ha0Lm
          · exact Finset.mem_singleton.mp hx' ▸ ha1Lm
        exact (Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_pair ha01_ne]; exact hcard_Lm)).symm
      have hl0_eq : l₀ = a₀ := by
        have ⟨_, hl0V, c₀, h0, hc0l0, hmin0⟩ := hl0
        have ⟨_, _, c₁, h1, hc1l1, _⟩ := hl1
        rcases mem_inducedVerts.mp hl0V with hL | ⟨d₀, d₁, hd0, hd1, ⟨x₀, hx0, hax0⟩, ⟨x₁, hx1,
          hax1⟩⟩
        · rw [hLm_eq] at hL
          rcases Finset.mem_insert.mp hL with rfl | h1'
          · rfl
          · exfalso; rw [Finset.mem_singleton.mp h1'] at hc0l0
            exact T.succ_anc_disjoint (by decide : (0 : Fin 2) ≠ 1) h0 h1 hc0l0
              (T.anc_trans hc1l1 hl1a1)
        · exfalso
          have hx01 : x₀ ≠ x₁ := fun h =>
            T.succ_anc_disjoint (by decide : (0 : Fin 2) ≠ 1) hd0 hd1 hax0 (h ▸ hax1)
          have hanc_c0 : ∀ x, T.Anc l₀ x → x ≠ a₁ := fun x hlx hxa1 =>
            T.succ_anc_disjoint (by decide : (0 : Fin 2) ≠ 1) h0 h1 (T.anc_trans hc0l0 hlx)
              (hxa1 ▸ T.anc_trans hc1l1 hl1a1)
          have hx0_eq : x₀ = a₀ := by
            rw [hLm_eq] at hx0; rcases Finset.mem_insert.mp hx0 with rfl | h
            · rfl
            · exact absurd (Finset.mem_singleton.mp h)
                (hanc_c0 x₀ (T.anc_trans (Relation.ReflTransGen.single ⟨0, hd0⟩) hax0))
          have hx1_eq : x₁ = a₀ := by
            rw [hLm_eq] at hx1; rcases Finset.mem_insert.mp hx1 with rfl | h
            · rfl
            · exact absurd (Finset.mem_singleton.mp h)
                (hanc_c0 x₁ (T.anc_trans (Relation.ReflTransGen.single ⟨1, hd1⟩) hax1))
          exact hx01 (hx0_eq.trans hx1_eq.symm)
      have hl1_eq : l₁ = a₁ := by
        have ⟨_, _, c₀, h0, hc0l0, _⟩ := hl0
        have ⟨_, hl1V, c₁, h1, hc1l1, _⟩ := hl1
        rcases mem_inducedVerts.mp hl1V with hL | ⟨d₀, d₁, hd0, hd1, ⟨x₀, hx0, hax0⟩, ⟨x₁, hx1,
          hax1⟩⟩
        · rw [hLm_eq] at hL
          rcases Finset.mem_insert.mp hL with h0' | h1'
          · exfalso; rw [h0'] at hc1l1
            exact T.succ_anc_disjoint (by decide : (0 : Fin 2) ≠ 1) h0 h1
              (T.anc_trans hc0l0 hl0a0) hc1l1
          · exact Finset.mem_singleton.mp h1'
        · exfalso
          have hx01 : x₀ ≠ x₁ := fun h =>
            T.succ_anc_disjoint (by decide : (0 : Fin 2) ≠ 1) hd0 hd1 hax0 (h ▸ hax1)
          have hanc_c1 : ∀ x, T.Anc l₁ x → x ≠ a₀ := fun x hlx hxa0 =>
            T.succ_anc_disjoint (by decide : (0 : Fin 2) ≠ 1) h0 h1
              (hxa0 ▸ T.anc_trans hc0l0 hl0a0) (T.anc_trans hc1l1 hlx)
          have hx0_eq : x₀ = a₁ := by
            rw [hLm_eq] at hx0; rcases Finset.mem_insert.mp hx0 with h | h
            · exact absurd h (hanc_c1 x₀ (T.anc_trans (Relation.ReflTransGen.single ⟨0, hd0⟩) hax0))
            · exact Finset.mem_singleton.mp h
          have hx1_eq : x₁ = a₁ := by
            rw [hLm_eq] at hx1; rcases Finset.mem_insert.mp hx1 with h | h
            · exact absurd h (hanc_c1 x₁ (T.anc_trans (Relation.ReflTransGen.single ⟨1, hd1⟩) hax1))
            · exact Finset.mem_singleton.mp h
          exact hx01 (hx0_eq.trans hx1_eq.symm)
      have hVm_sub : ∀ x ∈ T.inducedVerts (T.contractLeaves m), x ∈ ({T.root, l₀,
        l₁} : Finset (Fin n)) := by
        intro x hx
        rcases mem_inducedVerts.mp hx with hL | ⟨d₀, d₁, hd0, hd1, ⟨x₀, hx0, hax0⟩, ⟨x₁, hx1, hax1⟩⟩
        · rw [hLm_eq] at hL
          rcases Finset.mem_insert.mp hL with rfl | h1'
          · simp [hl0_eq]
          · simp [hl1_eq, Finset.mem_singleton.mp h1']
        · have hx01 : x₀ ≠ x₁ := fun h =>
            T.succ_anc_disjoint (by decide : (0 : Fin 2) ≠ 1) hd0 hd1 hax0 (h ▸ hax1)
          have hxa0 : T.Anc x a₀ := by
            rw [hLm_eq] at hx0 hx1
            rcases Finset.mem_insert.mp hx0 with rfl | h0'
            · exact T.anc_trans (Relation.ReflTransGen.single ⟨0, hd0⟩) hax0
            · rcases Finset.mem_insert.mp hx1 with rfl | h1'
              · exact T.anc_trans (Relation.ReflTransGen.single ⟨1, hd1⟩) hax1
              · exact absurd ((Finset.mem_singleton.mp h0').trans
                  (Finset.mem_singleton.mp h1').symm) hx01
          have hxa1 : T.Anc x a₁ := by
            rw [hLm_eq] at hx0 hx1
            rcases Finset.mem_insert.mp hx0 with h0' | h0'
            · rcases Finset.mem_insert.mp hx1 with h1' | h1'
              · exact absurd (h0'.trans h1'.symm) hx01
              · rw [Finset.mem_singleton.mp h1'] at hax1
                exact T.anc_trans (Relation.ReflTransGen.single ⟨1, hd1⟩) hax1
            · rw [Finset.mem_singleton.mp h0'] at hax0
              exact T.anc_trans (Relation.ReflTransGen.single ⟨0, hd0⟩) hax0
          have hxrt : x = T.root := by
            by_contra hne
            have hpa : T.ProperAnc T.root x := T.properAnc_iff.mpr ⟨T.root_anc x, Ne.symm hne⟩
            obtain ⟨j, cj, hj, hcjx⟩ := T.exists_first_child_of_properAnc hpa
            obtain ⟨_, _, c₀, h0, hc0l0, _⟩ := hl0
            obtain ⟨_, _, c₁, h1, hc1l1, _⟩ := hl1
            fin_cases j
            · have : cj = c₀ := Option.some.inj (hj.symm.trans h0)
              exact T.succ_anc_disjoint (by decide : (0 : Fin 2) ≠ 1) h0 h1
                (this ▸ T.anc_trans hcjx hxa1) (T.anc_trans hc1l1 hl1a1)
            · have : cj = c₁ := Option.some.inj (hj.symm.trans h1)
              exact T.succ_anc_disjoint (by decide : (0 : Fin 2) ≠ 1) h0 h1
                (T.anc_trans hc0l0 hl0a0) (this ▸ T.anc_trans hcjx hxa0)
          simp [hxrt]
      have hEm_all : ∀ a d_a b, T.InducedChild (T.contractLeaves m) a d_a b →
          (a, d_a, b) ∈ ({(T.root, 0, l₀), (T.root, 1, l₁)} : Finset (Fin n × Fin 2 × Fin n)) := by
        intro a d_a b hab
        have ha_mem := hVm_sub a hab.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem ⊢
        rcases ha_mem with rfl | rfl | rfl
        · fin_cases d_a
          · exact Or.inl (Prod.ext rfl (Prod.ext rfl (T.inducedChild_unique hab hl0)))
          · exact Or.inr (Prod.ext rfl (Prod.ext rfl (T.inducedChild_unique hab hl1)))
        · exfalso; obtain ⟨_, _, c, hac, _, _⟩ := hab
          rw [T.contractLeaves_sub_leaves m a (hl0_eq ▸ ha0Lm) d_a] at hac; cases hac
        · exfalso; obtain ⟨_, _, c, hac, _, _⟩ := hab
          rw [T.contractLeaves_sub_leaves m a (hl1_eq ▸ ha1Lm) d_a] at hac; cases hac
      have h1 := hbound_of_decomp m le_rfl {T.root, l₀, l₁} {(T.root, 0, l₀), (T.root, 1, l₁)}
        ⟨T.root, by simp, T.anc_refl T.root⟩
        (fun e he => by
          rcases Finset.mem_insert.mp he with rfl | he'
          · exact hl0
          · exact Finset.mem_singleton.mp he' ▸ hl1)
        (fun x _ => by
          rcases T.inducedBinaryTree_partition hFB (T.contractLeaves_sub_leaves m) hr_m.2 x with
            ⟨hxV, _⟩ | ⟨_, ⟨e, ⟨hic, her⟩, _⟩⟩
          · exact Or.inl (hVm_sub x hxV)
          · exact Or.inr ⟨e, hEm_all e.1 e.2.1 e.2.2 hic, her⟩)
        (fun e he x her => by
          refine ⟨T.root_anc x, fun hxB => ?_⟩
          have hxV : x ∈ T.inducedVerts (T.contractLeaves m) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxB
            rcases hxB with rfl | rfl | rfl
            · exact hr_m.2
            · exact hl0.2.1
            · exact hl1.2.1
          have hic : T.InducedChild (T.contractLeaves m) e.1 e.2.1 e.2.2 := by
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact hl0
            · exact Finset.mem_singleton.mp he' ▸ hl1
          rcases T.inducedBinaryTree_partition hFB (T.contractLeaves_sub_leaves m) hr_m.2 x with
            ⟨_, hno⟩ | ⟨hnotV, _⟩
          · exact hno e.1 e.2.1 e.2.2 hic her
          · exact hnotV hxV)
        (fun q hq => by
          have hq_nr : q ≠ .subtree T.root := hq.2.2.1.2
          have hq_in : q ∈ T.cpPatternsUpTo m := (Finset.mem_insert.mp hq.1).resolve_left hq_nr
          obtain ⟨a, d_a, b, hab, hcov⟩ := (T.cpPatternsUpTo_invariant hFB m).2.2.1 q hq_in
          exact ⟨(a, d_a, b), hEm_all a d_a b hab, hcov⟩)
      have hB_card : ({T.root, l₀, l₁} : Finset (Fin n)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (by simp)))
      have hE_card : ({(T.root, (0 : Fin 2), l₀), (T.root, 1, l₁)} :
          Finset (Fin n × Fin 2 × Fin n)).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by simp)
      change P.branchingSize _ ≤ 5
      omega
  · -- Contraction pattern `p ∈ cpPatternsUpTo T.contractRounds`: take its minimal round `r`
    have hp_ex : ∃ i < T.contractRounds, T.IsContractionPatternAt i p :=
      (T.mem_cpPatternsUpTo _ _).mp hp'
    set r := Nat.find hp_ex
    have hr_spec := Nat.find_spec hp_ex
    have hr_lt : r < T.contractRounds := hr_spec.1
    obtain ⟨w, v, u, d_u, w', u', hpw, huv, hvw, hvw', huu', rfl⟩ := hr_spec.2
    obtain ⟨hW_sub, hW_int, hW_dir, hW_nonadj, _⟩ := T.contractStep_hyps hFB r
    let d : Fin 2 := if r % 2 = 0 then 0 else 1
    have hstep := T.parallelPruneStep hFB (T.contractLeaves_sub_leaves r)
      (T.contractLeaves_extrema r) d hW_sub hW_int hW_dir hW_nonadj
    have hwW : w ∈ Finset.univ.filter (T.PrunedAt r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpw⟩
    obtain ⟨v₂, u₂, du₂, w₂', u₂', huv2, hvw2, hvw'2, huu2, _, _, hce2, hpart2⟩ := hstep.2.1 w hwW
    have hr_r := T.root_mem_inducedVerts_of_extrema hFB (T.contractLeaves_extrema r)
    have hv_eq : v₂ = v := by
      obtain ⟨_, _, hu⟩ := T.exists_unique_inducedParent hFB (T.contractLeaves_sub_leaves r)
        hr_r.1 hr_r.2 hvw.2.1 (ne_root_of_inducedChild hvw)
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
    let B : Finset (Fin n) := {v₂, w}
    let E : Finset (Fin n × Fin 2 × Fin n) := {(u₂, du₂, v₂), (v₂, d, w), (v₂, otherDir d, w₂')}
    have hE_edge : ∀ e ∈ E, T.InducedChild (T.contractLeaves r) e.1 e.2.1 e.2.2 := by
      intro e he
      simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> assumption
    have h1 := hbound_of_decomp r (le_of_lt hr_lt) B E
      ⟨v₂, by simp [B], (hce2 v₂).mpr ((hpart2 v₂).mpr (Or.inl rfl))⟩ hE_edge
      (fun x hx => by
        rcases (hpart2 x).mp ((hce2 x).mp hx) with rfl | rfl | h1 | h2 | h3
        · exact Or.inl (by simp [B])
        · exact Or.inl (by simp [B])
        · exact Or.inr ⟨(u₂, du₂, v₂), by simp [E], h1⟩
        · exact Or.inr ⟨(v₂, d, w), by simp [E], h2⟩
        · exact Or.inr ⟨(v₂, otherDir d, w₂'), by simp [E], h3⟩)
      (fun e he x her => by
        refine ⟨(hce2 x).mpr ((hpart2 x).mpr ?_), fun hxB => ?_⟩
        · simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inl her))
          · exact Or.inr (Or.inr (Or.inr (Or.inl her)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr her)))
        · have hxV : x ∈ T.inducedVerts (T.contractLeaves r) := by
            simp only [B, Finset.mem_insert, Finset.mem_singleton] at hxB
            rcases hxB with rfl | rfl
            · exact huv.2.1
            · exact hvw.2.1
          rcases T.inducedBinaryTree_partition hFB (T.contractLeaves_sub_leaves r) hr_r.2 x with
            ⟨_, hno⟩ | ⟨hnotV, _⟩
          · exact hno e.1 e.2.1 e.2.2 (hE_edge e he) her
          · exact hnotV hxV)
      (fun q hq => by
        have hlt_r : T.cpRoundOf q < r := by
          have := T.cpRoundOf_lt_of_directSubpat hFB hq
          simpa [cpRoundOf, hp_ex, r] using this
        have hq_nr : q ≠ .subtree T.root := fun h => hq.2.2.1.2 (Pattern.subpat_antisymm
          (P.all_valid q hq.1) (P.all_valid _ hp) hq.2.2.1.1 (h ▸ Pattern.subpat_subtree_root T _))
        have hq_ex : ∃ i < T.contractRounds, T.IsContractionPatternAt i q :=
          (T.mem_cpPatternsUpTo _ _).mp ((Finset.mem_insert.mp hq.1).resolve_left hq_nr)
        have hq_in_r : q ∈ T.cpPatternsUpTo r :=
          (T.mem_cpPatternsUpTo _ _).mpr ⟨Nat.find hq_ex, by simpa [cpRoundOf, hq_ex] using hlt_r,
            (Nat.find_spec hq_ex).2⟩
        obtain ⟨a, d_a, b, hab, hqcov⟩ := (T.cpPatternsUpTo_invariant hFB r).2.2.1 q hq_in_r
        have hqr_er := hqcov q.root (Pattern.covers_root (P.all_valid q hq.1))
        have hpr_er := (hce2 q.root).mp
          (hq.2.2.1.1 q.root (Pattern.covers_root (P.all_valid q hq.1)))
        have he_mem : (a, d_a, b) ∈ E := by
          rcases (hpart2 q.root).mp hpr_er with hrv | hrw | he1 | he2 | he3
          · exfalso
            rcases T.inducedBinaryTree_partition hFB (T.contractLeaves_sub_leaves r) hr_r.2 q.root
              with ⟨_, hno⟩ | ⟨hnV, _⟩
            · exact hno a d_a b hab hqr_er
            · exact hnV (hrv ▸ huv.2.1)
          · exfalso
            rcases T.inducedBinaryTree_partition hFB (T.contractLeaves_sub_leaves r) hr_r.2 q.root
              with ⟨_, hno⟩ | ⟨hnV, _⟩
            · exact hno a d_a b hab hqr_er
            · exact hnV (hrw ▸ hvw.2.1)
          · rcases T.inducedBinaryTree_partition hFB (T.contractLeaves_sub_leaves r) hr_r.2 q.root
              with ⟨_, hno⟩ | ⟨_, ⟨_, _, huniq⟩⟩
            · exact False.elim (hno a d_a b hab hqr_er)
            · have h := (huniq (a, d_a, b) ⟨hab, hqr_er⟩).trans (huniq (u₂, du₂, v₂) ⟨huv,
              he1⟩).symm
              rw [h]; simp [E]
          · rcases T.inducedBinaryTree_partition hFB (T.contractLeaves_sub_leaves r) hr_r.2 q.root
              with ⟨_, hno⟩ | ⟨_, ⟨_, _, huniq⟩⟩
            · exact False.elim (hno a d_a b hab hqr_er)
            · have h := (huniq (a, d_a, b) ⟨hab, hqr_er⟩).trans (huniq (v₂, d, w) ⟨hvw, he2⟩).symm
              rw [h]; simp [E]
          · rcases T.inducedBinaryTree_partition hFB (T.contractLeaves_sub_leaves r) hr_r.2 q.root
              with ⟨_, hno⟩ | ⟨_, ⟨_, _, huniq⟩⟩
            · exact False.elim (hno a d_a b hab hqr_er)
            · have h := (huniq (a, d_a, b) ⟨hab, hqr_er⟩).trans
                (huniq (v₂, otherDir d, w₂') ⟨hvw', he3⟩).symm
              rw [h]; simp [E]
        exact ⟨(a, d_a, b), he_mem, hqcov⟩)
    have hB_card : B.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have hE_card : E.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (by simp)))
    change P.branchingSize _ ≤ 5
    omega

end KOrderedTree

end Papers.arxiv_1704_08705
