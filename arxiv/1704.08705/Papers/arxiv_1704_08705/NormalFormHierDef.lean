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

public import Papers.arxiv_1704_08705.NormalFormStep1
import Mathlib.Tactic.Linarith

/-!
# Normal-Form Refinement of Hierarchical Definitions: Bounds and Step 2 (Section 4.4)

Completes the combinatorial normal-form refinement of Section 4.4 (`Theorem 4.6`,
`thm:hierarchical-def`) of `arXiv:1704.08705`:

* Depth and inequivalent-pattern bounds for Step 1 (`refineStep1_depth_le`,
  `refineStep1_inequivCount_le`).
* Step 2 (`HierarchicalDef.Step2Edge`, `HierarchicalDef.refineStep2`): splits height-1 contexts
  `(v, w)` with direct context subpattern `(v', w)` (`T.Edge v v'`, `v ∈ ∂(v, w)`) by adding
  `(v, v')`, with depth bound `≤ 2 * depth + 1` and inequivalent-pattern bound `≤ 2 * inequivCount`.
* Combined normal-form refinement `HierarchicalDef.toNormalForm := P.refineStep1.refineStep2`
  satisfying `toNormalForm_isNormalForm`, `toNormalForm_depth_le`, and
  `toNormalForm_inequivCount_le`.
-/

public section

namespace Papers.arxiv_1704_08705

namespace HierarchicalDef

variable {k n : ℕ} {A : Type*} {T : KOrderedTree k A n}

/-- Depth bound for Step 1: `P.refineStep1.depth ≤ (P.width + 1) * P.depth + P.width`. -/
theorem refineStep1_depth_le (P : HierarchicalDef T) :
    P.refineStep1.depth ≤ (P.width + 1) * P.depth + P.width := by
  classical
  let P₁ := P.refineStep1
  let W := P.width
  let rank : Pattern n → ℕ := fun r =>
    if hr : r ∈ P.patterns then
      (W + 1) * P.patDepth r + W
    else if hr1 : r ∈ P₁.patterns then
      let p := Classical.choose (P.refineStep1_unique_enclosing hr1 hr)
      (W + 1) * P.patDepth p + ((P.step1Anchors p).filter fun v => T.ProperAnc r.root v).card
    else 0
  have hcard_lt : ∀ {p : Pattern n}, p ∈ P.patterns → ∀ {v : Fin n}, v ∈ P.step1Anchors p →
      ((P.step1Anchors p).filter fun u => T.ProperAnc v u).card < W := by
    intro p hp v hv
    have hlt : ((P.step1Anchors p).filter fun u => T.ProperAnc v u).card <
        (P.step1Anchors p).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have hmem : v ∈ (P.step1Anchors p).filter fun u => T.ProperAnc v u := heq.symm ▸ hv
      exact T.properAnc_irrefl v (Finset.mem_filter.mp hmem).2
    exact lt_of_lt_of_le hlt ((P.step1Anchors_card_le p).trans (P.branchingSize_le_width hp))
  have hmono : ∀ r₁ r₂, P₁.DirectSubpat r₁ r₂ → rank r₁ < rank r₂ := by
    intro r₁ r₂ hdir
    have hr1 : r₁ ∈ P₁.patterns := hdir.1
    have hr2 : r₂ ∈ P₁.patterns := hdir.2.1
    by_cases h1 : r₁ ∈ P.patterns <;> by_cases h2 : r₂ ∈ P.patterns
    · simp only [rank, h1, h2, ↓reduceDIte]
      have hlt := P.patDepth_lt_of_strictSubpat h1 h2 hdir.2.2.1
      nlinarith
    · simp only [rank, h1, h2, hr2, ↓reduceDIte]
      have hsp2 := (Classical.choose_spec (P.refineStep1_unique_enclosing hr2 h2)).1
      set p₂ := Classical.choose (P.refineStep1_unique_enclosing hr2 h2)
      have hr2_sub_p2 : r₂.Subpat T p₂ :=
        hsp2.2.2.1 ▸ T.maxSubpatArb_subpat (P.covers_of_mem_step1Anchors hsp2.2.1)
      have hr1_lt_p2 : r₁.StrictSubpat T p₂ :=
        Pattern.strictSubpat_trans (P₁.all_valid r₁ hr1) (P₁.all_valid r₂ hr2) hdir.2.2.1
          ⟨hr2_sub_p2, fun heq => h2 (heq ▸ hsp2.1)⟩
      have hlt := P.patDepth_lt_of_strictSubpat h1 hsp2.1 hr1_lt_p2
      nlinarith
    · simp only [rank, h1, hr1, h2, ↓reduceDIte]
      have hsp1 := (Classical.choose_spec (P.refineStep1_unique_enclosing hr1 h1)).1
      set p₁ := Classical.choose (P.refineStep1_unique_enclosing hr1 h1)
      have hp1_le : p₁.Subpat T r₂ := hsp1.2.2.2 r₂ h2 hdir.2.2.1.1
      have hclt := hcard_lt hsp1.1 hsp1.2.1
      by_cases heq : p₁ = r₂
      · rw [heq] at hclt; rw [heq]; omega
      · have hlt := P.patDepth_lt_of_strictSubpat hsp1.1 h2 ⟨hp1_le, heq⟩
        nlinarith
    · simp only [rank, h1, hr1, h2, hr2, ↓reduceDIte]
      have hsp1 := (Classical.choose_spec (P.refineStep1_unique_enclosing hr1 h1)).1
      have hsp2 := (Classical.choose_spec (P.refineStep1_unique_enclosing hr2 h2)).1
      set p₁ := Classical.choose (P.refineStep1_unique_enclosing hr1 h1)
      set p₂ := Classical.choose (P.refineStep1_unique_enclosing hr2 h2)
      have hr2_sub_p2 : r₂.Subpat T p₂ :=
        hsp2.2.2.1 ▸ T.maxSubpatArb_subpat (P.covers_of_mem_step1Anchors hsp2.2.1)
      have hp1_le_p2 : p₁.Subpat T p₂ :=
        hsp1.2.2.2 p₂ hsp2.1 (Pattern.subpat_trans hdir.2.2.1.1 hr2_sub_p2)
      by_cases heq : p₁ = p₂
      · rw [heq]
        have hpa : T.ProperAnc r₂.root r₁.root := by
          have ha : T.Anc r₂.root r₁.root := Pattern.anc_root_of_covers
            (hdir.2.2.1.1 r₁.root (Pattern.covers_root (P₁.all_valid r₁ hr1)))
          refine T.properAnc_iff.mpr ⟨ha, fun hrt => hdir.2.2.1.2 ?_⟩
          rw [hsp1.2.2.1, hsp2.2.2.1, heq, hrt]
        have hflt : ((P.step1Anchors p₂).filter fun v => T.ProperAnc r₁.root v).card <
            ((P.step1Anchors p₂).filter fun v => T.ProperAnc r₂.root v).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun v hv => ?_, fun heqf => ?_⟩
          · obtain ⟨hvA, h1v⟩ := Finset.mem_filter.mp hv
            exact Finset.mem_filter.mpr ⟨hvA, T.properAnc_trans hpa h1v⟩
          · have hmem : r₁.root ∈ (P.step1Anchors p₂).filter fun v => T.ProperAnc r₂.root v :=
              Finset.mem_filter.mpr ⟨heq ▸ hsp1.2.1, hpa⟩
            rw [← heqf] at hmem
            exact T.properAnc_irrefl r₁.root (Finset.mem_filter.mp hmem).2
        omega
      · have hlt := P.patDepth_lt_of_strictSubpat hsp1.1 hsp2.1 ⟨hp1_le_p2, heq⟩
        have hclt := hcard_lt hsp1.1 hsp1.2.1
        nlinarith
  have hle := P₁.patDepth_le_of_rank rank hmono (.subtree T.root) P₁.root_mem
  simpa only [rank, P.root_mem, ↓reduceDIte, depth_eq_patDepth_root] using hle

/-- Inequivalent-pattern bound for Step 1:
`P.refineStep1.inequivCount ≤ (P.width + 1) * P.inequivCount`. -/
theorem refineStep1_inequivCount_le (P : HierarchicalDef T) :
    P.refineStep1.inequivCount ≤ (P.width + 1) * P.inequivCount := by
  classical
  let P₁ := P.refineStep1
  let W := P.width
  let ancRank (p : Pattern n) (v : Fin n) : ℕ :=
    ((P.step1Anchors p).filter fun u => T.DfsLt u v).card
  have hancRank_lt : ∀ {p : Pattern n}, p ∈ P.patterns → ∀ {v : Fin n}, v ∈ P.step1Anchors p →
      ancRank p v < W := by
    intro p hp v hv
    have hlt : ((P.step1Anchors p).filter fun u => T.DfsLt u v).card <
        (P.step1Anchors p).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have hmem : v ∈ (P.step1Anchors p).filter fun u => T.DfsLt u v := heq.symm ▸ hv
      exact T.dfsLt_irrefl v (Finset.mem_filter.mp hmem).2
    exact lt_of_lt_of_le hlt ((P.step1Anchors_card_le p).trans (P.branchingSize_le_width hp))
  have hiso_preserve : ∀ {p₁ p₂ : Pattern n}, p₁ ∈ P.patterns → p₂ ∈ P.patterns →
      P.PatternIso p₁ p₂ →
      ∀ {v₁ v₂ : Fin n}, (hv1 : v₁ ∈ P.step1Anchors p₁) → (hv2 : v₂ ∈ P.step1Anchors p₂) →
        ancRank p₁ v₁ = ancRank p₂ v₂ →
        P₁.PatternIso (T.maxSubpatArb p₁ v₁) (T.maxSubpatArb p₂ v₂) := by
    intro p₁ p₂ hp1 hp2 hiso v₁ v₂ hv1 hv2 hrk
    have hp1v := P.all_valid p₁ hp1
    have hp2v := P.all_valid p₂ hp2
    obtain ⟨e, hectx, hesucc, helab, hehole, hesub, hectxs, hectxh⟩ := hiso
    have he_anc := patternIso_preserves_anc e hesucc
    have he_dfs := patternIso_preserves_dfsLt hp1v hp2v e hesucc he_anc
    have he_anc_symm : ∀ x y : {z // p₂.Covers T z},
        T.Anc x.1 y.1 ↔ T.Anc (e.symm x).1 (e.symm y).1 := fun x y => by
      simpa using (he_anc (e.symm x) (e.symm y)).symm
    have hesub_symm : ∀ x : {z // p₂.Covers T z},
        (Pattern.subtree x.1 ∈ P.patterns ∧ (Pattern.subtree x.1).Subpat T p₂) ↔
        (Pattern.subtree (e.symm x).1 ∈ P.patterns ∧ (Pattern.subtree (e.symm x).1).Subpat T p₁) :=
      fun x => by simpa using (hesub (e.symm x)).symm
    have hectxs_symm : ∀ x y : {z // p₂.Covers T z},
        (Pattern.context x.1 y.1 ∈ P.patterns ∧ (Pattern.context x.1 y.1).Subpat T p₂) ↔
        (Pattern.context (e.symm x).1 (e.symm y).1 ∈ P.patterns ∧
          (Pattern.context (e.symm x).1 (e.symm y).1).Subpat T p₁) :=
      fun x y => by simpa using (hectxs (e.symm x) (e.symm y)).symm
    have hectxh_symm : ∀ x : {z // p₂.Covers T z},
        (∃ w₂, p₂ = .context p₂.root w₂ ∧ Pattern.context x.1 w₂ ∈ P.patterns ∧
          (Pattern.context x.1 w₂).Subpat T p₂) ↔
        (∃ w₁, p₁ = .context p₁.root w₁ ∧ Pattern.context (e.symm x).1 w₁ ∈ P.patterns ∧
          (Pattern.context (e.symm x).1 w₁).Subpat T p₁) :=
      fun x => by simpa using (hectxh (e.symm x)).symm
    -- `e` preserves `step1Anchors` for ANY matched pair `a₁ ≤ p₁`, `a₂ ≤ p₂` in `P`!
    have he_anchor_any : ∀ {a₁ a₂ : Pattern n}, a₁ ∈ P.patterns → a₂ ∈ P.patterns →
        a₁.Subpat T p₁ → a₂.Subpat T p₂ →
        (∀ u : {z // p₁.Covers T z}, a₁.Covers T u.1 ↔ a₂.Covers T (e u).1) →
        ∀ z : {u // p₁.Covers T u}, a₁.Covers T z.1 →
          (z.1 ∈ P.step1Anchors a₁ ↔ (e z).1 ∈ P.step1Anchors a₂) := by
      intro a₁ a₂ ha1 ha2 ha1p ha2p ha_cov z hz1
      have hz2 : a₂.Covers T (e z).1 := (ha_cov z).mp hz1
      rw [P.mem_step1Anchors_iff_no_strict_cover ha1 hz1,
        P.mem_step1Anchors_iff_no_strict_cover ha2 hz2]
      refine not_congr ⟨?_, ?_⟩
      · rintro ⟨q, hqP, hqlt, hqz, hne⟩
        obtain ⟨q₂, hq2P, hq2p, hq2rt, hq2cov⟩ :=
          P.patternIso_map_subpat e he_anc hesub hectxs hectxh hqP
            (Pattern.subpat_trans hqlt.1 ha1p)
        have hq2_sub : q₂.Subpat T a₂ := fun x hx => by
          have hxp : p₂.Covers T x := hq2p x hx
          have h1 := (hq2cov (e.symm ⟨x, hxp⟩)).mpr (by simpa using hx)
          simpa using (ha_cov (e.symm ⟨x, hxp⟩)).mp (hqlt.1 _ h1)
        have hq2_ne : q₂ ≠ a₂ := fun heq => hqlt.2 (Pattern.covers_ext (P.all_valid q hqP)
          (P.all_valid a₁ ha1) fun x => by
            by_cases hxp : p₁.Covers T x
            · exact (hq2cov ⟨x, hxp⟩).trans (heq ▸ (ha_cov ⟨x, hxp⟩).symm)
            · exact ⟨fun h => False.elim (hxp (hqlt.1 x h |> ha1p x)),
                fun h => False.elim (hxp (ha1p x h))⟩)
        refine ⟨q₂, hq2P, ⟨hq2_sub, hq2_ne⟩, (hq2cov z).mp hqz, ?_⟩
        rw [hq2rt]; exact fun h => hne (congrArg Subtype.val (e.injective (Subtype.ext h)))
      · rintro ⟨q₂, hq2P, hq2lt, hq2z, hne⟩
        obtain ⟨q₁, hq1P, hq1p, hq1rt, hq1cov⟩ :=
          P.patternIso_map_subpat e.symm he_anc_symm hesub_symm hectxs_symm hectxh_symm hq2P
            (Pattern.subpat_trans hq2lt.1 ha2p)
        have hq1_sub : q₁.Subpat T a₁ := fun x hx => by
          have hxp : p₁.Covers T x := hq1p x hx
          have h1 := (hq1cov (e ⟨x, hxp⟩)).mpr (by simpa using hx)
          exact (ha_cov ⟨x, hxp⟩).mpr (hq2lt.1 _ h1)
        have hq1_ne : q₁ ≠ a₁ := fun heq => hq2lt.2 (Pattern.covers_ext (P.all_valid q₂ hq2P)
          (P.all_valid a₂ ha2) fun x => by
            by_cases hxp : p₂.Covers T x
            · have h1 := hq1cov ⟨x, hxp⟩; rw [heq] at h1
              exact h1.trans (by simpa using ha_cov (e.symm ⟨x, hxp⟩))
            · exact ⟨fun h => False.elim (hxp (hq2lt.1 x h |> ha2p x)),
                fun h => False.elim (hxp (ha2p x h))⟩)
        refine ⟨q₁, hq1P, ⟨hq1_sub, hq1_ne⟩, by simpa using (hq1cov (e z)).mp hq2z, ?_⟩
        rw [hq1rt]; exact fun h => hne (congrArg Subtype.val (e.symm.injective (Subtype.ext
          (h.trans (by simp)))))
    have he_anchor : ∀ z : {u // p₁.Covers T u},
        z.1 ∈ P.step1Anchors p₁ ↔ (e z).1 ∈ P.step1Anchors p₂ := fun z =>
      he_anchor_any hp1 hp2 (Pattern.subpat_refl T p₁) (Pattern.subpat_refl T p₂)
        (fun u => ⟨fun _ => (e u).2, fun _ => u.2⟩) z z.2
    -- Equal `ancRank` forces `(e ⟨v₁, _⟩).1 = v₂`!
    have hv1c := P.covers_of_mem_step1Anchors hv1
    have hv2c := P.covers_of_mem_step1Anchors hv2
    have hev1 : (e ⟨v₁, hv1c⟩).1 = v₂ := by
      have hrk_e : ancRank p₁ v₁ = ancRank p₂ (e ⟨v₁, hv1c⟩).1 := by
        apply Finset.card_bij (fun u hu => (e ⟨u, P.covers_of_mem_step1Anchors
            (Finset.mem_filter.mp hu).1⟩).1)
        · intro u hu
          obtain ⟨huA, hult⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr
            ⟨(he_anchor ⟨u, P.covers_of_mem_step1Anchors huA⟩).mp huA,
             (he_dfs ⟨u, P.covers_of_mem_step1Anchors huA⟩ ⟨v₁, hv1c⟩).mp hult⟩
        · intro u₁ _ u₂ _ heq; exact congrArg Subtype.val (e.injective (Subtype.ext heq))
        · intro y hy
          obtain ⟨hyA, hylt⟩ := Finset.mem_filter.mp hy
          have hyc := P.covers_of_mem_step1Anchors hyA
          refine ⟨(e.symm ⟨y, hyc⟩).1, Finset.mem_filter.mpr
            ⟨(he_anchor (e.symm ⟨y, hyc⟩)).mpr (by simpa using hyA),
             (he_dfs (e.symm ⟨y, hyc⟩) ⟨v₁, hv1c⟩).mpr (by simpa using hylt)⟩, by simp⟩
      have hne_lt : ∀ a b : Fin n, a ∈ P.step1Anchors p₂ → b ∈ P.step1Anchors p₂ →
          T.DfsLt a b → ancRank p₂ a < ancRank p₂ b := by
        intro a b ha hb hab
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun u hu => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
            T.dfsLt_trans (Finset.mem_filter.mp hu).2 hab⟩, fun heq => ?_⟩
        have hmem : a ∈ (P.step1Anchors p₂).filter fun u => T.DfsLt u b :=
          Finset.mem_filter.mpr ⟨ha, hab⟩
        rw [← heq] at hmem
        exact T.dfsLt_irrefl a (Finset.mem_filter.mp hmem).2
      have hev1A : (e ⟨v₁, hv1c⟩).1 ∈ P.step1Anchors p₂ := (he_anchor ⟨v₁, hv1c⟩).mp hv1
      rcases T.dfsLt_trichotomy (e ⟨v₁, hv1c⟩).1 v₂ with hlt | heq | hgt
      · exact False.elim (ne_of_lt (hne_lt _ _ hev1A hv2 hlt) (hrk_e.symm.trans hrk))
      · exact heq
      · exact False.elim (ne_of_gt (hne_lt _ _ hv2 hev1A hgt) (hrk_e.symm.trans hrk))
    let r₁ := T.maxSubpatArb p₁ v₁
    let r₂ := T.maxSubpatArb p₂ v₂
    have hr1v := T.maxSubpatArb_isValid hv1c
    have hr2v := T.maxSubpatArb_isValid hv2c
    have hr1c : ∀ x, r₁.Covers T x ↔ T.Anc v₁ x ∧ p₁.Covers T x := T.maxSubpatArb_covers_iff hv1c
    have hr2c : ∀ x, r₂.Covers T x ↔ T.Anc v₂ x ∧ p₂.Covers T x := T.maxSubpatArb_covers_iff hv2c
    have he_r : ∀ z : {u // p₁.Covers T u}, r₁.Covers T z.1 ↔ r₂.Covers T (e z).1 := fun z => by
      rw [hr1c, hr2c]; simp only [z.2, (e z).2, and_true]
      have := he_anc ⟨v₁, hv1c⟩ z; rwa [hev1] at this
    let er : {x // r₁.Covers T x} ≃ {x // r₂.Covers T x} :=
      { toFun := fun x => ⟨(e ⟨x.1, ((hr1c x.1).mp x.2).2⟩).1,
          (he_r ⟨x.1, ((hr1c x.1).mp x.2).2⟩).mp x.2⟩
        invFun := fun y => ⟨(e.symm ⟨y.1, ((hr2c y.1).mp y.2).2⟩).1,
          (he_r (e.symm ⟨y.1, ((hr2c y.1).mp y.2).2⟩)).mpr (by simpa using y.2)⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp) }
    have hctx_iff_hole : ∀ {p : Pattern n} {v : Fin n} (hv : p.Covers T v),
        (T.maxSubpatArb p v).isContext = true ↔
          ∃ x : {u // (T.maxSubpatArb p v).Covers T u}, ∃ i, p.HoleEdge T x.1 i := by
      intro p v hv
      cases p with
      | subtree _ =>
        simp [KOrderedTree.maxSubpatArb_subtree, Pattern.holeEdge_subtree,
          Pattern.isContext_subtree]
      | context r w =>
          simp only [KOrderedTree.maxSubpatArb_context]
          split_ifs with hvw
          · simp only [Pattern.isContext_context, true_iff]
            have hpa : T.ProperAnc v w :=
              T.properAnc_iff.mpr ⟨hvw, fun h => hv.2 (h ▸ T.anc_refl w)⟩
            obtain ⟨⟨u, i⟩, ⟨hucov, hsu⟩, _⟩ := Pattern.exists_unique_holeEdge hpa
            exact ⟨⟨u, (T.maxSubpatArb_covers_iff (p := .context r w) hv u).mpr
              ⟨hucov.1, T.anc_trans hv.1 hucov.1, hucov.2⟩⟩, i, hsu⟩
          · simp only [Pattern.isContext_subtree, Bool.false_eq_true, false_iff, not_exists]
            intro x i hsu
            have hvx := ((T.maxSubpatArb_covers_iff (p := .context r w) hv x.1).mp x.2).1
            exact hvw (T.anc_trans hvx (Relation.ReflTransGen.single ⟨i, hsu⟩))
    have her_ctx : r₁.isContext = r₂.isContext := by
      apply Bool.eq_iff_iff.mpr
      rw [hctx_iff_hole hv1c, hctx_iff_hole hv2c]
      exact ⟨fun ⟨x, i, hh⟩ => ⟨er x, i, (hehole ⟨x.1, ((hr1c x.1).mp x.2).2⟩ i).mp hh⟩,
        fun ⟨y, i, hh⟩ => ⟨er.symm y, i,
          (hehole ⟨(er.symm y).1, ((hr1c _).mp (er.symm y).2).2⟩ i).mpr
            (by simpa [er] using hh)⟩⟩
    have her_hole : ∀ (x : {u // r₁.Covers T u}) i,
        r₁.HoleEdge T x.1 i ↔ r₂.HoleEdge T (er x).1 i := by
      intro x i
      have hhe : ∀ {p : Pattern n} {v : Fin n} (hv : p.Covers T v) {u : Fin n}
          (hu : (T.maxSubpatArb p v).Covers T u) (j : Fin k),
          (T.maxSubpatArb p v).HoleEdge T u j ↔ p.HoleEdge T u j := by
        intro p v hv u hu j
        cases p with
        | subtree _ => rfl
        | context r w =>
            simp only [KOrderedTree.maxSubpatArb_context]
            split_ifs with hvw
            · rfl
            · simp only [Pattern.holeEdge_subtree, false_iff]
              intro hsu
              exact hvw (T.anc_trans
                ((T.maxSubpatArb_covers_iff (p := .context r w) hv u).mp hu).1
                (Relation.ReflTransGen.single ⟨j, hsu⟩))
      rw [hhe hv1c x.2 i, hhe hv2c (er x).2 i]
      exact hehole ⟨x.1, ((hr1c x.1).mp x.2).2⟩ i
    -- Transfer `s₁ ∈ P₁.patterns ↔ s₂ ∈ P₁.patterns` for matched subpatterns `s₁ ≤ r₁`, `s₂ ≤ r₂`
    have hp1_mem_fwd : ∀ {s₁ s₂ : Pattern n}, s₁.IsValid T → s₂.IsValid T →
        s₁.Subpat T r₁ → s₂.Subpat T r₂ →
        (∀ z : {u // r₁.Covers T u}, s₁.Covers T z.1 ↔ s₂.Covers T (er z).1) →
        s₁ ∈ P₁.patterns → s₂ ∈ P₁.patterns := by
      intro s₁ s₂ hs1v hs2v hs1 hs2 hcov hm1
      have hs_p_cov : ∀ u : {z // p₁.Covers T z}, s₁.Covers T u.1 ↔ s₂.Covers T (e u).1 :=
        fun u => by
          by_cases hu : r₁.Covers T u.1
          · exact hcov ⟨u.1, hu⟩
          · have hu2 : ¬ r₂.Covers T (e u).1 := mt (he_r u).mpr hu
            exact ⟨fun h => False.elim (hu (hs1 u.1 h)), fun h => False.elim (hu2 (hs2 _ h))⟩
      by_cases hs1P : s₁ ∈ P.patterns
      · exact P.mem_refineStep1_patterns.mpr (Or.inl
          ((P.patternIso_mem_iff_of_cov e he_anc hesub hectxs hectxh hs1v hs2v
            (Pattern.subpat_trans hs1 (T.maxSubpatArb_subpat hv1c))
            (Pattern.subpat_trans hs2 (T.maxSubpatArb_subpat hv2c)) hs_p_cov).mp hs1P))
      · obtain ⟨a₁, ⟨ha1P, ha1A, hs1_eq, hmin⟩, _⟩ := P.refineStep1_unique_enclosing hm1 hs1P
        have ha1_le : a₁.Subpat T p₁ :=
          hmin p₁ hp1 (Pattern.subpat_trans hs1 (T.maxSubpatArb_subpat hv1c))
        obtain ⟨a₂, ha2P, ha2_le, _, ha_cov⟩ :=
          P.patternIso_map_subpat e he_anc hesub hectxs hectxh ha1P ha1_le
        have hrt_p1 : p₁.Covers T s₁.root := ha1_le s₁.root (P.covers_of_mem_step1Anchors ha1A)
        have ha2_f : a₂.Covers T (e ⟨s₁.root, hrt_p1⟩).1 :=
          (ha_cov ⟨s₁.root, hrt_p1⟩).mp (P.covers_of_mem_step1Anchors ha1A)
        have hf_anc : (e ⟨s₁.root, hrt_p1⟩).1 ∈ P.step1Anchors a₂ :=
          (he_anchor_any ha1P ha2P ha1_le ha2_le ha_cov ⟨s₁.root, hrt_p1⟩
            (P.covers_of_mem_step1Anchors ha1A)).mp ha1A
        have hs2_eq : s₂ = T.maxSubpatArb a₂ (e ⟨s₁.root, hrt_p1⟩).1 :=
          Pattern.covers_ext hs2v (T.maxSubpatArb_isValid ha2_f) fun x => by
            rw [T.maxSubpatArb_covers_iff ha2_f x]
            constructor
            · intro hx
              have hxp : p₂.Covers T x := T.maxSubpatArb_subpat hv2c x (hs2 x hx)
              have h1 := (hs_p_cov (e.symm ⟨x, hxp⟩)).mpr (by simpa using hx)
              rw [hs1_eq, T.maxSubpatArb_covers_iff (P.covers_of_mem_step1Anchors ha1A)] at h1
              exact ⟨by simpa using (he_anc ⟨s₁.root, hrt_p1⟩ (e.symm ⟨x, hxp⟩)).mp h1.1,
                by simpa using (ha_cov (e.symm ⟨x, hxp⟩)).mp h1.2⟩
            · rintro ⟨hanc, ha2x⟩
              have hxp : p₂.Covers T x := ha2_le x ha2x
              have h1 : s₁.Covers T (e.symm ⟨x, hxp⟩).1 := by
                rw [hs1_eq, T.maxSubpatArb_covers_iff (P.covers_of_mem_step1Anchors ha1A)]
                exact ⟨(he_anc ⟨s₁.root, hrt_p1⟩ (e.symm ⟨x, hxp⟩)).mpr (by simpa using hanc),
                  (ha_cov (e.symm ⟨x, hxp⟩)).mpr (by simpa using ha2x)⟩
              simpa using (hs_p_cov (e.symm ⟨x, hxp⟩)).mp h1
        exact P.mem_refineStep1_patterns.mpr
          (Or.inr ⟨a₂, ha2P, (e ⟨s₁.root, hrt_p1⟩).1, hf_anc, hs2_eq⟩)
    have hp1_mem_bwd : ∀ {s₁ s₂ : Pattern n}, s₁.IsValid T → s₂.IsValid T →
        s₁.Subpat T r₁ → s₂.Subpat T r₂ →
        (∀ z : {u // r₁.Covers T u}, s₁.Covers T z.1 ↔ s₂.Covers T (er z).1) →
        s₂ ∈ P₁.patterns → s₁ ∈ P₁.patterns := by
      intro s₁ s₂ hs1v hs2v hs1 hs2 hcov hm2
      have hs_p_cov : ∀ u : {z // p₁.Covers T z}, s₁.Covers T u.1 ↔ s₂.Covers T (e u).1 :=
        fun u => by
          by_cases hu : r₁.Covers T u.1
          · exact hcov ⟨u.1, hu⟩
          · have hu2 : ¬ r₂.Covers T (e u).1 := mt (he_r u).mpr hu
            exact ⟨fun h => False.elim (hu (hs1 u.1 h)), fun h => False.elim (hu2 (hs2 _ h))⟩
      by_cases hs2P : s₂ ∈ P.patterns
      · exact P.mem_refineStep1_patterns.mpr (Or.inl
          ((P.patternIso_mem_iff_of_cov e he_anc hesub hectxs hectxh hs1v hs2v
            (Pattern.subpat_trans hs1 (T.maxSubpatArb_subpat hv1c))
            (Pattern.subpat_trans hs2 (T.maxSubpatArb_subpat hv2c)) hs_p_cov).mpr hs2P))
      · obtain ⟨a₂, ⟨ha2P, ha2A, hs2_eq, hmin⟩, _⟩ := P.refineStep1_unique_enclosing hm2 hs2P
        have ha2_le : a₂.Subpat T p₂ :=
          hmin p₂ hp2 (Pattern.subpat_trans hs2 (T.maxSubpatArb_subpat hv2c))
        obtain ⟨a₁, ha1P, ha1_le, _, ha_cov_symm⟩ :=
          P.patternIso_map_subpat e.symm he_anc_symm hesub_symm hectxs_symm hectxh_symm ha2P ha2_le
        have ha_cov : ∀ u : {z // p₁.Covers T z}, a₁.Covers T u.1 ↔ a₂.Covers T (e u).1 :=
          fun u => by simpa using (ha_cov_symm (e u)).symm
        have hrt_p2 : p₂.Covers T s₂.root := ha2_le s₂.root (P.covers_of_mem_step1Anchors ha2A)
        have ha1_f : a₁.Covers T (e.symm ⟨s₂.root, hrt_p2⟩).1 :=
          (ha_cov_symm ⟨s₂.root, hrt_p2⟩).mp (P.covers_of_mem_step1Anchors ha2A)
        have hf_anc : (e.symm ⟨s₂.root, hrt_p2⟩).1 ∈ P.step1Anchors a₁ :=
          (he_anchor_any ha1P ha2P ha1_le ha2_le ha_cov (e.symm ⟨s₂.root, hrt_p2⟩) ha1_f).mpr
            (by simpa using ha2A)
        have hs1_eq : s₁ = T.maxSubpatArb a₁ (e.symm ⟨s₂.root, hrt_p2⟩).1 :=
          Pattern.covers_ext hs1v (T.maxSubpatArb_isValid ha1_f) fun x => by
            rw [T.maxSubpatArb_covers_iff ha1_f x]
            constructor
            · intro hx
              have hxp : p₁.Covers T x := T.maxSubpatArb_subpat hv1c x (hs1 x hx)
              have h1 := (hs_p_cov ⟨x, hxp⟩).mp hx
              rw [hs2_eq, T.maxSubpatArb_covers_iff (P.covers_of_mem_step1Anchors ha2A)] at h1
              exact ⟨by simpa using (he_anc_symm ⟨s₂.root, hrt_p2⟩ (e ⟨x, hxp⟩)).mp h1.1,
                (ha_cov ⟨x, hxp⟩).mpr h1.2⟩
            · rintro ⟨hanc, ha1x⟩
              have hxp : p₁.Covers T x := ha1_le x ha1x
              have h1 : s₂.Covers T (e ⟨x, hxp⟩).1 := by
                rw [hs2_eq, T.maxSubpatArb_covers_iff (P.covers_of_mem_step1Anchors ha2A)]
                exact ⟨(he_anc_symm ⟨s₂.root, hrt_p2⟩ (e ⟨x, hxp⟩)).mpr (by simpa using hanc),
                  (ha_cov ⟨x, hxp⟩).mp ha1x⟩
              exact (hs_p_cov ⟨x, hxp⟩).mpr h1
        exact P.mem_refineStep1_patterns.mpr
          (Or.inr ⟨a₁, ha1P, (e.symm ⟨s₂.root, hrt_p2⟩).1, hf_anc, hs1_eq⟩)
    exact P₁.patternIso_of_mem_transfer hr1v hr2v er her_ctx
      (fun x y i => hesucc ⟨x.1, ((hr1c x.1).mp x.2).2⟩ ⟨y.1, ((hr1c y.1).mp y.2).2⟩ i)
      (fun x a => helab ⟨x.1, ((hr1c x.1).mp x.2).2⟩ a)
      her_hole (fun hs1v hs2v hs1 hs2 hcov =>
        ⟨hp1_mem_fwd hs1v hs2v hs1 hs2 hcov, hp1_mem_bwd hs1v hs2v hs1 hs2 hcov⟩)
  -- Classify each `r ∈ P₁.patterns` by `(p, tag)` where `tag : Fin (W + 1)`
  let classify : {r : Pattern n // r ∈ P₁.patterns} →
      {p : Pattern n // p ∈ P.patterns} × Fin (W + 1) := fun r =>
    if hr : r.1 ∈ P.patterns then (⟨r.1, hr⟩, 0)
    else
      let hsp := (Classical.choose_spec (P.refineStep1_unique_enclosing r.2 hr)).1
      let p := Classical.choose (P.refineStep1_unique_enclosing r.2 hr)
      (⟨p, hsp.1⟩, ⟨ancRank p r.1.root + 1, Nat.succ_lt_succ (hancRank_lt hsp.1 hsp.2.1)⟩)
  have hcls : ∀ a b, P.PatternIso (classify a).1.1 (classify b).1.1 →
      (classify a).2 = (classify b).2 → P₁.PatternIso a.1 b.1 := by
    intro a b hiso htag
    by_cases ha : a.1 ∈ P.patterns <;> by_cases hb : b.1 ∈ P.patterns
    · simp only [classify, ha, hb, ↓reduceDIte] at hiso
      have hrt_anc : ∀ {p : Pattern n}, p ∈ P.patterns → p.root ∈ P.step1Anchors p := fun hp =>
        (P.mem_step1Anchors_iff_no_strict_cover hp (Pattern.covers_root (P.all_valid _ hp))).mpr
          fun ⟨q, hqP, hqlt, hqr, hne⟩ => hne (T.anc_antisymm (Pattern.anc_root_of_covers hqr)
            (Pattern.anc_root_of_covers (hqlt.1 q.root (Pattern.covers_root (P.all_valid q hqP)))))
      have hrt_rk : ∀ {p : Pattern n}, ancRank p p.root = 0 := fun {p} => by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u hu hlt
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp
            (Pattern.anc_root_of_covers (P.covers_of_mem_step1Anchors hu)) with rfl | hpa
        · exact T.dfsLt_irrefl _ hlt
        · exact T.dfsLt_irrefl p.root (T.dfsLt_trans (Or.inl hpa) hlt)
      rw [← T.maxSubpatArb_eq_self (P.all_valid a.1 ha),
        ← T.maxSubpatArb_eq_self (P.all_valid b.1 hb)]
      exact hiso_preserve ha hb hiso (hrt_anc ha) (hrt_anc hb) (hrt_rk.trans hrt_rk.symm)
    · simp only [classify, ha, hb, ↓reduceDIte] at htag
      have := congrArg Fin.val htag; dsimp at this; omega
    · simp only [classify, ha, hb, ↓reduceDIte] at htag
      have := congrArg Fin.val htag; dsimp at this; omega
    · simp only [classify, ha, hb, ↓reduceDIte] at hiso htag
      have hspa := (Classical.choose_spec (P.refineStep1_unique_enclosing a.2 ha)).1
      have hspb := (Classical.choose_spec (P.refineStep1_unique_enclosing b.2 hb)).1
      have hrk : ancRank (Classical.choose (P.refineStep1_unique_enclosing a.2 ha)) a.1.root =
          ancRank (Classical.choose (P.refineStep1_unique_enclosing b.2 hb)) b.1.root := by
        have := congrArg Fin.val htag; dsimp at this; omega
      rw [hspa.2.2.1, hspb.2.2.1]
      exact hiso_preserve hspa.1 hspb.1 hiso hspa.2.1 hspb.2.1 hrk
  have hcard := P₁.inequivCount_le_mul_of_classifier P classify hcls
  simpa [Fintype.card_fin] using hcard

/-! ### Step 2: Splitting height-1 context patterns (`refineStep2`) -/

/-- Step-2 addition predicate: `(v, v')` is added when there is `(v, w) ∈ P₁` with direct context
subpattern `(v', w) ⋖ (v, w)`, child edge `T.Edge v v'`, and `v ∈ ∂_{P₁}(v, w)`. -/
@[expose] def Step2Edge (P₁ : HierarchicalDef T) (v v' : Fin n) : Prop :=
  ∃ w, Pattern.context v w ∈ P₁.patterns ∧
    P₁.DirectSubpat (.context v' w) (.context v w) ∧
    T.Edge v v' ∧ v ∈ P₁.boundary (.context v w)

theorem step2Edge_iff (P₁ : HierarchicalDef T) (v v' : Fin n) :
    P₁.Step2Edge v v' ↔ ∃ w, Pattern.context v w ∈ P₁.patterns ∧
      P₁.DirectSubpat (.context v' w) (.context v w) ∧
      T.Edge v v' ∧ v ∈ P₁.boundary (.context v w) := by rfl

theorem step2Edge_covers_diff {v v' w : Fin n}
    (hv'w : T.ProperAnc v' w) (x : Fin n) :
    (Pattern.context v v').Covers T x ↔
      (Pattern.context v w).Covers T x ∧ ¬ (Pattern.context v' w).Covers T x := by
  constructor
  · rintro ⟨hvx, hnv'x⟩
    exact ⟨⟨hvx, fun hwx => hnv'x (T.anc_trans (T.properAnc_iff.mp hv'w).1 hwx)⟩,
      fun ⟨hv'x, _⟩ => hnv'x hv'x⟩
  · rintro ⟨⟨hvx, hnwx⟩, hnot⟩
    exact ⟨hvx, fun hv'x => hnot ⟨hv'x, hnwx⟩⟩

private noncomputable def step2Patterns (P₁ : HierarchicalDef T) : Finset (Pattern n) :=
  let _ := Classical.decPred fun p : Pattern n =>
    p ∈ P₁.patterns ∨ ∃ v v', p = .context v v' ∧ P₁.Step2Edge v v'
  Finset.univ.filter fun p => p ∈ P₁.patterns ∨ ∃ v v', p = .context v v' ∧ P₁.Step2Edge v v'

private theorem mem_step2Patterns (P₁ : HierarchicalDef T) {p : Pattern n} :
    p ∈ P₁.step2Patterns ↔
      p ∈ P₁.patterns ∨ ∃ v v', p = .context v v' ∧ P₁.Step2Edge v v' := by
  classical simp [step2Patterns]

/-- Step-2 refinement `P₁.refineStep2`: adds every context `(v, v')` with `P₁.Step2Edge v v'`. -/
noncomputable def refineStep2 (P₁ : HierarchicalDef T) : HierarchicalDef T where
  patterns := P₁.step2Patterns
  all_valid := fun p hp => by
    rcases (P₁.mem_step2Patterns).mp hp with h1 | ⟨v, v', rfl, _, _, _, hed, _⟩
    · exact P₁.all_valid p h1
    · exact Relation.TransGen.single hed
  root_mem := (P₁.mem_step2Patterns).mpr (Or.inl P₁.root_mem)
  well_nested := by
    -- Helper: compare `a = (v, v')` (from `p = (v, w)`) with any `s ∈ P₁`
    have hcmp : ∀ {v v' w : Fin n} {s : Pattern n},
        Pattern.context v w ∈ P₁.patterns →
        P₁.DirectSubpat (.context v' w) (.context v w) →
        T.Edge v v' → s ∈ P₁.patterns →
        (Pattern.context v v').Disjoint T s ∨ (Pattern.context v v').Subpat T s ∨
          s.Subpat T (Pattern.context v v') := by
      intro v v' w s hpw hdir hed hsP
      have hv'w : T.ProperAnc v' w := P₁.all_valid _ hdir.1
      have ha_sub : (Pattern.context v v').Subpat T (.context v w) := fun x hx =>
        ((step2Edge_covers_diff hv'w x).mp hx).1
      rcases P₁.well_nested (.context v w) hpw s hsP with hd | hle | hge
      · exact Or.inl fun x ⟨h1, h2⟩ => hd x ⟨ha_sub x h1, h2⟩
      · exact Or.inr (Or.inl (Pattern.subpat_trans ha_sub hle))
      · by_cases heq : s = .context v w
        · exact Or.inr (Or.inl (heq ▸ ha_sub))
        · obtain ⟨r, hrp, hsr⟩ := P₁.exists_directSubpat_of_strictSubpat hsP hpw ⟨hge, heq⟩
          by_cases hrq : r = .context v' w
          · left
            intro x ⟨h1, h2⟩
            exact ((step2Edge_covers_diff hv'w x).mp h1).2 (hrq ▸ hsr x h2)
          · right; right
            intro x hsx
            have hrx := hsr x hsx
            exact (step2Edge_covers_diff hv'w x).mpr
              ⟨hrp.2.2.1.1 x hrx, fun hqx => P₁.directSubpat_disjoint hrp hdir hrq x ⟨hrx, hqx⟩⟩
    intro r₁ hr1 r₂ hr2
    rcases (P₁.mem_step2Patterns).mp hr1 with h1 | ⟨v₁, v₁', rfl, w₁, hpw1, hdir1, hed1, hbd1⟩ <;>
    rcases (P₁.mem_step2Patterns).mp hr2 with h2 | ⟨v₂, v₂', rfl, w₂, hpw2, hdir2, hed2, hbd2⟩
    · exact P₁.well_nested r₁ h1 r₂ h2
    · rcases hcmp hpw2 hdir2 hed2 h1 with hd | hle | hge
      · exact Or.inl (Pattern.disjoint_symm hd)
      · exact Or.inr (Or.inr hle)
      · exact Or.inr (Or.inl hge)
    · exact hcmp hpw1 hdir1 hed1 h2
    · have ha1_sub : (Pattern.context v₁ v₁').Subpat T (.context v₁ w₁) := fun x hx =>
        ((step2Edge_covers_diff (P₁.all_valid _ hdir1.1) x).mp hx).1
      have ha2_sub : (Pattern.context v₂ v₂').Subpat T (.context v₂ w₂) := fun x hx =>
        ((step2Edge_covers_diff (P₁.all_valid _ hdir2.1) x).mp hx).1
      rcases P₁.well_nested (.context v₁ w₁) hpw1 (.context v₂ w₂) hpw2 with hd | hle | hge
      · exact Or.inl fun x ⟨h1, h2⟩ => hd x ⟨ha1_sub x h1, ha2_sub x h2⟩
      · by_cases heq : Pattern.context v₁ w₁ = .context v₂ w₂
        · injection heq with hv hw; subst hv; subst hw
          obtain ⟨i₁, h1⟩ := hed1; obtain ⟨i₂, h2⟩ := hed2
          have hv' : v₁' = v₂' := (T.first_child_unique h1 h2
            (T.properAnc_iff.mp (P₁.all_valid _ hdir1.1)).1
            (T.properAnc_iff.mp (P₁.all_valid _ hdir2.1)).1).2
          exact Or.inr (Or.inl (hv' ▸ Pattern.subpat_refl T _))
        · rcases hcmp hpw2 hdir2 hed2 hpw1 with hd2 | hle2 | hge2
          · exact Or.inl fun x ⟨h1, h2⟩ => hd2 x ⟨h2, ha1_sub x h1⟩
          · exfalso
            have hv2_in_1 : (Pattern.context v₁ w₁).Covers T v₂ :=
              hle2 v₂ (Pattern.covers_root (Relation.TransGen.single hed2))
            obtain ⟨r, hrp, h1r⟩ := P₁.exists_directSubpat_of_strictSubpat hpw1 hpw2 ⟨hle, heq⟩
            exact (P₁.mem_boundary.mp hbd2).2 r hrp (h1r v₂ hv2_in_1)
          · exact Or.inr (Or.inl (Pattern.subpat_trans ha1_sub hge2))
      · by_cases heq : Pattern.context v₂ w₂ = .context v₁ w₁
        · injection heq with hv hw; subst hv; subst hw
          obtain ⟨i₁, h1⟩ := hed1; obtain ⟨i₂, h2⟩ := hed2
          have hv' : v₁' = v₂' := (T.first_child_unique h1 h2
            (T.properAnc_iff.mp (P₁.all_valid _ hdir1.1)).1
            (T.properAnc_iff.mp (P₁.all_valid _ hdir2.1)).1).2
          exact Or.inr (Or.inl (hv' ▸ Pattern.subpat_refl T _))
        · rcases hcmp hpw1 hdir1 hed1 hpw2 with hd1 | hle1 | hge1
          · exact Or.inl fun x ⟨h1, h2⟩ => hd1 x ⟨h1, ha2_sub x h2⟩
          · exfalso
            have hv1_in_2 : (Pattern.context v₂ w₂).Covers T v₁ :=
              hle1 v₁ (Pattern.covers_root (Relation.TransGen.single hed1))
            obtain ⟨r, hrp, h2r⟩ := P₁.exists_directSubpat_of_strictSubpat hpw2 hpw1 ⟨hge, heq⟩
            exact (P₁.mem_boundary.mp hbd1).2 r hrp (h2r v₁ hv1_in_2)
          · exact Or.inr (Or.inr (Pattern.subpat_trans ha2_sub hge1))

theorem mem_refineStep2_patterns (P₁ : HierarchicalDef T) {p : Pattern n} :
    p ∈ P₁.refineStep2.patterns ↔
      p ∈ P₁.patterns ∨ ∃ v v', p = .context v v' ∧ P₁.Step2Edge v v' :=
  P₁.mem_step2Patterns

/-- For `r ∈ P₁.refineStep2.patterns \ P₁.patterns`, the enclosing `P₁`-pattern `p = (v, w)` is
unique (since `v ∈ ∂_{P₁}(p)`). -/
theorem refineStep2_unique_enclosing (P₁ : HierarchicalDef T) {r : Pattern n}
    (hr : r ∈ P₁.refineStep2.patterns) (hrn : r ∉ P₁.patterns) :
    ∃! p, ∃ v v' w, r = .context v v' ∧ p = .context v w ∧
      p ∈ P₁.patterns ∧ P₁.DirectSubpat (.context v' w) p ∧
      T.Edge v v' ∧ v ∈ P₁.boundary p := by
  obtain ⟨v, v', rfl, w, hpw, hdir, hed, hbd⟩ :=
    (P₁.mem_refineStep2_patterns.mp hr).resolve_left hrn
  refine ⟨.context v w, ⟨v, v', w, rfl, rfl, hpw, hdir, hed, hbd⟩, ?_⟩
  rintro p' ⟨v₂, v₂', w₂, heq, rfl, hpw2, _, _, hbd2⟩
  injection heq with hv _; subst hv
  exact P₁.boundary_unique hpw2 hpw hbd2 hbd

/-- Depth bound for Step 2: `P₁.refineStep2.depth ≤ 2 * P₁.depth + 1`. -/
theorem refineStep2_depth_le (P₁ : HierarchicalDef T) :
    P₁.refineStep2.depth ≤ 2 * P₁.depth + 1 := by
  classical
  let P₂ := P₁.refineStep2
  let rank : Pattern n → ℕ := fun r =>
    if hr : r ∈ P₁.patterns then 2 * P₁.patDepth r + 1
    else if hr2 : r ∈ P₂.patterns then
      2 * P₁.patDepth (Classical.choose (P₁.refineStep2_unique_enclosing hr2 hr))
    else 0
  have hmono : ∀ r₁ r₂, P₂.DirectSubpat r₁ r₂ → rank r₁ < rank r₂ := by
    intro r₁ r₂ hdir
    have hr1 := hdir.1; have hr2 := hdir.2.1
    by_cases h1 : r₁ ∈ P₁.patterns <;> by_cases h2 : r₂ ∈ P₁.patterns
    · simp only [rank, h1, h2, ↓reduceDIte]
      have := P₁.patDepth_lt_of_strictSubpat h1 h2 hdir.2.2.1; omega
    · simp only [rank, h1, h2, hr2, ↓reduceDIte]
      obtain ⟨v, v', w, hr2_eq, hp2_eq, hpw, hdw, _, _⟩ :=
        (Classical.choose_spec (P₁.refineStep2_unique_enclosing hr2 h2)).1
      set p₂ := Classical.choose (P₁.refineStep2_unique_enclosing hr2 h2)
      have hr2_sub : r₂.Subpat T p₂ := fun x hx => by
        rw [hp2_eq]; rw [hr2_eq] at hx
        exact ((step2Edge_covers_diff (P₁.all_valid _ hdw.1) x).mp hx).1
      have hr1_lt : r₁.StrictSubpat T p₂ :=
        Pattern.strictSubpat_trans (P₂.all_valid r₁ hr1) (P₂.all_valid r₂ hr2) hdir.2.2.1
          ⟨hr2_sub, fun h => h2 (h ▸ hpw)⟩
      have := P₁.patDepth_lt_of_strictSubpat h1 hpw hr1_lt; omega
    · simp only [rank, h1, hr1, h2, ↓reduceDIte]
      obtain ⟨v, v', w, hr1_eq, hp1_eq, hpw, hdw, hed, hbd⟩ :=
        (Classical.choose_spec (P₁.refineStep2_unique_enclosing hr1 h1)).1
      set p₁ := Classical.choose (P₁.refineStep2_unique_enclosing hr1 h1)
      have hp1_le : p₁.Subpat T r₂ := by
        rcases P₁.well_nested p₁ hpw r₂ h2 with hd | hle | hge
        · exact False.elim (hd v ⟨(P₁.mem_boundary.mp hbd).1,
            hdir.2.2.1.1 v (hr1_eq ▸ Pattern.covers_root (Relation.TransGen.single hed))⟩)
        · exact hle
        · by_cases heq : r₂ = p₁
          · exact heq ▸ Pattern.subpat_refl T p₁
          · exfalso
            obtain ⟨q, hqp, h2q⟩ := P₁.exists_directSubpat_of_strictSubpat h2 hpw ⟨hge, heq⟩
            exact (P₁.mem_boundary.mp hbd).2 q hqp
              (h2q v (hdir.2.2.1.1 v (hr1_eq ▸ Pattern.covers_root (Relation.TransGen.single hed))))
      by_cases heq : p₁ = r₂
      · rw [heq]; omega
      · have := P₁.patDepth_lt_of_strictSubpat hpw h2 ⟨hp1_le, heq⟩; omega
    · simp only [rank, h1, hr1, h2, hr2, ↓reduceDIte]
      obtain ⟨v₁, v₁', w₁, hr1_eq, hp1_eq, hpw1, hdw1, hed1, hbd1⟩ :=
        (Classical.choose_spec (P₁.refineStep2_unique_enclosing hr1 h1)).1
      obtain ⟨v₂, v₂', w₂, hr2_eq, hp2_eq, hpw2, hdw2, hed2, hbd2⟩ :=
        (Classical.choose_spec (P₁.refineStep2_unique_enclosing hr2 h2)).1
      set p₁ := Classical.choose (P₁.refineStep2_unique_enclosing hr1 h1)
      set p₂ := Classical.choose (P₁.refineStep2_unique_enclosing hr2 h2)
      have hr2_sub : r₂.Subpat T p₂ := fun x hx => by
        rw [hp2_eq]; rw [hr2_eq] at hx
        exact ((step2Edge_covers_diff (P₁.all_valid _ hdw2.1) x).mp hx).1
      have hp1_lt : p₁.StrictSubpat T p₂ := by
        have hv1_in_p2 : p₂.Covers T v₁ :=
          hr2_sub v₁
            (hdir.2.2.1.1 v₁ (hr1_eq ▸ Pattern.covers_root (Relation.TransGen.single hed1)))
        rcases P₁.well_nested p₁ hpw1 p₂ hpw2 with hd | hle | hge
        · exact False.elim (hd v₁ ⟨(P₁.mem_boundary.mp hbd1).1, hv1_in_p2⟩)
        · refine ⟨hle, fun heq => hdir.2.2.1.2 ?_⟩
          rw [hp1_eq, hp2_eq] at heq; injection heq with hv hw; subst hv; subst hw
          obtain ⟨i₁, hi1⟩ := hed1; obtain ⟨i₂, hi2⟩ := hed2
          have hv' := (T.first_child_unique hi1 hi2
            (T.properAnc_iff.mp (P₁.all_valid _ hdw1.1)).1
            (T.properAnc_iff.mp (P₁.all_valid _ hdw2.1)).1).2
          rw [hr1_eq, hr2_eq, hv']
        · exfalso
          by_cases heq : p₂ = p₁
          · rw [hp1_eq, hp2_eq] at heq; injection heq with hv hw; subst hv; subst hw
            obtain ⟨i₁, hi1⟩ := hed1; obtain ⟨i₂, hi2⟩ := hed2
            have hv' := (T.first_child_unique hi1 hi2
              (T.properAnc_iff.mp (P₁.all_valid _ hdw1.1)).1
              (T.properAnc_iff.mp (P₁.all_valid _ hdw2.1)).1).2
            exact hdir.2.2.1.2 (by rw [hr1_eq, hr2_eq, hv'])
          · obtain ⟨q, hqp, h2q⟩ := P₁.exists_directSubpat_of_strictSubpat hpw2 hpw1 ⟨hge, heq⟩
            exact (P₁.mem_boundary.mp hbd1).2 q hqp (h2q v₁ hv1_in_p2)
      have := P₁.patDepth_lt_of_strictSubpat hpw1 hpw2 hp1_lt; omega
  have hle := P₂.patDepth_le_of_rank rank hmono (.subtree T.root) P₂.root_mem
  simpa only [rank, P₁.root_mem, ↓reduceDIte, depth_eq_patDepth_root] using hle

/-- Inequivalent-pattern bound for Step 2: `P₁.refineStep2.inequivCount ≤ 2 * P₁.inequivCount`. -/
theorem refineStep2_inequivCount_le (P₁ : HierarchicalDef T) :
    P₁.refineStep2.inequivCount ≤ 2 * P₁.inequivCount := by
  classical
  let P₂ := P₁.refineStep2
  -- Key helper: any `P₁.PatternIso p₁ p₂` preserves `P₂`-subpattern membership inside `p₁`/`p₂`!
  have hstep2_transfer : ∀ {p₁ p₂ : Pattern n}, p₁ ∈ P₁.patterns → p₂ ∈ P₁.patterns →
      ∀ (e : {z // p₁.Covers T z} ≃ {z // p₂.Covers T z}),
      (∀ x y i, T.succ x.1 i = some y.1 ↔ T.succ (e x).1 i = some (e y).1) →
      (∀ x, (Pattern.subtree x.1 ∈ P₁.patterns ∧ (Pattern.subtree x.1).Subpat T p₁) ↔
        (Pattern.subtree (e x).1 ∈ P₁.patterns ∧ (Pattern.subtree (e x).1).Subpat T p₂)) →
      (∀ x y, (Pattern.context x.1 y.1 ∈ P₁.patterns ∧
          (Pattern.context x.1 y.1).Subpat T p₁) ↔
        (Pattern.context (e x).1 (e y).1 ∈ P₁.patterns ∧
          (Pattern.context (e x).1 (e y).1).Subpat T p₂)) →
      (∀ x, (∃ w₁, p₁ = .context p₁.root w₁ ∧ Pattern.context x.1 w₁ ∈ P₁.patterns ∧
          (Pattern.context x.1 w₁).Subpat T p₁) ↔
        (∃ w₂, p₂ = .context p₂.root w₂ ∧ Pattern.context (e x).1 w₂ ∈ P₁.patterns ∧
          (Pattern.context (e x).1 w₂).Subpat T p₂)) →
      ∀ {s₁ s₂ : Pattern n}, s₁.IsValid T → s₂.IsValid T →
        s₁.Subpat T p₁ → s₂.Subpat T p₂ →
        (∀ z : {u // p₁.Covers T u}, s₁.Covers T z.1 ↔ s₂.Covers T (e z).1) →
        (s₁ ∈ P₂.patterns → s₂ ∈ P₂.patterns) := by
    intro p₁ p₂ hp1 hp2 e hesucc hesub hectxs hectxh s₁ s₂ hs1v hs2v hs1 hs2 hcov hm1
    have he_anc := patternIso_preserves_anc e hesucc
    have he_anc_symm : ∀ x y : {z // p₂.Covers T z},
        T.Anc x.1 y.1 ↔ T.Anc (e.symm x).1 (e.symm y).1 := fun x y => by
      simpa using (he_anc (e.symm x) (e.symm y)).symm
    have hesub_symm : ∀ x : {z // p₂.Covers T z},
        (Pattern.subtree x.1 ∈ P₁.patterns ∧ (Pattern.subtree x.1).Subpat T p₂) ↔
        (Pattern.subtree (e.symm x).1 ∈ P₁.patterns ∧ (Pattern.subtree (e.symm x).1).Subpat T p₁) :=
      fun x => by simpa using (hesub (e.symm x)).symm
    have hectxs_symm : ∀ x y : {z // p₂.Covers T z},
        (Pattern.context x.1 y.1 ∈ P₁.patterns ∧ (Pattern.context x.1 y.1).Subpat T p₂) ↔
        (Pattern.context (e.symm x).1 (e.symm y).1 ∈ P₁.patterns ∧
          (Pattern.context (e.symm x).1 (e.symm y).1).Subpat T p₁) :=
      fun x y => by simpa using (hectxs (e.symm x) (e.symm y)).symm
    have hectxh_symm : ∀ x : {z // p₂.Covers T z},
        (∃ w₂, p₂ = .context p₂.root w₂ ∧ Pattern.context x.1 w₂ ∈ P₁.patterns ∧
          (Pattern.context x.1 w₂).Subpat T p₂) ↔
        (∃ w₁, p₁ = .context p₁.root w₁ ∧ Pattern.context (e.symm x).1 w₁ ∈ P₁.patterns ∧
          (Pattern.context (e.symm x).1 w₁).Subpat T p₁) :=
      fun x => by simpa using (hectxh (e.symm x)).symm
    by_cases hs1_1 : s₁ ∈ P₁.patterns
    · exact P₁.mem_refineStep2_patterns.mpr (Or.inl
        ((P₁.patternIso_mem_iff_of_cov e he_anc hesub hectxs hectxh
          hs1v hs2v hs1 hs2 hcov).mp hs1_1))
    · obtain ⟨a₁, ⟨v₁, v₁', w₁, hs1_eq, ha1_eq, ha1P, hdir1, hed1, hbd1⟩, _⟩ :=
        P₁.refineStep2_unique_enclosing hm1 hs1_1
      -- Show `a₁ ≤ p₁` (since `v₁ ∈ ∂_{P₁}(a₁)` and `v₁ ∈ V[s₁] ⊆ V[p₁]`)
      have hv1_p1 : p₁.Covers T v₁ :=
        hs1 v₁ (hs1_eq ▸ Pattern.covers_root (Relation.TransGen.single hed1))
      have ha1_le : a₁.Subpat T p₁ := by
        rcases P₁.well_nested a₁ ha1P p₁ hp1 with hd | hle | hge
        · exact False.elim (hd v₁ ⟨(P₁.mem_boundary.mp hbd1).1, hv1_p1⟩)
        · exact hle
        · by_cases heq : p₁ = a₁
          · exact heq ▸ Pattern.subpat_refl T a₁
          · exfalso
            obtain ⟨q, hqp, hpq⟩ := P₁.exists_directSubpat_of_strictSubpat hp1 ha1P ⟨hge, heq⟩
            exact (P₁.mem_boundary.mp hbd1).2 q hqp (hpq v₁ hv1_p1)
      -- Map `a₁` and `q₁ = (v₁', w₁)` forward via `e`!
      obtain ⟨a₂, ha2P, ha2_le, ha2_rt, ha_cov⟩ :=
        P₁.patternIso_map_subpat e he_anc hesub hectxs hectxh ha1P ha1_le
      have hq1_le : (Pattern.context v₁' w₁).Subpat T p₁ :=
        Pattern.subpat_trans hdir1.2.2.1.1 ha1_le
      obtain ⟨q₂, hq2P, hq2_le, hq2_rt, hq_cov⟩ :=
        P₁.patternIso_map_subpat e he_anc hesub hectxs hectxh hdir1.1 hq1_le
      have hv1'_p1 : p₁.Covers T v₁' :=
        hq1_le v₁' (Pattern.covers_root (P₁.all_valid _ hdir1.1))
      have ha2_eq_ctx : ∃ w₂, a₂ = .context (e ⟨v₁, hv1_p1⟩).1 w₂ ∧
          q₂ = .context (e ⟨v₁', hv1'_p1⟩).1 w₂ := by
        have hq2_lt_a2 : q₂.StrictSubpat T a₂ := by
          refine ⟨fun x hx => by
            have hxp : p₂.Covers T x := hq2_le x hx
            simpa using (ha_cov (e.symm ⟨x, hxp⟩)).mp (hdir1.2.2.1.1 _
              ((hq_cov (e.symm ⟨x, hxp⟩)).mpr (by simpa using hx))), fun heq => ?_⟩
          have h1 := (hq_cov ⟨v₁, hv1_p1⟩).mpr (heq ▸ (ha_cov ⟨v₁, hv1_p1⟩).mp
            (P₁.mem_boundary.mp hbd1).1)
          exact (P₁.mem_boundary.mp hbd1).2 _ hdir1 h1
        have ha2_v := P₁.all_valid a₂ ha2P
        have hq2_v := P₁.all_valid q₂ hq2P
        -- If `w₁ ∈ V[p₁]`, `hectxs` gives `a₂ = (e v₁, e w₁)` and `q₂ = (e v₁', e w₁)`.
        -- If `w₁ ∉ V[p₁]`, `hectxh` gives `p₂ = context p₂.root w₂`, `a₂ = (e v₁, w₂)`,
        -- `q₂ = (e v₁', w₂)`.
        by_cases hw1p : p₁.Covers T w₁
        · obtain ⟨hP_a, hsub_a⟩ :=
            (hectxs ⟨v₁, hv1_p1⟩ ⟨w₁, hw1p⟩).mp ⟨ha1_eq ▸ ha1P, ha1_eq ▸ ha1_le⟩
          obtain ⟨hP_q, hsub_q⟩ := (hectxs ⟨v₁', hv1'_p1⟩ ⟨w₁, hw1p⟩).mp ⟨hdir1.1, hq1_le⟩
          have ha2_e : a₂ = .context (e ⟨v₁, hv1_p1⟩).1 (e ⟨w₁, hw1p⟩).1 :=
            Pattern.covers_ext ha2_v (P₁.all_valid _ hP_a) fun x => by
              by_cases hxp : p₂.Covers T x
              · have h1 := ha_cov (e.symm ⟨x, hxp⟩); simp only [Equiv.apply_symm_apply] at h1
                rw [← h1, ha1_eq]
                exact and_congr (by simpa using he_anc ⟨v₁, hv1_p1⟩ (e.symm ⟨x, hxp⟩))
                  (not_congr (by simpa using he_anc ⟨w₁, hw1p⟩ (e.symm ⟨x, hxp⟩)))
              · exact ⟨fun h => False.elim (hxp (ha2_le x h)),
                  fun h => False.elim (hxp (hsub_a x h))⟩
          have hq2_e : q₂ = .context (e ⟨v₁', hv1'_p1⟩).1 (e ⟨w₁, hw1p⟩).1 :=
            Pattern.covers_ext hq2_v (P₁.all_valid _ hP_q) fun x => by
              by_cases hxp : p₂.Covers T x
              · have h1 := hq_cov (e.symm ⟨x, hxp⟩); simp only [Equiv.apply_symm_apply] at h1
                rw [← h1]
                exact and_congr (by simpa using he_anc ⟨v₁', hv1'_p1⟩ (e.symm ⟨x, hxp⟩))
                  (not_congr (by simpa using he_anc ⟨w₁, hw1p⟩ (e.symm ⟨x, hxp⟩)))
              · exact ⟨fun h => False.elim (hxp (hq2_le x h)),
                  fun h => False.elim (hxp (hsub_q x h))⟩
          exact ⟨(e ⟨w₁, hw1p⟩).1, ha2_e, hq2_e⟩
        · have hp1_eq := eq_context_of_hole_not_covers (P₁.all_valid _ (ha1_eq ▸ ha1P))
            (ha1_eq ▸ ha1_le) hw1p
          obtain ⟨w₂, hp2_eq, hP_a, hsub_a⟩ :=
            (hectxh ⟨v₁, hv1_p1⟩).mp ⟨w₁, hp1_eq, ha1_eq ▸ ha1P, ha1_eq ▸ ha1_le⟩
          obtain ⟨w₂', hp2_eq', hP_q, hsub_q⟩ :=
            (hectxh ⟨v₁', hv1'_p1⟩).mp ⟨w₁, hp1_eq, hdir1.1, hq1_le⟩
          have hw2_eq : w₂' = w₂ := by
            have := hp2_eq'.symm.trans hp2_eq; injection this
          subst w₂'
          have hnw1_of : ∀ y, p₁.Covers T y → ¬ T.Anc w₁ y := fun y hy => by
            rw [hp1_eq] at hy; exact hy.2
          have hnw2_of : ∀ y, p₂.Covers T y → ¬ T.Anc w₂ y := fun y hy => by
            rw [hp2_eq] at hy; exact hy.2
          have ha2_e : a₂ = .context (e ⟨v₁, hv1_p1⟩).1 w₂ :=
            Pattern.covers_ext ha2_v (P₁.all_valid _ hP_a) fun x => by
              by_cases hxp : p₂.Covers T x
              · have h1 := ha_cov (e.symm ⟨x, hxp⟩); simp only [Equiv.apply_symm_apply] at h1
                rw [← h1, ha1_eq]
                exact and_congr (by simpa using he_anc ⟨v₁, hv1_p1⟩ (e.symm ⟨x, hxp⟩))
                  (iff_of_true (hnw1_of _ (e.symm ⟨x, hxp⟩).2) (hnw2_of x hxp))
              · exact ⟨fun h => False.elim (hxp (ha2_le x h)),
                  fun h => False.elim (hxp (hsub_a x h))⟩
          have hq2_e : q₂ = .context (e ⟨v₁', hv1'_p1⟩).1 w₂ :=
            Pattern.covers_ext hq2_v (P₁.all_valid _ hP_q) fun x => by
              by_cases hxp : p₂.Covers T x
              · have h1 := hq_cov (e.symm ⟨x, hxp⟩); simp only [Equiv.apply_symm_apply] at h1
                rw [← h1]
                exact and_congr (by simpa using he_anc ⟨v₁', hv1'_p1⟩ (e.symm ⟨x, hxp⟩))
                  (iff_of_true (hnw1_of _ (e.symm ⟨x, hxp⟩).2) (hnw2_of x hxp))
              · exact ⟨fun h => False.elim (hxp (hq2_le x h)),
                  fun h => False.elim (hxp (hsub_q x h))⟩
          exact ⟨w₂, ha2_e, hq2_e⟩
      obtain ⟨w₂, ha2_eq, hq2_eq⟩ := ha2_eq_ctx
      have hed2 : T.Edge (e ⟨v₁, hv1_p1⟩).1 (e ⟨v₁', hv1'_p1⟩).1 := by
        obtain ⟨i, hi⟩ := hed1; exact ⟨i, (hesucc ⟨v₁, hv1_p1⟩ ⟨v₁', hv1'_p1⟩ i).mp hi⟩
      have hdir2 : P₁.DirectSubpat q₂ a₂ := by
        have hq2_lt : q₂.StrictSubpat T a₂ := by
          refine ⟨fun x hx => by
            have hxp : p₂.Covers T x := hq2_le x hx
            simpa using (ha_cov (e.symm ⟨x, hxp⟩)).mp (hdir1.2.2.1.1 _
              ((hq_cov (e.symm ⟨x, hxp⟩)).mpr (by simpa using hx))), fun heq => ?_⟩
          have h1 := (hq_cov ⟨v₁, hv1_p1⟩).mpr (heq ▸ (ha_cov ⟨v₁, hv1_p1⟩).mp
            (P₁.mem_boundary.mp hbd1).1)
          exact (P₁.mem_boundary.mp hbd1).2 _ hdir1 h1
        refine ⟨hq2P, ha2P, hq2_lt, fun t₂ ht2P hq2t ht2a => ?_⟩
        obtain ⟨t₁, ht1P, ht1_le, _, ht_cov⟩ :=
          P₁.patternIso_map_subpat e.symm he_anc_symm hesub_symm hectxs_symm hectxh_symm ht2P
            (Pattern.subpat_trans ht2a.1 ha2_le)
        have hq1_lt : (Pattern.context v₁' w₁).StrictSubpat T t₁ := by
          refine ⟨fun x hx => by
            have hxp : p₁.Covers T x := hq1_le x hx
            simpa using (ht_cov (e ⟨x, hxp⟩)).mp (hq2t.1 _ ((hq_cov ⟨x, hxp⟩).mp hx)),
            fun heq => hq2t.2 (Pattern.covers_ext (P₁.all_valid q₂ hq2P) (P₁.all_valid t₂ ht2P)
              fun x => by
                by_cases hxp : p₂.Covers T x
                · have h1 := hq_cov (e.symm ⟨x, hxp⟩); have h2 := ht_cov ⟨x, hxp⟩
                  simp only [Equiv.apply_symm_apply] at h1; rw [heq] at h1
                  exact h1.symm.trans h2.symm
                · exact ⟨fun h => False.elim (hxp (hq2_le x h)),
                    fun h => False.elim (hxp (ha2_le x (ht2a.1 x h)))⟩)⟩
        have ht1_lt : t₁.StrictSubpat T a₁ := by
          refine ⟨fun x hx => by
            have hxp : p₁.Covers T x := ht1_le x hx
            exact (ha_cov ⟨x, hxp⟩).mpr (ht2a.1 _ ((ht_cov (e ⟨x, hxp⟩)).mpr (by simpa using hx))),
            fun heq => ht2a.2 (Pattern.covers_ext (P₁.all_valid t₂ ht2P) (P₁.all_valid a₂ ha2P)
              fun x => by
                by_cases hxp : p₂.Covers T x
                · have h1 := ha_cov (e.symm ⟨x, hxp⟩); have h2 := ht_cov ⟨x, hxp⟩
                  simp only [Equiv.apply_symm_apply] at h1; rw [← heq] at h1; exact h2.trans h1
                · exact ⟨fun h => False.elim (hxp (ha2_le x (ht2a.1 x h))),
                    fun h => False.elim (hxp (ha2_le x h))⟩)⟩
        exact hdir1.2.2.2 t₁ ht1P hq1_lt ht1_lt
      have hbd2 : (e ⟨v₁, hv1_p1⟩).1 ∈ P₁.boundary a₂ := by
        refine P₁.mem_boundary.mpr ⟨(ha_cov ⟨v₁, hv1_p1⟩).mp (P₁.mem_boundary.mp hbd1).1,
          fun t₂ ht2a ht2v => ?_⟩
        obtain ⟨t₁, ht1P, ht1_le, _, ht_cov⟩ :=
          P₁.patternIso_map_subpat e.symm he_anc_symm hesub_symm hectxs_symm hectxh_symm ht2a.1
            (Pattern.subpat_trans ht2a.2.2.1.1 ha2_le)
        have ht1_lt : t₁.StrictSubpat T a₁ := by
          refine ⟨fun x hx => by
            have hxp : p₁.Covers T x := ht1_le x hx
            exact (ha_cov ⟨x, hxp⟩).mpr (ht2a.2.2.1.1 _
              ((ht_cov (e ⟨x, hxp⟩)).mpr (by simpa using hx))),
            fun heq => ht2a.2.2.1.2 (Pattern.covers_ext (P₁.all_valid t₂ ht2a.1)
              (P₁.all_valid a₂ ha2P) fun x => by
                by_cases hxp : p₂.Covers T x
                · have h1 := ha_cov (e.symm ⟨x, hxp⟩); have h2 := ht_cov ⟨x, hxp⟩
                  simp only [Equiv.apply_symm_apply] at h1; rw [← heq] at h1; exact h2.trans h1
                · exact ⟨fun h => False.elim (hxp (ha2_le x (ht2a.2.2.1.1 x h))),
                    fun h => False.elim (hxp (ha2_le x h))⟩)⟩
        obtain ⟨r₁', hr1'a, ht1r⟩ := P₁.exists_directSubpat_of_strictSubpat ht1P ha1P ht1_lt
        exact (P₁.mem_boundary.mp hbd1).2 r₁' hr1'a
          (ht1r v₁ (by simpa using (ht_cov (e ⟨v₁, hv1_p1⟩)).mp ht2v))
      have hs2_eq : s₂ = .context (e ⟨v₁, hv1_p1⟩).1 (e ⟨v₁', hv1'_p1⟩).1 :=
        Pattern.covers_ext hs2v (Relation.TransGen.single hed2) fun x => by
          have hq2v' : T.ProperAnc (e ⟨v₁', hv1'_p1⟩).1 w₂ :=
            P₁.all_valid (.context (e ⟨v₁', hv1'_p1⟩).1 w₂) (hq2_eq ▸ hq2P)
          rw [step2Edge_covers_diff hq2v', ← ha2_eq, ← hq2_eq]
          by_cases hxp : p₂.Covers T x
          · have h1 := hcov (e.symm ⟨x, hxp⟩); have h2 := ha_cov (e.symm ⟨x, hxp⟩)
            have h3 := hq_cov (e.symm ⟨x, hxp⟩)
            simp only [Equiv.apply_symm_apply] at h1 h2 h3
            rw [← h1, ← h2, ← h3, hs1_eq, ha1_eq]
            exact step2Edge_covers_diff (P₁.all_valid _ hdir1.1) _
          · exact ⟨fun h => False.elim (hxp (hs2 x h)), fun ⟨h, _⟩ => False.elim (hxp (ha2_le x h))⟩
      exact P₁.mem_refineStep2_patterns.mpr
        (Or.inr ⟨(e ⟨v₁, hv1_p1⟩).1, (e ⟨v₁', hv1'_p1⟩).1, hs2_eq, w₂,
          ha2_eq ▸ ha2P, ha2_eq ▸ hq2_eq ▸ hdir2, hed2, ha2_eq ▸ hbd2⟩)
  -- Classify each `r ∈ P₂.patterns` by `(enclosing P₁-pattern, isAdded : Bool)`!
  let classify : {r : Pattern n // r ∈ P₂.patterns} →
      {p : Pattern n // p ∈ P₁.patterns} × Bool := fun r =>
    if hr : r.1 ∈ P₁.patterns then (⟨r.1, hr⟩, false)
    else
      let p := Classical.choose (P₁.refineStep2_unique_enclosing r.2 hr)
      have hp : p ∈ P₁.patterns := by
        obtain ⟨_, _, _, _, _, hpw, _, _, _⟩ :=
          (Classical.choose_spec (P₁.refineStep2_unique_enclosing r.2 hr)).1
        exact hpw
      (⟨p, hp⟩, true)
  have hcls : ∀ a b, P₁.PatternIso (classify a).1.1 (classify b).1.1 →
      (classify a).2 = (classify b).2 → P₂.PatternIso a.1 b.1 := by
    intro a b hiso htag
    by_cases ha : a.1 ∈ P₁.patterns <;> by_cases hb : b.1 ∈ P₁.patterns
    · simp only [classify, ha, hb, ↓reduceDIte] at hiso
      obtain ⟨e, hctx, hsucc, hlab, hhole, hsub, hctxs, hctxh⟩ := hiso
      have hsub_s : ∀ x : {z // b.1.Covers T z},
          (Pattern.subtree x.1 ∈ P₁.patterns ∧ (Pattern.subtree x.1).Subpat T b.1) ↔
          (Pattern.subtree (e.symm x).1 ∈ P₁.patterns ∧
            (Pattern.subtree (e.symm x).1).Subpat T a.1) :=
        fun x => by simpa using (hsub (e.symm x)).symm
      have hctxs_s : ∀ x y : {z // b.1.Covers T z},
          (Pattern.context x.1 y.1 ∈ P₁.patterns ∧ (Pattern.context x.1 y.1).Subpat T b.1) ↔
          (Pattern.context (e.symm x).1 (e.symm y).1 ∈ P₁.patterns ∧
            (Pattern.context (e.symm x).1 (e.symm y).1).Subpat T a.1) :=
        fun x y => by simpa using (hctxs (e.symm x) (e.symm y)).symm
      have hctxh_s : ∀ x : {z // b.1.Covers T z},
          (∃ w₂, b.1 = .context b.1.root w₂ ∧ Pattern.context x.1 w₂ ∈ P₁.patterns ∧
            (Pattern.context x.1 w₂).Subpat T b.1) ↔
          (∃ w₁, a.1 = .context a.1.root w₁ ∧ Pattern.context (e.symm x).1 w₁ ∈ P₁.patterns ∧
            (Pattern.context (e.symm x).1 w₁).Subpat T a.1) :=
        fun x => by simpa using (hctxh (e.symm x)).symm
      exact P₂.patternIso_of_mem_transfer (P₁.all_valid a.1 ha) (P₁.all_valid b.1 hb) e
        hctx hsucc hlab hhole fun hs1v hs2v hs1 hs2 hcov =>
          ⟨hstep2_transfer ha hb e hsucc hsub hctxs hctxh hs1v hs2v hs1 hs2 hcov,
           hstep2_transfer hb ha e.symm (fun x y i => by
             simpa using (hsucc (e.symm x) (e.symm y) i).symm) hsub_s hctxs_s hctxh_s
             hs2v hs1v hs2 hs1 (fun z => by simpa using (hcov (e.symm z)).symm)⟩
    · simp only [classify, ha, hb, ↓reduceDIte] at htag; cases htag
    · simp only [classify, ha, hb, ↓reduceDIte] at htag; cases htag
    · simp only [classify, ha, hb, ↓reduceDIte] at hiso
      obtain ⟨v₁, v₁', w₁, ha_eq, hp1_eq, hp1P, hdir1, hed1, hbd1⟩ :=
        (Classical.choose_spec (P₁.refineStep2_unique_enclosing a.2 ha)).1
      obtain ⟨v₂, v₂', w₂, hb_eq, hp2_eq, hp2P, hdir2, hed2, hbd2⟩ :=
        (Classical.choose_spec (P₁.refineStep2_unique_enclosing b.2 hb)).1
      set p₁ := Classical.choose (P₁.refineStep2_unique_enclosing a.2 ha)
      set p₂ := Classical.choose (P₁.refineStep2_unique_enclosing b.2 hb)
      obtain ⟨e, hctx, hsucc, hlab, hhole, hsub, hctxs, hctxh⟩ := hiso
      have he_anc := patternIso_preserves_anc e hsucc
      have hp1v := P₁.all_valid p₁ hp1P
      have hp2v := P₁.all_valid p₂ hp2P
      have hp1_rt : p₁.root = v₁ := by rw [hp1_eq]; rfl
      have hp2_rt : p₂.root = v₂ := by rw [hp2_eq]; rfl
      have he_rt : (e ⟨v₁, (P₁.mem_boundary.mp hbd1).1⟩).1 = v₂ := by
        have h1 : T.Anc v₂ (e ⟨v₁, (P₁.mem_boundary.mp hbd1).1⟩).1 :=
          hp2_rt ▸ Pattern.anc_root_of_covers (e ⟨v₁, (P₁.mem_boundary.mp hbd1).1⟩).2
        have h2 : T.Anc (e ⟨v₁, (P₁.mem_boundary.mp hbd1).1⟩).1 v₂ := by
          have hrt1 : T.Anc v₁ (e.symm ⟨v₂, (P₁.mem_boundary.mp hbd2).1⟩).1 :=
            hp1_rt ▸ Pattern.anc_root_of_covers (e.symm ⟨v₂, (P₁.mem_boundary.mp hbd2).1⟩).2
          simpa using (he_anc ⟨v₁, (P₁.mem_boundary.mp hbd1).1⟩
            (e.symm ⟨v₂, (P₁.mem_boundary.mp hbd2).1⟩)).mp hrt1
        exact T.anc_antisymm h2 h1
      -- Show `e` maps `V[(v₁', w₁)]` onto `V[(v₂', w₂)]`, hence `V[a.1]` onto `V[b.1]`!
      have hv1'_p1 : p₁.Covers T v₁' :=
        hdir1.2.2.1.1 v₁' (Pattern.covers_root (P₁.all_valid _ hdir1.1))
      have hv2'_p2 : p₂.Covers T v₂' :=
        hdir2.2.2.1.1 v₂' (Pattern.covers_root (P₁.all_valid _ hdir2.1))
      have he_v1' : (e ⟨v₁', hv1'_p1⟩).1 = v₂' := by
        obtain ⟨⟨u₁, j₁⟩, ⟨hu1c, hsu1⟩, _⟩ :=
          Pattern.exists_unique_holeEdge (P₁.all_valid _ hdir1.1)
        have hu1_p1 : p₁.Covers T u₁ := hdir1.2.2.1.1 u₁ hu1c
        have hu1_hole : p₁.HoleEdge T u₁ j₁ := by rw [hp1_eq]; exact hsu1
        have hu2_hole : p₂.HoleEdge T (e ⟨u₁, hu1_p1⟩).1 j₁ :=
          (hhole ⟨u₁, hu1_p1⟩ j₁).mp hu1_hole
        have hhole2 : ∀ y, p₂.HoleEdge T y j₁ ↔ T.succ y j₁ = some w₂ := fun y => by
          rw [hp2_eq]; rfl
        have hu2_su : T.succ (e ⟨u₁, hu1_p1⟩).1 j₁ = some w₂ := (hhole2 _).mp hu2_hole
        have hv1'_anc_u1 : T.Anc v₁' u₁ := hu1c.1
        have he_anc_u2 : T.Anc (e ⟨v₁', hv1'_p1⟩).1 (e ⟨u₁, hu1_p1⟩).1 :=
          (he_anc ⟨v₁', hv1'_p1⟩ ⟨u₁, hu1_p1⟩).mp hv1'_anc_u1
        obtain ⟨i₁, hi1⟩ := hed1
        obtain ⟨i₂, hi2⟩ := hed2
        have he_edge : T.succ v₂ i₁ = some (e ⟨v₁', hv1'_p1⟩).1 :=
          he_rt ▸ (hsucc ⟨v₁, (P₁.mem_boundary.mp hbd1).1⟩ ⟨v₁', hv1'_p1⟩ i₁).mp hi1
        exact (T.first_child_unique he_edge hi2
          (T.anc_trans he_anc_u2 (Relation.ReflTransGen.single ⟨j₁, hu2_su⟩))
          (T.properAnc_iff.mp (P₁.all_valid _ hdir2.1)).1).2
      have hnw1_of : ∀ y, p₁.Covers T y → ¬ T.Anc w₁ y := fun y hy => by
        rw [hp1_eq] at hy; exact hy.2
      have hnw2_of : ∀ y, p₂.Covers T y → ¬ T.Anc w₂ y := fun y hy => by
        rw [hp2_eq] at hy; exact hy.2
      have he_a : ∀ z : {u // p₁.Covers T u}, a.1.Covers T z.1 ↔ b.1.Covers T (e z).1 := fun z => by
        rw [ha_eq, hb_eq, step2Edge_covers_diff (P₁.all_valid _ hdir1.1),
          step2Edge_covers_diff (P₁.all_valid _ hdir2.1)]
        have hp1z : (Pattern.context v₁ w₁).Covers T z.1 := by rw [← hp1_eq]; exact z.2
        have hp2z : (Pattern.context v₂ w₂).Covers T (e z).1 := by rw [← hp2_eq]; exact (e z).2
        simp only [hp1z, hp2z, true_and]
        have hanc : T.Anc v₁' z.1 ↔ T.Anc v₂' (e z).1 := by
          have h := he_anc ⟨v₁', hv1'_p1⟩ z; rwa [he_v1'] at h
        exact not_congr (and_congr hanc (iff_of_true (hnw1_of z.1 z.2) (hnw2_of (e z).1 (e z).2)))
      have ha_sub_p1 : a.1.Subpat T p₁ := fun x hx => by
        rw [hp1_eq]; rw [ha_eq] at hx
        exact ((step2Edge_covers_diff (P₁.all_valid _ hdir1.1) x).mp hx).1
      have hb_sub_p2 : b.1.Subpat T p₂ := fun x hx => by
        rw [hp2_eq]; rw [hb_eq] at hx
        exact ((step2Edge_covers_diff (P₁.all_valid _ hdir2.1) x).mp hx).1
      let ea : {x // a.1.Covers T x} ≃ {x // b.1.Covers T x} :=
        { toFun := fun x => ⟨(e ⟨x.1, ha_sub_p1 x.1 x.2⟩).1, (he_a ⟨x.1, ha_sub_p1 x.1 x.2⟩).mp x.2⟩
          invFun := fun y => ⟨(e.symm ⟨y.1, hb_sub_p2 y.1 y.2⟩).1,
            (he_a (e.symm ⟨y.1, hb_sub_p2 y.1 y.2⟩)).mpr (by simpa using y.2)⟩
          left_inv := fun x => Subtype.ext (by simp)
          right_inv := fun y => Subtype.ext (by simp) }
      have hea_hole : ∀ (x : {u // a.1.Covers T u}) i,
          a.1.HoleEdge T x.1 i ↔ b.1.HoleEdge T (ea x).1 i := fun x i => by
        have h1 : ∀ u, a.1.HoleEdge T u i ↔ T.succ u i = some v₁' := fun u => by rw [ha_eq]; rfl
        have h2 : ∀ u, b.1.HoleEdge T u i ↔ T.succ u i = some v₂' := fun u => by rw [hb_eq]; rfl
        rw [h1, h2]
        change T.succ x.1 i = some v₁' ↔ T.succ (e ⟨x.1, ha_sub_p1 x.1 x.2⟩).1 i = some v₂'
        rw [← he_v1']
        exact hsucc ⟨x.1, ha_sub_p1 x.1 x.2⟩ ⟨v₁', hv1'_p1⟩ i
      have hsub_s : ∀ x : {z // p₂.Covers T z},
          (Pattern.subtree x.1 ∈ P₁.patterns ∧ (Pattern.subtree x.1).Subpat T p₂) ↔
          (Pattern.subtree (e.symm x).1 ∈ P₁.patterns ∧
            (Pattern.subtree (e.symm x).1).Subpat T p₁) :=
        fun x => by simpa using (hsub (e.symm x)).symm
      have hctxs_s : ∀ x y : {z // p₂.Covers T z},
          (Pattern.context x.1 y.1 ∈ P₁.patterns ∧ (Pattern.context x.1 y.1).Subpat T p₂) ↔
          (Pattern.context (e.symm x).1 (e.symm y).1 ∈ P₁.patterns ∧
            (Pattern.context (e.symm x).1 (e.symm y).1).Subpat T p₁) :=
        fun x y => by simpa using (hctxs (e.symm x) (e.symm y)).symm
      have hctxh_s : ∀ x : {z // p₂.Covers T z},
          (∃ w₂', p₂ = .context p₂.root w₂' ∧ Pattern.context x.1 w₂' ∈ P₁.patterns ∧
            (Pattern.context x.1 w₂').Subpat T p₂) ↔
          (∃ w₁', p₁ = .context p₁.root w₁' ∧ Pattern.context (e.symm x).1 w₁' ∈ P₁.patterns ∧
            (Pattern.context (e.symm x).1 w₁').Subpat T p₁) :=
        fun x => by simpa using (hctxh (e.symm x)).symm
      exact P₂.patternIso_of_mem_transfer (P₂.all_valid a.1 a.2) (P₂.all_valid b.1 b.2) ea
        (by rw [ha_eq, hb_eq]; rfl)
        (fun x y i => hsucc ⟨x.1, ha_sub_p1 x.1 x.2⟩ ⟨y.1, ha_sub_p1 y.1 y.2⟩ i)
        (fun x l => hlab ⟨x.1, ha_sub_p1 x.1 x.2⟩ l)
        hea_hole fun {s₁ s₂} hs1v hs2v hs1 hs2 hcov => by
          have hcov_p : ∀ z : {u // p₁.Covers T u}, s₁.Covers T z.1 ↔ s₂.Covers T (e z).1 :=
            fun z => by
              by_cases hz : a.1.Covers T z.1
              · exact hcov ⟨z.1, hz⟩
              · have hz2 : ¬ b.1.Covers T (e z).1 := mt (he_a z).mpr hz
                exact ⟨fun h => False.elim (hz (hs1 z.1 h)), fun h => False.elim (hz2 (hs2 _ h))⟩
          exact ⟨hstep2_transfer hp1P hp2P e hsucc hsub hctxs hctxh hs1v hs2v
              (Pattern.subpat_trans hs1 ha_sub_p1) (Pattern.subpat_trans hs2 hb_sub_p2) hcov_p,
            hstep2_transfer hp2P hp1P e.symm (fun x y i => by
              simpa using (hsucc (e.symm x) (e.symm y) i).symm) hsub_s hctxs_s hctxh_s
              hs2v hs1v (Pattern.subpat_trans hs2 hb_sub_p2) (Pattern.subpat_trans hs1 ha_sub_p1)
              (fun z => by simpa using (hcov_p (e.symm z)).symm)⟩
  have hcard := P₂.inequivCount_le_mul_of_classifier P₁ classify hcls
  simpa [Fintype.card_bool] using hcard

/-! ### Combined two-step normal-form refinement `toNormalForm` -/

/-- Normal-form refinement `P.toNormalForm := P.refineStep1.refineStep2` (Section 4.4). -/
@[expose] noncomputable def toNormalForm (P : HierarchicalDef T) : HierarchicalDef T :=
  P.refineStep1.refineStep2

/-- `P.toNormalForm` is in normal form (every pattern is Type 1 or Type 2). -/
theorem toNormalForm_isNormalForm (P : HierarchicalDef T) : P.toNormalForm.IsNormalForm := by
  unfold toNormalForm
  set P₁ := P.refineStep1
  set P₂ := P₁.refineStep2
  intro r hr
  have hrv := P₂.all_valid r hr
  by_cases hr1 : r ∈ P₁.patterns
  · -- `r ∈ P₁`: examine its Step-1 structure!
    rcases P.refineStep1_structure hr1 with ⟨hbd1, hsub1⟩ | ⟨p₁, p₂, hne, hdir1, hbd1⟩ |
        ⟨v, w, v', rfl, hdir_vw, hed, hbd1, hdir_all⟩
    · -- Case 1: `r` was already Type 1 in `P₁` → still Type 1 in `P₂`!
      have hno_new : ∀ s ∈ P₂.patterns, s ∉ P₁.patterns → s.StrictSubpat T r →
          ∃ q, P₁.DirectSubpat q r ∧ s.Subpat T q := by
        intro s hsP hsn hslt
        obtain ⟨p, ⟨vs, vs', ws, hs_eq, hp_eq, hp1P, hdw_s, hed_s, hbd_s⟩, _⟩ :=
          P₁.refineStep2_unique_enclosing hsP hsn
        have hvs_in_r : r.Covers T vs :=
          hslt.1 vs (hs_eq ▸ Pattern.covers_root (Relation.TransGen.single hed_s))
        have hp_le_r : p.Subpat T r := by
          rcases P₁.well_nested p hp1P r hr1 with hd | hle | hge
          · exact False.elim (hd vs ⟨(P₁.mem_boundary.mp hbd_s).1, hvs_in_r⟩)
          · exact hle
          · by_cases heq : r = p
            · exact heq ▸ Pattern.subpat_refl T p
            · exfalso
              obtain ⟨q, hqp, hrq⟩ := P₁.exists_directSubpat_of_strictSubpat hr1 hp1P ⟨hge, heq⟩
              exact (P₁.mem_boundary.mp hbd_s).2 q hqp (hrq vs hvs_in_r)
        have hp_ne_r : p ≠ r := by
          rintro rfl
          have := hsub1 _ hdw_s
          simp [Pattern.isContext_context] at this
        obtain ⟨q, hqr, hpq⟩ := P₁.exists_directSubpat_of_strictSubpat hp1P hr1 ⟨hp_le_r, hp_ne_r⟩
        refine ⟨q, hqr, fun x hsx => hpq x ?_⟩
        rw [hp_eq]; rw [hs_eq] at hsx
        exact ((step2Edge_covers_diff (P₁.all_valid _ hdw_s.1) x).mp hsx).1
      have hdir_eq : ∀ q, P₂.DirectSubpat q r ↔ P₁.DirectSubpat q r := fun q => by
        constructor
        · intro hqr
          by_cases hq1 : q ∈ P₁.patterns
          · exact ⟨hq1, hr1, hqr.2.2.1, fun s hs1 hqs hsr =>
              hqr.2.2.2 s (P₁.mem_refineStep2_patterns.mpr (Or.inl hs1)) hqs hsr⟩
          · obtain ⟨q', hq'r, hqq'⟩ := hno_new q hqr.1 hq1 hqr.2.2.1
            exact False.elim (hqr.2.2.2 q' (P₁.mem_refineStep2_patterns.mpr (Or.inl hq'r.1))
              ⟨hqq', fun h => hq1 (h ▸ hq'r.1)⟩ hq'r.2.2.1)
        · intro hqr
          refine ⟨P₁.mem_refineStep2_patterns.mpr (Or.inl hqr.1), hr, hqr.2.2.1,
            fun s hsP hqs hsr => ?_⟩
          by_cases hs1 : s ∈ P₁.patterns
          · exact hqr.2.2.2 s hs1 hqs hsr
          · obtain ⟨q', hq'r, hsq'⟩ := hno_new s hsP hs1 hsr
            have hq'q : q' = q := by
              by_contra hne
              exact P₁.directSubpat_disjoint hqr hq'r (Ne.symm hne) q.root
                ⟨Pattern.covers_root (P₁.all_valid q hqr.1),
                  hsq' q.root (hqs.1 q.root (Pattern.covers_root (P₁.all_valid q hqr.1)))⟩
            exact hqs.2 (Pattern.subpat_antisymm (P₁.all_valid q hqr.1) (P₂.all_valid s hsP)
              hqs.1 (hq'q ▸ hsq'))
      left
      refine ⟨?_, fun q hqr => hsub1 q ((hdir_eq q).mp hqr)⟩
      rw [← hbd1]; ext x; simp only [HierarchicalDef.mem_boundary, hdir_eq]; rfl
    · -- Case 2: `r` was already Type 2 in `P₁` → still Type 2 in `P₂`!
      have hno_new : ∀ s ∈ P₂.patterns, s ∉ P₁.patterns → s.StrictSubpat T r →
          ∃ q, P₁.DirectSubpat q r ∧ s.Subpat T q := by
        intro s hsP hsn hslt
        obtain ⟨p, ⟨vs, vs', ws, hs_eq, hp_eq, hp1P, hdw_s, hed_s, hbd_s⟩, _⟩ :=
          P₁.refineStep2_unique_enclosing hsP hsn
        have hvs_in_r : r.Covers T vs :=
          hslt.1 vs (hs_eq ▸ Pattern.covers_root (Relation.TransGen.single hed_s))
        have hp_le_r : p.Subpat T r := by
          rcases P₁.well_nested p hp1P r hr1 with hd | hle | hge
          · exact False.elim (hd vs ⟨(P₁.mem_boundary.mp hbd_s).1, hvs_in_r⟩)
          · exact hle
          · by_cases heq : r = p
            · exact heq ▸ Pattern.subpat_refl T p
            · exfalso
              obtain ⟨q, hqp, hrq⟩ := P₁.exists_directSubpat_of_strictSubpat hr1 hp1P ⟨hge, heq⟩
              exact (P₁.mem_boundary.mp hbd_s).2 q hqp (hrq vs hvs_in_r)
        have hp_ne_r : p ≠ r := by
          rintro rfl
          rw [hbd1] at hbd_s; exact Finset.notMem_empty _ hbd_s
        obtain ⟨q, hqr, hpq⟩ := P₁.exists_directSubpat_of_strictSubpat hp1P hr1 ⟨hp_le_r, hp_ne_r⟩
        exact ⟨q, hqr, fun x hsx => hpq x (hp_eq ▸ ((step2Edge_covers_diff
          (P₁.all_valid _ hdw_s.1) x).mp (hs_eq ▸ hsx)).1)⟩
      have hdir_eq : ∀ q, P₂.DirectSubpat q r ↔ P₁.DirectSubpat q r := fun q => by
        constructor
        · intro hqr
          by_cases hq1 : q ∈ P₁.patterns
          · exact ⟨hq1, hr1, hqr.2.2.1, fun s hs1 hqs hsr =>
              hqr.2.2.2 s (P₁.mem_refineStep2_patterns.mpr (Or.inl hs1)) hqs hsr⟩
          · obtain ⟨q', hq'r, hqq'⟩ := hno_new q hqr.1 hq1 hqr.2.2.1
            exact False.elim (hqr.2.2.2 q' (P₁.mem_refineStep2_patterns.mpr (Or.inl hq'r.1))
              ⟨hqq', fun h => hq1 (h ▸ hq'r.1)⟩ hq'r.2.2.1)
        · intro hqr
          refine ⟨P₁.mem_refineStep2_patterns.mpr (Or.inl hqr.1), hr, hqr.2.2.1,
            fun s hsP hqs hsr => ?_⟩
          by_cases hs1 : s ∈ P₁.patterns
          · exact hqr.2.2.2 s hs1 hqs hsr
          · obtain ⟨q', hq'r, hsq'⟩ := hno_new s hsP hs1 hsr
            have hq'q : q' = q := by
              by_contra hne
              exact P₁.directSubpat_disjoint hqr hq'r (Ne.symm hne) q.root
                ⟨Pattern.covers_root (P₁.all_valid q hqr.1),
                  hsq' q.root (hqs.1 q.root (Pattern.covers_root (P₁.all_valid q hqr.1)))⟩
            exact hqs.2 (Pattern.subpat_antisymm (P₁.all_valid q hqr.1) (P₂.all_valid s hsP)
              hqs.1 (hq'q ▸ hsq'))
      right
      refine ⟨p₁, p₂, hne, ?_, ?_⟩
      · rw [← hdir1]; ext q; simp only [HierarchicalDef.mem_directSubpats, hdir_eq]; rfl
      · rw [← hbd1]; ext x; simp only [HierarchicalDef.mem_boundary, hdir_eq]; rfl
    · -- Case 3: `r = (v, w)` has direct subpattern `(v', w)` with `T.Edge v v'` and `v ∈ ∂r`.
      -- Step 2 adds `(v, v')`, making `r` Type 2 with direct subpatterns `{(v, v'), (v', w)}`!
      right
      have hvv'_mem : Pattern.context v v' ∈ P₂.patterns :=
        P₁.mem_refineStep2_patterns.mpr
          (Or.inr ⟨v, v', rfl, w, hr1, hdir_vw, hed, hbd1 ▸ Finset.mem_singleton_self v⟩)
      have hv'w_mem : Pattern.context v' w ∈ P₂.patterns :=
        P₁.mem_refineStep2_patterns.mpr (Or.inl hdir_vw.1)
      have hv'w_v : (Pattern.context v' w).IsValid T := P₁.all_valid _ hdir_vw.1
      have hvv'_v : (Pattern.context v v').IsValid T := Relation.TransGen.single hed
      have hpart : ∀ x, (Pattern.context v w).Covers T x ↔
          (Pattern.context v v').Covers T x ∨ (Pattern.context v' w).Covers T x := fun x => by
        constructor
        · intro hx
          by_cases hv'x : (Pattern.context v' w).Covers T x
          · exact Or.inr hv'x
          · exact Or.inl ((step2Edge_covers_diff hv'w_v x).mpr ⟨hx, hv'x⟩)
        · rintro (h1 | h2)
          · exact ((step2Edge_covers_diff hv'w_v x).mp h1).1
          · exact hdir_vw.2.2.1.1 x h2
      have hdisj : (Pattern.context v v').Disjoint T (.context v' w) := fun x ⟨h1, h2⟩ =>
        ((step2Edge_covers_diff hv'w_v x).mp h1).2 h2
      have hne_pair : Pattern.context v v' ≠ .context v' w := fun h =>
        hdisj v' ⟨h ▸ Pattern.covers_root hv'w_v, Pattern.covers_root hv'w_v⟩
      have hsplit : ∀ s ∈ P₂.patterns, s.StrictSubpat T (.context v w) →
          s.Subpat T (.context v v') ∨ s.Subpat T (.context v' w) := by
        intro s hsP hslt
        rcases P₂.well_nested s hsP (.context v v') hvv'_mem with hd | hle | hge
        · right; intro x hsx
          exact ((hpart x).mp (hslt.1 x hsx)).resolve_left fun h1 => hd x ⟨hsx, h1⟩
        · exact Or.inl hle
        · rcases P₂.well_nested s hsP (.context v' w) hv'w_mem with hd2 | hle2 | hge2
          · left; intro x hsx
            exact ((hpart x).mp (hslt.1 x hsx)).resolve_right fun h2 => hd2 x ⟨hsx, h2⟩
          · exact Or.inr hle2
          · exfalso
            exact hslt.2 (Pattern.subpat_antisymm (P₂.all_valid s hsP) hrv hslt.1 fun x hrx =>
              ((hpart x).mp hrx).elim (hge x) (hge2 x))
      have hvv'_ne : Pattern.context v v' ≠ .context v w := fun h =>
        hdisj v' ⟨h ▸ hdir_vw.2.2.1.1 v' (Pattern.covers_root hv'w_v), Pattern.covers_root hv'w_v⟩
      have hvv'_dir : P₂.DirectSubpat (.context v v') (.context v w) :=
        ⟨hvv'_mem, hr, ⟨fun x hx => ((step2Edge_covers_diff hv'w_v x).mp hx).1, hvv'_ne⟩,
          fun s hsP h1s hsr => by
            rcases hsplit s hsP hsr with hle | hle
            · exact h1s.2 (Pattern.subpat_antisymm hvv'_v (P₂.all_valid s hsP) h1s.1 hle)
            · exact Pattern.not_disjoint_of_subpat hvv'_v h1s.1
                (fun x ⟨h1, hs⟩ => hdisj x ⟨h1, hle x hs⟩)⟩
      have hv'w_dir : P₂.DirectSubpat (.context v' w) (.context v w) :=
        ⟨hv'w_mem, hr, hdir_vw.2.2.1, fun s hsP h2s hsr => by
          rcases hsplit s hsP hsr with hle | hle
          · exact Pattern.not_disjoint_of_subpat hv'w_v h2s.1
              (fun x ⟨h2, hs⟩ => hdisj x ⟨hle x hs, h2⟩)
          · exact h2s.2 (Pattern.subpat_antisymm hv'w_v (P₂.all_valid s hsP) h2s.1 hle)⟩
      refine ⟨.context v v', .context v' w, hne_pair, ?_, ?_⟩
      · ext s
        rw [P₂.mem_directSubpats, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hsr
          rcases hsplit s hsr.1 hsr.2.2.1 with h1 | h2
          · left; by_contra hne; exact hsr.2.2.2 _ hvv'_dir.1 ⟨h1, hne⟩ hvv'_dir.2.2.1
          · right; by_contra hne; exact hsr.2.2.2 _ hv'w_dir.1 ⟨h2, hne⟩ hv'w_dir.2.2.1
        · rintro (rfl | rfl)
          · exact hvv'_dir
          · exact hv'w_dir
      · ext x
        simp only [P₂.mem_boundary, Finset.notMem_empty, iff_false, not_and, not_forall, not_not]
        intro hrx
        rcases (hpart x).mp hrx with h1 | h2
        · exact ⟨.context v v', hvv'_dir, h1⟩
        · exact ⟨.context v' w, hv'w_dir, h2⟩
  · -- `r ∈ P₂ \ P₁`: `r = (v, v')` from `p = (v, w) ∈ P₁` → Type 1!
    left
    obtain ⟨v, v', w, rfl, hp_eq, hpw, hdir_vw, hed, hbd1⟩ :=
      (Classical.choose_spec (P₁.refineStep2_unique_enclosing hr hr1)).1
    set p := Classical.choose (P₁.refineStep2_unique_enclosing hr hr1)
    rw [hp_eq] at hpw hdir_vw hbd1
    have hv'w_v : (Pattern.context v' w).IsValid T := P₁.all_valid _ hdir_vw.1
    -- Every `s ∈ P₂` with `s < (v, v')` misses `v` (since `v ∈ ∂_{P₁}(v, w)`) and lies inside
    -- some direct subpattern `q ⋖_{P₁} (v, w)` with `q ≠ (v', w)`, which by Step 1 is a child
    -- subtree `.subtree c` (`T.Edge v c`, `c ≠ v'`)!
    have hp_struct : ∀ q, P₁.DirectSubpat q (.context v w) →
        q = .context v' w ∨ ∃ c, T.Edge v c ∧ c ≠ v' ∧ q = .subtree c := by
      rcases P.refineStep1_structure hpw with ⟨_, hsub⟩ | ⟨_, _, _, _, hbd0⟩ |
          ⟨v₀, w₀, v₀', heq, hdir0, hed0, _, hall⟩
      · have := hsub _ hdir_vw; simp [Pattern.isContext_context] at this
      · rw [hbd0] at hbd1; exact absurd hbd1 (Finset.notMem_empty _)
      · injection heq with hv0 hw0; subst hv0; subst hw0
        obtain ⟨i₁, hi1⟩ := hed; obtain ⟨i₂, hi2⟩ := hed0
        have hv0' : v' = v₀' := (T.first_child_unique hi1 hi2
          (T.properAnc_iff.mp hv'w_v).1 (T.properAnc_iff.mp (P₁.all_valid _ hdir0.1)).1).2
        subst hv0'; exact hall
    have hno_cov_v : ∀ s ∈ P₂.patterns, s.StrictSubpat T (.context v v') → ¬ s.Covers T v := by
      intro s hsP hslt hsv
      by_cases hs1 : s ∈ P₁.patterns
      · have hslt_p : s.StrictSubpat T (.context v w) :=
          ⟨fun x hx => ((step2Edge_covers_diff hv'w_v x).mp (hslt.1 x hx)).1, fun heq =>
            (hslt.1 v' (heq ▸ hdir_vw.2.2.1.1 v' (Pattern.covers_root hv'w_v))).2 (T.anc_refl v')⟩
        obtain ⟨q, hqp, hsq⟩ := P₁.exists_directSubpat_of_strictSubpat hs1 hpw hslt_p
        exact (P₁.mem_boundary.mp hbd1).2 q hqp (hsq v hsv)
      · obtain ⟨p', ⟨vs, vs', ws, hs_eq, hp'_eq, hp'P, hdw', hed', hbd'⟩, _⟩ :=
          P₁.refineStep2_unique_enclosing hsP hs1
        have hp'_le : p'.Subpat T (.context v w) := by
          rcases P₁.well_nested p' hp'P (.context v w) hpw with hd | hle | hge
          · exact False.elim (hd vs ⟨(P₁.mem_boundary.mp hbd').1,
              ((step2Edge_covers_diff hv'w_v vs).mp (hslt.1 vs
                (hs_eq ▸ Pattern.covers_root (Relation.TransGen.single hed')))).1⟩)
          · exact hle
          · by_cases heq : Pattern.context v w = p'
            · exact heq ▸ Pattern.subpat_refl T _
            · exfalso
              obtain ⟨q, hqp, h1q⟩ := P₁.exists_directSubpat_of_strictSubpat hpw hp'P ⟨hge, heq⟩
              exact (P₁.mem_boundary.mp hbd').2 q hqp (h1q vs
                ((step2Edge_covers_diff hv'w_v vs).mp (hslt.1 vs
                  (hs_eq ▸ Pattern.covers_root (Relation.TransGen.single hed')))).1)
        by_cases heq : p' = .context v w
        · rw [hp'_eq] at heq; injection heq with hv' hw'; subst hv'; subst hw'
          obtain ⟨i₁, hi1⟩ := hed; obtain ⟨i₂, hi2⟩ := hed'
          have hveq : v' = vs' := (T.first_child_unique hi1 hi2
            (T.properAnc_iff.mp hv'w_v).1 (T.properAnc_iff.mp (P₁.all_valid _ hdw'.1)).1).2
          exact hslt.2 (hs_eq.trans (hveq ▸ rfl))
        · obtain ⟨q, hqp, hp'q⟩ := P₁.exists_directSubpat_of_strictSubpat hp'P hpw ⟨hp'_le, heq⟩
          exact (P₁.mem_boundary.mp hbd1).2 q hqp (hp'q v (hp'_eq ▸
            ((step2Edge_covers_diff (P₁.all_valid _ hdw'.1) v).mp (hs_eq ▸ hsv)).1))
    -- Every child `c ≠ v'` of `v` gives a direct subpattern `.subtree c ⋖_{P₂} (v, v')`!
    have hdir_iff : ∀ s, P₂.DirectSubpat s (.context v v') ↔
        ∃ c, T.Edge v c ∧ c ≠ v' ∧ s = .subtree c := by
      -- First check: every child `c ≠ v'` of `v` has `.subtree c ⋖_{P₁} (v, w)`!
      have hchild_p1 : ∀ c, T.Edge v c → c ≠ v' → P₁.DirectSubpat (.subtree c) (.context v w) := by
        intro c ⟨j, hsc⟩ hne
        have hc_cov : (Pattern.context v w).Covers T c := by
          refine ⟨Relation.ReflTransGen.single ⟨j, hsc⟩, fun hwc => ?_⟩
          obtain ⟨i, hi⟩ := hed
          exact hne (T.first_child_unique hsc hi
            (T.anc_trans (T.properAnc_iff.mp hv'w_v).1 hwc |> fun _ => by
              exact T.anc_refl c) (by
                -- Wait: `w ⪯ c` and `v → c` and `v → v' ≺ w` => `v → v' ≺ w ⪯ c` => `c = v'`!
                exact T.anc_trans (T.properAnc_iff.mp hv'w_v).1 hwc)).2
        have hnb : c ∉ P₁.boundary (.context v w) := by
          -- `v ∈ ∂_{P₁}(v, w)`, and Step 1 guaranteed `∂_{P₁}(v, w) = {v}`!
          rcases P.refineStep1_structure hpw with ⟨hbd0, _⟩ | ⟨_, _, _, _, hbd0⟩ |
              ⟨v₀, _, _, heq, _, _, hbd0, _⟩
          · rw [hbd0, Finset.mem_singleton]; rintro rfl
            exact T.acyclic c (Relation.TransGen.single ⟨j, hsc⟩)
          · rw [hbd0]; exact Finset.notMem_empty _
          · injection heq with hv0 _; subst hv0
            rw [hbd0, Finset.mem_singleton]; rintro rfl
            exact T.acyclic c (Relation.TransGen.single ⟨j, hsc⟩)
        obtain ⟨q, hqp, hqc⟩ := P₁.exists_directSubpat_covering hc_cov hnb
        rcases hp_struct q hqp with rfl | ⟨c', ⟨j', hsc'⟩, _, rfl⟩
        · exfalso
          obtain ⟨i, hi⟩ := hed
          exact hne (T.first_child_unique hsc hi (T.anc_refl c) hqc.1).2
        · have hce : c' = c := (T.first_child_unique hsc' hsc hqc (T.anc_refl c)).2
          exact hce ▸ hqp
      intro s
      constructor
      · intro hsr
        have hsv := P₂.all_valid s hsr.1
        have hrt_ne : s.root ≠ v :=
          fun h => hno_cov_v s hsr.1 hsr.2.2.1 (h ▸ Pattern.covers_root hsv)
        have hrt_cov := hsr.2.2.1.1 s.root (Pattern.covers_root hsv)
        obtain ⟨j, c, hsc, hcs⟩ := T.exists_first_child_of_properAnc
          (T.properAnc_iff.mpr ⟨Pattern.anc_root_of_covers hrt_cov, hrt_ne.symm⟩)
        have hne : c ≠ v' := fun heq => hrt_cov.2 (heq ▸ hcs)
        have hc_p1 := hchild_p1 c ⟨j, hsc⟩ hne
        have hc_sub : (Pattern.subtree c).Subpat T (.context v v') := fun x hcx =>
          ⟨T.anc_trans (Relation.ReflTransGen.single ⟨j, hsc⟩) hcx, fun hv'x => by
            obtain ⟨i, hi⟩ := hed
            exact hne (T.first_child_unique hsc hi hcx hv'x).2⟩
        have hc_ne : Pattern.subtree c ≠ .context v v' := by simp
        have hs_le : s.Subpat T (.subtree c) := fun x hsx =>
          T.anc_trans hcs (Pattern.anc_root_of_covers hsx)
        have hs_eq : s = .subtree c := by
          by_contra hne_sc
          exact hsr.2.2.2 (.subtree c) (P₁.mem_refineStep2_patterns.mpr (Or.inl hc_p1.1))
            ⟨hs_le, hne_sc⟩ ⟨hc_sub, hc_ne⟩
        exact ⟨c, ⟨j, hsc⟩, hne, hs_eq⟩
      · rintro ⟨c, ⟨j, hsc⟩, hne, rfl⟩
        have hc_p1 := hchild_p1 c ⟨j, hsc⟩ hne
        have hc_sub : (Pattern.subtree c).Subpat T (.context v v') := fun x hcx =>
          ⟨T.anc_trans (Relation.ReflTransGen.single ⟨j, hsc⟩) hcx, fun hv'x => by
            obtain ⟨i, hi⟩ := hed
            exact hne (T.first_child_unique hsc hi hcx hv'x).2⟩
        refine ⟨P₁.mem_refineStep2_patterns.mpr (Or.inl hc_p1.1), hr, ⟨hc_sub, by simp⟩,
          fun s hsP hcs hsr => ?_⟩
        have hsv := P₂.all_valid s hsP
        have hs_nv := hno_cov_v s hsP hsr
        have hsrt_ne : s.root ≠ v := fun h => hs_nv (h ▸ Pattern.covers_root hsv)
        have hsr_c : T.Anc s.root c := Pattern.anc_root_of_covers (hcs.1 c (T.anc_refl c))
        have hv_sr : T.Anc v s.root :=
          Pattern.anc_root_of_covers (hsr.1 s.root (Pattern.covers_root hsv))
        have hrt_eq : s.root = c := by
          rcases Relation.reflTransGen_iff_eq_or_transGen.mp hsr_c with h | hpa
          · exact h.symm
          · exact False.elim
              (hsrt_ne (T.anc_antisymm (T.anc_parent_of_properAnc hpa ⟨j, hsc⟩) hv_sr))
        exact hcs.2 (Pattern.subpat_antisymm trivial hsv hcs.1
          (fun x hsx => hrt_eq ▸ Pattern.anc_root_of_covers hsx))
    refine ⟨?_, fun q hqr => ?_⟩
    · ext x
      rw [P₂.mem_boundary, Finset.mem_singleton]
      constructor
      · rintro ⟨hrx, hno⟩
        by_contra hne
        obtain ⟨j, c, hsc, hcx⟩ := T.exists_first_child_of_properAnc
          (T.properAnc_iff.mpr ⟨hrx.1, Ne.symm hne⟩)
        have hne' : c ≠ v' := fun h => hrx.2 (h ▸ hcx)
        exact hno (.subtree c) ((hdir_iff _).mpr ⟨c, ⟨j, hsc⟩, hne', rfl⟩) hcx
      · rintro rfl
        exact ⟨Pattern.covers_root hrv, fun s hsr => hno_cov_v s hsr.1 hsr.2.2.1⟩
    · obtain ⟨c, _, _, rfl⟩ := (hdir_iff q).mp hqr; rfl

theorem toNormalForm_depth_le (P : HierarchicalDef T) :
    P.toNormalForm.depth ≤ 2 * ((P.width + 1) * P.depth + P.width) + 1 :=
  (P.refineStep1.refineStep2_depth_le).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 P.refineStep1_depth_le) 1)

theorem toNormalForm_inequivCount_le (P : HierarchicalDef T) :
    P.toNormalForm.inequivCount ≤ 2 * (P.width + 1) * P.inequivCount := by
  calc P.toNormalForm.inequivCount
      ≤ 2 * P.refineStep1.inequivCount := P.refineStep1.refineStep2_inequivCount_le
    _ ≤ 2 * ((P.width + 1) * P.inequivCount) :=
        Nat.mul_le_mul_left 2 P.refineStep1_inequivCount_le
    _ = 2 * (P.width + 1) * P.inequivCount := by ring

end HierarchicalDef

end Papers.arxiv_1704_08705
