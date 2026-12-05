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

public import Papers.arxiv_1704_08705.ZoneHierDef

/-!
# Inequivalent-Pattern Bound for Pullback Hierarchical Definitions (Section 4.3)

Proves `zoneHierDef_inequivCount_le`: pulling back any hierarchical definition `P'` of
`T.binEmbedTree` to `T.zoneHierDef P'` increases the number of inequivalent patterns by at most
a factor of `2 * k + 1` (Section 4.3 of `arXiv:1704.08705`).
-/

public section

namespace Papers.arxiv_1704_08705

namespace KOrderedTree

variable {k n : ℕ} {A : Type*}

/-- Generalization of `holeEdge_of_not_covers_child` to arbitrary `k`-ordered trees. -/
private theorem holeEdge_of_not_covers_child_arb {T : KOrderedTree k A n} {p : Pattern n}
    (hp : p.IsValid T) {x c : Fin n} {i : Fin k}
    (hx : p.Covers T x) (hxc : T.succ x i = some c) (hnc : ¬ p.Covers T c) :
    p.HoleEdge T x i := by
  cases p with
  | subtree v =>
      exact False.elim (hnc (T.anc_trans hx (Relation.ReflTransGen.single ⟨i, hxc⟩)))
  | context v w =>
      have hvc : T.Anc v c := T.anc_trans hx.1 (Relation.ReflTransGen.single ⟨i, hxc⟩)
      have hwc : T.Anc w c := by by_contra hn; exact hnc ⟨hvc, hn⟩
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hwc with rfl | hpa
      · exact hxc
      · exact False.elim (hx.2 (T.anc_parent_of_properAnc hpa ⟨i, hxc⟩))

/-- Intrinsic characterization of `v ∈ T.zoneSet a'` inside `V[a']` using only `T.binEmbedTree`'s
labels (`none` and `some none`), `Anc`, and `a'.HoleEdge`. -/
private theorem zoneSet_intrinsic (T : KOrderedTree k A n) {a' : Pattern T.binEmbedCodes.card}
    (ha' : a'.IsValid T.binEmbedTree) (x : {z // a'.Covers T.binEmbedTree z})
    (hlab : T.binEmbedTree.label x.1 none) :
    T.binEmbedOwner x.1 ∈ T.zoneSet a' ↔
      ¬ ∃ y : {z // a'.Covers T.binEmbedTree z}, ∃ d : Fin 2,
        a'.HoleEdge T.binEmbedTree y.1 d ∧
        (d = 1 ∨ ¬ T.binEmbedTree.label y.1 (some none)) ∧
        T.binEmbedTree.Anc x.1 y.1 ∧
        ∀ z : {z // a'.Covers T.binEmbedTree z},
          T.binEmbedTree.ProperAnc x.1 z.1 → T.binEmbedTree.Anc z.1 y.1 →
            ¬ T.binEmbedTree.label z.1 none := by
  let T' := T.binEmbedTree
  have hxphi : x.1 = T.binEmbedPhi (T.binEmbedOwner x.1) := (T.binEmbedTree_label_none x.1).mp hlab
  rw [T.mem_zoneSet_iff ha']
  have hcovx : a'.Covers T.binEmbedTree (T.binEmbedPhi (T.binEmbedOwner x.1)) := hxphi ▸ x.2
  simp only [hcovx, true_and]
  cases a' with
  | subtree _ => simp [Pattern.holeEdge_subtree]
  | context r w =>
      simp only [Pattern.root_context, Pattern.context.injEq, true_and, forall_eq']
      obtain ⟨⟨y, d⟩, ⟨hycov, hysucc⟩, huniq⟩ := Pattern.exists_unique_holeEdge ha'
      have hown_iff : T.binEmbedOwner y = T.binEmbedOwner x.1 ↔
          T'.Anc x.1 y ∧ ∀ z : {u // (Pattern.context r w).Covers T' u},
            T'.ProperAnc x.1 z.1 → T'.Anc z.1 y → ¬ T'.label z.1 none := by
        constructor
        · intro hown
          refine ⟨hxphi ▸ hown ▸ T.binEmbedTree_anc_owner y, fun z hxz hzy hzlab => ?_⟩
          have hzown : T.binEmbedOwner z.1 = T.binEmbedOwner x.1 :=
            T.anc_antisymm (hown ▸ T.binEmbedTree_owner_anc hzy) (T.binEmbedTree_owner_anc
              (Relation.TransGen.to_reflTransGen hxz))
          have hz_eq : z.1 = x.1 := by
            rw [(T.binEmbedTree_label_none z.1).mp hzlab, hzown, ← hxphi]
          exact (T'.properAnc_iff.mp hxz).2 hz_eq.symm
        · rintro ⟨hxy, hno⟩
          by_contra hne_own
          have hv_anc_y : T.Anc (T.binEmbedOwner x.1) (T.binEmbedOwner y) :=
            T.binEmbedTree_owner_anc hxy
          have hphi_y_cov : (Pattern.context r w).Covers T' (T.binEmbedPhi (T.binEmbedOwner y)) :=
            Pattern.covers_convex x.2 (hxphi ▸ (T.binEmbedTree_anc_phi _ _).mpr hv_anc_y)
              (T.binEmbedTree_anc_owner y) hycov
          have hpa_xy : T'.ProperAnc x.1 (T.binEmbedPhi (T.binEmbedOwner y)) :=
            T'.properAnc_iff.mpr ⟨hxphi ▸ (T.binEmbedTree_anc_phi _ _).mpr hv_anc_y,
              fun h => hne_own (by rw [← T.binEmbedOwner_phi (T.binEmbedOwner y), ← h])⟩
          exact hno ⟨T.binEmbedPhi (T.binEmbedOwner y), hphi_y_cov⟩ hpa_xy
            (T.binEmbedTree_anc_owner y) ((T.binEmbedTree_label_none _).mpr (by
              rw [binEmbedOwner_phi]))
      constructor
      · intro hne ⟨y', d', hh, hsame, hxy', hno⟩
        have hyde : (y'.1, d') = (y, d) := huniq (y'.1, d') ⟨y'.2, hh⟩
        have hye : y' = ⟨y, hycov⟩ := Subtype.ext (congrArg Prod.fst hyde)
        have hde : d' = d := congrArg Prod.snd hyde
        subst hye; subst hde
        have hown_y : T.binEmbedOwner y = T.binEmbedOwner x.1 := hown_iff.mpr ⟨hxy', hno⟩
        have hown_w : T.binEmbedOwner w = T.binEmbedOwner y :=
          (T.binEmbedTree_succ_owner_eq_iff hysucc).mpr hsame
        exact hne (hown_w.trans hown_y)
      · intro hno hwx
        have hown_y : T.binEmbedOwner y = T.binEmbedOwner x.1 := by
          have hy_le_w : T.Anc (T.binEmbedOwner y) (T.binEmbedOwner w) :=
            T.binEmbedTree_owner_anc (Relation.ReflTransGen.single ⟨d, hysucc⟩)
          have hr_le_y : T.Anc (T.binEmbedOwner r) (T.binEmbedOwner y) :=
            T.binEmbedTree_owner_anc hycov.1
          -- `phi (owner x) ∈ V[context r w]` and `owner w = owner x`, so `phi (owner x) ⪯ y ≺ w`!
          have hx_le_w : T'.Anc x.1 w := hxphi ▸ hwx ▸ T.binEmbedTree_anc_owner w
          have hx_ne_w : x.1 ≠ w := fun heq => x.2.2 (by rw [heq]; exact T'.anc_refl w)
          have hx_le_y : T'.Anc x.1 y :=
            T'.anc_parent_of_properAnc (T'.properAnc_iff.mpr ⟨hx_le_w, hx_ne_w⟩) ⟨d, hysucc⟩
          exact T.anc_antisymm (hwx ▸ hy_le_w) (T.binEmbedTree_owner_anc hx_le_y)
        have hsame : d = 1 ∨ ¬ T'.label y (some none) :=
          (T.binEmbedTree_succ_owner_eq_iff hysucc).mp (hwx.trans hown_y.symm)
        obtain ⟨hxy, hmid⟩ := hown_iff.mp hown_y
        exact hno ⟨⟨y, hycov⟩, d, hysucc, hsame, hxy, hmid⟩

/-- Any `PatternIso` of `P'` on `T.binEmbedTree` induces a `DfsLt`-preserving bijection between
`zoneSubpats p₁'` and `zoneSubpats p₂'` whose paired patterns are `PatternIso` in `zoneHierDef`. -/
theorem zoneHierDef_inequivCount_le (T : KOrderedTree k A n)
    (P' : HierarchicalDef T.binEmbedTree) :
    (T.zoneHierDef P').inequivCount ≤ (2 * k + 1) * P'.inequivCount := by
  classical
  let P := T.zoneHierDef P'
  let T' := T.binEmbedTree
  let zoneRank (p' : Pattern T.binEmbedCodes.card) (q : Pattern n) : ℕ :=
    ((T.zoneSubpats p').filter fun r => T.DfsLt r.root q.root).card
  have hzoneRank_lt : ∀ {p' : Pattern T.binEmbedCodes.card}, p' ∈ P'.patterns →
      ∀ q ∈ T.zoneSubpats p', zoneRank p' q < 2 * k + 1 := by
    intro p' hp' q hq
    have hlt : ((T.zoneSubpats p').filter fun r => T.DfsLt r.root q.root).card <
        (T.zoneSubpats p').card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have hmem : q ∈ (T.zoneSubpats p').filter fun r => T.DfsLt r.root q.root := heq.symm ▸ hq
      exact T.dfsLt_irrefl q.root (Finset.mem_filter.mp hmem).2
    exact lt_of_lt_of_le hlt (T.zoneSubpats_props (P'.all_valid p' hp')).2.2.2.2
  have hiso_step : ∀ {p₁' p₂' : Pattern T.binEmbedCodes.card},
      p₁' ∈ P'.patterns → p₂' ∈ P'.patterns → P'.PatternIso p₁' p₂' →
      ∀ {q₁ q₂ : Pattern n}, q₁ ∈ T.zoneSubpats p₁' → q₂ ∈ T.zoneSubpats p₂' →
        zoneRank p₁' q₁ = zoneRank p₂' q₂ → P.PatternIso q₁ q₂ := by
    intro p₁' p₂' hp1' hp2' hiso' q₁ q₂ hq1 hq2 hrank
    have hp1v := P'.all_valid p₁' hp1'
    have hp2v := P'.all_valid p₂' hp2'
    obtain ⟨e, hectx, hesucc, helab, hehole, hesub, hectxs, hectxh⟩ := hiso'
    -- `e` preserves `T'.Anc`, `T'.ProperAnc`, `T'.DfsLt`, and `RightWalk` on covered sets
    have he_anc : ∀ x y : {z // p₁'.Covers T' z}, T'.Anc x.1 y.1 ↔ T'.Anc (e x).1 (e y).1 := by
      have hfwd : ∀ {a' b' : Pattern T.binEmbedCodes.card}
          (f : {z // a'.Covers T' z} → {z // b'.Covers T' z})
          (_hfs : ∀ u v d, T'.succ u.1 d = some v.1 → T'.succ (f u).1 d = some (f v).1)
          (u v : {z // a'.Covers T' z}), T'.Anc u.1 v.1 → T'.Anc (f u).1 (f v).1 := by
        intro a' b' f hfs u v huv
        have hwf := T'.isAcyclic_iff_wf.mp T'.acyclic
        induction u using (InvImage.wf Subtype.val hwf).induction with
        | h u ih =>
            rcases Relation.reflTransGen_iff_eq_or_transGen.mp huv with heq | hpa
            · rw [Subtype.ext heq]; exact T'.anc_refl _
            · obtain ⟨d, c, hudc, hcv⟩ := T'.exists_first_child_of_properAnc hpa
              have hpc : a'.Covers T' c :=
                Pattern.covers_convex u.2 (Relation.ReflTransGen.single ⟨d, hudc⟩) hcv v.2
              exact T'.anc_trans (Relation.ReflTransGen.single ⟨d, hfs u ⟨c, hpc⟩ d hudc⟩)
                (ih ⟨c, hpc⟩ ⟨d, hudc⟩ hcv)
      intro x y
      refine ⟨hfwd e (fun u v d => (hesucc u v d).mp) x y, fun h => ?_⟩
      simpa using hfwd e.symm (fun u v d hu => by
        simpa using (hesucc (e.symm u) (e.symm v) d).mpr (by simpa using hu)) (e x) (e y) h
    have he_pa : ∀ x y : {z // p₁'.Covers T' z},
        T'.ProperAnc x.1 y.1 ↔ T'.ProperAnc (e x).1 (e y).1 := fun x y => by
      simp only [T'.properAnc_iff, he_anc]
      exact and_congr Iff.rfl ⟨fun h he => h (congrArg Subtype.val (e.injective (Subtype.ext he))),
        fun h he => h (congrArg Subtype.val (congrArg e (Subtype.ext he)))⟩
    have he_dfs : ∀ x y : {z // p₁'.Covers T' z}, T'.DfsLt x.1 y.1 ↔ T'.DfsLt (e x).1 (e y).1 := by
      have hfwd : ∀ {a' b' : Pattern T.binEmbedCodes.card} (ha' : a'.IsValid T')
          (f : {z // a'.Covers T' z} → {z // b'.Covers T' z})
          (_hfs : ∀ u v d, T'.succ u.1 d = some v.1 → T'.succ (f u).1 d = some (f v).1)
          (_hfa : ∀ u v, T'.Anc u.1 v.1 → T'.Anc (f u).1 (f v).1)
          (_hfi : Function.Injective f)
          (u v : {z // a'.Covers T' z}), T'.DfsLt u.1 v.1 → T'.DfsLt (f u).1 (f v).1 := by
        intro a' b' ha' f hfs hfa hfi u v huv
        rcases huv with hpa | ⟨w, d₁, d₂, c₁, c₂, hlt, h1, h2, ha1, ha2⟩
        · left
          exact T'.properAnc_iff.mpr ⟨hfa u v (T'.properAnc_iff.mp hpa).1,
            fun h => (T'.properAnc_iff.mp hpa).2 (congrArg Subtype.val (hfi (Subtype.ext h)))⟩
        · have hpu : T'.Anc a'.root w := by
            have hru := Pattern.anc_root_of_covers u.2
            have hwu : T'.Anc w u.1 := T'.anc_trans (Relation.ReflTransGen.single ⟨d₁, h1⟩) ha1
            rcases T'.anc_total_of_anc hru hwu with h | h
            · exact h
            · rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with heq | hpa'
              · exact heq ▸ T'.anc_refl _
              · exfalso
                have hrv := Pattern.anc_root_of_covers v.2
                have hwv : T'.Anc w v.1 := T'.anc_trans (Relation.ReflTransGen.single ⟨d₂, h2⟩) ha2
                obtain ⟨r, cr, hr, hcr⟩ := T'.exists_first_child_of_properAnc hpa'
                have h1' := (T'.first_child_unique hr h1 (T'.anc_trans hcr hru) ha1).1
                have h2' := (T'.first_child_unique hr h2 (T'.anc_trans hcr hrv) ha2).1
                omega
          have hpw : a'.Covers T' w :=
            Pattern.covers_convex (Pattern.covers_root ha') hpu
              (T'.anc_trans (Relation.ReflTransGen.single ⟨d₁, h1⟩) ha1) u.2
          have hpc1 : a'.Covers T' c₁ :=
            Pattern.covers_convex hpw (Relation.ReflTransGen.single ⟨d₁, h1⟩) ha1 u.2
          have hpc2 : a'.Covers T' c₂ :=
            Pattern.covers_convex hpw (Relation.ReflTransGen.single ⟨d₂, h2⟩) ha2 v.2
          exact Or.inr ⟨(f ⟨w, hpw⟩).1, d₁, d₂, (f ⟨c₁, hpc1⟩).1, (f ⟨c₂, hpc2⟩).1, hlt,
            hfs ⟨w, hpw⟩ ⟨c₁, hpc1⟩ d₁ h1, hfs ⟨w, hpw⟩ ⟨c₂, hpc2⟩ d₂ h2,
            hfa ⟨c₁, hpc1⟩ u ha1, hfa ⟨c₂, hpc2⟩ v ha2⟩
      intro x y
      refine ⟨hfwd hp1v e (fun u v d => (hesucc u v d).mp) (fun u v => (he_anc u v).mp) e.injective
          x y, fun h => ?_⟩
      simpa using hfwd hp2v e.symm (fun u v d hu => by
        simpa using (hesucc (e.symm u) (e.symm v) d).mpr (by simpa using hu))
        (fun u v ha => by simpa using (he_anc (e.symm u) (e.symm v)).mpr (by simpa using ha))
        e.symm.injective (e x) (e y) h
    have he_walk : ∀ (m : ℕ) (x y : {z // p₁'.Covers T' z}),
        RightWalk T' m x.1 y.1 ↔ RightWalk T' m (e x).1 (e y).1 := by
      have hfwd : ∀ {a' b' : Pattern T.binEmbedCodes.card}
          (f : {z // a'.Covers T' z} → {z // b'.Covers T' z})
          (_hfs : ∀ u v d, T'.succ u.1 d = some v.1 → T'.succ (f u).1 d = some (f v).1)
          (m : ℕ) (u v : {z // a'.Covers T' z}),
          RightWalk T' m u.1 v.1 → RightWalk T' m (f u).1 (f v).1 := by
        intro a' b' f hfs m
        induction m with
        | zero => intro u v h; rw [Subtype.ext h]; rfl
        | succ m ihm =>
            intro u v ⟨w, hw1, hrest⟩
            have hanc_wv : T'.Anc w v.1 := by
              clear hw1 hfs ihm
              induction m generalizing w with
              | zero => rw [hrest]; exact T'.anc_refl _
              | succ m ih =>
                  obtain ⟨w', h1, h2⟩ := hrest
                  exact T'.anc_trans (Relation.ReflTransGen.single ⟨1, h1⟩) (ih w' h2)
            have hpw : a'.Covers T' w :=
              Pattern.covers_convex u.2 (Relation.ReflTransGen.single ⟨1, hw1⟩) hanc_wv v.2
            exact ⟨(f ⟨w, hpw⟩).1, hfs u ⟨w, hpw⟩ 1 hw1, ihm ⟨w, hpw⟩ v hrest⟩
      intro m x y
      refine ⟨hfwd e (fun u v d => (hesucc u v d).mp) m x y, fun h => ?_⟩
      simpa using hfwd e.symm (fun u v d hu => by
        simpa using (hesucc (e.symm u) (e.symm v) d).mpr (by simpa using hu)) m (e x) (e y) h
    -- Induced bijection `fZ : {v // v ∈ T.zoneSet p₁'} ≃ {v // v ∈ T.zoneSet p₂'}`
    have he_zone : ∀ x : {z // p₁'.Covers T' z},
        T'.label x.1 none →
        (T.binEmbedOwner x.1 ∈ T.zoneSet p₁' ↔ T.binEmbedOwner (e x).1 ∈ T.zoneSet p₂') := by
      intro x hx
      rw [T.zoneSet_intrinsic hp1v x hx, T.zoneSet_intrinsic hp2v (e x) ((helab x none).mp hx)]
      refine not_congr ⟨?_, ?_⟩
      · rintro ⟨y, d, hh, hsame, hxy, hno⟩
        refine ⟨e y, d, (hehole y d).mp hh, hsame.imp id (mt (helab y (some none)).mpr),
          (he_anc x y).mp hxy, fun z hxz hzy hzlab => ?_⟩
        exact hno (e.symm z) ((he_pa x (e.symm z)).mpr (by simpa using hxz))
          ((he_anc (e.symm z) y).mpr (by simpa using hzy))
          ((helab (e.symm z) none).mpr (by simpa using hzlab))
      · rintro ⟨y, d, hh, hsame, hxy, hno⟩
        refine ⟨e.symm y, d, (hehole (e.symm y) d).mpr (by simpa using hh),
          hsame.imp id (mt (helab (e.symm y) (some none)).mp ∘ fun h => by simpa using h),
          (he_anc x (e.symm y)).mpr (by simpa using hxy), fun z hxz hzy hzlab => ?_⟩
        exact hno (e z) ((he_pa x z).mp hxz)
          (by simpa using (he_anc z (e.symm y)).mp hzy) ((helab z none).mp hzlab)
    let fZFun : {v // v ∈ T.zoneSet p₁'} → {v // v ∈ T.zoneSet p₂'} := fun v =>
      let x : {z // p₁'.Covers T' z} := ⟨T.binEmbedPhi v.1,
        (T.mem_zoneSet.mp v.2) _ (T.binEmbedOwner_phi v.1)⟩
      have hx : T'.label x.1 none :=
        (T.binEmbedTree_label_none _).mpr (by simp [x, binEmbedOwner_phi])
      ⟨T.binEmbedOwner (e x).1, (he_zone x hx).mp (by simp [x, binEmbedOwner_phi, v.2])⟩
    let fZInv : {v // v ∈ T.zoneSet p₂'} → {v // v ∈ T.zoneSet p₁'} := fun v =>
      let y : {z // p₂'.Covers T' z} := ⟨T.binEmbedPhi v.1,
        (T.mem_zoneSet.mp v.2) _ (T.binEmbedOwner_phi v.1)⟩
      have hy : T'.label y.1 none :=
        (T.binEmbedTree_label_none _).mpr (by simp [y, binEmbedOwner_phi])
      have hx : T'.label (e.symm y).1 none := (helab (e.symm y) none).mpr (by simpa using hy)
      ⟨T.binEmbedOwner (e.symm y).1, (he_zone (e.symm y) hx).mpr (by
        simp [y, binEmbedOwner_phi, v.2])⟩
    have hfZFun_phi : ∀ v : {u // u ∈ T.zoneSet p₁'},
        (e ⟨T.binEmbedPhi v.1, (T.mem_zoneSet.mp v.2) _ (T.binEmbedOwner_phi v.1)⟩).1 =
          T.binEmbedPhi (fZFun v).1 := by
      intro v
      have hx : T'.label (T.binEmbedPhi v.1) none :=
        (T.binEmbedTree_label_none _).mpr (by simp [binEmbedOwner_phi])
      exact (T.binEmbedTree_label_none _).mp ((helab ⟨T.binEmbedPhi v.1, _⟩ none).mp hx)
    have hfZInv_phi : ∀ v : {u // u ∈ T.zoneSet p₂'},
        (e.symm ⟨T.binEmbedPhi v.1, (T.mem_zoneSet.mp v.2) _ (T.binEmbedOwner_phi v.1)⟩).1 =
          T.binEmbedPhi (fZInv v).1 := by
      intro v
      have hy : T'.label (T.binEmbedPhi v.1) none :=
        (T.binEmbedTree_label_none _).mpr (by simp [binEmbedOwner_phi])
      exact (T.binEmbedTree_label_none _).mp ((helab (e.symm ⟨T.binEmbedPhi v.1, _⟩) none).mpr
        (by simpa using hy))
    let fZ : {v // v ∈ T.zoneSet p₁'} ≃ {v // v ∈ T.zoneSet p₂'} :=
      ⟨fZFun, fZInv,
        fun v => Subtype.ext (by
          have h1 : (⟨T.binEmbedPhi (fZFun v).1,
                (T.mem_zoneSet.mp (fZFun v).2) _ (T.binEmbedOwner_phi (fZFun v).1)⟩ :
                {z // p₂'.Covers T' z}) =
              e ⟨T.binEmbedPhi v.1, (T.mem_zoneSet.mp v.2) _ (T.binEmbedOwner_phi v.1)⟩ :=
            Subtype.ext (hfZFun_phi v).symm
          change T.binEmbedOwner (e.symm ⟨T.binEmbedPhi (fZFun v).1, _⟩).1 = v.1
          rw [h1, Equiv.symm_apply_apply, T.binEmbedOwner_phi]),
        fun v => Subtype.ext (by
          have h1 : (⟨T.binEmbedPhi (fZInv v).1,
                (T.mem_zoneSet.mp (fZInv v).2) _ (T.binEmbedOwner_phi (fZInv v).1)⟩ :
                {z // p₁'.Covers T' z}) =
              e.symm ⟨T.binEmbedPhi v.1, (T.mem_zoneSet.mp v.2) _ (T.binEmbedOwner_phi v.1)⟩ :=
            Subtype.ext (hfZInv_phi v).symm
          change T.binEmbedOwner (e ⟨T.binEmbedPhi (fZInv v).1, _⟩).1 = v.1
          rw [h1, Equiv.apply_symm_apply, T.binEmbedOwner_phi])⟩
    have hfZ_phi : ∀ v : {u // u ∈ T.zoneSet p₁'},
        (e ⟨T.binEmbedPhi v.1, (T.mem_zoneSet.mp v.2) _ (T.binEmbedOwner_phi v.1)⟩).1 =
          T.binEmbedPhi (fZ v).1 := hfZFun_phi
    -- Structural preservation lemmas for `fZ`
    have hfZ_anc : ∀ u v : {x // x ∈ T.zoneSet p₁'}, T.Anc u.1 v.1 ↔ T.Anc (fZ u).1 (fZ v).1 := by
      intro u v
      rw [← T.binEmbedTree_anc_phi, ← T.binEmbedTree_anc_phi, ← hfZ_phi u, ← hfZ_phi v]
      exact he_anc ⟨T.binEmbedPhi u.1, _⟩ ⟨T.binEmbedPhi v.1, _⟩
    have hfZ_dfs : ∀ u v : {x // x ∈ T.zoneSet p₁'},
        T.DfsLt u.1 v.1 ↔ T.DfsLt (fZ u).1 (fZ v).1 := by
      intro u v
      rw [← T.binEmbedTree_dfsLt_phi, ← T.binEmbedTree_dfsLt_phi, ← hfZ_phi u, ← hfZ_phi v]
      exact he_dfs ⟨T.binEmbedPhi u.1, _⟩ ⟨T.binEmbedPhi v.1, _⟩
    have hfZ_lab : ∀ (u : {x // x ∈ T.zoneSet p₁'}) (a : A),
        T.label u.1 a ↔ T.label (fZ u).1 a := by
      intro u a
      rw [← T.binEmbedTree_label_some_some, ← T.binEmbedTree_label_some_some, ← hfZ_phi u]
      exact helab ⟨T.binEmbedPhi u.1, _⟩ (some (some a))
    have hfZ_succ : ∀ (u v : {x // x ∈ T.zoneSet p₁'}) (i : Fin k),
        T.succ u.1 i = some v.1 ↔ T.succ (fZ u).1 i = some (fZ v).1 := by
      intro u v i
      rw [T.binEmbedTree_succ_phi_iff, T.binEmbedTree_succ_phi_iff]
      constructor
      · rintro ⟨s, hw, hs⟩
        have hs_own : T.binEmbedOwner s = u.1 := by
          have := (T.rightWalk_binEmbedPhi u.1 (le_of_lt i.isLt) s).mp hw
          simp [KOrderedTree.binEmbedOwner_eq, this]
        have huφ : p₁'.Covers T' (T.binEmbedPhi u.1) :=
          (T.mem_zoneSet.mp u.2) _ (T.binEmbedOwner_phi u.1)
        have hvφ : p₁'.Covers T' (T.binEmbedPhi v.1) :=
          (T.mem_zoneSet.mp v.2) _ (T.binEmbedOwner_phi v.1)
        have hs_cov : p₁'.Covers T' s := (T.mem_zoneSet.mp u.2) s hs_own
        refine ⟨(e ⟨s, hs_cov⟩).1, ?_, ?_⟩
        · rw [← hfZ_phi u]; exact (he_walk i.val ⟨T.binEmbedPhi u.1, huφ⟩ ⟨s, hs_cov⟩).mp hw
        · rw [← hfZ_phi v]; exact (hesucc ⟨s, hs_cov⟩ ⟨T.binEmbedPhi v.1, hvφ⟩ 0).mp hs
      · rintro ⟨s, hw, hs⟩
        have hs_own : T.binEmbedOwner s = (fZ u).1 := by
          have := (T.rightWalk_binEmbedPhi (fZ u).1 (le_of_lt i.isLt) s).mp hw
          simp [KOrderedTree.binEmbedOwner_eq, this]
        have huφ : p₁'.Covers T' (T.binEmbedPhi u.1) :=
          (T.mem_zoneSet.mp u.2) _ (T.binEmbedOwner_phi u.1)
        have hvφ : p₁'.Covers T' (T.binEmbedPhi v.1) :=
          (T.mem_zoneSet.mp v.2) _ (T.binEmbedOwner_phi v.1)
        have hs_cov : p₂'.Covers T' s := (T.mem_zoneSet.mp (fZ u).2) s hs_own
        refine ⟨(e.symm ⟨s, hs_cov⟩).1, ?_, ?_⟩
        · have hw' : RightWalk T' i.val (e ⟨T.binEmbedPhi u.1, huφ⟩).1
              (e (e.symm ⟨s, hs_cov⟩)).1 := by simpa [hfZ_phi u] using hw
          exact (he_walk i.val ⟨T.binEmbedPhi u.1, huφ⟩ (e.symm ⟨s, hs_cov⟩)).mpr hw'
        · have hs' : T'.succ (e (e.symm ⟨s, hs_cov⟩)).1 0 =
              some (e ⟨T.binEmbedPhi v.1, hvφ⟩).1 := by simpa [hfZ_phi v] using hs
          exact (hesucc (e.symm ⟨s, hs_cov⟩) ⟨T.binEmbedPhi v.1, hvφ⟩ 0).mpr hs'
    have hfZ_hasRealChild : ∀ (u : {x // x ∈ T.zoneSet p₁'}) (i : Fin k),
        (T.succ u.1 i).isSome ↔ (T.succ (fZ u).1 i).isSome := by
      intro u i
      have huφ : p₁'.Covers T' (T.binEmbedPhi u.1) :=
        (T.mem_zoneSet.mp u.2) _ (T.binEmbedOwner_phi u.1)
      rw [T.binEmbedTree_hasRealChild_iff, T.binEmbedTree_hasRealChild_iff]
      constructor
      · rintro ⟨s, hw, hlab⟩
        have hs_own : T.binEmbedOwner s = u.1 := by
          have := (T.rightWalk_binEmbedPhi u.1 (le_of_lt i.isLt) s).mp hw
          simp [KOrderedTree.binEmbedOwner_eq, this]
        have hs_cov : p₁'.Covers T' s := (T.mem_zoneSet.mp u.2) s hs_own
        exact ⟨(e ⟨s, hs_cov⟩).1,
          hfZ_phi u ▸ (he_walk i.val ⟨T.binEmbedPhi u.1, huφ⟩ ⟨s, hs_cov⟩).mp hw,
          (helab ⟨s, hs_cov⟩ (some none)).mp hlab⟩
      · rintro ⟨s, hw, hlab⟩
        have hs_own : T.binEmbedOwner s = (fZ u).1 := by
          have := (T.rightWalk_binEmbedPhi (fZ u).1 (le_of_lt i.isLt) s).mp hw
          simp [KOrderedTree.binEmbedOwner_eq, this]
        have hs_cov : p₂'.Covers T' s := (T.mem_zoneSet.mp (fZ u).2) s hs_own
        refine ⟨(e.symm ⟨s, hs_cov⟩).1, ?_, (helab (e.symm ⟨s, hs_cov⟩) (some none)).mpr
          (by simpa using hlab)⟩
        exact (he_walk i.val ⟨T.binEmbedPhi u.1, huφ⟩ (e.symm ⟨s, hs_cov⟩)).mpr
          (by simpa [hfZ_phi u] using hw)
    -- Step 1: `fZ` induces a bijection between `zoneSubpats p₁'` and `zoneSubpats p₂'` matching
    -- covered sets and roots, hence preserving `zoneRank`!
    have hmap_subpat : ∀ (r₁ : Pattern n) (hr1 : r₁ ∈ T.zoneSubpats p₁'),
        ∃ r₂ ∈ T.zoneSubpats p₂',
          r₂.root = (fZ ⟨r₁.root, (T.mem_zoneSubpats.mp hr1).2.1 r₁.root
            (Pattern.covers_root (T.mem_zoneSubpats.mp hr1).1)⟩).1 ∧
          ∀ u : {x // x ∈ T.zoneSet p₁'}, r₁.Covers T u.1 ↔ r₂.Covers T (fZ u).1 := by
      intro r₁ hr1
      have hr1v := (T.mem_zoneSubpats.mp hr1).1
      have hr1_rt : r₁.root ∈ T.zoneSet p₁' :=
        (T.mem_zoneSubpats.mp hr1).2.1 r₁.root (Pattern.covers_root hr1v)
      obtain ⟨r₂, hr2, hr2_cov_rt⟩ := (T.zoneSubpats_props hp2v).2.2.1
        (fZ ⟨r₁.root, hr1_rt⟩).1 (fZ ⟨r₁.root, hr1_rt⟩).2
      have hwalk_fwd : ∀ u : {x // x ∈ T.zoneSet p₁'}, r₁.Covers T u.1 → r₂.Covers T (fZ u).1 := by
        intro u hu
        have hanc := Pattern.anc_root_of_covers hu
        have haux : ∀ y, T.Anc r₁.root y → r₁.Covers T y →
            ∀ (hyZ : y ∈ T.zoneSet p₁'), r₂.Covers T (fZ ⟨y, hyZ⟩).1 := by
          intro y hry
          induction hry with
          | refl => intro _ _; exact hr2_cov_rt
          | tail hry' he ih =>
              rename_i a b
              intro hrb hbZ
              have hra : r₁.Covers T a := Pattern.covers_convex (Pattern.covers_root hr1v) hry'
                (Relation.ReflTransGen.single he) hrb
              have haZ : a ∈ T.zoneSet p₁' := (T.mem_zoneSubpats.mp hr1).2.1 a hra
              obtain ⟨i, hi⟩ := he
              have hfe : T.Edge (fZ ⟨a, haZ⟩).1 (fZ ⟨b, hbZ⟩).1 :=
                ⟨i, (hfZ_succ ⟨a, haZ⟩ ⟨b, hbZ⟩ i).mp hi⟩
              exact (T.zoneSubpats_props hp2v).2.2.2.1 r₂ hr2 _ _ (ih hra haZ) hfe (fZ ⟨b, hbZ⟩).2
        exact haux u.1 hanc hu u.2
      -- Prove `r₂.root = (fZ ⟨r₁.root, hr1_rt⟩).1` by walking back via `fZ.symm`
      have hr2v := (T.mem_zoneSubpats.mp hr2).1
      have hr2_rt : r₂.root ∈ T.zoneSet p₂' :=
        (T.mem_zoneSubpats.mp hr2).2.1 r₂.root (Pattern.covers_root hr2v)
      obtain ⟨r₁', hr1', hr1'_cov_rt⟩ := (T.zoneSubpats_props hp1v).2.2.1
        (fZ.symm ⟨r₂.root, hr2_rt⟩).1 (fZ.symm ⟨r₂.root, hr2_rt⟩).2
      have hwalk_bwd : ∀ v : {x // x ∈ T.zoneSet p₂'},
          r₂.Covers T v.1 → r₁'.Covers T (fZ.symm v).1 := by
        intro v hv
        have hanc := Pattern.anc_root_of_covers hv
        have haux : ∀ y, T.Anc r₂.root y → r₂.Covers T y →
            ∀ (hyZ : y ∈ T.zoneSet p₂'), r₁'.Covers T (fZ.symm ⟨y, hyZ⟩).1 := by
          intro y hry
          induction hry with
          | refl => intro _ _; exact hr1'_cov_rt
          | tail hry' he ih =>
              rename_i a b
              intro hrb hbZ
              have hra : r₂.Covers T a := Pattern.covers_convex (Pattern.covers_root hr2v) hry'
                (Relation.ReflTransGen.single he) hrb
              have haZ : a ∈ T.zoneSet p₂' := (T.mem_zoneSubpats.mp hr2).2.1 a hra
              obtain ⟨i, hi⟩ := he
              have hfe : T.Edge (fZ.symm ⟨a, haZ⟩).1 (fZ.symm ⟨b, hbZ⟩).1 :=
                ⟨i, (hfZ_succ (fZ.symm ⟨a, haZ⟩) (fZ.symm ⟨b, hbZ⟩) i).mpr (by simpa using hi)⟩
              exact (T.zoneSubpats_props hp1v).2.2.2.1 r₁' hr1' _ _ (ih hra haZ) hfe
                (fZ.symm ⟨b, hbZ⟩).2
        exact haux v.1 hanc hv v.2
      have hr1'_eq : r₁' = r₁ := by
        by_contra hne
        have hcov := hwalk_bwd (fZ ⟨r₁.root, hr1_rt⟩) hr2_cov_rt
        simp only [Equiv.symm_apply_apply] at hcov
        exact (T.zoneSubpats_props hp1v).2.1 r₁' hr1' r₁ hr1 hne r₁.root
          ⟨hcov, Pattern.covers_root hr1v⟩
      subst r₁'
      have hrt_eq : r₂.root = (fZ ⟨r₁.root, hr1_rt⟩).1 := by
        have h1 : T.Anc r₂.root (fZ ⟨r₁.root, hr1_rt⟩).1 := Pattern.anc_root_of_covers hr2_cov_rt
        have h2 : T.Anc r₁.root (fZ.symm ⟨r₂.root, hr2_rt⟩).1 :=
          Pattern.anc_root_of_covers hr1'_cov_rt
        have h2' : T.Anc (fZ ⟨r₁.root, hr1_rt⟩).1 r₂.root := by
          simpa using (hfZ_anc ⟨r₁.root, hr1_rt⟩ (fZ.symm ⟨r₂.root, hr2_rt⟩)).mp h2
        exact T.anc_antisymm h1 h2'
      refine ⟨r₂, hr2, hrt_eq, fun u => ⟨hwalk_fwd u, fun h => by
        simpa using hwalk_bwd (fZ u) h⟩⟩
    -- Deduce that the partner of `q₁` under `hmap_subpat` equals `q₂` (same `zoneRank`!)
    obtain ⟨q₂', hq2', hq2'_rt, hq2'_cov⟩ := hmap_subpat q₁ hq1
    have hq2'_eq : q₂' = q₂ := by
      have hrank_eq : zoneRank p₁' q₁ = zoneRank p₂' q₂' := by
        refine Finset.card_bij
          (fun r₁ hr₁ => Classical.choose (hmap_subpat r₁ (Finset.mem_filter.mp hr₁).1))
          (fun r₁ hr₁ => ?_) (fun a ha b hb heq => ?_) (fun r₂ hr₂ => ?_)
        · have hr1P := (Finset.mem_filter.mp hr₁).1
          have hsp := Classical.choose_spec (hmap_subpat r₁ hr1P)
          refine Finset.mem_filter.mpr ⟨hsp.1, ?_⟩
          rw [hsp.2.1, hq2'_rt]
          exact (hfZ_dfs ⟨r₁.root, _⟩ ⟨q₁.root, _⟩).mp (Finset.mem_filter.mp hr₁).2
        · have haP := (Finset.mem_filter.mp ha).1
          have hbP := (Finset.mem_filter.mp hb).1
          have ha_rt := (Classical.choose_spec (hmap_subpat a haP)).2.1
          have hb_rt := (Classical.choose_spec (hmap_subpat b hbP)).2.1
          have hrt_ab : a.root = b.root :=
            congrArg Subtype.val (fZ.injective (Subtype.ext (ha_rt.symm.trans
              ((congrArg Pattern.root heq).trans hb_rt))))
          by_contra hne
          exact (T.zoneSubpats_props hp1v).2.1 a haP b hbP hne a.root
            ⟨Pattern.covers_root (T.mem_zoneSubpats.mp haP).1,
              hrt_ab ▸ Pattern.covers_root (T.mem_zoneSubpats.mp hbP).1⟩
        · have hr2P := (Finset.mem_filter.mp hr₂).1
          have hr2_rt : r₂.root ∈ T.zoneSet p₂' :=
            (T.mem_zoneSubpats.mp hr2P).2.1 r₂.root
              (Pattern.covers_root (T.mem_zoneSubpats.mp hr2P).1)
          obtain ⟨r₁, hr1, hr1_cov⟩ := (T.zoneSubpats_props hp1v).2.2.1
            (fZ.symm ⟨r₂.root, hr2_rt⟩).1 (fZ.symm ⟨r₂.root, hr2_rt⟩).2
          have hsp := Classical.choose_spec (hmap_subpat r₁ hr1)
          have hmatch : Classical.choose (hmap_subpat r₁ hr1) = r₂ := by
            by_contra hne
            have hcov2 := (hsp.2.2 (fZ.symm ⟨r₂.root, hr2_rt⟩)).mp hr1_cov
            simp only [Equiv.apply_symm_apply] at hcov2
            exact (T.zoneSubpats_props hp2v).2.1 _ hsp.1 r₂ hr2P hne r₂.root
              ⟨hcov2, Pattern.covers_root (T.mem_zoneSubpats.mp hr2P).1⟩
          have hlt1 : T.DfsLt r₁.root q₁.root := by
            have hr1_z : r₁.root ∈ T.zoneSet p₁' :=
              (T.mem_zoneSubpats.mp hr1).2.1 _ (Pattern.covers_root (T.mem_zoneSubpats.mp hr1).1)
            have hq1_z : q₁.root ∈ T.zoneSet p₁' :=
              (T.mem_zoneSubpats.mp hq1).2.1 _ (Pattern.covers_root (T.mem_zoneSubpats.mp hq1).1)
            refine (hfZ_dfs ⟨r₁.root, hr1_z⟩ ⟨q₁.root, hq1_z⟩).mpr ?_
            rw [← hsp.2.1, hmatch, ← hq2'_rt]
            exact (Finset.mem_filter.mp hr₂).2
          exact ⟨r₁, Finset.mem_filter.mpr ⟨hr1, hlt1⟩, hmatch⟩
      have hrank2 : zoneRank p₂' q₂' = zoneRank p₂' q₂ := hrank_eq.symm.trans hrank
      by_contra hne
      have hrt_ne : q₂'.root ≠ q₂.root := fun hrt =>
        (T.zoneSubpats_props hp2v).2.1 q₂' hq2' q₂ hq2 hne q₂'.root
          ⟨Pattern.covers_root (T.mem_zoneSubpats.mp hq2').1,
            hrt ▸ Pattern.covers_root (T.mem_zoneSubpats.mp hq2).1⟩
      have hlt_strict : ∀ a b, a ∈ T.zoneSubpats p₂' → b ∈ T.zoneSubpats p₂' →
          T.DfsLt a.root b.root → zoneRank p₂' a < zoneRank p₂' b := by
        intro a b ha _ hab
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun r hr => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1,
            T.dfsLt_trans (Finset.mem_filter.mp hr).2 hab⟩, fun heq => ?_⟩
        have ha_mem : a ∈ (T.zoneSubpats p₂').filter fun r => T.DfsLt r.root b.root :=
          Finset.mem_filter.mpr ⟨ha, hab⟩
        rw [← heq] at ha_mem
        exact T.dfsLt_irrefl a.root (Finset.mem_filter.mp ha_mem).2
      rcases T.dfsLt_trichotomy q₂'.root q₂.root with h | h | h
      · exact absurd hrank2 (ne_of_lt (hlt_strict q₂' q₂ hq2' hq2 h))
      · exact hrt_ne h
      · exact absurd hrank2 (ne_of_gt (hlt_strict q₂ q₂' hq2 hq2' h))
    subst q₂'
    -- Step 2: Restrict `fZ` to `e_q : V[q₁] ≃ V[q₂]` and verify ALL 7 conjuncts of `P.PatternIso`!
    have hq1v := (T.mem_zoneSubpats.mp hq1).1
    have hq2v := (T.mem_zoneSubpats.mp hq2).1
    let e_q : {x // q₁.Covers T x} ≃ {x // q₂.Covers T x} :=
      { toFun := fun x =>
          let u : {z // z ∈ T.zoneSet p₁'} := ⟨x.1, (T.mem_zoneSubpats.mp hq1).2.1 x.1 x.2⟩
          ⟨(fZ u).1, (hq2'_cov u).mp x.2⟩
        invFun := fun y =>
          let v : {z // z ∈ T.zoneSet p₂'} := ⟨y.1, (T.mem_zoneSubpats.mp hq2).2.1 y.1 y.2⟩
          ⟨(fZ.symm v).1, (hq2'_cov (fZ.symm v)).mpr (by simpa using y.2)⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp) }
    have heq_succ : ∀ (x y : {z // q₁.Covers T z}) (i : Fin k),
        T.succ x.1 i = some y.1 ↔ T.succ (e_q x).1 i = some (e_q y).1 := fun x y i =>
      hfZ_succ ⟨x.1, (T.mem_zoneSubpats.mp hq1).2.1 x.1 x.2⟩
        ⟨y.1, (T.mem_zoneSubpats.mp hq1).2.1 y.1 y.2⟩ i
    have heq_anc : ∀ (x y : {z // q₁.Covers T z}),
        T.Anc x.1 y.1 ↔ T.Anc (e_q x).1 (e_q y).1 := fun x y =>
      hfZ_anc ⟨x.1, (T.mem_zoneSubpats.mp hq1).2.1 x.1 x.2⟩
        ⟨y.1, (T.mem_zoneSubpats.mp hq1).2.1 y.1 y.2⟩
    have heq_lab : ∀ (x : {z // q₁.Covers T z}) (a : A),
        T.label x.1 a ↔ T.label (e_q x).1 a := fun x a =>
      hfZ_lab ⟨x.1, (T.mem_zoneSubpats.mp hq1).2.1 x.1 x.2⟩ a
    have heq_hole : ∀ (x : {z // q₁.Covers T z}) (i : Fin k),
        q₁.HoleEdge T x.1 i ↔ q₂.HoleEdge T (e_q x).1 i := by
      -- For `q ∈ zoneSubpats p'` and `x ∈ V[q]`, `q.HoleEdge T x i ↔ (T.succ x i).isSome ∧
      -- ¬ ∃ c ∈ V[q], T.succ x i = some c`!
      have hhole_char : ∀ {q : Pattern n} (hq : q.IsValid T) (x : {z // q.Covers T z}) (i : Fin k),
          q.HoleEdge T x.1 i ↔
            (T.succ x.1 i).isSome ∧ ¬ ∃ c : {z // q.Covers T z}, T.succ x.1 i = some c.1 := by
        intro q hq x i
        constructor
        · intro hh
          cases q with
          | subtree _ => exact hh.elim
          | context _ w =>
              simp only [Pattern.holeEdge_context] at hh
              refine ⟨by simp [hh], fun ⟨c, hc⟩ => ?_⟩
              have hcw : c.1 = w := Option.some.inj (hc.symm.trans hh)
              exact c.2.2 (by rw [hcw]; exact T.anc_refl w)
        · rintro ⟨hs, hno⟩
          have hxc : T.succ x.1 i = some ((T.succ x.1 i).get hs) := (Option.some_get hs).symm
          have hnc : ¬ q.Covers T ((T.succ x.1 i).get hs) := fun hc => hno ⟨⟨_, hc⟩, hxc⟩
          exact holeEdge_of_not_covers_child_arb hq x.2 hxc hnc
      intro x i
      rw [hhole_char hq1v x i, hhole_char hq2v (e_q x) i]
      refine and_congr (hfZ_hasRealChild ⟨x.1, (T.mem_zoneSubpats.mp hq1).2.1 x.1 x.2⟩ i)
        (not_congr ⟨fun ⟨c, hc⟩ => ⟨e_q c, (heq_succ x c i).mp hc⟩,
          fun ⟨c, hc⟩ => ⟨e_q.symm c, (heq_succ x (e_q.symm c) i).mpr (by simpa using hc)⟩⟩)
    have heq_isCtx : q₁.isContext = q₂.isContext := by
      have hctx_iff : ∀ {q : Pattern n}, q.IsValid T →
          (q.isContext = true ↔ ∃ x : {z // q.Covers T z}, ∃ i, q.HoleEdge T x.1 i) := by
        intro q hq
        cases q with
        | subtree _ => simp [Pattern.isContext_subtree, Pattern.holeEdge_subtree]
        | context _ _ =>
            simp only [Pattern.isContext_context, true_iff]
            obtain ⟨⟨u, i⟩, ⟨hcov, hsu⟩, _⟩ := Pattern.exists_unique_holeEdge hq
            exact ⟨⟨u, hcov⟩, i, hsu⟩
      rw [Bool.eq_iff_iff, hctx_iff hq1v, hctx_iff hq2v]
      exact ⟨fun ⟨x, i, hh⟩ => ⟨e_q x, i, (heq_hole x i).mp hh⟩,
        fun ⟨y, i, hh⟩ => ⟨e_q.symm y, i, (heq_hole (e_q.symm y) i).mpr (by simpa using hh)⟩⟩
    -- Key transfer of `r' ∈ P'.patterns` with `r'.Subpat T' p₁'` to `P'`-subpatterns of `p₂'`!
    have hmap_subP' : ∀ r' ∈ P'.patterns, r'.Subpat T' p₁' →
        ∃ r₂' ∈ P'.patterns, r₂'.Subpat T' p₂' ∧
          ∀ u : {x // x ∈ T.zoneSet p₁'}, u.1 ∈ T.zoneSet r' ↔ (fZ u).1 ∈ T.zoneSet r₂' := by
      intro r' hr' hr'p1
      have hcov_r' : ∀ r₂' ∈ P'.patterns, r₂'.Subpat T' p₂' →
          (∀ z : {x // p₁'.Covers T' x}, r'.Covers T' z.1 ↔ r₂'.Covers T' (e z).1) →
          ∀ u : {x // x ∈ T.zoneSet p₁'}, u.1 ∈ T.zoneSet r' ↔ (fZ u).1 ∈ T.zoneSet r₂' := by
        intro r₂' _ _ hcr u
        -- Note: `idx ∈ zone(u)` iff `T'.Anc (phi u) idx` and no intermediate `label none`!
        have hzone_mem : ∀ (w : Fin n) (idx : Fin T.binEmbedCodes.card),
            T.binEmbedOwner idx = w ↔
              T'.Anc (T.binEmbedPhi w) idx ∧
              ∀ z, T'.ProperAnc (T.binEmbedPhi w) z → T'.Anc z idx → ¬ T'.label z none := by
          intro w idx
          constructor
          · intro hown
            refine ⟨hown ▸ T.binEmbedTree_anc_owner idx, fun z hwz hzidx hzlab => ?_⟩
            have hzown : T.binEmbedOwner z = w :=
              T.anc_antisymm (hown ▸ T.binEmbedTree_owner_anc hzidx)
                (T.binEmbedOwner_phi w ▸ T.binEmbedTree_owner_anc
                  (Relation.TransGen.to_reflTransGen hwz))
            exact (T'.properAnc_iff.mp hwz).2
              (by rw [(T.binEmbedTree_label_none z).mp hzlab, hzown])
          · rintro ⟨hwidx, hno⟩
            by_contra hne
            have hw_anc : T.Anc w (T.binEmbedOwner idx) :=
              T.binEmbedOwner_phi w ▸ T.binEmbedTree_owner_anc hwidx
            have hpa : T'.ProperAnc (T.binEmbedPhi w) (T.binEmbedPhi (T.binEmbedOwner idx)) :=
              T'.properAnc_iff.mpr ⟨(T.binEmbedTree_anc_phi _ _).mpr hw_anc,
                fun h => hne (T.binEmbedPhi_strictMono.injective h).symm⟩
            exact hno _ hpa (T.binEmbedTree_anc_owner idx)
              ((T.binEmbedTree_label_none _).mpr (by rw [binEmbedOwner_phi]))
        rw [T.mem_zoneSet, T.mem_zoneSet]
        have huφ : p₁'.Covers T' (T.binEmbedPhi u.1) :=
          (T.mem_zoneSet.mp u.2) _ (T.binEmbedOwner_phi u.1)
        constructor
        · intro hu idx hown
          have hcov2 : p₂'.Covers T' idx := (T.mem_zoneSet.mp (fZ u).2) idx hown
          have hpre_own : T.binEmbedOwner (e.symm ⟨idx, hcov2⟩).1 = u.1 := by
            rw [hzone_mem]
            obtain ⟨hanc2, hmid2⟩ := (hzone_mem (fZ u).1 idx).mp hown
            refine ⟨(he_anc ⟨T.binEmbedPhi u.1, huφ⟩ (e.symm ⟨idx, hcov2⟩)).mpr
              (by simpa [hfZ_phi u] using hanc2), fun z huz hzi hzlab => ?_⟩
            have hzcov : p₁'.Covers T' z :=
              Pattern.covers_convex huφ
                (Relation.TransGen.to_reflTransGen huz) hzi (e.symm ⟨idx, hcov2⟩).2
            exact hmid2 (e ⟨z, hzcov⟩).1
              (hfZ_phi u ▸ (he_pa ⟨T.binEmbedPhi u.1, huφ⟩ ⟨z, hzcov⟩).mp huz)
              (by simpa using (he_anc ⟨z, hzcov⟩ (e.symm ⟨idx, hcov2⟩)).mp hzi)
              ((helab ⟨z, hzcov⟩ none).mp hzlab)
          have h1 := (hcr (e.symm ⟨idx, hcov2⟩)).mp (hu _ hpre_own)
          simpa using h1
        · intro hfu idx hown
          have hcov1 : p₁'.Covers T' idx := (T.mem_zoneSet.mp u.2) idx hown
          have himg_own : T.binEmbedOwner (e ⟨idx, hcov1⟩).1 = (fZ u).1 := by
            rw [hzone_mem]
            obtain ⟨hanc1, hmid1⟩ := (hzone_mem u.1 idx).mp hown
            refine ⟨hfZ_phi u ▸ (he_anc ⟨T.binEmbedPhi u.1, huφ⟩ ⟨idx, hcov1⟩).mp hanc1,
              fun z huz hzi hzlab => ?_⟩
            have hzcov : p₂'.Covers T' z :=
              Pattern.covers_convex ((T.mem_zoneSet.mp (fZ u).2) _ (T.binEmbedOwner_phi _))
                (Relation.TransGen.to_reflTransGen huz) hzi (e ⟨idx, hcov1⟩).2
            exact hmid1 (e.symm ⟨z, hzcov⟩).1
              ((he_pa ⟨T.binEmbedPhi u.1, huφ⟩ (e.symm ⟨z, hzcov⟩)).mpr
                (by simpa [hfZ_phi u] using huz))
              ((he_anc (e.symm ⟨z, hzcov⟩) ⟨idx, hcov1⟩).mpr (by simpa using hzi))
              ((helab (e.symm ⟨z, hzcov⟩) none).mpr (by simpa using hzlab))
          exact (hcr ⟨idx, hcov1⟩).mpr (hfu _ himg_own)
      cases r' with
      | subtree a =>
          have hac : p₁'.Covers T' a := hr'p1 a (T'.anc_refl a)
          obtain ⟨hr2, hr2p2⟩ := (hesub ⟨a, hac⟩).mp ⟨hr', hr'p1⟩
          refine ⟨Pattern.subtree (e ⟨a, hac⟩).1, hr2, hr2p2, hcov_r' _ hr2 hr2p2 fun z => ?_⟩
          exact he_anc ⟨a, hac⟩ z
      | context a b =>
          have hac : p₁'.Covers T' a := hr'p1 a (Pattern.covers_root (P'.all_valid _ hr'))
          by_cases hbc : p₁'.Covers T' b
          · obtain ⟨hr2, hr2p2⟩ := (hectxs ⟨a, hac⟩ ⟨b, hbc⟩).mp ⟨hr', hr'p1⟩
            refine ⟨Pattern.context (e ⟨a, hac⟩).1 (e ⟨b, hbc⟩).1, hr2, hr2p2,
              hcov_r' _ hr2 hr2p2 fun z => ?_⟩
            exact and_congr (he_anc ⟨a, hac⟩ z) (not_congr (he_anc ⟨b, hbc⟩ z))
          · -- `b` is not covered by `p₁'`, so `b` must be the hole `w₁'` of `p₁'`!
            obtain ⟨⟨u, d⟩, ⟨hucov, hsu⟩, _⟩ := Pattern.exists_unique_holeEdge (P'.all_valid _ hr')
            have hu_p1 : p₁'.Covers T' u := hr'p1 u hucov
            have hhole_p1 : p₁'.HoleEdge T' u d :=
              holeEdge_of_not_covers_child_arb hp1v hu_p1 hsu hbc
            have hpat_cases : ∀ q : Pattern T.binEmbedCodes.card,
                (∃ r, q = .subtree r) ∨ (∃ r w, q = .context r w) := fun q => by
              cases q with
              | subtree r => exact Or.inl ⟨r, rfl⟩
              | context r w => exact Or.inr ⟨r, w, rfl⟩
            rcases hpat_cases p₁' with ⟨r₁', hp1_c⟩ | ⟨r₁', w₁', hp1_c⟩
            · have : (Pattern.subtree r₁').HoleEdge T' u d := hp1_c ▸ hhole_p1
              exact this.elim
            · have hhole1 : (Pattern.context r₁' w₁').HoleEdge T' u d := hp1_c ▸ hhole_p1
              have hbw : b = w₁' := Option.some.inj (hsu.symm.trans hhole1)
              subst b
              have hex2 : ∃ w₂', p₂' = Pattern.context p₂'.root w₂' ∧
                  Pattern.context (e ⟨a, hac⟩).1 w₂' ∈ P'.patterns ∧
                  (Pattern.context (e ⟨a, hac⟩).1 w₂').Subpat T' p₂' :=
                (hectxh ⟨a, hac⟩).mp ⟨w₁', by rw [hp1_c]; rfl, hr', hr'p1⟩
              obtain ⟨w₂', hp2_c, hr2, hr2p2⟩ := hex2
              refine ⟨Pattern.context (e ⟨a, hac⟩).1 w₂', hr2, hr2p2,
                hcov_r' _ hr2 hr2p2 fun z => ?_⟩
              have hnz1 : ¬ T'.Anc w₁' z.1 :=
                (hp1_c ▸ z.2 : (Pattern.context r₁' w₁').Covers T' z.1).2
              have hnz2 : ¬ T'.Anc w₂' (e z).1 :=
                (hp2_c ▸ (e z).2 : (Pattern.context p₂'.root w₂').Covers T' (e z).1).2
              exact and_congr (he_anc ⟨a, hac⟩ z) (iff_of_true hnz1 hnz2)
    -- Symmetric helper for `e_q`-transfer of ANY subpattern `r` of `q₁`
    have hpat_transfer : ∀ (r₁ r₂ : Pattern n),
        r₁.IsValid T → r₂.IsValid T → r₁.Subpat T q₁ → r₂.Subpat T q₂ →
        (∀ x : {z // q₁.Covers T z}, r₁.Covers T x.1 ↔ r₂.Covers T (e_q x).1) →
        r₁ ∈ P.patterns → r₂ ∈ P.patterns := by
      intro r₁ r₂ hr1v hr2v hr1q1 hr2q2 hcov hr1P
      by_cases heq : r₁ = q₁
      · subst heq
        have hr2_eq : r₂ = q₂ := Pattern.subpat_antisymm hr2v hq2v hr2q2 fun y hy => by
          simpa using (hcov (e_q.symm ⟨y, hy⟩)).mp (e_q.symm ⟨y, hy⟩).2
        rw [hr2_eq]; exact (T.mem_zoneHierDef_patterns P').mpr ⟨p₂', hp2', hq2⟩
      · obtain ⟨r₁', hr1'P, hr1_in⟩ := (T.mem_zoneHierDef_patterns P').mp hr1P
        have hr1'_lt : r₁'.StrictSubpat T' p₁' :=
          T.zoneHierDef_strictSubpat_lt_owner P' hp1' hr1'P hq1 hr1_in ⟨hr1q1, heq⟩
        obtain ⟨r₂', hr2'P, hr2'_sub, hr_zone_iff⟩ := hmap_subP' r₁' hr1'P hr1'_lt.1
        have hr2_in_Z : ∀ y, r₂.Covers T y → y ∈ T.zoneSet r₂' := by
          intro y hy
          have hyq2 : q₂.Covers T y := hr2q2 y hy
          have hy1 : r₁.Covers T (e_q.symm ⟨y, hyq2⟩).1 :=
            (hcov (e_q.symm ⟨y, hyq2⟩)).mpr (by simpa using hy)
          have h1Z := (T.mem_zoneSubpats.mp hr1_in).2.1 _ hy1
          have h2Z := (hr_zone_iff ⟨(e_q.symm ⟨y, hyq2⟩).1,
            (T.mem_zoneSubpats.mp hq1).2.1 _ (e_q.symm ⟨y, hyq2⟩).2⟩).mp h1Z
          simpa [e_q] using h2Z
        have hr2_max : r₂ ∈ T.zoneSubpats r₂' := by
          rw [T.mem_zoneSubpats]
          refine ⟨hr2v, hr2_in_Z, fun s hs hsZ hr2s => ?_⟩
          -- `s` is valid inside `zoneSet r₂' ⊆ zoneSet p₂'` and meets `q₂`, so `s.Subpat T q₂`!
          have hs_in_p2 : ∀ y, s.Covers T y → y ∈ T.zoneSet p₂' := fun y hy =>
            T.mem_zoneSet.mpr fun idx hown => hr2'_sub idx (T.mem_zoneSet.mp (hsZ y hy) idx hown)
          obtain ⟨q₂'', hq2'', hsq2''⟩ := (T.zoneSubpats_props hp2v).1 s hs hs_in_p2
          have hq2''_eq : q₂'' = q₂ := by
            by_contra hne
            exact (T.zoneSubpats_props hp2v).2.1 q₂'' hq2'' q₂ hq2 hne r₂.root
              ⟨hsq2'' _ (hr2s _ (Pattern.covers_root hr2v)), hr2q2 _ (Pattern.covers_root hr2v)⟩
          subst q₂''
          -- Pull `s` back via `e_q.symm` to show `s` maps into `r₁`!
          have hs_rt_q2 : q₂.Covers T s.root := hsq2'' _ (Pattern.covers_root hs)
          let s_rt₁ := (e_q.symm ⟨s.root, hs_rt_q2⟩).1
          -- Show `∀ y, s.Covers T y → r₂.Covers T y` by walking down `V[s]`.
          have hr1_cov_s : ∀ y, s.Covers T y → r₂.Covers T y := by
            have hs_r1 : r₁.Covers T s_rt₁ := by
              -- `s` covers `r₂.root`, so `T.Anc s.root r₂.root`, hence `T.Anc s_rt₁ r₁.root`!
              have hanc_s_r2 : T.Anc s.root r₂.root :=
                Pattern.anc_root_of_covers (hr2s _ (Pattern.covers_root hr2v))
              have hr2_rt_q2 : q₂.Covers T r₂.root := hr2q2 _ (Pattern.covers_root hr2v)
              have hr1_rt_q1 : q₁.Covers T r₁.root := hr1q1 _ (Pattern.covers_root hr1v)
              have heq_rt : (e_q ⟨r₁.root, hr1_rt_q1⟩).1 = r₂.root := by
                have h1 : T.Anc r₂.root (e_q ⟨r₁.root, hr1_rt_q1⟩).1 :=
                  Pattern.anc_root_of_covers ((hcov ⟨r₁.root, hr1_rt_q1⟩).mp
                    (Pattern.covers_root hr1v))
                have h2 : T.Anc r₁.root (e_q.symm ⟨r₂.root, hr2_rt_q2⟩).1 :=
                  Pattern.anc_root_of_covers ((hcov (e_q.symm ⟨r₂.root, hr2_rt_q2⟩)).mpr
                    (by simpa using Pattern.covers_root hr2v))
                exact T.anc_antisymm (by simpa using (heq_anc ⟨r₁.root, hr1_rt_q1⟩
                  (e_q.symm ⟨r₂.root, hr2_rt_q2⟩)).mp h2) h1
              have hanc_s1_r1 : T.Anc s_rt₁ r₁.root :=
                (heq_anc (e_q.symm ⟨s.root, hs_rt_q2⟩) ⟨r₁.root, hr1_rt_q1⟩).mpr
                  (by simpa [heq_rt] using hanc_s_r2)
              -- Walk down `s_rt₁ → ... → r₁.root` inside `V[s]` to show `u₁ = r₁`.
              have hs_rt1_Z : s_rt₁ ∈ T.zoneSet r₁' := by
                have h := (hr_zone_iff ⟨s_rt₁, (T.mem_zoneSubpats.mp hq1).2.1 _
                  (e_q.symm ⟨s.root, hs_rt_q2⟩).2⟩).mpr
                apply h; simpa [e_q, s_rt₁] using hsZ s.root (Pattern.covers_root hs)
              obtain ⟨u₁, hu1, hu1_cov⟩ :=
                (T.zoneSubpats_props (P'.all_valid r₁' hr1'P)).2.2.1 s_rt₁ hs_rt1_Z
              have hu1_cov_r1 : u₁.Covers T r₁.root := by
                have haux : ∀ y, T.Anc s.root y → (hy : s.Covers T y) →
                    u₁.Covers T (e_q.symm ⟨y, hsq2'' y hy⟩).1 := by
                  intro y hsy
                  induction hsy with
                  | refl => intro _; exact hu1_cov
                  | tail hsy' he ih =>
                      rename_i a b
                      intro hsb
                      have hsa : s.Covers T a := Pattern.covers_convex (Pattern.covers_root hs) hsy'
                        (Relation.ReflTransGen.single he) hsb
                      obtain ⟨i, hi⟩ := he
                      have he1 : T.Edge (e_q.symm ⟨a, hsq2'' a hsa⟩).1
                          (e_q.symm ⟨b, hsq2'' b hsb⟩).1 :=
                        ⟨i, (heq_succ (e_q.symm ⟨a, hsq2'' a hsa⟩)
                          (e_q.symm ⟨b, hsq2'' b hsb⟩) i).mpr (by simpa using hi)⟩
                      have hb1Z : (e_q.symm ⟨b, hsq2'' b hsb⟩).1 ∈ T.zoneSet r₁' := by
                        have h := (hr_zone_iff ⟨_, (T.mem_zoneSubpats.mp hq1).2.1 _
                          (e_q.symm ⟨b, hsq2'' b hsb⟩).2⟩).mpr
                        apply h; simpa [e_q] using hsZ b hsb
                      exact (T.zoneSubpats_props (P'.all_valid r₁' hr1'P)).2.2.2.1 u₁ hu1 _ _
                        (ih hsa) he1 hb1Z
                have h := haux r₂.root hanc_s_r2 (hr2s _ (Pattern.covers_root hr2v))
                have hrt_symm : (e_q.symm ⟨r₂.root, hr2_rt_q2⟩).1 = r₁.root := by
                  have : (⟨r₂.root, hr2_rt_q2⟩ : {z // q₂.Covers T z}) =
                      e_q ⟨r₁.root, hr1_rt_q1⟩ := Subtype.ext heq_rt.symm
                  rw [this, Equiv.symm_apply_apply]
                simpa [hrt_symm] using h
              have hu1_eq : u₁ = r₁ := by
                by_contra hne
                exact (T.zoneSubpats_props (P'.all_valid r₁' hr1'P)).2.1 u₁ hu1 r₁ hr1_in hne
                  r₁.root ⟨hu1_cov_r1, Pattern.covers_root hr1v⟩
              exact hu1_eq ▸ hu1_cov
            intro y hsy
            have haux : ∀ z, T.Anc s.root z → (hz : s.Covers T z) →
                r₁.Covers T (e_q.symm ⟨z, hsq2'' z hz⟩).1 := by
              intro z hsz
              induction hsz with
              | refl => intro _; exact hs_r1
              | tail hsz' he ih =>
                  rename_i a b
                  intro hsb
                  have hsa : s.Covers T a := Pattern.covers_convex (Pattern.covers_root hs) hsz'
                    (Relation.ReflTransGen.single he) hsb
                  obtain ⟨i, hi⟩ := he
                  have he1 : T.Edge (e_q.symm ⟨a, hsq2'' a hsa⟩).1
                      (e_q.symm ⟨b, hsq2'' b hsb⟩).1 :=
                    ⟨i, (heq_succ (e_q.symm ⟨a, hsq2'' a hsa⟩)
                      (e_q.symm ⟨b, hsq2'' b hsb⟩) i).mpr (by simpa using hi)⟩
                  have hb1Z : (e_q.symm ⟨b, hsq2'' b hsb⟩).1 ∈ T.zoneSet r₁' := by
                    have h := (hr_zone_iff ⟨_, (T.mem_zoneSubpats.mp hq1).2.1 _
                      (e_q.symm ⟨b, hsq2'' b hsb⟩).2⟩).mpr
                    apply h; simpa [e_q] using hsZ b hsb
                  exact (T.zoneSubpats_props (P'.all_valid r₁' hr1'P)).2.2.2.1 r₁ hr1_in _ _
                    (ih hsa) he1 hb1Z
            simpa using (hcov (e_q.symm ⟨y, hsq2'' y hsy⟩)).mp
              (haux y (Pattern.anc_root_of_covers hsy) hsy)
          exact Pattern.subpat_antisymm hs hr2v hr1_cov_s hr2s
        exact (T.mem_zoneHierDef_patterns P').mpr ⟨r₂', hr2'P, hr2_max⟩
    -- Symmetric transfer from `P'`-subpatterns of `p₂'` back to `p₁'`
    have hmap_subP'_symm : ∀ r₂' ∈ P'.patterns, r₂'.Subpat T' p₂' →
        ∃ r₁' ∈ P'.patterns, r₁'.Subpat T' p₁' ∧
          ∀ v : {x // x ∈ T.zoneSet p₂'}, v.1 ∈ T.zoneSet r₂' ↔ (fZ.symm v).1 ∈ T.zoneSet r₁' := by
      intro r₂' hr2' hr2'p2
      have hcov_r' : ∀ r₁' ∈ P'.patterns, r₁'.Subpat T' p₁' →
          (∀ z : {x // p₂'.Covers T' x}, r₂'.Covers T' z.1 ↔ r₁'.Covers T' (e.symm z).1) →
          ∀ v : {x // x ∈ T.zoneSet p₂'}, v.1 ∈ T.zoneSet r₂' ↔ (fZ.symm v).1 ∈ T.zoneSet r₁' := by
        intro r₁' _ _ hcr v
        have hzone_mem : ∀ (w : Fin n) (idx : Fin T.binEmbedCodes.card),
            T.binEmbedOwner idx = w ↔
              T'.Anc (T.binEmbedPhi w) idx ∧
              ∀ z, T'.ProperAnc (T.binEmbedPhi w) z → T'.Anc z idx → ¬ T'.label z none := by
          intro w idx
          constructor
          · intro hown
            refine ⟨hown ▸ T.binEmbedTree_anc_owner idx, fun z hwz hzidx hzlab => ?_⟩
            have hzown : T.binEmbedOwner z = w :=
              T.anc_antisymm (hown ▸ T.binEmbedTree_owner_anc hzidx)
                (T.binEmbedOwner_phi w ▸ T.binEmbedTree_owner_anc
                  (Relation.TransGen.to_reflTransGen hwz))
            exact (T'.properAnc_iff.mp hwz).2
              (by rw [(T.binEmbedTree_label_none z).mp hzlab, hzown])
          · rintro ⟨hwidx, hno⟩
            by_contra hne
            have hw_anc : T.Anc w (T.binEmbedOwner idx) :=
              T.binEmbedOwner_phi w ▸ T.binEmbedTree_owner_anc hwidx
            have hpa : T'.ProperAnc (T.binEmbedPhi w) (T.binEmbedPhi (T.binEmbedOwner idx)) :=
              T'.properAnc_iff.mpr ⟨(T.binEmbedTree_anc_phi _ _).mpr hw_anc,
                fun h => hne (T.binEmbedPhi_strictMono.injective h).symm⟩
            exact hno _ hpa (T.binEmbedTree_anc_owner idx)
              ((T.binEmbedTree_label_none _).mpr (by rw [binEmbedOwner_phi]))
        rw [T.mem_zoneSet, T.mem_zoneSet]
        constructor
        · intro hv idx hown
          have hcov1 : p₁'.Covers T' idx := (T.mem_zoneSet.mp (fZ.symm v).2) idx hown
          have himg_own : T.binEmbedOwner (e ⟨idx, hcov1⟩).1 = v.1 := by
            rw [hzone_mem]
            obtain ⟨hanc1, hmid1⟩ := (hzone_mem (fZ.symm v).1 idx).mp hown
            have hvφ : p₂'.Covers T' (T.binEmbedPhi v.1) :=
              (T.mem_zoneSet.mp v.2) _ (T.binEmbedOwner_phi v.1)
            have hfzs : (e.symm ⟨T.binEmbedPhi v.1, hvφ⟩).1 = T.binEmbedPhi (fZ.symm v).1 :=
              hfZInv_phi v
            refine ⟨by simpa [hfzs] using (he_anc (e.symm ⟨T.binEmbedPhi v.1, hvφ⟩)
                ⟨idx, hcov1⟩).mp (by simpa [hfzs] using hanc1),
              fun z hvz hzi hzlab => ?_⟩
            have hzcov : p₂'.Covers T' z :=
              Pattern.covers_convex ((T.mem_zoneSet.mp v.2) _ (T.binEmbedOwner_phi v.1))
                (Relation.TransGen.to_reflTransGen hvz) hzi (e ⟨idx, hcov1⟩).2
            exact hmid1 (e.symm ⟨z, hzcov⟩).1
              (hfzs ▸ (he_pa (e.symm ⟨T.binEmbedPhi v.1, hvφ⟩) (e.symm ⟨z, hzcov⟩)).mpr
                (by simpa using hvz))
              ((he_anc (e.symm ⟨z, hzcov⟩) ⟨idx, hcov1⟩).mpr (by simpa using hzi))
              ((helab (e.symm ⟨z, hzcov⟩) none).mpr (by simpa using hzlab))
          simpa using (hcr (e ⟨idx, hcov1⟩)).mp (hv _ himg_own)
        · intro hfv idx hown
          have hcov2 : p₂'.Covers T' idx := (T.mem_zoneSet.mp v.2) idx hown
          have hpre_own : T.binEmbedOwner (e.symm ⟨idx, hcov2⟩).1 = (fZ.symm v).1 := by
            rw [hzone_mem]
            obtain ⟨hanc2, hmid2⟩ := (hzone_mem v.1 idx).mp hown
            have hvφ : p₂'.Covers T' (T.binEmbedPhi v.1) :=
              (T.mem_zoneSet.mp v.2) _ (T.binEmbedOwner_phi v.1)
            have hfzs : (e.symm ⟨T.binEmbedPhi v.1, hvφ⟩).1 = T.binEmbedPhi (fZ.symm v).1 :=
              hfZInv_phi v
            refine ⟨hfzs ▸ (he_anc (e.symm ⟨T.binEmbedPhi v.1, hvφ⟩)
                (e.symm ⟨idx, hcov2⟩)).mpr (by simpa using hanc2),
              fun z hvz hzi hzlab => ?_⟩
            have hzcov : p₁'.Covers T' z :=
              Pattern.covers_convex ((T.mem_zoneSet.mp (fZ.symm v).2) _ (T.binEmbedOwner_phi _))
                (Relation.TransGen.to_reflTransGen hvz) hzi (e.symm ⟨idx, hcov2⟩).2
            exact hmid2 (e ⟨z, hzcov⟩).1
              (by simpa [hfzs] using (he_pa (e.symm ⟨T.binEmbedPhi v.1, hvφ⟩)
                ⟨z, hzcov⟩).mp (by simpa [hfzs] using hvz))
              (by simpa using (he_anc ⟨z, hzcov⟩ (e.symm ⟨idx, hcov2⟩)).mp hzi)
              ((helab ⟨z, hzcov⟩ none).mp hzlab)
          exact (hcr ⟨idx, hcov2⟩).mpr (hfv _ hpre_own)
      cases r₂' with
      | subtree a =>
          have hac : p₂'.Covers T' a := hr2'p2 a (T'.anc_refl a)
          obtain ⟨hr1, hr1p1⟩ :=
            (hesub (e.symm ⟨a, hac⟩)).mpr (by simpa using And.intro hr2' hr2'p2)
          refine ⟨Pattern.subtree (e.symm ⟨a, hac⟩).1, hr1, hr1p1, hcov_r' _ hr1 hr1p1 fun z => ?_⟩
          change T'.Anc a z.1 ↔ T'.Anc (e.symm ⟨a, hac⟩).1 (e.symm z).1
          simpa using (he_anc (e.symm ⟨a, hac⟩) (e.symm z)).symm
      | context a b =>
          have hac : p₂'.Covers T' a := hr2'p2 a (Pattern.covers_root (P'.all_valid _ hr2'))
          by_cases hbc : p₂'.Covers T' b
          · obtain ⟨hr1, hr1p1⟩ := (hectxs (e.symm ⟨a, hac⟩) (e.symm ⟨b, hbc⟩)).mpr
              (by simpa using And.intro hr2' hr2'p2)
            refine ⟨Pattern.context (e.symm ⟨a, hac⟩).1 (e.symm ⟨b, hbc⟩).1, hr1, hr1p1,
              hcov_r' _ hr1 hr1p1 fun z => ?_⟩
            exact and_congr (by simpa using (he_anc (e.symm ⟨a, hac⟩) (e.symm z)).symm)
              (not_congr (by simpa using (he_anc (e.symm ⟨b, hbc⟩) (e.symm z)).symm))
          · obtain ⟨⟨u, d⟩, ⟨hucov, hsu⟩, _⟩ := Pattern.exists_unique_holeEdge (P'.all_valid _ hr2')
            have hu_p2 : p₂'.Covers T' u := hr2'p2 u hucov
            have hhole_p2 : p₂'.HoleEdge T' u d :=
              holeEdge_of_not_covers_child_arb hp2v hu_p2 hsu hbc
            have hpat_cases : ∀ q : Pattern T.binEmbedCodes.card,
                (∃ r, q = .subtree r) ∨ (∃ r w, q = .context r w) := fun q => by
              cases q with
              | subtree r => exact Or.inl ⟨r, rfl⟩
              | context r w => exact Or.inr ⟨r, w, rfl⟩
            rcases hpat_cases p₂' with ⟨r₂', hp2_c⟩ | ⟨r₂', w₂', hp2_c⟩
            · have : (Pattern.subtree r₂').HoleEdge T' u d := hp2_c ▸ hhole_p2
              exact this.elim
            · have hhole2 : (Pattern.context r₂' w₂').HoleEdge T' u d := hp2_c ▸ hhole_p2
              have hbw : b = w₂' := Option.some.inj (hsu.symm.trans hhole2)
              subst b
              have hex1 := (hectxh (e.symm ⟨a, hac⟩)).mpr
                ⟨w₂', by rw [hp2_c]; rfl, by simpa using hr2', by simpa using hr2'p2⟩
              obtain ⟨w₁', hp1_c, hr1, hr1p1⟩ := hex1
              refine ⟨Pattern.context (e.symm ⟨a, hac⟩).1 w₁', hr1, hr1p1,
                hcov_r' _ hr1 hr1p1 fun z => ?_⟩
              have hnz2 : ¬ T'.Anc w₂' z.1 :=
                (hp2_c ▸ z.2 : (Pattern.context r₂' w₂').Covers T' z.1).2
              have hnz1 : ¬ T'.Anc w₁' (e.symm z).1 :=
                (hp1_c ▸ (e.symm z).2 : (Pattern.context p₁'.root w₁').Covers T' (e.symm z).1).2
              exact and_congr (by simpa using (he_anc (e.symm ⟨a, hac⟩) (e.symm z)).symm)
                (iff_of_true hnz2 hnz1)
    have hpat_transfer_symm : ∀ (r₁ r₂ : Pattern n),
        r₁.IsValid T → r₂.IsValid T → r₁.Subpat T q₁ → r₂.Subpat T q₂ →
        (∀ x : {z // q₁.Covers T z}, r₁.Covers T x.1 ↔ r₂.Covers T (e_q x).1) →
        r₂ ∈ P.patterns → r₁ ∈ P.patterns := by
      intro r₁ r₂ hr1v hr2v hr1q1 hr2q2 hcov hr2P
      by_cases heq : r₂ = q₂
      · subst heq
        have hr1_eq : r₁ = q₁ := Pattern.subpat_antisymm hr1v hq1v hr1q1 fun x hx =>
          (hcov ⟨x, hx⟩).mpr (e_q ⟨x, hx⟩).2
        rw [hr1_eq]; exact (T.mem_zoneHierDef_patterns P').mpr ⟨p₁', hp1', hq1⟩
      · obtain ⟨r₂', hr2'P, hr2_in⟩ := (T.mem_zoneHierDef_patterns P').mp hr2P
        have hr2'_lt : r₂'.StrictSubpat T' p₂' :=
          T.zoneHierDef_strictSubpat_lt_owner P' hp2' hr2'P hq2 hr2_in ⟨hr2q2, heq⟩
        obtain ⟨r₁', hr1'P, hr1'_sub, hr_zone_iff⟩ := hmap_subP'_symm r₂' hr2'P hr2'_lt.1
        have hr1_in_Z : ∀ x, r₁.Covers T x → x ∈ T.zoneSet r₁' := by
          intro x hx
          have hxq1 : q₁.Covers T x := hr1q1 x hx
          have hx2 : r₂.Covers T (e_q ⟨x, hxq1⟩).1 := (hcov ⟨x, hxq1⟩).mp hx
          have h2Z := (T.mem_zoneSubpats.mp hr2_in).2.1 _ hx2
          have h1Z := (hr_zone_iff ⟨(e_q ⟨x, hxq1⟩).1,
            (T.mem_zoneSubpats.mp hq2).2.1 _ (e_q ⟨x, hxq1⟩).2⟩).mp h2Z
          simpa [e_q] using h1Z
        have hr1_max : r₁ ∈ T.zoneSubpats r₁' := by
          rw [T.mem_zoneSubpats]
          refine ⟨hr1v, hr1_in_Z, fun s hs hsZ hr1s => ?_⟩
          have hs_in_p1 : ∀ x, s.Covers T x → x ∈ T.zoneSet p₁' := fun x hx =>
            T.mem_zoneSet.mpr fun idx hown => hr1'_sub idx (T.mem_zoneSet.mp (hsZ x hx) idx hown)
          obtain ⟨q₁'', hq1'', hsq1''⟩ := (T.zoneSubpats_props hp1v).1 s hs hs_in_p1
          have hq1''_eq : q₁'' = q₁ := by
            by_contra hne
            exact (T.zoneSubpats_props hp1v).2.1 q₁'' hq1'' q₁ hq1 hne r₁.root
              ⟨hsq1'' _ (hr1s _ (Pattern.covers_root hr1v)), hr1q1 _ (Pattern.covers_root hr1v)⟩
          subst q₁''
          have hs_rt_q1 : q₁.Covers T s.root := hsq1'' _ (Pattern.covers_root hs)
          let s_rt₂ := (e_q ⟨s.root, hs_rt_q1⟩).1
          have hr2_cov_s : ∀ x, s.Covers T x → r₁.Covers T x := by
            have hs_r2 : r₂.Covers T s_rt₂ := by
              have hanc_s_r1 : T.Anc s.root r₁.root :=
                Pattern.anc_root_of_covers (hr1s _ (Pattern.covers_root hr1v))
              have hr1_rt_q1 : q₁.Covers T r₁.root := hr1q1 _ (Pattern.covers_root hr1v)
              have hr2_rt_q2 : q₂.Covers T r₂.root := hr2q2 _ (Pattern.covers_root hr2v)
              have heq_rt : (e_q ⟨r₁.root, hr1_rt_q1⟩).1 = r₂.root := by
                have h1 : T.Anc r₂.root (e_q ⟨r₁.root, hr1_rt_q1⟩).1 :=
                  Pattern.anc_root_of_covers ((hcov ⟨r₁.root, hr1_rt_q1⟩).mp
                    (Pattern.covers_root hr1v))
                have h2 : T.Anc r₁.root (e_q.symm ⟨r₂.root, hr2_rt_q2⟩).1 :=
                  Pattern.anc_root_of_covers ((hcov (e_q.symm ⟨r₂.root, hr2_rt_q2⟩)).mpr
                    (by simpa using Pattern.covers_root hr2v))
                exact T.anc_antisymm (by simpa using (heq_anc ⟨r₁.root, hr1_rt_q1⟩
                  (e_q.symm ⟨r₂.root, hr2_rt_q2⟩)).mp h2) h1
              have hs_rt2_Z : s_rt₂ ∈ T.zoneSet r₂' := by
                have h := (hr_zone_iff ⟨s_rt₂, (T.mem_zoneSubpats.mp hq2).2.1 _
                  (e_q ⟨s.root, hs_rt_q1⟩).2⟩).mpr
                apply h; simpa [e_q, s_rt₂] using hsZ s.root (Pattern.covers_root hs)
              obtain ⟨u₂, hu2, hu2_cov⟩ :=
                (T.zoneSubpats_props (P'.all_valid r₂' hr2'P)).2.2.1 s_rt₂ hs_rt2_Z
              have hu2_cov_r2 : u₂.Covers T r₂.root := by
                have haux : ∀ x, T.Anc s.root x → (hx : s.Covers T x) →
                    u₂.Covers T (e_q ⟨x, hsq1'' x hx⟩).1 := by
                  intro x hsx
                  induction hsx with
                  | refl => intro _; exact hu2_cov
                  | tail hsx' he ih =>
                      rename_i a b
                      intro hsb
                      have hsa : s.Covers T a := Pattern.covers_convex (Pattern.covers_root hs) hsx'
                        (Relation.ReflTransGen.single he) hsb
                      obtain ⟨i, hi⟩ := he
                      have he2 : T.Edge (e_q ⟨a, hsq1'' a hsa⟩).1 (e_q ⟨b, hsq1'' b hsb⟩).1 :=
                        ⟨i, (heq_succ ⟨a, hsq1'' a hsa⟩ ⟨b, hsq1'' b hsb⟩ i).mp hi⟩
                      have hb2Z : (e_q ⟨b, hsq1'' b hsb⟩).1 ∈ T.zoneSet r₂' := by
                        have h := (hr_zone_iff ⟨_, (T.mem_zoneSubpats.mp hq2).2.1 _
                          (e_q ⟨b, hsq1'' b hsb⟩).2⟩).mpr
                        apply h; simpa [e_q] using hsZ b hsb
                      exact (T.zoneSubpats_props (P'.all_valid r₂' hr2'P)).2.2.2.1 u₂ hu2 _ _
                        (ih hsa) he2 hb2Z
                have h := haux r₁.root hanc_s_r1 (hr1s _ (Pattern.covers_root hr1v))
                simpa [heq_rt] using h
              have hu2_eq : u₂ = r₂ := by
                by_contra hne
                exact (T.zoneSubpats_props (P'.all_valid r₂' hr2'P)).2.1 u₂ hu2 r₂ hr2_in hne
                  r₂.root ⟨hu2_cov_r2, Pattern.covers_root hr2v⟩
              exact hu2_eq ▸ hu2_cov
            intro x hsx
            have haux : ∀ z, T.Anc s.root z → (hz : s.Covers T z) →
                r₂.Covers T (e_q ⟨z, hsq1'' z hz⟩).1 := by
              intro z hsz
              induction hsz with
              | refl => intro _; exact hs_r2
              | tail hsz' he ih =>
                  rename_i a b
                  intro hsb
                  have hsa : s.Covers T a := Pattern.covers_convex (Pattern.covers_root hs) hsz'
                    (Relation.ReflTransGen.single he) hsb
                  obtain ⟨i, hi⟩ := he
                  have he2 : T.Edge (e_q ⟨a, hsq1'' a hsa⟩).1 (e_q ⟨b, hsq1'' b hsb⟩).1 :=
                    ⟨i, (heq_succ ⟨a, hsq1'' a hsa⟩ ⟨b, hsq1'' b hsb⟩ i).mp hi⟩
                  have hb2Z : (e_q ⟨b, hsq1'' b hsb⟩).1 ∈ T.zoneSet r₂' := by
                    have h := (hr_zone_iff ⟨_, (T.mem_zoneSubpats.mp hq2).2.1 _
                      (e_q ⟨b, hsq1'' b hsb⟩).2⟩).mpr
                    apply h; simpa [e_q] using hsZ b hsb
                  exact (T.zoneSubpats_props (P'.all_valid r₂' hr2'P)).2.2.2.1 r₂ hr2_in _ _
                    (ih hsa) he2 hb2Z
            exact (hcov ⟨x, hsq1'' x hsx⟩).mpr (haux x (Pattern.anc_root_of_covers hsx) hsx)
          exact Pattern.subpat_antisymm hs hr1v hr2_cov_s hr1s
        exact (T.mem_zoneHierDef_patterns P').mpr ⟨r₁', hr1'P, hr1_max⟩
    -- Helper: `(Pattern.subtree x.1).Subpat T q` iff no `HoleEdge` of `q` is below `x`!
    have hsub_iff : ∀ {q : Pattern n} (hq : q.IsValid T) (x : {z // q.Covers T z}),
        (Pattern.subtree x.1).Subpat T q ↔
          ¬ ∃ u : {z // q.Covers T z}, ∃ i, q.HoleEdge T u.1 i ∧ T.Anc x.1 u.1 := by
      intro q hq x
      cases q with
      | subtree _ =>
          simp only [Pattern.holeEdge_subtree, false_and, exists_false, not_false_eq_true, iff_true]
          exact fun z hxz => T.anc_trans x.2 hxz
      | context r w =>
          obtain ⟨⟨u, i⟩, ⟨hucov, hsu⟩, huniq⟩ := Pattern.exists_unique_holeEdge hq
          constructor
          · rintro hsub ⟨u', i', hh, hxu'⟩
            have := hsub w (T.anc_trans hxu' (Relation.ReflTransGen.single ⟨i', hh⟩))
            exact this.2 (T.anc_refl w)
          · intro hno z hxz
            refine ⟨T.anc_trans x.2.1 hxz, fun hwz => ?_⟩
            rcases T.anc_total_of_anc hxz hwz with hxw | hwx
            · have hpa : T.ProperAnc x.1 w :=
                T.properAnc_iff.mpr ⟨hxw, fun h => x.2.2 (by rw [h]; exact T.anc_refl w)⟩
              exact hno ⟨⟨u, hucov⟩, i, hsu, T.anc_parent_of_properAnc hpa ⟨i, hsu⟩⟩
            · exact x.2.2 hwx
    -- Helper: `(Pattern.context x.1 y.1).Subpat T q` iff `T.ProperAnc x.1 y.1` and any `HoleEdge`
    -- of `q` below `x` is also below `y`!
    have hctx_sub_iff : ∀ {q : Pattern n} (hq : q.IsValid T) (x y : {z // q.Covers T z}),
        (T.ProperAnc x.1 y.1 ∧ (Pattern.context x.1 y.1).Subpat T q) ↔
          T.ProperAnc x.1 y.1 ∧
          ∀ u : {z // q.Covers T z}, ∀ i, q.HoleEdge T u.1 i → T.Anc x.1 u.1 → T.Anc y.1 u.1 := by
      intro q hq x y
      refine and_congr Iff.rfl ?_
      cases q with
      | subtree _ =>
          simp only [Pattern.holeEdge_subtree, IsEmpty.forall_iff, implies_true, iff_true]
          exact fun z hz => T.anc_trans x.2 hz.1
      | context r w =>
          obtain ⟨⟨u, i⟩, ⟨hucov, hsu⟩, _⟩ := Pattern.exists_unique_holeEdge hq
          constructor
          · intro hsub u' i' hh hxu'
            by_contra hnyu'
            have hnyw : ¬ T.Anc y.1 w := fun hyw =>
              hnyu' (T.anc_parent_of_properAnc
                (T.properAnc_iff.mpr ⟨hyw, fun h => y.2.2 (by rw [h]; exact T.anc_refl w)⟩)
                ⟨i', hh⟩)
            have hw_cov : (Pattern.context x.1 y.1).Covers T w :=
              ⟨T.anc_trans hxu' (Relation.ReflTransGen.single ⟨i', hh⟩), hnyw⟩
            exact (hsub w hw_cov).2 (T.anc_refl w)
          · intro hle z ⟨hxz, hnyz⟩
            refine ⟨T.anc_trans x.2.1 hxz, fun hwz => ?_⟩
            rcases T.anc_total_of_anc hxz hwz with hxw | hwx
            · have hpa : T.ProperAnc x.1 w :=
                T.properAnc_iff.mpr ⟨hxw, fun h => x.2.2 (by rw [h]; exact T.anc_refl w)⟩
              have hyu := hle ⟨u, hucov⟩ i hsu (T.anc_parent_of_properAnc hpa ⟨i, hsu⟩)
              exact hnyz (T.anc_trans hyu (T.anc_trans (Relation.ReflTransGen.single ⟨i, hsu⟩) hwz))
            · exact x.2.2 hwx
    -- Helper for the 7th conjunct: `∃ w, q = context q.root w ∧ T.ProperAnc x.1 w` iff `∃ u i,
    -- q.HoleEdge u i ∧ T.Anc x.1 u`
    have hctxh_valid_iff : ∀ {q : Pattern n} (hq : q.IsValid T) (x : {z // q.Covers T z}),
        (∃ w, q = Pattern.context q.root w ∧ T.ProperAnc x.1 w) ↔
          ∃ u : {z // q.Covers T z}, ∃ i, q.HoleEdge T u.1 i ∧ T.Anc x.1 u.1 := by
      intro q hq x
      cases q with
      | subtree _ => simp [Pattern.holeEdge_subtree]
      | context r w =>
          obtain ⟨⟨u, i⟩, ⟨hucov, hsu⟩, _⟩ := Pattern.exists_unique_holeEdge hq
          constructor
          · rintro ⟨w', heq, hxw'⟩
            injection heq with _ hw'; subst hw'
            exact ⟨⟨u, hucov⟩, i, hsu, T.anc_parent_of_properAnc hxw' ⟨i, hsu⟩⟩
          · rintro ⟨u', i', hh, hxu'⟩
            exact ⟨w, rfl, T.properAnc_of_anc_of_properAnc hxu' (Relation.TransGen.single ⟨i', hh⟩)⟩
    refine ⟨e_q, heq_isCtx, heq_succ, heq_lab, heq_hole, ?_, ?_, ?_⟩
    · -- 5. Subtree subpatterns
      intro x
      have hsub_eq :
          (Pattern.subtree x.1).Subpat T q₁ ↔ (Pattern.subtree (e_q x).1).Subpat T q₂ := by
        rw [hsub_iff hq1v x, hsub_iff hq2v (e_q x)]
        exact not_congr
          ⟨fun ⟨u, i, hh, ha⟩ => ⟨e_q u, i, (heq_hole u i).mp hh, (heq_anc x u).mp ha⟩,
           fun ⟨u, i, hh, ha⟩ => ⟨e_q.symm u, i, (heq_hole (e_q.symm u) i).mpr (by simpa using hh),
             (heq_anc x (e_q.symm u)).mpr (by simpa using ha)⟩⟩
      constructor
      · rintro ⟨hmem, hsub⟩
        have hsub2 := hsub_eq.mp hsub
        exact ⟨hpat_transfer (.subtree x.1) (.subtree (e_q x).1) trivial trivial hsub hsub2
          (fun z => heq_anc x z) hmem, hsub2⟩
      · rintro ⟨hmem, hsub⟩
        have hsub1 := hsub_eq.mpr hsub
        exact ⟨hpat_transfer_symm (.subtree x.1) (.subtree (e_q x).1) trivial trivial hsub1 hsub
          (fun z => heq_anc x z) hmem, hsub1⟩
    · -- 6. Internal context subpatterns
      intro x y
      have hpa_eq : T.ProperAnc x.1 y.1 ↔ T.ProperAnc (e_q x).1 (e_q y).1 := by
        simp only [T.properAnc_iff, heq_anc]
        exact and_congr Iff.rfl
          ⟨fun h he => h (congrArg Subtype.val (e_q.injective (Subtype.ext he))),
           fun h he => h (congrArg Subtype.val (congrArg e_q (Subtype.ext he)))⟩
      have hctx_eq : (T.ProperAnc x.1 y.1 ∧ (Pattern.context x.1 y.1).Subpat T q₁) ↔
          (T.ProperAnc (e_q x).1 (e_q y).1 ∧
            (Pattern.context (e_q x).1 (e_q y).1).Subpat T q₂) := by
        rw [hctx_sub_iff hq1v x y, hctx_sub_iff hq2v (e_q x) (e_q y)]
        refine and_congr hpa_eq ⟨fun h u i hh ha => ?_, fun h u i hh ha => ?_⟩
        · have h1 := h (e_q.symm u) i ((heq_hole (e_q.symm u) i).mpr (by simpa using hh))
            ((heq_anc x (e_q.symm u)).mpr (by simpa using ha))
          simpa using (heq_anc y (e_q.symm u)).mp h1
        · exact (heq_anc y u).mpr (h (e_q u) i ((heq_hole u i).mp hh) ((heq_anc x u).mp ha))
      constructor
      · rintro ⟨hmem, hsub⟩
        have hpa1 : T.ProperAnc x.1 y.1 := P.all_valid _ hmem
        obtain ⟨hpa2, hsub2⟩ := hctx_eq.mp ⟨hpa1, hsub⟩
        exact ⟨hpat_transfer (.context x.1 y.1) (.context (e_q x).1 (e_q y).1) hpa1 hpa2 hsub hsub2
          (fun z => and_congr (heq_anc x z) (not_congr (heq_anc y z))) hmem, hsub2⟩
      · rintro ⟨hmem, hsub⟩
        have hpa2 : T.ProperAnc (e_q x).1 (e_q y).1 := P.all_valid _ hmem
        obtain ⟨hpa1, hsub1⟩ := hctx_eq.mpr ⟨hpa2, hsub⟩
        exact ⟨hpat_transfer_symm (.context x.1 y.1) (.context (e_q x).1 (e_q y).1) hpa1 hpa2
          hsub1 hsub (fun z => and_congr (heq_anc x z) (not_congr (heq_anc y z))) hmem, hsub1⟩
    · -- 7. Hole-sharing context subpatterns
      intro x
      constructor
      · rintro ⟨w₁, hq1_eq, hmem, hsub⟩
        have hpa1 : T.ProperAnc x.1 w₁ := P.all_valid _ hmem
        obtain ⟨u, i, hh, hxu⟩ := (hctxh_valid_iff hq1v x).mp ⟨w₁, hq1_eq, hpa1⟩
        obtain ⟨w₂, hq2_eq, hpa2⟩ := (hctxh_valid_iff hq2v (e_q x)).mpr
          ⟨e_q u, i, (heq_hole u i).mp hh, (heq_anc x u).mp hxu⟩
        have hsub2 : (Pattern.context (e_q x).1 w₂).Subpat T q₂ := by
          intro z ⟨hxz, hnw2z⟩
          have hx2 : (Pattern.context q₂.root w₂).Covers T (e_q x).1 := hq2_eq ▸ (e_q x).2
          rw [hq2_eq]
          exact ⟨T.anc_trans hx2.1 hxz, hnw2z⟩
        have hcov : ∀ z : {u // q₁.Covers T u},
            (Pattern.context x.1 w₁).Covers T z.1 ↔
              (Pattern.context (e_q x).1 w₂).Covers T (e_q z).1 := by
          intro z
          have hnz1 : ¬ T.Anc w₁ z.1 := (hq1_eq ▸ z.2 : (Pattern.context q₁.root w₁).Covers T z.1).2
          have hnz2 : ¬ T.Anc w₂ (e_q z).1 :=
            (hq2_eq ▸ (e_q z).2 : (Pattern.context q₂.root w₂).Covers T (e_q z).1).2
          exact and_congr (heq_anc x z) (iff_of_true hnz1 hnz2)
        exact ⟨w₂, hq2_eq, hpat_transfer (.context x.1 w₁) (.context (e_q x).1 w₂) hpa1 hpa2
          hsub hsub2 hcov hmem, hsub2⟩
      · rintro ⟨w₂, hq2_eq, hmem, hsub⟩
        have hpa2 : T.ProperAnc (e_q x).1 w₂ := P.all_valid _ hmem
        obtain ⟨u, i, hh, hxu⟩ := (hctxh_valid_iff hq2v (e_q x)).mp ⟨w₂, hq2_eq, hpa2⟩
        obtain ⟨w₁, hq1_eq, hpa1⟩ := (hctxh_valid_iff hq1v x).mpr
          ⟨e_q.symm u, i, (heq_hole (e_q.symm u) i).mpr (by simpa using hh),
            (heq_anc x (e_q.symm u)).mpr (by simpa using hxu)⟩
        have hsub1 : (Pattern.context x.1 w₁).Subpat T q₁ := by
          intro z ⟨hxz, hnw1z⟩
          have hx1 : (Pattern.context q₁.root w₁).Covers T x.1 := hq1_eq ▸ x.2
          rw [hq1_eq]
          exact ⟨T.anc_trans hx1.1 hxz, hnw1z⟩
        have hcov : ∀ z : {u // q₁.Covers T u},
            (Pattern.context x.1 w₁).Covers T z.1 ↔
              (Pattern.context (e_q x).1 w₂).Covers T (e_q z).1 := by
          intro z
          have hnz1 : ¬ T.Anc w₁ z.1 := (hq1_eq ▸ z.2 : (Pattern.context q₁.root w₁).Covers T z.1).2
          have hnz2 : ¬ T.Anc w₂ (e_q z).1 :=
            (hq2_eq ▸ (e_q z).2 : (Pattern.context q₂.root w₂).Covers T (e_q z).1).2
          exact and_congr (heq_anc x z) (iff_of_true hnz1 hnz2)
        exact ⟨w₁, hq1_eq, hpat_transfer_symm (.context x.1 w₁) (.context (e_q x).1 w₂) hpa1 hpa2
          hsub1 hsub hcov hmem, hsub1⟩
  -- Step 3: Classify each `q ∈ P.patterns` by `(p', zoneRank p' q)` via
  -- `HierarchicalDef.inequivCount_le_mul_of_classifier`!
  let classify : {q : Pattern n // q ∈ P.patterns} →
      {p' : Pattern T.binEmbedCodes.card // p' ∈ P'.patterns} × Fin (2 * k + 1) := fun q =>
    have hex : ∃ p' ∈ P'.patterns, q.1 ∈ T.zoneSubpats p' :=
      (T.mem_zoneHierDef_patterns P').mp q.2
    let p' := Classical.choose hex
    have hsp := Classical.choose_spec hex
    (⟨p', hsp.1⟩, ⟨zoneRank p' q.1, hzoneRank_lt hsp.1 q.1 hsp.2⟩)
  have hcls : ∀ a b, P'.PatternIso (classify a).1.1 (classify b).1.1 →
      (classify a).2 = (classify b).2 → P.PatternIso a.1 b.1 := by
    intro a b hiso' hrk_eq
    have hex1 : ∃ p' ∈ P'.patterns, a.1 ∈ T.zoneSubpats p' :=
      (T.mem_zoneHierDef_patterns P').mp a.2
    have hex2 : ∃ p' ∈ P'.patterns, b.1 ∈ T.zoneSubpats p' :=
      (T.mem_zoneHierDef_patterns P').mp b.2
    have hsp1 := Classical.choose_spec hex1
    have hsp2 := Classical.choose_spec hex2
    exact hiso_step hsp1.1 hsp2.1 hiso' hsp1.2 hsp2.2 (congrArg Fin.val hrk_eq)
  have hcard := P.inequivCount_le_mul_of_classifier P' classify hcls
  simpa [Fintype.card_fin] using hcard

end KOrderedTree

end Papers.arxiv_1704_08705
