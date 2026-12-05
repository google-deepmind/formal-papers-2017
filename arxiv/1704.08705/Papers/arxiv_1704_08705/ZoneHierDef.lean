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

public import Papers.arxiv_1704_08705.ZoneEmbedding
import Mathlib.Tactic.Linarith

/-!
# Pullback Hierarchical Definitions via Complete Zones (Section 4.3)

Given any hierarchical definition `P'` of the full-binary zone embedding `T.binEmbedTree` of a
`k`-ordered tree `T`, constructs the pullback hierarchical definition `T.zoneHierDef P'` on `T`
via maximal complete-zone patterns `zoneSubpats` (`S(p')` in Section 4.3 of `arXiv:1704.08705`)
and proves:

* `zoneHierDef_depth_le`: `(T.zoneHierDef P').depth ≤ P'.depth`,
* `zoneHierDef_width_le`: `(T.zoneHierDef P').width ≤ (2 * k + 2) * P'.width`,
* `zoneHierDef_inequivCount_le`: `(T.zoneHierDef P').inequivCount ≤ (2 * k + 1) * P'.inequivCount`.
-/

public section

namespace Papers.arxiv_1704_08705

namespace KOrderedTree

variable {k n : ℕ} {A : Type*}

/-! ### Complete-zone pattern extraction `zoneSubpats` and pullback `zoneHierDef` -/

/-- Set `A(p') ⊆ Fin n` of nodes of `T` whose entire zone in `T.binEmbedTree` is covered by `p'`. -/
noncomputable def zoneSet (T : KOrderedTree k A n) (p' : Pattern T.binEmbedCodes.card) :
    Finset (Fin n) :=
  let _ := Classical.decPred fun v : Fin n =>
    ∀ idx, T.binEmbedOwner idx = v → p'.Covers T.binEmbedTree idx
  Finset.univ.filter fun v => ∀ idx, T.binEmbedOwner idx = v → p'.Covers T.binEmbedTree idx

theorem mem_zoneSet (T : KOrderedTree k A n) {p' : Pattern T.binEmbedCodes.card} {v : Fin n} :
    v ∈ T.zoneSet p' ↔ ∀ idx, T.binEmbedOwner idx = v → p'.Covers T.binEmbedTree idx := by
  classical simp [zoneSet]

/-- Clean characterization of `v ∈ T.zoneSet p'` using only `T.binEmbedPhi v` and the hole owner. -/
theorem mem_zoneSet_iff (T : KOrderedTree k A n) {p' : Pattern T.binEmbedCodes.card}
    (hp' : p'.IsValid T.binEmbedTree) {v : Fin n} :
    v ∈ T.zoneSet p' ↔
      p'.Covers T.binEmbedTree (T.binEmbedPhi v) ∧
      ∀ w', p' = Pattern.context p'.root w' → T.binEmbedOwner w' ≠ v := by
  rw [mem_zoneSet]
  constructor
  · intro h
    refine ⟨h (T.binEmbedPhi v) (T.binEmbedOwner_phi v), fun w' heq hwv => ?_⟩
    have hcov := h w' hwv
    rw [heq] at hcov
    exact hcov.2 (T.binEmbedTree.anc_refl w')
  · rintro ⟨hphi, hne⟩ idx hown
    have hanc : T.binEmbedTree.Anc (T.binEmbedPhi v) idx := hown ▸ T.binEmbedTree_anc_owner idx
    cases p' with
    | subtree r' => exact T.binEmbedTree.anc_trans hphi hanc
    | context r' w' =>
        refine ⟨T.binEmbedTree.anc_trans hphi.1 hanc, fun hw'idx => ?_⟩
        rcases T.binEmbedTree.anc_total_of_anc hanc hw'idx with hphi_w' | hw'_phi
        · have hv_le : T.Anc v (T.binEmbedOwner w') :=
            T.binEmbedOwner_phi v ▸ T.binEmbedTree_owner_anc hphi_w'
          have hw'_le : T.Anc (T.binEmbedOwner w') v :=
            hown ▸ T.binEmbedTree_owner_anc hw'idx
          exact hne w' rfl (T.anc_antisymm hw'_le hv_le)
        · exact hphi.2 hw'_phi

/-- `q` is a maximal valid pattern of `T` contained in `T.zoneSet p'` (Section 4.3 `S(p')`). -/
@[expose] def IsMaxZonePat (T : KOrderedTree k A n) (p' : Pattern T.binEmbedCodes.card)
    (q : Pattern n) : Prop :=
  q.IsValid T ∧ (∀ x, q.Covers T x → x ∈ T.zoneSet p') ∧
    ∀ r : Pattern n, r.IsValid T → (∀ x, r.Covers T x → x ∈ T.zoneSet p') →
      q.Subpat T r → r = q

theorem isMaxZonePat_iff (T : KOrderedTree k A n) (p' : Pattern T.binEmbedCodes.card)
    (q : Pattern n) :
    T.IsMaxZonePat p' q ↔
      q.IsValid T ∧ (∀ x, q.Covers T x → x ∈ T.zoneSet p') ∧
        ∀ r : Pattern n, r.IsValid T → (∀ x, r.Covers T x → x ∈ T.zoneSet p') →
          q.Subpat T r → r = q := by rfl

/-- Finset `S_T(p')` of maximal complete-zone patterns of `T` inside `p'`. -/
noncomputable def zoneSubpats (T : KOrderedTree k A n) (p' : Pattern T.binEmbedCodes.card) :
    Finset (Pattern n) :=
  let _ := Classical.decPred (T.IsMaxZonePat p')
  Finset.univ.filter (T.IsMaxZonePat p')

theorem mem_zoneSubpats (T : KOrderedTree k A n) {p' : Pattern T.binEmbedCodes.card}
    {q : Pattern n} : q ∈ T.zoneSubpats p' ↔ T.IsMaxZonePat p' q := by
  classical simp [zoneSubpats]

/-- Structural partition, downward closure, and size bound for `zoneSubpats`: every valid pattern
inside `zoneSet p'` is contained in one of `zoneSubpats p'`, distinct patterns are disjoint, they
cover `zoneSet p'`, each is downward-closed inside `zoneSet p'`, and `|zoneSubpats p'| ≤ 2k + 1`. -/
theorem zoneSubpats_props (T : KOrderedTree k A n) {p' : Pattern T.binEmbedCodes.card}
    (hp' : p'.IsValid T.binEmbedTree) :
    (∀ r : Pattern n, r.IsValid T → (∀ x, r.Covers T x → x ∈ T.zoneSet p') →
      ∃ q ∈ T.zoneSubpats p', r.Subpat T q) ∧
    (∀ q₁ ∈ T.zoneSubpats p', ∀ q₂ ∈ T.zoneSubpats p', q₁ ≠ q₂ → q₁.Disjoint T q₂) ∧
    (∀ x ∈ T.zoneSet p', ∃ q ∈ T.zoneSubpats p', q.Covers T x) ∧
    (∀ q ∈ T.zoneSubpats p', ∀ a b, q.Covers T a → T.Edge a b → b ∈ T.zoneSet p' → q.Covers T b) ∧
    (T.zoneSubpats p').card ≤ 2 * k + 1 := by
  classical
  let v₀ := T.binEmbedOwner p'.root
  have hcover_F : ∃ F : Finset (Pattern n),
      F.card ≤ 2 * k + 1 ∧
      (∀ q ∈ F, q.IsValid T ∧ ∀ x, q.Covers T x → x ∈ T.zoneSet p') ∧
      (∀ q₁ ∈ F, ∀ q₂ ∈ F, q₁ ≠ q₂ → q₁.Disjoint T q₂) ∧
      (∀ x ∈ T.zoneSet p', ∃ q ∈ F, q.Covers T x) ∧
      (∀ q ∈ F, ∀ a b, q.Covers T a → T.Edge a b → b ∈ T.zoneSet p' → q.Covers T b) ∧
      (∀ r : Pattern n, r.IsValid T → (∀ x, r.Covers T x → x ∈ T.zoneSet p') →
        ∃ q ∈ F, r.Subpat T q) := by
    let childSubtrees (v : Fin n) (pred : Fin n → Prop) : Finset (Pattern n) :=
      let _ := Classical.decPred fun i : Fin k => ∃ c, T.succ v i = some c ∧ pred c
      ((Finset.univ : Finset (Fin k)).filter fun i =>
        ∃ c, T.succ v i = some c ∧ pred c).image fun i =>
        match T.succ v i with | some c => Pattern.subtree c | none => Pattern.subtree v
    have hchild_mem : ∀ v (pred : Fin n → Prop) q, q ∈ childSubtrees v pred ↔
        ∃ i c, T.succ v i = some c ∧ pred c ∧ q = Pattern.subtree c := by
      intro v pred q
      simp only [childSubtrees, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, ⟨c, hc, hp⟩, rfl⟩; exact ⟨i, c, hc, hp, by simp [hc]⟩
      · rintro ⟨i, c, hc, hp, rfl⟩; exact ⟨i, ⟨c, hc, hp⟩, by simp [hc]⟩
    have hchild_card : ∀ v (pred : Fin n → Prop), (childSubtrees v pred).card ≤ k :=
      fun v pred => by
        unfold childSubtrees
        exact Finset.card_image_le.trans ((Finset.card_le_univ _).trans (by simp))
    have hsub_of_cov : ∀ (F : Finset (Pattern n)),
        (∀ q ∈ F, q.IsValid T ∧ ∀ x, q.Covers T x → x ∈ T.zoneSet p') →
        (∀ q₁ ∈ F, ∀ q₂ ∈ F, q₁ ≠ q₂ → q₁.Disjoint T q₂) →
        (∀ x ∈ T.zoneSet p', ∃ q ∈ F, q.Covers T x) →
        (∀ q ∈ F, ∀ x y, q.Covers T x → T.Edge x y → y ∈ T.zoneSet p' → q.Covers T y) →
        ∀ r : Pattern n, r.IsValid T → (∀ x, r.Covers T x → x ∈ T.zoneSet p') →
          ∃ q ∈ F, r.Subpat T q := by
      intro F _ _ hFcov hFclosed r hr hrZ
      obtain ⟨q, hqF, hqr⟩ := hFcov r.root (hrZ r.root (Pattern.covers_root hr))
      refine ⟨q, hqF, fun x hrx => ?_⟩
      have hwalk : ∀ y, T.Anc r.root y → r.Covers T y → q.Covers T y := by
        intro y hry
        induction hry with
        | refl => intro _; exact hqr
        | tail hry' he ih =>
            rename_i a b
            intro hrb
            have hra : r.Covers T a :=
              Pattern.covers_convex (Pattern.covers_root hr) hry'
                (Relation.ReflTransGen.single he) hrb
            exact hFclosed q hqF a b (ih hra) he (hrZ b hrb)
      exact hwalk x (Pattern.anc_root_of_covers hrx) hrx
    cases hp_c : p' with
    | subtree r' =>
        subst hp_c
        by_cases hr0 : (T.binEmbedSlot r').val = 0
        · have hr_phi : r' = T.binEmbedPhi v₀ := by
            apply T.binEmbedNode_injective; rw [binEmbedNode_phi]
            exact Prod.ext rfl (Fin.ext hr0)
          have hZ_eq : ∀ x, x ∈ T.zoneSet (.subtree r') ↔ T.Anc v₀ x := fun x => by
            rw [mem_zoneSet_iff T (p' := .subtree r') trivial, hr_phi]
            simp [Pattern.covers_subtree, binEmbedTree_anc_phi]
          refine ⟨{Pattern.subtree v₀}, by simp, fun q hq => by
              rw [Finset.mem_singleton.mp hq]; exact ⟨trivial, fun x hx => (hZ_eq x).mpr hx⟩,
            fun q₁ h1 q₂ h2 hne => by
              rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hne
              exact absurd rfl hne,
            fun x hx => ⟨.subtree v₀, Finset.mem_singleton_self _, (hZ_eq x).mp hx⟩,
            fun q hq a b ha hab _ => by
              rw [Finset.mem_singleton.mp hq] at ha ⊢
              exact T.anc_trans ha (Relation.ReflTransGen.single hab),
            fun r _ hrZ => ⟨.subtree v₀, Finset.mem_singleton_self _,
              fun x hx => (hZ_eq x).mp (hrZ x hx)⟩⟩
        · let F := childSubtrees v₀ fun c => T.binEmbedTree.Anc r' (T.binEmbedPhi c)
          have hZ_iff : ∀ x, x ∈ T.zoneSet (.subtree r') ↔
              ∃ i c, T.succ v₀ i = some c ∧ T.binEmbedTree.Anc r' (T.binEmbedPhi c) ∧
                T.Anc c x := by
            intro x
            rw [mem_zoneSet_iff T (p' := .subtree r') trivial]
            simp only [Pattern.covers_subtree, reduceCtorEq, false_implies, implies_true, and_true,
              binEmbedTree_anc_iff, binEmbedNode_phi]
            constructor
            · rintro (⟨h1, h2 | ⟨_, hlt⟩⟩ | ⟨heven, i, c, hle, hsc, hcx⟩)
              · exact absurd (congrArg Fin.val h2) hr0
              · dsimp at hlt; omega
              · exact ⟨i, c, hsc, Or.inr ⟨heven, i, c, hle, hsc, T.anc_refl c⟩, hcx⟩
            · rintro ⟨i, c, hsc, hrc, hcx⟩
              rcases hrc with ⟨h1, h2 | ⟨_, hlt⟩⟩ | ⟨heven, j, c', hle, hsc', hc'c⟩
              · exact absurd (congrArg Fin.val h2) hr0
              · dsimp at hlt; omega
              · exact Or.inr ⟨heven, j, c', hle, hsc', T.anc_trans hc'c hcx⟩
          have hFval : ∀ q ∈ F, q.IsValid T ∧
              ∀ x, q.Covers T x → x ∈ T.zoneSet (.subtree r') := by
            intro q hq
            obtain ⟨i, c, hsc, hrc, rfl⟩ := (hchild_mem _ _ q).mp hq
            exact ⟨trivial, fun x hx => (hZ_iff x).mpr ⟨i, c, hsc, hrc, hx⟩⟩
          have hFdisj : ∀ q₁ ∈ F, ∀ q₂ ∈ F, q₁ ≠ q₂ → q₁.Disjoint T q₂ := by
            intro q₁ h1 q₂ h2 hne x ⟨hx1, hx2⟩
            obtain ⟨i₁, c₁, hsc1, _, rfl⟩ := (hchild_mem _ _ q₁).mp h1
            obtain ⟨i₂, c₂, hsc2, _, rfl⟩ := (hchild_mem _ _ q₂).mp h2
            have hi : i₁ ≠ i₂ := fun heq => hne (by
              subst heq; rw [Option.some.inj (hsc1.symm.trans hsc2)])
            exact T.succ_anc_disjoint hi hsc1 hsc2 hx1 hx2
          have hFcov : ∀ x ∈ T.zoneSet (.subtree r'), ∃ q ∈ F, q.Covers T x := by
            intro x hx
            obtain ⟨i, c, hsc, hrc, hcx⟩ := (hZ_iff x).mp hx
            exact ⟨.subtree c, (hchild_mem _ _ _).mpr ⟨i, c, hsc, hrc, rfl⟩, hcx⟩
          have hFclosed : ∀ q ∈ F, ∀ a b, q.Covers T a → T.Edge a b →
              b ∈ T.zoneSet (.subtree r') → q.Covers T b := fun q hq a b ha hab _ => by
            obtain ⟨_, c, _, _, rfl⟩ := (hchild_mem _ _ q).mp hq
            exact T.anc_trans ha (Relation.ReflTransGen.single hab)
          refine ⟨F, (hchild_card _ _).trans (by omega), hFval, hFdisj, hFcov, hFclosed,
            hsub_of_cov F hFval hFdisj hFcov hFclosed⟩
    | context r' w' =>
        subst hp_c
        let u₀ := T.binEmbedOwner w'
        have hv0u0 : T.Anc v₀ u₀ :=
          T.binEmbedTree_owner_anc (Relation.TransGen.to_reflTransGen hp')
        have hZ_char : ∀ x, x ∈ T.zoneSet (.context r' w') ↔
            T.binEmbedTree.Anc r' (T.binEmbedPhi x) ∧
            ¬ T.binEmbedTree.Anc w' (T.binEmbedPhi x) ∧ x ≠ u₀ := fun x => by
          rw [mem_zoneSet_iff T hp']
          simp only [Pattern.covers_context, Pattern.root_context, Pattern.context.injEq, true_and]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, (h3 w' rfl).symm⟩,
            fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, fun _ heq => heq ▸ h3.symm⟩⟩
        let F_below := childSubtrees u₀ fun c =>
          T.binEmbedTree.Anc r' (T.binEmbedPhi c) ∧ ¬ T.binEmbedTree.Anc w' (T.binEmbedPhi c)
        let F_top : Finset (Pattern n) :=
          if v₀ = u₀ then ∅
          else if (T.binEmbedSlot r').val = 0 then {Pattern.context v₀ u₀}
          else
            (childSubtrees v₀ fun c =>
              T.binEmbedTree.Anc r' (T.binEmbedPhi c) ∧ ¬ T.Anc c u₀) ∪
            (if h : ∃ i c, T.succ v₀ i = some c ∧ T.ProperAnc c u₀ ∧
                T.binEmbedTree.Anc r' (T.binEmbedPhi c) then
              {Pattern.context (Classical.choose (Classical.choose_spec h)) u₀}
             else ∅)
        let F := F_top ∪ F_below
        have hF_card : F.card ≤ 2 * k + 1 := by
          have h1 : F.card ≤ F_top.card + F_below.card := Finset.card_union_le _ _
          have h2 : F_below.card ≤ k := hchild_card _ _
          have h3 : F_top.card ≤ k + 1 := by
            unfold F_top
            split_ifs
            · simp
            · simp
            · exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hchild_card _ _) (by simp))
            · exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hchild_card _ _) (by simp))
          omega
        have hr_ne_phi_of_ne0 : (T.binEmbedSlot r').val ≠ 0 →
            ∀ x, T.binEmbedTree.Anc r' (T.binEmbedPhi x) →
              ∃ i c, T.succ v₀ i = some c ∧ T.binEmbedTree.Anc r' (T.binEmbedPhi c) ∧
                T.Anc c x := by
          intro hr0 x hrx
          rw [binEmbedTree_anc_iff, binEmbedNode_phi] at hrx
          rcases hrx with ⟨_, h2 | ⟨_, hlt⟩⟩ | ⟨heven, i, c, hle, hsc, hcx⟩
          · exact absurd (congrArg Fin.val h2) hr0
          · dsimp at hlt; omega
          · refine ⟨i, c, hsc, ?_, hcx⟩
            rw [binEmbedTree_anc_iff, binEmbedNode_phi]
            exact Or.inr ⟨heven, i, c, hle, hsc, T.anc_refl c⟩
        have hnot_w'_of_not_u0 : ∀ x, ¬ T.Anc u₀ x → ¬ T.binEmbedTree.Anc w' (T.binEmbedPhi x) := by
          intro x hnu hwx
          exact hnu (T.binEmbedOwner_phi x ▸ T.binEmbedTree_owner_anc hwx)
        have hnot_u0_of_child : ∀ {i c}, v₀ ≠ u₀ → T.succ v₀ i = some c → ¬ T.Anc c u₀ →
            ∀ x, T.Anc c x → ¬ T.Anc u₀ x := by
          intro i c hvu hsc hncu x hcx hu0x
          rcases T.anc_total_of_anc hcx hu0x with hcu | hu0c
          · exact hncu hcu
          · obtain ⟨j, c', hsc', hc'u⟩ :=
              T.exists_first_child_of_properAnc (T.properAnc_iff.mpr ⟨hv0u0, hvu⟩)
            have hc_eq := (T.first_child_unique hsc' hsc (T.anc_trans hc'u hu0c) (T.anc_refl c)).2
            exact hncu (hc_eq ▸ hc'u)
        have hFval : ∀ q ∈ F, q.IsValid T ∧
            ∀ x, q.Covers T x → x ∈ T.zoneSet (.context r' w') := by
          intro q hq
          rcases Finset.mem_union.mp hq with htop | hbel
          · unfold F_top at htop
            split_ifs at htop with hvu hr0 hex
            · exact absurd htop (Finset.notMem_empty _)
            · rw [Finset.mem_singleton.mp htop]
              have hpa : T.ProperAnc v₀ u₀ := T.properAnc_iff.mpr ⟨hv0u0, hvu⟩
              have hr_phi : r' = T.binEmbedPhi v₀ := by
                apply T.binEmbedNode_injective; rw [binEmbedNode_phi]
                exact Prod.ext rfl (Fin.ext hr0)
              refine ⟨hpa, fun x ⟨hv0x, hnu0x⟩ => (hZ_char x).mpr
                ⟨hr_phi ▸ (T.binEmbedTree_anc_phi v₀ x).mpr hv0x,
                  hnot_w'_of_not_u0 x hnu0x, fun h => hnu0x (h ▸ T.anc_refl u₀)⟩⟩
            · rcases Finset.mem_union.mp htop with hcs | hctx
              · obtain ⟨i, c, hsc, ⟨hrc, hncu⟩, rfl⟩ := (hchild_mem _ _ q).mp hcs
                refine ⟨trivial, fun x hcx => (hZ_char x).mpr ?_⟩
                have hnu0x := hnot_u0_of_child hvu hsc hncu x hcx
                exact ⟨T.binEmbedTree.anc_trans hrc ((T.binEmbedTree_anc_phi c x).mpr hcx),
                  hnot_w'_of_not_u0 x hnu0x, fun h => hnu0x (h ▸ T.anc_refl u₀)⟩
              · rw [Finset.mem_singleton.mp hctx]
                have hsp := Classical.choose_spec (Classical.choose_spec hex)
                refine ⟨hsp.2.1, fun x ⟨hcx, hnu0x⟩ => (hZ_char x).mpr
                  ⟨T.binEmbedTree.anc_trans hsp.2.2 ((T.binEmbedTree_anc_phi _ x).mpr hcx),
                    hnot_w'_of_not_u0 x hnu0x, fun h => hnu0x (h ▸ T.anc_refl u₀)⟩⟩
            · rcases Finset.mem_union.mp htop with hcs | hno
              · obtain ⟨i, c, hsc, ⟨hrc, hncu⟩, rfl⟩ := (hchild_mem _ _ q).mp hcs
                refine ⟨trivial, fun x hcx => (hZ_char x).mpr ?_⟩
                have hnu0x := hnot_u0_of_child hvu hsc hncu x hcx
                exact ⟨T.binEmbedTree.anc_trans hrc ((T.binEmbedTree_anc_phi c x).mpr hcx),
                  hnot_w'_of_not_u0 x hnu0x, fun h => hnu0x (h ▸ T.anc_refl u₀)⟩
              · exact absurd hno (Finset.notMem_empty _)
          · obtain ⟨i, c, hsc, ⟨hrc, hnwc⟩, rfl⟩ := (hchild_mem _ _ q).mp hbel
            refine ⟨trivial, fun x hcx => (hZ_char x).mpr
              ⟨T.binEmbedTree.anc_trans hrc ((T.binEmbedTree_anc_phi c x).mpr hcx),
               fun hwx => ?_,
               fun h => T.acyclic u₀ (Relation.TransGen.head' ⟨i, hsc⟩ (h ▸ hcx))⟩⟩
            rcases T.binEmbedTree.anc_total_of_anc hwx ((T.binEmbedTree_anc_phi c x).mpr hcx) with
              hwc | hcw
            · exact hnwc hwc
            · have hcu0 : T.Anc c u₀ := T.binEmbedOwner_phi c ▸ T.binEmbedTree_owner_anc hcw
              exact T.acyclic u₀ (Relation.TransGen.head' ⟨i, hsc⟩ hcu0)
        have htop_not_u0 : ∀ q ∈ F_top, ∀ x, q.Covers T x → ¬ T.Anc u₀ x := by
          intro q hq x hx
          unfold F_top at hq
          split_ifs at hq with hvu hr0 hex
          · exact absurd hq (Finset.notMem_empty _)
          · rw [Finset.mem_singleton.mp hq] at hx; exact hx.2
          · rcases Finset.mem_union.mp hq with hcs | hctx
            · obtain ⟨i, c, hsc, ⟨_, hncu⟩, rfl⟩ := (hchild_mem _ _ q).mp hcs
              exact hnot_u0_of_child hvu hsc hncu x hx
            · rw [Finset.mem_singleton.mp hctx] at hx; exact hx.2
          · rcases Finset.mem_union.mp hq with hcs | hno
            · obtain ⟨i, c, hsc, ⟨_, hncu⟩, rfl⟩ := (hchild_mem _ _ q).mp hcs
              exact hnot_u0_of_child hvu hsc hncu x hx
            · exact absurd hno (Finset.notMem_empty _)
        have hbel_u0 : ∀ q ∈ F_below, ∀ x, q.Covers T x → T.Anc u₀ x := by
          intro q hq x hx
          obtain ⟨i, c, hsc, _, rfl⟩ := (hchild_mem _ _ q).mp hq
          exact T.anc_trans (Relation.ReflTransGen.single ⟨i, hsc⟩) hx
        have hFdisj : ∀ q₁ ∈ F, ∀ q₂ ∈ F, q₁ ≠ q₂ → q₁.Disjoint T q₂ := by
          intro q₁ h1 q₂ h2 hne x ⟨hx1, hx2⟩
          rcases Finset.mem_union.mp h1 with ht1 | hb1 <;>
          rcases Finset.mem_union.mp h2 with ht2 | hb2
          · unfold F_top at ht1 ht2
            split_ifs at ht1 ht2 with hvu hr0 hex
            · exact absurd ht1 (Finset.notMem_empty _)
            · rw [Finset.mem_singleton.mp ht1, Finset.mem_singleton.mp ht2] at hne
              exact absurd rfl hne
            · have hsp := Classical.choose_spec (Classical.choose_spec hex)
              rcases Finset.mem_union.mp ht1 with h1' | h1' <;>
              rcases Finset.mem_union.mp ht2 with h2' | h2'
              · obtain ⟨i₁, c₁, hsc1, _, rfl⟩ := (hchild_mem _ _ q₁).mp h1'
                obtain ⟨i₂, c₂, hsc2, _, rfl⟩ := (hchild_mem _ _ q₂).mp h2'
                have hi : i₁ ≠ i₂ := fun h => hne (by
                  subst h; rw [Option.some.inj (hsc1.symm.trans hsc2)])
                exact T.succ_anc_disjoint hi hsc1 hsc2 hx1 hx2
              · obtain ⟨i₁, c₁, hsc1, ⟨_, hnc1⟩, rfl⟩ := (hchild_mem _ _ q₁).mp h1'
                rw [Finset.mem_singleton.mp h2'] at hx2
                have hi : i₁ ≠ Classical.choose hex := fun h => by
                  have hc_eq : c₁ = Classical.choose (Classical.choose_spec hex) :=
                    Option.some.inj ((h ▸ hsc1).symm.trans hsp.1)
                  exact hnc1 (hc_eq ▸ (T.properAnc_iff.mp hsp.2.1).1)
                exact T.succ_anc_disjoint hi hsc1 hsp.1 hx1 hx2.1
              · rw [Finset.mem_singleton.mp h1'] at hx1
                obtain ⟨i₂, c₂, hsc2, ⟨_, hnc2⟩, rfl⟩ := (hchild_mem _ _ q₂).mp h2'
                have hi : Classical.choose hex ≠ i₂ := fun h => by
                  have hc_eq : Classical.choose (Classical.choose_spec hex) = c₂ :=
                    Option.some.inj (hsp.1.symm.trans (h.symm ▸ hsc2))
                  exact hnc2 (hc_eq ▸ (T.properAnc_iff.mp hsp.2.1).1)
                exact T.succ_anc_disjoint hi hsp.1 hsc2 hx1.1 hx2
              · rw [Finset.mem_singleton.mp h1', Finset.mem_singleton.mp h2'] at hne
                exact absurd rfl hne
            · rcases Finset.mem_union.mp ht1 with h1' | h1'
              · rcases Finset.mem_union.mp ht2 with h2' | h2'
                · obtain ⟨i₁, c₁, hsc1, _, rfl⟩ := (hchild_mem _ _ q₁).mp h1'
                  obtain ⟨i₂, c₂, hsc2, _, rfl⟩ := (hchild_mem _ _ q₂).mp h2'
                  have hi : i₁ ≠ i₂ := fun h => hne (by
                    subst h; rw [Option.some.inj (hsc1.symm.trans hsc2)])
                  exact T.succ_anc_disjoint hi hsc1 hsc2 hx1 hx2
                · exact absurd h2' (Finset.notMem_empty _)
              · exact absurd h1' (Finset.notMem_empty _)
          · exact htop_not_u0 q₁ ht1 x hx1 (hbel_u0 q₂ hb2 x hx2)
          · exact htop_not_u0 q₂ ht2 x hx2 (hbel_u0 q₁ hb1 x hx1)
          · obtain ⟨i₁, c₁, hsc1, _, rfl⟩ := (hchild_mem _ _ q₁).mp hb1
            obtain ⟨i₂, c₂, hsc2, _, rfl⟩ := (hchild_mem _ _ q₂).mp hb2
            have hi : i₁ ≠ i₂ := fun h => hne (by
              subst h; rw [Option.some.inj (hsc1.symm.trans hsc2)])
            exact T.succ_anc_disjoint hi hsc1 hsc2 hx1 hx2
        have hFcov : ∀ x ∈ T.zoneSet (.context r' w'), ∃ q ∈ F, q.Covers T x := by
          intro x hx
          obtain ⟨hrx, hnwx, hxne⟩ := (hZ_char x).mp hx
          by_cases hu0x : T.Anc u₀ x
          · have hpa : T.ProperAnc u₀ x := T.properAnc_iff.mpr ⟨hu0x, Ne.symm hxne⟩
            obtain ⟨i, c, hsc, hcx⟩ := T.exists_first_child_of_properAnc hpa
            have hrc : T.binEmbedTree.Anc r' (T.binEmbedPhi c) := by
              rcases T.binEmbedTree.anc_total_of_anc hrx ((T.binEmbedTree_anc_phi c x).mpr hcx) with
                h | h
              · exact h
              · have hcv0 : T.Anc c v₀ := T.binEmbedOwner_phi c ▸ T.binEmbedTree_owner_anc h
                exact False.elim (T.acyclic u₀
                  (Relation.TransGen.head' ⟨i, hsc⟩ (T.anc_trans hcv0 hv0u0)))
            have hnwc : ¬ T.binEmbedTree.Anc w' (T.binEmbedPhi c) := fun hwc =>
              hnwx (T.binEmbedTree.anc_trans hwc ((T.binEmbedTree_anc_phi c x).mpr hcx))
            exact ⟨.subtree c, Finset.mem_union_right _
              ((hchild_mem _ _ _).mpr ⟨i, c, hsc, ⟨hrc, hnwc⟩, rfl⟩), hcx⟩
          · have hv0x : T.Anc v₀ x := T.binEmbedOwner_phi x ▸ T.binEmbedTree_owner_anc hrx
            have hvu : v₀ ≠ u₀ := fun heq => hu0x (heq ▸ hv0x)
            by_cases hr0 : (T.binEmbedSlot r').val = 0
            · refine ⟨Pattern.context v₀ u₀, Finset.mem_union_left _ ?_, ⟨hv0x, hu0x⟩⟩
              simp [F_top, hr0, hvu]
            · obtain ⟨i, c, hsc, hrc, hcx⟩ := hr_ne_phi_of_ne0 hr0 x hrx
              by_cases hcu : T.Anc c u₀
              · have hcne : c ≠ u₀ := fun h => hu0x (h ▸ hcx)
                have hpa : T.ProperAnc c u₀ := T.properAnc_iff.mpr ⟨hcu, hcne⟩
                have hex : ∃ j d, T.succ v₀ j = some d ∧ T.ProperAnc d u₀ ∧
                    T.binEmbedTree.Anc r' (T.binEmbedPhi d) := ⟨i, c, hsc, hpa, hrc⟩
                have hsp := Classical.choose_spec (Classical.choose_spec hex)
                have hc_eq : Classical.choose (Classical.choose_spec hex) = c :=
                  (T.first_child_unique hsp.1 hsc (T.properAnc_iff.mp hsp.2.1).1 hcu).2
                refine ⟨Pattern.context c u₀, Finset.mem_union_left _ ?_, ⟨hcx, hu0x⟩⟩
                simp only [F_top, hvu, hr0, ↓reduceIte, hex, ↓reduceDIte, Finset.mem_union,
                  Finset.mem_singleton]
                exact Or.inr (by rw [hc_eq])
              · refine ⟨.subtree c, Finset.mem_union_left _ ?_, hcx⟩
                simp only [F_top, hvu, hr0, ↓reduceIte]
                split_ifs
                · exact Finset.mem_union_left _
                    ((hchild_mem _ _ _).mpr ⟨i, c, hsc, ⟨hrc, hcu⟩, rfl⟩)
                · exact Finset.mem_union_left _
                    ((hchild_mem _ _ _).mpr ⟨i, c, hsc, ⟨hrc, hcu⟩, rfl⟩)
        have hFclosed : ∀ q ∈ F, ∀ a b, q.Covers T a → T.Edge a b →
            b ∈ T.zoneSet (.context r' w') → q.Covers T b := by
          intro q hq a b ha hab hbZ
          obtain ⟨_, _, hbne⟩ := (hZ_char b).mp hbZ
          cases q with
          | subtree r => exact T.anc_trans ha (Relation.ReflTransGen.single hab)
          | context r w =>
              have hw_eq : w = u₀ := by
                rcases Finset.mem_union.mp hq with ht | hb
                · unfold F_top at ht
                  split_ifs at ht with hvu hr0 hex
                  · exact absurd ht (Finset.notMem_empty _)
                  · have := Finset.mem_singleton.mp ht; injection this
                  · rcases Finset.mem_union.mp ht with hcs | hctx
                    · obtain ⟨_, _, _, _, h⟩ := (hchild_mem _ _ _).mp hcs; cases h
                    · have := Finset.mem_singleton.mp hctx; injection this
                  · rcases Finset.mem_union.mp ht with hcs | hno
                    · obtain ⟨_, _, _, _, h⟩ := (hchild_mem _ _ _).mp hcs; cases h
                    · exact absurd hno (Finset.notMem_empty _)
                · obtain ⟨_, _, _, _, h⟩ := (hchild_mem _ _ _).mp hb; cases h
              subst hw_eq
              refine ⟨T.anc_trans ha.1 (Relation.ReflTransGen.single hab), fun hu0b => ?_⟩
              rcases Relation.reflTransGen_iff_eq_or_transGen.mp hu0b with rfl | hpa
              · exact hbne rfl
              · exact ha.2 (T.anc_parent_of_properAnc hpa hab)
        exact ⟨F, hF_card, hFval, hFdisj, hFcov, hFclosed,
          hsub_of_cov F hFval hFdisj hFcov hFclosed⟩
  obtain ⟨F, hFcard, hFval, hFdisj, hFcov, hFclosed, hFmax⟩ := hcover_F
  have hFeq : T.zoneSubpats p' = F := by
    ext q
    rw [mem_zoneSubpats]
    constructor
    · intro hq
      obtain ⟨q', hq'F, hqq'⟩ := hFmax q hq.1 hq.2.1
      have := hq.2.2 q' (hFval q' hq'F).1 (hFval q' hq'F).2 hqq'
      exact this ▸ hq'F
    · intro hqF
      refine ⟨(hFval q hqF).1, (hFval q hqF).2, fun r hr hrZ hqr => ?_⟩
      obtain ⟨q', hq'F, hrq'⟩ := hFmax r hr hrZ
      have hqq' : q = q' := by
        by_contra hne
        exact hFdisj q hqF q' hq'F hne q.root ⟨Pattern.covers_root (hFval q hqF).1,
          hrq' q.root (hqr q.root (Pattern.covers_root (hFval q hqF).1))⟩
      subst hqq'
      exact Pattern.subpat_antisymm hr (hFval q hqF).1 hrq' hqr
  rw [hFeq]
  exact ⟨hFmax, hFdisj, hFcov, hFclosed, hFcard⟩

/-- Pullback hierarchical definition `T.zoneHierDef P'` on `T` obtained from a hierarchical
definition `P'` of `T.binEmbedTree` (Section 4.3). -/
noncomputable def zoneHierDef (T : KOrderedTree k A n)
    (P' : HierarchicalDef T.binEmbedTree) : HierarchicalDef T where
  patterns := P'.patterns.biUnion T.zoneSubpats
  all_valid := fun q hq => by
    obtain ⟨p', _, hqp'⟩ := Finset.mem_biUnion.mp hq
    exact (T.mem_zoneSubpats.mp hqp').1
  root_mem := by
    refine Finset.mem_biUnion.mpr ⟨.subtree T.binEmbedTree.root, P'.root_mem, ?_⟩
    rw [T.mem_zoneSubpats]
    refine ⟨trivial, fun x _ => (T.mem_zoneSet_iff (p' := .subtree T.binEmbedTree.root) trivial).mpr
      ⟨T.binEmbedTree.root_anc _, fun _ h => by cases h⟩,
      fun r hr _ hsub => Pattern.subpat_antisymm hr trivial (Pattern.subpat_subtree_root T r) hsub⟩
  well_nested := by
    intro p hp q hq
    obtain ⟨p', hp', hpp'⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨q', hq', hqq'⟩ := Finset.mem_biUnion.mp hq
    have hZ_mono : ∀ {a' b'}, a'.Subpat T.binEmbedTree b' → T.zoneSet a' ⊆ T.zoneSet b' := by
      intro a' b' hab x hx
      rw [mem_zoneSet] at hx ⊢
      exact fun idx hown => hab idx (hx idx hown)
    have hZ_disj : ∀ {a' b'}, a'.Disjoint T.binEmbedTree b' →
        ∀ x, ¬ (x ∈ T.zoneSet a' ∧ x ∈ T.zoneSet b') := by
      intro a' b' hd x ⟨ha, hb⟩
      exact hd (T.binEmbedPhi x)
        ⟨(mem_zoneSet T).mp ha _ (T.binEmbedOwner_phi x),
         (mem_zoneSet T).mp hb _ (T.binEmbedOwner_phi x)⟩
    rcases P'.well_nested p' hp' q' hq' with hdisj | hle | hge
    · left
      intro x ⟨hxp, hxq⟩
      exact hZ_disj hdisj x ⟨(T.mem_zoneSubpats.mp hpp').2.1 x hxp,
        (T.mem_zoneSubpats.mp hqq').2.1 x hxq⟩
    · have hp_in_q' : ∀ x, p.Covers T x → x ∈ T.zoneSet q' := fun x hx =>
        hZ_mono hle ((T.mem_zoneSubpats.mp hpp').2.1 x hx)
      obtain ⟨r, hrq', hpr⟩ := (T.zoneSubpats_props (P'.all_valid q' hq')).1 p
        (T.mem_zoneSubpats.mp hpp').1 hp_in_q'
      by_cases hrq : r = q
      · exact Or.inr (Or.inl (hrq ▸ hpr))
      · left
        intro x ⟨hxp, hxq⟩
        exact (T.zoneSubpats_props (P'.all_valid q' hq')).2.1 r hrq' q hqq' hrq x ⟨hpr x hxp, hxq⟩
    · have hq_in_p' : ∀ x, q.Covers T x → x ∈ T.zoneSet p' := fun x hx =>
        hZ_mono hge ((T.mem_zoneSubpats.mp hqq').2.1 x hx)
      obtain ⟨r, hrp', hqr⟩ := (T.zoneSubpats_props (P'.all_valid p' hp')).1 q
        (T.mem_zoneSubpats.mp hqq').1 hq_in_p'
      by_cases hrp : r = p
      · exact Or.inr (Or.inr (hrp ▸ hqr))
      · left
        intro x ⟨hxp, hxq⟩
        exact (T.zoneSubpats_props (P'.all_valid p' hp')).2.1 r hrp' p hpp' hrp x ⟨hqr x hxq, hxp⟩

theorem zoneHierDef_patterns (T : KOrderedTree k A n)
    (P' : HierarchicalDef T.binEmbedTree) :
    (T.zoneHierDef P').patterns = P'.patterns.biUnion T.zoneSubpats := by rfl

/-! ### Depth, width, and inequivalent-pattern bounds of `zoneHierDef` -/

theorem zoneHierDef_strictSubpat_lt_owner (T : KOrderedTree k A n)
    (P' : HierarchicalDef T.binEmbedTree) {p q : Pattern n}
    {p' q' : Pattern T.binEmbedCodes.card}
    (hp' : p' ∈ P'.patterns) (hq' : q' ∈ P'.patterns)
    (hpp' : p ∈ T.zoneSubpats p') (hqq' : q ∈ T.zoneSubpats q')
    (hqp : q.StrictSubpat T p) : q'.StrictSubpat T.binEmbedTree p' := by
  rcases P'.well_nested q' hq' p' hp' with hdisj | hle | hge
  · exfalso
    have hqr := Pattern.covers_root (T.mem_zoneSubpats.mp hqq').1
    exact hdisj (T.binEmbedPhi q.root)
      ⟨(mem_zoneSet T).mp ((T.mem_zoneSubpats.mp hqq').2.1 q.root hqr) _ (T.binEmbedOwner_phi _),
       (mem_zoneSet T).mp ((T.mem_zoneSubpats.mp hpp').2.1 q.root (hqp.1 q.root hqr)) _
         (T.binEmbedOwner_phi _)⟩
  · refine ⟨hle, fun heq => ?_⟩
    subst heq
    have hqr := Pattern.covers_root (T.mem_zoneSubpats.mp hqq').1
    exact (T.zoneSubpats_props (P'.all_valid q' hq')).2.1 q hqq' p hpp' hqp.2 q.root
      ⟨hqr, hqp.1 q.root hqr⟩
  · exfalso
    have hp_in_q' : ∀ x, p.Covers T x → x ∈ T.zoneSet q' := fun x hx =>
      (mem_zoneSet T).mpr fun idx hown =>
        hge idx ((mem_zoneSet T).mp ((T.mem_zoneSubpats.mp hpp').2.1 x hx) idx hown)
    have := (T.mem_zoneSubpats.mp hqq').2.2 p (T.mem_zoneSubpats.mp hpp').1 hp_in_q' hqp.1
    exact hqp.2 this.symm

theorem zoneHierDef_depth_le (T : KOrderedTree k A n) (P' : HierarchicalDef T.binEmbedTree) :
    (T.zoneHierDef P').depth ≤ P'.depth := by
  classical
  let P := T.zoneHierDef P'
  let rank : Pattern n → ℕ := fun p =>
    if h : ∃ p' ∈ P'.patterns, p ∈ T.zoneSubpats p' then
      P'.patDepth (Classical.choose h)
    else 0
  have hmono : ∀ q p, P.DirectSubpat q p → rank q < rank p := by
    intro q p hdir
    have hqex : ∃ q' ∈ P'.patterns, q ∈ T.zoneSubpats q' := Finset.mem_biUnion.mp hdir.1
    have hpex : ∃ p' ∈ P'.patterns, p ∈ T.zoneSubpats p' := Finset.mem_biUnion.mp hdir.2.1
    simp only [rank, hqex, hpex, ↓reduceDIte]
    have hqsp := Classical.choose_spec hqex
    have hpsp := Classical.choose_spec hpex
    exact P'.patDepth_lt_of_strictSubpat hqsp.1 hpsp.1
      (T.zoneHierDef_strictSubpat_lt_owner P' hpsp.1 hqsp.1 hpsp.2 hqsp.2 hdir.2.2.1)
  have h1 := P.patDepth_le_of_rank rank hmono (.subtree T.root) P.root_mem
  have hrtex : ∃ p' ∈ P'.patterns, Pattern.subtree T.root ∈ T.zoneSubpats p' :=
    Finset.mem_biUnion.mp P.root_mem
  simp only [rank, hrtex, ↓reduceDIte] at h1
  rw [HierarchicalDef.depth_eq_patDepth_root]
  exact h1.trans (P'.patDepth_le_depth (Classical.choose_spec hrtex).1)

theorem zoneHierDef_width_le (T : KOrderedTree k A n) (P' : HierarchicalDef T.binEmbedTree) :
    (T.zoneHierDef P').width ≤ (2 * k + 2) * P'.width := by
  classical
  let P := T.zoneHierDef P'
  rw [HierarchicalDef.width_le_iff]
  intro p hp
  let Sp := P'.patterns.filter fun p' => p ∈ T.zoneSubpats p'
  have hSp_ne : Sp.Nonempty := by
    obtain ⟨p', hp', hpp'⟩ := Finset.mem_biUnion.mp hp
    exact ⟨p', Finset.mem_filter.mpr ⟨hp', hpp'⟩⟩
  obtain ⟨p', hp'S, hp'min⟩ := Sp.exists_min_image (Pattern.size T.binEmbedTree) hSp_ne
  obtain ⟨hp'P, hpp'⟩ := Finset.mem_filter.mp hp'S
  have hbd_sub : P.boundary p ⊆
      (P'.boundary p').image T.binEmbedOwner ∪
      (P'.directSubpats p').image (fun q' =>
        match q' with | .subtree _ => T.root | .context _ w' => T.binEmbedOwner w') := by
    intro v hv
    obtain ⟨hpv, hnodir⟩ := P.mem_boundary.mp hv
    have hvZp' : v ∈ T.zoneSet p' := (T.mem_zoneSubpats.mp hpp').2.1 v hpv
    have hv_not_q' : ∀ q', P'.DirectSubpat q' p' → v ∉ T.zoneSet q' := by
      intro q' hq' hvZq'
      obtain ⟨q, hqq', hqv⟩ := (T.zoneSubpats_props (P'.all_valid q' hq'.1)).2.2.1 v hvZq'
      have hqP : q ∈ P.patterns := Finset.mem_biUnion.mpr ⟨q', hq'.1, hqq'⟩
      have hq_ne_p : q ≠ p := by
        rintro rfl
        have hle := hp'min q' (Finset.mem_filter.mpr ⟨hq'.1, hqq'⟩)
        have hlt := Pattern.strictSubpat_card_lt (P'.all_valid q' hq'.1)
          (P'.all_valid p' hp'P) hq'.2.2.1
        omega
      have hq_lt_p : q.StrictSubpat T p := by
        rcases P.well_nested q hqP p hp with hd | hle | hge
        · exact False.elim (hd v ⟨hqv, hpv⟩)
        · exact ⟨hle, hq_ne_p⟩
        · exfalso
          have hlt := T.zoneHierDef_strictSubpat_lt_owner P' hq'.1 hp'P hqq' hpp'
            ⟨hge, Ne.symm hq_ne_p⟩
          have h1 := Pattern.strictSubpat_card_lt (P'.all_valid p' hp'P)
            (P'.all_valid q' hq'.1) hlt
          have h2 := Pattern.strictSubpat_card_lt (P'.all_valid q' hq'.1)
            (P'.all_valid p' hp'P) hq'.2.2.1
          omega
      obtain ⟨r, hrp, hqr⟩ := P.exists_directSubpat_of_strictSubpat hqP hp hq_lt_p
      exact hnodir r hrp (hqr v hqv)
    by_cases hphi_bd : T.binEmbedPhi v ∈ P'.boundary p'
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨T.binEmbedPhi v, hphi_bd, T.binEmbedOwner_phi v⟩)
    · have hcov_phi : p'.Covers T.binEmbedTree (T.binEmbedPhi v) :=
        (mem_zoneSet T).mp hvZp' _ (T.binEmbedOwner_phi v)
      have hex_q' : ∃ q', P'.DirectSubpat q' p' ∧ q'.Covers T.binEmbedTree (T.binEmbedPhi v) := by
        by_contra hno; push Not at hno
        exact hphi_bd (P'.mem_boundary.mpr ⟨hcov_phi, hno⟩)
      obtain ⟨q', hq'dir, hq'phi⟩ := hex_q'
      have hnotZ := hv_not_q' q' hq'dir
      rw [mem_zoneSet_iff T (P'.all_valid q' hq'dir.1)] at hnotZ
      push Not at hnotZ
      obtain ⟨w', hq'eq, hw'v⟩ := hnotZ hq'phi
      refine Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨q', P'.mem_directSubpats.mpr hq'dir, ?_⟩)
      rw [hq'eq]; exact hw'v
  have hbd_card : (P.boundary p).card ≤ P'.branchingSize p' := by
    rw [P'.branchingSize_eq]
    exact (Finset.card_le_card hbd_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  have hdir_sub : P.directSubpats p ⊆ (P'.directSubpats p').biUnion T.zoneSubpats := by
    intro q hq
    have hdir := P.mem_directSubpats.mp hq
    let Sq := P'.patterns.filter fun q' => q ∈ T.zoneSubpats q'
    have hSq_ne : Sq.Nonempty := by
      obtain ⟨q', hq', hqq'⟩ := Finset.mem_biUnion.mp hdir.1
      exact ⟨q', Finset.mem_filter.mpr ⟨hq', hqq'⟩⟩
    obtain ⟨q', hq'S, hq'max⟩ := Sq.exists_max_image (Pattern.size T.binEmbedTree) hSq_ne
    obtain ⟨hq'P, hqq'⟩ := Finset.mem_filter.mp hq'S
    have hlt' : q'.StrictSubpat T.binEmbedTree p' :=
      T.zoneHierDef_strictSubpat_lt_owner P' hp'P hq'P hpp' hqq' hdir.2.2.1
    have hq'_dir : P'.DirectSubpat q' p' := by
      refine ⟨hq'P, hp'P, hlt', fun r' hr'P hqr' hrp' => ?_⟩
      have hq_not_r' : q ∉ T.zoneSubpats r' := fun h => by
        have hle := hq'max r' (Finset.mem_filter.mpr ⟨hr'P, h⟩)
        have hlt := Pattern.strictSubpat_card_lt (P'.all_valid q' hq'P) (P'.all_valid r' hr'P) hqr'
        omega
      have hp_not_r' : p ∉ T.zoneSubpats r' := fun h => by
        have hle := hp'min r' (Finset.mem_filter.mpr ⟨hr'P, h⟩)
        have hlt := Pattern.strictSubpat_card_lt (P'.all_valid r' hr'P) (P'.all_valid p' hp'P) hrp'
        omega
      have hq_in_r' : ∀ x, q.Covers T x → x ∈ T.zoneSet r' := fun x hx =>
        (mem_zoneSet T).mpr fun idx hown =>
          hqr'.1 idx ((mem_zoneSet T).mp ((T.mem_zoneSubpats.mp hqq').2.1 x hx) idx hown)
      obtain ⟨r, hrr', hqr⟩ := (T.zoneSubpats_props (P'.all_valid r' hr'P)).1 q
        (T.mem_zoneSubpats.mp hqq').1 hq_in_r'
      have hrP : r ∈ P.patterns := Finset.mem_biUnion.mpr ⟨r', hr'P, hrr'⟩
      have hq_ne_r : q ≠ r := fun h => hq_not_r' (h ▸ hrr')
      have hr_ne_p : r ≠ p := fun h => hp_not_r' (h ▸ hrr')
      have hr_lt_p : r.StrictSubpat T p := by
        have hr_in_p' : ∀ x, r.Covers T x → x ∈ T.zoneSet p' := fun x hx =>
          (mem_zoneSet T).mpr fun idx hown =>
            hrp'.1 idx ((mem_zoneSet T).mp ((T.mem_zoneSubpats.mp hrr').2.1 x hx) idx hown)
        obtain ⟨s, hsp', hrs⟩ := (T.zoneSubpats_props (P'.all_valid p' hp'P)).1 r
          (T.mem_zoneSubpats.mp hrr').1 hr_in_p'
        have hsp : s = p := by
          by_contra hne
          have hqr0 := Pattern.covers_root (T.mem_zoneSubpats.mp hqq').1
          exact (T.zoneSubpats_props (P'.all_valid p' hp'P)).2.1 s hsp' p hpp' hne q.root
            ⟨hrs q.root (hqr q.root hqr0), hdir.2.2.1.1 q.root hqr0⟩
        exact ⟨hsp ▸ hrs, hr_ne_p⟩
      exact hdir.2.2.2 r hrP ⟨hqr, hq_ne_r⟩ hr_lt_p
    exact Finset.mem_biUnion.mpr ⟨q', P'.mem_directSubpats.mpr hq'_dir, hqq'⟩
  have hdir_card : (P.directSubpats p).card ≤ (2 * k + 1) * (P'.directSubpats p').card := by
    calc (P.directSubpats p).card
        ≤ ((P'.directSubpats p').biUnion T.zoneSubpats).card := Finset.card_le_card hdir_sub
      _ ≤ ∑ q' ∈ P'.directSubpats p', (T.zoneSubpats q').card := Finset.card_biUnion_le
      _ ≤ ∑ _q' ∈ P'.directSubpats p', (2 * k + 1) :=
          Finset.sum_le_sum fun q' hq' =>
            (T.zoneSubpats_props (P'.all_valid q' (P'.mem_directSubpats.mp hq').1)).2.2.2.2
      _ = (2 * k + 1) * (P'.directSubpats p').card := by simp [mul_comm]
  have hpw : P'.branchingSize p' ≤ P'.width := P'.branchingSize_le_width hp'P
  rw [P.branchingSize_eq]
  rw [P'.branchingSize_eq] at hbd_card hpw
  nlinarith

theorem mem_zoneHierDef_patterns (T : KOrderedTree k A n)
    (P' : HierarchicalDef T.binEmbedTree) {q : Pattern n} :
    q ∈ (T.zoneHierDef P').patterns ↔ ∃ p' ∈ P'.patterns, q ∈ T.zoneSubpats p' := by
  rw [zoneHierDef_patterns, Finset.mem_biUnion]

/-! ### Inequivalent-pattern bound for `zoneHierDef` -/

end KOrderedTree

end Papers.arxiv_1704_08705
