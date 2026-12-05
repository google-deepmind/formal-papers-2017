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
# Normal-Form Refinement of Hierarchical Definitions (Section 4.4)

Formalizes the combinatorial two-step normal-form refinement of Section 4.4 (`Theorem 4.6`,
`thm:hierarchical-def`) of `arXiv:1704.08705`:

* Normal form (`HierarchicalDef.IsType1`, `IsType2`, `IsNormalForm`) and its exact 4-case
  decomposition (`HierarchicalDef.normalForm_cases`) corresponding to Figure 4.
* Step 1 (`HierarchicalDef.refineStep1`): adds maximal subpatterns of `p ∈ P` rooted at every
  boundary vertex `w ∈ ∂p` and every direct-subpattern root `q.root` (`q ⋖ p`), ensuring every
  branching tree has height `≤ 1`, with depth `≤ (width + 1) * depth + width` and at most
  `(width + 1) * inequivCount` inequivalent patterns.
* Step 2 (`HierarchicalDef.refineStep2`): for each context `(v, w) ∈ P₁` having a direct
  context subpattern `(v', w) ⋖ (v, w)` with `T.Edge v v'` and `v ∈ ∂(v, w)`, adds `(v, v')`,
  achieving full normal form (`toNormalForm_isNormalForm`) while multiplying depth and inequivalent
  patterns by at most `2`.
-/

public section

namespace Papers.arxiv_1704_08705

/-! ### Normal-form predicates and 4-case structural decomposition -/

namespace HierarchicalDef

variable {k n : ℕ} {A : Type*} {T : KOrderedTree k A n}

/-- Type 1 pattern (Section 4.4, item 1): `∂p = {p.root}` and every direct subpattern of `p` is a
subtree pattern. -/
@[expose] def IsType1 (P : HierarchicalDef T) (p : Pattern n) : Prop :=
  P.boundary p = {p.root} ∧ ∀ q, P.DirectSubpat q p → q.isContext = false

/-- Type 2 pattern (Section 4.4, item 2): `p` has exactly two distinct direct subpatterns whose
covered sets partition `V[p]` (`∂p = ∅`). -/
@[expose] def IsType2 (P : HierarchicalDef T) (p : Pattern n) : Prop :=
  ∃ p₁ p₂, p₁ ≠ p₂ ∧ P.directSubpats p = {p₁, p₂} ∧ P.boundary p = ∅

/-- A hierarchical definition `(T, P)` is in normal form iff every `p ∈ P` is Type 1 or Type 2. -/
@[expose] def IsNormalForm (P : HierarchicalDef T) : Prop :=
  ∀ p ∈ P.patterns, P.IsType1 p ∨ P.IsType2 p

/-- Every vertex `x ∈ V[p] \ ∂p` is covered by a unique direct subpattern of `p`. -/
theorem exists_directSubpat_covering (P : HierarchicalDef T) {p : Pattern n} {x : Fin n}
    (hx : p.Covers T x) (hnb : x ∉ P.boundary p) :
    ∃ q, P.DirectSubpat q p ∧ q.Covers T x := by
  by_contra hnone
  push Not at hnone
  exact hnb (P.mem_boundary.mpr ⟨hx, hnone⟩)

/-- Every node belongs to the boundary of at most one pattern in `P`. -/
theorem boundary_unique (P : HierarchicalDef T) {p₁ p₂ : Pattern n} {v : Fin n}
    (hp1 : p₁ ∈ P.patterns) (hp2 : p₂ ∈ P.patterns)
    (h1 : v ∈ P.boundary p₁) (h2 : v ∈ P.boundary p₂) : p₁ = p₂ := by
  have hc1 := (P.mem_boundary.mp h1).1
  have hc2 := (P.mem_boundary.mp h2).1
  rcases P.well_nested p₁ hp1 p₂ hp2 with hd | hle | hge
  · exact False.elim (hd v ⟨hc1, hc2⟩)
  · by_contra hne
    obtain ⟨q, hqp, h1q⟩ := P.exists_directSubpat_of_strictSubpat hp1 hp2 ⟨hle, hne⟩
    exact (P.mem_boundary.mp h2).2 q hqp (h1q v hc1)
  · by_contra hne
    obtain ⟨q, hqp, h2q⟩ := P.exists_directSubpat_of_strictSubpat hp2 hp1 ⟨hge, Ne.symm hne⟩
    exact (P.mem_boundary.mp h1).2 q hqp (h2q v hc2)

/-- Exact 4-case decomposition of any pattern `p ∈ P` in a normal-form hierarchical definition
(Figure 4 / Section 4.4), directly driving the TSLP translation in Section 5. -/
theorem normalForm_cases (P : HierarchicalDef T) (hNF : P.IsNormalForm) {p : Pattern n}
    (hp : p ∈ P.patterns) :
    (∃ v, p = .subtree v ∧ P.boundary p = {v} ∧
      ∀ q, P.DirectSubpat q p ↔ ∃ i c, T.succ v i = some c ∧ q = .subtree c) ∨
    (∃ v w i, p = .context v w ∧ P.boundary p = {v} ∧ T.succ v i = some w ∧
      ∀ q, P.DirectSubpat q p ↔ ∃ j c, T.succ v j = some c ∧ c ≠ w ∧ q = .subtree c) ∨
    (∃ v u, p = .subtree v ∧ P.boundary p = ∅ ∧
      P.DirectSubpat (.context v u) p ∧ P.DirectSubpat (.subtree u) p ∧
      P.directSubpats p = {.context v u, .subtree u}) ∨
    (∃ v u w, p = .context v w ∧ P.boundary p = ∅ ∧
      P.DirectSubpat (.context v u) p ∧ P.DirectSubpat (.context u w) p ∧
      P.directSubpats p = {.context v u, .context u w}) := by
  have hpv := P.all_valid p hp
  rcases hNF p hp with ⟨hbd, hall_sub⟩ | ⟨p₁, p₂, hne, hdir, hbd⟩
  · -- Type 1
    have hchild_dir : ∀ c, T.Edge p.root c → p.Covers T c → P.DirectSubpat (.subtree c) p := by
      intro c hed hcov
      have hnb : c ∉ P.boundary p := by
        rw [hbd, Finset.mem_singleton]
        rintro rfl; exact T.acyclic _ (Relation.TransGen.single hed)
      obtain ⟨q, hqp, hqc⟩ := P.exists_directSubpat_covering hcov hnb
      cases hq_c : q with
      | context _ _ =>
          have hctx := hall_sub q hqp
          rw [hq_c] at hctx; simp [Pattern.isContext_context] at hctx
      | subtree r =>
          subst hq_c
          have hrt_anc_r : T.Anc p.root r :=
            Pattern.anc_root_of_covers (hqp.2.2.1.1 r (T.anc_refl r))
          have hr_ne_rt : r ≠ p.root := by
            rintro rfl
            exact hqp.2.2.1.2 (Pattern.subpat_antisymm (P.all_valid _ hqp.1) hpv hqp.2.2.1.1
              (fun x hx => Pattern.anc_root_of_covers hx))
          have hpa_rt_r : T.ProperAnc p.root r := T.properAnc_iff.mpr ⟨hrt_anc_r, hr_ne_rt.symm⟩
          have : r = c := by
            rcases Relation.reflTransGen_iff_eq_or_transGen.mp hqc with rfl | hpa_rc
            · rfl
            · exact False.elim (T.acyclic p.root
                (T.properAnc_of_properAnc_of_anc hpa_rt_r
                  (T.anc_parent_of_properAnc hpa_rc hed)))
          exact this ▸ hqp
    have hdir_child : ∀ q, P.DirectSubpat q p → ∃ i c, T.succ p.root i = some c ∧
        p.Covers T c ∧ q = .subtree c := by
      intro q hqp
      cases hq_c : q with
      | context _ _ =>
          have hctx := hall_sub q hqp
          rw [hq_c] at hctx; simp [Pattern.isContext_context] at hctx
      | subtree r =>
          subst hq_c
          have hr_cov : p.Covers T r := hqp.2.2.1.1 r (T.anc_refl r)
          have hr_ne_rt : r ≠ p.root := by
            rintro rfl
            exact hqp.2.2.1.2 (Pattern.subpat_antisymm (P.all_valid _ hqp.1) hpv hqp.2.2.1.1
              (fun x hx => Pattern.anc_root_of_covers hx))
          obtain ⟨i, c, hsc, hcr⟩ := T.exists_first_child_of_properAnc
            (T.properAnc_iff.mpr ⟨Pattern.anc_root_of_covers hr_cov, hr_ne_rt.symm⟩)
          have hcov_c : p.Covers T c :=
            Pattern.covers_convex (Pattern.covers_root hpv)
              (Relation.ReflTransGen.single ⟨i, hsc⟩) hcr hr_cov
          have hcd : P.DirectSubpat (.subtree c) p := hchild_dir c ⟨i, hsc⟩ hcov_c
          have hrc_eq : r = c := by
            by_contra hne_rc
            have hsub : (Pattern.subtree r).Subpat T (.subtree c) :=
              fun x hx => T.anc_trans hcr hx
            exact hqp.2.2.2 (.subtree c) hcd.1
              ⟨hsub, fun h => hne_rc (by injection h)⟩ hcd.2.2.1
          exact ⟨i, c, hsc, hcov_c, hrc_eq ▸ rfl⟩
    cases hp_c : p with
    | subtree v =>
        subst hp_c
        left
        refine ⟨v, rfl, hbd, fun q => ⟨fun hq => ?_, ?_⟩⟩
        · obtain ⟨i, c, hsc, _, rfl⟩ := hdir_child q hq
          exact ⟨i, c, hsc, rfl⟩
        · rintro ⟨i, c, hsc, rfl⟩
          exact hchild_dir c ⟨i, hsc⟩ (Relation.ReflTransGen.single ⟨i, hsc⟩)
    | context v w =>
        subst hp_c
        right; left
        obtain ⟨⟨u, i⟩, ⟨hucov, hsu⟩, _⟩ := Pattern.exists_unique_holeEdge hpv
        have huv : u = v := by
          by_contra hne_uv
          have hnb : u ∉ P.boundary (.context v w) := by
            rw [hbd, Finset.mem_singleton]; exact hne_uv
          obtain ⟨q, hqp, hqu⟩ := P.exists_directSubpat_covering hucov hnb
          cases hq_c : q with
          | context _ _ =>
              have hctx := hall_sub q hqp
              rw [hq_c] at hctx; simp [Pattern.isContext_context] at hctx
          | subtree r =>
              subst hq_c
              have hwcov : (Pattern.subtree r).Covers T w :=
                T.anc_trans hqu (Relation.ReflTransGen.single ⟨i, hsu⟩)
              exact (hqp.2.2.1.1 w hwcov).2 (T.anc_refl w)
        subst huv
        refine ⟨u, w, i, rfl, hbd, hsu, fun q => ⟨fun hq => ?_, ?_⟩⟩
        · obtain ⟨j, c, hsc, hcov, rfl⟩ := hdir_child q hq
          exact ⟨j, c, hsc, fun heq => hcov.2 (heq ▸ T.anc_refl w), rfl⟩
        · rintro ⟨j, c, hsc, hne_cw, rfl⟩
          have hnw : ¬ T.Anc w c := fun hwc => by
            have hji : j = i := (T.first_child_unique hsu hsc hwc (T.anc_refl c)).1.symm
            exact hne_cw (Option.some.inj ((hji ▸ hsc).symm.trans hsu))
          exact hchild_dir c ⟨j, hsc⟩ ⟨Relation.ReflTransGen.single ⟨j, hsc⟩, hnw⟩
  · -- Type 2: `p₁, p₂` partition `V[p]`
    have hp1d : P.DirectSubpat p₁ p := P.mem_directSubpats.mp (by rw [hdir]; simp)
    have hp2d : P.DirectSubpat p₂ p := P.mem_directSubpats.mp (by rw [hdir]; simp)
    have hcov_or : ∀ x, p.Covers T x ↔ p₁.Covers T x ∨ p₂.Covers T x := fun x => by
      constructor
      · intro hx
        have hnb : x ∉ P.boundary p := by rw [hbd]; exact Finset.notMem_empty _
        obtain ⟨q, hqp, hqx⟩ := P.exists_directSubpat_covering hx hnb
        have hqm : q ∈ P.directSubpats p := P.mem_directSubpats.mpr hqp
        rw [hdir, Finset.mem_insert, Finset.mem_singleton] at hqm
        rcases hqm with rfl | rfl
        · exact Or.inl hqx
        · exact Or.inr hqx
      · rintro (h1 | h2)
        · exact hp1d.2.2.1.1 x h1
        · exact hp2d.2.2.1.1 x h2
    have hpart_ctx : ∀ (a b : Pattern n), a ≠ b → P.DirectSubpat a p → P.DirectSubpat b p →
        P.directSubpats p = {a, b} → a.Covers T p.root →
        (∃ v u, p = .subtree v ∧ a = .context v u ∧ b = .subtree u) ∨
        (∃ v u w, p = .context v w ∧ a = .context v u ∧ b = .context u w) := by
      intro a b hab had hbd' hdab ha_rt
      have hdisj : a.Disjoint T b := P.directSubpat_disjoint had hbd' hab
      have hav := P.all_valid a had.1
      have hbv := P.all_valid b hbd'.1
      have ha_root : a.root = p.root :=
        T.anc_antisymm (Pattern.anc_root_of_covers ha_rt)
          (Pattern.anc_root_of_covers (had.2.2.1.1 a.root (Pattern.covers_root hav)))
      have ha_ctx : ∃ u, a = .context p.root u := by
        cases ha_c : a with
        | subtree r =>
            subst ha_c
            simp only [Pattern.root_subtree] at ha_root
            subst ha_root
            exfalso
            exact had.2.2.1.2 (Pattern.subpat_antisymm hav hpv had.2.2.1.1
              (fun x hx => Pattern.anc_root_of_covers hx))
        | context r u =>
            simp only [ha_c, Pattern.root_context] at ha_root
            exact ⟨u, ha_root ▸ rfl⟩
      obtain ⟨u, rfl⟩ := ha_ctx
      have hab_cov : ∀ x, p.Covers T x ↔ (Pattern.context p.root u).Covers T x ∨ b.Covers T x := by
        intro x
        have heq_set : ({p₁, p₂} : Finset (Pattern n)) = {.context p.root u, b} :=
          hdir.symm.trans hdab
        rw [hcov_or]
        have h1 : p₁ = .context p.root u ∨ p₁ = b := by
          have : p₁ ∈ ({.context p.root u, b} : Finset (Pattern n)) := by rw [← heq_set]; simp
          simpa using this
        have h2 : p₂ = .context p.root u ∨ p₂ = b := by
          have : p₂ ∈ ({.context p.root u, b} : Finset (Pattern n)) := by rw [← heq_set]; simp
          simpa using this
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd rfl hne
        · exact Iff.rfl
        · exact or_comm
        · exact absurd rfl hne
      have hb_cov_iff : ∀ x, b.Covers T x ↔ p.Covers T x ∧ T.Anc u x := fun x => by
        constructor
        · intro hbx
          have hpx := (hab_cov x).mpr (Or.inr hbx)
          have hna : ¬ (Pattern.context p.root u).Covers T x := fun h => hdisj x ⟨h, hbx⟩
          have hux : T.Anc u x := by
            by_contra hnu
            exact hna ⟨Pattern.anc_root_of_covers hpx, hnu⟩
          exact ⟨hpx, hux⟩
        · rintro ⟨hpx, hux⟩
          rcases (hab_cov x).mp hpx with ha | hb
          · exact False.elim (ha.2 hux)
          · exact hb
      cases hp_c : p with
      | subtree v =>
          subst hp_c
          have hbeq : b = .subtree u :=
            Pattern.covers_ext hbv trivial fun x => by
              rw [hb_cov_iff x]
              exact ⟨fun h => h.2, fun hux => ⟨T.anc_trans (T.properAnc_iff.mp hav).1 hux, hux⟩⟩
          exact Or.inl ⟨v, u, rfl, rfl, hbeq⟩
      | context v w =>
          subst hp_c
          have hucov : (Pattern.context v w).Covers T u := by
            refine ⟨(T.properAnc_iff.mp hav).1, fun hwu => ?_⟩
            have : ∀ x, (Pattern.context v w).Covers T x → (Pattern.context v u).Covers T x :=
              fun x hx => ⟨hx.1, fun hux => hx.2 (T.anc_trans hwu hux)⟩
            exact had.2.2.1.2 (Pattern.subpat_antisymm hav hpv had.2.2.1.1 this)
          have huw : T.ProperAnc u w := by
            have hle : T.Anc u w := by
              by_contra hnuw
              have hw_in_a : (Pattern.context v u).Covers T w :=
                ⟨(T.properAnc_iff.mp hpv).1, hnuw⟩
              exact (had.2.2.1.1 w hw_in_a).2 (T.anc_refl w)
            exact T.properAnc_iff.mpr ⟨hle, fun heq => hucov.2 (heq ▸ T.anc_refl w)⟩
          have hbeq : b = .context u w :=
            Pattern.covers_ext hbv huw fun x => by
              rw [hb_cov_iff x]
              exact ⟨fun ⟨⟨_, hnw⟩, hux⟩ => ⟨hux, hnw⟩,
                fun ⟨hux, hnw⟩ => ⟨⟨T.anc_trans (T.properAnc_iff.mp hav).1 hux, hnw⟩, hux⟩⟩
          exact Or.inr ⟨v, u, w, rfl, rfl, hbeq⟩
    rcases (hcov_or p.root).mp (Pattern.covers_root hpv) with h1rt | h2rt
    · rcases hpart_ctx p₁ p₂ hne hp1d hp2d hdir h1rt with ⟨v, u, rfl, rfl, rfl⟩ |
          ⟨v, u, w, rfl, rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨v, u, rfl, hbd, hp1d, hp2d, hdir⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨v, u, w, rfl, hbd, hp1d, hp2d, hdir⟩))
    · have hdir' : P.directSubpats p = {p₂, p₁} := hdir.trans (Finset.pair_comm p₁ p₂)
      rcases hpart_ctx p₂ p₁ hne.symm hp2d hp1d hdir' h2rt with ⟨v, u, rfl, rfl, rfl⟩ |
          ⟨v, u, w, rfl, rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨v, u, rfl, hbd, hp2d, hp1d, hdir'⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨v, u, w, rfl, hbd, hp2d, hp1d, hdir'⟩))

end HierarchicalDef

/-! ### Shared `PatternIso` transport helpers -/

namespace HierarchicalDef

variable {k n : ℕ} {A : Type*} {T : KOrderedTree k A n}

/-- Any edge-preserving bijection `e : V[p₁] ≃ V[p₂]` preserves `T.Anc` on covered sets. -/
theorem patternIso_preserves_anc {p₁ p₂ : Pattern n}
    (e : {z // p₁.Covers T z} ≃ {z // p₂.Covers T z})
    (hesucc : ∀ x y i, T.succ x.1 i = some y.1 ↔ T.succ (e x).1 i = some (e y).1)
    (x y : {z // p₁.Covers T z}) : T.Anc x.1 y.1 ↔ T.Anc (e x).1 (e y).1 := by
  have hfwd : ∀ {a b : Pattern n} (f : {z // a.Covers T z} → {z // b.Covers T z}),
      (∀ u v i, T.succ u.1 i = some v.1 → T.succ (f u).1 i = some (f v).1) →
      ∀ u v, T.Anc u.1 v.1 → T.Anc (f u).1 (f v).1 := by
    intro a b f hfs u v huv
    have hwf := T.isAcyclic_iff_wf.mp T.acyclic
    induction u using (InvImage.wf Subtype.val hwf).induction with
    | h u ih =>
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp huv with heq | hpa
        · rw [Subtype.ext heq]; exact T.anc_refl _
        · obtain ⟨i, c, huic, hcv⟩ := T.exists_first_child_of_properAnc hpa
          have hpc : a.Covers T c :=
            Pattern.covers_convex u.2 (Relation.ReflTransGen.single ⟨i, huic⟩) hcv v.2
          exact T.anc_trans (Relation.ReflTransGen.single ⟨i, hfs u ⟨c, hpc⟩ i huic⟩)
            (ih ⟨c, hpc⟩ ⟨i, huic⟩ hcv)
  refine ⟨hfwd e (fun u v i => (hesucc u v i).mp) x y, fun h => ?_⟩
  simpa using hfwd e.symm (fun u v i hu => by
    simpa using (hesucc (e.symm u) (e.symm v) i).mpr (by simpa using hu)) (e x) (e y) h

/-- Any edge-preserving bijection `e : V[p₁] ≃ V[p₂]` between valid patterns preserves `T.DfsLt`. -/
theorem patternIso_preserves_dfsLt {p₁ p₂ : Pattern n}
    (hp1v : p₁.IsValid T) (hp2v : p₂.IsValid T)
    (e : {z // p₁.Covers T z} ≃ {z // p₂.Covers T z})
    (hesucc : ∀ x y i, T.succ x.1 i = some y.1 ↔ T.succ (e x).1 i = some (e y).1)
    (he_anc : ∀ x y, T.Anc x.1 y.1 ↔ T.Anc (e x).1 (e y).1)
    (x y : {z // p₁.Covers T z}) : T.DfsLt x.1 y.1 ↔ T.DfsLt (e x).1 (e y).1 := by
  have hfwd : ∀ {a b : Pattern n} (ha : a.IsValid T)
      (f : {z // a.Covers T z} → {z // b.Covers T z}),
      (∀ u v i, T.succ u.1 i = some v.1 → T.succ (f u).1 i = some (f v).1) →
      (∀ u v, T.Anc u.1 v.1 → T.Anc (f u).1 (f v).1) →
      Function.Injective f →
      ∀ u v, T.DfsLt u.1 v.1 → T.DfsLt (f u).1 (f v).1 := by
    intro a b ha f hfs hfa hfi u v huv
    rcases huv with hpa | ⟨w, i, j, c₁, c₂, hlt, h1, h2, ha1, ha2⟩
    · left
      exact T.properAnc_iff.mpr ⟨hfa u v (T.properAnc_iff.mp hpa).1,
        fun h => (T.properAnc_iff.mp hpa).2 (congrArg Subtype.val (hfi (Subtype.ext h)))⟩
    · have hpu : T.Anc a.root w := by
        have hru := Pattern.anc_root_of_covers u.2
        have hwu := T.anc_trans (Relation.ReflTransGen.single ⟨i, h1⟩) ha1
        rcases T.anc_total_of_anc hru hwu with h | h
        · exact h
        · rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with heq | hpa'
          · exact heq ▸ T.anc_refl _
          · exfalso
            have hrv := Pattern.anc_root_of_covers v.2
            obtain ⟨r, cr, hr, hcr⟩ := T.exists_first_child_of_properAnc hpa'
            have h1' := (T.first_child_unique hr h1 (T.anc_trans hcr hru) ha1).1
            have h2' := (T.first_child_unique hr h2 (T.anc_trans hcr hrv) ha2).1
            omega
      have hpw : a.Covers T w :=
        Pattern.covers_convex (Pattern.covers_root ha) hpu
          (T.anc_trans (Relation.ReflTransGen.single ⟨i, h1⟩) ha1) u.2
      have hpc1 : a.Covers T c₁ :=
        Pattern.covers_convex hpw (Relation.ReflTransGen.single ⟨i, h1⟩) ha1 u.2
      have hpc2 : a.Covers T c₂ :=
        Pattern.covers_convex hpw (Relation.ReflTransGen.single ⟨j, h2⟩) ha2 v.2
      exact Or.inr ⟨(f ⟨w, hpw⟩).1, i, j, (f ⟨c₁, hpc1⟩).1, (f ⟨c₂, hpc2⟩).1, hlt,
        hfs ⟨w, hpw⟩ ⟨c₁, hpc1⟩ i h1, hfs ⟨w, hpw⟩ ⟨c₂, hpc2⟩ j h2,
        hfa ⟨c₁, hpc1⟩ u ha1, hfa ⟨c₂, hpc2⟩ v ha2⟩
  refine ⟨hfwd hp1v e (fun u v i => (hesucc u v i).mp) (fun u v => (he_anc u v).mp) e.injective x y,
    fun h => ?_⟩
  simpa using hfwd hp2v e.symm (fun u v i hu => by
    simpa using (hesucc (e.symm u) (e.symm v) i).mpr (by simpa using hu))
    (fun u v ha => by simpa using (he_anc (e.symm u) (e.symm v)).mpr (by simpa using ha))
    e.symm.injective (e x) (e y) h

/-- If a valid context `(r, w)` is a subpattern of `a` and `w ∉ V[a]`, then `a = (a.root, w)`. -/
theorem eq_context_of_hole_not_covers {a : Pattern n} {r w : Fin n}
    (hqv : (Pattern.context r w).IsValid T) (hsub : (Pattern.context r w).Subpat T a)
    (hwa : ¬ a.Covers T w) : a = .context a.root w := by
  have hrt : a.Covers T r := hsub r (Pattern.covers_root hqv)
  cases hac : a with
  | subtree ra =>
      exfalso
      exact hwa (hac ▸ T.anc_trans (Pattern.anc_root_of_covers (hac ▸ hrt))
        (T.properAnc_iff.mp hqv).1)
  | context ra wa =>
      rw [hac] at hrt hwa hsub
      have hw1 : T.Anc wa w := by
        by_contra hnu
        exact hwa ⟨T.anc_trans hrt.1 (T.properAnc_iff.mp hqv).1, hnu⟩
      have hw2 : T.Anc w wa := by
        by_contra hnu
        have hrw : T.Anc r wa := by
          rcases T.anc_total_of_anc (T.properAnc_iff.mp hqv).1 hw1 with h | h
          · exact h
          · exact False.elim (hrt.2 h)
        exact (hsub wa ⟨hrw, hnu⟩).2 (T.anc_refl wa)
      exact congrArg (Pattern.context ra) (T.anc_antisymm hw2 hw1).symm

/-- Transport any `P`-subpattern `q ≤ p₁` forward along a `P.PatternIso p₁ p₂` witness `e`. -/
theorem patternIso_map_subpat (P : HierarchicalDef T) {p₁ p₂ : Pattern n}
    (e : {z // p₁.Covers T z} ≃ {z // p₂.Covers T z})
    (he_anc : ∀ x y, T.Anc x.1 y.1 ↔ T.Anc (e x).1 (e y).1)
    (hesub : ∀ x, (Pattern.subtree x.1 ∈ P.patterns ∧ (Pattern.subtree x.1).Subpat T p₁) ↔
      (Pattern.subtree (e x).1 ∈ P.patterns ∧ (Pattern.subtree (e x).1).Subpat T p₂))
    (hectxs : ∀ x y, (Pattern.context x.1 y.1 ∈ P.patterns ∧
        (Pattern.context x.1 y.1).Subpat T p₁) ↔
      (Pattern.context (e x).1 (e y).1 ∈ P.patterns ∧
        (Pattern.context (e x).1 (e y).1).Subpat T p₂))
    (hectxh : ∀ x, (∃ w₁, p₁ = .context p₁.root w₁ ∧ Pattern.context x.1 w₁ ∈ P.patterns ∧
        (Pattern.context x.1 w₁).Subpat T p₁) ↔
      (∃ w₂, p₂ = .context p₂.root w₂ ∧ Pattern.context (e x).1 w₂ ∈ P.patterns ∧
        (Pattern.context (e x).1 w₂).Subpat T p₂))
    {q₁ : Pattern n} (hq1P : q₁ ∈ P.patterns) (hq1 : q₁.Subpat T p₁) :
    ∃ q₂ ∈ P.patterns, q₂.Subpat T p₂ ∧
      q₂.root = (e ⟨q₁.root, hq1 q₁.root (Pattern.covers_root (P.all_valid q₁ hq1P))⟩).1 ∧
      ∀ u : {z // p₁.Covers T z}, q₁.Covers T u.1 ↔ q₂.Covers T (e u).1 := by
  cases q₁ with
  | subtree r =>
      have hrt : p₁.Covers T r := hq1 r (T.anc_refl r)
      obtain ⟨hP, hsub⟩ := (hesub ⟨r, hrt⟩).mp ⟨hq1P, hq1⟩
      exact ⟨.subtree (e ⟨r, hrt⟩).1, hP, hsub, rfl, fun u => he_anc ⟨r, hrt⟩ u⟩
  | context r w =>
      have hqv := P.all_valid (.context r w) hq1P
      have hrt : p₁.Covers T r := hq1 r (Pattern.covers_root hqv)
      by_cases hwa : p₁.Covers T w
      · obtain ⟨hP, hsub⟩ := (hectxs ⟨r, hrt⟩ ⟨w, hwa⟩).mp ⟨hq1P, hq1⟩
        exact ⟨.context (e ⟨r, hrt⟩).1 (e ⟨w, hwa⟩).1, hP, hsub, rfl,
          fun u => and_congr (he_anc ⟨r, hrt⟩ u) (not_congr (he_anc ⟨w, hwa⟩ u))⟩
      · have hp1_eq := eq_context_of_hole_not_covers hqv hq1 hwa
        obtain ⟨w₂, hp2_eq, hP, hsub⟩ := (hectxh ⟨r, hrt⟩).mp ⟨w, hp1_eq, hq1P, hq1⟩
        refine ⟨.context (e ⟨r, hrt⟩).1 w₂, hP, hsub, rfl, fun u => ?_⟩
        have hnw1 : ¬ T.Anc w u.1 := (hp1_eq ▸ u.2 : (Pattern.context p₁.root w).Covers T u.1).2
        have hnw2 : ¬ T.Anc w₂ (e u).1 :=
          (hp2_eq ▸ (e u).2 : (Pattern.context p₂.root w₂).Covers T (e u).1).2
        exact and_congr (he_anc ⟨r, hrt⟩ u) (iff_of_true hnw1 hnw2)

/-- Given `P`-isomorphic `p₁, p₂` and matched valid subpatterns `q₁ ≤ p₁`, `q₂ ≤ p₂` with identical
covered sets under `e`, `q₁ ∈ P ↔ q₂ ∈ P`. -/
theorem patternIso_mem_iff_of_cov (P : HierarchicalDef T) {p₁ p₂ : Pattern n}
    (e : {z // p₁.Covers T z} ≃ {z // p₂.Covers T z})
    (he_anc : ∀ x y, T.Anc x.1 y.1 ↔ T.Anc (e x).1 (e y).1)
    (hesub : ∀ x, (Pattern.subtree x.1 ∈ P.patterns ∧ (Pattern.subtree x.1).Subpat T p₁) ↔
      (Pattern.subtree (e x).1 ∈ P.patterns ∧ (Pattern.subtree (e x).1).Subpat T p₂))
    (hectxs : ∀ x y, (Pattern.context x.1 y.1 ∈ P.patterns ∧
        (Pattern.context x.1 y.1).Subpat T p₁) ↔
      (Pattern.context (e x).1 (e y).1 ∈ P.patterns ∧
        (Pattern.context (e x).1 (e y).1).Subpat T p₂))
    (hectxh : ∀ x, (∃ w₁, p₁ = .context p₁.root w₁ ∧ Pattern.context x.1 w₁ ∈ P.patterns ∧
        (Pattern.context x.1 w₁).Subpat T p₁) ↔
      (∃ w₂, p₂ = .context p₂.root w₂ ∧ Pattern.context (e x).1 w₂ ∈ P.patterns ∧
        (Pattern.context (e x).1 w₂).Subpat T p₂))
    {q₁ q₂ : Pattern n} (hq1v : q₁.IsValid T) (hq2v : q₂.IsValid T)
    (hq1 : q₁.Subpat T p₁) (hq2 : q₂.Subpat T p₂)
    (hcov : ∀ u : {z // p₁.Covers T z}, q₁.Covers T u.1 ↔ q₂.Covers T (e u).1) :
    q₁ ∈ P.patterns ↔ q₂ ∈ P.patterns := by
  constructor
  · intro hm1
    obtain ⟨q₂', hq2'P, hq2'sub, _, hq2'cov⟩ :=
      P.patternIso_map_subpat e he_anc hesub hectxs hectxh hm1 hq1
    have heq : q₂ = q₂' := Pattern.covers_ext hq2v (P.all_valid q₂' hq2'P) fun x => by
      by_cases hxp : p₂.Covers T x
      · have h1 := hcov (e.symm ⟨x, hxp⟩)
        have h2 := hq2'cov (e.symm ⟨x, hxp⟩)
        simp only [Equiv.apply_symm_apply] at h1 h2
        exact h1.symm.trans h2
      · exact ⟨fun h => False.elim (hxp (hq2 x h)), fun h => False.elim (hxp (hq2'sub x h))⟩
    exact heq ▸ hq2'P
  · intro hm2
    have he_anc' : ∀ x y : {z // p₂.Covers T z}, T.Anc x.1 y.1 ↔ T.Anc (e.symm x).1 (e.symm y).1 :=
      fun x y => by simpa using (he_anc (e.symm x) (e.symm y)).symm
    have hesub' : ∀ x : {z // p₂.Covers T z},
        (Pattern.subtree x.1 ∈ P.patterns ∧ (Pattern.subtree x.1).Subpat T p₂) ↔
        (Pattern.subtree (e.symm x).1 ∈ P.patterns ∧ (Pattern.subtree (e.symm x).1).Subpat T p₁) :=
      fun x => by simpa using (hesub (e.symm x)).symm
    have hectxs' : ∀ x y : {z // p₂.Covers T z},
        (Pattern.context x.1 y.1 ∈ P.patterns ∧ (Pattern.context x.1 y.1).Subpat T p₂) ↔
        (Pattern.context (e.symm x).1 (e.symm y).1 ∈ P.patterns ∧
          (Pattern.context (e.symm x).1 (e.symm y).1).Subpat T p₁) :=
      fun x y => by simpa using (hectxs (e.symm x) (e.symm y)).symm
    have hectxh' : ∀ x : {z // p₂.Covers T z},
        (∃ w₂, p₂ = .context p₂.root w₂ ∧ Pattern.context x.1 w₂ ∈ P.patterns ∧
          (Pattern.context x.1 w₂).Subpat T p₂) ↔
        (∃ w₁, p₁ = .context p₁.root w₁ ∧ Pattern.context (e.symm x).1 w₁ ∈ P.patterns ∧
          (Pattern.context (e.symm x).1 w₁).Subpat T p₁) :=
      fun x => by simpa using (hectxh (e.symm x)).symm
    obtain ⟨q₁', hq1'P, hq1'sub, _, hq1'cov⟩ :=
      P.patternIso_map_subpat e.symm he_anc' hesub' hectxs' hectxh' hm2 hq2
    have heq : q₁ = q₁' := Pattern.covers_ext hq1v (P.all_valid q₁' hq1'P) fun x => by
      by_cases hxp : p₁.Covers T x
      · have h1 := hcov ⟨x, hxp⟩
        have h2 := hq1'cov (e ⟨x, hxp⟩)
        simp only [Equiv.symm_apply_apply] at h2
        exact h1.trans h2
      · exact ⟨fun h => False.elim (hxp (hq1 x h)), fun h => False.elim (hxp (hq1'sub x h))⟩
    exact heq ▸ hq1'P

/-- Build the 3 subpattern conjuncts (conjuncts 5, 6, 7) of `Q.PatternIso r₁ r₂` from a single
covering-preserving membership equivalence `hmem` + `he_anc` + `hehole`. -/
theorem patternIso_of_mem_transfer (Q : HierarchicalDef T) {r₁ r₂ : Pattern n}
    (hr1v : r₁.IsValid T) (hr2v : r₂.IsValid T)
    (e : {z // r₁.Covers T z} ≃ {z // r₂.Covers T z})
    (hctx : r₁.isContext = r₂.isContext)
    (hsucc : ∀ x y i, T.succ x.1 i = some y.1 ↔ T.succ (e x).1 i = some (e y).1)
    (hlab : ∀ x a, T.label x.1 a ↔ T.label (e x).1 a)
    (hhole : ∀ x i, r₁.HoleEdge T x.1 i ↔ r₂.HoleEdge T (e x).1 i)
    (hmem : ∀ {s₁ s₂ : Pattern n}, s₁.IsValid T → s₂.IsValid T →
      s₁.Subpat T r₁ → s₂.Subpat T r₂ →
      (∀ z : {u // r₁.Covers T u}, s₁.Covers T z.1 ↔ s₂.Covers T (e z).1) →
      (s₁ ∈ Q.patterns ↔ s₂ ∈ Q.patterns)) :
    Q.PatternIso r₁ r₂ := by
  have he_anc := patternIso_preserves_anc e hsucc
  have hsub_iff : ∀ {r : Pattern n}, r.IsValid T → ∀ (x : {u // r.Covers T u}),
      (Pattern.subtree x.1).Subpat T r ↔
        ∀ (u : {z // r.Covers T z}) i, r.HoleEdge T u.1 i → ¬ T.Anc x.1 u.1 := by
    intro r _ x
    cases r with
    | subtree rt =>
        simp only [Pattern.holeEdge_subtree, false_implies, implies_true, iff_true]
        exact fun z hxz => T.anc_trans x.2 hxz
    | context rt w =>
        constructor
        · intro hsub u i hsu hxu
          exact (hsub w (T.anc_trans hxu (Relation.ReflTransGen.single ⟨i, hsu⟩))).2 (T.anc_refl w)
        · intro hno z hxz
          refine ⟨T.anc_trans x.2.1 hxz, fun hwz => ?_⟩
          rcases T.anc_total_of_anc hxz hwz with hxw | hwx
          · obtain ⟨⟨u, i⟩, ⟨huc, hsu⟩, _⟩ := Pattern.exists_unique_holeEdge
              (T.properAnc_iff.mpr ⟨hxw, fun heq => x.2.2 (by rw [heq]; exact T.anc_refl w)⟩)
            have hur : (Pattern.context rt w).Covers T u := ⟨T.anc_trans x.2.1 huc.1, huc.2⟩
            exact hno ⟨u, hur⟩ i hsu huc.1
          · exact x.2.2 hwx
  have hctx_sub_iff : ∀ {r : Pattern n}, r.IsValid T → ∀ (x y : {u // r.Covers T u}),
      (Pattern.context x.1 y.1).IsValid T ∧ (Pattern.context x.1 y.1).Subpat T r ↔
        T.ProperAnc x.1 y.1 ∧ ∀ (u : {z // r.Covers T z}) i, r.HoleEdge T u.1 i →
          T.Anc x.1 u.1 → T.Anc y.1 u.1 := by
    intro r _ x y
    refine and_congr Iff.rfl ?_
    cases r with
    | subtree rt =>
        simp only [Pattern.holeEdge_subtree, false_implies, implies_true, iff_true]
        exact fun z ⟨hxz, _⟩ => T.anc_trans x.2 hxz
    | context rt w =>
        constructor
        · intro hsub u i hsu hxu
          by_contra hnyu
          have hnw : ¬ T.Anc y.1 w := fun hyw =>
            hnyu (T.anc_parent_of_properAnc (T.properAnc_iff.mpr ⟨hyw, fun h => y.2.2
              (by rw [h]; exact T.anc_refl w)⟩) ⟨i, hsu⟩)
          exact (hsub w ⟨T.anc_trans hxu (Relation.ReflTransGen.single ⟨i, hsu⟩), hnw⟩).2
            (T.anc_refl w)
        · intro hall z ⟨hxz, hnyz⟩
          refine ⟨T.anc_trans x.2.1 hxz, fun hwz => ?_⟩
          rcases T.anc_total_of_anc hxz hwz with hxw | hwx
          · obtain ⟨⟨u, i⟩, ⟨huc, hsu⟩, _⟩ := Pattern.exists_unique_holeEdge
              (T.properAnc_iff.mpr ⟨hxw, fun heq => x.2.2 (by rw [heq]; exact T.anc_refl w)⟩)
            have hur : (Pattern.context rt w).Covers T u := ⟨T.anc_trans x.2.1 huc.1, huc.2⟩
            exact hnyz (T.anc_trans (hall ⟨u, hur⟩ i hsu huc.1)
              (T.anc_trans (Relation.ReflTransGen.single ⟨i, hsu⟩) hwz))
          · exact x.2.2 hwx
  have hctxh_valid_iff : ∀ {r : Pattern n}, r.IsValid T → ∀ (x : {u // r.Covers T u}),
      (∃ w, r = .context r.root w ∧ (Pattern.context x.1 w).IsValid T) ↔
        ∃ (u : {z // r.Covers T z}), ∃ i, r.HoleEdge T u.1 i ∧ T.Anc x.1 u.1 := by
    intro r hr x
    cases r with
    | subtree _ => simp [Pattern.holeEdge_subtree]
    | context rt w =>
        simp only [Pattern.root_context, Pattern.context.injEq, true_and, exists_eq_left',
      Pattern.isValid_context]
        constructor
        · intro hpa
          obtain ⟨⟨u, i⟩, ⟨huc, hsu⟩, _⟩ := Pattern.exists_unique_holeEdge hpa
          exact ⟨⟨u, T.anc_trans x.2.1 huc.1, huc.2⟩, i, hsu, huc.1⟩
        · rintro ⟨u, i, hsu, hxu⟩
          exact Relation.TransGen.tail' hxu ⟨i, hsu⟩
  refine ⟨e, hctx, hsucc, hlab, hhole, ?_, ?_, ?_⟩
  · -- Conjunct 5: subtree subpatterns
    intro x
    have hsub_eq : (Pattern.subtree x.1).Subpat T r₁ ↔ (Pattern.subtree (e x).1).Subpat T r₂ := by
      rw [hsub_iff hr1v x, hsub_iff hr2v (e x)]
      exact ⟨fun h u i hh ha => h (e.symm u) i ((hhole (e.symm u) i).mpr (by simpa using hh))
          ((he_anc x (e.symm u)).mpr (by simpa using ha)),
        fun h u i hh ha => h (e u) i ((hhole u i).mp hh) ((he_anc x u).mp ha)⟩
    constructor
    · rintro ⟨hm, hsub⟩
      have hsub2 := hsub_eq.mp hsub
      exact ⟨(hmem (s₁ := .subtree x.1) (s₂ := .subtree (e x).1) trivial trivial hsub hsub2
        fun z => he_anc x z).mp hm, hsub2⟩
    · rintro ⟨hm, hsub⟩
      have hsub1 := hsub_eq.mpr hsub
      exact ⟨(hmem (s₁ := .subtree x.1) (s₂ := .subtree (e x).1) trivial trivial hsub1 hsub
        fun z => he_anc x z).mpr hm, hsub1⟩
  · -- Conjunct 6: internal context subpatterns
    intro x y
    have hpa_eq : T.ProperAnc x.1 y.1 ↔ T.ProperAnc (e x).1 (e y).1 := by
      simp only [T.properAnc_iff, he_anc]
      exact and_congr Iff.rfl ⟨fun h he => h (congrArg Subtype.val (e.injective (Subtype.ext he))),
        fun h he => h (congrArg Subtype.val (congrArg e (Subtype.ext he)))⟩
    have hctx_eq : ((Pattern.context x.1 y.1).IsValid T ∧ (Pattern.context x.1 y.1).Subpat T r₁) ↔
        ((Pattern.context (e x).1 (e y).1).IsValid T ∧
          (Pattern.context (e x).1 (e y).1).Subpat T r₂) := by
      rw [hctx_sub_iff hr1v x y, hctx_sub_iff hr2v (e x) (e y)]
      refine and_congr hpa_eq ⟨fun h u i hh ha => ?_, fun h u i hh ha => ?_⟩
      · have h1 := h (e.symm u) i ((hhole (e.symm u) i).mpr (by simpa using hh))
          ((he_anc x (e.symm u)).mpr (by simpa using ha))
        simpa using (he_anc y (e.symm u)).mp h1
      · exact (he_anc y u).mpr (h (e u) i ((hhole u i).mp hh) ((he_anc x u).mp ha))
    constructor
    · rintro ⟨hm, hsub⟩
      obtain ⟨hpa2, hsub2⟩ := hctx_eq.mp ⟨Q.all_valid _ hm, hsub⟩
      exact ⟨(hmem (Q.all_valid _ hm) hpa2 hsub hsub2
        fun z => and_congr (he_anc x z) (not_congr (he_anc y z))).mp hm, hsub2⟩
    · rintro ⟨hm, hsub⟩
      obtain ⟨hpa1, hsub1⟩ := hctx_eq.mpr ⟨Q.all_valid _ hm, hsub⟩
      exact ⟨(hmem hpa1 (Q.all_valid _ hm) hsub1 hsub
        fun z => and_congr (he_anc x z) (not_congr (he_anc y z))).mpr hm, hsub1⟩
  · -- Conjunct 7: hole-sharing context subpatterns
    intro x
    constructor
    · rintro ⟨w₁, hr1_eq, hm, hsub⟩
      have hpa1 : T.ProperAnc x.1 w₁ := Q.all_valid _ hm
      obtain ⟨u, i, hh, hxu⟩ := (hctxh_valid_iff hr1v x).mp ⟨w₁, hr1_eq, hpa1⟩
      obtain ⟨w₂, hr2_eq, hpa2⟩ := (hctxh_valid_iff hr2v (e x)).mpr
        ⟨e u, i, (hhole u i).mp hh, (he_anc x u).mp hxu⟩
      have hsub2 : (Pattern.context (e x).1 w₂).Subpat T r₂ := fun z ⟨hxz, hnw2z⟩ => by
        have hx2 : (Pattern.context r₂.root w₂).Covers T (e x).1 := hr2_eq ▸ (e x).2
        rw [hr2_eq]
        exact ⟨T.anc_trans hx2.1 hxz, hnw2z⟩
      have hcov : ∀ z : {u // r₁.Covers T u},
          (Pattern.context x.1 w₁).Covers T z.1 ↔ (Pattern.context (e x).1 w₂).Covers T (e z).1 :=
        fun z => by
          have h1 : ¬ T.Anc w₁ z.1 :=
            (hr1_eq ▸ z.2 : (Pattern.context r₁.root w₁).Covers T z.1).2
          have h2 : ¬ T.Anc w₂ (e z).1 :=
            (hr2_eq ▸ (e z).2 : (Pattern.context r₂.root w₂).Covers T (e z).1).2
          exact and_congr (he_anc x z) (iff_of_true h1 h2)
      exact ⟨w₂, hr2_eq, (hmem (s₁ := .context x.1 w₁) (s₂ := .context (e x).1 w₂)
        hpa1 hpa2 hsub hsub2 hcov).mp hm, hsub2⟩
    · rintro ⟨w₂, hr2_eq, hm, hsub⟩
      have hpa2 : T.ProperAnc (e x).1 w₂ := Q.all_valid _ hm
      obtain ⟨u, i, hh, hxu⟩ := (hctxh_valid_iff hr2v (e x)).mp ⟨w₂, hr2_eq, hpa2⟩
      obtain ⟨w₁, hr1_eq, hpa1⟩ := (hctxh_valid_iff hr1v x).mpr
        ⟨e.symm u, i, (hhole (e.symm u) i).mpr (by simpa using hh),
          (he_anc x (e.symm u)).mpr (by simpa using hxu)⟩
      have hsub1 : (Pattern.context x.1 w₁).Subpat T r₁ := fun z ⟨hxz, hnw1z⟩ => by
        have hx1 : (Pattern.context r₁.root w₁).Covers T x.1 := hr1_eq ▸ x.2
        rw [hr1_eq]
        exact ⟨T.anc_trans hx1.1 hxz, hnw1z⟩
      have hcov : ∀ z : {u // r₁.Covers T u},
          (Pattern.context x.1 w₁).Covers T z.1 ↔ (Pattern.context (e x).1 w₂).Covers T (e z).1 :=
        fun z => by
          have h1 : ¬ T.Anc w₁ z.1 :=
            (hr1_eq ▸ z.2 : (Pattern.context r₁.root w₁).Covers T z.1).2
          have h2 : ¬ T.Anc w₂ (e z).1 :=
            (hr2_eq ▸ (e z).2 : (Pattern.context r₂.root w₂).Covers T (e z).1).2
          exact and_congr (he_anc x z) (iff_of_true h1 h2)
      exact ⟨w₁, hr1_eq, (hmem (s₁ := .context x.1 w₁) (s₂ := .context (e x).1 w₂)
        hpa1 hpa2 hsub1 hsub hcov).mpr hm, hsub1⟩

end HierarchicalDef

/-! ### Maximal subpattern rooted at a vertex inside a pattern (arbitrary `k`) -/

namespace KOrderedTree

variable {k n : ℕ} {A : Type*}

/-- Maximal subpattern of `p` rooted at `v` in an arbitrary `k`-ordered tree `T`. -/
@[expose] noncomputable def maxSubpatArb (T : KOrderedTree k A n) (p : Pattern n) (v : Fin n) :
    Pattern n :=
  match p with
  | .subtree _ => .subtree v
  | .context _ w =>
      let _ := Classical.dec (T.Anc v w)
      if T.Anc v w then .context v w else .subtree v

theorem maxSubpatArb_subtree (T : KOrderedTree k A n) (r v : Fin n) :
    T.maxSubpatArb (.subtree r) v = .subtree v := by rfl

theorem maxSubpatArb_context (T : KOrderedTree k A n) (r w v : Fin n) :
    T.maxSubpatArb (.context r w) v =
      @ite _ (T.Anc v w) (Classical.dec _) (.context v w) (.subtree v) := by rfl

theorem maxSubpatArb_root (T : KOrderedTree k A n) (p : Pattern n) (v : Fin n) :
    (T.maxSubpatArb p v).root = v := by
  cases p with
  | subtree _ => rfl
  | context _ w => simp only [maxSubpatArb]; split_ifs <;> rfl

theorem maxSubpatArb_isValid {T : KOrderedTree k A n} {p : Pattern n} {v : Fin n}
    (hv : p.Covers T v) : (T.maxSubpatArb p v).IsValid T := by
  cases p with
  | subtree _ => trivial
  | context _ w =>
      simp only [maxSubpatArb]
      split_ifs with hvw
      · exact T.properAnc_iff.mpr ⟨hvw, fun heq => hv.2 (heq ▸ T.anc_refl w)⟩
      · trivial

theorem maxSubpatArb_covers_iff {T : KOrderedTree k A n} {p : Pattern n} {v : Fin n}
    (hv : p.Covers T v) (x : Fin n) :
    (T.maxSubpatArb p v).Covers T x ↔ T.Anc v x ∧ p.Covers T x := by
  cases p with
  | subtree r =>
      exact ⟨fun h => ⟨h, T.anc_trans hv h⟩, fun h => h.1⟩
  | context r w =>
      simp only [maxSubpatArb]
      split_ifs with hvw
      · exact ⟨fun ⟨hvx, hnwx⟩ => ⟨hvx, ⟨T.anc_trans hv.1 hvx, hnwx⟩⟩,
          fun ⟨hvx, _, hnwx⟩ => ⟨hvx, hnwx⟩⟩
      · constructor
        · intro hvx
          refine ⟨hvx, T.anc_trans hv.1 hvx, fun hwx => ?_⟩
          rcases T.anc_total_of_anc hvx hwx with h | h
          · exact hvw h
          · exact hv.2 h
        · exact fun h => h.1

theorem maxSubpatArb_subpat {T : KOrderedTree k A n} {p : Pattern n} {v : Fin n}
    (hv : p.Covers T v) : (T.maxSubpatArb p v).Subpat T p :=
  fun x hx => ((T.maxSubpatArb_covers_iff hv x).mp hx).2

theorem maxSubpatArb_subpat_of_anc {T : KOrderedTree k A n} {p : Pattern n} {u v : Fin n}
    (hu : p.Covers T u) (hv : p.Covers T v) (huv : T.Anc u v) :
    (T.maxSubpatArb p v).Subpat T (T.maxSubpatArb p u) := fun x hx => by
  have ⟨hvx, hpx⟩ := (T.maxSubpatArb_covers_iff hv x).mp hx
  exact (T.maxSubpatArb_covers_iff hu x).mpr ⟨T.anc_trans huv hvx, hpx⟩

theorem maxSubpatArb_eq_self {T : KOrderedTree k A n} {p : Pattern n} (hp : p.IsValid T) :
    T.maxSubpatArb p p.root = p :=
  Pattern.covers_ext (T.maxSubpatArb_isValid (Pattern.covers_root hp)) hp fun x => by
    rw [T.maxSubpatArb_covers_iff (Pattern.covers_root hp)]
    exact ⟨fun h => h.2, fun h => ⟨Pattern.anc_root_of_covers h, h⟩⟩

end KOrderedTree

/-! ### Step 1: Adding branching-tree subpatterns (`refineStep1`) -/

namespace HierarchicalDef

variable {k n : ℕ} {A : Type*} {T : KOrderedTree k A n}

/-- Anchor vertices for Step 1 inside a pattern `p ∈ P`: its boundary `∂p` together with the roots
of all direct subpatterns `q ⋖ p`. -/
noncomputable def step1Anchors (P : HierarchicalDef T) (p : Pattern n) : Finset (Fin n) :=
  P.boundary p ∪ (P.directSubpats p).image Pattern.root

theorem mem_step1Anchors (P : HierarchicalDef T) {p : Pattern n} {v : Fin n} :
    v ∈ P.step1Anchors p ↔ v ∈ P.boundary p ∨ ∃ q, P.DirectSubpat q p ∧ q.root = v := by
  simp only [step1Anchors, Finset.mem_union, Finset.mem_image, mem_directSubpats]

theorem step1Anchors_card_le (P : HierarchicalDef T) (p : Pattern n) :
    (P.step1Anchors p).card ≤ P.branchingSize p := by
  rw [P.branchingSize_eq]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)

theorem covers_of_mem_step1Anchors (P : HierarchicalDef T) {p : Pattern n} {v : Fin n}
    (hv : v ∈ P.step1Anchors p) : p.Covers T v := by
  rcases P.mem_step1Anchors.mp hv with hbd | ⟨q, hqp, rfl⟩
  · exact (P.mem_boundary.mp hbd).1
  · exact hqp.2.2.1.1 q.root (Pattern.covers_root (P.all_valid q hqp.1))

theorem not_properAnc_of_directSubpat_covers_anchor (P : HierarchicalDef T) {p q : Pattern n}
    {v : Fin n} (hv : v ∈ P.step1Anchors p) (hqp : P.DirectSubpat q p) (hqv : q.Covers T v) :
    q.root = v := by
  rcases P.mem_step1Anchors.mp hv with hbd | ⟨q', hq'p, rfl⟩
  · exact False.elim ((P.mem_boundary.mp hbd).2 q hqp hqv)
  · by_cases hqq' : q = q'
    · rw [hqq']
    · exact False.elim (P.directSubpat_disjoint hqp hq'p hqq' q'.root
        ⟨hqv, Pattern.covers_root (P.all_valid q' hq'p.1)⟩)

/-- Intrinsic characterization of `v ∈ P.step1Anchors p`: `v ∈ V[p]` and no strict `P`-subpattern
of `p` covers `v` strictly below its root. -/
theorem mem_step1Anchors_iff_no_strict_cover (P : HierarchicalDef T) {p : Pattern n}
    (hp : p ∈ P.patterns) {v : Fin n} (hv : p.Covers T v) :
    v ∈ P.step1Anchors p ↔
      ¬ ∃ q ∈ P.patterns, q.StrictSubpat T p ∧ q.Covers T v ∧ q.root ≠ v := by
  constructor
  · intro hvA ⟨q, hqP, hqlt, hqv, hne⟩
    obtain ⟨r, hrp, hqr⟩ := P.exists_directSubpat_of_strictSubpat hqP hp hqlt
    have hrt := P.not_properAnc_of_directSubpat_covers_anchor hvA hrp (hqr v hqv)
    have h1 := Pattern.anc_root_of_covers (hqr q.root (Pattern.covers_root (P.all_valid q hqP)))
    exact hne (T.anc_antisymm (Pattern.anc_root_of_covers hqv) (hrt ▸ h1))
  · intro hno
    by_cases hbd : v ∈ P.boundary p
    · exact P.mem_step1Anchors.mpr (Or.inl hbd)
    · obtain ⟨q, hqp, hqv⟩ := P.exists_directSubpat_covering hv hbd
      have hrt : q.root = v := by by_contra hne; exact hno ⟨q, hqp.1, hqp.2.2.1, hqv, hne⟩
      exact P.mem_step1Anchors.mpr (Or.inr ⟨q, hqp, hrt⟩)

/-- Step-1 refinement `P.refineStep1`: adds `T.maxSubpatArb p v` for every `p ∈ P` and every
anchor `v ∈ P.step1Anchors p`. -/
noncomputable def refineStep1 (P : HierarchicalDef T) : HierarchicalDef T where
  patterns := P.patterns ∪ P.patterns.biUnion fun p => (P.step1Anchors p).image (T.maxSubpatArb p)
  all_valid := fun r hr => by
    rcases Finset.mem_union.mp hr with hrP | hrNew
    · exact P.all_valid r hrP
    · obtain ⟨p, _, hrm⟩ := Finset.mem_biUnion.mp hrNew
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hrm
      exact T.maxSubpatArb_isValid (P.covers_of_mem_step1Anchors hv)
  root_mem := Finset.mem_union_left _ P.root_mem
  well_nested := by
    have hrep : ∀ r ∈ P.patterns ∪ P.patterns.biUnion
        (fun p => (P.step1Anchors p).image (T.maxSubpatArb p)),
        r ∈ P.patterns ∨ ∃ p ∈ P.patterns, ∃ v ∈ P.step1Anchors p, r = T.maxSubpatArb p v := by
      intro r hr
      rcases Finset.mem_union.mp hr with h | h
      · exact Or.inl h
      · obtain ⟨p, hp, hm⟩ := Finset.mem_biUnion.mp h
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
        exact Or.inr ⟨p, hp, v, hv, rfl⟩
    have hcmp_sub : ∀ {p₂ s : Pattern n} {v₂ : Fin n},
        p₂ ∈ P.patterns → s ∈ P.patterns → s.StrictSubpat T p₂ → v₂ ∈ P.step1Anchors p₂ →
        s.Disjoint T (T.maxSubpatArb p₂ v₂) ∨ s.Subpat T (T.maxSubpatArb p₂ v₂) := by
      intro p₂ s v₂ hp2 hs hsp2 hv2
      obtain ⟨q, hqp2, hsq⟩ := P.exists_directSubpat_of_strictSubpat hs hp2 hsp2
      have hv2c := P.covers_of_mem_step1Anchors hv2
      by_cases hanc : T.Anc v₂ q.root
      · right
        intro x hsx
        have hqx := hsq x hsx
        exact (T.maxSubpatArb_covers_iff hv2c x).mpr
          ⟨T.anc_trans hanc (Pattern.anc_root_of_covers hqx), hqp2.2.2.1.1 x hqx⟩
      · left
        intro x ⟨hsx, hrx⟩
        have hqx := hsq x hsx
        have hv2x := ((T.maxSubpatArb_covers_iff hv2c x).mp hrx).1
        rcases T.anc_total_of_anc hv2x (Pattern.anc_root_of_covers hqx) with h | h
        · exact hanc h
        · have hqv2 : q.Covers T v₂ :=
            Pattern.covers_convex (Pattern.covers_root (P.all_valid q hqp2.1)) h hv2x hqx
          exact hanc ((P.not_properAnc_of_directSubpat_covers_anchor hv2 hqp2 hqv2) ▸ T.anc_refl _)
    have hcmp_same : ∀ {p : Pattern n} {v₁ v₂ : Fin n},
        p.Covers T v₁ → p.Covers T v₂ →
        (T.maxSubpatArb p v₁).Disjoint T (T.maxSubpatArb p v₂) ∨
        (T.maxSubpatArb p v₁).Subpat T (T.maxSubpatArb p v₂) ∨
        (T.maxSubpatArb p v₂).Subpat T (T.maxSubpatArb p v₁) := by
      intro p v₁ v₂ h1 h2
      by_cases h12 : T.Anc v₁ v₂
      · exact Or.inr (Or.inr (T.maxSubpatArb_subpat_of_anc h1 h2 h12))
      · by_cases h21 : T.Anc v₂ v₁
        · exact Or.inr (Or.inl (T.maxSubpatArb_subpat_of_anc h2 h1 h21))
        · left
          intro x ⟨hx1, hx2⟩
          have ha1 := ((T.maxSubpatArb_covers_iff h1 x).mp hx1).1
          have ha2 := ((T.maxSubpatArb_covers_iff h2 x).mp hx2).1
          rcases T.anc_total_of_anc ha1 ha2 with h | h
          · exact h12 h
          · exact h21 h
    intro r₁ hr1 r₂ hr2
    rcases hrep r₁ hr1 with h1P | ⟨p₁, hp1, v₁, hv1, rfl⟩ <;>
    rcases hrep r₂ hr2 with h2P | ⟨p₂, hp2, v₂, hv2, rfl⟩
    · exact P.well_nested r₁ h1P r₂ h2P
    · rcases P.well_nested r₁ h1P p₂ hp2 with hd | hle | hge
      · exact Or.inl fun x ⟨h1, h2⟩ => hd x ⟨h1, T.maxSubpatArb_subpat
          (P.covers_of_mem_step1Anchors hv2) x h2⟩
      · by_cases heq : r₁ = p₂
        · subst heq
          exact Or.inr (Or.inr (T.maxSubpatArb_subpat (P.covers_of_mem_step1Anchors hv2)))
        · rcases hcmp_sub hp2 h1P ⟨hle, heq⟩ hv2 with hd | hsub
          · exact Or.inl hd
          · exact Or.inr (Or.inl hsub)
      · exact Or.inr (Or.inr (Pattern.subpat_trans
          (T.maxSubpatArb_subpat (P.covers_of_mem_step1Anchors hv2)) hge))
    · rcases P.well_nested p₁ hp1 r₂ h2P with hd | hle | hge
      · exact Or.inl fun x ⟨h1, h2⟩ => hd x ⟨T.maxSubpatArb_subpat
          (P.covers_of_mem_step1Anchors hv1) x h1, h2⟩
      · exact Or.inr (Or.inl (Pattern.subpat_trans
          (T.maxSubpatArb_subpat (P.covers_of_mem_step1Anchors hv1)) hle))
      · by_cases heq : r₂ = p₁
        · subst heq
          exact Or.inr (Or.inl (T.maxSubpatArb_subpat (P.covers_of_mem_step1Anchors hv1)))
        · rcases hcmp_sub hp1 h2P ⟨hge, heq⟩ hv1 with hd | hsub
          · exact Or.inl (Pattern.disjoint_symm hd)
          · exact Or.inr (Or.inr hsub)
    · rcases P.well_nested p₁ hp1 p₂ hp2 with hd | hle | hge
      · exact Or.inl fun x ⟨h1, h2⟩ => hd x ⟨T.maxSubpatArb_subpat
          (P.covers_of_mem_step1Anchors hv1) x h1,
          T.maxSubpatArb_subpat (P.covers_of_mem_step1Anchors hv2) x h2⟩
      · by_cases heq : p₁ = p₂
        · subst heq
          exact hcmp_same (P.covers_of_mem_step1Anchors hv1) (P.covers_of_mem_step1Anchors hv2)
        · rcases hcmp_sub hp2 hp1 ⟨hle, heq⟩ hv2 with hd | hsub
          · exact Or.inl fun x ⟨h1, h2⟩ => hd x ⟨T.maxSubpatArb_subpat
              (P.covers_of_mem_step1Anchors hv1) x h1, h2⟩
          · exact Or.inr (Or.inl (Pattern.subpat_trans
              (T.maxSubpatArb_subpat (P.covers_of_mem_step1Anchors hv1)) hsub))
      · by_cases heq : p₂ = p₁
        · subst heq
          exact hcmp_same (P.covers_of_mem_step1Anchors hv1) (P.covers_of_mem_step1Anchors hv2)
        · rcases hcmp_sub hp1 hp2 ⟨hge, heq⟩ hv1 with hd | hsub
          · exact Or.inl fun x ⟨h1, h2⟩ => hd x ⟨T.maxSubpatArb_subpat
              (P.covers_of_mem_step1Anchors hv2) x h2, h1⟩
          · exact Or.inr (Or.inr (Pattern.subpat_trans
              (T.maxSubpatArb_subpat (P.covers_of_mem_step1Anchors hv2)) hsub))

theorem mem_refineStep1_patterns (P : HierarchicalDef T) {r : Pattern n} :
    r ∈ P.refineStep1.patterns ↔
      r ∈ P.patterns ∨ ∃ p ∈ P.patterns, ∃ v ∈ P.step1Anchors p, r = T.maxSubpatArb p v := by
  change r ∈ P.patterns ∪ P.patterns.biUnion (fun p => (P.step1Anchors p).image (T.maxSubpatArb p))
    ↔ _
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
  exact or_congr Iff.rfl ⟨fun ⟨p, hp, v, hv, h⟩ => ⟨p, hp, v, hv, h.symm⟩,
    fun ⟨p, hp, v, hv, h⟩ => ⟨p, hp, v, hv, h.symm⟩⟩

theorem refineStep1_unique_enclosing (P : HierarchicalDef T) {r : Pattern n}
    (hr : r ∈ P.refineStep1.patterns) (hrn : r ∉ P.patterns) :
    ∃! p, p ∈ P.patterns ∧ r.root ∈ P.step1Anchors p ∧ r = T.maxSubpatArb p r.root ∧
      ∀ p' ∈ P.patterns, r.Subpat T p' → p.Subpat T p' := by
  obtain ⟨p, hp, v, hv, rfl⟩ := (P.mem_refineStep1_patterns.mp hr).resolve_left hrn
  have hrt : (T.maxSubpatArb p v).root = v := T.maxSubpatArb_root p v
  rw [hrt]
  have hmin : ∀ p' ∈ P.patterns, (T.maxSubpatArb p v).Subpat T p' → p.Subpat T p' := by
    intro p' hp' hsub
    have hr_val := T.maxSubpatArb_isValid (P.covers_of_mem_step1Anchors hv)
    have hv_cov : (T.maxSubpatArb p v).Covers T v := by
      convert Pattern.covers_root hr_val using 1; exact hrt.symm
    rcases P.well_nested p hp p' hp' with hd | hle | hge
    · exact False.elim (hd v ⟨P.covers_of_mem_step1Anchors hv, hsub v hv_cov⟩)
    · exact hle
    · by_cases heq : p' = p
      · exact heq ▸ Pattern.subpat_refl T p
      · exfalso
        obtain ⟨q, hqp, hp'q⟩ := P.exists_directSubpat_of_strictSubpat hp' hp ⟨hge, heq⟩
        have hqv : q.Covers T v := hp'q v (hsub v hv_cov)
        have hqr : q.root = v := P.not_properAnc_of_directSubpat_covers_anchor hv hqp hqv
        have hq_sub : q.Subpat T (T.maxSubpatArb p v) := fun x hqx =>
          (T.maxSubpatArb_covers_iff (P.covers_of_mem_step1Anchors hv) x).mpr
            ⟨hqr ▸ Pattern.anc_root_of_covers hqx, hqp.2.2.1.1 x hqx⟩
        have hq_eq : q = T.maxSubpatArb p v :=
          Pattern.subpat_antisymm (P.all_valid q hqp.1) hr_val hq_sub
            (Pattern.subpat_trans hsub hp'q)
        exact hrn (hq_eq ▸ hqp.1)
  refine ⟨p, ⟨hp, hv, rfl, hmin⟩, fun p' ⟨hp', hv', heq', hmin'⟩ => ?_⟩
  exact Pattern.subpat_antisymm (P.all_valid p' hp') (P.all_valid p hp)
    (hmin' p hp (T.maxSubpatArb_subpat (P.covers_of_mem_step1Anchors hv)))
    (hmin p' hp' (heq'.symm ▸ T.maxSubpatArb_subpat (P.covers_of_mem_step1Anchors hv')))

/-- Every pattern `r ∈ P.refineStep1.patterns` has the form `T.maxSubpatArb p r.root` for some
`p ∈ P.patterns` with `r.root ∈ P.step1Anchors p`. -/
theorem refineStep1_mem_maxSubpatArb (P : HierarchicalDef T) {r : Pattern n}
    (hr : r ∈ P.refineStep1.patterns) :
    ∃ p ∈ P.patterns, r.root ∈ P.step1Anchors p ∧ r = T.maxSubpatArb p r.root ∧
      (r ∈ P.patterns → p = r) := by
  by_cases hrP : r ∈ P.patterns
  · refine ⟨r, hrP, ?_, (T.maxSubpatArb_eq_self (P.all_valid r hrP)).symm, fun _ => rfl⟩
    exact (P.mem_step1Anchors_iff_no_strict_cover hrP (Pattern.covers_root (P.all_valid r hrP))).mpr
      fun ⟨q, hqP, hqlt, hqr, hne⟩ => hne (T.anc_antisymm (Pattern.anc_root_of_covers hqr)
        (Pattern.anc_root_of_covers (hqlt.1 q.root (Pattern.covers_root (P.all_valid q hqP)))))
  · obtain ⟨p, ⟨hp, hv, heq, _⟩, _⟩ := P.refineStep1_unique_enclosing hr hrP
    exact ⟨p, hp, hv, heq, fun h => False.elim (hrP h)⟩

/-- Structural postcondition of Step 1: every pattern `r ∈ P.refineStep1.patterns` is either
Type 1, Type 2, or a context `(v, w)` with `∂_{P₁}(r) = {v}`, one direct context subpattern
`(v', w)` where `T.Edge v v'`, and all other direct subpatterns being child subtrees. -/
theorem refineStep1_structure (P : HierarchicalDef T) {r : Pattern n}
    (hr : r ∈ P.refineStep1.patterns) :
    P.refineStep1.IsType1 r ∨ P.refineStep1.IsType2 r ∨
      ∃ v w v', r = .context v w ∧ P.refineStep1.DirectSubpat (.context v' w) r ∧
        T.Edge v v' ∧ P.refineStep1.boundary r = {v} ∧
        ∀ q, P.refineStep1.DirectSubpat q r →
          q = .context v' w ∨ ∃ c, T.Edge v c ∧ c ≠ v' ∧ q = .subtree c := by
  let P₁ := P.refineStep1
  have hrv := P₁.all_valid r hr
  obtain ⟨p, hp, hvA, hr_eq, hp_eq⟩ := P.refineStep1_mem_maxSubpatArb hr
  set v := r.root
  have hvc : p.Covers T v := P.covers_of_mem_step1Anchors hvA
  have hr_sub_p : r.Subpat T p := by rw [hr_eq]; exact T.maxSubpatArb_subpat hvc
  have hpat_cases : ∀ q : Pattern n, (∃ u, q = .subtree u) ∨ (∃ u w, q = .context u w) :=
    fun q => by
      cases q with
      | subtree u => exact Or.inl ⟨u, rfl⟩
      | context u w => exact Or.inr ⟨u, w, rfl⟩
  -- Case split on whether `v ∈ P.boundary p` or `v = q.root` for some `q ⋖_P p`
  rcases P.mem_step1Anchors.mp hvA with hv_bd | ⟨q, hqp, hqrt⟩
  · -- Subcase A: `v ∈ P.boundary p`. Every child `c ∈ V[r]` of `v` is in `step1Anchors p`!
    have hchild_anc : ∀ c, T.Edge v c → r.Covers T c → c ∈ P.step1Anchors p := by
      intro c hed hrc
      have hpc : p.Covers T c := hr_sub_p c hrc
      refine (P.mem_step1Anchors_iff_no_strict_cover hp hpc).mpr
        fun ⟨q', hq'P, hq'lt, hq'c, hne⟩ => ?_
      obtain ⟨s, hsp, hq's⟩ := P.exists_directSubpat_of_strictSubpat hq'P hp hq'lt
      have hsc : s.Covers T c := hq's c hq'c
      have hsr : T.Anc s.root c := Pattern.anc_root_of_covers hsc
      have hsv : ¬ s.Covers T v := (P.mem_boundary.mp hv_bd).2 s hsp
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hsr with hs_eq | hpa_sc
      · have h1 := Pattern.anc_root_of_covers
          (hq's q'.root (Pattern.covers_root (P.all_valid q' hq'P)))
        exact hne (T.anc_antisymm (Pattern.anc_root_of_covers hq'c) (hs_eq ▸ h1))
      · have hsp_v : T.Anc s.root v := T.anc_parent_of_properAnc hpa_sc hed
        exact hsv (Pattern.covers_convex (Pattern.covers_root (P.all_valid s hsp.1))
          hsp_v (Relation.ReflTransGen.single hed) hsc)
    have hchild_dir : ∀ c, T.Edge v c → r.Covers T c → P₁.DirectSubpat (T.maxSubpatArb p c) r := by
      intro c hed hrc
      have hcA := hchild_anc c hed hrc
      have hcmem : T.maxSubpatArb p c ∈ P₁.patterns :=
        P.mem_refineStep1_patterns.mpr (Or.inr ⟨p, hp, c, hcA, rfl⟩)
      have hcsub : (T.maxSubpatArb p c).Subpat T r := by
        rw [hr_eq]
        exact T.maxSubpatArb_subpat_of_anc hvc (P.covers_of_mem_step1Anchors hcA)
          (Relation.ReflTransGen.single hed)
      have hcne : T.maxSubpatArb p c ≠ r := fun h => by
        have := congrArg Pattern.root h
        rw [T.maxSubpatArb_root] at this
        exact T.acyclic c (Relation.TransGen.single (this ▸ hed))
      refine ⟨hcmem, hr, ⟨hcsub, hcne⟩, fun s hsP hcs hsr => ?_⟩
      have hcv := T.maxSubpatArb_isValid (P.covers_of_mem_step1Anchors hcA)
      have hsv := P₁.all_valid s hsP
      -- Clean direct proof that NO `s ∈ P₁` satisfies `s < r` and `s.Covers T v`!
      have hsv_not : ¬ s.Covers T v := by
        intro hsv_cov
        by_cases hs_in_P : s ∈ P.patterns
        · have hs_lt_p : s.StrictSubpat T p :=
            ⟨Pattern.subpat_trans hsr.1 hr_sub_p,
              fun heq => hsr.2 (Pattern.subpat_antisymm hsv hrv hsr.1 (heq ▸ hr_sub_p))⟩
          obtain ⟨q', hq'p, hsq'⟩ := P.exists_directSubpat_of_strictSubpat hs_in_P hp hs_lt_p
          exact (P.mem_boundary.mp hv_bd).2 q' hq'p (hsq' v hsv_cov)
        · obtain ⟨p', ⟨hp'P, hv'A, hs_eq', hmin'⟩, _⟩ := P.refineStep1_unique_enclosing hsP hs_in_P
          have hp'_le_p : p'.Subpat T p := hmin' p hp (Pattern.subpat_trans hsr.1 hr_sub_p)
          by_cases heqp : p' = p
          · subst heqp
            have hsr_v : T.Anc s.root v := Pattern.anc_root_of_covers hsv_cov
            have hvr_s : T.Anc v s.root :=
              Pattern.anc_root_of_covers (hsr.1 s.root (Pattern.covers_root hsv))
            have hrt_eq : s.root = v := T.anc_antisymm hsr_v hvr_s
            exact hsr.2 (by rw [hs_eq', hrt_eq, ← hr_eq])
          · obtain ⟨q', hq'p, hp'q'⟩ :=
              P.exists_directSubpat_of_strictSubpat hp'P hp ⟨hp'_le_p, heqp⟩
            have hs_sub_p' : s.Subpat T p' := by
              rw [hs_eq']; exact T.maxSubpatArb_subpat (P.covers_of_mem_step1Anchors hv'A)
            exact (P.mem_boundary.mp hv_bd).2 q' hq'p (hp'q' v (hs_sub_p' v hsv_cov))
      have hc_cov : (T.maxSubpatArb p c).Covers T c := by
        convert Pattern.covers_root hcv using 1; exact (T.maxSubpatArb_root p c).symm
      have hsrt_anc_c : T.Anc s.root c := Pattern.anc_root_of_covers (hcs.1 c hc_cov)
      have hv_anc_srt : T.Anc v s.root :=
        Pattern.anc_root_of_covers (hsr.1 s.root (Pattern.covers_root hsv))
      have hsrt_eq_c : s.root = c := by
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hsrt_anc_c with h | hpa
        · exact h.symm
        · have hs_le_v := T.anc_parent_of_properAnc hpa hed
          exact False.elim (hsv_not (T.anc_antisymm hs_le_v hv_anc_srt ▸ Pattern.covers_root hsv))
      have hs_le_mc : s.Subpat T (T.maxSubpatArb p c) := fun x hsx =>
        (T.maxSubpatArb_covers_iff (P.covers_of_mem_step1Anchors hcA) x).mpr
          ⟨hsrt_eq_c ▸ Pattern.anc_root_of_covers hsx, hr_sub_p x (hsr.1 x hsx)⟩
      exact hcs.2 (Pattern.subpat_antisymm hcv hsv hcs.1 hs_le_mc)
    -- Every `s ⋖_{P₁} r` equals `T.maxSubpatArb p c` for some child `c ∈ V[r]` of `v`!
    have hno_cov_v : ∀ s, P₁.DirectSubpat s r → ¬ s.Covers T v := by
      intro s hsr hsv_cov
      have hsv := P₁.all_valid s hsr.1
      by_cases hs_in_P : s ∈ P.patterns
      · have hs_lt_p : s.StrictSubpat T p :=
          ⟨Pattern.subpat_trans hsr.2.2.1.1 hr_sub_p,
            fun heq => hsr.2.2.1.2 (Pattern.subpat_antisymm hsv hrv hsr.2.2.1.1 (heq ▸ hr_sub_p))⟩
        obtain ⟨q', hq'p, hsq'⟩ := P.exists_directSubpat_of_strictSubpat hs_in_P hp hs_lt_p
        exact (P.mem_boundary.mp hv_bd).2 q' hq'p (hsq' v hsv_cov)
      · obtain ⟨p', ⟨hp'P, hv'A, hs_eq', hmin'⟩, _⟩ := P.refineStep1_unique_enclosing hsr.1 hs_in_P
        have hp'_le_p : p'.Subpat T p := hmin' p hp (Pattern.subpat_trans hsr.2.2.1.1 hr_sub_p)
        by_cases heqp : p' = p
        · subst heqp
          have hrt_eq : s.root = v := T.anc_antisymm (Pattern.anc_root_of_covers hsv_cov)
            (Pattern.anc_root_of_covers (hsr.2.2.1.1 s.root (Pattern.covers_root hsv)))
          exact hsr.2.2.1.2 (by rw [hs_eq', hrt_eq, ← hr_eq])
        · obtain ⟨q', hq'p, hp'q'⟩ := P.exists_directSubpat_of_strictSubpat hp'P hp ⟨hp'_le_p, heqp⟩
          have hs_sub_p' : s.Subpat T p' := by
            rw [hs_eq']; exact T.maxSubpatArb_subpat (P.covers_of_mem_step1Anchors hv'A)
          exact (P.mem_boundary.mp hv_bd).2 q' hq'p (hp'q' v (hs_sub_p' v hsv_cov))
    have hdir_iff : ∀ s, P₁.DirectSubpat s r ↔ ∃ c, T.Edge v c ∧ r.Covers T c ∧
        s = T.maxSubpatArb p c := fun s => by
      constructor
      · intro hsr
        have hsv := P₁.all_valid s hsr.1
        have hrt_ne : s.root ≠ v := fun h => hno_cov_v s hsr (h ▸ Pattern.covers_root hsv)
        have hrt_cov := hsr.2.2.1.1 s.root (Pattern.covers_root hsv)
        obtain ⟨i, c, hsc, hcs⟩ := T.exists_first_child_of_properAnc
          (T.properAnc_iff.mpr ⟨Pattern.anc_root_of_covers hrt_cov, hrt_ne.symm⟩)
        have hrc : r.Covers T c := Pattern.covers_convex (Pattern.covers_root hrv)
          (Relation.ReflTransGen.single ⟨i, hsc⟩) hcs hrt_cov
        have hcd := hchild_dir c ⟨i, hsc⟩ hrc
        have hs_le : s.Subpat T (T.maxSubpatArb p c) := fun x hsx =>
          (T.maxSubpatArb_covers_iff
            (P.covers_of_mem_step1Anchors (hchild_anc c ⟨i, hsc⟩ hrc)) x).mpr
            ⟨T.anc_trans hcs (Pattern.anc_root_of_covers hsx), hr_sub_p x (hsr.2.2.1.1 x hsx)⟩
        have hs_eq : s = T.maxSubpatArb p c := by
          by_contra hne
          exact hsr.2.2.2 _ hcd.1 ⟨hs_le, hne⟩ hcd.2.2.1
        exact ⟨c, ⟨i, hsc⟩, hrc, hs_eq⟩
      · rintro ⟨c, hed, hrc, rfl⟩; exact hchild_dir c hed hrc
    have hbd_eq : P₁.boundary r = {v} := by
      ext x
      rw [P₁.mem_boundary, Finset.mem_singleton]
      constructor
      · rintro ⟨hrx, hno⟩
        by_contra hne
        obtain ⟨i, c, hsc, hcx⟩ := T.exists_first_child_of_properAnc
          (T.properAnc_iff.mpr ⟨Pattern.anc_root_of_covers hrx, Ne.symm hne⟩)
        have hrc : r.Covers T c := Pattern.covers_convex (Pattern.covers_root hrv)
          (Relation.ReflTransGen.single ⟨i, hsc⟩) hcx hrx
        have hcA := hchild_anc c ⟨i, hsc⟩ hrc
        exact hno (T.maxSubpatArb p c) (hchild_dir c ⟨i, hsc⟩ hrc)
          ((T.maxSubpatArb_covers_iff (P.covers_of_mem_step1Anchors hcA) x).mpr
            ⟨hcx, hr_sub_p x hrx⟩)
      · rintro rfl
        exact ⟨Pattern.covers_root hrv, fun s hsr => hno_cov_v s hsr⟩
    -- Now check whether any child `c ∈ V[r]` of `v` gives a context `maxSubpatArb p c`
    rcases hpat_cases r with ⟨vr, hrc_pat⟩ | ⟨vr, wr, hrc_pat⟩
    · have hvr_eq : vr = v := by change vr = r.root; rw [hrc_pat]; rfl
      subst vr
      left
      refine ⟨hbd_eq, fun s hsr => ?_⟩
      obtain ⟨c, hed, _, rfl⟩ := (hdir_iff s).mp hsr
      rcases hpat_cases p with ⟨rp, hp_c⟩ | ⟨rp, wp, hp_c⟩
      · rw [hp_c]; rfl
      · rw [hp_c]; simp only [KOrderedTree.maxSubpatArb]
        have hncw : ¬ T.Anc c wp := fun hcw => by
          have hsub' : (Pattern.subtree v).Subpat T (.context rp wp) := by
            rw [← hrc_pat, ← hp_c]; exact hr_sub_p
          exact (hsub' wp (T.anc_trans (Relation.ReflTransGen.single hed) hcw)).2 (T.anc_refl wp)
        simp [hncw, Pattern.isContext_subtree]
    · have hvr_eq : vr = v := by change vr = r.root; rw [hrc_pat]; rfl
      subst vr
      have hp_ctx : ∃ rp, p = .context rp wr := by
        rcases hpat_cases p with ⟨rp, hp_c⟩ | ⟨rp, wp, hp_c⟩
        · rw [hp_c, hrc_pat] at hr_eq; simp [KOrderedTree.maxSubpatArb] at hr_eq
        · rw [hp_c, hrc_pat] at hr_eq; simp only [KOrderedTree.maxSubpatArb] at hr_eq
          split_ifs at hr_eq
          injection hr_eq with _ hweq; exact ⟨rp, hweq ▸ hp_c⟩
      obtain ⟨rp, hp_eq_ctx⟩ := hp_ctx
      have hrv_pa : T.ProperAnc v wr := by rw [hrc_pat] at hrv; exact hrv
      obtain ⟨i₀, v', hsv', hv'w⟩ := T.exists_first_child_of_properAnc hrv_pa
      by_cases heqv' : v' = wr
      · -- `T.Edge v wr`, so all other children `c ≠ wr` have `¬ c ⪯ wr` → Type 1!
        left
        refine ⟨hbd_eq, fun s hsr => ?_⟩
        obtain ⟨c, ⟨j, hsc⟩, hrc, rfl⟩ := (hdir_iff s).mp hsr
        rw [hp_eq_ctx]; simp only [KOrderedTree.maxSubpatArb]
        have hncw : ¬ T.Anc c wr := fun hcw => by
          have hc_eq : c = wr := by
            have h1 := T.first_child_unique hsc hsv' hcw (heqv' ▸ T.anc_refl wr)
            exact h1.2.trans heqv'
          rw [hrc_pat] at hrc; exact hrc.2 (by rw [hc_eq]; exact T.anc_refl wr)
        simp [hncw, Pattern.isContext_subtree]
      · -- `v' ≺ wr`: `v' ∈ V[r]` gives `(v', wr) ⋖ r` and every other child gives `.subtree c`!
        right; right
        have hv'c : r.Covers T v' := by
          rw [hrc_pat]
          exact ⟨Relation.ReflTransGen.single ⟨i₀, hsv'⟩, fun h =>
            heqv' (T.anc_antisymm hv'w h)⟩
        have hm_v' : T.maxSubpatArb p v' = .context v' wr := by
          rw [hp_eq_ctx]; simp [KOrderedTree.maxSubpatArb, hv'w]
        refine ⟨v, wr, v', hrc_pat, hm_v' ▸ hchild_dir v' ⟨i₀, hsv'⟩ hv'c, ⟨i₀, hsv'⟩, hbd_eq,
          fun s hsr => ?_⟩
        obtain ⟨c, ⟨j, hsc⟩, _, rfl⟩ := (hdir_iff s).mp hsr
        by_cases hcv' : c = v'
        · left; rw [hcv', hm_v']
        · right
          refine ⟨c, ⟨j, hsc⟩, hcv', ?_⟩
          rw [hp_eq_ctx]; simp only [KOrderedTree.maxSubpatArb]
          have hncw : ¬ T.Anc c wr := fun hcw =>
            hcv' (T.first_child_unique hsc hsv' hcw hv'w).2
          simp [hncw]
  · -- Subcase B: `v = q.root` for some `q ⋖_P p`.
    by_cases hqr : q = r
    · exact False.elim (hqp.2.2.1.2 (hqr.trans (hp_eq (hqr ▸ hqp.1)).symm))
    · -- `q < r`! Since `q.root = v = r.root` and `q < r`, `q` must be a context `(v, h)` with
      -- `h ∈ V[r]`! Then `V[r] = V[q] ⊔ V[maxSubpatArb p h]` → Type 2!
      right; left
      have hqv := P.all_valid q hqp.1
      have hq_sub_r : q.Subpat T r := fun x hqx => by
        rw [hr_eq]
        exact (T.maxSubpatArb_covers_iff hvc x).mpr
          ⟨hqrt ▸ Pattern.anc_root_of_covers hqx, hqp.2.2.1.1 x hqx⟩
      have hq_ctx : ∃ h, q = .context v h := by
        cases hqc : q with
        | subtree rq =>
            subst hqc
            simp only [Pattern.root_subtree] at hqrt; subst hqrt
            exfalso
            exact hqr (Pattern.subpat_antisymm hqv hrv hq_sub_r
              (fun x hx => Pattern.anc_root_of_covers hx))
        | context rq h =>
            simp only [hqc, Pattern.root_context] at hqrt; exact ⟨h, hqrt ▸ rfl⟩
      obtain ⟨h, hq_eq⟩ := hq_ctx
      have hq_pa : T.ProperAnc v h := by rw [hq_eq] at hqv; exact hqv
      have hhc : r.Covers T h := by
        have hv_anc_h : T.Anc v h := (T.properAnc_iff.mp hq_pa).1
        have hph : p.Covers T h := by
          rcases hpat_cases p with ⟨rp, hp_c⟩ | ⟨rp, wp, hp_c⟩
          · rw [hp_c] at hvc ⊢; exact T.anc_trans hvc hv_anc_h
          · rw [hp_c] at hvc ⊢
            refine ⟨T.anc_trans hvc.1 hv_anc_h, fun hwph => ?_⟩
            have hq_ge : r.Subpat T q := fun x hrx => by
              have hpx := hr_sub_p x hrx
              rw [hp_c] at hpx
              rw [hq_eq]
              exact ⟨Pattern.anc_root_of_covers hrx, fun hhx => hpx.2 (T.anc_trans hwph hhx)⟩
            exact hqr (Pattern.subpat_antisymm hqv hrv hq_sub_r hq_ge)
        rw [hr_eq]; exact (T.maxSubpatArb_covers_iff hvc h).mpr ⟨hv_anc_h, hph⟩
      have hh_in_p : p.Covers T h := hr_sub_p h hhc
      have hhA : h ∈ P.step1Anchors p := by
        refine (P.mem_step1Anchors_iff_no_strict_cover hp hh_in_p).mpr
          fun ⟨s, hsP, hslt, hsh, hne⟩ => ?_
        obtain ⟨q₂, hq2p, hsq2⟩ := P.exists_directSubpat_of_strictSubpat hsP hp hslt
        have hq2h : q₂.Covers T h := hsq2 h hsh
        have hq2_ne : q₂ ≠ q := fun heq => by
          rw [heq, hq_eq] at hq2h; exact hq2h.2 (T.anc_refl h)
        have hq2_disj := P.directSubpat_disjoint hq2p hqp hq2_ne
        have hq2v := P.all_valid q₂ hq2p.1
        rcases T.anc_total_of_anc (Pattern.anc_root_of_covers hq2h)
            (T.properAnc_iff.mp hq_pa).1 with h1 | h2
        · exact hq2_disj v ⟨Pattern.covers_convex (Pattern.covers_root hq2v) h1
            (T.properAnc_iff.mp hq_pa).1 hq2h, hqrt ▸ Pattern.covers_root hqv⟩
        · rcases Relation.reflTransGen_iff_eq_or_transGen.mp (Pattern.anc_root_of_covers hq2h) with
            heq | hpa
          · have h1 := Pattern.anc_root_of_covers
              (hsq2 s.root (Pattern.covers_root (P.all_valid s hsP)))
            exact hne (T.anc_antisymm (Pattern.anc_root_of_covers hsh) (heq ▸ h1))
          · exact hq2_disj q₂.root ⟨Pattern.covers_root hq2v,
              hq_eq ▸ ⟨h2, fun hh2 => T.acyclic h (T.properAnc_of_anc_of_properAnc hh2 hpa)⟩⟩
      let r₂ := T.maxSubpatArb p h
      have hr2_mem : r₂ ∈ P₁.patterns :=
        P.mem_refineStep1_patterns.mpr (Or.inr ⟨p, hp, h, hhA, rfl⟩)
      have hr2v := T.maxSubpatArb_isValid hh_in_p
      have hr2_sub : r₂.Subpat T r := by
        rw [hr_eq]; exact T.maxSubpatArb_subpat_of_anc hvc hh_in_p (T.properAnc_iff.mp hq_pa).1
      have hpart : ∀ x, r.Covers T x ↔ q.Covers T x ∨ r₂.Covers T x := fun x => by
        constructor
        · intro hrx
          by_cases hhx : T.Anc h x
          · exact Or.inr ((T.maxSubpatArb_covers_iff hh_in_p x).mpr ⟨hhx, hr_sub_p x hrx⟩)
          · exact Or.inl (hq_eq ▸ ⟨Pattern.anc_root_of_covers hrx, hhx⟩)
        · rintro (h1 | h2)
          · exact hq_sub_r x h1
          · exact hr2_sub x h2
      have hdisj_qr2 : q.Disjoint T r₂ := fun x ⟨h1, h2⟩ => by
        rw [hq_eq] at h1
        exact h1.2 ((T.maxSubpatArb_covers_iff hh_in_p x).mp h2).1
      have hr2_cov_h : r₂.Covers T h := by
        convert Pattern.covers_root hr2v using 1; exact (T.maxSubpatArb_root p h).symm
      have hq_ne_r2 : q ≠ r₂ := fun hqr2 => hdisj_qr2 h ⟨hqr2 ▸ hr2_cov_h, hr2_cov_h⟩
      have hdir_two : ∀ s ∈ P₁.patterns, s.StrictSubpat T r → s.Subpat T q ∨ s.Subpat T r₂ := by
        intro s hsP hslt
        have hsv := P₁.all_valid s hsP
        rcases P₁.well_nested s hsP q (P.mem_refineStep1_patterns.mpr (Or.inl hqp.1)) with
          hd | hle | hge
        · right
          intro x hsx
          exact ((hpart x).mp (hslt.1 x hsx)).resolve_left fun hqx => hd x ⟨hsx, hqx⟩
        · exact Or.inl hle
        · rcases P₁.well_nested s hsP r₂ hr2_mem with hd2 | hle2 | hge2
          · left
            intro x hsx
            exact ((hpart x).mp (hslt.1 x hsx)).resolve_right fun h2x => hd2 x ⟨hsx, h2x⟩
          · exact Or.inr hle2
          · exfalso
            exact hslt.2 (Pattern.subpat_antisymm hsv hrv hslt.1 fun x hrx =>
              ((hpart x).mp hrx).elim (hge x) (hge2 x))
      have hq_dir : P₁.DirectSubpat q r :=
        ⟨P.mem_refineStep1_patterns.mpr (Or.inl hqp.1), hr, ⟨hq_sub_r, hqr⟩,
          fun s hsP hqs hsr => by
            rcases hdir_two s hsP hsr with hsq | hsr2
            · exact hqs.2 (Pattern.subpat_antisymm hqv (P₁.all_valid s hsP) hqs.1 hsq)
            · exact Pattern.not_disjoint_of_subpat hqv hqs.1
                (fun x ⟨hqx, hsx⟩ => hdisj_qr2 x ⟨hqx, hsr2 x hsx⟩)⟩
      have hr2_ne_r : r₂ ≠ r := fun hr2r =>
        hdisj_qr2 v ⟨hqrt ▸ Pattern.covers_root hqv, hr2r ▸ Pattern.covers_root hrv⟩
      have hr2_dir : P₁.DirectSubpat r₂ r :=
        ⟨hr2_mem, hr, ⟨hr2_sub, hr2_ne_r⟩, fun s hsP hr2s hsr => by
          rcases hdir_two s hsP hsr with hsq | hsr2
          · exact Pattern.not_disjoint_of_subpat hr2v hr2s.1
              (fun x ⟨h2x, hsx⟩ => hdisj_qr2 x ⟨hsq x hsx, h2x⟩)
          · exact hr2s.2 (Pattern.subpat_antisymm hr2v (P₁.all_valid s hsP) hr2s.1 hsr2)⟩
      refine ⟨q, r₂, hq_ne_r2, ?_, ?_⟩
      · ext s
        rw [P₁.mem_directSubpats, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hsr
          rcases hdir_two s hsr.1 hsr.2.2.1 with hsq | hsr2
          · left; by_contra hne; exact hsr.2.2.2 q hq_dir.1 ⟨hsq, hne⟩ hq_dir.2.2.1
          · right; by_contra hne; exact hsr.2.2.2 r₂ hr2_dir.1 ⟨hsr2, hne⟩ hr2_dir.2.2.1
        · rintro (rfl | rfl)
          · exact hq_dir
          · exact hr2_dir
      · ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hbd_x
        obtain ⟨hrx, hno⟩ := P₁.mem_boundary.mp hbd_x
        rcases (hpart x).mp hrx with h1 | h2
        · exact hno q hq_dir h1
        · exact hno r₂ hr2_dir h2


end HierarchicalDef

end Papers.arxiv_1704_08705
