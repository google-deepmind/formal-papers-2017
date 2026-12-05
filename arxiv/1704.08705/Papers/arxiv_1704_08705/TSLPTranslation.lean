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

public import Papers.arxiv_1704_08705.TSLPTree
public import Papers.arxiv_1704_08705.MinDag
import Mathlib.Tactic.Linarith

/-!
# Compaction and Exact Evaluation of Normal-Form TSLPs (Section 5)

Completes the combinatorial translation of Section 5 (`Theorem 5.2`, `thm:main-tslp`) of
`arXiv:1704.08705`:

* Bisimulation from `HierarchicalDef.PatternIso` to `tslpTree.SubtreeIso`
  (`tslpTree_subtreeIso_of_patternIso`), giving `tslpTree.minDagSize ≤ P.inequivCount`.
* Wrapping `tslpTree.minDag` into `NormalFormTSLP σ` (`tslpOfNormalForm`) with
  `tslpOfNormalForm_toECOrderedStruct`, `tslpOfNormalForm_size_le`, `tslpOfNormalForm_depth_le`,
  and exact algebraic evaluation `tslpOfNormalForm_evalTerm : evalTerm = T.subtermAt hT T.root`.
-/

public section

namespace Papers.arxiv_1704_08705

section TSLPCompaction

variable {σ : RankedAlphabet} {n : ℕ} {T : KOrderedTree σ.maxRank σ.Sym n}

namespace HierarchicalDef

/-! ### Bisimulation from `PatternIso` to `tslpTree.SubtreeIso` and `minDagSize ≤ inequivCount` -/

/-- A pattern isomorphism maps `p₁.root` to `p₂.root`. -/
private theorem patternIso_map_root {p₁ p₂ : Pattern n}
    (hp1 : p₁.IsValid T) (hp2 : p₂.IsValid T)
    (e : {x // p₁.Covers T x} ≃ {x // p₂.Covers T x})
    (hsucc : ∀ x y i, T.succ x.1 i = some y.1 ↔ T.succ (e x).1 i = some (e y).1) :
    (e ⟨p₁.root, Pattern.covers_root hp1⟩).1 = p₂.root := by
  by_contra hne
  have hcov : p₂.Covers T (e ⟨p₁.root, Pattern.covers_root hp1⟩).1 := (e _).2
  have hpa : T.ProperAnc p₂.root (e ⟨p₁.root, Pattern.covers_root hp1⟩).1 :=
    T.properAnc_iff.mpr ⟨Pattern.anc_root_of_covers hcov, Ne.symm hne⟩
  have hne_rt : (e ⟨p₁.root, Pattern.covers_root hp1⟩).1 ≠ T.root := by
    intro h; rw [h] at hpa
    exact T.acyclic T.root (T.properAnc_of_anc_of_properAnc (T.root_anc _) hpa)
  obtain ⟨u, ⟨i, hui⟩, _⟩ := T.unique_parent _ hne_rt
  have hu_cov : p₂.Covers T u := by
    have hanc : T.Anc p₂.root u := T.anc_parent_of_properAnc hpa ⟨i, hui⟩
    cases p₂ with
    | subtree v₂ => exact hanc
    | context v₂ w₂ =>
        refine ⟨hanc, fun hwu => hcov.2 (T.anc_trans hwu (Relation.ReflTransGen.single ⟨i, hui⟩))⟩
  have h1 := (hsucc (e.symm ⟨u, hu_cov⟩) ⟨p₁.root, Pattern.covers_root hp1⟩ i).mpr (by
    simpa only [Equiv.apply_symm_apply] using hui)
  have hanc_rt : T.Anc p₁.root (e.symm ⟨u, hu_cov⟩).1 := Pattern.anc_root_of_covers (e.symm _).2
  exact T.acyclic p₁.root (Relation.TransGen.tail' hanc_rt ⟨i, h1⟩)

/-- A pattern isomorphism transfers `Anc` inside `V[p₁]`. -/
private theorem patternIso_map_anc {p₁ p₂ : Pattern n}
    (e : {x // p₁.Covers T x} ≃ {x // p₂.Covers T x})
    (hsucc : ∀ x y i, T.succ x.1 i = some y.1 ↔ T.succ (e x).1 i = some (e y).1)
    (x y : {u // p₁.Covers T u}) :
    T.Anc x.1 y.1 ↔ T.Anc (e x).1 (e y).1 := by
  have hconv : ∀ (p : Pattern n) {a b z : Fin n},
      p.Covers T a → p.Covers T b → T.Anc a z → T.Anc z b → p.Covers T z := by
    intro p a b z ha hb haz hzb
    cases p with
    | subtree v => exact T.anc_trans ha haz
    | context v w => exact ⟨T.anc_trans ha.1 haz, fun hwz => hb.2 (T.anc_trans hwz hzb)⟩
  have hfwd : ∀ {p q : Pattern n} (f : {u // p.Covers T u} ≃ {u // q.Covers T u})
      (_ : ∀ a b i, T.succ a.1 i = some b.1 ↔ T.succ (f a).1 i = some (f b).1)
      (a b : {u // p.Covers T u}), T.Anc a.1 b.1 → T.Anc (f a).1 (f b).1 := by
    intro p q f hf a b hab
    have hwf := T.toKOrderedGraph.isAcyclic_iff_wf.mp T.acyclic
    induction ha' : a.1 using hwf.induction generalizing a with
    | h u ih =>
        rw [ha'] at hab
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hab with heq | hpa
        · have hab' : a = b := Subtype.ext (ha'.trans heq.symm)
          rw [hab']; exact T.anc_refl _
        · obtain ⟨i, c, huc, hcb⟩ := T.exists_first_child_of_properAnc hpa
          have hc_cov : p.Covers T c :=
            hconv p a.2 b.2 (ha'.symm ▸ Relation.ReflTransGen.single ⟨i, huc⟩) hcb
          have hedge : T.succ (f a).1 i = some (f ⟨c, hc_cov⟩).1 :=
            (hf a ⟨c, hc_cov⟩ i).mp (ha'.symm ▸ huc)
          exact T.anc_trans (Relation.ReflTransGen.single ⟨i, hedge⟩)
            (ih c ⟨i, huc⟩ ⟨c, hc_cov⟩ hcb rfl)
  exact ⟨hfwd e hsucc x y, fun h => by
    have h' := hfwd e.symm (fun a b i => by
      simpa only [Equiv.apply_symm_apply] using (hsucc (e.symm a) (e.symm b) i).symm) (e x) (e y) h
    simpa only [Equiv.symm_apply_apply] using h'⟩

/-- Restricting a `PatternIso` to matching subpatterns preserves `PatternIso`. -/
private theorem patternIso_restrict {P : HierarchicalDef T} {p₁ p₂ q₁ q₂ : Pattern n}
    (e : {x // p₁.Covers T x} ≃ {x // p₂.Covers T x})
    (hsucc : ∀ x y i, T.succ x.1 i = some y.1 ↔ T.succ (e x).1 i = some (e y).1)
    (hlab : ∀ x a, T.label x.1 a ↔ T.label (e x).1 a)
    (hsub : ∀ x, (Pattern.subtree x.1 ∈ P.patterns ∧ (Pattern.subtree x.1).Subpat T p₁) ↔
      (Pattern.subtree (e x).1 ∈ P.patterns ∧ (Pattern.subtree (e x).1).Subpat T p₂))
    (hctx : ∀ x y, (Pattern.context x.1 y.1 ∈ P.patterns ∧ (Pattern.context x.1 y.1).Subpat T p₁) ↔
      (Pattern.context (e x).1 (e y).1 ∈ P.patterns ∧
        (Pattern.context (e x).1 (e y).1).Subpat T p₂))
    (hq1 : q₁.Subpat T p₁) (hq2 : q₂.Subpat T p₂)
    (hcov : ∀ x : {u // p₁.Covers T u}, q₁.Covers T x.1 ↔ q₂.Covers T (e x).1)
    (hisC : q₁.isContext = q₂.isContext)
    (hqhole : ∀ x : {u // q₁.Covers T u}, ∀ i,
      q₁.HoleEdge T x.1 i ↔ q₂.HoleEdge T (e ⟨x.1, hq1 x.1 x.2⟩).1 i)
    (hqctxh : ∀ x : {u // q₁.Covers T u},
      (∃ w₁, q₁ = Pattern.context q₁.root w₁ ∧
        Pattern.context x.1 w₁ ∈ P.patterns ∧ (Pattern.context x.1 w₁).Subpat T q₁) ↔
      (∃ w₂, q₂ = Pattern.context q₂.root w₂ ∧
        Pattern.context (e ⟨x.1, hq1 x.1 x.2⟩).1 w₂ ∈ P.patterns ∧
        (Pattern.context (e ⟨x.1, hq1 x.1 x.2⟩).1 w₂).Subpat T q₂)) :
    P.PatternIso q₁ q₂ := by
  let e' : {u // q₁.Covers T u} ≃ {u // q₂.Covers T u} :=
    { toFun := fun x => ⟨(e ⟨x.1, hq1 x.1 x.2⟩).1, (hcov ⟨x.1, hq1 x.1 x.2⟩).mp x.2⟩
      invFun := fun y => ⟨(e.symm ⟨y.1, hq2 y.1 y.2⟩).1,
        (hcov (e.symm ⟨y.1, hq2 y.1 y.2⟩)).mpr (by simpa only [Equiv.apply_symm_apply] using y.2)⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp) }
  refine ⟨e', hisC,
    fun x y i => hsucc ⟨x.1, hq1 x.1 x.2⟩ ⟨y.1, hq1 y.1 y.2⟩ i,
    fun x a => hlab ⟨x.1, hq1 x.1 x.2⟩ a,
    fun x i => hqhole x i,
    fun x => ?_, fun x y => ?_, fun x => hqctxh x⟩
  · constructor
    · rintro ⟨hm, hs⟩
      have h2 := (hsub ⟨x.1, hq1 x.1 x.2⟩).mp ⟨hm, Pattern.subpat_trans hs hq1⟩
      refine ⟨h2.1, fun z hz => ?_⟩
      have hz2 : p₂.Covers T z := h2.2 z hz
      have hza : T.Anc (e ⟨x.1, hq1 x.1 x.2⟩).1 z := hz
      have h1 : (Pattern.subtree x.1).Covers T (e.symm ⟨z, hz2⟩).1 :=
        (patternIso_map_anc e hsucc ⟨x.1, hq1 x.1 x.2⟩ (e.symm ⟨z, hz2⟩)).mpr
          (by simpa only [Equiv.apply_symm_apply] using hza)
      have := (hcov (e.symm ⟨z, hz2⟩)).mp (hs _ h1)
      simpa only [Equiv.apply_symm_apply] using this
    · rintro ⟨hm, hs⟩
      have h1 := (hsub ⟨x.1, hq1 x.1 x.2⟩).mpr ⟨hm, Pattern.subpat_trans hs hq2⟩
      refine ⟨h1.1, fun z hz => ?_⟩
      have hz1 : p₁.Covers T z := h1.2 z hz
      have h2 : (Pattern.subtree (e' x).1).Covers T (e ⟨z, hz1⟩).1 :=
        (patternIso_map_anc e hsucc ⟨x.1, hq1 x.1 x.2⟩ ⟨z, hz1⟩).mp hz
      exact (hcov ⟨z, hz1⟩).mpr (hs _ h2)
  · constructor
    · rintro ⟨hm, hs⟩
      have h2 := (hctx ⟨x.1, hq1 x.1 x.2⟩ ⟨y.1, hq1 y.1 y.2⟩).mp ⟨hm, Pattern.subpat_trans hs hq1⟩
      refine ⟨h2.1, fun z hz => ?_⟩
      have hz2 : p₂.Covers T z := h2.2 z hz
      have hz_a : T.Anc (e ⟨x.1, hq1 x.1 x.2⟩).1 z := hz.1
      have hz_b : ¬ T.Anc (e ⟨y.1, hq1 y.1 y.2⟩).1 z := hz.2
      have h1 : (Pattern.context x.1 y.1).Covers T (e.symm ⟨z, hz2⟩).1 :=
        ⟨(patternIso_map_anc e hsucc ⟨x.1, hq1 x.1 x.2⟩ (e.symm ⟨z, hz2⟩)).mpr
            (by simpa only [Equiv.apply_symm_apply] using hz_a),
          fun h => hz_b (by
            have := (patternIso_map_anc e hsucc ⟨y.1, hq1 y.1 y.2⟩ (e.symm ⟨z, hz2⟩)).mp h
            simpa only [Equiv.apply_symm_apply] using this)⟩
      have := (hcov (e.symm ⟨z, hz2⟩)).mp (hs _ h1)
      simpa only [Equiv.apply_symm_apply] using this
    · rintro ⟨hm, hs⟩
      have h1 := (hctx ⟨x.1, hq1 x.1 x.2⟩ ⟨y.1, hq1 y.1 y.2⟩).mpr ⟨hm, Pattern.subpat_trans hs hq2⟩
      refine ⟨h1.1, fun z hz => ?_⟩
      have hz1 : p₁.Covers T z := h1.2 z hz
      have h2 : (Pattern.context (e' x).1 (e' y).1).Covers T (e ⟨z, hz1⟩).1 :=
        ⟨(patternIso_map_anc e hsucc ⟨x.1, hq1 x.1 x.2⟩ ⟨z, hz1⟩).mp hz.1,
          fun h => hz.2 ((patternIso_map_anc e hsucc ⟨y.1, hq1 y.1 y.2⟩ ⟨z, hz1⟩).mpr h)⟩
      exact (hcov ⟨z, hz1⟩).mpr (hs _ h2)

/-- One-step bisimulation: equivalent patterns in a normal-form hierarchical definition have the
exact same `tslpOpOf` label and matching `PatternIso` children at every edge index `i`. -/
private theorem patternIso_tslpStep (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) {p₁ p₂ : Pattern n} (hp1 : p₁ ∈ P.patterns) (hp2 : p₂ ∈ P.patterns)
    (hiso : P.PatternIso p₁ p₂) :
    P.tslpOpOf hT hNF p₁ hp1 = P.tslpOpOf hT hNF p₂ hp2 ∧
    ∀ i : Fin (max 1 (tslpSignature σ).maxRank),
      ((P.tslpChildPat hT hNF p₁ hp1 i).isSome ↔ (P.tslpChildPat hT hNF p₂ hp2 i).isSome) ∧
      ∀ q₁ q₂, P.tslpChildPat hT hNF p₁ hp1 i = some q₁ →
        P.tslpChildPat hT hNF p₂ hp2 i = some q₂ → P.PatternIso q₁ q₂ := by
  obtain ⟨e, hisC, hsucc, hlab, hhole, hsub, hctx, hctxh⟩ := hiso
  have hv1 := P.all_valid p₁ hp1
  have hv2 := P.all_valid p₂ hp2
  have hrt := patternIso_map_root hv1 hv2 e hsucc
  have hanc := patternIso_map_anc e hsucc
  have hroot_in_bd_iff : p₁.root ∈ P.boundary p₁ ↔ p₂.root ∈ P.boundary p₂ := by
    have hcov_root : ∀ {p : Pattern n}, p ∈ P.patterns →
        (p.root ∈ P.boundary p ↔
          ¬ ∃ q ∈ P.patterns, q.StrictSubpat T p ∧ q.Covers T p.root) := by
      intro p hp
      rw [P.mem_boundary]
      constructor
      · rintro ⟨_, hno⟩ ⟨q, hqP, hqlt, hqrt⟩
        obtain ⟨r, hrp, hqr⟩ := P.exists_directSubpat_of_strictSubpat hqP hp hqlt
        exact hno r hrp (hqr _ hqrt)
      · intro hno
        exact ⟨Pattern.covers_root (P.all_valid p hp),
          fun q hqp hqrt => hno ⟨q, hqp.1, hqp.2.2.1, hqrt⟩⟩
    rw [hcov_root hp1, hcov_root hp2]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨q, hqP, hqlt, hqrt⟩
      cases q with
      | subtree x =>
          have hx : x = p₁.root := T.anc_antisymm hqrt
            (Pattern.anc_root_of_covers (hqlt.1 x (T.anc_refl x)))
          subst hx
          cases hp1c : p₁ with
          | subtree _ => rw [hp1c] at hqlt; exact absurd rfl hqlt.2
          | context v₁ w₁ =>
              rw [hp1c] at hqlt hv1
              exact False.elim
                ((hqlt.1 w₁ (Relation.TransGen.to_reflTransGen hv1)).2 (T.anc_refl w₁))
      | context x y =>
          have hx : x = p₁.root := T.anc_antisymm hqrt.1
            (Pattern.anc_root_of_covers (hqlt.1 x (Pattern.covers_root (P.all_valid _ hqP))))
          subst hx
          by_cases hy : p₁.Covers T y
          · have h2 := (hctx ⟨p₁.root, Pattern.covers_root hv1⟩ ⟨y, hy⟩).mp ⟨hqP, hqlt.1⟩
            refine ⟨.context p₂.root (e ⟨y, hy⟩).1, hrt ▸ h2.1, ⟨hrt ▸ h2.2, ?_⟩,
              Pattern.covers_root (P.all_valid _ (hrt ▸ h2.1))⟩
            intro heq
            have hgen : ∀ (a b : Pattern n) (z : Fin n), a = b → b.Covers T z → a.Covers T z := by
              rintro _ _ _ rfl h; exact h
            exact (hgen _ _ _ heq (e ⟨y, hy⟩).2).2 (T.anc_refl _)
          · cases hp1c : p₁ with
            | subtree v₁ =>
                rw [hp1c] at hy hqP
                exact absurd (Relation.TransGen.to_reflTransGen (P.all_valid _ hqP)) hy
            | context v₁ w₁ =>
                rw [hp1c] at hv1 hy hqP hqlt
                have hvy : T.Anc v₁ y := Relation.TransGen.to_reflTransGen (P.all_valid _ hqP)
                have hwy : T.Anc w₁ y := by by_contra hn; exact hy ⟨hvy, hn⟩
                have hyw : T.Anc y w₁ := by
                  by_contra hn
                  have : (Pattern.context v₁ y).Covers T w₁ :=
                    ⟨Relation.TransGen.to_reflTransGen hv1, hn⟩
                  exact (hqlt.1 w₁ this).2 (T.anc_refl w₁)
                have : y = w₁ := T.anc_antisymm hyw hwy
                exact absurd (by rw [this]; rfl) hqlt.2
    · rintro ⟨q, hqP, hqlt, hqrt⟩
      cases q with
      | subtree x =>
          have hx : x = p₂.root := T.anc_antisymm hqrt
            (Pattern.anc_root_of_covers (hqlt.1 x (T.anc_refl x)))
          subst hx
          cases hp2c : p₂ with
          | subtree _ => rw [hp2c] at hqlt; exact absurd rfl hqlt.2
          | context v₂ w₂ =>
              rw [hp2c] at hqlt hv2
              exact False.elim
                ((hqlt.1 w₂ (Relation.TransGen.to_reflTransGen hv2)).2 (T.anc_refl w₂))
      | context x y =>
          have hx : x = p₂.root := T.anc_antisymm hqrt.1
            (Pattern.anc_root_of_covers (hqlt.1 x (Pattern.covers_root (P.all_valid _ hqP))))
          subst hx
          by_cases hy : p₂.Covers T y
          · have h1 := (hctx ⟨p₁.root, Pattern.covers_root hv1⟩ (e.symm ⟨y, hy⟩)).mpr (by
              simpa only [hrt, Equiv.apply_symm_apply] using And.intro hqP hqlt.1)
            refine ⟨.context p₁.root (e.symm ⟨y, hy⟩).1, h1.1, ⟨h1.2, ?_⟩,
              Pattern.covers_root (P.all_valid _ h1.1)⟩
            intro heq
            have hgen : ∀ (a b : Pattern n) (z : Fin n), a = b → b.Covers T z → a.Covers T z := by
              rintro _ _ _ rfl h; exact h
            exact (hgen _ _ _ heq (e.symm ⟨y, hy⟩).2).2 (T.anc_refl _)
          · cases hp2c : p₂ with
            | subtree v₂ =>
                rw [hp2c] at hy hqP
                exact absurd (Relation.TransGen.to_reflTransGen (P.all_valid _ hqP)) hy
            | context v₂ w₂ =>
                rw [hp2c] at hv2 hy hqP hqlt
                have hvy : T.Anc v₂ y := Relation.TransGen.to_reflTransGen (P.all_valid _ hqP)
                have hwy : T.Anc w₂ y := by by_contra hn; exact hy ⟨hvy, hn⟩
                have hyw : T.Anc y w₂ := by
                  by_contra hn
                  have : (Pattern.context v₂ y).Covers T w₂ :=
                    ⟨Relation.TransGen.to_reflTransGen hv2, hn⟩
                  exact (hqlt.1 w₂ this).2 (T.anc_refl w₂)
                have : y = w₂ := T.anc_antisymm hyw hwy
                exact absurd (by rw [this]; rfl) hqlt.2
  have hsub_iso : ∀ (c₁ : {u // p₁.Covers T u}) (c₂ : {u // p₂.Covers T u}),
      e c₁ = c₂ → (Pattern.subtree c₁.1).Subpat T p₁ → (Pattern.subtree c₂.1).Subpat T p₂ →
      P.PatternIso (.subtree c₁.1) (.subtree c₂.1) := fun c₁ c₂ he hc1 hc2 =>
    patternIso_restrict e hsucc hlab hsub hctx hc1 hc2
      (fun x => by rw [← he]; exact hanc c₁ x) rfl
      (fun _ _ => by simp [Pattern.holeEdge_subtree])
      (fun _ => by simp)
  rcases P.normalForm_cases hNF hp1 with ⟨v₁, rfl, hbd1, _⟩ | ⟨v₁, w₁, i₁, rfl, hbd1, hsw1, _⟩ |
      ⟨v₁, u₁, rfl, hbd1, hd1a, hd1b, hdir1⟩ | ⟨v₁, u₁, w₁, rfl, hbd1, hd1a, hd1b, hdir1⟩ <;>
  rcases P.normalForm_cases hNF hp2 with ⟨v₂, rfl, hbd2, _⟩ | ⟨v₂, w₂, i₂, rfl, hbd2, hsw2, _⟩ |
      ⟨v₂, u₂, rfl, hbd2, hd2a, hd2b, hdir2⟩ | ⟨v₂, u₂, w₂, rfl, hbd2, hd2a, hd2b, hdir2⟩ <;>
  ((try simp only [Pattern.root_subtree] at hrt); try simp only [Pattern.root_context] at hrt)
  · -- Case (1, 1): both Type 1 subtrees
    have hlab_eq : T.rankedOp hT v₁ = T.rankedOp hT v₂ := by
      refine (T.rankedOp_eq_of_label hT ?_).symm
      rw [← hrt]
      exact (hlab ⟨v₁, Pattern.covers_root hv1⟩ _).mp (T.rankedOp_label hT v₁)
    have hop : P.tslpOpOf hT hNF (.subtree v₁) hp1 = P.tslpOpOf hT hNF (.subtree v₂) hp2 := by
      rw [P.tslpOpOf_type1_sub hT hNF hp1 hbd1, P.tslpOpOf_type1_sub hT hNF hp2 hbd2, hlab_eq]
    refine ⟨hop, fun i => ⟨by rw [P.tslpChildPat_isSome_iff, P.tslpChildPat_isSome_iff, hop],
      fun q₁ q₂ hq1 hq2 => ?_⟩⟩
    rw [P.tslpChildPat_type1_sub hT hNF hp1 hbd1] at hq1
    rw [P.tslpChildPat_type1_sub hT hNF hp2 hbd2] at hq2
    split_ifs at hq1 hq2 with h1 h2
    injection hq1 with hq1; injection hq2 with hq2; subst hq1; subst hq2
    have hc1_cov : (Pattern.subtree v₁).Covers T (T.rankedChild hT v₁ ⟨i.val, h1⟩) :=
      Relation.ReflTransGen.single ⟨_, T.rankedChild_spec hT v₁ ⟨i.val, h1⟩⟩
    have hc2_cov : (Pattern.subtree v₂).Covers T (T.rankedChild hT v₂ ⟨i.val, h2⟩) :=
      Relation.ReflTransGen.single ⟨_, T.rankedChild_spec hT v₂ ⟨i.val, h2⟩⟩
    have he_c : e ⟨T.rankedChild hT v₁ ⟨i.val, h1⟩, hc1_cov⟩ =
        ⟨T.rankedChild hT v₂ ⟨i.val, h2⟩, hc2_cov⟩ := by
      apply Subtype.ext
      have hs1 := (hsucc ⟨v₁, Pattern.covers_root hv1⟩ ⟨T.rankedChild hT v₁ ⟨i.val, h1⟩, hc1_cov⟩
        ⟨i.val, lt_of_lt_of_le h1 (σ.rank_le_maxRank _)⟩).mp (T.rankedChild_spec hT v₁ ⟨i.val, h1⟩)
      rw [hrt] at hs1
      exact Option.some.inj (hs1.symm.trans (T.rankedChild_spec hT v₂ ⟨i.val, h2⟩))
    exact hsub_iso ⟨_, hc1_cov⟩ ⟨_, hc2_cov⟩ he_c
      (fun x hx => T.anc_trans hc1_cov hx) (fun x hx => T.anc_trans hc2_cov hx)
  · simp [Pattern.isContext_subtree, Pattern.isContext_context] at hisC
  · exfalso
    have h1 : v₁ ∈ P.boundary (.subtree v₁) := by rw [hbd1]; simp
    have h2 := hroot_in_bd_iff.mp h1; rw [hbd2] at h2; exact Finset.notMem_empty _ h2
  · simp [Pattern.isContext_subtree, Pattern.isContext_context] at hisC
  · simp [Pattern.isContext_subtree, Pattern.isContext_context] at hisC
  · -- Case (2, 2): both Type 1 contexts
    have hlab_eq : T.rankedOp hT v₁ = T.rankedOp hT v₂ := by
      refine (T.rankedOp_eq_of_label hT ?_).symm
      rw [← hrt]
      exact (hlab ⟨v₁, Pattern.covers_root hv1⟩ _).mp (T.rankedOp_label hT v₁)
    have hi_eq : i₁ = i₂ := by
      have hh2 : (Pattern.context v₂ w₂).HoleEdge T v₂ i₁ := by
        rw [← hrt]; exact (hhole ⟨v₁, Pattern.covers_root hv1⟩ i₁).mp hsw1
      exact T.edge_disjoint v₂ i₁ i₂ w₂ hh2 hsw2
    subst hi_eq
    have hilt1 : i₁.val < σ.rank (T.rankedOp hT v₁) :=
      (hT.2 v₁ _ (T.rankedOp_label hT v₁) i₁).mp (Option.isSome_iff_exists.mpr ⟨w₁, hsw1⟩)
    have hilt2 : i₁.val < σ.rank (T.rankedOp hT v₂) :=
      (hT.2 v₂ _ (T.rankedOp_label hT v₂) i₁).mp (Option.isSome_iff_exists.mpr ⟨w₂, hsw2⟩)
    have hop : P.tslpOpOf hT hNF (.context v₁ w₁) hp1 = P.tslpOpOf hT hNF (.context v₂ w₂) hp2 := by
      rw [P.tslpOpOf_type1_ctx hT hNF hp1 hbd1 (idx := ⟨i₁.val, hilt1⟩) hsw1,
        P.tslpOpOf_type1_ctx hT hNF hp2 hbd2 (idx := ⟨i₁.val, hilt2⟩) hsw2]
      have hgen : ∀ (f₁ f₂ : σ.Sym) (hf : f₁ = f₂) (a : Fin (σ.rank f₁)) (b : Fin (σ.rank f₂)),
          a.val = b.val → TslpOp.ctxOp f₁ a = TslpOp.ctxOp f₂ b := by
        rintro f _ rfl a b h; congr 1; exact Fin.ext h
      exact hgen _ _ hlab_eq _ _ rfl
    refine ⟨hop, fun i => ⟨by rw [P.tslpChildPat_isSome_iff, P.tslpChildPat_isSome_iff, hop],
      fun q₁ q₂ hq1 hq2 => ?_⟩⟩
    rw [P.tslpChildPat_type1_ctx hT hNF hp1 hbd1 (idx := ⟨i₁.val, hilt1⟩) hsw1] at hq1
    rw [P.tslpChildPat_type1_ctx hT hNF hp2 hbd2 (idx := ⟨i₁.val, hilt2⟩) hsw2] at hq2
    split_ifs at hq1 hq2 with h1 h2
    injection hq1 with hq1; injection hq2 with hq2; subst hq1; subst hq2
    let j₁ := skipIdx ⟨i₁.val, hilt1⟩ ⟨i.val, h1⟩
    let j₂ := skipIdx ⟨i₁.val, hilt2⟩ ⟨i.val, h2⟩
    have hjval : j₁.val = j₂.val := by
      by_cases hi : i.val < i₁.val
      · dsimp only [j₁, j₂]
        rw [HierarchicalDef.skipIdx_val_of_lt _ _ hi, HierarchicalDef.skipIdx_val_of_lt _ _ hi]
      · dsimp only [j₁, j₂]
        rw [HierarchicalDef.skipIdx_val_of_ge _ _ hi, HierarchicalDef.skipIdx_val_of_ge _ _ hi]
    have hdir1 := (P.tslpChildPat_directSubpat_iff hT hNF hp1
        (.subtree (T.rankedChild hT v₁ j₁))).mp ⟨i, by
      rw [P.tslpChildPat_type1_ctx hT hNF hp1 hbd1 (idx := ⟨i₁.val, hilt1⟩) hsw1]; simp [h1, j₁]⟩
    have hdir2 := (P.tslpChildPat_directSubpat_iff hT hNF hp2
        (.subtree (T.rankedChild hT v₂ j₂))).mp ⟨i, by
      rw [P.tslpChildPat_type1_ctx hT hNF hp2 hbd2 (idx := ⟨i₁.val, hilt2⟩) hsw2]; simp [h2, j₂]⟩
    have hc1_cov : (Pattern.context v₁ w₁).Covers T (T.rankedChild hT v₁ j₁) :=
      hdir1.2.2.1.1 _ (T.anc_refl _)
    have hc2_cov : (Pattern.context v₂ w₂).Covers T (T.rankedChild hT v₂ j₂) :=
      hdir2.2.2.1.1 _ (T.anc_refl _)
    have he_c : e ⟨T.rankedChild hT v₁ j₁, hc1_cov⟩ = ⟨T.rankedChild hT v₂ j₂, hc2_cov⟩ := by
      apply Subtype.ext
      have hs1 := (hsucc ⟨v₁, Pattern.covers_root hv1⟩ ⟨T.rankedChild hT v₁ j₁, hc1_cov⟩
        ⟨j₁.val, lt_of_lt_of_le j₁.isLt (σ.rank_le_maxRank _)⟩).mp (T.rankedChild_spec hT v₁ j₁)
      rw [hrt] at hs1
      have hs2 := T.rankedChild_spec hT v₂ j₂
      have hjfin : (⟨j₁.val, lt_of_lt_of_le j₁.isLt (σ.rank_le_maxRank _)⟩ : Fin σ.maxRank) =
          ⟨j₂.val, lt_of_lt_of_le j₂.isLt (σ.rank_le_maxRank _)⟩ := Fin.ext hjval
      rw [hjfin] at hs1
      exact Option.some.inj (hs1.symm.trans hs2)
    exact hsub_iso ⟨_, hc1_cov⟩ ⟨_, hc2_cov⟩ he_c hdir1.2.2.1.1 hdir2.2.2.1.1
  · simp [Pattern.isContext_subtree, Pattern.isContext_context] at hisC
  · exfalso
    have h1 : v₁ ∈ P.boundary (.context v₁ w₁) := by rw [hbd1]; simp
    have h2 := hroot_in_bd_iff.mp h1; rw [hbd2] at h2; exact Finset.notMem_empty _ h2
  · exfalso
    have h2 : v₂ ∈ P.boundary (.subtree v₂) := by rw [hbd2]; simp
    have h1 := hroot_in_bd_iff.mpr h2; rw [hbd1] at h1; exact Finset.notMem_empty _ h1
  · simp [Pattern.isContext_subtree, Pattern.isContext_context] at hisC
  · -- Case (3, 3): both Type 2 subtrees
    have hop : P.tslpOpOf hT hNF (.subtree v₁) hp1 = P.tslpOpOf hT hNF (.subtree v₂) hp2 := by
      rw [P.tslpOpOf_type2_sub hT hNF hp1 hbd1, P.tslpOpOf_type2_sub hT hNF hp2 hbd2]
    have hu1_cov : (Pattern.subtree v₁).Covers T u₁ := hd1b.2.2.1.1 u₁ (T.anc_refl u₁)
    have hu2_cov : (Pattern.subtree v₂).Covers T u₂ := hd2b.2.2.1.1 u₂ (T.anc_refl u₂)
    have heu : e ⟨u₁, hu1_cov⟩ = ⟨u₂, hu2_cov⟩ := by
      have h2 := (hsub ⟨u₁, hu1_cov⟩).mp ⟨hd1b.1, hd1b.2.2.1.1⟩
      have hne_rt : (e ⟨u₁, hu1_cov⟩).1 ≠ v₂ := by
        intro heq
        have h1 : u₁ = v₁ := congrArg Subtype.val (e.injective (Subtype.ext (heq.trans hrt.symm)))
        exact hd1b.2.2.1.2 (by rw [h1])
      obtain ⟨r, hr2, her⟩ := P.exists_directSubpat_of_strictSubpat h2.1 hp2
        ⟨h2.2, fun h => hne_rt (by injection h)⟩
      have hrm : r ∈ P.directSubpats (.subtree v₂) := P.mem_directSubpats.mpr hr2
      rw [hdir2, Finset.mem_insert, Finset.mem_singleton] at hrm
      have h2ctx := (hctx ⟨v₁, Pattern.covers_root hv1⟩ ⟨u₁, hu1_cov⟩).mp ⟨hd1a.1, hd1a.2.2.1.1⟩
      rw [hrt] at h2ctx
      obtain ⟨r', hr'2, hctxr'⟩ := P.exists_directSubpat_of_strictSubpat h2ctx.1 hp2
        ⟨h2ctx.2, by simp⟩
      have hr'm : r' ∈ P.directSubpats (.subtree v₂) := P.mem_directSubpats.mpr hr'2
      rw [hdir2, Finset.mem_insert, Finset.mem_singleton] at hr'm
      rcases hr'm with rfl | rfl
      · have hanc_1 : T.Anc (e ⟨u₁, hu1_cov⟩).1 u₂ := by
          by_contra hna
          have : (Pattern.context v₂ (e ⟨u₁, hu1_cov⟩).1).Covers T u₂ :=
            ⟨Relation.TransGen.to_reflTransGen (P.all_valid _ hd2a.1), hna⟩
          exact (hctxr' u₂ this).2 (T.anc_refl u₂)
        rcases hrm with rfl | rfl
        · exact False.elim ((her u₂ hanc_1).2 (T.anc_refl u₂))
        · exact Subtype.ext (T.anc_antisymm hanc_1 (her _ (T.anc_refl _)))
      · exfalso
        have hu2_v2 : T.Anc u₂ v₂ := hctxr' v₂ (Pattern.covers_root (P.all_valid _ h2ctx.1))
        exact T.properAnc_irrefl _ (T.properAnc_of_properAnc_of_anc (P.all_valid _ hd2a.1) hu2_v2)
    have heu_val : (e ⟨u₁, hu1_cov⟩).1 = u₂ := congrArg Subtype.val heu
    refine ⟨hop, fun i => ⟨by rw [P.tslpChildPat_isSome_iff, P.tslpChildPat_isSome_iff, hop],
      fun q₁ q₂ hq1 hq2 => ?_⟩⟩
    rw [P.tslpChildPat_type2_sub hT hNF hp1 hbd1 hdir1] at hq1
    rw [P.tslpChildPat_type2_sub hT hNF hp2 hbd2 hdir2] at hq2
    split_ifs at hq1 hq2 with h0 h1
    · injection hq1 with hq1; injection hq2 with hq2; subst hq1; subst hq2
      refine patternIso_restrict e hsucc hlab hsub hctx hd1a.2.2.1.1 hd2a.2.2.1.1
        (fun x => by
          have ha1 := hanc ⟨v₁, Pattern.covers_root hv1⟩ x; rw [hrt] at ha1
          have ha2 := hanc ⟨u₁, hu1_cov⟩ x; rw [heu_val] at ha2
          exact and_congr ha1 (not_congr ha2))
        rfl
        (fun x j => by
          have hs := hsucc ⟨x.1, hd1a.2.2.1.1 x.1 x.2⟩ ⟨u₁, hu1_cov⟩ j
          rwa [heu_val] at hs)
        (fun x => by
          simp only [Pattern.root_context, Pattern.context.injEq, true_and, exists_eq_left']
          constructor
          · rintro ⟨hm, hs⟩
            have h2 := (hctx ⟨x.1, hd1a.2.2.1.1 x.1 x.2⟩ ⟨u₁, hu1_cov⟩).mp
              ⟨hm, Pattern.subpat_trans hs hd1a.2.2.1.1⟩
            rw [heu_val] at h2
            have ha := hanc ⟨v₁, Pattern.covers_root hv1⟩ ⟨x.1, hd1a.2.2.1.1 x.1 x.2⟩
            rw [hrt] at ha
            exact ⟨h2.1, fun z hz => ⟨T.anc_trans (ha.mp x.2.1) hz.1, hz.2⟩⟩
          · rintro ⟨hm, hs⟩
            have h1 := (hctx ⟨x.1, hd1a.2.2.1.1 x.1 x.2⟩ ⟨u₁, hu1_cov⟩).mpr (by
              rw [heu_val]; exact ⟨hm, Pattern.subpat_trans hs hd2a.2.2.1.1⟩)
            exact ⟨h1.1, fun z hz => ⟨T.anc_trans x.2.1 hz.1, hz.2⟩⟩)
    · injection hq1 with hq1; injection hq2 with hq2; subst hq1; subst hq2
      exact hsub_iso ⟨u₁, hu1_cov⟩ ⟨u₂, hu2_cov⟩ heu hd1b.2.2.1.1 hd2b.2.2.1.1
  · simp [Pattern.isContext_subtree, Pattern.isContext_context] at hisC
  · simp [Pattern.isContext_subtree, Pattern.isContext_context] at hisC
  · exfalso
    have h2 : v₂ ∈ P.boundary (.context v₂ w₂) := by rw [hbd2]; simp
    have h1 := hroot_in_bd_iff.mpr h2; rw [hbd1] at h1; exact Finset.notMem_empty _ h1
  · simp [Pattern.isContext_subtree, Pattern.isContext_context] at hisC
  · -- Case (4, 4): both Type 2 contexts
    have hop : P.tslpOpOf hT hNF (.context v₁ w₁) hp1 = P.tslpOpOf hT hNF (.context v₂ w₂) hp2 := by
      rw [P.tslpOpOf_type2_ctx hT hNF hp1 hbd1, P.tslpOpOf_type2_ctx hT hNF hp2 hbd2]
    have hu1_cov : (Pattern.context v₁ w₁).Covers T u₁ :=
      hd1b.2.2.1.1 u₁ (Pattern.covers_root (P.all_valid _ hd1b.1))
    have hu2_cov : (Pattern.context v₂ w₂).Covers T u₂ :=
      hd2b.2.2.1.1 u₂ (Pattern.covers_root (P.all_valid _ hd2b.1))
    have heu : e ⟨u₁, hu1_cov⟩ = ⟨u₂, hu2_cov⟩ := by
      have h2ctx := (hctx ⟨v₁, Pattern.covers_root hv1⟩ ⟨u₁, hu1_cov⟩).mp ⟨hd1a.1, hd1a.2.2.1.1⟩
      rw [hrt] at h2ctx
      obtain ⟨r', hr'2, hctxr'⟩ := P.exists_directSubpat_of_strictSubpat h2ctx.1 hp2
        ⟨h2ctx.2, fun heq => by
          injection heq with _ hweq
          have hne := (e ⟨u₁, hu1_cov⟩).2.2
          rw [hweq] at hne
          exact hne (T.anc_refl w₂)⟩
      have hr'm : r' ∈ P.directSubpats (.context v₂ w₂) := P.mem_directSubpats.mpr hr'2
      rw [hdir2, Finset.mem_insert, Finset.mem_singleton] at hr'm
      have hanc_1 : T.Anc (e ⟨u₁, hu1_cov⟩).1 u₂ := by
        rcases hr'm with rfl | rfl
        · by_contra hna
          have : (Pattern.context v₂ (e ⟨u₁, hu1_cov⟩).1).Covers T u₂ :=
            ⟨Relation.TransGen.to_reflTransGen (P.all_valid _ hd2a.1), hna⟩
          exact (hctxr' u₂ this).2 (T.anc_refl u₂)
        · exact False.elim (T.properAnc_irrefl _
            (T.properAnc_of_properAnc_of_anc (P.all_valid _ hd2a.1)
              (hctxr' v₂ (Pattern.covers_root (P.all_valid _ h2ctx.1))).1))
      have h2uw := (hctxh ⟨u₁, hu1_cov⟩).mp ⟨w₁, rfl, hd1b.1, hd1b.2.2.1.1⟩
      obtain ⟨w₂', hw2', h2uwP, h2uwS⟩ := h2uw
      injection hw2' with _ hw2eq; subst hw2eq
      have hne_rt : (e ⟨u₁, hu1_cov⟩).1 ≠ v₂ := by
        intro heq
        have h1 : u₁ = v₁ := congrArg Subtype.val (e.injective (Subtype.ext (heq.trans hrt.symm)))
        exact T.properAnc_irrefl _ (h1 ▸ P.all_valid _ hd1a.1)
      obtain ⟨r, hr2, her⟩ := P.exists_directSubpat_of_strictSubpat h2uwP hp2
        ⟨h2uwS, fun h => hne_rt (by injection h)⟩
      have hrm : r ∈ P.directSubpats (.context v₂ w₂) := P.mem_directSubpats.mpr hr2
      rw [hdir2, Finset.mem_insert, Finset.mem_singleton] at hrm
      rcases hrm with rfl | rfl
      · exact False.elim ((her u₂ ⟨hanc_1, fun h =>
          T.properAnc_irrefl _ (T.properAnc_of_anc_of_properAnc h (P.all_valid _ hd2b.1))⟩).2
          (T.anc_refl u₂))
      · exact Subtype.ext (T.anc_antisymm hanc_1
          (her _ (Pattern.covers_root (P.all_valid _ h2uwP))).1)
    have heu_val : (e ⟨u₁, hu1_cov⟩).1 = u₂ := congrArg Subtype.val heu
    refine ⟨hop, fun i => ⟨by rw [P.tslpChildPat_isSome_iff, P.tslpChildPat_isSome_iff, hop],
      fun q₁ q₂ hq1 hq2 => ?_⟩⟩
    rw [P.tslpChildPat_type2_ctx hT hNF hp1 hbd1 hdir1] at hq1
    rw [P.tslpChildPat_type2_ctx hT hNF hp2 hbd2 hdir2] at hq2
    split_ifs at hq1 hq2 with h0 h1
    · injection hq1 with hq1; injection hq2 with hq2; subst hq1; subst hq2
      refine patternIso_restrict e hsucc hlab hsub hctx hd1a.2.2.1.1 hd2a.2.2.1.1
        (fun x => by
          have ha1 := hanc ⟨v₁, Pattern.covers_root hv1⟩ x; rw [hrt] at ha1
          have ha2 := hanc ⟨u₁, hu1_cov⟩ x; rw [heu_val] at ha2
          exact and_congr ha1 (not_congr ha2))
        rfl
        (fun x j => by
          have hs := hsucc ⟨x.1, hd1a.2.2.1.1 x.1 x.2⟩ ⟨u₁, hu1_cov⟩ j
          rwa [heu_val] at hs)
        (fun x => by
          simp only [Pattern.root_context, Pattern.context.injEq, true_and, exists_eq_left']
          constructor
          · rintro ⟨hm, hs⟩
            have h2 := (hctx ⟨x.1, hd1a.2.2.1.1 x.1 x.2⟩ ⟨u₁, hu1_cov⟩).mp
              ⟨hm, Pattern.subpat_trans hs hd1a.2.2.1.1⟩
            rw [heu_val] at h2
            have ha := hanc ⟨v₁, Pattern.covers_root hv1⟩ ⟨x.1, hd1a.2.2.1.1 x.1 x.2⟩
            rw [hrt] at ha
            exact ⟨h2.1, fun z hz => ⟨T.anc_trans (ha.mp x.2.1) hz.1, hz.2⟩⟩
          · rintro ⟨hm, hs⟩
            have h1 := (hctx ⟨x.1, hd1a.2.2.1.1 x.1 x.2⟩ ⟨u₁, hu1_cov⟩).mpr (by
              rw [heu_val]; exact ⟨hm, Pattern.subpat_trans hs hd2a.2.2.1.1⟩)
            exact ⟨h1.1, fun z hz => ⟨T.anc_trans x.2.1 hz.1, hz.2⟩⟩)
    · injection hq1 with hq1; injection hq2 with hq2; subst hq1; subst hq2
      refine patternIso_restrict e hsucc hlab hsub hctx hd1b.2.2.1.1 hd2b.2.2.1.1
        (fun x => by
          have hx1 : (Pattern.context u₁ w₁).Covers T x.1 ↔ T.Anc u₁ x.1 :=
            ⟨fun h => h.1, fun h => ⟨h, x.2.2⟩⟩
          have hx2 : (Pattern.context u₂ w₂).Covers T (e x).1 ↔ T.Anc u₂ (e x).1 :=
            ⟨fun h => h.1, fun h => ⟨h, (e x).2.2⟩⟩
          rw [hx1, hx2, ← heu_val]
          exact hanc ⟨u₁, hu1_cov⟩ x)
        rfl
        (fun x j => hhole ⟨x.1, hd1b.2.2.1.1 x.1 x.2⟩ j)
        (fun x => by
          simp only [Pattern.root_context, Pattern.context.injEq, true_and, exists_eq_left']
          constructor
          · rintro ⟨hm, hs⟩
            have h2 := (hctxh ⟨x.1, hd1b.2.2.1.1 x.1 x.2⟩).mp
              ⟨w₁, rfl, hm, Pattern.subpat_trans hs hd1b.2.2.1.1⟩
            obtain ⟨w₂', hw2', h2m, _⟩ := h2
            injection hw2' with _ hw2eq; subst hw2eq
            refine ⟨h2m, fun z hz => ⟨T.anc_trans (by
              rw [← heu_val]
              exact (hanc ⟨u₁, hu1_cov⟩ ⟨x.1, hd1b.2.2.1.1 x.1 x.2⟩).mp x.2.1) hz.1, hz.2⟩⟩
          · rintro ⟨hm, hs⟩
            have h1 := (hctxh ⟨x.1, hd1b.2.2.1.1 x.1 x.2⟩).mpr
              ⟨w₂, rfl, hm, Pattern.subpat_trans hs hd2b.2.2.1.1⟩
            obtain ⟨w₁', hw1', h1m, _⟩ := h1
            injection hw1' with _ hw1eq; subst hw1eq
            exact ⟨h1m, fun z hz => ⟨T.anc_trans x.2.1 hz.1, hz.2⟩⟩)

/-- Equivalent patterns in `P` yield `SubtreeIso` nodes in `P.tslpTree hT hNF`. -/
theorem tslpTree_subtreeIso_of_patternIso (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) {a b : Fin P.patCodes.card}
    (hiso : P.PatternIso (P.patNode a) (P.patNode b)) :
    (P.tslpTree hT hNF).SubtreeIso a b := by
  intro ρ
  induction ρ generalizing a b with
  | nil =>
      refine ⟨by simp, fun w₁ w₂ h1 h2 l => ?_⟩
      simp only [KOrderedGraph.follow_nil, Option.some.injEq] at h1 h2
      subst h1; subst h2
      have hop := (P.patternIso_tslpStep hT hNF (P.patNode_mem a) (P.patNode_mem b) hiso).1
      rw [P.tslpTree_label_iff, P.tslpTree_label_iff, hop]
  | cons i rest ih =>
      have hstep := (P.patternIso_tslpStep hT hNF (P.patNode_mem a) (P.patNode_mem b) hiso).2 i
      have hsome_iff : ((P.tslpTree hT hNF).succ a i).isSome ↔
          ((P.tslpTree hT hNF).succ b i).isSome := by
        simp only [Option.isSome_iff_exists, P.tslpTree_succ_iff hT hNF]
        constructor
        · rintro ⟨c₁, hc1⟩
          obtain ⟨q₂, hq2⟩ := Option.isSome_iff_exists.mp (hstep.1.mp (by simp [hc1]))
          have hq2m := ((P.tslpChildPat_directSubpat_iff hT hNF (P.patNode_mem b) q₂).mp ⟨i, hq2⟩).1
          exact ⟨P.patIdx hq2m, by rwa [P.patNode_patIdx]⟩
        · rintro ⟨c₂, hc2⟩
          obtain ⟨q₁, hq1⟩ := Option.isSome_iff_exists.mp (hstep.1.mpr (by simp [hc2]))
          have hq1m := ((P.tslpChildPat_directSubpat_iff hT hNF (P.patNode_mem a) q₁).mp ⟨i, hq1⟩).1
          exact ⟨P.patIdx hq1m, by rwa [P.patNode_patIdx]⟩
      cases ha : (P.tslpTree hT hNF).succ a i with
      | none =>
          have hb : (P.tslpTree hT hNF).succ b i = none := by
            cases h2 : (P.tslpTree hT hNF).succ b i with
            | none => rfl
            | some c₂ =>
                have := hsome_iff.mpr (by simp [h2]); simp [ha] at this
          simp [KOrderedGraph.follow_cons, ha, hb]
      | some c₁ =>
          obtain ⟨c₂, hb⟩ := Option.isSome_iff_exists.mp (hsome_iff.mp (by simp [ha]))
          have hc_iso : P.PatternIso (P.patNode c₁) (P.patNode c₂) :=
            hstep.2 _ _ ((P.tslpTree_succ_iff hT hNF a c₁ i).mp ha)
              ((P.tslpTree_succ_iff hT hNF b c₂ i).mp hb)
          simpa only [KOrderedGraph.follow_cons, ha, hb] using ih hc_iso

/-- The minimal dag of `P.tslpTree hT hNF` has size at most `P.inequivCount`. -/
theorem tslpTree_minDagSize_le (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) :
    (P.tslpTree hT hNF).minDagSize ≤ P.inequivCount := by
  classical
  set T' := P.tslpTree hT hNF
  let f : Fin T'.minDagSize → Quotient P.patternSetoid :=
    fun u' => Quotient.mk P.patternSetoid ⟨P.patNode (T'.minDagNode u'), P.patNode_mem _⟩
  have hinj : Function.Injective f := by
    intro u₁ u₂ h
    have hiso : P.PatternIso (P.patNode (T'.minDagNode u₁)) (P.patNode (T'.minDagNode u₂)) :=
      Quotient.exact h
    have hst := P.tslpTree_subtreeIso_of_patternIso hT hNF hiso
    have hidx := T'.minDagIdx_eq_iff.mpr hst
    rwa [T'.minDagIdx_minDagNode, T'.minDagIdx_minDagNode] at hidx
  have hcard := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_fin, HierarchicalDef.inequivCount_eq_card] using hcard

/-! ### Wrapping `tslpTree.minDag` into `NormalFormTSLP σ` and exact evaluation -/

/-- The `NormalFormTSLP σ` constructed by compacting `P.tslpTree hT hNF` into its minimal dag. -/
noncomputable def tslpOfNormalForm (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) : NormalFormTSLP σ where
  circuit :=
    let T' := P.tslpTree hT hNF
    { size := T'.minDagSize
      graph := T'.minDag
      acyclic := T'.minDag_acyclic
      gateSort := fun u' =>
        (tslpSignature σ).outSort (P.tslpOpOf hT hNF (P.patNode (T'.minDagNode u'))
          (P.patNode_mem _))
      gateLabel := fun u' =>
        .op (P.tslpOpOf hT hNF (P.patNode (T'.minDagNode u')) (P.patNode_mem _))
      label_iff := fun u' l => by
        rw [T'.minDag_label, P.tslpTree_label_iff]; exact eq_comm
      wellTyped := fun u' => by
        refine ⟨rfl, fun i => ?_⟩
        set a := T'.minDagNode u'
        by_cases hi : i.val < (tslpSignature σ).arity (P.tslpOpOf hT hNF (P.patNode a)
            (P.patNode_mem a))
        · simp only [hi, ↓reduceDIte]
          obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
            ((P.tslpChildPat_isSome_iff hT hNF (P.patNode_mem a) i).mpr hi)
          have hqm := ((P.tslpChildPat_directSubpat_iff hT hNF (P.patNode_mem a) q).mp ⟨i, hq⟩).1
          have hs : T'.succ a i = some (P.patIdx hqm) :=
            (P.tslpTree_succ_iff hT hNF a _ i).mpr (by rwa [P.patNode_patIdx])
          refine ⟨T'.minDagIdx (P.patIdx hqm), ?_, ?_⟩
          · rw [T'.minDag_succ, hs]; rfl
          · have hiso := T'.minRep_iso (P.patIdx hqm)
            have hlab := T'.subtreeIso_label hiso
              (.op (P.tslpOpOf hT hNF (P.patNode (P.patIdx hqm)) (P.patNode_mem _)))
            have hop_eq : P.tslpOpOf hT hNF
                (P.patNode (T'.minDagNode (T'.minDagIdx (P.patIdx hqm)))) (P.patNode_mem _) =
                P.tslpOpOf hT hNF (P.patNode (P.patIdx hqm)) (P.patNode_mem _) := by
              rw [T'.minDagNode_minDagIdx]
              have h1 := hlab.mp ((P.tslpTree_label_iff hT hNF _ _).mpr rfl)
              rw [P.tslpTree_label_iff] at h1
              exact (CircuitLabel.op.inj h1).symm
            rw [hop_eq, P.tslpOpOf_outSort hT hNF, P.patNode_patIdx]
            exact (P.tslpChildPat_sort hT hNF (P.patNode_mem a) hq).2
        · simp only [hi, ↓reduceDIte]
          rw [T'.minDag_succ]
          have hnone : T'.succ a i = none := by
            cases h2 : T'.succ a i with
            | none => rfl
            | some b =>
                have hq := (P.tslpTree_succ_iff hT hNF a b i).mp h2
                exact absurd ((P.tslpChildPat_isSome_iff hT hNF (P.patNode_mem a) i).mp
                  (by simp [hq])) hi
          rw [hnone]; rfl
      out := T'.minDagIdx T'.root }
  copyFree := fun _ => by simp
  out_sort := by
    set T' := P.tslpTree hT hNF
    have hiso := T'.minRep_iso T'.root
    have hlab := T'.subtreeIso_label hiso
      (.op (P.tslpOpOf hT hNF (P.patNode T'.root) (P.patNode_mem _)))
    have hop_eq : P.tslpOpOf hT hNF (P.patNode (T'.minDagNode (T'.minDagIdx T'.root)))
        (P.patNode_mem _) = P.tslpOpOf hT hNF (P.patNode T'.root) (P.patNode_mem _) := by
      rw [T'.minDagNode_minDagIdx]
      have h1 := hlab.mp ((P.tslpTree_label_iff hT hNF _ _).mpr rfl)
      rw [P.tslpTree_label_iff] at h1
      exact (CircuitLabel.op.inj h1).symm
    change (tslpSignature σ).outSort (P.tslpOpOf hT hNF
      (P.patNode (T'.minDagNode (T'.minDagIdx T'.root))) (P.patNode_mem _)) = .term
    rw [hop_eq, P.tslpOpOf_outSort hT hNF]
    have hrt : P.patNode T'.root = .subtree T.root := by
      rw [P.tslpTree_root, P.patNode_patIdx]
    rw [hrt]; rfl

theorem tslpOfNormalForm_toECOrderedStruct (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) :
    (P.tslpOfNormalForm hT hNF).circuit.toECOrderedStruct =
      (P.tslpTree hT hNF).minDagPointed.toECOrderedStruct := by
  rw [KOrderedTree.minDagPointed_eq]
  rw [SortedCircuit.toECOrderedStruct_eq]; unfold tslpOfNormalForm
  rfl

theorem tslpOfNormalForm_unfold_iso (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) :
    Nonempty (((P.tslpOfNormalForm hT hNF).circuit.graph.unfoldTree
      (P.tslpOfNormalForm hT hNF).circuit.acyclic
      (P.tslpOfNormalForm hT hNF).circuit.out).Iso (P.tslpTree hT hNF)) := by
  unfold tslpOfNormalForm
  exact (P.tslpTree hT hNF).minDag_unfold_iso

theorem tslpOfNormalForm_size_le (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) :
    (P.tslpOfNormalForm hT hNF).circuit.size ≤ P.inequivCount :=
  P.tslpTree_minDagSize_le hT hNF

theorem tslpOfNormalForm_depth_le (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) :
    (P.tslpOfNormalForm hT hNF).circuit.depth ≤ P.depth := by
  rw [SortedCircuit.depth_eq_dagDepth, ← P.tslpTree_dagDepth hT hNF]
  exact (P.tslpTree hT hNF).minDag_dagDepth_le

/-- Target value (`Term σ` or `Context σ`) of a pattern `p` in `freeTermContextAlgebra σ`. -/
private noncomputable def patValue [Nonempty (Term σ)] (hT : IsRankedTermTree σ T) :
    (p : Pattern n) → (freeTermContextAlgebra σ).Carrier (if p.isContext then .ctx else .term)
  | .subtree v => T.subtermAt hT v
  | .context v w => T.contextAt hT v w

/-- Every gate `u'` of `tslpOfNormalForm` evaluates in `freeTermContextAlgebra σ` to the exact
subterm/context of its pattern `P.patNode (T'.minDagNode u')`. -/
private theorem tslpOfNormalForm_evalGate [Nonempty (Term σ)] (P : HierarchicalDef T)
    (hT : IsRankedTermTree σ T) (hNF : P.IsNormalForm) (a : Fin P.patCodes.card) :
    SortedCircuit.castSort (freeTermContextAlgebra σ)
      (by
        set T' := P.tslpTree hT hNF
        have h1 := T'.subtreeIso_label (T'.minRep_iso a)
          (.op (P.tslpOpOf hT hNF (P.patNode a) (P.patNode_mem a)))
        have hop : P.tslpOpOf hT hNF (P.patNode (T'.minDagNode (T'.minDagIdx a)))
            (P.patNode_mem _) = P.tslpOpOf hT hNF (P.patNode a) (P.patNode_mem a) := by
          rw [T'.minDagNode_minDagIdx]
          have h2 := h1.mp ((P.tslpTree_label_iff hT hNF _ _).mpr rfl)
          rw [P.tslpTree_label_iff] at h2
          exact (CircuitLabel.op.inj h2).symm
        change (tslpSignature σ).outSort _ = _
        rw [hop, P.tslpOpOf_outSort hT hNF])
      ((P.tslpOfNormalForm hT hNF).circuit.evalGate (freeTermContextAlgebra σ)
        ((P.tslpTree hT hNF).minDagIdx a)) =
    patValue hT (P.patNode a) := by
  set T' := P.tslpTree hT hNF
  set C := (P.tslpOfNormalForm hT hNF).circuit
  induction a using (T'.toKOrderedGraph.isAcyclic_iff_wf.mp T'.acyclic).induction with
  | h a ih =>
      set u' := T'.minDagIdx a
      have hiso : T'.SubtreeIso a (T'.minDagNode u') := by
        rw [T'.minDagNode_minDagIdx]; exact T'.minRep_iso a
      have hlab_eq : P.tslpOpOf hT hNF (P.patNode (T'.minDagNode u')) (P.patNode_mem _) =
          P.tslpOpOf hT hNF (P.patNode a) (P.patNode_mem a) := by
        have h1 := (T'.subtreeIso_label hiso
          (.op (P.tslpOpOf hT hNF (P.patNode a) (P.patNode_mem a)))).mp
          ((P.tslpTree_label_iff hT hNF _ _).mpr rfl)
        rw [P.tslpTree_label_iff] at h1
        exact (CircuitLabel.op.inj h1).symm
      set f := P.tslpOpOf hT hNF (P.patNode a) (P.patNode_mem a)
      have hchild : ∀ i : Fin ((tslpSignature σ).arity f),
          ∃ b : Fin P.patCodes.card,
            T'.succ a ⟨i.val, lt_of_lt_of_le i.isLt
              (((tslpSignature σ).arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ = some b ∧
            C.graph.succ u' ⟨i.val, lt_of_lt_of_le i.isLt
              (((tslpSignature σ).arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ =
              some (T'.minDagIdx b) ∧
            C.gateSort (T'.minDagIdx b) = (tslpSignature σ).argSort f i := by
        intro i
        let i' : Fin (max 1 (tslpSignature σ).maxRank) :=
          ⟨i.val, lt_of_lt_of_le i.isLt
            (((tslpSignature σ).arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
          ((P.tslpChildPat_isSome_iff hT hNF (P.patNode_mem a) i').mpr i.isLt)
        have hqm := ((P.tslpChildPat_directSubpat_iff hT hNF (P.patNode_mem a) q).mp ⟨i', hq⟩).1
        have hta : T'.succ a i' = some (P.patIdx hqm) :=
          (P.tslpTree_succ_iff hT hNF a _ i').mpr (by rwa [P.patNode_patIdx])
        obtain ⟨b₂, htb₂, hb_iso⟩ := T'.subtreeIso_succ hiso hta
        have hidx_eq : T'.minDagIdx b₂ = T'.minDagIdx (P.patIdx hqm) :=
          T'.minDagIdx_eq_iff.mpr (T'.subtreeIso_symm hb_iso)
        have hgs : C.gateSort (T'.minDagIdx (P.patIdx hqm)) = (tslpSignature σ).argSort f i := by
          have hb1 := (T'.subtreeIso_label (T'.minRep_iso (P.patIdx hqm))
            (.op (P.tslpOpOf hT hNF (P.patNode (P.patIdx hqm)) (P.patNode_mem _)))).mp
            ((P.tslpTree_label_iff hT hNF _ _).mpr rfl)
          have hopb : P.tslpOpOf hT hNF
              (P.patNode (T'.minDagNode (T'.minDagIdx (P.patIdx hqm)))) (P.patNode_mem _) =
              P.tslpOpOf hT hNF (P.patNode (P.patIdx hqm)) (P.patNode_mem _) := by
            rw [T'.minDagNode_minDagIdx]
            rw [P.tslpTree_label_iff] at hb1
            exact (CircuitLabel.op.inj hb1).symm
          change (tslpSignature σ).outSort _ = _
          rw [hopb, P.tslpOpOf_outSort hT hNF, P.patNode_patIdx]
          exact (P.tslpChildPat_sort hT hNF (P.patNode_mem a) hq).2
        exact ⟨P.patIdx hqm, hta,
          (by change T'.minDag.succ u' i' = _; rw [T'.minDag_succ, htb₂]; simp [hidx_eq]), hgs⟩
      let bOf : Fin ((tslpSignature σ).arity f) → Fin P.patCodes.card :=
        fun i => Classical.choose (hchild i)
      have hbSpec : ∀ i, T'.succ a ⟨i.val, _⟩ = some (bOf i) ∧
          C.graph.succ u' ⟨i.val, _⟩ = some (T'.minDagIdx (bOf i)) ∧
          C.gateSort (T'.minDagIdx (bOf i)) = (tslpSignature σ).argSort f i :=
        fun i => Classical.choose_spec (hchild i)
      have hgate := C.evalGate_op (freeTermContextAlgebra σ) u' f
        (by change CircuitLabel.op (σ := tslpSignature σ) _ =
              CircuitLabel.op (σ := tslpSignature σ) f
            rw [hlab_eq])
        (by change (tslpSignature σ).outSort _ = _; rw [hlab_eq])
        (fun i => T'.minDagIdx (bOf i)) (fun i => (hbSpec i).2.1) (fun i => (hbSpec i).2.2)
      have hcast_comp : ∀ {s₁ s₂ s₃ : TslpSort} (h₁ : s₁ = s₂) (h₂ : s₂ = s₃)
          (x : (freeTermContextAlgebra σ).Carrier s₁),
          SortedCircuit.castSort (freeTermContextAlgebra σ) h₂
            (SortedCircuit.castSort (freeTermContextAlgebra σ) h₁ x) =
          SortedCircuit.castSort (freeTermContextAlgebra σ) (h₁.trans h₂) x := by
        rintro _ _ _ rfl rfl _; rfl
      rw [hgate, hcast_comp]
      have harg_val : ∀ (i : Fin ((tslpSignature σ).arity f))
          (hs : (if (P.patNode (bOf i)).isContext then TslpSort.ctx else .term) =
            (tslpSignature σ).argSort f i),
          SortedCircuit.castSort (freeTermContextAlgebra σ) (hbSpec i).2.2
            (C.evalGate (freeTermContextAlgebra σ) (T'.minDagIdx (bOf i))) =
          SortedCircuit.castSort (freeTermContextAlgebra σ) hs
            (patValue hT (P.patNode (bOf i))) := by
        intro i hs
        rw [← ih (bOf i) ⟨_, (hbSpec i).1⟩, hcast_comp]
      rcases P.normalForm_cases hNF (P.patNode_mem a) with
          ⟨v, hva, hbd, _⟩ | ⟨v, w, i₀, hva, hbd, hsw, _⟩ |
          ⟨v, u, hva, hbd, _, _, hdir⟩ | ⟨v, u, w, hva, hbd, h1, h2, hdir⟩
      · -- Type 1 `.subtree v`
        have hbd' : P.boundary (.subtree v) = {v} := hva ▸ hbd
        have hf_eq : f = .termOp (T.rankedOp hT v) := by
          dsimp only [f]
          have hcast : ∀ p (hp : p ∈ P.patterns), p = .subtree v →
              P.tslpOpOf hT hNF p hp = .termOp (T.rankedOp hT v) := by
            rintro _ hp rfl; exact P.tslpOpOf_type1_sub hT hNF hp hbd'
          exact hcast _ _ hva
        have hstep_gen : ∀ (p : Pattern n) (_hp : p = .subtree v)
            (g : TslpOp σ) (hg : g = .termOp (T.rankedOp hT v))
            (hso : (tslpSignature σ).outSort g = if p.isContext then .ctx else .term)
            (args : ∀ i : Fin ((tslpSignature σ).arity g),
              (freeTermContextAlgebra σ).Carrier ((tslpSignature σ).argSort g i))
            (_hargs : ∀ (i : Fin ((tslpSignature σ).arity g))
              (hi : i.val < σ.rank (T.rankedOp hT v))
              (hsa : (tslpSignature σ).argSort g i = .term),
              SortedCircuit.castSort (freeTermContextAlgebra σ) hsa (args i) =
                T.subtermAt hT (T.rankedChild hT v ⟨i.val, hi⟩)),
            SortedCircuit.castSort (freeTermContextAlgebra σ) hso
              ((freeTermContextAlgebra σ).evalOp g args) = patValue hT p := by
          rintro _ rfl _ rfl hso args hargs
          simp only [patValue, freeTermContextAlgebra_evalOp_termOp]
          rw [T.subtermAt_eq hT v (T.rankedOp hT v) (T.rankedOp_label hT v)
            (T.rankedChild hT v) (T.rankedChild_spec hT v)]
          change Term.node (T.rankedOp hT v) args = Term.node (T.rankedOp hT v) _
          congr 1; funext i; exact hargs i i.isLt rfl
        refine hstep_gen (P.patNode a) hva f hf_eq _ _ fun i hi hsa => ?_
        have hpat_b : P.patNode (bOf i) = .subtree (T.rankedChild hT v ⟨i.val, hi⟩) := by
          have h1 := (P.tslpTree_succ_iff hT hNF a (bOf i) _).mp (hbSpec i).1
          have h2 : P.tslpChildPat hT hNF (P.patNode a) (P.patNode_mem a)
              ⟨i.val, lt_of_lt_of_le i.isLt
                (((tslpSignature σ).arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ =
              some (.subtree (T.rankedChild hT v ⟨i.val, hi⟩)) := by
            have hcast : ∀ p (hp : p ∈ P.patterns), p = .subtree v →
                P.tslpChildPat hT hNF p hp ⟨i.val, lt_of_lt_of_le i.isLt
                    (((tslpSignature σ).arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ =
                  some (.subtree (T.rankedChild hT v ⟨i.val, hi⟩)) := by
              rintro _ hp rfl
              rw [P.tslpChildPat_type1_sub hT hNF hp hbd']; simp [hi]
            exact hcast _ _ hva
          exact Option.some.inj (h1.symm.trans h2)
        have hsb : (if (P.patNode (bOf i)).isContext then TslpSort.ctx else .term) =
            (tslpSignature σ).argSort f i := by rw [hpat_b, hsa]; rfl
        rw [harg_val i hsb, hcast_comp]
        have hcast_pv : ∀ (q : Pattern n) (hq : q = .subtree (T.rankedChild hT v ⟨i.val, hi⟩))
            (hs : (if q.isContext then TslpSort.ctx else .term) = .term),
            SortedCircuit.castSort (freeTermContextAlgebra σ) hs (patValue hT q) =
              T.subtermAt hT (T.rankedChild hT v ⟨i.val, hi⟩) := by
          rintro _ rfl _; rfl
        exact hcast_pv _ hpat_b _
      · -- Type 1 `.context v w`
        have hbd' : P.boundary (.context v w) = {v} := hva ▸ hbd
        have hilt0 : i₀.val < σ.rank (T.rankedOp hT v) :=
          (hT.2 v _ (T.rankedOp_label hT v) i₀).mp (Option.isSome_iff_exists.mpr ⟨w, hsw⟩)
        let idx : Fin (σ.rank (T.rankedOp hT v)) := ⟨i₀.val, hilt0⟩
        have hf_eq : f = .ctxOp (T.rankedOp hT v) idx := by
          dsimp only [f]
          have hcast : ∀ p (hp : p ∈ P.patterns), p = .context v w →
              P.tslpOpOf hT hNF p hp = .ctxOp (T.rankedOp hT v) idx := by
            rintro _ hp rfl; exact P.tslpOpOf_type1_ctx hT hNF hp hbd' (idx := idx) hsw
          exact hcast _ _ hva
        have hstep_gen : ∀ (p : Pattern n) (_hp : p = .context v w)
            (g : TslpOp σ) (hg : g = .ctxOp (T.rankedOp hT v) idx)
            (hso : (tslpSignature σ).outSort g = if p.isContext then .ctx else .term)
            (args : ∀ i : Fin ((tslpSignature σ).arity g),
              (freeTermContextAlgebra σ).Carrier ((tslpSignature σ).argSort g i))
            (_hargs : ∀ (i : Fin ((tslpSignature σ).arity g))
              (hi : i.val < σ.rank (T.rankedOp hT v) - 1)
              (hsa : (tslpSignature σ).argSort g i = .term),
              SortedCircuit.castSort (freeTermContextAlgebra σ) hsa (args i) =
                T.subtermAt hT (T.rankedChild hT v (skipIdx idx ⟨i.val, hi⟩))),
            SortedCircuit.castSort (freeTermContextAlgebra σ) hso
              ((freeTermContextAlgebra σ).evalOp g args) = patValue hT p := by
          rintro _ rfl _ rfl hso args hargs
          simp only [patValue, freeTermContextAlgebra_evalOp_ctxOp]
          have hw_eq : T.rankedChild hT v idx = w :=
            Option.some.inj ((T.rankedChild_spec hT v idx).symm.trans hsw)
          rw [T.contextAt_edge hT (T.rankedOp hT v) (T.rankedOp_label hT v) idx
            (T.rankedChild hT v) (T.rankedChild_spec hT v) hw_eq]
          change Context.node (T.rankedOp hT v) idx .hole _ =
            Context.node (T.rankedOp hT v) idx .hole _
          congr 1; funext ⟨j, hj⟩
          have h1 := hargs (eraseIdx idx j hj) (eraseIdx idx j hj).isLt rfl
          change args (eraseIdx idx j hj) =
            T.subtermAt hT (T.rankedChild hT v (skipIdx idx (eraseIdx idx j hj))) at h1
          rwa [skipIdx_eraseIdx] at h1
        refine hstep_gen (P.patNode a) hva f hf_eq _ _ fun i hi hsa => ?_
        have hpat_b : P.patNode (bOf i) =
            .subtree (T.rankedChild hT v (skipIdx idx ⟨i.val, hi⟩)) := by
          have h1 := (P.tslpTree_succ_iff hT hNF a (bOf i) _).mp (hbSpec i).1
          have h2 : P.tslpChildPat hT hNF (P.patNode a) (P.patNode_mem a)
              ⟨i.val, lt_of_lt_of_le i.isLt
                (((tslpSignature σ).arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ =
              some (.subtree (T.rankedChild hT v (skipIdx idx ⟨i.val, hi⟩))) := by
            have hcast : ∀ p (hp : p ∈ P.patterns), p = .context v w →
                P.tslpChildPat hT hNF p hp ⟨i.val, lt_of_lt_of_le i.isLt
                    (((tslpSignature σ).arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ =
                  some (.subtree (T.rankedChild hT v (skipIdx idx ⟨i.val, hi⟩))) := by
              rintro _ hp rfl
              rw [P.tslpChildPat_type1_ctx hT hNF hp hbd' (idx := idx) hsw]; simp [hi]
            exact hcast _ _ hva
          exact Option.some.inj (h1.symm.trans h2)
        have hsb : (if (P.patNode (bOf i)).isContext then TslpSort.ctx else .term) =
            (tslpSignature σ).argSort f i := by rw [hpat_b, hsa]; rfl
        rw [harg_val i hsb, hcast_comp]
        have hcast_pv : ∀ (q : Pattern n)
            (hq : q = .subtree (T.rankedChild hT v (skipIdx idx ⟨i.val, hi⟩)))
            (hs : (if q.isContext then TslpSort.ctx else .term) = .term),
            SortedCircuit.castSort (freeTermContextAlgebra σ) hs (patValue hT q) =
              T.subtermAt hT (T.rankedChild hT v (skipIdx idx ⟨i.val, hi⟩)) := by
          rintro _ rfl _; rfl
        exact hcast_pv _ hpat_b _
      · -- Type 2 `.subtree v` = `sub((v, u), u)`
        have hbd' : P.boundary (.subtree v) = ∅ := hva ▸ hbd
        have hdir' : P.directSubpats (.subtree v) = {.context v u, .subtree u} := hva ▸ hdir
        have hf_eq : f = .sub := by
          dsimp only [f]
          have hcast : ∀ p (hp : p ∈ P.patterns), p = .subtree v →
              P.tslpOpOf hT hNF p hp = .sub := by
            rintro _ hp rfl; exact P.tslpOpOf_type2_sub hT hNF hp hbd'
          exact hcast _ _ hva
        have hpa : T.ProperAnc v u := by
          have hdir_vu : P.DirectSubpat (.context v u) (.subtree v) :=
            P.mem_directSubpats.mp (by rw [hdir']; simp)
          exact P.all_valid _ hdir_vu.1
        have hstep_gen : ∀ (p : Pattern n) (_hp : p = .subtree v)
            (g : TslpOp σ) (hg : g = .sub)
            (hso : (tslpSignature σ).outSort g = if p.isContext then .ctx else .term)
            (args : ∀ i : Fin ((tslpSignature σ).arity g),
              (freeTermContextAlgebra σ).Carrier ((tslpSignature σ).argSort g i))
            (_h0 : ∀ (i0 : Fin ((tslpSignature σ).arity g)) (_hi0 : i0.val = 0)
              (hs0 : (tslpSignature σ).argSort g i0 = .ctx),
              SortedCircuit.castSort (freeTermContextAlgebra σ) hs0 (args i0) = T.contextAt hT v u)
            (_h1 : ∀ (i1 : Fin ((tslpSignature σ).arity g)) (_hi1 : i1.val = 1)
              (hs1 : (tslpSignature σ).argSort g i1 = .term),
              SortedCircuit.castSort (freeTermContextAlgebra σ) hs1 (args i1) = T.subtermAt hT u),
            SortedCircuit.castSort (freeTermContextAlgebra σ) hso
              ((freeTermContextAlgebra σ).evalOp g args) = patValue hT p := by
          rintro _ rfl _ rfl hso args h0 h1
          have hv0 : args ⟨0, Nat.zero_lt_two⟩ = T.contextAt hT v u :=
            h0 ⟨0, Nat.zero_lt_two⟩ rfl rfl
          have hv1 : args ⟨1, Nat.one_lt_two⟩ = T.subtermAt hT u :=
            h1 ⟨1, Nat.one_lt_two⟩ rfl rfl
          simp only [patValue, freeTermContextAlgebra_evalOp_sub]
          rw [hv0, hv1, T.contextAt_substTerm hT hpa]; rfl
        refine hstep_gen (P.patNode a) hva f hf_eq _ _ ?_ ?_
        · intro i0 hi0 hs0
          have hpat_b : P.patNode (bOf i0) = .context v u := by
            have h1 := (P.tslpTree_succ_iff hT hNF a (bOf i0) _).mp (hbSpec i0).1
            have h2 : P.tslpChildPat hT hNF (P.patNode a) (P.patNode_mem a)
                ⟨i0.val, lt_of_lt_of_le i0.isLt
                  (((tslpSignature σ).arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ =
                some (.context v u) := by
              have hcast : ∀ p (hp : p ∈ P.patterns), p = .subtree v →
                  P.tslpChildPat hT hNF p hp ⟨i0.val, lt_of_lt_of_le i0.isLt
                      (((tslpSignature σ).arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ =
                    some (.context v u) := by
                rintro _ hp rfl
                rw [P.tslpChildPat_type2_sub hT hNF hp hbd' hdir']; simp [hi0]
              exact hcast _ _ hva
            exact Option.some.inj (h1.symm.trans h2)
          have hsb : (if (P.patNode (bOf i0)).isContext then TslpSort.ctx else .term) =
              (tslpSignature σ).argSort f i0 := by rw [hpat_b, hs0]; rfl
          rw [harg_val i0 hsb, hcast_comp]
          have hcast_pv : ∀ (q : Pattern n) (hq : q = .context v u)
              (hs : (if q.isContext then TslpSort.ctx else .term) = .ctx),
              SortedCircuit.castSort (freeTermContextAlgebra σ) hs (patValue hT q) =
                T.contextAt hT v u := by rintro _ rfl _; rfl
          exact hcast_pv _ hpat_b _
        · intro i1 hi1 hs1
          have hpat_b : P.patNode (bOf i1) = .subtree u := by
            have h1 := (P.tslpTree_succ_iff hT hNF a (bOf i1) _).mp (hbSpec i1).1
            have h2 : P.tslpChildPat hT hNF (P.patNode a) (P.patNode_mem a)
                ⟨i1.val, lt_of_lt_of_le i1.isLt
                  (((tslpSignature σ).arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ =
                some (.subtree u) := by
              have hcast : ∀ p (hp : p ∈ P.patterns), p = .subtree v →
                  P.tslpChildPat hT hNF p hp ⟨i1.val, lt_of_lt_of_le i1.isLt
                      (((tslpSignature σ).arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ =
                    some (.subtree u) := by
                rintro _ hp rfl
                rw [P.tslpChildPat_type2_sub hT hNF hp hbd' hdir']; simp [hi1]
              exact hcast _ _ hva
            exact Option.some.inj (h1.symm.trans h2)
          have hsb : (if (P.patNode (bOf i1)).isContext then TslpSort.ctx else .term) =
              (tslpSignature σ).argSort f i1 := by rw [hpat_b, hs1]; rfl
          rw [harg_val i1 hsb, hcast_comp]
          have hcast_pv : ∀ (q : Pattern n) (hq : q = .subtree u)
              (hs : (if q.isContext then TslpSort.ctx else .term) = .term),
              SortedCircuit.castSort (freeTermContextAlgebra σ) hs (patValue hT q) =
                T.subtermAt hT u := by rintro _ rfl _; rfl
          exact hcast_pv _ hpat_b _
      · -- Type 2 `.context v w` = `comp((v, u), (u, w))`
        have hbd' : P.boundary (.context v w) = ∅ := hva ▸ hbd
        have hdir' : P.directSubpats (.context v w) = {.context v u, .context u w} := hva ▸ hdir
        have hf_eq : f = .comp := by
          dsimp only [f]
          have hcast : ∀ p (hp : p ∈ P.patterns), p = .context v w →
              P.tslpOpOf hT hNF p hp = .comp := by
            rintro _ hp rfl; exact P.tslpOpOf_type2_ctx hT hNF hp hbd'
          exact hcast _ _ hva
        have hpa1 : T.ProperAnc v u := P.all_valid _ h1.1
        have hpa2 : T.ProperAnc u w := P.all_valid _ h2.1
        have hstep_gen : ∀ (p : Pattern n) (_hp : p = .context v w)
            (g : TslpOp σ) (hg : g = .comp)
            (hso : (tslpSignature σ).outSort g = if p.isContext then .ctx else .term)
            (args : ∀ i : Fin ((tslpSignature σ).arity g),
              (freeTermContextAlgebra σ).Carrier ((tslpSignature σ).argSort g i))
            (_h0 : ∀ (i0 : Fin ((tslpSignature σ).arity g)) (_hi0 : i0.val = 0)
              (hs0 : (tslpSignature σ).argSort g i0 = .ctx),
              SortedCircuit.castSort (freeTermContextAlgebra σ) hs0 (args i0) = T.contextAt hT v u)
            (_h1 : ∀ (i1 : Fin ((tslpSignature σ).arity g)) (_hi1 : i1.val = 1)
              (hs1 : (tslpSignature σ).argSort g i1 = .ctx),
              SortedCircuit.castSort (freeTermContextAlgebra σ) hs1 (args i1) = T.contextAt hT u w),
            SortedCircuit.castSort (freeTermContextAlgebra σ) hso
              ((freeTermContextAlgebra σ).evalOp g args) = patValue hT p := by
          rintro _ rfl _ rfl hso args h0 h1
          have hv0 : args ⟨0, Nat.zero_lt_two⟩ = T.contextAt hT v u :=
            h0 ⟨0, Nat.zero_lt_two⟩ rfl rfl
          have hv1 : args ⟨1, Nat.one_lt_two⟩ = T.contextAt hT u w :=
            h1 ⟨1, Nat.one_lt_two⟩ rfl rfl
          simp only [patValue, freeTermContextAlgebra_evalOp_comp]
          rw [hv0, hv1, T.contextAt_comp hT hpa1 hpa2]; rfl
        refine hstep_gen (P.patNode a) hva f hf_eq _ _ ?_ ?_
        · intro i0 hi0 hs0
          have hpat_b : P.patNode (bOf i0) = .context v u := by
            have h1' := (P.tslpTree_succ_iff hT hNF a (bOf i0) _).mp (hbSpec i0).1
            have h2' : P.tslpChildPat hT hNF (P.patNode a) (P.patNode_mem a)
                ⟨i0.val, lt_of_lt_of_le i0.isLt
                  (((tslpSignature σ).arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ =
                some (.context v u) := by
              have hcast : ∀ p (hp : p ∈ P.patterns), p = .context v w →
                  P.tslpChildPat hT hNF p hp ⟨i0.val, lt_of_lt_of_le i0.isLt
                      (((tslpSignature σ).arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ =
                    some (.context v u) := by
                rintro _ hp rfl
                rw [P.tslpChildPat_type2_ctx hT hNF hp hbd' hdir']; simp [hi0]
              exact hcast _ _ hva
            exact Option.some.inj (h1'.symm.trans h2')
          have hsb : (if (P.patNode (bOf i0)).isContext then TslpSort.ctx else .term) =
              (tslpSignature σ).argSort f i0 := by rw [hpat_b, hs0]; rfl
          rw [harg_val i0 hsb, hcast_comp]
          have hcast_pv : ∀ (q : Pattern n) (hq : q = .context v u)
              (hs : (if q.isContext then TslpSort.ctx else .term) = .ctx),
              SortedCircuit.castSort (freeTermContextAlgebra σ) hs (patValue hT q) =
                T.contextAt hT v u := by rintro _ rfl _; rfl
          exact hcast_pv _ hpat_b _
        · intro i1 hi1 hs1
          have hpat_b : P.patNode (bOf i1) = .context u w := by
            have h1' := (P.tslpTree_succ_iff hT hNF a (bOf i1) _).mp (hbSpec i1).1
            have h2' : P.tslpChildPat hT hNF (P.patNode a) (P.patNode_mem a)
                ⟨i1.val, lt_of_lt_of_le i1.isLt
                  (((tslpSignature σ).arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ =
                some (.context u w) := by
              have hcast : ∀ p (hp : p ∈ P.patterns), p = .context v w →
                  P.tslpChildPat hT hNF p hp ⟨i1.val, lt_of_lt_of_le i1.isLt
                      (((tslpSignature σ).arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ =
                    some (.context u w) := by
                rintro _ hp rfl
                rw [P.tslpChildPat_type2_ctx hT hNF hp hbd' hdir']; simp [hi1]
              exact hcast _ _ hva
            exact Option.some.inj (h1'.symm.trans h2')
          have hsb : (if (P.patNode (bOf i1)).isContext then TslpSort.ctx else .term) =
              (tslpSignature σ).argSort f i1 := by rw [hpat_b, hs1]; rfl
          rw [harg_val i1 hsb, hcast_comp]
          have hcast_pv : ∀ (q : Pattern n) (hq : q = .context u w)
              (hs : (if q.isContext then TslpSort.ctx else .term) = .ctx),
              SortedCircuit.castSort (freeTermContextAlgebra σ) hs (patValue hT q) =
                T.contextAt hT u w := by rintro _ rfl _; rfl
          exact hcast_pv _ hpat_b _

/-- The `NormalFormTSLP σ` built from a normal-form hierarchical definition of `T` evaluates to
the exact root term `T.subtermAt hT T.root`. -/
theorem tslpOfNormalForm_evalTerm (P : HierarchicalDef T)
    (hT : IsRankedTermTree σ T) (hNF : P.IsNormalForm) [Nonempty (Term σ)] :
    (P.tslpOfNormalForm hT hNF).evalTerm = T.subtermAt hT T.root := by
  have h := P.tslpOfNormalForm_evalGate hT hNF (P.patIdx P.root_mem)
  have hrt : P.patNode (P.patIdx P.root_mem) = .subtree T.root := P.patNode_patIdx P.root_mem
  have hout : (P.tslpOfNormalForm hT hNF).circuit.out =
      (P.tslpTree hT hNF).minDagIdx (P.patIdx P.root_mem) := by
    unfold tslpOfNormalForm; dsimp only; rw [P.tslpTree_root]
  have hgen : ∀ (p : Pattern n) (_hp : p = .subtree T.root)
      (v₁ v₂ : Fin (P.tslpOfNormalForm hT hNF).circuit.size) (_hv : v₁ = v₂)
      (h1 : (P.tslpOfNormalForm hT hNF).circuit.gateSort v₁ = if p.isContext then .ctx else .term)
      (h2 : (P.tslpOfNormalForm hT hNF).circuit.gateSort v₂ = .term),
      SortedCircuit.castSort (freeTermContextAlgebra σ) h1
        ((P.tslpOfNormalForm hT hNF).circuit.evalGate (freeTermContextAlgebra σ) v₁) =
        patValue hT p →
      SortedCircuit.castSort (freeTermContextAlgebra σ) h2
        ((P.tslpOfNormalForm hT hNF).circuit.evalGate (freeTermContextAlgebra σ) v₂) =
        T.subtermAt hT T.root := by
    rintro _ rfl _ _ rfl h1 h2 heq; exact heq
  have hcast_eq : SortedCircuit.castSort (freeTermContextAlgebra σ)
      (P.tslpOfNormalForm hT hNF).out_sort
      ((P.tslpOfNormalForm hT hNF).circuit.eval (freeTermContextAlgebra σ)) =
      T.subtermAt hT T.root := by
    rw [SortedCircuit.eval_eq_evalGate]
    exact hgen _ hrt _ _ hout.symm _ (P.tslpOfNormalForm hT hNF).out_sort h
  let 𝒜 : Algebra σ := { Carrier := Term σ, evalSym := Term.node }
  have heval_id : ∀ s : Term σ, s.eval 𝒜 = s := by
    intro s
    induction s with
    | node f args ih => simp only [Term.eval_node, 𝒜]; congr 1; funext i; exact ih i
  have h1 := (P.tslpOfNormalForm hT hNF).eval_linearFuncAlgebra 𝒜
  have h2 := SortedCircuit.map_castSort (tslpEvalHom 𝒜) (P.tslpOfNormalForm hT hNF).out_sort
    ((P.tslpOfNormalForm hT hNF).circuit.eval (freeTermContextAlgebra σ))
  rw [(P.tslpOfNormalForm hT hNF).circuit.map_eval (tslpEvalHom 𝒜)] at h2
  let s : Term σ := SortedCircuit.castSort (freeTermContextAlgebra σ)
    (P.tslpOfNormalForm hT hNF).out_sort
    ((P.tslpOfNormalForm hT hNF).circuit.eval (freeTermContextAlgebra σ))
  have h3 : (P.tslpOfNormalForm hT hNF).evalTerm.eval 𝒜 = s.eval 𝒜 := h1.symm.trans h2.symm
  exact (heval_id _).symm.trans (h3.trans ((heval_id s).trans hcast_eq))

end HierarchicalDef

end TSLPCompaction

end Papers.arxiv_1704_08705
