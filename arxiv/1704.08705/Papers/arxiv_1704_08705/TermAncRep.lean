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

public import Papers.arxiv_1704_08705.TermTokens
public import Papers.arxiv_1704_08705.FOMInterp
import Mathlib.Tactic.Linarith

/-!
# Term Strings and Ancestor Representations of Trees (Lemma 3.1)

Formalizes Lemma 3.1 (`lem:term-anc` of `arXiv:1704.08705`, citing [EJT12, Lemma 4.1]): both
directions of the conversion between a parenthesized term string and its labelled ordered tree in
ancestor representation are FOM-computable.

* Forward direction (`termWordToAncInterp`, `termWord_to_anc_fomComputable`): a `1`-dimensional FOM
  interpretation selecting operator token positions and defining `Anc` via parenthesis-balance
  counting (`countEq1`), child edges via covering, and ordered edges `E_d` via sibling counting.
* Reverse direction (`ancToTermWordInterp`, `anc_to_termWord_fomComputable`): a `3`-dimensional FOM
  interpretation working on **any** node ordering of a ranked tree isomorphic to `t.toTree`,
  enumerating `(node, slot)` token events in exact linear token order via `countEq 3`.
* Single-sorted `Term σ` specializations (`Term.toSortedTerm`, `term_to_anc_fomComputable`,
  `anc_to_term_fomComputable`).
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure
open Cslib.Logic.WordMSO (wordLanguage wordStructure WordRel)
open Cslib.Logic.FO.Ordered (lexEquiv lexRank lexRank_apply lexRank_lt)

private theorem mapOfPos_eq_of_eq {L L' : FirstOrder.Language} [L'.IsRelational] {k : ℕ}
    (I : FOMInterp L L' k) {M₁ M₂ : OrderedStruct L} (h : M₁ = M₂)
    (h1 : 0 < I.card M₁) (h2 : 0 < I.card M₂) :
    I.mapOfPos M₁ h1 = I.mapOfPos M₂ h2 := by
  subst h; rfl

private theorem realize_wordLetter {A : Type*} (w : List A) {α : Type} (a : A) (x : α)
    (v : α → Fin w.length) :
    (FOMFormula.inputRel (L := wordLanguage A) (WordRel.letter a) fun _ => x).Realize
      (inst := wordStructure w) v ↔
      w[(v x).val] = a := by
  let _ := wordStructure w
  exact (FOMFormula.realize_inputRel (L := wordLanguage A) (WordRel.letter a)
    (fun _ => x) v).trans (wordStructure.relMap_letterSymb w a (fun _ => v x))

private theorem realize_treeEdge {k n : ℕ} {A : Type*} (T : KOrderedTree k A n)
    {α : Type} (d : Fin k) (u v : α) (env : α → Fin n) :
    (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.edge d)
      (fun i : Fin 2 => if i.val = 0 then u else v)).Realize (inst := T.toAncStructure) env ↔
      T.succ (env u) d = some (env v) := by
  let _ := T.toAncStructure
  exact FOMFormula.realize_inputRel (L := treeAncLanguage k A) (TreeAncRel.edge d)
    (fun i : Fin 2 => if i.val = 0 then u else v) env

private theorem realize_treeLabel {k n : ℕ} {A : Type*} (T : KOrderedTree k A n)
    {α : Type} (a : A) (u : α) (env : α → Fin n) :
    (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.label a)
      fun _ => u).Realize (inst := T.toAncStructure) env ↔ T.label (env u) a := by
  let _ := T.toAncStructure
  exact FOMFormula.realize_inputRel (L := treeAncLanguage k A) (TreeAncRel.label a)
    (fun _ => u) env

private theorem realize_treeAnc {k n : ℕ} {A : Type*} (T : KOrderedTree k A n)
    {α : Type} (u v : α) (env : α → Fin n) :
    (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
      (fun i : Fin 2 => if i.val = 0 then u else v)).Realize (inst := T.toAncStructure) env ↔
      T.Anc (env u) (env v) := by
  let _ := T.toAncStructure
  exact FOMFormula.realize_inputRel (L := treeAncLanguage k A) TreeAncRel.anc
    (fun i : Fin 2 => if i.val = 0 then u else v) env

namespace SortedTerm

variable {S : Type*} [Fintype S] [DecidableEq S]

/-! ### Lemma 3.1 (Forward): Parenthesized term word `→` Ancestor tree in FOM -/

section TermWordToAnc

variable (σ : SortedSignature S)

/-- Formula expressing that `x` carries some operator symbol `.op f`. -/
private noncomputable def isOpPosFOM {α : Type} (x : α) :
    FOMFormula (wordLanguage (SortedTermToken σ)) α :=
  FOMFormula.iOr fun f : σ.Op =>
    FOMFormula.inputRel (L := wordLanguage (SortedTermToken σ)) (WordRel.letter (.op f)) fun _ => x

private theorem realize_isOpPosFOM (w : List (SortedTermToken σ))
    {α : Type} (x : α) (v : α → Fin w.length) :
    (isOpPosFOM σ x).Realize (inst := wordStructure w) v ↔ ∃ f : σ.Op, w[(v x).val] = .op f := by
  let _ := wordStructure w
  simp only [isOpPosFOM, FOMFormula.realize_iOr, realize_wordLetter]

/-- FOM formula expressing `tokCount w tok (v a) (v b) = (v c).val`. -/
private noncomputable def tokCountEqFOM {α : Type} (tok : SortedTermToken σ) (a b c : α) :
    FOMFormula (wordLanguage (SortedTermToken σ)) α :=
  FOMFormula.countEq1
    (FOMFormula.and (FOMFormula.le (some a) none)
      (FOMFormula.and (FOMFormula.le none (some b))
        (FOMFormula.inputRel (L := wordLanguage (SortedTermToken σ))
          (WordRel.letter tok) fun _ => none)))
    c

private theorem realize_tokCountEqFOM {w : List (SortedTermToken σ)} (hw : 0 < w.length)
    {α : Type} (tok : SortedTermToken σ) (a b c : α) (v : α → Fin w.length) :
    (tokCountEqFOM σ tok a b c).Realize (inst := wordStructure w) v ↔
      tokCount w tok (v a).val (v b).val = (v c).val := by
  let _ := wordStructure w
  classical
  rw [tokCountEqFOM, tokCount_eq_card, FOMFormula.realize_countEq1 hw]
  refine iff_of_eq (congrArg (· = (v c).val) (congrArg Finset.card ?_))
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, FOMFormula.realize_and,
    FOMFormula.realize_le, realize_wordLetter, Option.elim_some, Option.elim_none]
  rfl

/-- FOM formula expressing `tokCount w .lparen (v a) (v b) = tokCount w .rparen (v a) (v b)`. -/
private noncomputable def parenBalancedFOM {α : Type} (a b : α) :
    FOMFormula (wordLanguage (SortedTermToken σ)) α :=
  FOMFormula.ex (FOMFormula.and
    (tokCountEqFOM σ .lparen (some a) (some b) none)
    (tokCountEqFOM σ .rparen (some a) (some b) none))

/-- FOM formula expressing `tokCount w .rparen (v a) (v b) < tokCount w .lparen (v a) (v b)`. -/
private noncomputable def parenPosFOM {α : Type} (a b : α) :
    FOMFormula (wordLanguage (SortedTermToken σ)) α :=
  FOMFormula.ex (FOMFormula.ex (FOMFormula.and
    (tokCountEqFOM σ .rparen (some (some a)) (some (some b)) (some none))
    (FOMFormula.and
      (tokCountEqFOM σ .lparen (some (some a)) (some (some b)) none)
      (FOMFormula.lt (some none) none))))

private theorem tokCount_lparen_lt_length {s : S} (t : SortedTerm σ s) (a b : ℕ) :
    tokCount t.toTokens .lparen a b < t.toTokens.length := by
  have hw := t.toTokens_length_pos
  rw [tokCount_eq_card]
  have hne0 : (⟨0, hw⟩ : Fin t.toTokens.length) ∉
      Finset.univ.filter (fun r : Fin t.toTokens.length =>
        a ≤ r.val ∧ r.val ≤ b ∧ t.toTokens[r.val] = .lparen) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro _ _ htok0
    have hget0 := getElem_toTokens_symPos t ⟨0, t.size_pos⟩
    simp only [symPos_zero_val] at hget0; rw [hget0] at htok0; cases htok0
  have hss : (Finset.univ.filter fun r : Fin t.toTokens.length =>
      a ≤ r.val ∧ r.val ≤ b ∧ t.toTokens[r.val] = .lparen) ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h => by rw [h] at hne0; exact hne0 (Finset.mem_univ _)⟩
  simpa [Finset.card_univ] using Finset.card_lt_card hss

private theorem realize_parenBalancedFOM {s : S} (t : SortedTerm σ s)
    {α : Type} (a b : α) (env : α → Fin t.toTokens.length) :
    (parenBalancedFOM σ a b).Realize (inst := wordStructure t.toTokens) env ↔
      tokCount t.toTokens .lparen (env a).val (env b).val =
        tokCount t.toTokens .rparen (env a).val (env b).val := by
  let _ := wordStructure t.toTokens
  simp only [parenBalancedFOM, FOMFormula.realize_ex, FOMFormula.realize_and,
    realize_tokCountEqFOM σ t.toTokens_length_pos, Option.elim_some, Option.elim_none]
  exact ⟨fun ⟨_, hL, hR⟩ => hL.trans hR.symm,
    fun heq => ⟨⟨_, tokCount_lparen_lt_length σ t (env a).val (env b).val⟩, rfl, heq.symm⟩⟩

private theorem realize_parenPosFOM {s : S} (t : SortedTerm σ s)
    {α : Type} (a b : α) (env : α → Fin t.toTokens.length) :
    (parenPosFOM σ a b).Realize (inst := wordStructure t.toTokens) env ↔
      tokCount t.toTokens .rparen (env a).val (env b).val <
        tokCount t.toTokens .lparen (env a).val (env b).val := by
  let _ := wordStructure t.toTokens
  simp only [parenPosFOM, FOMFormula.realize_ex, FOMFormula.realize_and,
    realize_tokCountEqFOM σ t.toTokens_length_pos, FOMFormula.realize_lt,
    Option.elim_some, Option.elim_none]
  constructor
  · rintro ⟨cR, cL, hR, hL, hlt⟩; omega
  · intro hlt
    have hltL := tokCount_lparen_lt_length σ t (env a).val (env b).val
    exact ⟨⟨_, lt_trans hlt hltL⟩, ⟨_, hltL⟩, rfl, rfl, hlt⟩

/-- FOM formula defining the ancestor relation `u ⪯ v` on operator token positions of
`t.toTokens`. -/
private noncomputable def wordAncFOM {α : Type} (u v : α) :
    FOMFormula (wordLanguage (SortedTermToken σ)) α :=
  FOMFormula.or (FOMFormula.eq u v)
    (FOMFormula.and (FOMFormula.lt u v)
      (FOMFormula.ex (FOMFormula.and (FOMFormula.isSucc (some u) none)
        (FOMFormula.ex (FOMFormula.and (FOMFormula.lt (some (some v)) none)
          (FOMFormula.and (parenBalancedFOM σ (some none) none)
            (FOMFormula.all (FOMFormula.imp
              (FOMFormula.and (FOMFormula.le (some (some none)) none)
                (FOMFormula.lt none (some none)))
              (parenPosFOM σ (some (some none)) none)))))))))

/-- FOM formula defining proper ancestor `u ≺ v` on operator token positions. -/
private noncomputable def wordProperAncFOM {α : Type} (u v : α) :
    FOMFormula (wordLanguage (SortedTermToken σ)) α :=
  FOMFormula.and (wordAncFOM σ u v) (FOMFormula.not (FOMFormula.eq u v))

/-- FOM formula defining the parent-child relation on operator token positions. -/
private noncomputable def wordChildFOM {α : Type} (u v : α) :
    FOMFormula (wordLanguage (SortedTermToken σ)) α :=
  FOMFormula.and (wordProperAncFOM σ u v)
    (FOMFormula.not (FOMFormula.ex (FOMFormula.and (isOpPosFOM σ none)
      (FOMFormula.and (wordProperAncFOM σ (some u) none)
        (wordProperAncFOM σ none (some v))))))

/-- FOM formula defining the `d`-th edge relation `E_d(u, v)` on operator token positions. -/
private noncomputable def wordEdgeFOM {α : Type} (d : Fin σ.maxRank) (u v : α) :
    FOMFormula (wordLanguage (SortedTermToken σ)) α :=
  FOMFormula.and (wordChildFOM σ u v)
    (FOMFormula.ex (FOMFormula.and (FOMFormula.natEqFOM d.val none)
      (FOMFormula.countEq1
        (FOMFormula.and (isOpPosFOM σ none)
          (FOMFormula.and (wordChildFOM σ (some (some u)) none)
            (FOMFormula.lt none (some (some v)))))
        none)))

private theorem realize_wordAncFOM {s : S} (t : SortedTerm σ s)
    {α : Type} (u v : α) (env : α → Fin t.toTokens.length)
    (nu nv : Fin t.size) (hu : env u = t.symPos nu) (hv : env v = t.symPos nv) :
    (wordAncFOM σ u v).Realize (inst := wordStructure t.toTokens) env ↔ t.toTree.Anc nu nv := by
  let _ := wordStructure t.toTokens
  rw [anc_iff_symPos_in_span]
  unfold wordAncFOM
  simp only [FOMFormula.realize_or, FOMFormula.realize_eq, FOMFormula.realize_and,
    FOMFormula.realize_lt, FOMFormula.realize_ex, FOMFormula.realize_isSucc,
    FOMFormula.realize_all, FOMFormula.realize_imp, FOMFormula.realize_le,
    realize_parenBalancedFOM σ t, realize_parenPosFOM σ t,
    Option.elim_some, Option.elim_none, hu, hv]
  constructor
  · rintro (heq | ⟨hlt, p1, hp1, q, hvq, hbal, hpos⟩)
    · rw [heq]; exact ⟨le_rfl, by have := tokSpan_pos t nu; omega⟩
    · have hp1_lt_q : p1.val < q.val := by omega
      have hlp_cnt := hpos p1 ⟨le_rfl, hp1_lt_q⟩
      have hlp_tok : t.toTokens[p1.val]'p1.isLt = .lparen := by
        by_contra hne
        have hL0 : tokCount t.toTokens .lparen p1.val p1.val = 0 := by
          rw [tokCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro r _ ⟨h1, h2, ht⟩
          have hr : r = p1 := Fin.ext (by omega)
          subst hr; exact hne ht
        omega
      obtain ⟨w, har_w, hw_pos⟩ := exists_lparen_of_getElem t p1 hlp_tok
      have hw_eq : w = nu := (symPos_strictMono t).injective (Fin.ext (by omega))
      rw [hw_eq] at har_w
      obtain ⟨_, hq0_lt, hq0_bal, hq0_pos⟩ := toTokens_matchParen t nu har_w
      have hq_eq : q.val = (t.symPos nu).val + t.tokSpan nu - 1 := by
        rcases lt_trichotomy q.val ((t.symPos nu).val + t.tokSpan nu - 1) with hlt' | heq' | hgt'
        · have := hq0_pos q.val (by omega) hlt'
          rw [hp1] at this; omega
        · exact heq'
        · let q0f : Fin t.toTokens.length := ⟨(t.symPos nu).val + t.tokSpan nu - 1, hq0_lt⟩
          have hq0_val : q0f.val = (t.symPos nu).val + t.tokSpan nu - 1 := rfl
          have := hpos q0f ⟨Fin.le_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
          rw [hq0_val, ← hp1] at this; omega
      have hsp_pos := tokSpan_pos t nu
      omega
  · intro ⟨hle, hlt⟩
    by_cases heq : nu = nv
    · left; rw [heq]
    · right
      have hanc : t.toTree.Anc nu nv := (anc_iff_symPos_in_span t nu nv).mpr ⟨hle, hlt⟩
      have hprop : t.toTree.ProperAnc nu nv :=
        (Relation.reflTransGen_iff_eq_or_transGen.mp hanc).resolve_left (Ne.symm heq)
      obtain ⟨har, hp1_lt_v, hv_le⟩ := properAnc_symPos_bounds t hprop
      obtain ⟨hq_gt, hq_lt, hq_bal, hq_pos⟩ := toTokens_matchParen t nu har
      have hv_pos := tokSpan_pos t nv
      let qf : Fin t.toTokens.length := ⟨(t.symPos nu).val + t.tokSpan nu - 1, hq_lt⟩
      have hqf_val : qf.val = (t.symPos nu).val + t.tokSpan nu - 1 := rfl
      refine ⟨by omega, ⟨(t.symPos nu).val + 1, by omega⟩, rfl,
        qf, Fin.lt_def.mpr (by omega), hq_bal, ?_⟩
      intro r ⟨hr1, hrq⟩
      exact hq_pos r.val hr1 hrq

private theorem realize_wordProperAncFOM {s : S} (t : SortedTerm σ s)
    {α : Type} (u v : α) (env : α → Fin t.toTokens.length)
    (nu nv : Fin t.size) (hu : env u = t.symPos nu) (hv : env v = t.symPos nv) :
    (wordProperAncFOM σ u v).Realize (inst := wordStructure t.toTokens) env ↔
      t.toTree.ProperAnc nu nv := by
  let _ := wordStructure t.toTokens
  simp only [wordProperAncFOM, FOMFormula.realize_and, FOMFormula.realize_not,
    FOMFormula.realize_eq, realize_wordAncFOM σ t u v env nu nv hu hv, hu, hv,
    (symPos_strictMono t).injective.eq_iff]
  constructor
  · rintro ⟨hanc, hne⟩
    exact (Relation.reflTransGen_iff_eq_or_transGen.mp hanc).resolve_left (Ne.symm hne)
  · intro hp
    exact ⟨Relation.TransGen.to_reflTransGen hp, fun h => by subst h; exact t.toTree.acyclic nu hp⟩

private theorem realize_wordChildFOM {s : S} (t : SortedTerm σ s)
    {α : Type} (u v : α) (env : α → Fin t.toTokens.length)
    (nu nv : Fin t.size) (hu : env u = t.symPos nu) (hv : env v = t.symPos nv) :
    (wordChildFOM σ u v).Realize (inst := wordStructure t.toTokens) env ↔ t.toTree.Edge nu nv := by
  let _ := wordStructure t.toTokens
  rw [edge_iff_cover]
  simp only [wordChildFOM, FOMFormula.realize_and, FOMFormula.realize_not, FOMFormula.realize_ex,
    realize_wordProperAncFOM σ t u v env nu nv hu hv, realize_isOpPosFOM]
  refine and_congr_right fun _ => not_congr ⟨?_, ?_⟩
  · rintro ⟨z, ⟨g, hz⟩, huz, hzv⟩
    obtain ⟨nz, hnz⟩ := exists_symPos_of_op t z g hz
    have huz' := (realize_wordProperAncFOM σ t (some u) none (Option.elim · z env) nu nz hu
      hnz.symm).mp huz
    have hzv' := (realize_wordProperAncFOM σ t none (some v) (Option.elim · z env) nz nv hnz.symm
      hv).mp hzv
    exact ⟨nz, huz', hzv'⟩
  · rintro ⟨nz, huz, hzv⟩
    refine ⟨t.symPos nz, ⟨t.nodeOp nz, getElem_toTokens_symPos t nz⟩, ?_, ?_⟩
    · exact (realize_wordProperAncFOM σ t (some u) none (Option.elim · (t.symPos nz) env) nu nz hu
        rfl).mpr huz
    · exact (realize_wordProperAncFOM σ t none (some v) (Option.elim · (t.symPos nz) env) nz nv rfl
        hv).mpr hzv

private theorem realize_wordEdgeFOM {s : S} (t : SortedTerm σ s) (d : Fin σ.maxRank)
    {α : Type} (u v : α) (env : α → Fin t.toTokens.length)
    (nu nv : Fin t.size) (hu : env u = t.symPos nu) (hv : env v = t.symPos nv) :
    (wordEdgeFOM σ d u v).Realize (inst := wordStructure t.toTokens) env ↔
      t.nodeSucc nu d = some nv := by
  let _ := wordStructure t.toTokens
  classical
  rw [nodeSucc_eq_iff_card_lt]
  simp only [wordEdgeFOM, FOMFormula.realize_and, FOMFormula.realize_ex,
    realize_wordChildFOM σ t u v env nu nv hu hv,
    FOMFormula.realize_natEqFOM t.toTokens_length_pos,
    FOMFormula.realize_countEq1 t.toTokens_length_pos, Option.elim_none]
  refine and_congr_right fun _ => ?_
  have hcard_eq :
      (Finset.univ.filter fun z : Fin t.toTokens.length =>
        (FOMFormula.and (isOpPosFOM σ none)
          (FOMFormula.and (wordChildFOM σ (some (some u)) none)
            (FOMFormula.lt none (some (some v))))).Realize
          (Option.elim · z (Option.elim · (⟨0, t.toTokens_length_pos⟩ : Fin t.toTokens.length)
            env))).card =
      (Finset.univ.filter fun w : Fin t.size =>
        (∃ d' : Fin σ.maxRank, t.nodeSucc nu d' = some w) ∧
          (t.symPos w).val < (t.symPos nv).val).card := by
    refine Finset.card_bij (fun z hz =>
        let hz' := (Finset.mem_filter.mp hz).2
        Classical.choose (by
          simp only [FOMFormula.realize_and, realize_isOpPosFOM, Option.elim_none] at hz'
          obtain ⟨g, hg⟩ := hz'.1
          exact exists_symPos_of_op t z g hg))
      (fun z hz => by
        have hz' := (Finset.mem_filter.mp hz).2
        simp only [FOMFormula.realize_and, realize_isOpPosFOM, FOMFormula.realize_lt,
          Option.elim_none, Option.elim_some, hv] at hz'
        have hex : ∃ w : Fin t.size, t.symPos w = z := by
          obtain ⟨g, hg⟩ := hz'.1; exact exists_symPos_of_op t z g hg
        set w := Classical.choose hex
        have hw : t.symPos w = z := Classical.choose_spec hex
        have hch := (realize_wordChildFOM σ t (some (some u)) none
          (Option.elim · z (Option.elim · ⟨0, t.toTokens_length_pos⟩ env)) nu w hu hw.symm).mp
          hz'.2.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (toTree_edge t nu w).mp hch,
          hw.symm ▸ hz'.2.2⟩)
      (fun z₁ hz₁ z₂ hz₂ h => by
        have h1 : t.symPos _ = z₁ := Classical.choose_spec (by
          have hz' := (Finset.mem_filter.mp hz₁).2
          simp only [FOMFormula.realize_and, realize_isOpPosFOM, Option.elim_none] at hz'
          obtain ⟨g, hg⟩ := hz'.1; exact exists_symPos_of_op t z₁ g hg)
        have h2 : t.symPos _ = z₂ := Classical.choose_spec (by
          have hz' := (Finset.mem_filter.mp hz₂).2
          simp only [FOMFormula.realize_and, realize_isOpPosFOM, Option.elim_none] at hz'
          obtain ⟨g, hg⟩ := hz'.1; exact exists_symPos_of_op t z₂ g hg)
        rw [← h1, ← h2, h])
      (fun w hw => by
        have hw' := (Finset.mem_filter.mp hw).2
        refine ⟨t.symPos w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp only [FOMFormula.realize_and, realize_isOpPosFOM, FOMFormula.realize_lt,
            Option.elim_none, Option.elim_some, hv]
          refine ⟨⟨t.nodeOp w, getElem_toTokens_symPos t w⟩, ?_, hw'.2⟩
          exact (realize_wordChildFOM σ t (some (some u)) none
            (Option.elim · (t.symPos w) (Option.elim · ⟨0, t.toTokens_length_pos⟩ env)) nu w
            hu rfl).mpr ((toTree_edge t nu w).mpr hw'.1)
        · have hspec : t.symPos _ = t.symPos w := Classical.choose_spec
            (exists_symPos_of_op t (t.symPos w) (t.nodeOp w) (getElem_toTokens_symPos t w))
          exact (symPos_strictMono t).injective hspec)
  have hsame_c : ∀ c : Fin t.toTokens.length,
      (Finset.univ.filter fun z : Fin t.toTokens.length =>
        (FOMFormula.and (isOpPosFOM σ none)
          (FOMFormula.and (wordChildFOM σ (some (some u)) none)
            (FOMFormula.lt none (some (some v))))).Realize
          (Option.elim · z (Option.elim · c env))).card =
      (Finset.univ.filter fun w : Fin t.size =>
        (∃ d' : Fin σ.maxRank, t.nodeSucc nu d' = some w) ∧
          (t.symPos w).val < (t.symPos nv).val).card := fun c => by
    rw [← hcard_eq]
    congr 1; ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, FOMFormula.realize_and,
      realize_isOpPosFOM, FOMFormula.realize_lt, Option.elim_none, Option.elim_some]
    refine and_congr_right fun hz => and_congr_left fun _ => ?_
    obtain ⟨g, hg⟩ := hz
    obtain ⟨nw, hnw⟩ := exists_symPos_of_op t z g hg
    rw [realize_wordChildFOM σ t (some (some u)) none _ nu nw hu hnw.symm,
      realize_wordChildFOM σ t (some (some u)) none _ nu nw hu hnw.symm]
  constructor
  · rintro ⟨c, hc1, hc2⟩
    have hc2' : (Finset.univ.filter fun w : Fin t.size =>
        (∃ d' : Fin σ.maxRank, t.nodeSucc nu d' = some w) ∧
          (t.symPos w).val < (t.symPos nv).val).card = c.val := by
      rw [← hsame_c c]
      convert hc2 using 2; ext z; simp only [FOMFormula.realize_and]
    omega
  · intro hcard
    have hd_lt : d.val < t.toTokens.length := by
      have hcard_lt : (Finset.univ.filter fun w : Fin t.size =>
          (∃ d' : Fin σ.maxRank, t.nodeSucc nu d' = some w) ∧
            (t.symPos w).val < (t.symPos nv).val).card < t.size := by
        have hnv : nv ∉ Finset.univ.filter fun w : Fin t.size =>
            (∃ d' : Fin σ.maxRank, t.nodeSucc nu d' = some w) ∧
              (t.symPos w).val < (t.symPos nv).val := by simp
        have hss : (Finset.univ.filter fun w : Fin t.size =>
            (∃ d' : Fin σ.maxRank, t.nodeSucc nu d' = some w) ∧
              (t.symPos w).val < (t.symPos nv).val) ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ _, fun h => by rw [h] at hnv; exact hnv (Finset.mem_univ _)⟩
        simpa [Finset.card_univ] using Finset.card_lt_card hss
      exact lt_of_lt_of_le (hcard ▸ hcard_lt) (size_le_toTokens_length t)
    refine ⟨⟨d.val, hd_lt⟩, rfl, ?_⟩
    convert (hsame_c ⟨d.val, hd_lt⟩).trans hcard using 2; ext z; simp only [FOMFormula.realize_and]

/-- `1`-dimensional FOM interpretation mapping a parenthesized term word `t.toTokens` to its
ordered tree `t.toTree` in ancestor representation. -/
noncomputable def termWordToAncInterp :
    FOMInterp (wordLanguage (SortedTermToken σ)) (treeAncLanguage σ.maxRank σ.Op) 1 where
  domain := isOpPosFOM σ 0
  rel {r} R := match r, R with
    | _, .edge d => wordEdgeFOM σ d (0, 0) (1, 0)
    | _, .label f =>
        FOMFormula.inputRel (L := wordLanguage (SortedTermToken σ))
          (WordRel.letter (.op f)) fun _ => (0, 0)
    | _, .anc => wordAncFOM σ (0, 0) (1, 0)

theorem termWordToAncInterp_map {s : S} (t : SortedTerm σ s) :
    ∃ hpos : 0 < (termWordToAncInterp σ).card t.toWordOrderedStruct,
      (termWordToAncInterp σ).mapOfPos t.toWordOrderedStruct hpos = t.toAncOrderedStruct := by
  have hunrank : ∃ h : (termWordToAncInterp σ).card t.toWordOrderedStruct = t.size,
      ∀ i, (termWordToAncInterp σ).unrank t.toWordOrderedStruct i =
        fun _ => t.symPos (Fin.cast h i) := by
    refine FOMInterp.unrank_eq_of_strictMono (M := t.toWordOrderedStruct) (fun v _ => t.symPos v)
      ?_ ?_ ?_
    · intro v
      change (let _ := wordStructure t.toTokens; (isOpPosFOM σ 0).Realize fun _ => t.symPos v)
      rw [realize_isOpPosFOM]
      exact ⟨t.nodeOp v, getElem_toTokens_symPos t v⟩
    · intro x hx
      let _ := wordStructure t.toTokens
      obtain ⟨g, hg⟩ := (realize_isOpPosFOM σ t.toTokens 0 x).mp hx
      obtain ⟨v, hv⟩ := exists_symPos_of_op t (x 0) g hg
      exact ⟨v, funext fun i => Subsingleton.elim i 0 ▸ hv⟩
    · intro u v huv
      have hlr : ∀ a : Fin t.toTokens.length, lexRank (fun _ : Fin 1 => a) = a.val := fun a => by
        simp [lexRank_apply]
      change lexRank (fun _ : Fin 1 => t.symPos u) < lexRank (fun _ : Fin 1 => t.symPos v)
      rw [hlr, hlr]
      exact Fin.lt_def.mp (symPos_strictMono t huv)
  obtain ⟨hc, hu⟩ := hunrank
  refine ⟨hc.symm ▸ t.size_pos, OrderedStruct.ext hc fun {r} R x => ?_⟩
  let _ : (wordLanguage (SortedTermToken σ)).Structure (Fin t.toWordOrderedStruct.size) :=
    wordStructure t.toTokens
  have hux : ∀ j : Fin r,
      (termWordToAncInterp σ).unrank t.toWordOrderedStruct (x j) 0 =
        t.symPos (Fin.cast hc (x j)) := fun j => congrFun (hu (x j)) 0
  cases R with
  | edge d =>
      change (wordEdgeFOM σ d (0, 0) (1, 0)).Realize
          (fun p => (termWordToAncInterp σ).unrank t.toWordOrderedStruct (x p.1) p.2) ↔
        t.toTree.succ (Fin.cast hc (x 0)) d = some (Fin.cast hc (x 1))
      rw [toTree_succ]
      exact realize_wordEdgeFOM σ t d (0, 0) (1, 0) _ (Fin.cast hc (x 0)) (Fin.cast hc (x 1))
        (hux 0) (hux 1)
  | label f =>
      change (FOMFormula.inputRel (L := wordLanguage (SortedTermToken σ))
          (WordRel.letter (.op f)) fun _ => (0, 0)).Realize
          (fun p => (termWordToAncInterp σ).unrank t.toWordOrderedStruct (x p.1) p.2) ↔
        t.toTree.label (Fin.cast hc (x 0)) f
      rw [toTree_label]
      exact (realize_wordLetter t.toTokens (.op f) (0, 0) _).trans (by
        simp only [hux 0, getElem_toTokens_symPos, SortedTermToken.op.injEq])
  | anc =>
      change (wordAncFOM σ (0, 0) (1, 0)).Realize
          (fun p => (termWordToAncInterp σ).unrank t.toWordOrderedStruct (x p.1) p.2) ↔
        t.toTree.Anc (Fin.cast hc (x 0)) (Fin.cast hc (x 1))
      exact realize_wordAncFOM σ t (0, 0) (1, 0) _ (Fin.cast hc (x 0)) (Fin.cast hc (x 1))
        (hux 0) (hux 1)

/-- **Lemma 3.1 (Forward, `lem:term-anc`)**: Transforming a parenthesized sorted term string into
its labelled ordered tree in ancestor representation is FOM-computable. -/
theorem termWord_to_anc_fomComputable (s : S) :
    FOMComputableOn
      (fun M : OrderedStruct (wordLanguage (SortedTermToken σ)) =>
        ∃ t : SortedTerm σ s, M = t.toWordOrderedStruct)
      (fun _M hM => (Classical.choose hM).toAncOrderedStruct) := by
  refine FOMComputableOn.of_interp (termWordToAncInterp σ)
    (fun M hM => by
      have heq := Classical.choose_spec hM
      rw [heq]; exact (termWordToAncInterp_map σ (Classical.choose hM)).1)
    (fun M hM => by
      have heq := Classical.choose_spec hM
      obtain ⟨hpos, hm⟩ := termWordToAncInterp_map σ (Classical.choose hM)
      exact (mapOfPos_eq_of_eq (termWordToAncInterp σ) heq _ hpos).trans hm)

end TermWordToAnc

/-! ### Lemma 3.1 (Reverse): Ancestor tree `→` Parenthesized term word in FOM -/

section AncToTermWord

variable (σ : SortedSignature S)

/-- Slot predicates encoding `slot ∈ {0, 1, 2}` as pairs `(a, b) ∈ {(0, 0), (0, 1), (1, 0)}`. -/
private noncomputable def isSlot0 {α : Type} (a b : α) :
    FOMFormula (treeAncLanguage σ.maxRank σ.Op) α :=
  FOMFormula.and (FOMFormula.isZero a) (FOMFormula.isZero b)

private noncomputable def isSlot1 {α : Type} (a b : α) :
    FOMFormula (treeAncLanguage σ.maxRank σ.Op) α :=
  FOMFormula.and (FOMFormula.isZero a) (FOMFormula.isOne b)

private noncomputable def isSlot2 {α : Type} (a b : α) :
    FOMFormula (treeAncLanguage σ.maxRank σ.Op) α :=
  FOMFormula.and (FOMFormula.isOne a) (FOMFormula.isZero b)

/-- Formula expressing that node `u` is labelled by an operator of positive arity. -/
private noncomputable def hasPosArityFOM {α : Type} (u : α) :
    FOMFormula (treeAncLanguage σ.maxRank σ.Op) α :=
  FOMFormula.iOr fun f : σ.Op =>
    if 0 < σ.arity f then
      FOMFormula.inputRel (L := treeAncLanguage σ.maxRank σ.Op) (TreeAncRel.label f) fun _ => u
    else FOMFormula.bot

/-- Active token-event predicate on a `3`-tuple `(v, a, b)`. -/
private noncomputable def isActiveEventFOM {α : Type} (v a b : α) :
    FOMFormula (treeAncLanguage σ.maxRank σ.Op) α :=
  FOMFormula.or (isSlot0 σ a b)
    (FOMFormula.and (hasPosArityFOM σ v)
      (FOMFormula.or (isSlot1 σ a b) (isSlot2 σ a b)))

/-- Proper ancestor predicate `u ≺ v` in `treeAncLanguage`. -/
private noncomputable def treeProperAncFOM {α : Type} (u v : α) :
    FOMFormula (treeAncLanguage σ.maxRank σ.Op) α :=
  FOMFormula.and
    (FOMFormula.inputRel (L := treeAncLanguage σ.maxRank σ.Op) TreeAncRel.anc
      (fun i : Fin 2 => if i.val = 0 then u else v))
    (FOMFormula.not (FOMFormula.eq u v))

/-- Sibling left-to-right order `SiblingLt u v` in `treeAncLanguage`. -/
private noncomputable def siblingLtFOM {α : Type} (u v : α) :
    FOMFormula (treeAncLanguage σ.maxRank σ.Op) α :=
  FOMFormula.iOr fun i : Fin σ.maxRank =>
    FOMFormula.iOr fun j : Fin σ.maxRank =>
      if i < j then
        FOMFormula.ex (FOMFormula.ex (FOMFormula.ex
          (FOMFormula.and
            (FOMFormula.inputRel (L := treeAncLanguage σ.maxRank σ.Op) (TreeAncRel.edge i)
              (fun k : Fin 2 => if k.val = 0 then some (some none) else some none))
            (FOMFormula.and
              (FOMFormula.inputRel (L := treeAncLanguage σ.maxRank σ.Op) (TreeAncRel.edge j)
                (fun k : Fin 2 => if k.val = 0 then some (some none) else none))
              (FOMFormula.and
                (FOMFormula.inputRel (L := treeAncLanguage σ.maxRank σ.Op) TreeAncRel.anc
                  (fun k : Fin 2 => if k.val = 0 then some none else some (some (some u))))
                (FOMFormula.inputRel (L := treeAncLanguage σ.maxRank σ.Op) TreeAncRel.anc
                  (fun k : Fin 2 => if k.val = 0 then none else some (some (some v)))))))))
      else FOMFormula.bot

/-- Strict token-order predicate `(u, a₁, b₁) <_tok (v, a₂, b₂)` on active events. -/
private noncomputable def eventLtFOM {α : Type} (u a₁ b₁ v a₂ b₂ : α) :
    FOMFormula (treeAncLanguage σ.maxRank σ.Op) α :=
  FOMFormula.or
    (FOMFormula.and (FOMFormula.eq u v)
      (FOMFormula.or
        (FOMFormula.and (isSlot0 σ a₁ b₁) (FOMFormula.or (isSlot1 σ a₂ b₂) (isSlot2 σ a₂ b₂)))
        (FOMFormula.and (isSlot1 σ a₁ b₁) (isSlot2 σ a₂ b₂))))
    (FOMFormula.or
      (FOMFormula.and (treeProperAncFOM σ u v) (FOMFormula.or (isSlot0 σ a₁ b₁) (isSlot1 σ a₁ b₁)))
      (FOMFormula.or
        (FOMFormula.and (treeProperAncFOM σ v u) (isSlot2 σ a₂ b₂))
        (siblingLtFOM σ u v)))

/-- Token emitted by an active event `(v, a, b)`. -/
private noncomputable def eventHasTokenFOM {α : Type} (tok : SortedTermToken σ) (v a b : α) :
    FOMFormula (treeAncLanguage σ.maxRank σ.Op) α :=
  match tok with
  | .op f =>
      FOMFormula.and (isSlot0 σ a b)
        (FOMFormula.inputRel (L := treeAncLanguage σ.maxRank σ.Op) (TreeAncRel.label f) fun _ => v)
  | .lparen => isSlot1 σ a b
  | .rparen => isSlot2 σ a b

/-- Formula asserting `|{z | active(z) ∧ z <_tok y}| = lexRank x`. -/
private noncomputable def eventRankEqFOM {α : Type} (y x : Fin 3 → α) :
    FOMFormula (treeAncLanguage σ.maxRank σ.Op) α :=
  (FOMFormula.countEq 3
    (FOMFormula.and
      (isActiveEventFOM σ (.inr 0) (.inr 1) (.inr 2))
      (eventLtFOM σ (.inr 0) (.inr 1) (.inr 2) (.inl (y 0)) (.inl (y 1)) (.inl (y 2))))).relabel
    (Sum.elim id x)

/-- `3`-dimensional FOM interpretation mapping any ordered tree in ancestor representation
isomorphic to `t.toTree` (under ANY node ordering) to the exact parenthesized word structure
`t.toWordOrderedStruct`. -/
noncomputable def ancToTermWordInterp :
    FOMInterp (treeAncLanguage σ.maxRank σ.Op) (wordLanguage (SortedTermToken σ)) 3 where
  domain := FOMFormula.exs 3 (FOMFormula.and
    (isActiveEventFOM σ (.inr 0) (.inr 1) (.inr 2))
    (eventRankEqFOM σ (fun i => .inr i) (fun i => .inl i)))
  rel {r} R := match r, R with
    | _, .letter tok =>
        FOMFormula.exs 3 (FOMFormula.and
          (isActiveEventFOM σ (.inr 0) (.inr 1) (.inr 2))
          (FOMFormula.and
            (eventHasTokenFOM σ tok (.inr 0) (.inr 1) (.inr 2))
            (eventRankEqFOM σ (fun i => .inr i) (fun i => .inl (0, i)))))
    | _, .lt => FOMFormula.tupleLt (fun i => (0, i)) (fun i => (1, i))

private theorem realize_treeProperAncFOM {n : ℕ} (T : KOrderedTree σ.maxRank σ.Op n)
    {α : Type} (u v : α) (env : α → Fin n) :
    (treeProperAncFOM σ u v).Realize (inst := T.toAncStructure) env ↔
      T.ProperAnc (env u) (env v) := by
  let _ := T.toAncStructure
  simp only [treeProperAncFOM, FOMFormula.realize_and, realize_treeAnc,
    FOMFormula.realize_not, FOMFormula.realize_eq]
  exact ⟨fun ⟨ha, hne⟩ => (Relation.reflTransGen_iff_eq_or_transGen.mp ha).resolve_left
      (Ne.symm hne),
    fun hp => ⟨Relation.TransGen.to_reflTransGen hp, fun h => T.acyclic _ (h ▸ hp)⟩⟩

private theorem realize_siblingLtFOM {n : ℕ} (T : KOrderedTree σ.maxRank σ.Op n)
    {α : Type} (u v : α) (env : α → Fin n) :
    (siblingLtFOM σ u v).Realize (inst := T.toAncStructure) env ↔ T.SiblingLt (env u) (env v) := by
  let _ := T.toAncStructure
  simp only [siblingLtFOM, FOMFormula.realize_iOr]
  constructor
  · rintro ⟨i, j, h⟩
    split_ifs at h with hij
    · simp only [FOMFormula.realize_ex, FOMFormula.realize_and, realize_treeEdge,
        realize_treeAnc, Option.elim_some, Option.elim_none] at h
      obtain ⟨w, c₁, c₂, h1, h2, ha1, ha2⟩ := h
      exact ⟨w, i, j, c₁, c₂, hij, h1, h2, ha1, ha2⟩
    · simp at h
  · rintro ⟨w, i, j, c₁, c₂, hij, h1, h2, ha1, ha2⟩
    refine ⟨i, j, ?_⟩
    simp only [hij, ↓reduceIte, FOMFormula.realize_ex, FOMFormula.realize_and, realize_treeEdge,
      realize_treeAnc, Option.elim_some, Option.elim_none]
    exact ⟨w, c₁, c₂, h1, h2, ha1, ha2⟩

private theorem realize_hasPosArityFOM {s : S} {n : ℕ} {T : KOrderedTree σ.maxRank σ.Op n}
    {t : SortedTerm σ s} (e : T.Iso t.toTree) {α : Type} (u : α) (env : α → Fin n) :
    (hasPosArityFOM σ u).Realize (inst := T.toAncStructure) env ↔
      0 < σ.arity (t.nodeOp (e.toEquiv (env u))) := by
  let _ := T.toAncStructure
  simp only [hasPosArityFOM, FOMFormula.realize_iOr]
  constructor
  · rintro ⟨f, hf⟩
    split_ifs at hf with har
    · rw [realize_treeLabel] at hf
      have hteq : t.nodeOp (e.toEquiv (env u)) = f :=
        (toTree_label t _ f).mp ((e.map_label _ f).mp hf)
      rwa [hteq]
    · simp at hf
  · intro har
    refine ⟨t.nodeOp (e.toEquiv (env u)), ?_⟩
    simp only [har, ↓reduceIte, realize_treeLabel]
    exact (e.map_label _ _).mpr ((toTree_label t _ _).mpr rfl)

private theorem realize_isActiveEventFOM {s : S} {n : ℕ} {T : KOrderedTree σ.maxRank σ.Op n}
    {t : SortedTerm σ s} (e : T.Iso t.toTree) {α : Type} (v a b : α) (env : α → Fin n) :
    (isActiveEventFOM σ v a b).Realize (inst := T.toAncStructure) env ↔
      ((env a).val = 0 ∧ (env b).val = 0) ∨
      (0 < σ.arity (t.nodeOp (e.toEquiv (env v))) ∧
        (((env a).val = 0 ∧ (env b).val = 1) ∨ ((env a).val = 1 ∧ (env b).val = 0))) := by
  let _ := T.toAncStructure
  simp only [isActiveEventFOM, isSlot0, isSlot1, isSlot2, FOMFormula.realize_or,
    FOMFormula.realize_and, FOMFormula.realize_isZero, FOMFormula.realize_isOne,
    realize_hasPosArityFOM σ e]

/-- Exact token index of an active event `(v, a, b)` on a tree `T` isomorphic to `t.toTree`
via `e : T.Iso t.toTree`. -/
private def eventTokPos {s : S} {n : ℕ} {T : KOrderedTree σ.maxRank σ.Op n} {t : SortedTerm σ s}
    (e : T.Iso t.toTree) (v a b : Fin n) : ℕ :=
  if a.val = 0 ∧ b.val = 0 then (t.symPos (e.toEquiv v)).val
  else if a.val = 0 ∧ b.val = 1 then (t.symPos (e.toEquiv v)).val + 1
  else (t.symPos (e.toEquiv v)).val + t.tokSpan (e.toEquiv v) - 1

private theorem realize_eventLtFOM_iff {s : S} {n : ℕ} {T : KOrderedTree σ.maxRank σ.Op n}
    {t : SortedTerm σ s} (e : T.Iso t.toTree) {α : Type}
    (u a₁ b₁ v a₂ b₂ : α) (env : α → Fin n)
    (hu : (isActiveEventFOM σ u a₁ b₁).Realize (inst := T.toAncStructure) env)
    (hv : (isActiveEventFOM σ v a₂ b₂).Realize (inst := T.toAncStructure) env) :
    (eventLtFOM σ u a₁ b₁ v a₂ b₂).Realize (inst := T.toAncStructure) env ↔
      eventTokPos σ e (env u) (env a₁) (env b₁) < eventTokPos σ e (env v) (env a₂) (env b₂) := by
  let _ := T.toAncStructure
  have hu' := (realize_isActiveEventFOM σ e u a₁ b₁ env).mp hu
  have hv' := (realize_isActiveEventFOM σ e v a₂ b₂ env).mp hv
  simp only [eventLtFOM, isSlot0, isSlot1, isSlot2, FOMFormula.realize_or,
    FOMFormula.realize_and, FOMFormula.realize_eq, FOMFormula.realize_isZero,
    FOMFormula.realize_isOne, realize_treeProperAncFOM, realize_siblingLtFOM]
  have hge : ∀ (w a b : Fin n),
      ((a.val = 0 ∧ b.val = 0) ∨
        (0 < σ.arity (t.nodeOp (e.toEquiv w)) ∧
          ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0)))) →
      (t.symPos (e.toEquiv w)).val ≤ eventTokPos σ e w a b ∧
      eventTokPos σ e w a b ≤ (t.symPos (e.toEquiv w)).val + t.tokSpan (e.toEquiv w) - 1 := by
    intro w a b hw
    rcases hw with ⟨h1, h2⟩ | ⟨har, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hp : eventTokPos σ e w a b = (t.symPos (e.toEquiv w)).val := by
        simp [eventTokPos, h1, h2]
      have := tokSpan_pos t (e.toEquiv w); omega
    · have hp : eventTokPos σ e w a b = (t.symPos (e.toEquiv w)).val + 1 := by
        simp [eventTokPos, h1, h2]
      have := tokSpan_ge_four_of_arity_pos t _ har; omega
    · have hp : eventTokPos σ e w a b =
          (t.symPos (e.toEquiv w)).val + t.tokSpan (e.toEquiv w) - 1 := by
        simp [eventTokPos, h1, h2]
      have := tokSpan_ge_four_of_arity_pos t _ har; omega
  have hbu := hge (env u) (env a₁) (env b₁) hu'
  have hbv := hge (env v) (env a₂) (env b₂) hv'
  constructor
  · rintro (⟨heq, hslot⟩ | ⟨hpa, hslot⟩ | ⟨hpa, hslot⟩ | hsib)
    · rw [heq] at hu' ⊢
      rcases hslot with ⟨⟨h1, h2⟩, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      · have hL : eventTokPos σ e (env v) (env a₁) (env b₁) = (t.symPos (e.toEquiv (env v))).val :=
          by simp [eventTokPos, h1, h2]
        have hR : eventTokPos σ e (env v) (env a₂) (env b₂) =
            (t.symPos (e.toEquiv (env v))).val + 1 := by simp [eventTokPos, h3, h4]
        omega
      · have har : 0 < σ.arity (t.nodeOp (e.toEquiv (env v))) := by
          rcases hv' with ⟨h5, _⟩ | ⟨har, _⟩
          · omega
          · exact har
        have := tokSpan_ge_four_of_arity_pos t _ har
        have hL : eventTokPos σ e (env v) (env a₁) (env b₁) = (t.symPos (e.toEquiv (env v))).val :=
          by simp [eventTokPos, h1, h2]
        have hR : eventTokPos σ e (env v) (env a₂) (env b₂) =
            (t.symPos (e.toEquiv (env v))).val + t.tokSpan (e.toEquiv (env v)) - 1 := by
          simp [eventTokPos, h3, h4]
        omega
      · have har : 0 < σ.arity (t.nodeOp (e.toEquiv (env v))) := by
          rcases hv' with ⟨h5, _⟩ | ⟨har, _⟩
          · omega
          · exact har
        have := tokSpan_ge_four_of_arity_pos t _ har
        have hL : eventTokPos σ e (env v) (env a₁) (env b₁) =
            (t.symPos (e.toEquiv (env v))).val + 1 := by simp [eventTokPos, h1, h2]
        have hR : eventTokPos σ e (env v) (env a₂) (env b₂) =
            (t.symPos (e.toEquiv (env v))).val + t.tokSpan (e.toEquiv (env v)) - 1 := by
          simp [eventTokPos, h3, h4]
        omega
    · obtain ⟨_, hlt1, _⟩ := properAnc_symPos_bounds t (e.map_properAnc.mp hpa)
      rcases hslot with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hL : eventTokPos σ e (env u) (env a₁) (env b₁) = (t.symPos (e.toEquiv (env u))).val :=
          by simp [eventTokPos, h1, h2]
        omega
      · have hL : eventTokPos σ e (env u) (env a₁) (env b₁) =
            (t.symPos (e.toEquiv (env u))).val + 1 := by simp [eventTokPos, h1, h2]
        omega
    · obtain ⟨_, _, hle1⟩ := properAnc_symPos_bounds t (e.map_properAnc.mp hpa)
      have := tokSpan_pos t (e.toEquiv (env u))
      rcases hslot with ⟨h1, h2⟩
      have hR : eventTokPos σ e (env v) (env a₂) (env b₂) =
          (t.symPos (e.toEquiv (env v))).val + t.tokSpan (e.toEquiv (env v)) - 1 := by
        simp [eventTokPos, h1, h2]
      omega
    · have hsib' := siblingLt_symPos_le t (e.map_siblingLt.mp hsib)
      have := tokSpan_pos t (e.toEquiv (env u))
      omega
  · intro hlt
    by_cases heq : env u = env v
    · left; refine ⟨heq, ?_⟩
      rw [heq] at hu' hlt
      rcases hu' with ⟨h1, h2⟩ | ⟨haru, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
      rcases hv' with ⟨h3, h4⟩ | ⟨harv, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
      · have hL : eventTokPos σ e (env v) (env a₁) (env b₁) = (t.symPos (e.toEquiv (env v))).val :=
          by simp [eventTokPos, h1, h2]
        have hR : eventTokPos σ e (env v) (env a₂) (env b₂) = (t.symPos (e.toEquiv (env v))).val :=
          by simp [eventTokPos, h3, h4]
        omega
      · exact Or.inl ⟨⟨h1, h2⟩, Or.inl ⟨h3, h4⟩⟩
      · exact Or.inl ⟨⟨h1, h2⟩, Or.inr ⟨h3, h4⟩⟩
      · have hL : eventTokPos σ e (env v) (env a₁) (env b₁) =
            (t.symPos (e.toEquiv (env v))).val + 1 := by simp [eventTokPos, h1, h2]
        have hR : eventTokPos σ e (env v) (env a₂) (env b₂) = (t.symPos (e.toEquiv (env v))).val :=
          by simp [eventTokPos, h3, h4]
        omega
      · have hL : eventTokPos σ e (env v) (env a₁) (env b₁) =
            (t.symPos (e.toEquiv (env v))).val + 1 := by simp [eventTokPos, h1, h2]
        have hR : eventTokPos σ e (env v) (env a₂) (env b₂) =
            (t.symPos (e.toEquiv (env v))).val + 1 := by simp [eventTokPos, h3, h4]
        omega
      · exact Or.inr ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      · have := tokSpan_ge_four_of_arity_pos t _ haru
        have hL : eventTokPos σ e (env v) (env a₁) (env b₁) =
            (t.symPos (e.toEquiv (env v))).val + t.tokSpan (e.toEquiv (env v)) - 1 := by
          simp [eventTokPos, h1, h2]
        have hR : eventTokPos σ e (env v) (env a₂) (env b₂) = (t.symPos (e.toEquiv (env v))).val :=
          by simp [eventTokPos, h3, h4]
        omega
      · have := tokSpan_ge_four_of_arity_pos t _ haru
        have hL : eventTokPos σ e (env v) (env a₁) (env b₁) =
            (t.symPos (e.toEquiv (env v))).val + t.tokSpan (e.toEquiv (env v)) - 1 := by
          simp [eventTokPos, h1, h2]
        have hR : eventTokPos σ e (env v) (env a₂) (env b₂) =
            (t.symPos (e.toEquiv (env v))).val + 1 := by simp [eventTokPos, h3, h4]
        omega
      · have hL : eventTokPos σ e (env v) (env a₁) (env b₁) =
            (t.symPos (e.toEquiv (env v))).val + t.tokSpan (e.toEquiv (env v)) - 1 := by
          simp [eventTokPos, h1, h2]
        have hR : eventTokPos σ e (env v) (env a₂) (env b₂) =
            (t.symPos (e.toEquiv (env v))).val + t.tokSpan (e.toEquiv (env v)) - 1 := by
          simp [eventTokPos, h3, h4]
        omega
    · by_cases huv : T.Anc (env u) (env v)
      · right; left
        have hpa : T.ProperAnc (env u) (env v) :=
          (Relation.reflTransGen_iff_eq_or_transGen.mp huv).resolve_left (Ne.symm heq)
        refine ⟨hpa, ?_⟩
        obtain ⟨_, _, hle1⟩ := properAnc_symPos_bounds t (e.map_properAnc.mp hpa)
        rcases hu' with ⟨h1, h2⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · have hL : eventTokPos σ e (env u) (env a₁) (env b₁) =
              (t.symPos (e.toEquiv (env u))).val + t.tokSpan (e.toEquiv (env u)) - 1 := by
            simp [eventTokPos, h1, h2]
          have := tokSpan_pos t (e.toEquiv (env v)); omega
      · by_cases hvu : T.Anc (env v) (env u)
        · right; right; left
          have hpa : T.ProperAnc (env v) (env u) :=
            (Relation.reflTransGen_iff_eq_or_transGen.mp hvu).resolve_left heq
          refine ⟨hpa, ?_⟩
          obtain ⟨_, hlt1, _⟩ := properAnc_symPos_bounds t (e.map_properAnc.mp hpa)
          rcases hv' with ⟨h1, h2⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · have hR : eventTokPos σ e (env v) (env a₂) (env b₂) =
                (t.symPos (e.toEquiv (env v))).val := by simp [eventTokPos, h1, h2]
            omega
          · have hR : eventTokPos σ e (env v) (env a₂) (env b₂) =
                (t.symPos (e.toEquiv (env v))).val + 1 := by simp [eventTokPos, h1, h2]
            omega
          · exact ⟨h1, h2⟩
        · right; right; right
          have h1 : ¬ t.toTree.Anc (e.toEquiv (env u)) (e.toEquiv (env v)) :=
            fun h => huv (e.map_anc.mpr h)
          have h2 : ¬ t.toTree.Anc (e.toEquiv (env v)) (e.toEquiv (env u)) :=
            fun h => hvu (e.map_anc.mpr h)
          rcases siblingLt_or_of_incomparable t h1 h2 with hs1 | hs2
          · exact e.map_siblingLt.mpr hs1
          · have := siblingLt_symPos_le t hs2
            have := tokSpan_pos t (e.toEquiv (env v)); omega

theorem ancToTermWordInterp_map {s : S} {n : ℕ} (T : KOrderedTree σ.maxRank σ.Op n)
    (t : SortedTerm σ s) (e : T.Iso t.toTree) :
    ∃ hpos : 0 < (ancToTermWordInterp σ).card T.toAncOrderedStruct,
      (ancToTermWordInterp σ).mapOfPos T.toAncOrderedStruct hpos = t.toWordOrderedStruct := by
  classical
  let _ := T.toAncStructure
  have hn : 0 < n := T.size_pos
  have hn_eq : n = t.size := by have := Fintype.card_congr e.toEquiv; simpa using this
  have hL_le : t.toTokens.length ≤ n ^ 3 := hn_eq ▸ toTokens_length_le_size_cube t
  have hpos_lt : ∀ {y : Fin 3 → Fin n},
      (isActiveEventFOM σ (0 : Fin 3) 1 2).Realize y →
      eventTokPos σ e (y 0) (y 1) (y 2) < t.toTokens.length := by
    intro y hy
    rcases (realize_isActiveEventFOM σ e 0 1 2 y).mp hy with ⟨h1, h2⟩ | ⟨har, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · simp only [eventTokPos, h1, h2, and_self, ↓reduceIte]; exact (t.symPos _).isLt
    · simp only [eventTokPos, h1, h2, and_self, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, and_false]
      have := tokSpan_ge_four_of_arity_pos t _ har
      have := symPos_add_tokSpan_le t (e.toEquiv (y 0)); omega
    · simp only [eventTokPos, h1, h2, show (1 : ℕ) ≠ 0 by decide, false_and, ↓reduceIte]
      have := tokSpan_pos t (e.toEquiv (y 0))
      have := symPos_add_tokSpan_le t (e.toEquiv (y 0)); omega
  have htok_val : ∀ {y : Fin 3 → Fin n} (hy : (isActiveEventFOM σ (0 : Fin 3) 1 2).Realize y)
      {α : Type} (v a b : α) (env : α → Fin n)
      (hv : env v = y 0) (ha : env a = y 1) (hb : env b = y 2) (tok : SortedTermToken σ),
      (eventHasTokenFOM σ tok v a b).Realize env ↔
        t.toTokens[eventTokPos σ e (y 0) (y 1) (y 2)]'(hpos_lt hy) = tok := by
    intro y hy α v a b env hv ha hb tok
    rcases (realize_isActiveEventFOM σ e 0 1 2 y).mp hy with ⟨h1, h2⟩ | ⟨har, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hget : t.toTokens[eventTokPos σ e (y 0) (y 1) (y 2)]'(hpos_lt hy) =
          .op (t.nodeOp (e.toEquiv (y 0))) := by
        simp only [eventTokPos, h1, h2, and_self, ↓reduceIte]
        exact getElem_toTokens_symPos t (e.toEquiv (y 0))
      rw [hget]
      cases tok with
      | op f =>
          simp only [eventHasTokenFOM, isSlot0, FOMFormula.realize_and, FOMFormula.realize_isZero,
            realize_treeLabel, hv, ha, hb, h1, h2, and_self, true_and, SortedTermToken.op.injEq]
          exact (e.map_label (y 0) f).trans (toTree_label t _ f)
      | lparen => simp [eventHasTokenFOM, isSlot1, ha, hb, h1, h2]
      | rparen => simp [eventHasTokenFOM, isSlot2, ha, hb, h1, h2]
    · have hget : t.toTokens[eventTokPos σ e (y 0) (y 1) (y 2)]'(hpos_lt hy) = .lparen := by
        simp only [eventTokPos, h1, h2, and_self, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by decide, and_false]
        exact getElem_toTokens_lparen t (e.toEquiv (y 0)) har
      rw [hget]
      cases tok <;> simp [eventHasTokenFOM, isSlot0, isSlot1, isSlot2, ha, hb, h1, h2]
    · have hget : t.toTokens[eventTokPos σ e (y 0) (y 1) (y 2)]'(hpos_lt hy) = .rparen := by
        simp only [eventTokPos, h1, h2, show (1 : ℕ) ≠ 0 by decide, false_and, ↓reduceIte]
        exact getElem_toTokens_rparen t (e.toEquiv (y 0)) har
      rw [hget]
      cases tok <;> simp [eventHasTokenFOM, isSlot0, isSlot1, isSlot2, ha, hb, h1, h2]
  have hsurj_pos : ∀ pos : Fin t.toTokens.length,
      ∃ y : Fin 3 → Fin n,
        (isActiveEventFOM σ (0 : Fin 3) 1 2).Realize y ∧
        eventTokPos σ e (y 0) (y 1) (y 2) = pos.val := by
    intro pos
    have hn2_of_ar : ∀ v : Fin t.size, 0 < σ.arity (t.nodeOp v) → 1 < n := by
      intro v har
      have := tokSpan_ge_four_of_arity_pos t v har
      have := symPos_add_tokSpan_le t v
      have := toTokens_length_le_three_mul_size t; omega
    rcases classify_toTokens t pos with ⟨v, hv, _⟩ | ⟨v, har, hv, _⟩ | ⟨v, har, hv, _⟩
    · refine ⟨![e.toEquiv.symm v, ⟨0, hn⟩, ⟨0, hn⟩], ?_, ?_⟩
      · rw [realize_isActiveEventFOM σ e]; left; simp
      · simp [eventTokPos, hv]
    · have h1n := hn2_of_ar v har
      refine ⟨![e.toEquiv.symm v, ⟨0, hn⟩, ⟨1, h1n⟩], ?_, ?_⟩
      · rw [realize_isActiveEventFOM σ e]; right; simp [har]
      · simp [eventTokPos, hv]
    · have h1n := hn2_of_ar v har
      refine ⟨![e.toEquiv.symm v, ⟨1, h1n⟩, ⟨0, hn⟩], ?_, ?_⟩
      · rw [realize_isActiveEventFOM σ e]; right; simp [har]
      · simp [eventTokPos, hv]
  have hinj_pos : ∀ {y₁ y₂ : Fin 3 → Fin n},
      (isActiveEventFOM σ (0 : Fin 3) 1 2).Realize y₁ →
      (isActiveEventFOM σ (0 : Fin 3) 1 2).Realize y₂ →
      eventTokPos σ e (y₁ 0) (y₁ 1) (y₁ 2) = eventTokPos σ e (y₂ 0) (y₂ 1) (y₂ 2) → y₁ = y₂ := by
    intro y₁ y₂ hy₁ hy₂ heq
    have hlt12 := (realize_eventLtFOM_iff σ e (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)
      (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (Sum.elim y₂ y₁)
      ((realize_isActiveEventFOM σ e (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.elim y₂ y₁)).mpr
        (by simpa only [Sum.elim_inr] using (realize_isActiveEventFOM σ e 0 1 2 y₁).mp hy₁))
      ((realize_isActiveEventFOM σ e (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (Sum.elim y₂ y₁)).mpr
        (by simpa only [Sum.elim_inl] using (realize_isActiveEventFOM σ e 0 1 2 y₂).mp hy₂))).mp
    have hlt21 := (realize_eventLtFOM_iff σ e (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)
      (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (Sum.elim y₁ y₂)
      ((realize_isActiveEventFOM σ e (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.elim y₁ y₂)).mpr
        (by simpa only [Sum.elim_inr] using (realize_isActiveEventFOM σ e 0 1 2 y₂).mp hy₂))
      ((realize_isActiveEventFOM σ e (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (Sum.elim y₁ y₂)).mpr
        (by simpa only [Sum.elim_inl] using (realize_isActiveEventFOM σ e 0 1 2 y₁).mp hy₁))).mp
    have h1' := (realize_isActiveEventFOM σ e 0 1 2 y₁).mp hy₁
    have h2' := (realize_isActiveEventFOM σ e 0 1 2 y₂).mp hy₂
    have hne_imp : y₁ ≠ y₂ →
        (eventLtFOM σ (.inr 0) (.inr 1) (.inr 2) (.inl 0) (.inl 1) (.inl 2)).Realize
          (Sum.elim y₂ y₁) ∨
        (eventLtFOM σ (.inr 0) (.inr 1) (.inr 2) (.inl 0) (.inl 1) (.inl 2)).Realize
          (Sum.elim y₁ y₂) := by
      intro hne
      simp only [eventLtFOM, isSlot0, isSlot1, isSlot2, FOMFormula.realize_or,
        FOMFormula.realize_and, FOMFormula.realize_eq, FOMFormula.realize_isZero,
        FOMFormula.realize_isOne, realize_treeProperAncFOM, realize_siblingLtFOM,
        Sum.elim_inr, Sum.elim_inl]
      by_cases hv : y₁ 0 = y₂ 0
      · have hslot_ne : y₁ 1 ≠ y₂ 1 ∨ y₁ 2 ≠ y₂ 2 := by
          by_contra h; push Not at h
          exact hne (funext fun i => by fin_cases i <;> first | exact hv | exact h.1 | exact h.2)
        rcases h1' with ⟨a1, b1⟩ | ⟨_, ⟨a1, b1⟩ | ⟨a1, b1⟩⟩ <;>
        rcases h2' with ⟨a2, b2⟩ | ⟨_, ⟨a2, b2⟩ | ⟨a2, b2⟩⟩
        · exact False.elim (hslot_ne.elim (fun h => h (Fin.ext (by omega)))
            (fun h => h (Fin.ext (by omega))))
        · exact Or.inl (Or.inl ⟨hv, Or.inl ⟨⟨a1, b1⟩, Or.inl ⟨a2, b2⟩⟩⟩)
        · exact Or.inl (Or.inl ⟨hv, Or.inl ⟨⟨a1, b1⟩, Or.inr ⟨a2, b2⟩⟩⟩)
        · exact Or.inr (Or.inl ⟨hv.symm, Or.inl ⟨⟨a2, b2⟩, Or.inl ⟨a1, b1⟩⟩⟩)
        · exact False.elim (hslot_ne.elim (fun h => h (Fin.ext (by omega)))
            (fun h => h (Fin.ext (by omega))))
        · exact Or.inl (Or.inl ⟨hv, Or.inr ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩⟩)
        · exact Or.inr (Or.inl ⟨hv.symm, Or.inl ⟨⟨a2, b2⟩, Or.inr ⟨a1, b1⟩⟩⟩)
        · exact Or.inr (Or.inl ⟨hv.symm, Or.inr ⟨⟨a2, b2⟩, ⟨a1, b1⟩⟩⟩)
        · exact False.elim (hslot_ne.elim (fun h => h (Fin.ext (by omega)))
            (fun h => h (Fin.ext (by omega))))
      · by_cases h12 : T.Anc (y₁ 0) (y₂ 0)
        · have hpa := (Relation.reflTransGen_iff_eq_or_transGen.mp h12).resolve_left (Ne.symm hv)
          rcases h1' with ⟨a1, b1⟩ | ⟨_, ⟨a1, b1⟩ | ⟨a1, b1⟩⟩
          · exact Or.inl (Or.inr (Or.inl ⟨hpa, Or.inl ⟨a1, b1⟩⟩))
          · exact Or.inl (Or.inr (Or.inl ⟨hpa, Or.inr ⟨a1, b1⟩⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hpa, ⟨a1, b1⟩⟩)))
        · by_cases h21 : T.Anc (y₂ 0) (y₁ 0)
          · have hpa := (Relation.reflTransGen_iff_eq_or_transGen.mp h21).resolve_left hv
            rcases h2' with ⟨a2, b2⟩ | ⟨_, ⟨a2, b2⟩ | ⟨a2, b2⟩⟩
            · exact Or.inr (Or.inr (Or.inl ⟨hpa, Or.inl ⟨a2, b2⟩⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨hpa, Or.inr ⟨a2, b2⟩⟩))
            · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hpa, ⟨a2, b2⟩⟩)))
          · rcases siblingLt_or_of_incomparable t (fun h => h12 (e.map_anc.mpr h))
              (fun h => h21 (e.map_anc.mpr h)) with hs1 | hs2
            · exact Or.inl (Or.inr (Or.inr (Or.inr (e.map_siblingLt.mpr hs1))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (e.map_siblingLt.mpr hs2))))
    by_contra hne
    rcases hne_imp hne with h | h
    · have := hlt12 h; dsimp only [Sum.elim_inl, Sum.elim_inr] at this; omega
    · have := hlt21 h; dsimp only [Sum.elim_inl, Sum.elim_inr] at this; omega
  have hrank_eq : ∀ {α : Type} (yv xv : Fin 3 → α) (env : α → Fin n),
      (isActiveEventFOM σ (0 : Fin 3) 1 2).Realize (fun i => env (yv i)) →
      ((eventRankEqFOM σ yv xv).Realize env ↔
        eventTokPos σ e (env (yv 0)) (env (yv 1)) (env (yv 2)) =
          lexRank (fun i => env (xv i))) := by
    intro α yv xv env hy
    set y : Fin 3 → Fin n := fun i => env (yv i)
    unfold eventRankEqFOM
    rw [FOMFormula.realize_relabel]
    have hcomp : env ∘ Sum.elim id xv = Sum.elim env (fun i => env (xv i)) := by
      funext a; cases a <;> rfl
    rw [hcomp, FOMFormula.realize_countEq hn]
    have hcard :
        (Finset.univ.filter fun z : Fin 3 → Fin n =>
          (FOMFormula.and
            (isActiveEventFOM σ (.inr 0) (.inr 1) (.inr 2))
            (eventLtFOM σ (.inr 0) (.inr 1) (.inr 2) (.inl (yv 0)) (.inl (yv 1))
              (.inl (yv 2)))).Realize (Sum.elim env z)).card =
        eventTokPos σ e (y 0) (y 1) (y 2) := by
      refine (Finset.card_bij (fun z _ => eventTokPos σ e (z 0) (z 1) (z 2))
        (fun z hz => by
          have hz' := (Finset.mem_filter.mp hz).2
          rw [FOMFormula.realize_and] at hz'
          have hya : (isActiveEventFOM σ (.inl (yv 0)) (.inl (yv 1)) (.inl (yv 2))).Realize
              (Sum.elim env z) :=
            (realize_isActiveEventFOM σ e _ _ _ _).mpr
              ((realize_isActiveEventFOM σ e 0 1 2 y).mp hy)
          have hlt := (realize_eventLtFOM_iff σ e (.inr 0) (.inr 1) (.inr 2)
            (.inl (yv 0)) (.inl (yv 1)) (.inl (yv 2)) (Sum.elim env z) hz'.1 hya).mp hz'.2
          exact Finset.mem_range.mpr hlt)
        (fun z₁ hz₁ z₂ hz₂ h => by
          have hz1' := (Finset.mem_filter.mp hz₁).2
          have hz2' := (Finset.mem_filter.mp hz₂).2
          rw [FOMFormula.realize_and] at hz1' hz2'
          have hza1 := (realize_isActiveEventFOM σ e 0 1 2 z₁).mpr
            (by simpa only [Sum.elim_inr] using
              (realize_isActiveEventFOM σ e (.inr 0) (.inr 1) (.inr 2) (Sum.elim env z₁)).mp hz1'.1)
          have hza2 := (realize_isActiveEventFOM σ e 0 1 2 z₂).mpr
            (by simpa only [Sum.elim_inr] using
              (realize_isActiveEventFOM σ e (.inr 0) (.inr 1) (.inr 2) (Sum.elim env z₂)).mp hz2'.1)
          exact hinj_pos hza1 hza2 h)
        (fun p hp => by
          have hp' := Finset.mem_range.mp hp
          obtain ⟨z, hza, hzpos⟩ := hsurj_pos ⟨p, lt_trans hp' (hpos_lt hy)⟩
          refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hzpos⟩
          rw [FOMFormula.realize_and]
          have hza' : (isActiveEventFOM σ (.inr 0) (.inr 1) (.inr 2)).Realize (Sum.elim env z) :=
            (realize_isActiveEventFOM σ e _ _ _ _).mpr
              ((realize_isActiveEventFOM σ e 0 1 2 z).mp hza)
          have hya : (isActiveEventFOM σ (.inl (yv 0)) (.inl (yv 1)) (.inl (yv 2))).Realize
              (Sum.elim env z) :=
            (realize_isActiveEventFOM σ e _ _ _ _).mpr
              ((realize_isActiveEventFOM σ e 0 1 2 y).mp hy)
          refine ⟨hza', (realize_eventLtFOM_iff σ e (.inr 0) (.inr 1) (.inr 2)
            (.inl (yv 0)) (.inl (yv 1)) (.inl (yv 2)) (Sum.elim env z) hza' hya).mpr ?_⟩
          change eventTokPos σ e (z 0) (z 1) (z 2) < eventTokPos σ e (y 0) (y 1) (y 2)
          rw [hzpos]; exact hp')).trans (Finset.card_range _)
    rw [hcard]
  have hunrank : ∃ h : (ancToTermWordInterp σ).card T.toAncOrderedStruct = t.toTokens.length,
      ∀ i, (ancToTermWordInterp σ).unrank T.toAncOrderedStruct i =
        lexEquiv.symm ⟨(Fin.cast h i).val, lt_of_lt_of_le (Fin.cast h i).isLt hL_le⟩ := by
    refine FOMInterp.unrank_eq_of_strictMono (M := T.toAncOrderedStruct)
      (fun pos : Fin t.toTokens.length =>
        lexEquiv.symm ⟨pos.val, lt_of_lt_of_le pos.isLt hL_le⟩)
      ?_ ?_ ?_
    · intro pos
      have hdom_eq : (ancToTermWordInterp σ).domain =
          FOMFormula.exs 3 (FOMFormula.and
            (isActiveEventFOM σ (Sum.inr 0) (Sum.inr 1) (Sum.inr 2))
            (eventRankEqFOM σ (fun i => Sum.inr i) (fun i => Sum.inl i))) := rfl
      change (ancToTermWordInterp σ).domain.Realize
        (lexEquiv.symm ⟨pos.val, lt_of_lt_of_le pos.isLt hL_le⟩)
      rw [hdom_eq, FOMFormula.realize_exs]
      obtain ⟨y, hy, hypos⟩ := hsurj_pos pos
      have hy' : (isActiveEventFOM σ (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)).Realize
          (Sum.elim (lexEquiv.symm ⟨pos.val, lt_of_lt_of_le pos.isLt hL_le⟩) y) :=
        (realize_isActiveEventFOM σ e (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) _).mpr
          ((realize_isActiveEventFOM σ e 0 1 2 y).mp hy)
      refine ⟨y, ?_⟩
      rw [FOMFormula.realize_and]
      refine ⟨hy', (hrank_eq (fun i => Sum.inr i) (fun i => Sum.inl i)
        (Sum.elim (lexEquiv.symm ⟨pos.val, lt_of_lt_of_le pos.isLt hL_le⟩) y) hy).mpr ?_⟩
      change eventTokPos σ e (y 0) (y 1) (y 2) =
        lexRank (lexEquiv.symm ⟨pos.val, lt_of_lt_of_le pos.isLt hL_le⟩)
      rw [hypos]
      exact (congrArg Fin.val (lexEquiv.apply_symm_apply
        ⟨pos.val, lt_of_lt_of_le pos.isLt hL_le⟩)).symm
    · intro x hx
      let x' : Fin 3 → Fin n := x
      have hdom_eq : (ancToTermWordInterp σ).domain =
          FOMFormula.exs 3 (FOMFormula.and
            (isActiveEventFOM σ (Sum.inr 0) (Sum.inr 1) (Sum.inr 2))
            (eventRankEqFOM σ (fun i => Sum.inr i) (fun i => Sum.inl i))) := rfl
      have hx' : (ancToTermWordInterp σ).domain.Realize x' := hx
      rw [hdom_eq, FOMFormula.realize_exs] at hx'
      obtain ⟨y, hyand⟩ := hx'
      rw [FOMFormula.realize_and] at hyand
      obtain ⟨hy0, hreq⟩ := hyand
      have hy : (isActiveEventFOM σ (0 : Fin 3) 1 2).Realize y :=
        (realize_isActiveEventFOM σ e 0 1 2 y).mpr
          ((realize_isActiveEventFOM σ e (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)
            (Sum.elim x' y)).mp hy0)
      have hpeq := (hrank_eq (fun i => Sum.inr i) (fun i => Sum.inl i)
        (Sum.elim x' y) hy).mp hreq
      refine ⟨⟨lexRank x', hpeq ▸ hpos_lt hy⟩, ?_⟩
      apply lexEquiv.injective
      rw [lexEquiv.apply_symm_apply]; rfl
    · intro p₁ p₂ hlt
      change (lexEquiv (lexEquiv.symm _)).val < (lexEquiv (lexEquiv.symm _)).val
      simpa only [Equiv.apply_symm_apply] using Fin.lt_def.mp hlt
  obtain ⟨hc, hu⟩ := hunrank
  refine ⟨hc.symm ▸ t.toTokens_length_pos, OrderedStruct.ext hc fun {r} R x => ?_⟩
  let env : Fin r × Fin 3 → Fin n :=
    fun p => (ancToTermWordInterp σ).unrank T.toAncOrderedStruct (x p.1) p.2
  have hux : ∀ j : Fin r,
      lexRank (fun i : Fin 3 => env (j, i)) = (Fin.cast hc (x j)).val := fun j => by
    have h1 := hu (x j)
    change lexRank ((ancToTermWordInterp σ).unrank T.toAncOrderedStruct (x j)) = _
    rw [h1]
    exact congrArg Fin.val (lexEquiv.apply_symm_apply _)
  cases R with
  | lt =>
      have hrel_eq : (ancToTermWordInterp σ).rel (WordRel.lt : (wordLanguage _).Relations 2) =
          FOMFormula.tupleLt (fun i => (0, i)) (fun i => (1, i)) := rfl
      change ((ancToTermWordInterp σ).rel (WordRel.lt : (wordLanguage _).Relations 2)).Realize env ↔
        (wordStructure t.toTokens).RelMap (WordRel.lt : (wordLanguage _).Relations 2)
          (Fin.cast hc ∘ x)
      rw [hrel_eq, FOMFormula.realize_tupleLt]
      have hlt_rhs : (wordStructure t.toTokens).RelMap
          (WordRel.lt : (wordLanguage _).Relations 2) (Fin.cast hc ∘ x) ↔
          (Fin.cast hc (x 0)).val < (Fin.cast hc (x 1)).val :=
        wordStructure.relMap_ltSymb t.toTokens (Fin.cast hc ∘ x)
      rw [hlt_rhs]
      exact iff_of_eq (congrArg₂ (· < ·) (hux 0) (hux 1))
  | letter tok =>
      have hrel_eq : (ancToTermWordInterp σ).rel
            (WordRel.letter tok : (wordLanguage _).Relations 1) =
          FOMFormula.exs 3 (FOMFormula.and
            (isActiveEventFOM σ (Sum.inr 0) (Sum.inr 1) (Sum.inr 2))
            (FOMFormula.and
              (eventHasTokenFOM σ tok (Sum.inr 0) (Sum.inr 1) (Sum.inr 2))
              (eventRankEqFOM σ (fun i => Sum.inr i) (fun i => Sum.inl (0, i))))) := rfl
      change ((ancToTermWordInterp σ).rel
          (WordRel.letter tok : (wordLanguage _).Relations 1)).Realize env ↔
        (wordStructure t.toTokens).RelMap
          (WordRel.letter tok : (wordLanguage _).Relations 1) (Fin.cast hc ∘ x)
      have hlet_rhs : (wordStructure t.toTokens).RelMap
          (WordRel.letter tok : (wordLanguage _).Relations 1) (Fin.cast hc ∘ x) ↔
          t.toTokens[(Fin.cast hc (x 0)).val] = tok :=
        wordStructure.relMap_letterSymb t.toTokens tok (Fin.cast hc ∘ x)
      rw [hrel_eq, FOMFormula.realize_exs, hlet_rhs]
      have hx0_rank : lexRank (fun i => env (0, i)) = (Fin.cast hc (x 0)).val := hux 0
      constructor
      · rintro ⟨y, hyand⟩
        rw [FOMFormula.realize_and, FOMFormula.realize_and] at hyand
        obtain ⟨hy0, htok0, hreq⟩ := hyand
        have hy : (isActiveEventFOM σ (0 : Fin 3) 1 2).Realize y :=
          (realize_isActiveEventFOM σ e 0 1 2 y).mpr
            ((realize_isActiveEventFOM σ e (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) _).mp hy0)
        have hpeq := (hrank_eq (fun i => Sum.inr i) (fun i => Sum.inl (0, i))
          (Sum.elim env y) hy).mp hreq
        have hpeq' : eventTokPos σ e (y 0) (y 1) (y 2) = (Fin.cast hc (x 0)).val :=
          hpeq.trans hx0_rank
        have hv := (htok_val hy (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) _ rfl rfl rfl tok).mp htok0
        simpa only [hpeq'] using hv
      · intro hget
        obtain ⟨y, hy, hypos⟩ := hsurj_pos (Fin.cast hc (x 0))
        have hy' : (isActiveEventFOM σ (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)).Realize
            (Sum.elim env y) :=
          (realize_isActiveEventFOM σ e (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) _).mpr
            ((realize_isActiveEventFOM σ e 0 1 2 y).mp hy)
        refine ⟨y, ?_⟩
        rw [FOMFormula.realize_and, FOMFormula.realize_and]
        exact ⟨hy',
          (htok_val hy (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) _ rfl rfl rfl tok).mpr
            (by simpa only [hypos] using hget),
          (hrank_eq (fun i => Sum.inr i) (fun i => Sum.inl (0, i))
            (Sum.elim env y) hy).mpr (hypos.trans hx0_rank.symm)⟩

/-- **Lemma 3.1 (Reverse, `lem:term-anc`)**: Transforming any labelled ordered tree in ancestor
representation isomorphic to a sorted term tree (under an arbitrary node ordering) into the
corresponding parenthesized term string is FOM-computable. -/
theorem anc_to_termWord_fomComputable (s : S) :
    FOMComputableOn
      (fun M : OrderedStruct (treeAncLanguage σ.maxRank σ.Op) =>
        ∃ (t : SortedTerm σ s) (T : KOrderedTree σ.maxRank σ.Op M.size),
          M = T.toAncOrderedStruct ∧ Nonempty (T.Iso t.toTree))
      (fun _M hM => (Classical.choose hM).toWordOrderedStruct) := by
  refine FOMComputableOn.of_interp (ancToTermWordInterp σ)
    (fun M hM => by
      obtain ⟨T, hMT, ⟨e⟩⟩ := Classical.choose_spec hM
      rw [hMT]
      exact (ancToTermWordInterp_map σ T (Classical.choose hM) e).1)
    (fun M hM => by
      obtain ⟨T, hMT, ⟨e⟩⟩ := Classical.choose_spec hM
      obtain ⟨hpos, hm⟩ := ancToTermWordInterp_map σ T (Classical.choose hM) e
      exact (mapOfPos_eq_of_eq (ancToTermWordInterp σ) hMT _ hpos).trans hm)

end AncToTermWord

end SortedTerm

/-! ### Single-sorted `Term σ` specializations of Lemma 3.1 -/

namespace Term

variable {σ : RankedAlphabet}

/-- Embed a single-sorted term `t : Term σ` as a `Unit`-sorted `SortedTerm`. -/
@[expose] def toSortedTerm : Term σ → SortedTerm σ.toSortedSignature ()
  | .node f args =>
      SortedTerm.app (σ := σ.toSortedSignature) f fun i : Fin (σ.rank f) => (args i).toSortedTerm

theorem toSortedTerm_node (f : σ.Sym) (args : Fin (σ.rank f) → Term σ) :
    (Term.node f args).toSortedTerm =
      SortedTerm.app (σ := σ.toSortedSignature) f fun i : Fin (σ.rank f) =>
        (args i).toSortedTerm := by rfl

/-- Recover a single-sorted `Term σ` from a `Unit`-sorted `SortedTerm`. -/
@[expose] def ofSortedTerm : {u : Unit} → SortedTerm σ.toSortedSignature u → Term σ
  | _, .app f args => .node f fun i => ofSortedTerm (args i)

@[simp] theorem ofSortedTerm_toSortedTerm : ∀ t : Term σ, ofSortedTerm t.toSortedTerm = t
  | .node f args => by
      simp only [toSortedTerm, ofSortedTerm]
      congr 1; funext i; exact ofSortedTerm_toSortedTerm (args i)

@[simp] theorem toSortedTerm_ofSortedTerm :
    ∀ {u : Unit} (t : SortedTerm σ.toSortedSignature u), (ofSortedTerm t).toSortedTerm = t
  | (), .app f args => by
      simp only [ofSortedTerm, toSortedTerm]
      congr 1; funext i; exact toSortedTerm_ofSortedTerm (args i)

/-- Parenthesized token string of a single-sorted term `t ∈ T(Σ)`. -/
@[expose] def toTokens (t : Term σ) : List (SortedTermToken σ.toSortedSignature) :=
  t.toSortedTerm.toTokens

/-- Word structure of a single-sorted term `t ∈ T(Σ)`. -/
@[expose] def toWordOrderedStruct (t : Term σ) :
    OrderedStruct (wordLanguage (SortedTermToken σ.toSortedSignature)) :=
  t.toSortedTerm.toWordOrderedStruct

/-- Canonical `σ.maxRank`-ordered tree of a single-sorted term `t ∈ T(Σ)`. -/
@[expose] def toTree (t : Term σ) : KOrderedTree σ.maxRank σ.Sym t.toSortedTerm.size :=
  t.toSortedTerm.toTree

/-- Ancestor-representation `OrderedStruct` of a single-sorted term `t ∈ T(Σ)`. -/
@[expose] def toAncOrderedStruct (t : Term σ) :
    OrderedStruct (treeAncLanguage σ.maxRank σ.Sym) :=
  t.toSortedTerm.toAncOrderedStruct

/-- **Lemma 3.1 (`lem:term-anc`, forward, single-sorted)**: Converting a term `t ∈ T(Σ)` viewed
as a parenthesized string to its ordered tree in ancestor representation is FOM-computable. -/
theorem term_to_anc_fomComputable (σ : RankedAlphabet) :
    FOMComputableOn
      (fun M : OrderedStruct (wordLanguage (SortedTermToken σ.toSortedSignature)) =>
        ∃ t : Term σ, M = t.toWordOrderedStruct)
      (fun _M hM => (Classical.choose hM).toAncOrderedStruct) := by
  refine FOMComputableOn.of_interp (SortedTerm.termWordToAncInterp σ.toSortedSignature)
    (fun M hM => by
      have heq := Classical.choose_spec hM
      rw [heq]; exact (SortedTerm.termWordToAncInterp_map σ.toSortedSignature
        (Classical.choose hM).toSortedTerm).1)
    (fun M hM => by
      have heq := Classical.choose_spec hM
      obtain ⟨hpos, hm⟩ := SortedTerm.termWordToAncInterp_map σ.toSortedSignature
        (Classical.choose hM).toSortedTerm
      exact (mapOfPos_eq_of_eq (SortedTerm.termWordToAncInterp σ.toSortedSignature)
        heq _ hpos).trans hm)

/-- **Lemma 3.1 (`lem:term-anc`, reverse, single-sorted)**: Converting any ordered tree in ancestor
representation isomorphic to `t.toTree` into the parenthesized string of `t ∈ T(Σ)` is
FOM-computable. -/
theorem anc_to_term_fomComputable (σ : RankedAlphabet) :
    FOMComputableOn
      (fun M : OrderedStruct (treeAncLanguage σ.maxRank σ.Sym) =>
        ∃ (t : Term σ) (T : KOrderedTree σ.maxRank σ.Sym M.size),
          M = T.toAncOrderedStruct ∧ Nonempty (T.Iso t.toTree))
      (fun _M hM => (Classical.choose hM).toWordOrderedStruct) := by
  refine FOMComputableOn.of_interp (SortedTerm.ancToTermWordInterp σ.toSortedSignature)
    (fun M hM => by
      obtain ⟨T, hMT, ⟨e⟩⟩ := Classical.choose_spec hM
      rw [hMT]
      exact (SortedTerm.ancToTermWordInterp_map σ.toSortedSignature T
        (Classical.choose hM).toSortedTerm e).1)
    (fun M hM => by
      obtain ⟨T, hMT, ⟨e⟩⟩ := Classical.choose_spec hM
      obtain ⟨hpos, hm⟩ := SortedTerm.ancToTermWordInterp_map σ.toSortedSignature T
        (Classical.choose hM).toSortedTerm e
      exact (mapOfPos_eq_of_eq (SortedTerm.ancToTermWordInterp σ.toSortedSignature)
        hMT _ hpos).trans hm)

end Term

end Papers.arxiv_1704_08705
