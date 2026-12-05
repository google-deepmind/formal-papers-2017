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

public import Papers.arxiv_1704_08705.NormalFormHierDef
public import Papers.arxiv_1704_08705.TermAncRep
import Mathlib.Tactic.Linarith

/-!
# Ranked Term Trees and TSLP Trees from Normal-Form Hierarchical Definitions (Section 5)

Constructs the first half of the combinatorial translation in Section 5 (`Theorem 5.2`,
`thm:main-tslp`) of `arXiv:1704.08705`:

* Ranked term trees (`IsRankedTermTree`), well-founded extraction of subterms (`subtermAt`) and
  contexts (`contextAt`), and exact agreement with `Term.toTree`.
* Canonical `(v, w)` lexicographic enumeration of `P.patterns` (`patCodes`, `patNode`, `patIdx`).
* The ordered tree `tslpTree` over `CircuitLabel (tslpSignature σ)` obtained from a normal-form
  hierarchical definition `(T, P)`, with exact child/ancestor characterizations and depth equal to
  `P.depth`.
-/

public section

namespace Papers.arxiv_1704_08705

/-! ### Ranked term trees, `subtermAt`, and `contextAt` -/

section RankedTermTree

/-- Predicate characterizing a `σ.maxRank`-ordered `σ.Sym`-labelled tree arising from a valid term
over the ranked alphabet `σ`: every node carries a unique symbol `f` and has children at exactly
indices `i < σ.rank f`. -/
@[expose] def IsRankedTermTree (σ : RankedAlphabet) {n : ℕ}
    (T : KOrderedTree σ.maxRank σ.Sym n) : Prop :=
  (∀ v : Fin n, ∃! f : σ.Sym, T.label v f) ∧
  (∀ v : Fin n, ∀ f : σ.Sym, T.label v f →
    ∀ i : Fin σ.maxRank, (T.succ v i).isSome ↔ i.val < σ.rank f)

/-- `tslpSignature σ` always has maximal rank `max 2 σ.maxRank ≥ 2`. -/
theorem tslpSignature_maxRank (σ : RankedAlphabet) :
    (tslpSignature σ).maxRank = max 2 σ.maxRank := by
  apply le_antisymm
  · refine Finset.sup_le fun op _ => ?_
    cases op with
    | termOp f => exact (σ.rank_le_maxRank f).trans (Nat.le_max_right 2 _)
    | ctxOp f _ => exact (Nat.sub_le _ 1).trans ((σ.rank_le_maxRank f).trans (Nat.le_max_right 2 _))
    | sub => exact Nat.le_max_left 2 _
    | comp => exact Nat.le_max_left 2 _
  · refine max_le ?_ ?_
    · exact (tslpSignature σ).arity_le_maxRank .sub
    · refine Finset.sup_le fun f _ => ?_
      exact (tslpSignature σ).arity_le_maxRank (.termOp f)

theorem two_le_tslpSignature_maxRank (σ : RankedAlphabet) :
    2 ≤ (tslpSignature σ).maxRank := by
  rw [tslpSignature_maxRank]; exact Nat.le_max_left 2 _

theorem max_one_tslpSignature_maxRank (σ : RankedAlphabet) :
    max 1 (tslpSignature σ).maxRank = (tslpSignature σ).maxRank := by
  have := two_le_tslpSignature_maxRank σ; omega

theorem rank_le_tslpK (σ : RankedAlphabet) (f : σ.Sym) :
    σ.rank f ≤ max 1 (tslpSignature σ).maxRank :=
  ((σ.rank_le_maxRank f).trans (by rw [tslpSignature_maxRank]; exact Nat.le_max_right 2 _)).trans
    (Nat.le_max_right 1 _)

theorem two_le_tslpK (σ : RankedAlphabet) : 2 ≤ max 1 (tslpSignature σ).maxRank :=
  (two_le_tslpSignature_maxRank σ).trans (Nat.le_max_right 1 _)

namespace KOrderedTree

variable {σ : RankedAlphabet} {n : ℕ}

/-- The unique function symbol labelling vertex `v` of a ranked term tree. -/
noncomputable def rankedOp (T : KOrderedTree σ.maxRank σ.Sym n) (hT : IsRankedTermTree σ T)
    (v : Fin n) : σ.Sym :=
  Classical.choose (hT.1 v)

theorem rankedOp_label (T : KOrderedTree σ.maxRank σ.Sym n) (hT : IsRankedTermTree σ T)
    (v : Fin n) : T.label v (T.rankedOp hT v) :=
  (Classical.choose_spec (hT.1 v)).1

theorem rankedOp_eq_of_label (T : KOrderedTree σ.maxRank σ.Sym n) (hT : IsRankedTermTree σ T)
    {v : Fin n} {f : σ.Sym} (hf : T.label v f) : T.rankedOp hT v = f :=
  ((Classical.choose_spec (hT.1 v)).2 f hf).symm

/-- The `i`-th child (`i : Fin (σ.rank f)`) of node `v` in a ranked term tree. -/
noncomputable def rankedChild (T : KOrderedTree σ.maxRank σ.Sym n) (hT : IsRankedTermTree σ T)
    (v : Fin n) (i : Fin (σ.rank (T.rankedOp hT v))) : Fin n :=
  let i' : Fin σ.maxRank := ⟨i.val, lt_of_lt_of_le i.isLt (σ.rank_le_maxRank _)⟩
  (T.succ v i').get ((hT.2 v _ (T.rankedOp_label hT v) i').mpr i.isLt)

theorem rankedChild_spec (T : KOrderedTree σ.maxRank σ.Sym n) (hT : IsRankedTermTree σ T)
    (v : Fin n) (i : Fin (σ.rank (T.rankedOp hT v))) :
    T.succ v ⟨i.val, lt_of_lt_of_le i.isLt (σ.rank_le_maxRank _)⟩ = some (T.rankedChild hT v i) :=
  (Option.some_get _).symm

theorem succ_eq_none_of_ge_rank (T : KOrderedTree σ.maxRank σ.Sym n) (hT : IsRankedTermTree σ T)
    (v : Fin n) {i : Fin σ.maxRank} (hi : ¬ i.val < σ.rank (T.rankedOp hT v)) :
    T.succ v i = none := by
  cases hs : T.succ v i with
  | none => rfl
  | some c =>
      exact absurd ((hT.2 v _ (T.rankedOp_label hT v) i).mp (by simp [hs])) hi

/-- Well-founded extraction of the subterm `T[v] ∈ T(Σ)` rooted at node `v`. -/
noncomputable def subtermAt (T : KOrderedTree σ.maxRank σ.Sym n) (hT : IsRankedTermTree σ T) :
    Fin n → Term σ :=
  (T.toKOrderedGraph.isAcyclic_iff_wf.mp T.acyclic).fix (C := fun _ => Term σ) fun v rec =>
    Term.node (T.rankedOp hT v) fun i => rec (T.rankedChild hT v i) ⟨_, T.rankedChild_spec hT v i⟩

theorem subtermAt_eq (T : KOrderedTree σ.maxRank σ.Sym n) (hT : IsRankedTermTree σ T)
    (v : Fin n) (f : σ.Sym) (hf : T.label v f) (c : Fin (σ.rank f) → Fin n)
    (hc : ∀ i : Fin (σ.rank f),
      T.succ v ⟨i.val, lt_of_lt_of_le i.isLt (σ.rank_le_maxRank f)⟩ = some (c i)) :
    T.subtermAt hT v = .node f fun i => T.subtermAt hT (c i) := by
  unfold subtermAt
  rw [WellFounded.fix_eq]
  have hfeq : T.rankedOp hT v = f := T.rankedOp_eq_of_label hT hf
  have hgen : ∀ (g : σ.Sym) (hg : T.rankedOp hT v = g) (c' : Fin (σ.rank g) → Fin n)
      (hc' : ∀ i : Fin (σ.rank g),
        T.succ v ⟨i.val, lt_of_lt_of_le i.isLt (σ.rank_le_maxRank g)⟩ = some (c' i)),
      Term.node (T.rankedOp hT v) (fun i => T.subtermAt hT (T.rankedChild hT v i)) =
        Term.node g (fun i => T.subtermAt hT (c' i)) := by
    intro g hg c' hc'
    subst hg
    congr 1; funext i
    have hce : T.rankedChild hT v i = c' i :=
      Option.some.inj ((T.rankedChild_spec hT v i).symm.trans (hc' i))
    rw [hce]
  exact hgen f hfeq c hc

/-- Well-founded extraction of the context `T[v, w] ∈ C(Σ)` for `v ≺_T w` (returning `.hole` when
`¬ T.ProperAnc v w`). -/
noncomputable def contextAt (T : KOrderedTree σ.maxRank σ.Sym n) (hT : IsRankedTermTree σ T)
    (v w : Fin n) : Context σ :=
  (T.toKOrderedGraph.isAcyclic_iff_wf.mp T.acyclic).fix (C := fun _ => Context σ) (fun u rec =>
    let _ := Classical.dec (T.ProperAnc u w)
    if hpa : T.ProperAnc u w then
      let f := T.rankedOp hT u
      let hex := T.exists_first_child_of_properAnc hpa
      let iRaw := Classical.choose hex
      let c := Classical.choose (Classical.choose_spec hex)
      have hsp := Classical.choose_spec (Classical.choose_spec hex)
      have hilt : iRaw.val < σ.rank f :=
        (hT.2 u f (T.rankedOp_label hT u) iRaw).mp (Option.isSome_iff_exists.mpr ⟨c, hsp.1⟩)
      let idx : Fin (σ.rank f) := ⟨iRaw.val, hilt⟩
      Context.node f idx (rec c ⟨iRaw, hsp.1⟩) fun j => T.subtermAt hT (T.rankedChild hT u j.1)
    else Context.hole) v

theorem contextAt_of_not_properAnc (T : KOrderedTree σ.maxRank σ.Sym n)
    (hT : IsRankedTermTree σ T) {v w : Fin n} (h : ¬ T.ProperAnc v w) :
    T.contextAt hT v w = .hole := by
  classical
  unfold contextAt; rw [WellFounded.fix_eq]; simp [h]

theorem contextAt_step (T : KOrderedTree σ.maxRank σ.Sym n) (hT : IsRankedTermTree σ T)
    {v w : Fin n} (hpa : T.ProperAnc v w) (f : σ.Sym) (hf : T.label v f)
    (idx : Fin (σ.rank f)) (c : Fin (σ.rank f) → Fin n)
    (hc : ∀ i : Fin (σ.rank f),
      T.succ v ⟨i.val, lt_of_lt_of_le i.isLt (σ.rank_le_maxRank f)⟩ = some (c i))
    (hanc : T.Anc (c idx) w) :
    T.contextAt hT v w =
      .node f idx (T.contextAt hT (c idx) w) fun j => T.subtermAt hT (c j.1) := by
  classical
  unfold contextAt
  rw [WellFounded.fix_eq]
  simp only [hpa, ↓reduceDIte]
  have hfeq : T.rankedOp hT v = f := T.rankedOp_eq_of_label hT hf
  have hgen : ∀ (g : σ.Sym) (hg : T.rankedOp hT v = g) (idx' : Fin (σ.rank g))
      (c' : Fin (σ.rank g) → Fin n)
      (hc' : ∀ i : Fin (σ.rank g),
        T.succ v ⟨i.val, lt_of_lt_of_le i.isLt (σ.rank_le_maxRank g)⟩ = some (c' i))
      (hanc' : T.Anc (c' idx') w),
      let hex := T.exists_first_child_of_properAnc hpa
      let iRaw := Classical.choose hex
      let c₀ := Classical.choose (Classical.choose_spec hex)
      let hsp := Classical.choose_spec (Classical.choose_spec hex)
      let hilt : iRaw.val < σ.rank (T.rankedOp hT v) :=
        (hT.2 v _ (T.rankedOp_label hT v) iRaw).mp (Option.isSome_iff_exists.mpr ⟨c₀, hsp.1⟩)
      Context.node (T.rankedOp hT v) ⟨iRaw.val, hilt⟩ (T.contextAt hT c₀ w)
        (fun j => T.subtermAt hT (T.rankedChild hT v j.1)) =
      Context.node g idx' (T.contextAt hT (c' idx') w) (fun j => T.subtermAt hT (c' j.1)) := by
    intro g hg idx' c' hc' hanc'
    subst hg
    set hex := T.exists_first_child_of_properAnc hpa
    set iRaw := Classical.choose hex
    set c₀ := Classical.choose (Classical.choose_spec hex)
    have hsp := Classical.choose_spec (Classical.choose_spec hex)
    have huniq := T.first_child_unique hsp.1 (hc' idx') hsp.2 hanc'
    have hidx_eq : (⟨iRaw.val, (hT.2 v _ (T.rankedOp_label hT v) iRaw).mp
        (Option.isSome_iff_exists.mpr ⟨c₀, hsp.1⟩)⟩ : Fin (σ.rank (T.rankedOp hT v))) = idx' :=
      Fin.ext (congrArg (Fin.val : Fin σ.maxRank → ℕ) huniq.1)
    have hc0_eq : c₀ = c' idx' := huniq.2
    have hsub : ∀ (a b : Fin (σ.rank (T.rankedOp hT v))) (hab : a = b)
        (s₁ s₂ : Context σ) (hs : s₁ = s₂)
        (o₁ : {j // j ≠ a} → Term σ) (o₂ : {j // j ≠ b} → Term σ)
        (ho : ∀ j (hj : j ≠ a), o₁ ⟨j, hj⟩ = o₂ ⟨j, hab ▸ hj⟩),
        Context.node (T.rankedOp hT v) a s₁ o₁ = Context.node (T.rankedOp hT v) b s₂ o₂ := by
      rintro a _ rfl s _ rfl o₁ o₂ ho
      congr 1; funext ⟨j, hj⟩; exact ho j hj
    exact hsub _ idx' hidx_eq _ _ (congrArg (fun z => T.contextAt hT z w) hc0_eq) _ _ fun j _ => by
      have hce : T.rankedChild hT v j = c' j :=
        Option.some.inj ((T.rankedChild_spec hT v j).symm.trans (hc' j))
      rw [hce]
  exact hgen f hfeq idx c hc hanc

theorem contextAt_edge (T : KOrderedTree σ.maxRank σ.Sym n) (hT : IsRankedTermTree σ T)
    {v w : Fin n} (f : σ.Sym) (hf : T.label v f)
    (idx : Fin (σ.rank f)) (c : Fin (σ.rank f) → Fin n)
    (hc : ∀ i : Fin (σ.rank f),
      T.succ v ⟨i.val, lt_of_lt_of_le i.isLt (σ.rank_le_maxRank f)⟩ = some (c i))
    (hw : c idx = w) :
    T.contextAt hT v w =
      .node f idx .hole fun j => T.subtermAt hT (c j.1) := by
  have hpa : T.ProperAnc v w := Relation.TransGen.single ⟨_, hw ▸ hc idx⟩
  rw [T.contextAt_step hT hpa f hf idx c hc (hw ▸ T.anc_refl w), hw,
    T.contextAt_of_not_properAnc hT (T.properAnc_irrefl w)]

theorem contextAt_substTerm (T : KOrderedTree σ.maxRank σ.Sym n) (hT : IsRankedTermTree σ T)
    {v w : Fin n} (hpa : T.ProperAnc v w) :
    (T.contextAt hT v w).substTerm (T.subtermAt hT w) = T.subtermAt hT v := by
  induction v using (T.toKOrderedGraph.isAcyclic_iff_wf.mp T.acyclic).induction with
  | h v ih =>
      set f := T.rankedOp hT v
      have hf := T.rankedOp_label hT v
      obtain ⟨iRaw, c₀, hc0, hc0w⟩ := T.exists_first_child_of_properAnc hpa
      have hilt : iRaw.val < σ.rank f :=
        (hT.2 v f hf iRaw).mp (Option.isSome_iff_exists.mpr ⟨c₀, hc0⟩)
      let idx : Fin (σ.rank f) := ⟨iRaw.val, hilt⟩
      have hc0_eq : T.rankedChild hT v idx = c₀ :=
        Option.some.inj ((T.rankedChild_spec hT v idx).symm.trans hc0)
      rw [T.contextAt_step hT hpa f hf idx (T.rankedChild hT v) (T.rankedChild_spec hT v)
          (hc0_eq.symm ▸ hc0w),
        T.subtermAt_eq hT v f hf (T.rankedChild hT v) (T.rankedChild_spec hT v)]
      simp only [Context.substTerm_node]
      congr 1; funext j
      by_cases hj : j = idx
      · subst hj; simp only [dite_true]
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp (hc0_eq.symm ▸ hc0w) with heq | hpa'
        · rw [← heq, T.contextAt_of_not_properAnc hT (T.properAnc_irrefl w)]; rfl
        · exact ih (T.rankedChild hT v idx) ⟨_, T.rankedChild_spec hT v idx⟩ hpa'
      · simp only [hj, dite_false]

theorem contextAt_comp (T : KOrderedTree σ.maxRank σ.Sym n) (hT : IsRankedTermTree σ T)
    {v u w : Fin n} (h1 : T.ProperAnc v u) (h2 : T.ProperAnc u w) :
    (T.contextAt hT v u).comp (T.contextAt hT u w) = T.contextAt hT v w := by
  induction v using (T.toKOrderedGraph.isAcyclic_iff_wf.mp T.acyclic).induction with
  | h v ih =>
      set f := T.rankedOp hT v
      have hf := T.rankedOp_label hT v
      obtain ⟨iRaw, c₀, hc0, hc0u⟩ := T.exists_first_child_of_properAnc h1
      have hilt : iRaw.val < σ.rank f :=
        (hT.2 v f hf iRaw).mp (Option.isSome_iff_exists.mpr ⟨c₀, hc0⟩)
      let idx : Fin (σ.rank f) := ⟨iRaw.val, hilt⟩
      have hc0_eq : T.rankedChild hT v idx = c₀ :=
        Option.some.inj ((T.rankedChild_spec hT v idx).symm.trans hc0)
      have hc0_u : T.Anc (T.rankedChild hT v idx) u := hc0_eq.symm ▸ hc0u
      have hc0_w : T.Anc (T.rankedChild hT v idx) w :=
        T.anc_trans hc0_u (Relation.TransGen.to_reflTransGen h2)
      rw [T.contextAt_step hT h1 f hf idx (T.rankedChild hT v) (T.rankedChild_spec hT v) hc0_u,
        T.contextAt_step hT (T.properAnc_trans h1 h2) f hf idx (T.rankedChild hT v)
          (T.rankedChild_spec hT v) hc0_w]
      simp only [Context.comp_node]
      congr 1
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hc0_u with heq | hpa'
      · rw [← heq, T.contextAt_of_not_properAnc hT (T.properAnc_irrefl u)]; rfl
      · exact ih (T.rankedChild hT v idx) ⟨_, T.rankedChild_spec hT v idx⟩ hpa'

end KOrderedTree

/-! ### Agreement of `Term.toTree` with `IsRankedTermTree` and `subtermAt` -/

theorem Term.toSortedTerm_size {σ : RankedAlphabet} :
    ∀ t : Term σ, t.toSortedTerm.size = t.size
  | .node f args => by
      simp only [Term.toSortedTerm, SortedTerm.size, Term.size]
      congr 1; refine Finset.sum_congr rfl fun i _ => toSortedTerm_size (args i)

private theorem sortedTerm_nodeOp_and_succ {σ : RankedAlphabet} :
    ∀ {u : Unit} (t : SortedTerm σ.toSortedSignature u) (v : Fin t.size)
      (i : Fin σ.toSortedSignature.maxRank),
      (t.nodeSucc v i).isSome ↔ i.val < σ.toSortedSignature.arity (t.nodeOp v)
  | _, .app f args, v, i => by
      by_cases hv : v.val = 0
      · have hv0 : v = ⟨0, SortedTerm.size_pos _⟩ := Fin.ext hv; subst hv0
        rw [SortedTerm.nodeOp_root, SortedTerm.nodeSucc_root]
        by_cases hi : i.val < σ.toSortedSignature.arity f
        · simp [hi]
        · simp [hi]
      · have hlt : v.val - 1 < ∑ j : Fin (σ.toSortedSignature.arity f), (args j).size := by
          have := v.isLt; simp only [SortedTerm.size_app] at this; omega
        let p := blockDecomp (fun j => (args j).size) (v.val - 1) hlt
        have hv_eq : v = SortedTerm.childNode args p.1 p.2 := Fin.ext (by
          rw [SortedTerm.childNode_val]; dsimp only [p]
          have := blockStart_blockDecomp (fun j => (args j).size) (v.val - 1) hlt
          omega)
        rw [hv_eq, SortedTerm.nodeOp_childNode, SortedTerm.nodeSucc_childNode,
          Option.isSome_map]
        exact sortedTerm_nodeOp_and_succ (args p.1) p.2 i

theorem SortedTerm.toTree_isRankedTermTree {σ : RankedAlphabet}
    (t : SortedTerm σ.toSortedSignature ()) :
    IsRankedTermTree σ t.toTree := by
  refine ⟨fun v => ⟨t.nodeOp v, rfl, fun f hf => hf.symm⟩, fun v f hf i => ?_⟩
  change t.nodeOp v = f at hf
  subst hf
  exact sortedTerm_nodeOp_and_succ t v i

theorem Term.toTree_isRankedTermTree {σ : RankedAlphabet} (t : Term σ) :
    IsRankedTermTree σ t.toTree :=
  t.toSortedTerm.toTree_isRankedTermTree

private theorem subtermAt_sortedTerm_toTree {σ : RankedAlphabet} :
    ∀ {u : Unit} (t : SortedTerm σ.toSortedSignature u),
      t.toTree.subtermAt t.toTree_isRankedTermTree ⟨0, t.size_pos⟩ = Term.ofSortedTerm t
  | _, .app f args => by
      set t : SortedTerm σ.toSortedSignature () := .app f args
      have hT : IsRankedTermTree σ t.toTree := t.toTree_isRankedTermTree
      let c : Fin (σ.rank f) → Fin t.size :=
        fun i => SortedTerm.childNode args i ⟨0, (args i).size_pos⟩
      have hc : ∀ i : Fin (σ.rank f),
          t.toTree.succ ⟨0, t.size_pos⟩
            ⟨i.val, lt_of_lt_of_le i.isLt (σ.rank_le_maxRank f)⟩ = some (c i) := fun i => by
        change t.nodeSucc ⟨0, t.size_pos⟩ _ = some (c i)
        rw [SortedTerm.nodeSucc_root]
        have hi : i.val < σ.toSortedSignature.arity f := i.isLt
        simp only [hi, ↓reduceDIte]; rfl
      have hlab0 : t.toTree.label ⟨0, t.size_pos⟩ (f : σ.Sym) := SortedTerm.nodeOp_root args
      rw [t.toTree.subtermAt_eq hT ⟨0, t.size_pos⟩ (f : σ.Sym) hlab0 c hc]
      change Term.node f _ = Term.node f _
      congr 1; funext i
      have hsub : ∀ (w : Fin (args i).size),
          t.toTree.subtermAt hT (SortedTerm.childNode args i w) =
            (args i).toTree.subtermAt (args i).toTree_isRankedTermTree w := by
        intro w
        set Ti := (args i).toTree
        have hTi : IsRankedTermTree σ Ti := (args i).toTree_isRankedTermTree
        induction w using (Ti.toKOrderedGraph.isAcyclic_iff_wf.mp Ti.acyclic).induction with
        | h w ih =>
            set g := Ti.rankedOp hTi w
            have hg : Ti.label w g := Ti.rankedOp_label hTi w
            have hgt : t.toTree.label (SortedTerm.childNode args i w) g :=
              (SortedTerm.nodeOp_childNode args i w).trans hg
            have hct : ∀ j : Fin (σ.rank g),
                t.toTree.succ (SortedTerm.childNode args i w)
                  ⟨j.val, lt_of_lt_of_le j.isLt (σ.rank_le_maxRank g)⟩ =
                  some (SortedTerm.childNode args i (Ti.rankedChild hTi w j)) := fun j => by
              have h1 := SortedTerm.nodeSucc_childNode args i w
                ⟨j.val, lt_of_lt_of_le j.isLt (σ.rank_le_maxRank g)⟩
              have hs := Ti.rankedChild_spec hTi w j
              change (args i).nodeSucc w _ = some (Ti.rankedChild hTi w j) at hs
              exact h1.trans (congrArg (Option.map (SortedTerm.childNode args i)) hs)
            rw [t.toTree.subtermAt_eq hT _ g hgt _ hct,
              Ti.subtermAt_eq hTi w g hg (Ti.rankedChild hTi w) (Ti.rankedChild_spec hTi w)]
            congr 1; funext j
            exact ih (Ti.rankedChild hTi w j) ⟨_, Ti.rankedChild_spec hTi w j⟩
      exact (hsub ⟨0, (args i).size_pos⟩).trans (subtermAt_sortedTerm_toTree (args i))

theorem Term.subtermAt_toTree_root {σ : RankedAlphabet} (t : Term σ) :
    t.toTree.subtermAt t.toTree_isRankedTermTree t.toTree.root = t := by
  have h := subtermAt_sortedTerm_toTree t.toSortedTerm
  rw [Term.ofSortedTerm_toSortedTerm] at h
  exact h

end RankedTermTree

/-! ### Canonical `(v, w)` enumeration of `P.patterns` -/

section PatternEnum

variable {k n : ℕ} {A : Type*} {T : KOrderedTree k A n}

/-- Embed a pattern into `Fin n × Fin n`: `.subtree v ↦ (v, v)` and `.context v w ↦ (v, w)`. -/
@[expose] def Pattern.toPair : Pattern n → Fin n × Fin n
  | .subtree v => (v, v)
  | .context v w => (v, w)

theorem Pattern.toPair_subtree (v : Fin n) : (Pattern.subtree v).toPair = (v, v) := by rfl
theorem Pattern.toPair_context (v w : Fin n) : (Pattern.context v w).toPair = (v, w) := by rfl

theorem Pattern.toPair_inj_of_valid {p₁ p₂ : Pattern n}
    (h1 : p₁.IsValid T) (h2 : p₂.IsValid T) (heq : p₁.toPair = p₂.toPair) : p₁ = p₂ := by
  cases p₁ <;> cases p₂ <;> simp only [Pattern.toPair, Prod.mk.injEq] at heq
  · rw [heq.1]
  · exact False.elim (T.properAnc_irrefl _ (heq.1.symm.trans heq.2 ▸ h2))
  · exact False.elim (T.properAnc_irrefl _ (heq.1.trans heq.2.symm ▸ h1))
  · rw [heq.1, heq.2]

namespace HierarchicalDef

/-- Lexicographic codes in `Fin (n * n)` of all patterns in `P.patterns`. -/
noncomputable def patCodes (P : HierarchicalDef T) : Finset (Fin (n * n)) :=
  P.patterns.image fun p => finProdFinEquiv p.toPair

theorem patCodes_card (P : HierarchicalDef T) : P.patCodes.card = P.patterns.card := by
  refine Finset.card_image_of_injOn fun p₁ hp1 p₂ hp2 h => ?_
  exact Pattern.toPair_inj_of_valid (P.all_valid p₁ hp1) (P.all_valid p₂ hp2)
    (finProdFinEquiv.injective h)

theorem patCodes_card_pos (P : HierarchicalDef T) : 0 < P.patCodes.card := by
  rw [P.patCodes_card]; exact Finset.card_pos.mpr ⟨_, P.root_mem⟩

theorem mem_patCodes_iff (P : HierarchicalDef T) (c : Fin (n * n)) :
    c ∈ P.patCodes ↔ ∃ p ∈ P.patterns, finProdFinEquiv p.toPair = c := by
  simp [patCodes]

/-- Pattern corresponding to index `i : Fin P.patCodes.card` in lexicographic `(v, w)` order. -/
noncomputable def patNode (P : HierarchicalDef T) (i : Fin P.patCodes.card) : Pattern n :=
  Classical.choose ((P.mem_patCodes_iff _).mp (Finset.orderEmbOfFin_mem P.patCodes rfl i))

theorem patNode_spec (P : HierarchicalDef T) (i : Fin P.patCodes.card) :
    P.patNode i ∈ P.patterns ∧
      finProdFinEquiv (P.patNode i).toPair = P.patCodes.orderEmbOfFin rfl i :=
  Classical.choose_spec ((P.mem_patCodes_iff _).mp (Finset.orderEmbOfFin_mem P.patCodes rfl i))

theorem patNode_mem (P : HierarchicalDef T) (i : Fin P.patCodes.card) :
    P.patNode i ∈ P.patterns :=
  (P.patNode_spec i).1

theorem patNode_code_strictMono (P : HierarchicalDef T) :
    StrictMono fun i : Fin P.patCodes.card => finProdFinEquiv (P.patNode i).toPair := by
  intro i j hij
  dsimp only
  rw [(P.patNode_spec i).2, (P.patNode_spec j).2]
  exact (P.patCodes.orderEmbOfFin rfl).strictMono hij

theorem patNode_injective (P : HierarchicalDef T) : Function.Injective P.patNode :=
  fun _ _ h => P.patNode_code_strictMono.injective (by rw [h])

/-- Index of a pattern `p ∈ P.patterns` in `Fin P.patCodes.card`. -/
noncomputable def patIdx (P : HierarchicalDef T) {p : Pattern n} (hp : p ∈ P.patterns) :
    Fin P.patCodes.card :=
  have hmem : finProdFinEquiv p.toPair ∈ (P.patCodes : Set _) :=
    Finset.mem_coe.mpr ((P.mem_patCodes_iff _).mpr ⟨p, hp, rfl⟩)
  Classical.choose (Set.mem_range.mp ((P.patCodes.range_orderEmbOfFin rfl).symm ▸ hmem))

theorem patNode_patIdx (P : HierarchicalDef T) {p : Pattern n} (hp : p ∈ P.patterns) :
    P.patNode (P.patIdx hp) = p := by
  have hmem : finProdFinEquiv p.toPair ∈ (P.patCodes : Set _) :=
    Finset.mem_coe.mpr ((P.mem_patCodes_iff _).mpr ⟨p, hp, rfl⟩)
  have hspec := Classical.choose_spec
    (Set.mem_range.mp ((P.patCodes.range_orderEmbOfFin rfl).symm ▸ hmem))
  have hcode : finProdFinEquiv (P.patNode (P.patIdx hp)).toPair = finProdFinEquiv p.toPair :=
    (P.patNode_spec (P.patIdx hp)).2.trans hspec
  exact Pattern.toPair_inj_of_valid (P.all_valid _ (P.patNode_mem _)) (P.all_valid p hp)
    (finProdFinEquiv.injective hcode)

theorem patIdx_patNode (P : HierarchicalDef T) (i : Fin P.patCodes.card) :
    P.patIdx (P.patNode_mem i) = i :=
  P.patNode_injective (P.patNode_patIdx (P.patNode_mem i))

end HierarchicalDef

end PatternEnum

/-! ### Normal-form pattern translation into `tslpTree` -/

section TSLPTree

variable {σ : RankedAlphabet} {n : ℕ} {T : KOrderedTree σ.maxRank σ.Sym n}

namespace HierarchicalDef

/-- Helper: in Type 2 (`∂p = ∅`), the splitting node `u` is uniquely determined by `p`. -/
theorem type2_sub_unique (P : HierarchicalDef T) {v u₁ u₂ : Fin n}
    (h1 : P.directSubpats (.subtree v) = {.context v u₁, .subtree u₁})
    (h2 : P.directSubpats (.subtree v) = {.context v u₂, .subtree u₂}) : u₁ = u₂ := by
  have hm : Pattern.subtree u₁ ∈ P.directSubpats (.subtree v) := by rw [h1]; simp
  rw [h2, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h
  · cases h
  · injection h

theorem type2_ctx_unique (P : HierarchicalDef T) {v u₁ u₂ w : Fin n}
    (hv2 : (Pattern.context v u₂).IsValid T)
    (h1 : P.directSubpats (.context v w) = {.context v u₁, .context u₁ w})
    (h2 : P.directSubpats (.context v w) = {.context v u₂, .context u₂ w}) : u₁ = u₂ := by
  have hm : Pattern.context v u₁ ∈ P.directSubpats (.context v w) := by rw [h1]; simp
  rw [h2, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h
  · injection h
  · injection h with hv _
    exact False.elim (T.properAnc_irrefl _ (hv ▸ hv2))

/-- Exact inverse of `eraseIdx idx`: insert a skip at position `idx`. -/
@[expose] def skipIdx {r : ℕ} (idx : Fin r) (i : Fin (r - 1)) : Fin r :=
  if h : i.val < idx.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem skipIdx_val_of_lt {r : ℕ} (idx : Fin r) (i : Fin (r - 1)) (h : i.val < idx.val) :
    (skipIdx idx i).val = i.val := by unfold skipIdx; simp [h]

theorem skipIdx_val_of_ge {r : ℕ} (idx : Fin r) (i : Fin (r - 1)) (h : ¬ i.val < idx.val) :
    (skipIdx idx i).val = i.val + 1 := by unfold skipIdx; simp [h]

theorem skipIdx_ne {r : ℕ} (idx : Fin r) (i : Fin (r - 1)) : skipIdx idx i ≠ idx := by
  have hi := i.isLt; have hidx := idx.isLt
  unfold skipIdx; split_ifs with h
  · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
  · intro heq; have := congrArg Fin.val heq; dsimp at this; omega

theorem eraseIdx_skipIdx {r : ℕ} (idx : Fin r) (i : Fin (r - 1)) :
    eraseIdx idx (skipIdx idx i) (skipIdx_ne idx i) = i := by
  apply Fin.ext
  by_cases h : i.val < idx.val
  · have hlt : (skipIdx idx i).val < idx.val := by unfold skipIdx; simp [h]
    rw [eraseIdx_val_of_lt (skipIdx_ne idx i) hlt]; unfold skipIdx; simp [h]
  · have hgt : idx.val < (skipIdx idx i).val := by unfold skipIdx; simp [h]; omega
    rw [eraseIdx_val_of_gt (skipIdx_ne idx i) hgt]; unfold skipIdx; simp [h]

theorem skipIdx_eraseIdx {r : ℕ} (idx j : Fin r) (hj : j ≠ idx) :
    skipIdx idx (eraseIdx idx j hj) = j := by
  apply Fin.ext
  by_cases h : j.val < idx.val
  · have hev := eraseIdx_val_of_lt hj h
    unfold skipIdx; simp only [hev, h, ↓reduceDIte]
  · have hgt : idx.val < j.val :=
      lt_of_le_of_ne (Nat.le_of_not_lt h) (fun heq => hj (Fin.ext heq.symm))
    have hev := eraseIdx_val_of_gt hj hgt
    have h2 : ¬ j.val - 1 < idx.val := by omega
    unfold skipIdx; simp only [hev, h2, ↓reduceDIte]; omega

theorem skipIdx_injective {r : ℕ} (idx : Fin r) : Function.Injective (skipIdx idx) := by
  intro i₁ i₂ h
  have h1 := eraseIdx_skipIdx idx i₁
  have h2 := eraseIdx_skipIdx idx i₂
  rw [← h1, ← h2]
  have hcast : ∀ (a b : Fin r) (ha : a ≠ idx) (hb : b ≠ idx), a = b →
      eraseIdx idx a ha = eraseIdx idx b hb := by rintro _ _ _ _ rfl; rfl
  exact hcast _ _ _ _ h

/-- Operator assigned to pattern `p ∈ P.patterns` in the TSLP tree (Section 5). -/
noncomputable def tslpOpOf (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) (p : Pattern n) (hp : p ∈ P.patterns) : TslpOp σ := by
  classical
  exact if hbd : P.boundary p = {p.root} then
    match p, hp, hbd with
    | .subtree v, _, _ => .termOp (T.rankedOp hT v)
    | .context v w, hp, hbd =>
        have hcase : ∃ i : Fin σ.maxRank, T.succ v i = some w := by
          rcases P.normalForm_cases hNF hp with ⟨_, hc, _, _⟩ | ⟨v', w', i, hc, _, hsw, _⟩ |
              ⟨_, _, hc, _, _, _, _⟩ | ⟨_, _, _, _, hbd0, _, _, _⟩
          · cases hc
          · injection hc with hv hw; subst hv; subst hw; exact ⟨i, hsw⟩
          · cases hc
          · rw [hbd0] at hbd; exact absurd hbd (Finset.singleton_ne_empty _).symm
        let iRaw := Classical.choose hcase
        have hilt : iRaw.val < σ.rank (T.rankedOp hT v) :=
          (hT.2 v _ (T.rankedOp_label hT v) iRaw).mp
            (Option.isSome_iff_exists.mpr ⟨w, Classical.choose_spec hcase⟩)
        .ctxOp (T.rankedOp hT v) ⟨iRaw.val, hilt⟩
  else
    match p with
    | .subtree _ => .sub
    | .context _ _ => .comp

/-- Direct-subpattern child at index `i` of pattern `p ∈ P.patterns` in `tslpTree`. -/
noncomputable def tslpChildPat (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) (p : Pattern n) (hp : p ∈ P.patterns)
    (i : Fin (max 1 (tslpSignature σ).maxRank)) : Option (Pattern n) := by
  classical
  exact if hbd : P.boundary p = {p.root} then
    match p, hp, hbd with
    | .subtree v, _, _ =>
        if hi : i.val < σ.rank (T.rankedOp hT v) then
          some (.subtree (T.rankedChild hT v ⟨i.val, hi⟩))
        else none
    | .context v w, hp, hbd =>
        have hcase : ∃ i₀ : Fin σ.maxRank, T.succ v i₀ = some w := by
          rcases P.normalForm_cases hNF hp with ⟨_, hc, _, _⟩ | ⟨v', w', i₀, hc, _, hsw, _⟩ |
              ⟨_, _, hc, _, _, _, _⟩ | ⟨_, _, _, _, hbd0, _, _, _⟩
          · cases hc
          · injection hc with hv hw; subst hv; subst hw; exact ⟨i₀, hsw⟩
          · cases hc
          · rw [hbd0] at hbd; exact absurd hbd (Finset.singleton_ne_empty _).symm
        let iRaw := Classical.choose hcase
        have hilt : iRaw.val < σ.rank (T.rankedOp hT v) :=
          (hT.2 v _ (T.rankedOp_label hT v) iRaw).mp
            (Option.isSome_iff_exists.mpr ⟨w, Classical.choose_spec hcase⟩)
        let idx : Fin (σ.rank (T.rankedOp hT v)) := ⟨iRaw.val, hilt⟩
        if hi : i.val < σ.rank (T.rankedOp hT v) - 1 then
          some (.subtree (T.rankedChild hT v (skipIdx idx ⟨i.val, hi⟩)))
        else none
  else
    match p, hp, hbd with
    | .subtree v, hp, hbd =>
        have hex : ∃ u, P.DirectSubpat (.context v u) (.subtree v) ∧
            P.DirectSubpat (.subtree u) (.subtree v) ∧
            P.directSubpats (.subtree v) = {.context v u, .subtree u} := by
          rcases P.normalForm_cases hNF hp with ⟨v', hc, hbd1, _⟩ | ⟨_, _, _, hc, _, _, _⟩ |
              ⟨v', u, hc, _, h1, h2, h3⟩ | ⟨_, _, _, hc, _, _, _, _⟩
          · injection hc with hv; subst hv; exact absurd hbd1 hbd
          · cases hc
          · injection hc with hv; subst hv; exact ⟨u, h1, h2, h3⟩
          · cases hc
        let u := Classical.choose hex
        if i.val = 0 then some (.context v u)
        else if i.val = 1 then some (.subtree u)
        else none
    | .context v w, hp, hbd =>
        have hex : ∃ u, P.DirectSubpat (.context v u) (.context v w) ∧
            P.DirectSubpat (.context u w) (.context v w) ∧
            P.directSubpats (.context v w) = {.context v u, .context u w} := by
          rcases P.normalForm_cases hNF hp with ⟨_, hc, _, _⟩ | ⟨v', w', _, hc, hbd1, _, _⟩ |
              ⟨_, _, hc, _, _, _, _⟩ | ⟨v', u, w', hc, _, h1, h2, h3⟩
          · cases hc
          · injection hc with hv hw; subst hv; subst hw; exact absurd hbd1 hbd
          · cases hc
          · injection hc with hv hw; subst hv; subst hw; exact ⟨u, h1, h2, h3⟩
        let u := Classical.choose hex
        if i.val = 0 then some (.context v u)
        else if i.val = 1 then some (.context u w)
        else none

theorem tslpOpOf_outSort (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) {p : Pattern n} (hp : p ∈ P.patterns) :
    (tslpSignature σ).outSort (P.tslpOpOf hT hNF p hp) =
      if p.isContext then .ctx else .term := by
  classical
  unfold tslpOpOf
  cases p with
  | subtree v =>
      by_cases hbd : P.boundary (.subtree v) = {v}
      · simp [Pattern.root_subtree, hbd, tslpSignature_outSort_termOp, Pattern.isContext_subtree]
      · simp [Pattern.root_subtree, hbd, tslpSignature_outSort_sub, Pattern.isContext_subtree]
  | context v w =>
      by_cases hbd : P.boundary (.context v w) = {v}
      · simp [Pattern.root_context, hbd, tslpSignature_outSort_ctxOp, Pattern.isContext_context]
      · simp [Pattern.root_context, hbd, tslpSignature_outSort_comp, Pattern.isContext_context]

theorem tslpOpOf_type1_sub (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) {v : Fin n} (hp : Pattern.subtree v ∈ P.patterns)
    (hbd : P.boundary (.subtree v) = {v}) :
    P.tslpOpOf hT hNF (.subtree v) hp = .termOp (T.rankedOp hT v) := by
  classical
  unfold tslpOpOf
  simp only [Pattern.root_subtree, hbd, ↓reduceDIte]

theorem tslpOpOf_type1_ctx (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) {v w : Fin n} (hp : Pattern.context v w ∈ P.patterns)
    (hbd : P.boundary (.context v w) = {v})
    {idx : Fin (σ.rank (T.rankedOp hT v))}
    (hsw : T.succ v ⟨idx.val, lt_of_lt_of_le idx.isLt (σ.rank_le_maxRank _)⟩ = some w) :
    P.tslpOpOf hT hNF (.context v w) hp = .ctxOp (T.rankedOp hT v) idx := by
  classical
  unfold tslpOpOf
  simp only [Pattern.root_context, hbd, ↓reduceDIte]
  congr 1; apply Fin.ext
  have hsp := Classical.choose_spec (show ∃ i : Fin σ.maxRank, T.succ v i = some w from ⟨_, hsw⟩)
  exact congrArg (Fin.val : Fin σ.maxRank → ℕ) (T.edge_disjoint v _ _ w hsp hsw)

theorem tslpOpOf_type2_sub (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) {v : Fin n} (hp : Pattern.subtree v ∈ P.patterns)
    (hbd : P.boundary (.subtree v) = ∅) :
    P.tslpOpOf hT hNF (.subtree v) hp = .sub := by
  classical
  have hne : P.boundary (.subtree v) ≠ {v} := by
    rw [hbd]; exact (Finset.singleton_ne_empty v).symm
  unfold tslpOpOf
  simp only [Pattern.root_subtree, hne, ↓reduceDIte]

theorem tslpOpOf_type2_ctx (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) {v w : Fin n} (hp : Pattern.context v w ∈ P.patterns)
    (hbd : P.boundary (.context v w) = ∅) :
    P.tslpOpOf hT hNF (.context v w) hp = .comp := by
  classical
  have hne : P.boundary (.context v w) ≠ {v} := by
    rw [hbd]; exact (Finset.singleton_ne_empty v).symm
  unfold tslpOpOf
  simp only [Pattern.root_context, hne, ↓reduceDIte]

theorem tslpChildPat_type1_sub (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) {v : Fin n} (hp : Pattern.subtree v ∈ P.patterns)
    (hbd : P.boundary (.subtree v) = {v}) (i : Fin (max 1 (tslpSignature σ).maxRank)) :
    P.tslpChildPat hT hNF (.subtree v) hp i =
      if hi : i.val < σ.rank (T.rankedOp hT v) then
        some (.subtree (T.rankedChild hT v ⟨i.val, hi⟩))
      else none := by
  classical
  unfold tslpChildPat
  simp only [Pattern.root_subtree, hbd, ↓reduceDIte]

theorem tslpChildPat_type1_ctx (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) {v w : Fin n} (hp : Pattern.context v w ∈ P.patterns)
    (hbd : P.boundary (.context v w) = {v})
    {idx : Fin (σ.rank (T.rankedOp hT v))}
    (hsw : T.succ v ⟨idx.val, lt_of_lt_of_le idx.isLt (σ.rank_le_maxRank _)⟩ = some w)
    (i : Fin (max 1 (tslpSignature σ).maxRank)) :
    P.tslpChildPat hT hNF (.context v w) hp i =
      if hi : i.val < σ.rank (T.rankedOp hT v) - 1 then
        some (.subtree (T.rankedChild hT v (skipIdx idx ⟨i.val, hi⟩)))
      else none := by
  classical
  unfold tslpChildPat
  simp only [Pattern.root_context, hbd, ↓reduceDIte]
  have hsp := Classical.choose_spec (show ∃ i₀ : Fin σ.maxRank, T.succ v i₀ = some w from ⟨_, hsw⟩)
  have hidx_eq : (⟨(Classical.choose (show ∃ i₀ : Fin σ.maxRank, T.succ v i₀ = some w from
      ⟨_, hsw⟩)).val, (hT.2 v _ (T.rankedOp_label hT v) _).mp
        (Option.isSome_iff_exists.mpr ⟨w, hsp⟩)⟩ : Fin (σ.rank (T.rankedOp hT v))) = idx :=
    Fin.ext (congrArg (Fin.val : Fin σ.maxRank → ℕ) (T.edge_disjoint v _ _ w hsp hsw))
  simp only [hidx_eq]

theorem tslpChildPat_type2_sub (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) {v u : Fin n} (hp : Pattern.subtree v ∈ P.patterns)
    (hbd : P.boundary (.subtree v) = ∅)
    (hdir : P.directSubpats (.subtree v) = {.context v u, .subtree u})
    (i : Fin (max 1 (tslpSignature σ).maxRank)) :
    P.tslpChildPat hT hNF (.subtree v) hp i =
      if i.val = 0 then some (.context v u) else if i.val = 1 then some (.subtree u) else none := by
  classical
  have hne : P.boundary (.subtree v) ≠ {v} := by
    rw [hbd]; exact (Finset.singleton_ne_empty v).symm
  unfold tslpChildPat
  simp only [Pattern.root_subtree, hne, ↓reduceDIte]
  have hex : ∃ u', P.DirectSubpat (.context v u') (.subtree v) ∧
      P.DirectSubpat (.subtree u') (.subtree v) ∧
      P.directSubpats (.subtree v) = {.context v u', .subtree u'} :=
    ⟨u, P.mem_directSubpats.mp (by rw [hdir]; simp),
      P.mem_directSubpats.mp (by rw [hdir]; simp), hdir⟩
  have hueq : Classical.choose hex = u :=
    P.type2_sub_unique (Classical.choose_spec hex).2.2 hdir
  simp only [hueq]

theorem tslpChildPat_type2_ctx (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) {v u w : Fin n} (hp : Pattern.context v w ∈ P.patterns)
    (hbd : P.boundary (.context v w) = ∅)
    (hdir : P.directSubpats (.context v w) = {.context v u, .context u w})
    (i : Fin (max 1 (tslpSignature σ).maxRank)) :
    P.tslpChildPat hT hNF (.context v w) hp i =
      if i.val = 0 then some (.context v u)
      else if i.val = 1 then some (.context u w) else none := by
  classical
  have hne : P.boundary (.context v w) ≠ {v} := by
    rw [hbd]; exact (Finset.singleton_ne_empty v).symm
  unfold tslpChildPat
  simp only [Pattern.root_context, hne, ↓reduceDIte]
  have hex : ∃ u', P.DirectSubpat (.context v u') (.context v w) ∧
      P.DirectSubpat (.context u' w) (.context v w) ∧
      P.directSubpats (.context v w) = {.context v u', .context u' w} :=
    ⟨u, P.mem_directSubpats.mp (by rw [hdir]; simp),
      P.mem_directSubpats.mp (by rw [hdir]; simp), hdir⟩
  have hvu_v : (Pattern.context v u).IsValid T :=
    P.all_valid _ (P.mem_directSubpats.mp (by rw [hdir]; simp)).1
  have hueq : Classical.choose hex = u :=
    P.type2_ctx_unique hvu_v (Classical.choose_spec hex).2.2 hdir
  simp only [hueq]

/-- Core properties of `tslpChildPat`: exact arity, well-sortedness, disjointness of children,
and exact characterization of `P.DirectSubpat`. -/
theorem tslpChildPat_isSome_iff (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) {p : Pattern n} (hp : p ∈ P.patterns)
    (i : Fin (max 1 (tslpSignature σ).maxRank)) :
    (P.tslpChildPat hT hNF p hp i).isSome ↔
      i.val < (tslpSignature σ).arity (P.tslpOpOf hT hNF p hp) := by
  rcases P.normalForm_cases hNF hp with ⟨v, rfl, hbd, _⟩ | ⟨v, w, i₀, rfl, hbd, hsw, _⟩ |
      ⟨v, u, rfl, hbd, _, _, hdir⟩ | ⟨v, u, w, rfl, hbd, _, _, hdir⟩
  · rw [P.tslpOpOf_type1_sub hT hNF hp hbd, P.tslpChildPat_type1_sub hT hNF hp hbd]
    simp only [tslpSignature_arity_termOp]; split_ifs with h <;> simp [h]
  · have hilt : i₀.val < σ.rank (T.rankedOp hT v) :=
      (hT.2 v _ (T.rankedOp_label hT v) i₀).mp (Option.isSome_iff_exists.mpr ⟨w, hsw⟩)
    rw [P.tslpOpOf_type1_ctx hT hNF hp hbd (idx := ⟨i₀.val, hilt⟩) hsw,
      P.tslpChildPat_type1_ctx hT hNF hp hbd (idx := ⟨i₀.val, hilt⟩) hsw]
    simp only [tslpSignature_arity_ctxOp]; split_ifs with h <;> simp [h]
  · rw [P.tslpOpOf_type2_sub hT hNF hp hbd, P.tslpChildPat_type2_sub hT hNF hp hbd hdir]
    simp only [tslpSignature_arity_sub]; split_ifs <;> simp <;> omega
  · rw [P.tslpOpOf_type2_ctx hT hNF hp hbd, P.tslpChildPat_type2_ctx hT hNF hp hbd hdir]
    simp only [tslpSignature_arity_comp]; split_ifs <;> simp <;> omega

theorem tslpChildPat_sort (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) {p q : Pattern n} (hp : p ∈ P.patterns)
    {i : Fin (max 1 (tslpSignature σ).maxRank)}
    (hq : P.tslpChildPat hT hNF p hp i = some q) :
    ∃ hi : i.val < (tslpSignature σ).arity (P.tslpOpOf hT hNF p hp),
      (if q.isContext then TslpSort.ctx else .term) =
        (tslpSignature σ).argSort (P.tslpOpOf hT hNF p hp) ⟨i.val, hi⟩ := by
  have hi := (P.tslpChildPat_isSome_iff hT hNF hp i).mp (by simp [hq])
  refine ⟨hi, ?_⟩
  have hgen : ∀ (op : TslpOp σ) (hop : P.tslpOpOf hT hNF p hp = op)
      (hi' : i.val < (tslpSignature σ).arity op),
      (if q.isContext then TslpSort.ctx else .term) = (tslpSignature σ).argSort op ⟨i.val, hi'⟩ →
      (if q.isContext then TslpSort.ctx else .term) =
        (tslpSignature σ).argSort (P.tslpOpOf hT hNF p hp) ⟨i.val, hi⟩ := by
    rintro _ rfl _ h; exact h
  rcases P.normalForm_cases hNF hp with ⟨v, rfl, hbd, _⟩ | ⟨v, w, i₀, rfl, hbd, hsw, _⟩ |
      ⟨v, u, rfl, hbd, _, _, hdir⟩ | ⟨v, u, w, rfl, hbd, _, _, hdir⟩
  · have hop := P.tslpOpOf_type1_sub hT hNF hp hbd
    refine hgen _ hop (hop ▸ hi) ?_
    rw [P.tslpChildPat_type1_sub hT hNF hp hbd] at hq
    split_ifs at hq; injection hq with hq; subst hq; rfl
  · have hilt : i₀.val < σ.rank (T.rankedOp hT v) :=
      (hT.2 v _ (T.rankedOp_label hT v) i₀).mp (Option.isSome_iff_exists.mpr ⟨w, hsw⟩)
    have hop := P.tslpOpOf_type1_ctx hT hNF hp hbd (idx := ⟨i₀.val, hilt⟩) hsw
    refine hgen _ hop (hop ▸ hi) ?_
    rw [P.tslpChildPat_type1_ctx hT hNF hp hbd (idx := ⟨i₀.val, hilt⟩) hsw] at hq
    split_ifs at hq; injection hq with hq; subst hq; rfl
  · have hop := P.tslpOpOf_type2_sub hT hNF hp hbd
    refine hgen _ hop (hop ▸ hi) ?_
    rw [P.tslpChildPat_type2_sub hT hNF hp hbd hdir] at hq
    split_ifs at hq with h0 h1
    · injection hq with hq; subst hq
      simp [tslpSignature_argSort_sub, h0, Pattern.isContext_context]
    · injection hq with hq; subst hq
      simp [tslpSignature_argSort_sub, h0, Pattern.isContext_subtree]
  · have hop := P.tslpOpOf_type2_ctx hT hNF hp hbd
    refine hgen _ hop (hop ▸ hi) ?_
    rw [P.tslpChildPat_type2_ctx hT hNF hp hbd hdir] at hq
    split_ifs at hq
    · injection hq with hq; subst hq; rfl
    · injection hq with hq; subst hq; rfl

theorem tslpChildPat_directSubpat_iff (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) {p : Pattern n} (hp : p ∈ P.patterns) (q : Pattern n) :
    (∃ i, P.tslpChildPat hT hNF p hp i = some q) ↔ P.DirectSubpat q p := by
  rcases P.normalForm_cases hNF hp with ⟨v, rfl, hbd, hdir⟩ | ⟨v, w, i₀, rfl, hbd, hsw, hdir⟩ |
      ⟨v, u, rfl, hbd, h1, h2, hdir⟩ | ⟨v, u, w, rfl, hbd, h1, h2, hdir⟩
  · rw [hdir]
    simp_rw [P.tslpChildPat_type1_sub hT hNF hp hbd]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with hilt
      injection hi with hq; subst hq
      exact ⟨⟨i.val, lt_of_lt_of_le hilt (σ.rank_le_maxRank _)⟩,
        T.rankedChild hT v ⟨i.val, hilt⟩, T.rankedChild_spec hT v ⟨i.val, hilt⟩, rfl⟩
    · rintro ⟨j, c, hsc, rfl⟩
      have hjlt : j.val < σ.rank (T.rankedOp hT v) :=
        (hT.2 v _ (T.rankedOp_label hT v) j).mp (Option.isSome_iff_exists.mpr ⟨c, hsc⟩)
      refine ⟨⟨j.val, lt_of_lt_of_le hjlt (rank_le_tslpK σ _)⟩, ?_⟩
      simp only [hjlt, ↓reduceDIte, Option.some.injEq, Pattern.subtree.injEq]
      exact Option.some.inj ((T.rankedChild_spec hT v ⟨j.val, hjlt⟩).symm.trans hsc)
  · rw [hdir]
    have hilt0 : i₀.val < σ.rank (T.rankedOp hT v) :=
      (hT.2 v _ (T.rankedOp_label hT v) i₀).mp (Option.isSome_iff_exists.mpr ⟨w, hsw⟩)
    let idx : Fin (σ.rank (T.rankedOp hT v)) := ⟨i₀.val, hilt0⟩
    simp_rw [P.tslpChildPat_type1_ctx hT hNF hp hbd (idx := idx) hsw]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with hilt
      injection hi with hq; subst hq
      let j := skipIdx idx ⟨i.val, hilt⟩
      refine ⟨⟨j.val, lt_of_lt_of_le j.isLt (σ.rank_le_maxRank _)⟩,
        T.rankedChild hT v j, T.rankedChild_spec hT v j, fun hcw => ?_, rfl⟩
      have hjeq := T.edge_disjoint v _ i₀ w (hcw ▸ T.rankedChild_spec hT v j) hsw
      have hval : j.val = idx.val := congrArg (Fin.val : Fin σ.maxRank → ℕ) hjeq
      exact skipIdx_ne idx ⟨i.val, hilt⟩ (Fin.ext hval)
    · rintro ⟨jRaw, c, hsc, hcw, rfl⟩
      have hjlt : jRaw.val < σ.rank (T.rankedOp hT v) :=
        (hT.2 v _ (T.rankedOp_label hT v) jRaw).mp (Option.isSome_iff_exists.mpr ⟨c, hsc⟩)
      let j : Fin (σ.rank (T.rankedOp hT v)) := ⟨jRaw.val, hjlt⟩
      have hjne : j ≠ idx := fun heq => hcw (Option.some.inj
        ((show T.succ v jRaw = some c from hsc).symm.trans
          (by
            have hval : j.val = idx.val := congrArg Fin.val heq
            have : jRaw = i₀ := Fin.ext hval
            rw [this]; exact hsw)))
      let i := eraseIdx idx j hjne
      refine ⟨⟨i.val, lt_of_lt_of_le i.isLt ((Nat.sub_le _ 1).trans (rank_le_tslpK σ _))⟩, ?_⟩
      simp only [i.isLt, ↓reduceDIte, Option.some.injEq, Pattern.subtree.injEq]
      have hsk : skipIdx idx ⟨i.val, i.isLt⟩ = j := skipIdx_eraseIdx idx j hjne
      rw [hsk]
      exact Option.some.inj ((T.rankedChild_spec hT v j).symm.trans hsc)
  · simp_rw [P.tslpChildPat_type2_sub hT hNF hp hbd hdir]
    rw [← P.mem_directSubpats, hdir, Finset.mem_insert, Finset.mem_singleton]
    have h2 : 2 ≤ max 1 (tslpSignature σ).maxRank := two_le_tslpK σ
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with h0 h1
      · injection hi with hq; exact Or.inl hq.symm
      · injection hi with hq; exact Or.inr hq.symm
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by omega⟩, by simp⟩
      · exact ⟨⟨1, by omega⟩, by simp⟩
  · simp_rw [P.tslpChildPat_type2_ctx hT hNF hp hbd hdir]
    rw [← P.mem_directSubpats, hdir, Finset.mem_insert, Finset.mem_singleton]
    have h2 : 2 ≤ max 1 (tslpSignature σ).maxRank := two_le_tslpK σ
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with h0 h1
      · injection hi with hq; exact Or.inl hq.symm
      · injection hi with hq; exact Or.inr hq.symm
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by omega⟩, by simp⟩
      · exact ⟨⟨1, by omega⟩, by simp⟩

theorem tslpChildPat_disjoint (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) {p q : Pattern n} (hp : p ∈ P.patterns)
    {i j : Fin (max 1 (tslpSignature σ).maxRank)}
    (hi : P.tslpChildPat hT hNF p hp i = some q)
    (hj : P.tslpChildPat hT hNF p hp j = some q) : i = j := by
  rcases P.normalForm_cases hNF hp with ⟨v, rfl, hbd, _⟩ | ⟨v, w, i₀, rfl, hbd, hsw, _⟩ |
      ⟨v, u, rfl, hbd, _, _, hdir⟩ | ⟨v, u, w, rfl, hbd, h1, h2, hdir⟩
  · rw [P.tslpChildPat_type1_sub hT hNF hp hbd] at hi hj
    split_ifs at hi hj with h1 h2
    injection hi with hq1; injection hj with hq2
    have hce : T.rankedChild hT v ⟨i.val, h1⟩ = T.rankedChild hT v ⟨j.val, h2⟩ := by
      have := hq1.trans hq2.symm; injection this
    have hed := T.edge_disjoint v _ _ _ (T.rankedChild_spec hT v ⟨i.val, h1⟩)
      (hce ▸ T.rankedChild_spec hT v ⟨j.val, h2⟩)
    have hval : i.val = j.val := congrArg (Fin.val : Fin σ.maxRank → ℕ) hed
    exact Fin.ext hval
  · have hilt0 : i₀.val < σ.rank (T.rankedOp hT v) :=
      (hT.2 v _ (T.rankedOp_label hT v) i₀).mp (Option.isSome_iff_exists.mpr ⟨w, hsw⟩)
    let idx : Fin (σ.rank (T.rankedOp hT v)) := ⟨i₀.val, hilt0⟩
    rw [P.tslpChildPat_type1_ctx hT hNF hp hbd (idx := idx) hsw] at hi hj
    split_ifs at hi hj with h1 h2
    injection hi with hq1; injection hj with hq2
    have hce : T.rankedChild hT v (skipIdx idx ⟨i.val, h1⟩) =
        T.rankedChild hT v (skipIdx idx ⟨j.val, h2⟩) := by
      have := hq1.trans hq2.symm; injection this
    have hed := T.edge_disjoint v _ _ _ (T.rankedChild_spec hT v (skipIdx idx ⟨i.val, h1⟩))
      (hce ▸ T.rankedChild_spec hT v (skipIdx idx ⟨j.val, h2⟩))
    have hval1 : (skipIdx idx ⟨i.val, h1⟩).val = (skipIdx idx ⟨j.val, h2⟩).val :=
      congrArg (Fin.val : Fin σ.maxRank → ℕ) hed
    have hval2 : (⟨i.val, h1⟩ : Fin (σ.rank (T.rankedOp hT v) - 1)).val =
        (⟨j.val, h2⟩ : Fin (σ.rank (T.rankedOp hT v) - 1)).val :=
      congrArg Fin.val (skipIdx_injective idx (Fin.ext hval1))
    exact Fin.ext hval2
  · rw [P.tslpChildPat_type2_sub hT hNF hp hbd hdir] at hi hj
    split_ifs at hi hj with h1 h2 h3 h4
    · exact Fin.ext (by omega)
    · injection hi with q1; injection hj with q2; exact absurd (q1.trans q2.symm) (by simp)
    · injection hi with q1; injection hj with q2; exact absurd (q1.trans q2.symm) (by simp)
    · exact Fin.ext (by omega)
  · rw [P.tslpChildPat_type2_ctx hT hNF hp hbd hdir] at hi hj
    have hne : Pattern.context v u ≠ .context u w := fun h => by
      injection h with hv _; exact T.properAnc_irrefl _ (hv ▸ P.all_valid _ h1.1)
    split_ifs at hi hj with h1 h2 h3 h4
    · exact Fin.ext (by omega)
    · injection hi with q1; injection hj with q2; exact absurd (q1.trans q2.symm) hne
    · injection hi with q1; injection hj with q2; exact absurd (q2.trans q1.symm) hne
    · exact Fin.ext (by omega)

/-- The ordered tree `T'` over `CircuitLabel (tslpSignature σ)` obtained from a normal-form
hierarchical definition `(T, P)` (Section 5, proof of Theorem 5.2). -/
noncomputable def tslpTree (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) :
    KOrderedTree (max 1 (tslpSignature σ).maxRank) (CircuitLabel (tslpSignature σ))
      P.patCodes.card where
  size_pos := P.patCodes_card_pos
  succ a i :=
    match h : P.tslpChildPat hT hNF (P.patNode a) (P.patNode_mem a) i with
    | none => none
    | some q =>
        have hq : q ∈ P.patterns :=
          ((P.tslpChildPat_directSubpat_iff hT hNF (P.patNode_mem a) q).mp ⟨i, h⟩).1
        some (P.patIdx hq)
  label a l := l = .op (P.tslpOpOf hT hNF (P.patNode a) (P.patNode_mem a))
  root := P.patIdx P.root_mem
  acyclic := by
    have hlt : ∀ a b,
        (∃ i, (match h : P.tslpChildPat hT hNF (P.patNode a) (P.patNode_mem a) i with
          | none => none
          | some q => some (P.patIdx
              (((P.tslpChildPat_directSubpat_iff hT hNF (P.patNode_mem a) q).mp ⟨i, h⟩).1))) =
          some b) →
        (P.patNode b).size T < (P.patNode a).size T := by
      rintro a b ⟨i, hi⟩
      split at hi
      · cases hi
      · rename_i q hq
        injection hi with hb; subst hb
        rw [P.patNode_patIdx]
        have hdir := (P.tslpChildPat_directSubpat_iff hT hNF (P.patNode_mem a) q).mp ⟨i, hq⟩
        exact Pattern.strictSubpat_card_lt (P.all_valid q hdir.1)
          (P.all_valid _ (P.patNode_mem a)) hdir.2.2.1
    intro a htr
    have htr_lt : ∀ x y, Relation.TransGen (fun u v => ∃ i,
        (match h : P.tslpChildPat hT hNF (P.patNode u) (P.patNode_mem u) i with
          | none => none
          | some q => some (P.patIdx
              (((P.tslpChildPat_directSubpat_iff hT hNF (P.patNode_mem u) q).mp ⟨i, h⟩).1))) =
          some v) x y → (P.patNode y).size T < (P.patNode x).size T := by
      intro x y h
      induction h with
      | single e => exact hlt _ _ e
      | tail _ e ih => exact lt_trans (hlt _ _ e) ih
    exact Nat.lt_irrefl _ (htr_lt a a htr)
  edge_disjoint := by
    intro a i j b hi hj
    split at hi
    · cases hi
    · rename_i q₁ hq1
      split at hj
      · cases hj
      · rename_i q₂ hq2
        injection hi with hb1; injection hj with hb2
        have hqeq : q₁ = q₂ := by
          have := congrArg P.patNode (hb1.trans hb2.symm)
          rwa [P.patNode_patIdx, P.patNode_patIdx] at this
        subst hqeq
        exact P.tslpChildPat_disjoint hT hNF (P.patNode_mem a) hq1 hq2
  root_no_parent := by
    intro a i hi
    split at hi
    · cases hi
    · rename_i q hq
      injection hi with hb
      have hqeq : q = .subtree T.root := by
        have := congrArg P.patNode hb; rwa [P.patNode_patIdx, P.patNode_patIdx] at this
      subst hqeq
      have hdir := (P.tslpChildPat_directSubpat_iff hT hNF (P.patNode_mem a) _).mp ⟨i, hq⟩
      exact hdir.2.2.1.2 (Pattern.subpat_antisymm (P.all_valid _ hdir.1)
        (P.all_valid _ hdir.2.1) hdir.2.2.1.1 (Pattern.subpat_subtree_root T _))
  unique_parent := by
    intro b hb
    have hb_ne : P.patNode b ≠ .subtree T.root := fun h =>
      hb (P.patNode_injective (h.trans (P.patNode_patIdx P.root_mem).symm))
    obtain ⟨p, hdir, huniq⟩ := P.exists_unique_parent (P.patNode_mem b) hb_ne
    obtain ⟨i, hi⟩ := (P.tslpChildPat_directSubpat_iff hT hNF hdir.2.1 (P.patNode b)).mpr hdir
    refine ⟨P.patIdx hdir.2.1, ⟨i, ?_⟩, ?_⟩
    · dsimp only
      have hpat : P.tslpChildPat hT hNF (P.patNode (P.patIdx hdir.2.1))
          (P.patNode_mem (P.patIdx hdir.2.1)) i = some (P.patNode b) := by
        have hcast : ∀ (r₁ r₂ : Pattern n) (h1 : r₁ ∈ P.patterns) (h2 : r₂ ∈ P.patterns),
            r₁ = r₂ → P.tslpChildPat hT hNF r₁ h1 i = P.tslpChildPat hT hNF r₂ h2 i := by
          rintro _ _ _ _ rfl; rfl
        exact (hcast _ _ _ _ (P.patNode_patIdx hdir.2.1)).trans hi
      split
      · rename_i hnone; rw [hpat] at hnone; cases hnone
      · rename_i q hq
        have hqb : q = P.patNode b := Option.some.inj (hq.symm.trans hpat)
        congr 1; apply P.patNode_injective; rw [P.patNode_patIdx, hqb]
    · rintro a ⟨j, hj⟩
      dsimp only at hj
      split at hj
      · cases hj
      · rename_i q hq
        injection hj with hqb
        have hqeq : q = P.patNode b := by rw [← hqb, P.patNode_patIdx]
        subst hqeq
        have hdir' := (P.tslpChildPat_directSubpat_iff hT hNF (P.patNode_mem a) _).mp ⟨j, hq⟩
        have haeq : P.patNode a = p := huniq (P.patNode a) hdir'
        apply P.patNode_injective; rw [haeq, P.patNode_patIdx]

theorem tslpTree_root (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) :
    (P.tslpTree hT hNF).root = P.patIdx P.root_mem := by
  unfold tslpTree; rfl

theorem tslpTree_label_iff (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) (a : Fin P.patCodes.card) (l : CircuitLabel (tslpSignature σ)) :
    (P.tslpTree hT hNF).label a l ↔
      l = .op (P.tslpOpOf hT hNF (P.patNode a) (P.patNode_mem a)) := by
  unfold tslpTree; rfl

theorem tslpTree_succ_iff (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) (a b : Fin P.patCodes.card)
    (i : Fin (max 1 (tslpSignature σ).maxRank)) :
    (P.tslpTree hT hNF).succ a i = some b ↔
      P.tslpChildPat hT hNF (P.patNode a) (P.patNode_mem a) i = some (P.patNode b) := by
  dsimp only [tslpTree]
  split
  · rename_i h; simp [h]
  · rename_i q h
    simp only [h, Option.some.injEq]
    exact ⟨fun hb => by rw [← hb, P.patNode_patIdx],
      fun hq => P.patNode_injective (by rw [P.patNode_patIdx, hq])⟩

theorem tslpTree_edge_iff (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) (a b : Fin P.patCodes.card) :
    (P.tslpTree hT hNF).Edge a b ↔ P.DirectSubpat (P.patNode b) (P.patNode a) := by
  simp only [KOrderedGraph.edge_iff, P.tslpTree_succ_iff hT hNF]
  exact P.tslpChildPat_directSubpat_iff hT hNF (P.patNode_mem a) (P.patNode b)

theorem tslpTree_anc_iff (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) (a b : Fin P.patCodes.card) :
    (P.tslpTree hT hNF).Anc a b ↔ (P.patNode b).Subpat T (P.patNode a) := by
  constructor
  · intro h
    induction h with
    | refl => exact Pattern.subpat_refl T _
    | tail _ e ih =>
        exact Pattern.subpat_trans ((P.tslpTree_edge_iff hT hNF _ _).mp e).2.2.1.1 ih
  · intro hsub
    have hwf := InvImage.wf (Pattern.size T) Nat.lt_wfRel.wf
    induction ha : P.patNode a using hwf.induction generalizing a with
    | h p ih =>
        rw [ha] at hsub
        by_cases heq : P.patNode b = p
        · rw [P.patNode_injective (heq.trans ha.symm)]; exact Relation.ReflTransGen.refl
        · obtain ⟨q, hqp, hbq⟩ := P.exists_directSubpat_of_strictSubpat
            (P.patNode_mem b) (ha ▸ P.patNode_mem a) ⟨hsub, heq⟩
          have hlt := Pattern.strictSubpat_card_lt (P.all_valid q hqp.1) (P.all_valid p hqp.2.1)
            hqp.2.2.1
          have hedge : (P.tslpTree hT hNF).Edge a (P.patIdx hqp.1) :=
            (P.tslpTree_edge_iff hT hNF a _).mpr (by rw [P.patNode_patIdx, ha]; exact hqp)
          have hrest := ih q hlt (P.patIdx hqp.1) (by rw [P.patNode_patIdx]; exact hbq)
            (P.patNode_patIdx hqp.1)
          exact Relation.ReflTransGen.head hedge hrest

theorem tslpTree_nodeDepth (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) (a : Fin P.patCodes.card) :
    (P.tslpTree hT hNF).toKOrderedGraph.nodeDepth (P.tslpTree hT hNF).acyclic a =
      P.patDepth (P.patNode a) := by
  set T' := P.tslpTree hT hNF
  induction a using (T'.toKOrderedGraph.isAcyclic_iff_wf.mp T'.acyclic).induction with
  | h a ih =>
      classical
      rw [T'.toKOrderedGraph.nodeDepth_eq T'.acyclic a, P.patDepth_eq (P.patNode_mem a)]
      split_ifs with hne
      · apply le_antisymm
        · refine Finset.sup_le fun i _ => ?_
          cases hs : T'.succ a i with
          | none => exact Nat.zero_le _
          | some b =>
              dsimp only
              rw [ih b ⟨i, hs⟩]
              have hdir := (P.tslpTree_edge_iff hT hNF a b).mp ⟨i, hs⟩
              have hle := Finset.le_sup (f := P.patDepth) (P.mem_directSubpats.mpr hdir)
              exact Nat.add_le_add_left hle 1
        · obtain ⟨q₀, hq₀⟩ := hne
          rw [← T'.toKOrderedGraph.nodeDepth_eq T'.acyclic a]
          have hle_each : ∀ q ∈ P.directSubpats (P.patNode a),
              1 + P.patDepth q ≤ T'.toKOrderedGraph.nodeDepth T'.acyclic a := by
            intro q hq
            have hdir := P.mem_directSubpats.mp hq
            obtain ⟨i, hi⟩ := (P.tslpTree_edge_iff hT hNF a (P.patIdx hdir.1)).mpr
              (by rwa [P.patNode_patIdx])
            rw [T'.toKOrderedGraph.nodeDepth_eq T'.acyclic a]
            refine le_trans ?_ (Finset.le_sup (Finset.mem_univ i))
            rw [hi]
            dsimp only
            rw [ih (P.patIdx hdir.1) ⟨i, hi⟩, P.patNode_patIdx]
          have hsup' : (P.directSubpats (P.patNode a)).sup P.patDepth ≤
              T'.toKOrderedGraph.nodeDepth T'.acyclic a - 1 :=
            Finset.sup_le fun q hq => by have := hle_each q hq; omega
          have hq0_le := hle_each q₀ hq₀
          omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine Nat.le_zero.mp (Finset.sup_le fun i _ => ?_)
        cases hs : T'.succ a i with
        | none => exact le_rfl
        | some b =>
            have hdir := P.mem_directSubpats.mpr ((P.tslpTree_edge_iff hT hNF a b).mp ⟨i, hs⟩)
            rw [hne] at hdir; exact absurd hdir (Finset.notMem_empty _)

theorem tslpTree_dagDepth (P : HierarchicalDef T) (hT : IsRankedTermTree σ T)
    (hNF : P.IsNormalForm) :
    (P.tslpTree hT hNF).toKOrderedGraph.dagDepth (P.tslpTree hT hNF).acyclic = P.depth := by
  rw [KOrderedGraph.dagDepth_eq_sup]
  apply le_antisymm
  · refine Finset.sup_le fun a _ => ?_
    rw [P.tslpTree_nodeDepth hT hNF a]
    exact P.patDepth_le_depth (P.patNode_mem a)
  · rw [P.depth_eq_patDepth_root]
    have hle := Finset.le_sup (f := (P.tslpTree hT hNF).toKOrderedGraph.nodeDepth
      (P.tslpTree hT hNF).acyclic) (Finset.mem_univ (P.patIdx P.root_mem))
    rw [P.tslpTree_nodeDepth hT hNF, P.patNode_patIdx] at hle
    exact hle

end HierarchicalDef

end TSLPTree

end Papers.arxiv_1704_08705
