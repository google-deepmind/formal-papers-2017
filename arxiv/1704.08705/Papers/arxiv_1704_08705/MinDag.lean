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

public import Papers.arxiv_1704_08705.TreeOrder
import Mathlib.Tactic.Linarith

/-!
# FOM Compaction of Ordered Trees to Minimal DAGs (Lemma 3.5)

Formalizes Lemma 3.5 (`lem:min-dag` of `arXiv:1704.08705`): FOM definitions of `DfsLt`,
`dfsRank`, `SubtreeIso`, `minRep`, and the EC-representation of `dag(T)`, proving both
unpointed (`minDag_fomComputable`) and root-marked (`minDagPointed_fomComputable`) FOM
computability.
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure
open Cslib.Logic.FO.Ordered (lexRank lexRank_apply)

/-! ### FOM definitions of `DfsLt`, `SubtreeIso`, `minRep`, and Lemma 3.5 (`lem:min-dag`) -/

section MinDagFOM

variable {k : ℕ} {A : Type*}

private noncomputable def dfsLtFOM {α : Type} (u v : α) : FOMFormula (treeAncLanguage k A) α :=
  FOMFormula.or
    (FOMFormula.and
      (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
        (fun j : Fin 2 => if j.val = 0 then u else v))
      (FOMFormula.not (FOMFormula.eq u v)))
    (FOMFormula.iOr fun i : Fin k => FOMFormula.iOr fun j : Fin k =>
      if i < j then
        FOMFormula.ex (FOMFormula.ex (FOMFormula.ex (FOMFormula.and
          (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.edge i)
            (fun r : Fin 2 => if r.val = 0 then some (some none) else some none))
          (FOMFormula.and
            (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.edge j)
              (fun r : Fin 2 => if r.val = 0 then some (some none) else none))
            (FOMFormula.and
              (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
                (fun r : Fin 2 => if r.val = 0 then some none else some (some (some u))))
              (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
                (fun r : Fin 2 => if r.val = 0 then none else some (some (some v)))))))))
      else FOMFormula.bot)

private theorem realize_dfsLtFOM {n : ℕ} (T : KOrderedTree k A n) {α : Type}
    (u v : α) (env : α → Fin n) :
    (dfsLtFOM (k := k) (A := A) u v).Realize (inst := T.toAncStructure) env ↔
      T.DfsLt (env u) (env v) := by
  let _ := T.toAncStructure
  have hanc : ∀ {β : Type} (a b : β) (f : β → Fin n),
      (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
        (fun r : Fin 2 => if r.val = 0 then a else b)).Realize f ↔ T.Anc (f a) (f b) :=
    fun a b f => FOMFormula.realize_inputRel (L := treeAncLanguage k A) TreeAncRel.anc _ f
  have hedge : ∀ {β : Type} (i : Fin k) (a b : β) (f : β → Fin n),
      (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.edge i)
        (fun r : Fin 2 => if r.val = 0 then a else b)).Realize f ↔
        T.succ (f a) i = some (f b) :=
    fun i a b f => FOMFormula.realize_inputRel (L := treeAncLanguage k A) (TreeAncRel.edge i) _ f
  simp only [dfsLtFOM, FOMFormula.realize_or, FOMFormula.realize_and, FOMFormula.realize_not,
    FOMFormula.realize_eq, FOMFormula.realize_iOr, hanc, KOrderedTree.dfsLt_iff]
  refine or_congr ?_ ?_
  · exact ⟨fun ⟨ha, hne⟩ => (Relation.reflTransGen_iff_eq_or_transGen.mp ha).resolve_left
        (Ne.symm hne),
      fun hp => ⟨Relation.TransGen.to_reflTransGen hp, fun h => T.acyclic _ (h ▸ hp)⟩⟩
  · constructor
    · rintro ⟨i, j, hij⟩
      split_ifs at hij with hlt
      · simp only [FOMFormula.realize_ex, FOMFormula.realize_and, hedge, hanc,
          Option.elim_some, Option.elim_none] at hij
        obtain ⟨p, c₁, c₂, h1, h2, ha1, ha2⟩ := hij
        exact ⟨p, i, j, c₁, c₂, hlt, h1, h2, ha1, ha2⟩
      · simp at hij
    · rintro ⟨p, i, j, c₁, c₂, hlt, h1, h2, ha1, ha2⟩
      refine ⟨i, j, ?_⟩
      simp only [hlt, ↓reduceIte, FOMFormula.realize_ex, FOMFormula.realize_and, hedge, hanc,
        Option.elim_some, Option.elim_none]
      exact ⟨p, c₁, c₂, h1, h2, ha1, ha2⟩

private noncomputable def dfsRankEqFOM {α : Type} (u w c : α) :
    FOMFormula (treeAncLanguage k A) α :=
  FOMFormula.countEq1
    (FOMFormula.and
      (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
        (fun j : Fin 2 => if j.val = 0 then some u else none))
      (dfsLtFOM none (some w)))
    c

private theorem realize_dfsRankEqFOM {n : ℕ} (T : KOrderedTree k A n) {α : Type}
    (u w c : α) (env : α → Fin n) :
    (dfsRankEqFOM (k := k) (A := A) u w c).Realize (inst := T.toAncStructure) env ↔
      T.dfsRank (env u) (env w) = (env c).val := by
  classical
  let _ := T.toAncStructure
  unfold dfsRankEqFOM
  rw [FOMFormula.realize_countEq1 T.size_pos]
  have hcard := T.dfsRank_eq_card (env u) (env w)
    (p := fun z : Fin n =>
      (FOMFormula.and
        (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
          (fun j : Fin 2 => if j.val = 0 then some u else none))
        (dfsLtFOM none (some w))).Realize (Option.elim · z env))
    (fun z => by
      simp only [FOMFormula.realize_and, realize_dfsLtFOM, Option.elim_some, Option.elim_none]
      exact and_congr_left fun _ =>
        FOMFormula.realize_inputRel (L := treeAncLanguage k A) TreeAncRel.anc _ _)
  rw [hcard]

private noncomputable def sameDfsRankFOM {α : Type} (u w₁ v w₂ : α) :
    FOMFormula (treeAncLanguage k A) α :=
  FOMFormula.ex (FOMFormula.and (dfsRankEqFOM (some u) (some w₁) none)
    (dfsRankEqFOM (some v) (some w₂) none))

private theorem realize_sameDfsRankFOM {n : ℕ} (T : KOrderedTree k A n) {α : Type}
    (u w₁ v w₂ : α) (env : α → Fin n) :
    (sameDfsRankFOM (k := k) (A := A) u w₁ v w₂).Realize (inst := T.toAncStructure) env ↔
      T.dfsRank (env u) (env w₁) = T.dfsRank (env v) (env w₂) := by
  let _ := T.toAncStructure
  simp only [sameDfsRankFOM, FOMFormula.realize_ex, FOMFormula.realize_and,
    realize_dfsRankEqFOM, Option.elim_some, Option.elim_none]
  exact ⟨fun ⟨_, h1, h2⟩ => h1.trans h2.symm,
    fun h => ⟨⟨T.dfsRank (env u) (env w₁), T.dfsRank_lt_size _ _⟩, rfl, h.symm⟩⟩

variable [Fintype A]

/-- FOM formula defining subtree isomorphism `T.SubtreeIso u v` on a `k`-ordered tree in ancestor
representation. -/
noncomputable def subtreeIsoFOM {α : Type} (u v : α) : FOMFormula (treeAncLanguage k A) α :=
  FOMFormula.and
    (FOMFormula.all (FOMFormula.imp
      (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
        (fun j : Fin 2 => if j.val = 0 then some u else none))
      (FOMFormula.ex (FOMFormula.and
        (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
          (fun j : Fin 2 => if j.val = 0 then some (some v) else none))
        (sameDfsRankFOM (some (some u)) (some none) (some (some v)) none)))))
    (FOMFormula.and
      (FOMFormula.all (FOMFormula.imp
        (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
          (fun j : Fin 2 => if j.val = 0 then some v else none))
        (FOMFormula.ex (FOMFormula.and
          (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
            (fun j : Fin 2 => if j.val = 0 then some (some u) else none))
          (sameDfsRankFOM (some (some u)) none (some (some v)) (some none))))))
      (FOMFormula.all (FOMFormula.all (FOMFormula.imp
        (FOMFormula.and
          (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
            (fun j : Fin 2 => if j.val = 0 then some (some u) else some none))
          (FOMFormula.and
            (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
              (fun j : Fin 2 => if j.val = 0 then some (some v) else none))
            (sameDfsRankFOM (some (some u)) (some none) (some (some v)) none)))
        (FOMFormula.and
          (FOMFormula.iAnd fun a : A =>
            FOMFormula.iff
              (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.label a)
                fun _ => some none)
              (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.label a)
                fun _ => none))
          (FOMFormula.iAnd fun i : Fin k =>
            FOMFormula.and
              (FOMFormula.iff
                (FOMFormula.ex (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.edge i)
                  (fun j : Fin 2 => if j.val = 0 then some (some none) else none)))
                (FOMFormula.ex (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.edge i)
                  (fun j : Fin 2 => if j.val = 0 then some none else none))))
              (FOMFormula.all (FOMFormula.all (FOMFormula.imp
                (FOMFormula.and
                  (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.edge i)
                    (fun j : Fin 2 => if j.val = 0 then some (some (some none)) else some none))
                  (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.edge i)
                    (fun j : Fin 2 => if j.val = 0 then some (some none) else none)))
                (sameDfsRankFOM (some (some (some (some u)))) (some none)
                  (some (some (some (some v)))) none))))))))))

theorem realize_subtreeIsoFOM {n : ℕ} (T : KOrderedTree k A n) {α : Type}
    (u v : α) (env : α → Fin n) :
    (subtreeIsoFOM (k := k) (A := A) u v).Realize (inst := T.toAncStructure) env ↔
      T.SubtreeIso (env u) (env v) := by
  let _ := T.toAncStructure
  have hanc : ∀ {β : Type} (a b : β) (f : β → Fin n),
      (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
        (fun r : Fin 2 => if r.val = 0 then a else b)).Realize f ↔ T.Anc (f a) (f b) :=
    fun a b f => FOMFormula.realize_inputRel (L := treeAncLanguage k A) TreeAncRel.anc _ f
  have hedge : ∀ {β : Type} (i : Fin k) (a b : β) (f : β → Fin n),
      (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.edge i)
        (fun r : Fin 2 => if r.val = 0 then a else b)).Realize f ↔
        T.succ (f a) i = some (f b) :=
    fun i a b f => FOMFormula.realize_inputRel (L := treeAncLanguage k A) (TreeAncRel.edge i) _ f
  have hlab : ∀ {β : Type} (a : A) (x : β) (f : β → Fin n),
      (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.label a)
        fun _ => x).Realize f ↔ T.label (f x) a :=
    fun a x f => FOMFormula.realize_inputRel (L := treeAncLanguage k A) (TreeAncRel.label a) _ f
  rw [T.subtreeIso_iff_dfsRank]
  simp only [subtreeIsoFOM, FOMFormula.realize_and, FOMFormula.realize_all, FOMFormula.realize_imp,
    FOMFormula.realize_ex, FOMFormula.realize_iAnd, FOMFormula.realize_iff,
    realize_sameDfsRankFOM, hanc, hedge, hlab, Option.elim_some, Option.elim_none]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun w₁ => forall_congr' fun w₂ =>
      Iff.trans
        ⟨fun h h1 h2 hr => h ⟨h1, h2, hr⟩, fun h ⟨h1, h2, hr⟩ => h h1 h2 hr⟩
        (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
          and_congr_right fun _ => forall_congr' fun i =>
            and_congr_right fun _ => forall_congr' fun c₁ => forall_congr' fun c₂ =>
              ⟨fun h h1 h2 => h ⟨h1, h2⟩, fun h ⟨h1, h2⟩ => h h1 h2⟩)

/-- FOM formula selecting the minimal representatives `T.minRep u = u`. -/
noncomputable def isMinRepFOM {α : Type} (u : α) : FOMFormula (treeAncLanguage k A) α :=
  FOMFormula.all (FOMFormula.imp (FOMFormula.lt none (some u))
    (FOMFormula.not (subtreeIsoFOM (some u) none)))

theorem realize_isMinRepFOM {n : ℕ} (T : KOrderedTree k A n) {α : Type}
    (u : α) (env : α → Fin n) :
    (isMinRepFOM (k := k) (A := A) u).Realize (inst := T.toAncStructure) env ↔
      T.minRep (env u) = env u := by
  let _ := T.toAncStructure
  simp only [isMinRepFOM, FOMFormula.realize_all, FOMFormula.realize_imp, FOMFormula.realize_lt,
    FOMFormula.realize_not, realize_subtreeIsoFOM, Option.elim_some, Option.elim_none]
  constructor
  · intro h
    apply le_antisymm (T.minRep_le (T.subtreeIso_refl _))
    by_contra hlt; push Not at hlt
    exact h (T.minRep (env u)) hlt (T.minRep_iso (env u))
  · intro heq w hlt hiso
    have hle := T.minRep_le hiso
    rw [heq] at hle
    exact not_lt_of_ge hle hlt

/-- FOM formula defining the rank of a minimal representative `x` inside `T.minRepSet`:
`r.val = |{ z | minRep z = z ∧ z < x }|`. -/
private noncomputable def minRepRankEqFOM {α : Type} (x r : α) :
    FOMFormula (treeAncLanguage k A) α :=
  FOMFormula.countEq1 (FOMFormula.and (isMinRepFOM none) (FOMFormula.lt none (some x))) r

private theorem realize_minRepRankEqFOM {n : ℕ} (T : KOrderedTree k A n) {α : Type}
    (x r : α) (env : α → Fin n) (i : Fin T.minDagSize) (hx : env x = T.minDagNode i) :
    (minRepRankEqFOM (k := k) (A := A) x r).Realize (inst := T.toAncStructure) env ↔
      (env r).val = i.val := by
  classical
  let _ := T.toAncStructure
  unfold minRepRankEqFOM
  rw [FOMFormula.realize_countEq1 T.size_pos]
  have hcard :
      (Finset.univ.filter fun z : Fin n =>
        (FOMFormula.and (isMinRepFOM (k := k) (A := A) none)
          (FOMFormula.lt none (some x))).Realize (Option.elim · z env)).card = i.val := by
    refine (Finset.card_bij (fun z hz => (T.minDagIdx z).val)
      (fun z hz => by
        have hz' := (Finset.mem_filter.mp hz).2
        simp only [FOMFormula.realize_and, realize_isMinRepFOM, FOMFormula.realize_lt,
          Option.elim_some, Option.elim_none, hx] at hz'
        have hnode : T.minDagNode (T.minDagIdx z) = z := (T.minDagNode_minDagIdx z).trans hz'.1
        have hlt : T.minDagIdx z < i := T.minDagNode.strictMono.lt_iff_lt.mp (hnode.symm ▸ hz'.2)
        exact Finset.mem_range.mpr hlt)
      (fun z₁ hz₁ z₂ hz₂ h => by
        have h1 := ((FOMFormula.realize_and _ _ _).mp (Finset.mem_filter.mp hz₁).2).1
        have h2 := ((FOMFormula.realize_and _ _ _).mp (Finset.mem_filter.mp hz₂).2).1
        rw [realize_isMinRepFOM] at h1 h2
        have hn1 : T.minDagNode (T.minDagIdx z₁) = z₁ := (T.minDagNode_minDagIdx z₁).trans h1
        have hn2 : T.minDagNode (T.minDagIdx z₂) = z₂ := (T.minDagNode_minDagIdx z₂).trans h2
        rw [← hn1, ← hn2, Fin.ext h])
      (fun j hj => by
        have hj' := Finset.mem_range.mp hj
        refine ⟨T.minDagNode ⟨j, lt_trans hj' i.isLt⟩, ?_, by simp [T.minDagIdx_minDagNode]⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [FOMFormula.realize_and, realize_isMinRepFOM, FOMFormula.realize_lt,
          Option.elim_some, Option.elim_none, hx, T.minRep_minDagNode]
        exact ⟨trivial, T.minDagNode.strictMono hj'⟩)).trans (Finset.card_range i.val)
  rw [hcard, eq_comm]

/-- FOM formula asserting `m_max.val = T.minDagSize - 1`. -/
private noncomputable def isMinDagMaxFOM {α : Type} (mMax : α) :
    FOMFormula (treeAncLanguage k A) α :=
  FOMFormula.ex (FOMFormula.and (isMinRepFOM none)
    (FOMFormula.and
      (FOMFormula.all (FOMFormula.imp (isMinRepFOM none) (FOMFormula.le none (some none))))
      (minRepRankEqFOM none (some mMax))))

private theorem realize_isMinDagMaxFOM {n : ℕ} (T : KOrderedTree k A n) {α : Type}
    (mMax : α) (env : α → Fin n) :
    (isMinDagMaxFOM (k := k) (A := A) mMax).Realize (inst := T.toAncStructure) env ↔
      (env mMax).val = T.minDagSize - 1 := by
  let _ := T.toAncStructure
  have hpos := T.minDagSize_pos
  let lastIdx : Fin T.minDagSize := ⟨T.minDagSize - 1, by omega⟩
  simp only [isMinDagMaxFOM, FOMFormula.realize_ex, FOMFormula.realize_and,
    realize_isMinRepFOM, FOMFormula.realize_all, FOMFormula.realize_imp, FOMFormula.realize_le,
    Option.elim_some, Option.elim_none]
  constructor
  · rintro ⟨mx, hmx_rep, hmx_max, hrk⟩
    have hidx_eq : T.minDagIdx mx = lastIdx := by
      apply Fin.ext
      apply le_antisymm
      · change (T.minDagIdx mx).val ≤ T.minDagSize - 1
        have hlt := (T.minDagIdx mx).isLt; omega
      have hle := hmx_max (T.minDagNode lastIdx) (T.minRep_minDagNode lastIdx)
      have hmx_node : T.minDagNode (T.minDagIdx mx) = mx :=
        (T.minDagNode_minDagIdx mx).trans hmx_rep
      rw [← hmx_node] at hle
      exact T.minDagNode.strictMono.le_iff_le.mp hle
    have hmx_node : mx = T.minDagNode lastIdx := by
      rw [← hidx_eq]; exact ((T.minDagNode_minDagIdx mx).trans hmx_rep).symm
    exact (realize_minRepRankEqFOM T none (some mMax)
      (Option.elim · mx env) lastIdx hmx_node).mp hrk
  · intro hm
    refine ⟨T.minDagNode lastIdx, T.minRep_minDagNode lastIdx, fun z hz => ?_, ?_⟩
    · have hz_node : T.minDagNode (T.minDagIdx z) = z := (T.minDagNode_minDagIdx z).trans hz
      rw [← hz_node]
      exact T.minDagNode.strictMono.monotone
        (by change (T.minDagIdx z).val ≤ T.minDagSize - 1
            have hlt := (T.minDagIdx z).isLt; omega)
    · exact (realize_minRepRankEqFOM T none (some mMax)
        (Option.elim · (T.minDagNode lastIdx) env) lastIdx rfl).mpr hm

/-- FOM formula defining the ternary EC relation of `T.minDag` on minimal representatives
`(u, c_node, v)`. -/
private noncomputable def minDagECFOM {α : Type} (u cNode v : α) :
    FOMFormula (treeAncLanguage k A) α :=
  FOMFormula.ex (FOMFormula.and (minRepRankEqFOM (some cNode) none)
    (FOMFormula.or
      (FOMFormula.and (FOMFormula.isZero none) (FOMFormula.eq (some u) (some v)))
      (FOMFormula.ex (FOMFormula.and (isMinDagMaxFOM none)
        (FOMFormula.ex (FOMFormula.ex (FOMFormula.and
          (FOMFormula.highestBitFOM (some (some (some none))) (some none))
          (FOMFormula.and
            (FOMFormula.highestBitFOM (some (some none)) none)
            (FOMFormula.and (FOMFormula.lt (some none) none)
              (FOMFormula.ex (FOMFormula.and
                (treeECFormula (some (some (some (some (some u)))))
                  (some (some (some (some none)))) none)
                (subtreeIsoFOM none (some (some (some (some (some v)))))))))))))))))

private theorem realize_minDagECFOM {n : ℕ} (T : KOrderedTree k A n) {α : Type}
    (u cNode v : α) (env : α → Fin n)
    (ui ci vi : Fin T.minDagSize)
    (hu : env u = T.minDagNode ui) (hc : env cNode = T.minDagNode ci)
    (hv : env v = T.minDagNode vi) :
    (minDagECFOM (k := k) (A := A) u cNode v).Realize (inst := T.toAncStructure) env ↔
      ∃ ρ : List (Fin k), ρ.length ≤ ecMaxLen k T.minDagSize ∧
        addrCode k ρ = ci.val ∧ T.minDag.follow ui ρ = some vi := by
  let _ := T.toAncStructure
  have hn := T.size_pos
  have hb := bitWidth_pos k
  have hm_le : T.minDagSize ≤ n := T.minDagSize_le
  have hmax_le : ecMaxLen k T.minDagSize ≤ ecMaxLen k n := by
    rw [ecMaxLen_eq, ecMaxLen_eq]
    split_ifs with h1 h2
    · exact le_rfl
    · exact Nat.zero_le _
    · omega
    · exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.log_mono_right (by omega)) 1)
  simp only [minDagECFOM, FOMFormula.realize_ex, FOMFormula.realize_and, FOMFormula.realize_or,
    FOMFormula.realize_isZero, FOMFormula.realize_eq, realize_isMinDagMaxFOM,
    FOMFormula.realize_highestBitFOM hn, FOMFormula.realize_lt, realize_treeECFormula,
    realize_subtreeIsoFOM, Option.elim_some, Option.elim_none]
  constructor
  · rintro ⟨r, hrk, hcase⟩
    have hr_val : r.val = ci.val := (realize_minRepRankEqFOM T (some cNode) none _ ci hc).mp hrk
    rcases hcase with ⟨hr0, huv⟩ | ⟨mMax, hmMax, hr, hm, hhi_r, hhi_m, hlt_hm, w, ⟨ρ, _, hcode,
      hfol⟩, hiso⟩
    · have hci0 : ci.val = 0 := by omega
      have huivi : ui = vi := T.minDagNode.injective (hu.symm.trans (huv.trans hv))
      subst huivi
      exact ⟨[], Nat.zero_le _, hci0.symm, rfl⟩
    · have hρne : ρ ≠ [] := by
        intro hnil; rw [hnil, addrCode_nil] at hcode
        have : 0 < 2 ^ hr.val := Nat.pow_pos (by decide); omega
      have hhm_ge2 : 2 ≤ T.minDagSize := by
        by_contra hlt2
        have : mMax.val = 0 := by omega
        have : 0 < 2 ^ hm.val := Nat.pow_pos (by decide); omega
      have hhr_eq : hr.val = ρ.length * bitWidth k := by
        have h1 : 2 ^ hr.val ≤ addrCode k ρ ∧ addrCode k ρ < 2 ^ (hr.val + 1) := by
          rw [hcode]; exact hhi_r
        have hpos_ac : 0 < addrCode k ρ := addrCode_pos_of_ne_nil hρne
        have hlog := (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr h1
        rw [addrCode_log hρne] at hlog; exact hlog.symm
      have hhm_eq : hm.val = Nat.log 2 (T.minDagSize - 1) := by
        have h1 : 2 ^ hm.val ≤ T.minDagSize - 1 ∧ T.minDagSize - 1 < 2 ^ (hm.val + 1) := by omega
        exact ((Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr h1).symm
      have hlen_m : ρ.length ≤ ecMaxLen k T.minDagSize := by
        rw [ecMaxLen_eq]; simp only [show ¬ T.minDagSize ≤ 1 by omega, ↓reduceIte]
        exact (Nat.le_div_iff_mul_le hb).mpr (by omega)
      have hfol_md : T.minDag.follow ui ρ = some vi := by
        rw [← T.minDagIdx_minDagNode ui, T.minDag_follow_iff]
        refine ⟨w, hu ▸ hfol, ?_⟩
        rw [← T.minDagIdx_minDagNode vi, T.minDagIdx_eq_iff]
        exact hv ▸ hiso
      exact ⟨ρ, hlen_m, hcode.trans hr_val, hfol_md⟩
  · rintro ⟨ρ, hlen_m, hcode, hfol_md⟩
    have hci_lt : ci.val < n := lt_of_lt_of_le ci.isLt hm_le
    refine ⟨⟨ci.val, hci_lt⟩,
      (realize_minRepRankEqFOM T (some cNode) none _ ci hc).mpr rfl, ?_⟩
    by_cases hρ : ρ = []
    · subst hρ; left
      simp only [addrCode_nil, KOrderedGraph.follow_nil, Option.some.injEq] at hcode hfol_md
      exact ⟨hcode.symm, hu.trans ((congrArg T.minDagNode hfol_md).trans hv.symm)⟩
    · right
      have hpos : 0 < ρ.length := List.length_pos_iff.mpr hρ
      have hm2 : 2 ≤ T.minDagSize := by
        by_contra hlt2
        rw [ecMaxLen_eq] at hlen_m
        simp only [show T.minDagSize ≤ 1 by omega, ↓reduceIte] at hlen_m
        omega
      have hlog_lt_m : Nat.log 2 (T.minDagSize - 1) < T.minDagSize := by
        have h1 : 2 ^ Nat.log 2 (T.minDagSize - 1) ≤ T.minDagSize - 1 :=
          Nat.pow_log_le_self 2 (by omega)
        have h2 : Nat.log 2 (T.minDagSize - 1) < 2 ^ Nat.log 2 (T.minDagSize - 1) :=
          Nat.lt_two_pow_self
        omega
      have hlog_lt_n : Nat.log 2 (T.minDagSize - 1) < n := lt_of_lt_of_le hlog_lt_m hm_le
      have hlen_m_orig : ρ.length ≤ ecMaxLen k T.minDagSize := hlen_m
      rw [ecMaxLen_eq] at hlen_m; simp only [show ¬ T.minDagSize ≤ 1 by omega, ↓reduceIte] at hlen_m
      have hmul_le : ρ.length * bitWidth k ≤ Nat.log 2 (T.minDagSize - 1) - 1 :=
        (Nat.le_div_iff_mul_le hb).mp hlen_m
      have hlog_pos : 1 ≤ Nat.log 2 (T.minDagSize - 1) := by
        have : 1 ≤ ρ.length * bitWidth k := Nat.mul_pos hpos hb; omega
      have hhr_lt_n : ρ.length * bitWidth k < n := by omega
      have hfol_t := hfol_md
      rw [← T.minDagIdx_minDagNode ui, T.minDag_follow_iff] at hfol_t
      obtain ⟨w, hw, hw_idx⟩ := hfol_t
      have hiso : T.SubtreeIso w (T.minDagNode vi) := by
        rw [← T.minDagIdx_eq_iff, hw_idx, T.minDagIdx_minDagNode]
      have hbounds := addrCode_bounds hρ
      refine ⟨⟨T.minDagSize - 1, by omega⟩, rfl,
        ⟨ρ.length * bitWidth k, hhr_lt_n⟩, ⟨Nat.log 2 (T.minDagSize - 1), hlog_lt_n⟩,
        ⟨by dsimp; rw [← hcode]; exact hbounds.1, by dsimp; rw [← hcode]; exact hbounds.2⟩,
        ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) (T.minDagSize - 1)⟩,
        by change ρ.length * bitWidth k < Nat.log 2 (T.minDagSize - 1); omega, w,
        ⟨ρ, hlen_m_orig.trans hmax_le, hcode, hu.symm ▸ hw⟩,
        hv.symm ▸ hiso⟩

end MinDagFOM

section MinDagInterp

/-- `1`-dimensional FOM interpretation mapping a `k`-ordered tree `T` in ancestor representation
to its minimal dag `dag(T)` in EC-representation (Lemma 3.5). -/
noncomputable def minDagInterp (k : ℕ) (A : Type*) [Fintype A] :
    FOMInterp (treeAncLanguage k A) (ecLanguage k A) 1 where
  domain := isMinRepFOM 0
  rel {r} R := match r, R with
    | _, .edge i =>
        FOMFormula.ex (FOMFormula.and
          (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.edge i)
            (fun j : Fin 2 => if j.val = 0 then some (0, 0) else none))
          (subtreeIsoFOM none (some (1, 0))))
    | _, .label a =>
        FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.label a) fun _ => (0, 0)
    | _, .ec => minDagECFOM (0, 0) (1, 0) (2, 0)

theorem minDagInterp_map {k n : ℕ} {A : Type*} [Fintype A] (T : KOrderedTree k A n) :
    ∃ hpos : 0 < (minDagInterp k A).card T.toAncOrderedStruct,
      (minDagInterp k A).mapOfPos T.toAncOrderedStruct hpos = T.minDag.toECOrderedStruct := by
  let _ := T.toAncStructure
  have hunrank : ∃ h : (minDagInterp k A).card T.toAncOrderedStruct = T.minDagSize,
      ∀ i, (minDagInterp k A).unrank T.toAncOrderedStruct i =
        fun _ => T.minDagNode (Fin.cast h i) := by
    refine FOMInterp.unrank_eq_of_strictMono (M := T.toAncOrderedStruct)
      (fun u' _ => T.minDagNode u') ?_ ?_ ?_
    · intro u'
      change (isMinRepFOM (k := k) (A := A) (0 : Fin 1)).Realize fun _ => T.minDagNode u'
      rw [realize_isMinRepFOM]; exact T.minRep_minDagNode u'
    · intro x hx
      have hx' : T.minRep (x 0) = x 0 :=
        (realize_isMinRepFOM T (0 : Fin 1) (x : Fin 1 → Fin n)).mp hx
      refine ⟨T.minDagIdx (x 0), funext fun j => ?_⟩
      exact (T.minDagNode_minDagIdx (x 0)).trans (hx'.trans (congrArg x (Subsingleton.elim 0 j)))
    · intro u' v' hlt
      have hlr : ∀ a : Fin n, lexRank (fun _ : Fin 1 => a) = a.val := fun a => by
        simp [lexRank_apply]
      change lexRank (fun _ : Fin 1 => T.minDagNode u') < lexRank (fun _ : Fin 1 => T.minDagNode v')
      rw [hlr, hlr]
      exact Fin.lt_def.mp (T.minDagNode.strictMono hlt)
  obtain ⟨hc, hu⟩ := hunrank
  refine ⟨hc.symm ▸ T.minDagSize_pos, OrderedStruct.ext hc fun {r} R x => ?_⟩
  let env : Fin r × Fin 1 → Fin n :=
    fun p => (minDagInterp k A).unrank T.toAncOrderedStruct (x p.1) p.2
  have hux : ∀ j : Fin r, env (j, 0) = T.minDagNode (Fin.cast hc (x j)) := fun j =>
    congrFun (hu (x j)) 0
  cases R with
  | edge i =>
      have hrel_eq : (minDagInterp k A).rel (ECRel.edge i) =
          FOMFormula.ex (FOMFormula.and
            (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.edge i)
              (fun j : Fin 2 => if j.val = 0 then some (0, 0) else none))
            (subtreeIsoFOM none (some (1, 0)))) := rfl
      change ((minDagInterp k A).rel (ECRel.edge i)).Realize env ↔
        T.minDag.succ (Fin.cast hc (x 0)) i = some (Fin.cast hc (x 1))
      rw [hrel_eq, FOMFormula.realize_ex, T.minDag_succ, Option.map_eq_some_iff]
      simp only [FOMFormula.realize_and, realize_subtreeIsoFOM,
        Option.elim_some, Option.elim_none, hux 1]
      refine exists_congr fun c => and_congr ?_ ?_
      · refine (FOMFormula.realize_inputRel (L := treeAncLanguage k A)
          (TreeAncRel.edge i) _ _).trans ?_
        change T.succ (env (0, 0)) i = some c ↔ _
        rw [hux 0]
      · rw [← T.minDagIdx_eq_iff, T.minDagIdx_minDagNode]
  | label a =>
      have hrel_eq : (minDagInterp k A).rel (ECRel.label a) =
          FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.label a) fun _ => (0, 0) := rfl
      change ((minDagInterp k A).rel (ECRel.label a)).Realize env ↔
        T.minDag.label (Fin.cast hc (x 0)) a
      rw [hrel_eq, T.minDag_label]
      refine (FOMFormula.realize_inputRel (L := treeAncLanguage k A)
        (TreeAncRel.label a) _ _).trans ?_
      change T.label (env (0, 0)) a ↔ _
      rw [hux 0]
  | ec =>
      have hrel_eq : (minDagInterp k A).rel ECRel.ec = minDagECFOM (0, 0) (1, 0) (2, 0) := rfl
      change ((minDagInterp k A).rel ECRel.ec).Realize env ↔ _
      rw [hrel_eq]
      exact realize_minDagECFOM T (0, 0) (1, 0) (2, 0) env (Fin.cast hc (x 0))
        (Fin.cast hc (x 1)) (Fin.cast hc (x 2)) (hux 0) (hux 1) (hux 2)

/-- **Lemma 3.5 (`lem:min-dag`)**: Mapping a `k`-ordered tree `T` in ancestor representation to its
minimal dag `dag(T)` in EC-representation is FOM-computable. -/
theorem minDag_fomComputable (k : ℕ) (A : Type*) [Finite A] :
    FOMComputableOn
      (fun M : OrderedStruct (treeAncLanguage k A) =>
        ∃ T : KOrderedTree k A M.size, M = T.toAncOrderedStruct)
      (fun _M hM => (Classical.choose hM).minDag.toECOrderedStruct) := by
  have := Fintype.ofFinite A
  refine FOMComputableOn.of_interp (minDagInterp k A)
    (fun M hM => by
      have heq := Classical.choose_spec hM
      rw [heq]; exact (minDagInterp_map (Classical.choose hM)).1)
    (fun M hM => by
      have heq := Classical.choose_spec hM
      obtain ⟨hpos, hm⟩ := minDagInterp_map (Classical.choose hM)
      have hcast : ∀ {M₁ M₂ : OrderedStruct (treeAncLanguage k A)} (h : M₁ = M₂)
          (h1 : 0 < (minDagInterp k A).card M₁) (h2 : 0 < (minDagInterp k A).card M₂),
          (minDagInterp k A).mapOfPos M₁ h1 = (minDagInterp k A).mapOfPos M₂ h2 := by
        rintro _ _ rfl _ _; rfl
      exact (hcast heq _ hpos).trans hm)

/-- Root-marked variant of `minDagInterp` marking the root equivalence class with label `none`
(used directly in Section 5 to mark the TSLP output gate). -/
noncomputable def minDagPointedInterp (k : ℕ) (A : Type*) [Fintype A] :
    FOMInterp (treeAncLanguage k A) (ecLanguage k (Option A)) 1 where
  domain := isMinRepFOM 0
  rel {r} R := match r, R with
    | _, .edge i => (minDagInterp k A).rel (ECRel.edge i)
    | _, .label none =>
        FOMFormula.ex (FOMFormula.and
          (FOMFormula.all (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
            (fun j : Fin 2 => if j.val = 0 then some none else none)))
          (subtreeIsoFOM none (some (0, 0))))
    | _, .label (some a) => (minDagInterp k A).rel (ECRel.label a)
    | _, .ec => (minDagInterp k A).rel ECRel.ec

theorem minDagPointedInterp_map {k n : ℕ} {A : Type*} [Fintype A] (T : KOrderedTree k A n) :
    ∃ hpos : 0 < (minDagPointedInterp k A).card T.toAncOrderedStruct,
      (minDagPointedInterp k A).mapOfPos T.toAncOrderedStruct hpos =
        T.minDagPointed.toECOrderedStruct := by
  rw [T.minDagPointed_eq]
  let _ := T.toAncStructure
  have hunrank : ∃ h : (minDagPointedInterp k A).card T.toAncOrderedStruct = T.minDagSize,
      ∀ i, (minDagPointedInterp k A).unrank T.toAncOrderedStruct i =
        fun _ => T.minDagNode (Fin.cast h i) := by
    refine FOMInterp.unrank_eq_of_strictMono (M := T.toAncOrderedStruct)
      (fun u' _ => T.minDagNode u') ?_ ?_ ?_
    · intro u'
      change (isMinRepFOM (k := k) (A := A) (0 : Fin 1)).Realize fun _ => T.minDagNode u'
      rw [realize_isMinRepFOM]; exact T.minRep_minDagNode u'
    · intro y hy
      have hy' : T.minRep (y 0) = y 0 :=
        (realize_isMinRepFOM T (0 : Fin 1) (y : Fin 1 → Fin n)).mp hy
      refine ⟨T.minDagIdx (y 0), funext fun j => ?_⟩
      exact (T.minDagNode_minDagIdx (y 0)).trans (hy'.trans (congrArg y (Subsingleton.elim 0 j)))
    · intro u' v' hlt
      have hlr : ∀ a : Fin n, lexRank (fun _ : Fin 1 => a) = a.val := fun a => by
        simp [lexRank_apply]
      change lexRank (fun _ : Fin 1 => T.minDagNode u') < lexRank (fun _ : Fin 1 => T.minDagNode v')
      rw [hlr, hlr]; exact Fin.lt_def.mp (T.minDagNode.strictMono hlt)
  obtain ⟨hc, hu⟩ := hunrank
  refine ⟨hc.symm ▸ T.minDagSize_pos, OrderedStruct.ext hc fun {r} R x => ?_⟩
  let env : Fin r × Fin 1 → Fin n :=
    fun p => (minDagPointedInterp k A).unrank T.toAncOrderedStruct (x p.1) p.2
  have hux : ∀ j : Fin r, env (j, 0) = T.minDagNode (Fin.cast hc (x j)) := fun j =>
    congrFun (hu (x j)) 0
  cases R with
  | edge i =>
      have hrel_eq : (minDagPointedInterp k A).rel (ECRel.edge i) =
          FOMFormula.ex (FOMFormula.and
            (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.edge i)
              (fun j : Fin 2 => if j.val = 0 then some (0, 0) else none))
            (subtreeIsoFOM none (some (1, 0)))) := rfl
      change ((minDagPointedInterp k A).rel (ECRel.edge i)).Realize env ↔
        T.minDag.succ (Fin.cast hc (x 0)) i = some (Fin.cast hc (x 1))
      rw [hrel_eq, FOMFormula.realize_ex, T.minDag_succ, Option.map_eq_some_iff]
      simp only [FOMFormula.realize_and, realize_subtreeIsoFOM,
        Option.elim_some, Option.elim_none, hux 1]
      refine exists_congr fun c => and_congr ?_ ?_
      · refine (FOMFormula.realize_inputRel (L := treeAncLanguage k A)
          (TreeAncRel.edge i) _ _).trans ?_
        change T.succ (env (0, 0)) i = some c ↔ _
        rw [hux 0]
      · rw [← T.minDagIdx_eq_iff, T.minDagIdx_minDagNode]
  | label a =>
      cases a with
      | none =>
          have hrel_eq : (minDagPointedInterp k A).rel (ECRel.label none) =
              FOMFormula.ex (FOMFormula.and
                (FOMFormula.all (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
                  (fun j : Fin 2 => if j.val = 0 then some none else none)))
                (subtreeIsoFOM none (some (0, 0)))) := rfl
          change ((minDagPointedInterp k A).rel (ECRel.label none)).Realize env ↔
            Fin.cast hc (x 0) = T.minDagIdx T.root
          rw [hrel_eq, FOMFormula.realize_ex]
          simp only [FOMFormula.realize_and, FOMFormula.realize_all, realize_subtreeIsoFOM,
            Option.elim_some, Option.elim_none, hux 0]
          constructor
          · rintro ⟨rt, hrt, hiso⟩
            have hrt_eq : rt = T.root := by
              have h1 : T.Anc rt T.root :=
                (FOMFormula.realize_inputRel (L := treeAncLanguage k A) TreeAncRel.anc _ _).mp
                  (hrt T.root)
              exact T.anc_antisymm h1 (T.root_anc rt)
            subst hrt_eq
            have hidx := T.minDagIdx_eq_iff.mpr hiso
            rwa [T.minDagIdx_minDagNode, eq_comm] at hidx
          · intro heq
            refine ⟨T.root, fun z => ?_, ?_⟩
            · exact (FOMFormula.realize_inputRel (L := treeAncLanguage k A) TreeAncRel.anc _ _).mpr
                (T.root_anc z)
            · rw [← T.minDagIdx_eq_iff, T.minDagIdx_minDagNode, heq]
      | some a =>
          have hrel_eq : (minDagPointedInterp k A).rel (ECRel.label (some a)) =
              FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.label a) fun _ => (0, 0) :=
            rfl
          change ((minDagPointedInterp k A).rel (ECRel.label (some a))).Realize env ↔
            T.minDag.label (Fin.cast hc (x 0)) a
          rw [hrel_eq, T.minDag_label]
          refine (FOMFormula.realize_inputRel (L := treeAncLanguage k A)
            (TreeAncRel.label a) _ _).trans ?_
          change T.label (env (0, 0)) a ↔ _
          rw [hux 0]
  | ec =>
      have hrel_eq : (minDagPointedInterp k A).rel ECRel.ec = minDagECFOM (0, 0) (1, 0) (2, 0) :=
        rfl
      have hfol_eq : ∀ u ρ,
          (T.minDag.withMarked (T.minDagIdx T.root)).follow u ρ = T.minDag.follow u ρ := by
        intro u ρ
        induction ρ generalizing u with
        | nil => rfl
        | cons d r ih =>
            simp only [KOrderedGraph.follow_cons]
            have hsucc : (T.minDag.withMarked (T.minDagIdx T.root)).succ u d =
                T.minDag.succ u d := rfl
            rw [hsucc]
            cases T.minDag.succ u d with
            | none => rfl
            | some v => exact ih v
      change ((minDagPointedInterp k A).rel ECRel.ec).Realize env ↔
        ∃ ρ, ρ.length ≤ ecMaxLen k T.minDagSize ∧
          addrCode k ρ = (Fin.cast hc (x 1)).val ∧
          (T.minDag.withMarked (T.minDagIdx T.root)).follow (Fin.cast hc (x 0)) ρ =
            some (Fin.cast hc (x 2))
      simp_rw [hfol_eq]
      rw [hrel_eq]
      exact realize_minDagECFOM T (0, 0) (1, 0) (2, 0) env (Fin.cast hc (x 0))
        (Fin.cast hc (x 1)) (Fin.cast hc (x 2)) (hux 0) (hux 1) (hux 2)

/-- Root-marked version of Lemma 3.5 (`lem:min-dag`). -/
theorem minDagPointed_fomComputable (k : ℕ) (A : Type*) [Finite A] :
    FOMComputableOn
      (fun M : OrderedStruct (treeAncLanguage k A) =>
        ∃ T : KOrderedTree k A M.size, M = T.toAncOrderedStruct)
      (fun _M hM => (Classical.choose hM).minDagPointed.toECOrderedStruct) := by
  have := Fintype.ofFinite A
  refine FOMComputableOn.of_interp (minDagPointedInterp k A)
    (fun M hM => by
      have heq := Classical.choose_spec hM
      rw [heq]; exact (minDagPointedInterp_map (Classical.choose hM)).1)
    (fun M hM => by
      have heq := Classical.choose_spec hM
      obtain ⟨hpos, hm⟩ := minDagPointedInterp_map (Classical.choose hM)
      have hcast : ∀ {M₁ M₂ : OrderedStruct (treeAncLanguage k A)} (h : M₁ = M₂)
          (h1 : 0 < (minDagPointedInterp k A).card M₁)
          (h2 : 0 < (minDagPointedInterp k A).card M₂),
          (minDagPointedInterp k A).mapOfPos M₁ h1 = (minDagPointedInterp k A).mapOfPos M₂ h2 := by
        rintro _ _ rfl _ _; rfl
      exact (hcast heq _ hpos).trans hm)

end MinDagInterp

end Papers.arxiv_1704_08705
