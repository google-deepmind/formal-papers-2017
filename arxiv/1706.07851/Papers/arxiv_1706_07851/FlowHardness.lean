module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Kloster, Philipp Kuinke, Michael P.
   O'Brien, Felix Reidl, Fernando Sánchez Villaamil, Blair D. Sullivan, Andrew van der Poel, "A
   practical fpt algorithm for Flow Decomposition and transcript assembly", arXiv:1706.07851,
   https://arxiv.org/abs/1706.07851. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_1706_07851.FlowHardnessGadget

import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree.Syntax
import CslibFrontier.Logics.Propositional.CNF.ModelCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# NP-Completeness Proofs for `KFD`, `UKFD {1, 2, 4}`, and `UKFR {1, 2, 4}` (Lemma 8)

This module proves semantic correctness of the `ThreeSATThree → {1, 2, 4}` flow-DAG gadget from
`FlowHardnessGadget` and derives NP-completeness of:

* `KFD` (`KFD_npComplete`),
* `UKFD {1, 2, 4}` (`UKFD_124_npComplete`, `UKFD_124_npComplete_unary`), and
* **Lemma 8 (`main.tex:928-938`)**: `UKFR {1, 2, 4}` (`UKFR_124_npComplete`).
-/

public section

namespace Papers.arxiv_1706_07851

open Finset Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Correctness of the `ThreeSATThree → {1, 2, 4}` reduction -/

/-- Annotated arcs `(arc, (f1, f2, f4))` realizing a `{1, 2, 4}`-flow splitting from a satisfying
assignment `σ` of `φ` (assuming pure variables are oriented positively if they occur positively). -/
private def varFixedSplit (i t : ℕ) (b : Bool) : List (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) :=
  let a := 1 + 3 * i
  let tv := 2 + 3 * i
  let fv := 3 + 3 * i
  [(((0, a), 4), (0, 0, 1)), (((0, a), 1), (1, 0, 0)), (((0, a), 1), (1, 0, 0)),
   (((0, a), 1), (1, 0, 0)), (((0, a), 1), (1, 0, 0)),
   (((a, tv), 4), if b then (4, 0, 0) else (0, 0, 1)),
   (((a, fv), 4), if b then (0, 0, 1) else (4, 0, 0)),
   (((0, tv), 2), (0, 1, 0)), (((0, tv), 2), (0, 1, 0)),
   (((tv, t), 4), if b then (0, 2, 0) else (0, 0, 1)),
   (((0, fv), 2), (0, 1, 0)), (((0, fv), 2), (0, 1, 0)),
   (((fv, t), 4), if b then (0, 0, 1) else (0, 2, 0))]

private def litWireSplit (mv : List ℕ) (σ : ℕ → Bool) (j : ℕ) (lit : Literal ℕ) :
    List (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) :=
  let cj := 1 + 3 * mv.length + j
  if decide (lit.1 ∈ mv) then
    let i := mv.idxOf lit.1
    [(((if lit.2 then 2 + 3 * i else 3 + 3 * i, cj), 2),
      if σ lit.1 == lit.2 then (2, 0, 0) else (0, 1, 0))]
  else
    [(((0, cj), 1), (1, 0, 0)), (((0, cj), 1), (1, 0, 0))]

private def varPadSplit (φ : CNF ℕ) (σ : ℕ → Bool) : List (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) :=
  let mv := mixedVars φ
  let t := 1 + 3 * mv.length + φ.length
  (mv.zipIdx).flatMap fun vi =>
    List.replicate (2 - litCount φ vi.1 true)
      (((2 + 3 * vi.2, t), 2), if σ vi.1 then (2, 0, 0) else (0, 1, 0)) ++
    List.replicate (2 - litCount φ vi.1 false)
      (((3 + 3 * vi.2, t), 2), if σ vi.1 then (0, 1, 0) else (2, 0, 0))

private def clauseSplit (r t j : ℕ) (c : Clause ℕ) (σ : ℕ → Bool) :
    List (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) :=
  let cj := 1 + 3 * r + j
  let sat := (c.filter fun l => Literal.eval σ l).length
  List.replicate (3 - c.length) (((0, cj), 2), (0, 1, 0)) ++
    [(((cj, t), 4), (2 * (sat - 1), 3 - sat, 0)),
     (((cj, t), 1), (1, 0, 0)),
     (((cj, t), 1), (1, 0, 0))]

private def threeSAT3ArcsSplit (φ : CNF ℕ) (σ : ℕ → Bool) :
    List (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) :=
  let mv := mixedVars φ
  let r := mv.length
  let t := 1 + 3 * r + φ.length
  ((mv.zipIdx).flatMap fun vi => varFixedSplit vi.2 t (σ vi.1)) ++
  ((φ.zipIdx).flatMap fun cj => cj.1.flatMap fun lit => litWireSplit mv σ cj.2 lit) ++
  varPadSplit φ σ ++
  ((φ.zipIdx).flatMap fun cj => clauseSplit r t cj.2 cj.1 σ)

private lemma list_filter_map_sum_append {α : Type*} (l₁ l₂ : List α) (p : α → Bool) (w : α → ℕ) :
    (((l₁ ++ l₂).filter p).map w).sum =
      ((l₁.filter p).map w).sum + ((l₂.filter p).map w).sum := by
  simp [List.filter_append, List.map_append]

private lemma list_filter_map_sum_eq_zero {α : Type*} (l : List α) (f : α → ℕ) (v : ℕ) (w : α → ℕ)
    (h : ∀ a ∈ l, f a ≠ v) : ((l.filter fun a => f a == v).map w).sum = 0 := by
  rw [List.filter_eq_nil_iff.2 fun a ha => by simp [h a ha]]; rfl

private lemma map_fst_threeSAT3ArcsSplit (φ : CNF ℕ) (σ : ℕ → Bool) :
    (threeSAT3ArcsSplit φ σ).map Prod.fst = (threeSAT3CoreDAG φ).arcs := by
  rw [threeSAT3CoreDAG_arcs]
  unfold threeSAT3ArcsSplit
  simp only [List.map_append]
  congr 1
  · congr 1
    · congr 1
      · rw [varFixedArcs_eq_flatMap]
        have h1 : ∀ (l : List ℕ) (s : ℕ),
            ((l.zipIdx s).flatMap fun vi => varFixedSplit vi.2
              (1 + 3 * (mixedVars φ).length + φ.length) (σ vi.1)).map Prod.fst =
            ((List.range l.length).map (s + ·)).flatMap fun i =>
              varFixedBlock i (1 + 3 * (mixedVars φ).length + φ.length) := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons a rest ih =>
            intro s
            rw [List.zipIdx_cons, List.flatMap_cons, List.map_append, ih (s + 1),
              List.length_cons, List.range_succ_eq_map, List.map_cons, List.flatMap_cons]
            refine congrArg₂ List.append ?_ ?_
            · rw [Nat.add_zero, varFixedBlock_eq_list]; unfold varFixedSplit; cases σ a <;> rfl
            · rw [List.map_map]
              congr 1; congr 1; funext x; dsimp; omega
        simpa using h1 (mixedVars φ) 0
      · rw [litWireArcs_eq_flatMap]
        simp only [List.map_flatMap]
        refine congrArg (List.flatMap · _) (funext fun ⟨c, j⟩ => ?_)
        refine congrArg (List.flatMap · _) (funext fun lit => ?_)
        rw [litWireBlock_eq_ite]; unfold litWireSplit
        by_cases hm : lit.1 ∈ mixedVars φ
        · simp [hm]
        · simp [hm]
    · rw [varPadArcs_eq_flatMap]; unfold varPadSplit
      simp only [List.map_flatMap]
      refine congrArg (List.flatMap · _) (funext fun ⟨v, i⟩ => ?_)
      simp [List.map_append, List.map_replicate]
  · rw [clauseArcs_eq_flatMap]
    simp only [List.map_flatMap]
    refine congrArg (List.flatMap · _) (funext fun ⟨c, j⟩ => ?_)
    rw [clauseBlock_eq_append]; unfold clauseSplit
    simp [List.map_append, List.map_replicate]

private lemma fin_sum_of_list_proj {d : FlowDAG} {L : List (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ))}
    (hL : L.map Prod.fst = d.arcs) (hval : d.IsValid) (v : Fin d.numVerts)
    (proj : ℕ × ℕ × ℕ → ℕ) (isIn : Bool) :
    (∑ a ∈ (if isIn then (d.toStDAG hval).inArcs v else (d.toStDAG hval).outArcs v),
        proj (L[a.val]'(by
          have := congrArg List.length hL; rw [List.length_map] at this; omega)).2) =
      ((L.filter fun x => (if isIn then x.1.1.2 else x.1.1.1) == v.val).map
        fun x => proj x.2).sum := by
  have hlen : L.length = d.arcs.length := by
    have := congrArg List.length hL; rwa [List.length_map] at this
  have hget : ∀ (a : Fin d.arcs.length), (L[a.val]'(by omega)).1 = d.arcs[a.val] := fun a => by
    have := congrArg (fun l => l[a.val]?) hL
    simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : a.val < L.length),
      List.getElem?_eq_getElem a.2, Option.map_some, Option.some.injEq] at this
    exact this
  have hfin : ∀ (M : List (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)))
      (P : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) → Bool),
      (∑ i : Fin M.length, if P M[i.val] then proj M[i.val].2 else 0) =
        ((M.filter P).map fun x => proj x.2).sum := by
    intro M P
    induction M with
    | nil => simp
    | cons x rest ih =>
      have hsum : (∑ i : Fin (x :: rest).length,
            if P (x :: rest)[i.val] then proj (x :: rest)[i.val].2 else 0) =
          ∑ i : Fin (rest.length + 1),
            if P (x :: rest)[i.val] then proj (x :: rest)[i.val].2 else 0 := rfl
      rw [hsum, Fin.sum_univ_succ, List.filter_cons]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]
      by_cases h : P x = true <;> simp [h]
  rw [← hfin L (fun x => (if isIn then x.1.1.2 else x.1.1.1) == v.val)]
  rw [← Finset.sum_filter]
  refine Finset.sum_equiv (finCongr hlen.symm) (fun a => ?_) (fun a _ => by simp)
  cases isIn
  · simp [StDAG.mem_outArcs, Fin.ext_iff, FlowDAG.toStDAG_src_val, ← hget a]
  · simp [StDAG.mem_inArcs, Fin.ext_iff, FlowDAG.toStDAG_tgt_val, ← hget a]

private theorem threeSAT3Core_satisfiable_to_split {φ : CNF ℕ}
    (hsyn : ThreeSATThree.syntaxCheck φ = true) (hne : φ ≠ []) (hnoE : ∀ c ∈ φ, c ≠ []) :
    let hval := threeSAT3CoreDAG_isValid hsyn hne hnoE
    let G := (threeSAT3CoreDAG φ).toStDAG hval
    let f := (threeSAT3CoreDAG φ).toStFlow hval
    φ.Satisfiable →
      ∃ f1 f2 f4 : Fin (threeSAT3CoreDAG φ).arcs.length → ℕ,
        IsFlowSplit124 G f f1 f2 f4 ∧ ∀ a ∈ G.outArcs G.s, f1 a + f2 a + f4 a = 1 := by
  obtain ⟨hwidth, hocc⟩ := (ThreeSATThree.syntaxCheck_iff φ).1 hsyn
  intro hval G f
  set mv := mixedVars φ with hmv
  set r := (mixedVars φ).length with hr
  set m := φ.length with hm
  set t := 1 + 3 * r + m with ht
  have hmv_len : mv.length = r := by rw [hmv, hr]
  have hnodup := nodup_mixedVars φ
  -- Forward: satisfying assignment `σ` → orient pure variables to `σ'` → split
  rintro ⟨σ, hσ⟩
  let σ' : ℕ → Bool := fun v => if v ∈ mv then σ v else decide (0 < litCount φ v true)
  have hσ' : ∀ c ∈ φ, ∃ l ∈ c, Literal.eval σ' l = true := by
    intro c hc
    have hceval := (CNF.eval_eq_true_iff σ φ).1 hσ c hc
    obtain ⟨l, hl, hleval⟩ := (Clause.eval_eq_true_iff σ c).1 hceval
    refine ⟨l, hl, ?_⟩
    simp only [Literal.eval_eq_true_iff, σ'] at hleval ⊢
    by_cases hm : l.1 ∈ mv
    · simp [hm, hleval]
    · simp only [hm, ↓reduceIte]
      rcases l with ⟨u, b⟩
      cases b
      · simp only [decide_eq_false_iff_not, not_lt, Nat.le_zero]
        by_contra hpos
        have h1 : 0 < litCount φ u true := Nat.pos_of_ne_zero hpos
        have h2 : 0 < litCount φ u false := (litCount_pos_iff φ u false).2 ⟨c, hc, hl⟩
        exact hm ((mem_mixedVars_iff φ u).2 ⟨h1, h2⟩)
      · exact decide_eq_true ((litCount_pos_iff φ u true).2 ⟨c, hc, hl⟩)
  have hpure_true : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∉ mv → Literal.eval σ' l = true := by
    intro c hc l hl hnm
    simp only [Literal.eval_eq_true_iff, σ', hnm, ↓reduceIte]
    rcases l with ⟨u, b⟩
    cases b
    · simp only [decide_eq_false_iff_not, not_lt, Nat.le_zero]
      by_contra hpos
      exact hnm ((mem_mixedVars_iff φ u).2
        ⟨Nat.pos_of_ne_zero hpos, (litCount_pos_iff φ u false).2 ⟨c, hc, hl⟩⟩)
    · exact decide_eq_true ((litCount_pos_iff φ u true).2 ⟨c, hc, hl⟩)
  let L := threeSAT3ArcsSplit φ σ'
  have hL : L.map Prod.fst = (threeSAT3CoreDAG φ).arcs := map_fst_threeSAT3ArcsSplit φ σ'
  have hlen : L.length = (threeSAT3CoreDAG φ).arcs.length := by
    have := congrArg List.length hL; rwa [List.length_map] at this
  let f1 : Fin (threeSAT3CoreDAG φ).arcs.length → ℕ := fun a => (L[a.val]'(by omega)).2.1
  let f2 : Fin (threeSAT3CoreDAG φ).arcs.length → ℕ := fun a => (L[a.val]'(by omega)).2.2.1
  let f4 : Fin (threeSAT3CoreDAG φ).arcs.length → ℕ := fun a => (L[a.val]'(by omega)).2.2.2
  -- Pointwise invariant on `L`: `f = f1 + 2*f2 + 4*f4`, and if `src = 0` then `f1 + f2 + f4 = 1`
  have hL_pt : ∀ x ∈ L, x.1.2 = x.2.1 + 2 * x.2.2.1 + 4 * x.2.2.2 ∧
      (x.1.1.1 = 0 → x.2.1 + x.2.2.1 + x.2.2.2 = 1) := by
    intro x hx
    simp only [L, threeSAT3ArcsSplit, List.mem_append, List.mem_flatMap] at hx
    rcases hx with ((⟨⟨u, i⟩, _, hx⟩ | ⟨⟨c, j⟩, _, lit, _, hx⟩) | hx) | ⟨⟨c, j⟩, hcj, hx⟩
    · simp only [varFixedSplit, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals cases σ' u <;> simp
    · simp only [litWireSplit] at hx
      by_cases hmem : lit.1 ∈ mixedVars φ
      · simp only [hmem, decide_true, ↓reduceIte, List.mem_singleton] at hx; subst hx
        cases σ' lit.1 == lit.2 <;> cases lit.2 <;> simp
      · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp
    · simp only [varPadSplit, List.mem_flatMap, List.mem_append, List.mem_replicate] at hx
      rcases hx with ⟨⟨u, i⟩, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> cases σ' u <;> simp
    · have hc_mem : c ∈ φ := by
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hcj
        simp only [List.length_zipIdx] at hidx
        simp only [List.getElem_zipIdx, Nat.zero_add] at hget
        have := congrArg Prod.fst hget; dsimp at this; rw [← this]; exact List.getElem_mem hidx
      have hsat_ge : 1 ≤ (c.filter fun l => Literal.eval σ' l).length := by
        obtain ⟨l, hl, hleval⟩ := hσ' c hc_mem
        exact List.length_pos_of_mem (List.mem_filter.2 ⟨hl, hleval⟩)
      have hsat_le : (c.filter fun l => Literal.eval σ' l).length ≤ 3 :=
        (List.length_filter_le _ _).trans (hwidth c hc_mem)
      simp only [clauseSplit, List.mem_append, List.mem_replicate, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with ⟨_, rfl⟩ | rfl | rfl | rfl <;> (refine ⟨?_, ?_⟩ <;> dsimp <;> omega)
  -- Conservation for all 3 components simultaneously via `proj : ℕ × ℕ × ℕ → ℕ`
  have hcons_all : ∀ (proj : ℕ × ℕ × ℕ → ℕ),
      (proj = Prod.fst ∨ proj = (fun q => q.2.1) ∨ proj = (fun q => q.2.2)) →
      ∀ v : Fin (threeSAT3CoreDAG φ).numVerts, v ≠ G.s → v ≠ G.t →
        ∑ a ∈ G.inArcs v, proj (L[a.val]'(by omega)).2 =
          ∑ a ∈ G.outArcs v, proj (L[a.val]'(by omega)).2 := by
    intro proj hproj v hvs hvt
    have hv0 : v.val ≠ 0 := fun h => hvs (Fin.ext (by
      rw [FlowDAG.toStDAG_s_val]; exact h))
    have hvt' : v.val ≠ t := fun h => hvt (Fin.ext (by
      rw [FlowDAG.toStDAG_t_val, threeSAT3CoreDAG_sink]; omega))
    have hv_lt : v.val < t := by
      have h := lt_of_lt_of_eq v.2 (threeSAT3CoreDAG_numVerts φ)
      omega
    have hfin_in := fin_sum_of_list_proj hL hval v proj true
    have hfin_out := fin_sum_of_list_proj hL hval v proj false
    simp only [↓reduceIte, Bool.false_eq_true] at hfin_in hfin_out
    rw [hfin_in, hfin_out]
    simp only [L, threeSAT3ArcsSplit, list_filter_map_sum_append]
    rw [← hmv, ← hr, ← hm, ← ht]
    -- Compute each of the 4 parts at `v.val`
    by_cases hvar : v.val < 1 + 3 * r
    · let i := (v.val - 1) / 3
      have hi : i < r := by omega
      have hrem : (v.val - 1) % 3 = 0 ∨ (v.val - 1) % 3 = 1 ∨ (v.val - 1) % 3 = 2 := by omega
      -- Clause, varPad-in, litWire-in vanish for `v.val < 1 + 3*r`
      have hcl_in : ((((φ.zipIdx).flatMap fun cj => clauseSplit r t cj.2 cj.1 σ').filter
          fun x => x.1.1.2 == v.val).map fun x => proj x.2).sum = 0 := by
        refine list_filter_map_sum_eq_zero _ _ _ _ fun x hx => ?_
        simp only [clauseSplit, List.mem_flatMap, List.mem_append, List.mem_replicate,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with ⟨_, _, ⟨_, rfl⟩ | rfl | rfl | rfl⟩ <;> (dsimp; omega)
      have hcl_out : ((((φ.zipIdx).flatMap fun cj => clauseSplit r t cj.2 cj.1 σ').filter
          fun x => x.1.1.1 == v.val).map fun x => proj x.2).sum = 0 := by
        refine list_filter_map_sum_eq_zero _ _ _ _ fun x hx => ?_
        simp only [clauseSplit, List.mem_flatMap, List.mem_append, List.mem_replicate,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with ⟨_, _, ⟨_, rfl⟩ | rfl | rfl | rfl⟩ <;> (dsimp; omega)
      have hpad_in : (((varPadSplit φ σ').filter fun x => x.1.1.2 == v.val).map
          fun x => proj x.2).sum = 0 := by
        refine list_filter_map_sum_eq_zero _ _ _ _ fun x hx => ?_
        simp only [varPadSplit, List.mem_flatMap, List.mem_append, List.mem_replicate] at hx
        rcases hx with ⟨_, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> (dsimp; omega)
      have hlit_in : ((((φ.zipIdx).flatMap fun cj => cj.1.flatMap
          fun lit => litWireSplit mv σ' cj.2 lit).filter fun x => x.1.1.2 == v.val).map
          fun x => proj x.2).sum = 0 := by
        refine list_filter_map_sum_eq_zero _ _ _ _ fun x hx => ?_
        simp only [litWireSplit, List.mem_flatMap] at hx
        rcases hx with ⟨_, _, lit, _, hx⟩
        by_cases hmem : lit.1 ∈ mv
        · simp only [hmem, decide_true, ↓reduceIte, List.mem_singleton] at hx; subst hx
          dsimp; omega
        · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> (dsimp; omega)
      rw [hcl_in, hcl_out, hpad_in, hlit_in]
      -- Helper for `litWireSplit` leaving `T_i` or `F_i`
      have hlit_var_out : ∀ (pol : Bool), v.val = (if pol then 2 + 3 * i else 3 + 3 * i) →
          ((((φ.zipIdx).flatMap fun cj => cj.1.flatMap
            fun lit => litWireSplit mv σ' cj.2 lit).filter
            fun x => x.1.1.1 == v.val).map fun x => proj x.2).sum =
          litCount φ mv[i] pol * proj (if σ' mv[i] == pol then (2, 0, 0) else (0, 1, 0)) := by
        intro pol hv_eq
        have hidx_eq : ∀ w : ℕ, (w ∈ mv ∧ mv.idxOf w = i) ↔ w = mv[i] := fun w =>
          ⟨fun ⟨hw, hidx⟩ => by
            have hget := List.getElem_idxOf (List.idxOf_lt_length_of_mem hw)
            have hc : mv[mv.idxOf w]'(List.idxOf_lt_length_of_mem hw) = mv[i]'(hmv_len ▸ hi) := by
              congr 1
            exact hget.symm.trans hc,
           fun h => h ▸ ⟨List.getElem_mem (hmv_len ▸ hi), hnodup.idxOf_getElem i hi⟩⟩
        rw [list_filter_map_sum_flatMap]
        have hgen : ∀ (l : List (Clause ℕ)) (s : ℕ),
            ((l.zipIdx s).map fun cj =>
              (((cj.1.flatMap fun lit => litWireSplit mv σ' cj.2 lit).filter
                fun x => x.1.1.1 == v.val).map fun x => proj x.2).sum).sum =
            (l.map fun c => (c.filter fun l => l.1 == mv[i] && l.2 == pol).length).sum *
              proj (if σ' mv[i] == pol then (2, 0, 0) else (0, 1, 0)) := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons c rest ih =>
            intro s
            rw [List.zipIdx_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
              ih (s + 1), Nat.add_mul]
            congr 1
            rw [list_filter_map_sum_flatMap]
            induction c with
            | nil => simp
            | cons lit r ihr =>
              rw [List.map_cons, List.sum_cons, List.filter_cons, ihr]
              unfold litWireSplit
              by_cases hmem : lit.1 ∈ mv
              · simp only [hmem, decide_true, ↓reduceIte, List.filter_cons, List.filter_nil]
                have hcond :
                    ((if lit.2 then 2 + 3 * mv.idxOf lit.1 else 3 + 3 * mv.idxOf lit.1) ==
                      v.val) = (lit.1 == mv[i] && lit.2 == pol) := by
                  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Bool.and_eq_true, hv_eq]
                  constructor
                  · intro heq
                    have hp : lit.2 = pol := by
                      cases hl2 : lit.2 <;> cases hp2 : pol <;>
                        simp [hl2, hp2] at heq ⊢ <;> omega
                    have hx : mv.idxOf lit.1 = i := by
                      cases hl2 : lit.2 <;> cases hp2 : pol <;>
                        simp [hl2, hp2] at heq hp <;> omega
                    exact ⟨(hidx_eq lit.1).1 ⟨hmem, hx⟩, hp⟩
                  · rintro ⟨hu, hp⟩; rw [hp, ((hidx_eq lit.1).2 hu).2]
                rw [hcond]
                by_cases hm' : lit.1 = mv[i] ∧ lit.2 = pol
                · rcases hm' with ⟨hu, hp⟩
                  rw [hu, hp]
                  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, List.length_cons,
                    List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
                  ring
                · have hf : (lit.1 == mv[i] && lit.2 == pol) = false := by
                    rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
                    exact not_and_or.1 hm'
                  simp [hf]
              · have hne : lit.1 ≠ mv[i] := fun heq => hmem (heq ▸ List.getElem_mem (hmv_len ▸ hi))
                have h0 : (0 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
                simp [hmem, h0, hne]
        simpa [litCount_eq_sum] using hgen φ 0
      rcases hrem with hr0 | hr1 | hr2
      · -- `v = A_i = 1 + 3*i`
        have hv_eq : v.val = 1 + 3 * i := by omega
        have hlit_out : ((((φ.zipIdx).flatMap fun cj => cj.1.flatMap
            fun lit => litWireSplit mv σ' cj.2 lit).filter fun x => x.1.1.1 == v.val).map
            fun x => proj x.2).sum = 0 := by
          refine list_filter_map_sum_eq_zero _ _ _ _ fun x hx => ?_
          simp only [litWireSplit, List.mem_flatMap] at hx
          rcases hx with ⟨_, _, lit, _, hx⟩
          by_cases hmem : lit.1 ∈ mv
          · simp only [hmem, decide_true, ↓reduceIte, List.mem_singleton] at hx; subst hx
            cases lit.2 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
          · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> (dsimp; omega)
        have hpad_out : (((varPadSplit φ σ').filter fun x => x.1.1.1 == v.val).map
            fun x => proj x.2).sum = 0 := by
          refine list_filter_map_sum_eq_zero _ _ _ _ fun x hx => ?_
          simp only [varPadSplit, List.mem_flatMap, List.mem_append, List.mem_replicate] at hx
          rcases hx with ⟨_, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> (dsimp; omega)
        rw [hlit_out, hpad_out, list_filter_map_sum_flatMap, list_filter_map_sum_flatMap]
        have hstep : ∀ vi : ℕ × ℕ,
            (((varFixedSplit vi.2 t (σ' vi.1)).filter fun x => x.1.1.2 == v.val).map
              fun x => proj x.2).sum =
            (((varFixedSplit vi.2 t (σ' vi.1)).filter fun x => x.1.1.1 == v.val).map
              fun x => proj x.2).sum := fun vi => by
          unfold varFixedSplit
          have h0 : (0 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
          have htne : (t == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
          by_cases hvi : vi.2 = i
          · rw [hvi]
            have h1 : (1 + 3 * i == v.val) = true := beq_iff_eq.2 hv_eq.symm
            have h2 : (2 + 3 * i == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
            have h3 : (3 + 3 * i == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
            rcases hproj with hp | hp | hp <;>
              cases _ : σ' vi.1 <;> simp [hp, h0, htne, h1, h2, h3]
          · have h1 : (1 + 3 * vi.2 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
            have h2 : (2 + 3 * vi.2 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
            have h3 : (3 + 3 * vi.2 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
            simp [h0, htne, h1, h2, h3]
        simp_rw [hstep]
      · -- `v = T_i = 2 + 3*i`
        have hv_eq : v.val = 2 + 3 * i := by omega
        have hlo := hlit_var_out true (by simpa using hv_eq)
        have hpo : (((varPadSplit φ σ').filter fun x => x.1.1.1 == v.val).map
            fun x => proj x.2).sum =
            (2 - litCount φ mv[i] true) *
              proj (if σ' mv[i] then (2, 0, 0) else (0, 1, 0)) := by
          rw [varPadSplit, list_filter_map_sum_flatMap]
          have hstep : ∀ vi : ℕ × ℕ,
              ((((List.replicate (2 - litCount φ vi.1 true)
                  (((2 + 3 * vi.2, 1 + 3 * (mixedVars φ).length + φ.length), 2),
                    if σ' vi.1 then (2, 0, 0) else (0, 1, 0)) ++
                List.replicate (2 - litCount φ vi.1 false)
                  (((3 + 3 * vi.2, 1 + 3 * (mixedVars φ).length + φ.length), 2),
                    if σ' vi.1 then (0, 1, 0) else (2, 0, 0))).filter
                fun x : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => x.1.1.1 == v.val).map
                fun x : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => proj x.2).sum) =
              if vi.2 = i then (2 - litCount φ vi.1 true) *
                proj (if σ' vi.1 then (2, 0, 0) else (0, 1, 0)) else 0 := fun vi => by
            rw [list_filter_map_sum_append, list_filter_map_sum_replicate,
              list_filter_map_sum_replicate]
            have h3 : (3 + 3 * vi.2 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
            by_cases hvi : vi.2 = i
            · rw [hvi]
              have h2 : (2 + 3 * i == v.val) = true := beq_iff_eq.2 hv_eq.symm
              have h3' : (3 + 3 * i == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
              simp [h2, h3']
            · have h2 : (2 + 3 * vi.2 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
              simp [hvi, h2, h3]
          simp_rw [hstep]
          exact list_sum_map_ite_zipIdx (mixedVars φ) i (fun u => (2 - litCount φ u true) *
            proj (if σ' u then (2, 0, 0) else (0, 1, 0))) hi
        have hfi : ((((mv.zipIdx).flatMap fun vi => varFixedSplit vi.2 t (σ' vi.1)).filter
            fun x => x.1.1.2 == v.val).map fun x => proj x.2).sum =
            proj (if σ' mv[i] then (4, 0, 0) else (0, 0, 1)) + 2 * proj (0, 1, 0) := by
          rw [list_filter_map_sum_flatMap]
          have hstep : ∀ vi : ℕ × ℕ,
              (((varFixedSplit vi.2 t (σ' vi.1)).filter fun x => x.1.1.2 == v.val).map
                fun x => proj x.2).sum =
              if vi.2 = i then proj (if σ' vi.1 then (4, 0, 0) else (0, 0, 1)) +
                2 * proj (0, 1, 0) else 0 := fun vi => by
            unfold varFixedSplit
            have htne : (t == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
            by_cases hvi : vi.2 = i
            · rw [hvi]
              have h1 : (1 + 3 * i == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
              have h2 : (2 + 3 * i == v.val) = true := beq_iff_eq.2 hv_eq.symm
              have h3 : (3 + 3 * i == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
              simp [htne, h1, h2, h3]; omega
            · have h1 : (1 + 3 * vi.2 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
              have h2 : (2 + 3 * vi.2 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
              have h3 : (3 + 3 * vi.2 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
              simp [hvi, htne, h1, h2, h3]
          simp_rw [hstep]
          exact list_sum_map_ite_zipIdx mv i (fun u =>
            proj (if σ' u then (4, 0, 0) else (0, 0, 1)) + 2 * proj (0, 1, 0)) (hmv_len ▸ hi)
        have hfo : ((((mv.zipIdx).flatMap fun vi => varFixedSplit vi.2 t (σ' vi.1)).filter
            fun x => x.1.1.1 == v.val).map fun x => proj x.2).sum =
            proj (if σ' mv[i] then (0, 2, 0) else (0, 0, 1)) := by
          rw [list_filter_map_sum_flatMap]
          have hstep : ∀ vi : ℕ × ℕ,
              (((varFixedSplit vi.2 t (σ' vi.1)).filter fun x => x.1.1.1 == v.val).map
                fun x => proj x.2).sum =
              if vi.2 = i then proj (if σ' vi.1 then (0, 2, 0) else (0, 0, 1))
              else 0 := fun vi => by
            unfold varFixedSplit
            have h0 : (0 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
            by_cases hvi : vi.2 = i
            · rw [hvi]
              have h1 : (1 + 3 * i == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
              have h2 : (2 + 3 * i == v.val) = true := beq_iff_eq.2 hv_eq.symm
              have h3 : (3 + 3 * i == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
              simp [h0, h1, h2, h3]
            · have h1 : (1 + 3 * vi.2 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
              have h2 : (2 + 3 * vi.2 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
              have h3 : (3 + 3 * vi.2 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
              simp [hvi, h0, h1, h2, h3]
          simp_rw [hstep]
          exact list_sum_map_ite_zipIdx mv i
            (fun u => proj (if σ' u then (0, 2, 0) else (0, 0, 1))) (hmv_len ▸ hi)
        have hle2 : litCount φ mv[i] true ≤ 2 := by
          simpa only [hmv] using (litCount_le_two_of_mem_mixedVars hocc (List.getElem_mem hi)).2.1
        rw [hlo, hpo, hfi, hfo]
        rcases hproj with hp | hp | hp <;> cases _ : σ' mv[i] <;> simp [hp] <;> omega
      · -- `v = F_i = 3 + 3*i`
        have hv_eq : v.val = 3 + 3 * i := by omega
        have hlo := hlit_var_out false (by simpa using hv_eq)
        have hpo : (((varPadSplit φ σ').filter fun x => x.1.1.1 == v.val).map
            fun x => proj x.2).sum =
            (2 - litCount φ mv[i] false) *
              proj (if σ' mv[i] then (0, 1, 0) else (2, 0, 0)) := by
          rw [varPadSplit, list_filter_map_sum_flatMap]
          have hstep : ∀ vi : ℕ × ℕ,
              ((((List.replicate (2 - litCount φ vi.1 true)
                  (((2 + 3 * vi.2, 1 + 3 * (mixedVars φ).length + φ.length), 2),
                    if σ' vi.1 then (2, 0, 0) else (0, 1, 0)) ++
                List.replicate (2 - litCount φ vi.1 false)
                  (((3 + 3 * vi.2, 1 + 3 * (mixedVars φ).length + φ.length), 2),
                    if σ' vi.1 then (0, 1, 0) else (2, 0, 0))).filter
                fun x : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => x.1.1.1 == v.val).map
                fun x : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => proj x.2).sum) =
              if vi.2 = i then (2 - litCount φ vi.1 false) *
                proj (if σ' vi.1 then (0, 1, 0) else (2, 0, 0)) else 0 := fun vi => by
            rw [list_filter_map_sum_append, list_filter_map_sum_replicate,
              list_filter_map_sum_replicate]
            have h2 : (2 + 3 * vi.2 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
            by_cases hvi : vi.2 = i
            · rw [hvi]
              have h2' : (2 + 3 * i == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
              have h3 : (3 + 3 * i == v.val) = true := beq_iff_eq.2 hv_eq.symm
              simp [h2', h3]
            · have h3 : (3 + 3 * vi.2 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
              simp [hvi, h2, h3]
          simp_rw [hstep]
          exact list_sum_map_ite_zipIdx (mixedVars φ) i (fun u => (2 - litCount φ u false) *
            proj (if σ' u then (0, 1, 0) else (2, 0, 0))) hi
        have hfi : ((((mv.zipIdx).flatMap fun vi => varFixedSplit vi.2 t (σ' vi.1)).filter
            fun x => x.1.1.2 == v.val).map fun x => proj x.2).sum =
            proj (if σ' mv[i] then (0, 0, 1) else (4, 0, 0)) + 2 * proj (0, 1, 0) := by
          rw [list_filter_map_sum_flatMap]
          have hstep : ∀ vi : ℕ × ℕ,
              (((varFixedSplit vi.2 t (σ' vi.1)).filter fun x => x.1.1.2 == v.val).map
                fun x => proj x.2).sum =
              if vi.2 = i then proj (if σ' vi.1 then (0, 0, 1) else (4, 0, 0)) +
                2 * proj (0, 1, 0) else 0 := fun vi => by
            unfold varFixedSplit
            have htne : (t == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
            by_cases hvi : vi.2 = i
            · rw [hvi]
              have h1 : (1 + 3 * i == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
              have h2 : (2 + 3 * i == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
              have h3 : (3 + 3 * i == v.val) = true := beq_iff_eq.2 hv_eq.symm
              simp [htne, h1, h2, h3]; omega
            · have h1 : (1 + 3 * vi.2 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
              have h2 : (2 + 3 * vi.2 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
              have h3 : (3 + 3 * vi.2 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
              simp [hvi, htne, h1, h2, h3]
          simp_rw [hstep]
          exact list_sum_map_ite_zipIdx mv i (fun u =>
            proj (if σ' u then (0, 0, 1) else (4, 0, 0)) + 2 * proj (0, 1, 0)) (hmv_len ▸ hi)
        have hfo : ((((mv.zipIdx).flatMap fun vi => varFixedSplit vi.2 t (σ' vi.1)).filter
            fun x => x.1.1.1 == v.val).map fun x => proj x.2).sum =
            proj (if σ' mv[i] then (0, 0, 1) else (0, 2, 0)) := by
          rw [list_filter_map_sum_flatMap]
          have hstep : ∀ vi : ℕ × ℕ,
              (((varFixedSplit vi.2 t (σ' vi.1)).filter fun x => x.1.1.1 == v.val).map
                fun x => proj x.2).sum =
              if vi.2 = i then proj (if σ' vi.1 then (0, 0, 1) else (0, 2, 0))
              else 0 := fun vi => by
            unfold varFixedSplit
            have h0 : (0 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
            by_cases hvi : vi.2 = i
            · rw [hvi]
              have h1 : (1 + 3 * i == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
              have h2 : (2 + 3 * i == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
              have h3 : (3 + 3 * i == v.val) = true := beq_iff_eq.2 hv_eq.symm
              simp [h0, h1, h2, h3]
            · have h1 : (1 + 3 * vi.2 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
              have h2 : (2 + 3 * vi.2 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
              have h3 : (3 + 3 * vi.2 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
              simp [hvi, h0, h1, h2, h3]
          simp_rw [hstep]
          exact list_sum_map_ite_zipIdx mv i
            (fun u => proj (if σ' u then (0, 0, 1) else (0, 2, 0))) (hmv_len ▸ hi)
        have hle2 : litCount φ mv[i] false ≤ 2 := by
          simpa only [hmv] using
            (litCount_le_two_of_mem_mixedVars hocc (List.getElem_mem hi)).2.2.2
        rw [hlo, hpo, hfi, hfo]
        rcases hproj with hp | hp | hp <;> cases _ : σ' mv[i] <;> simp [hp] <;> omega
    · -- Clause vertex `v = C_j = 1 + 3*r + j`
      let j := v.val - (1 + 3 * r)
      have hj : j < m := by omega
      have hv_eq : v.val = 1 + 3 * r + j := by omega
      have hfi : ((((mv.zipIdx).flatMap fun vi => varFixedSplit vi.2 t (σ' vi.1)).filter
          fun x => x.1.1.2 == v.val).map fun x => proj x.2).sum = 0 := by
        refine list_filter_map_sum_eq_zero _ _ _ _ fun x hx => ?_
        simp only [varFixedSplit, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with ⟨⟨u, k⟩, hk, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl⟩ <;>
          (have hk' : k < r := by
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hk
            simp only [List.length_zipIdx] at hidx
            simp only [List.getElem_zipIdx, Nat.zero_add] at hget
            have := congrArg Prod.snd hget; dsimp at this; omega) <;>
          (dsimp; omega)
      have hfo : ((((mv.zipIdx).flatMap fun vi => varFixedSplit vi.2 t (σ' vi.1)).filter
          fun x => x.1.1.1 == v.val).map fun x => proj x.2).sum = 0 := by
        refine list_filter_map_sum_eq_zero _ _ _ _ fun x hx => ?_
        simp only [varFixedSplit, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with ⟨⟨u, k⟩, hk, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl⟩ <;>
          (have hk' : k < r := by
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hk
            simp only [List.length_zipIdx] at hidx
            simp only [List.getElem_zipIdx, Nat.zero_add] at hget
            have := congrArg Prod.snd hget; dsimp at this; omega) <;>
          (dsimp; omega)
      have hpi : (((varPadSplit φ σ').filter fun x => x.1.1.2 == v.val).map
          fun x => proj x.2).sum = 0 := by
        refine list_filter_map_sum_eq_zero _ _ _ _ fun x hx => ?_
        simp only [varPadSplit, List.mem_flatMap, List.mem_append, List.mem_replicate] at hx
        rcases hx with ⟨_, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> (dsimp; omega)
      have hpo : (((varPadSplit φ σ').filter fun x => x.1.1.1 == v.val).map
          fun x => proj x.2).sum = 0 := by
        refine list_filter_map_sum_eq_zero _ _ _ _ fun x hx => ?_
        simp only [varPadSplit, List.mem_flatMap, List.mem_append, List.mem_replicate] at hx
        rcases hx with ⟨⟨u, k⟩, hk, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;>
          (have hk' : k < r := by
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hk
            simp only [List.length_zipIdx] at hidx
            simp only [List.getElem_zipIdx, Nat.zero_add] at hget
            have := congrArg Prod.snd hget; dsimp at this; omega) <;>
          (dsimp; omega)
      have hlo : ((((φ.zipIdx).flatMap fun cj => cj.1.flatMap
          fun lit => litWireSplit mv σ' cj.2 lit).filter fun x => x.1.1.1 == v.val).map
          fun x => proj x.2).sum = 0 := by
        refine list_filter_map_sum_eq_zero _ _ _ _ fun x hx => ?_
        simp only [litWireSplit, List.mem_flatMap] at hx
        rcases hx with ⟨_, _, lit, _, hx⟩
        by_cases hm : lit.1 ∈ mv
        · simp only [hm, decide_true, ↓reduceIte, List.mem_singleton] at hx; subst hx
          have hidx : mv.idxOf lit.1 < r := hmv_len ▸ List.idxOf_lt_length_of_mem hm
          cases lit.2 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
        · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> (dsimp; omega)
      let sat := (φ[j].filter fun l => Literal.eval σ' l).length
      have hsat_ge : 1 ≤ sat := by
        obtain ⟨l, hl, hleval⟩ := hσ' φ[j] (List.getElem_mem hj)
        exact List.length_pos_of_mem (List.mem_filter.2 ⟨hl, hleval⟩)
      have hsat_le : sat ≤ φ[j].length := List.length_filter_le _ _
      have hw3 : φ[j].length ≤ 3 := hwidth _ (List.getElem_mem hj)
      have hli : ((((φ.zipIdx).flatMap fun cj => cj.1.flatMap
          fun lit => litWireSplit mv σ' cj.2 lit).filter fun x => x.1.1.2 == v.val).map
          fun x => proj x.2).sum =
          sat * proj (2, 0, 0) + (φ[j].length - sat) * proj (0, 1, 0) := by
        rw [list_filter_map_sum_flatMap]
        have hstep : ∀ cj : Clause ℕ × ℕ,
            (((cj.1.flatMap fun lit => litWireSplit mv σ' cj.2 lit).filter
              fun x => x.1.1.2 == v.val).map fun x => proj x.2).sum =
            if cj.2 = j then
              (cj.1.map fun lit => if lit.1 ∈ mv then
                proj (if σ' lit.1 == lit.2 then (2, 0, 0) else (0, 1, 0))
                else 2 * proj (1, 0, 0)).sum
            else 0 := fun cj => by
          rw [list_filter_map_sum_flatMap]
          induction cj.1 with
          | nil => simp
          | cons lit rest ihr =>
            rw [List.map_cons, List.sum_cons, ihr]
            unfold litWireSplit
            by_cases hcj : cj.2 = j
            · rw [hcj]
              have heq : (1 + 3 * mv.length + j == v.val) = true := beq_iff_eq.2 (by omega)
              by_cases hmem : lit.1 ∈ mv
              · simp [heq, hmem]
              · simp [heq, hmem]; omega
            · have hne : (1 + 3 * mv.length + cj.2 == v.val) = false :=
                beq_eq_false_iff_ne.2 (by omega)
              split_ifs <;> simp [hne]
        simp_rw [hstep]
        rw [list_sum_map_ite_zipIdx φ j (fun c =>
          (c.map fun lit => if lit.1 ∈ mv then
            proj (if σ' lit.1 == lit.2 then (2, 0, 0) else (0, 1, 0))
            else 2 * proj (1, 0, 0)).sum) hj]
        have hclause_sum : ∀ (c : Clause ℕ), (∀ l ∈ c, l.1 ∉ mv → Literal.eval σ' l = true) →
            (c.map fun lit => if lit.1 ∈ mv then
              proj (if σ' lit.1 == lit.2 then (2, 0, 0) else (0, 1, 0))
              else 2 * proj (1, 0, 0)).sum =
            (c.filter fun l => Literal.eval σ' l).length * proj (2, 0, 0) +
              (c.length - (c.filter fun l => Literal.eval σ' l).length) * proj (0, 1, 0) := by
          intro c hpc
          induction c with
          | nil => simp
          | cons lit rest ihc =>
            rw [List.map_cons, List.sum_cons, List.filter_cons,
              ihc (fun l hl => hpc l (by simp [hl]))]
            have hle_r : (rest.filter fun l => Literal.eval σ' l).length ≤ rest.length :=
              List.length_filter_le _ _
            by_cases hm : lit.1 ∈ mv
            · cases hev : Literal.eval σ' lit
              · have hbeq : (σ' lit.1 == lit.2) = false := hev
                simp only [hm, ↓reduceIte, hbeq, Bool.false_eq_true, List.length_cons]
                rcases hproj with hp | hp | hp <;> simp [hp]; omega
              · have hbeq : (σ' lit.1 == lit.2) = true := hev
                simp only [hm, ↓reduceIte, hbeq, List.length_cons]
                rcases hproj with hp | hp | hp <;> simp [hp]; omega
            · have hev : Literal.eval σ' lit = true := hpc lit (by simp) hm
              simp only [hm, ↓reduceIte, hev, List.length_cons]
              rcases hproj with hp | hp | hp <;> simp [hp]; omega
        exact hclause_sum φ[j] (hpure_true φ[j] (List.getElem_mem hj))
      have hci : ((((φ.zipIdx).flatMap fun cj => clauseSplit r t cj.2 cj.1 σ').filter
          fun x => x.1.1.2 == v.val).map fun x => proj x.2).sum =
          (3 - φ[j].length) * proj (0, 1, 0) := by
        rw [list_filter_map_sum_flatMap]
        have hstep : ∀ cj : Clause ℕ × ℕ,
            (((clauseSplit r t cj.2 cj.1 σ').filter fun x => x.1.1.2 == v.val).map
              fun x => proj x.2).sum =
            if cj.2 = j then (3 - cj.1.length) * proj (0, 1, 0) else 0 := fun cj => by
          unfold clauseSplit
          rw [list_filter_map_sum_append, list_filter_map_sum_replicate]
          have htne : (t == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
          by_cases hcj : cj.2 = j
          · rw [hcj]
            have heq : (1 + 3 * r + j == v.val) = true := beq_iff_eq.2 hv_eq.symm
            simp [heq, htne]
          · have hne : (1 + 3 * r + cj.2 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
            simp [hcj, hne, htne]
        simp_rw [hstep]
        exact list_sum_map_ite_zipIdx φ j (fun c => (3 - c.length) * proj (0, 1, 0)) hj
      have hco : ((((φ.zipIdx).flatMap fun cj => clauseSplit r t cj.2 cj.1 σ').filter
          fun x => x.1.1.1 == v.val).map fun x => proj x.2).sum =
          proj (2 * (sat - 1), 3 - sat, 0) + 2 * proj (1, 0, 0) := by
        rw [list_filter_map_sum_flatMap]
        have hstep : ∀ cj : Clause ℕ × ℕ,
            (((clauseSplit r t cj.2 cj.1 σ').filter fun x => x.1.1.1 == v.val).map
              fun x => proj x.2).sum =
            if cj.2 = j then
              proj (2 * ((cj.1.filter fun l => Literal.eval σ' l).length - 1),
                3 - (cj.1.filter fun l => Literal.eval σ' l).length, 0) + 2 * proj (1, 0, 0)
            else 0 := fun cj => by
          unfold clauseSplit
          rw [list_filter_map_sum_append, list_filter_map_sum_replicate]
          have h0 : (0 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
          by_cases hcj : cj.2 = j
          · rw [hcj]
            have heq : (1 + 3 * r + j == v.val) = true := beq_iff_eq.2 hv_eq.symm
            simp [heq, h0]; omega
          · have hne : (1 + 3 * r + cj.2 == v.val) = false := beq_eq_false_iff_ne.2 (by omega)
            simp [hcj, hne, h0]
        simp_rw [hstep]
        exact list_sum_map_ite_zipIdx φ j (fun c =>
          proj (2 * ((c.filter fun l => Literal.eval σ' l).length - 1),
            3 - (c.filter fun l => Literal.eval σ' l).length, 0) + 2 * proj (1, 0, 0)) hj
      rw [hfi, hfo, hpi, hpo, hlo, hli, hci, hco]
      rcases hproj with hp | hp | hp <;> simp [hp] <;> omega
  refine ⟨f1, f2, f4, ⟨hcons_all Prod.fst (Or.inl rfl),
    hcons_all (fun q => q.2.1) (Or.inr (Or.inl rfl)),
    hcons_all (fun q => q.2.2) (Or.inr (Or.inr rfl)), fun a => ?_⟩, fun a ha => ?_⟩
  · have hget : (L[a.val]'(by omega)).1 = (threeSAT3CoreDAG φ).arcs[a.val] := by
      have := congrArg (fun l => l[a.val]?) hL
      simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : a.val < L.length),
        List.getElem?_eq_getElem a.2, Option.map_some, Option.some.injEq] at this
      exact this
    rw [FlowDAG.toStFlow_val, ← hget]
    exact (hL_pt _ (List.getElem_mem _)).1
  · have hget : (L[a.val]'(by omega)).1 = (threeSAT3CoreDAG φ).arcs[a.val] := by
      have := congrArg (fun l => l[a.val]?) hL
      simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : a.val < L.length),
        List.getElem?_eq_getElem a.2, Option.map_some, Option.some.injEq] at this
      exact this
    have hsrc : (threeSAT3CoreDAG φ).arcs[a.val].1.1 = 0 := by
      rw [StDAG.mem_outArcs, Fin.ext_iff, FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val] at ha
      exact ha
    exact (hL_pt _ (List.getElem_mem _)).2 (hget.symm ▸ hsrc)

private lemma threeSAT3Core_in_TF_uniq (φ : CNF ℕ) {i : ℕ} (hi : i < (mixedVars φ).length)
    {u : ℕ} (hu : u = 2 + 3 * i ∨ u = 3 + 3 * i)
    {e : Fin (threeSAT3CoreDAG φ).arcs.length}
    (heu : (threeSAT3CoreDAG φ).arcs[e.val] = ((1 + 3 * i, u), 4))
    (b : Fin (threeSAT3CoreDAG φ).arcs.length)
    (hbtgt : (threeSAT3CoreDAG φ).arcs[b.val].1.2 = u) :
    b = e ∨ ((threeSAT3CoreDAG φ).arcs[b.val].1.1 = 0 ∧
      (threeSAT3CoreDAG φ).arcs[b.val].2 = 2) := by
  set r := (mixedVars φ).length with hr
  set m := φ.length with hm
  set t := 1 + 3 * r + m with ht
  by_cases hbe : b = e
  · exact Or.inl hbe
  · right
    have hcnt1 :
        ((threeSAT3CoreDAG φ).arcs.filter fun a => a == ((1 + 3 * i, u), 4)).length = 1 := by
      have hfilt_nil : ∀ l : List ((ℕ × ℕ) × ℕ),
          (∀ a ∈ l, a ≠ ((1 + 3 * i, u), 4)) →
          (l.filter fun a => a == ((1 + 3 * i, u), 4)).length = 0 := fun l hl => by
        rw [List.filter_eq_nil_iff.2 fun a ha => by simp [hl a ha]]; rfl
      simp only [threeSAT3CoreDAG_arcs, List.filter_append, List.length_append, ← hr, ← hm, ← ht]
      have h2 : ((litWireArcs φ).filter fun a => a == ((1 + 3 * i, u), 4)).length = 0 :=
        hfilt_nil _ fun a ha => by
          simp only [litWireArcs_eq_flatMap, litWireBlock_eq_ite, List.mem_flatMap] at ha
          rcases ha with ⟨_, _, lit, _, ha⟩
          by_cases hmem : lit.1 ∈ mixedVars φ
          · simp only [hmem, decide_true, ↓reduceIte, List.mem_singleton] at ha; subst ha
            intro h; have := congrArg Prod.snd h; simp at this
          · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> (intro h; have := congrArg Prod.snd h; simp at this)
      have h3 : ((varPadArcs φ).filter fun a => a == ((1 + 3 * i, u), 4)).length = 0 :=
        hfilt_nil _ fun a ha => by
          simp only [varPadArcs_eq_flatMap, List.mem_flatMap, List.mem_append,
            List.mem_replicate] at ha
          rcases ha with ⟨_, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;>
            (intro h; have := congrArg Prod.snd h; simp at this)
      have h4 : ((clauseArcs φ).filter fun a => a == ((1 + 3 * i, u), 4)).length = 0 :=
        hfilt_nil _ fun a ha => by
          simp only [clauseArcs_eq_flatMap, clauseBlock_eq_append, List.mem_flatMap,
            List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with ⟨_, _, ⟨_, rfl⟩ | rfl | rfl | rfl⟩ <;>
            (intro h; have := congrArg (fun x => x.1.1) h; simp at this; omega)
      have h1 : ((varFixedArcs r t).filter fun a => a == ((1 + 3 * i, u), 4)).length = 1 := by
        have hlen_flat : ∀ (l : List ℕ),
            (((l.flatMap fun k => varFixedBlock k t).filter
              fun a => a == ((1 + 3 * i, u), 4)).length) =
            (l.map fun k => ((varFixedBlock k t).filter
              fun a => a == ((1 + 3 * i, u), 4)).length).sum := by
          intro l; induction l with | nil => simp | cons k rest ih =>
            simp [List.flatMap_cons, List.filter_append, ih]
        rw [varFixedArcs_eq_flatMap, hlen_flat]
        have hstep : ∀ k : ℕ, ((varFixedBlock k t).filter
            fun a => a == ((1 + 3 * i, u), 4)).length = if k = i then 1 else 0 := fun k => by
          rw [varFixedBlock_eq_list]
          by_cases hk : k = i
          · rw [hk]
            rcases hu with rfl | rfl <;>
              simp [beq_iff_eq]
          · have hne0 : 0 ≠ 1 + 3 * i := by omega
            have hne2 : 2 + 3 * k ≠ 1 + 3 * i := by omega
            have hne3 : 3 + 3 * k ≠ 1 + 3 * i := by omega
            rcases hu with rfl | rfl <;>
              simp [hk, beq_iff_eq, hne0, hne2, hne3]
        simp_rw [hstep]; exact list_sum_map_ite_range r i 1 hi
      omega
    have hb_ne_val : (threeSAT3CoreDAG φ).arcs[b.val] ≠ ((1 + 3 * i, u), 4) := by
      intro hbeq
      have hge2 : 2 ≤ ((threeSAT3CoreDAG φ).arcs.filter
          fun a => a == ((1 + 3 * i, u), 4)).length := by
        rw [← List.count_eq_length_filter, ← card_filter_getElem_eq]
        have hsub : ({b, e} : Finset (Fin (threeSAT3CoreDAG φ).arcs.length)) ⊆
            Finset.univ.filter fun a =>
              (threeSAT3CoreDAG φ).arcs[a.val] = ((1 + 3 * i, u), 4) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [hbeq, heu]
        calc 2 = ({b, e} : Finset _).card := (Finset.card_pair hbe).symm
          _ ≤ _ := Finset.card_le_card hsub
      omega
    have hu_le : u ≤ 3 + 3 * i := by rcases hu with rfl | rfl <;> omega
    set ab := (threeSAT3CoreDAG φ).arcs[b.val] with hab
    have hb_mem : ab ∈ (threeSAT3CoreDAG φ).arcs := List.getElem_mem b.2
    simp only [threeSAT3CoreDAG_arcs, varFixedArcs_eq_flatMap, litWireArcs_eq_flatMap,
      varPadArcs_eq_flatMap, clauseArcs_eq_flatMap,
      List.mem_append, List.mem_flatMap, List.mem_range] at hb_mem
    rcases hb_mem with ((⟨k, _, h⟩ | ⟨_, _, lit, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩
    · simp only [varFixedBlock_eq_list, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        rw [h] at hbtgt hb_ne_val ⊢
      all_goals
        dsimp at hbtgt ⊢
        try exact ⟨rfl, rfl⟩
        try (exfalso; rcases hu with rfl | rfl <;> omega)
      · exfalso; rcases hu with rfl | rfl
        · apply hb_ne_val; have hk : k = i := by omega
          subst hk; rfl
        · omega
      · exfalso; rcases hu with rfl | rfl
        · omega
        · apply hb_ne_val; have hk : k = i := by omega
          subst hk; rfl
    · simp only [litWireBlock_eq_ite] at h
      by_cases hmem : lit.1 ∈ mixedVars φ
      · simp only [hmem, decide_true, ↓reduceIte, List.mem_singleton] at h
        rw [h] at hbtgt; simp at hbtgt; exfalso; omega
      · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h <;> (rw [h] at hbtgt; simp at hbtgt; exfalso; omega)
    · simp only [List.mem_replicate] at h
      rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h] at hbtgt; simp at hbtgt; exfalso; omega)
    · simp only [clauseBlock_eq_append, List.mem_append, List.mem_replicate, List.mem_cons,
        List.not_mem_nil, or_false] at h
      rcases h with ⟨_, h⟩ | h | h | h <;> (rw [h] at hbtgt; simp at hbtgt; exfalso; omega)

private lemma threeSAT3Core_exists_arc_A_four (φ : CNF ℕ) {i : ℕ} (hi : i < (mixedVars φ).length) :
    ∃ a4 : Fin (threeSAT3CoreDAG φ).arcs.length,
      (threeSAT3CoreDAG φ).arcs[a4.val] = ((0, 1 + 3 * i), 4) := by
  set r := (mixedVars φ).length with hr
  set m := φ.length with hm
  set t := 1 + 3 * r + m with ht
  have hlen_n : ∀ n, ((List.range n).flatMap fun k => varFixedBlock k t).length = n * 13 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp [varFixedBlock_eq_list, Nat.succ_mul]
  have hlen_fix : 13 * i < (varFixedArcs r t).length := by
    rw [varFixedArcs_eq_flatMap, hlen_n]; omega
  have hidx_lt : 13 * i < (threeSAT3CoreDAG φ).arcs.length := by
    simp only [threeSAT3CoreDAG_arcs, List.length_append, ← hr, ← hm, ← ht]; omega
  refine ⟨⟨13 * i, hidx_lt⟩, ?_⟩
  have hget_fix : ∀ n (hn : i < n),
      ((List.range n).flatMap fun k => varFixedBlock k t)[13 * i]'(by
        rw [hlen_n]; omega) = ((0, 1 + 3 * i), 4) := by
    intro n
    induction n with
    | zero => intro hn; omega
    | succ n ih =>
      intro hn
      by_cases hlt : i < n
      · simp only [List.range_succ, List.flatMap_append]
        rw [List.getElem_append_left (by rw [hlen_n]; omega)]
        exact ih hlt
      · have heq : i = n := by omega
        subst heq
        simp only [List.range_succ, List.flatMap_append]
        rw [List.getElem_append_right (by rw [hlen_n]; omega)]
        simp [Nat.mul_comm, varFixedBlock_eq_list]
  simp only [threeSAT3CoreDAG_arcs, ← hr, ← hm, ← ht]
  rw [List.getElem_append_left (by simp only [List.length_append]; omega),
    List.getElem_append_left (by simp only [List.length_append]; omega),
    List.getElem_append_left hlen_fix]
  exact hget_fix r hi

private lemma threeSAT3Core_out_A_cases (φ : CNF ℕ) {i : ℕ} (hi : i < (mixedVars φ).length)
    (e : Fin (threeSAT3CoreDAG φ).arcs.length)
    (he_src : (threeSAT3CoreDAG φ).arcs[e.val].1.1 = 1 + 3 * i) :
    (threeSAT3CoreDAG φ).arcs[e.val] = ((1 + 3 * i, 2 + 3 * i), 4) ∨
      (threeSAT3CoreDAG φ).arcs[e.val] = ((1 + 3 * i, 3 + 3 * i), 4) := by
  set ae := (threeSAT3CoreDAG φ).arcs[e.val] with hae
  have he_mem : ae ∈ (threeSAT3CoreDAG φ).arcs := List.getElem_mem e.2
  simp only [threeSAT3CoreDAG_arcs, varFixedArcs_eq_flatMap, litWireArcs_eq_flatMap,
    varPadArcs_eq_flatMap, clauseArcs_eq_flatMap,
    List.mem_append, List.mem_flatMap, List.mem_range] at he_mem
  rcases he_mem with ((⟨k, _, h⟩ | ⟨_, _, lit, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩
  · simp only [varFixedBlock_eq_list, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at he_src ⊢
    all_goals (dsimp at he_src; try omega)
    · left; have : k = i := by omega
      subst this; rfl
    · right; have : k = i := by omega
      subst this; rfl
  · simp only [litWireBlock_eq_ite] at h
    by_cases hmem : lit.1 ∈ mixedVars φ
    · simp only [hmem, decide_true, ↓reduceIte, List.mem_singleton] at h; rw [h] at he_src
      cases hpol : lit.2 <;> simp [hpol] at he_src <;> omega
    · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> (rw [h] at he_src; simp at he_src; omega)
  · simp only [List.mem_replicate] at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h] at he_src; simp at he_src; omega)
  · simp only [clauseBlock_eq_append, List.mem_append, List.mem_replicate, List.mem_cons,
      List.not_mem_nil, or_false] at h
    rcases h with ⟨_, h⟩ | h | h | h <;> (rw [h] at he_src; simp at he_src; omega)

private lemma threeSAT3Core_branch_zero {φ : CNF ℕ}
    (hval : (threeSAT3CoreDAG φ).IsValid)
    {f1 f2 f4 : Fin (threeSAT3CoreDAG φ).arcs.length → ℕ}
    (hsplit : IsFlowSplit124 ((threeSAT3CoreDAG φ).toStDAG hval)
      ((threeSAT3CoreDAG φ).toStFlow hval) f1 f2 f4)
    (hone : ∀ a ∈ ((threeSAT3CoreDAG φ).toStDAG hval).outArcs
      ((threeSAT3CoreDAG φ).toStDAG hval).s,
      f1 a + f2 a + f4 a = 1)
    {i u : ℕ} (hi : i < (mixedVars φ).length) (hu : u = 2 + 3 * i ∨ u = 3 + 3 * i)
    {e : Fin (threeSAT3CoreDAG φ).arcs.length} (he_pos : f4 e ≠ 0)
    (heu : (threeSAT3CoreDAG φ).arcs[e.val] = ((1 + 3 * i, u), 4)) :
    ∀ a : Fin (threeSAT3CoreDAG φ).arcs.length,
      (threeSAT3CoreDAG φ).arcs[a.val].1.1 = u → f1 a = 0 := by
  let G := (threeSAT3CoreDAG φ).toStDAG hval
  rcases hsplit with ⟨hc1, _, _, hsum⟩
  have hnum : (threeSAT3CoreDAG φ).numVerts = 1 + 3 * (mixedVars φ).length + φ.length + 1 := rfl
  have hs0 : (threeSAT3CoreDAG φ).source = 0 := rfl
  have ht0 : (threeSAT3CoreDAG φ).sink = 1 + 3 * (mixedVars φ).length + φ.length := rfl
  have hu_lt : u < (threeSAT3CoreDAG φ).numVerts := by rcases hu with rfl | rfl <;> omega
  let vB : Fin (threeSAT3CoreDAG φ).numVerts := ⟨u, hu_lt⟩
  have hvBs : vB ≠ G.s := fun h => by
    have := congrArg Fin.val h; rw [FlowDAG.toStDAG_s_val, hs0] at this
    dsimp [vB] at this; rcases hu with rfl | rfl <;> omega
  have hvBt : vB ≠ G.t := fun h => by
    have := congrArg Fin.val h; rw [FlowDAG.toStDAG_t_val, ht0] at this
    dsimp [vB] at this; rcases hu with rfl | rfl <;> omega
  have hf1_e : f1 e = 0 := by
    have hs := hsum e; rw [FlowDAG.toStFlow_val, heu] at hs; omega
  have hin_zero : ∑ b ∈ G.inArcs vB, f1 b = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbtgt : (threeSAT3CoreDAG φ).arcs[b.val].1.2 = u := by
      rw [StDAG.mem_inArcs, Fin.ext_iff, FlowDAG.toStDAG_tgt_val] at hb; exact hb
    rcases threeSAT3Core_in_TF_uniq φ hi hu heu b hbtgt with rfl | ⟨hb0, hb2⟩
    · exact hf1_e
    · have hb_out : b ∈ G.outArcs G.s := by
        rw [StDAG.mem_outArcs, Fin.ext_iff, FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val]
        exact hb0
      have h1 := hone b hb_out
      have h2 := hsum b; rw [FlowDAG.toStFlow_val, hb2] at h2
      omega
  rw [hc1 vB hvBs hvBt] at hin_zero
  intro a hasrc
  have ha_out : a ∈ G.outArcs vB := by
    rw [StDAG.mem_outArcs, Fin.ext_iff, FlowDAG.toStDAG_src_val]; exact hasrc
  exact (Finset.sum_eq_zero_iff.1 hin_zero) a ha_out

private lemma threeSAT3Core_var_zero {φ : CNF ℕ}
    (hval : (threeSAT3CoreDAG φ).IsValid)
    {f1 f2 f4 : Fin (threeSAT3CoreDAG φ).arcs.length → ℕ}
    (hsplit : IsFlowSplit124 ((threeSAT3CoreDAG φ).toStDAG hval)
      ((threeSAT3CoreDAG φ).toStFlow hval) f1 f2 f4)
    (hone : ∀ a ∈ ((threeSAT3CoreDAG φ).toStDAG hval).outArcs
      ((threeSAT3CoreDAG φ).toStDAG hval).s,
      f1 a + f2 a + f4 a = 1)
    {i : ℕ} (hi : i < (mixedVars φ).length) :
    (∀ a : Fin (threeSAT3CoreDAG φ).arcs.length,
      (threeSAT3CoreDAG φ).arcs[a.val].1.1 = 2 + 3 * i → f1 a = 0) ∨
    (∀ a : Fin (threeSAT3CoreDAG φ).arcs.length,
      (threeSAT3CoreDAG φ).arcs[a.val].1.1 = 3 + 3 * i → f1 a = 0) := by
  let G := (threeSAT3CoreDAG φ).toStDAG hval
  have hnum : (threeSAT3CoreDAG φ).numVerts = 1 + 3 * (mixedVars φ).length + φ.length + 1 := rfl
  have hs0 : (threeSAT3CoreDAG φ).source = 0 := rfl
  have ht0 : (threeSAT3CoreDAG φ).sink = 1 + 3 * (mixedVars φ).length + φ.length := rfl
  let vA : Fin (threeSAT3CoreDAG φ).numVerts := ⟨1 + 3 * i, by omega⟩
  have hvAs : vA ≠ G.s := fun h => by
    have := congrArg Fin.val h; rw [FlowDAG.toStDAG_s_val, hs0] at this; dsimp [vA] at this; omega
  have hvAt : vA ≠ G.t := fun h => by
    have := congrArg Fin.val h; rw [FlowDAG.toStDAG_t_val, ht0] at this; dsimp [vA] at this; omega
  have h4_in_pos : 0 < ∑ a ∈ G.inArcs vA, f4 a := by
    obtain ⟨a4, ha4_get⟩ := threeSAT3Core_exists_arc_A_four φ hi
    have ha4_in : a4 ∈ G.inArcs vA := by
      rw [StDAG.mem_inArcs, Fin.ext_iff, FlowDAG.toStDAG_tgt_val, ha4_get]
    have ha4_out : a4 ∈ G.outArcs G.s := by
      rw [StDAG.mem_outArcs, Fin.ext_iff, FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val,
        ha4_get, hs0]
    have h1 := hone a4 ha4_out
    have h2 := hsplit.2.2.2 a4; rw [FlowDAG.toStFlow_val, ha4_get] at h2
    have hle := Finset.single_le_sum (f := f4) (fun _ _ => Nat.zero_le _) ha4_in
    omega
  rw [hsplit.2.2.1 vA hvAs hvAt] at h4_in_pos
  obtain ⟨e, he_out, he_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero h4_in_pos.ne'
  have he_src : (threeSAT3CoreDAG φ).arcs[e.val].1.1 = 1 + 3 * i := by
    rw [StDAG.mem_outArcs, Fin.ext_iff, FlowDAG.toStDAG_src_val] at he_out; exact he_out
  rcases threeSAT3Core_out_A_cases φ hi e he_src with heT | heF
  · exact Or.inl (threeSAT3Core_branch_zero hval hsplit hone hi (Or.inl rfl) he_pos heT)
  · exact Or.inr (threeSAT3Core_branch_zero hval hsplit hone hi (Or.inr rfl) he_pos heF)

private theorem threeSAT3Core_split_to_satisfiable {φ : CNF ℕ}
    (hsyn : ThreeSATThree.syntaxCheck φ = true) (hne : φ ≠ []) (hnoE : ∀ c ∈ φ, c ≠ []) :
    let hval := threeSAT3CoreDAG_isValid hsyn hne hnoE
    let G := (threeSAT3CoreDAG φ).toStDAG hval
    let f := (threeSAT3CoreDAG φ).toStFlow hval
    (∃ f1 f2 f4 : Fin (threeSAT3CoreDAG φ).arcs.length → ℕ,
        IsFlowSplit124 G f f1 f2 f4 ∧ ∀ a ∈ G.outArcs G.s, f1 a + f2 a + f4 a = 1) →
      φ.Satisfiable := by
  intro hval G f
  set mv := mixedVars φ with hmv
  set r := (mixedVars φ).length with hr
  set m := φ.length with hm
  set t := 1 + 3 * r + m with ht
  have hmv_len : mv.length = r := by rw [hmv, hr]
  -- Backward: a `{1, 2, 4}`-flow splitting with `f1 + f2 + f4 = 1` on `outArcs s` yields `σ`
  rintro ⟨f1, f2, f4, hsplit, hone⟩
  have ⟨hc1, _, _, hsum⟩ := hsplit
  have hsrc_f1_zero : ∀ a : Fin (threeSAT3CoreDAG φ).arcs.length,
      (threeSAT3CoreDAG φ).arcs[a.val].1.1 = 0 →
      (threeSAT3CoreDAG φ).arcs[a.val].2 ≠ 1 → f1 a = 0 := fun a hsrc hne1 => by
    have ha_out : a ∈ G.outArcs G.s := by
      rw [StDAG.mem_outArcs, Fin.ext_iff, FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val]
      exact hsrc
    have h1 := hone a ha_out
    have h2 := hsum a; rw [FlowDAG.toStFlow_val] at h2
    omega
  have hvar_zero : ∀ i (hi : i < r),
      (∀ a : Fin (threeSAT3CoreDAG φ).arcs.length,
        (threeSAT3CoreDAG φ).arcs[a.val].1.1 = 2 + 3 * i → f1 a = 0) ∨
      (∀ a : Fin (threeSAT3CoreDAG φ).arcs.length,
        (threeSAT3CoreDAG φ).arcs[a.val].1.1 = 3 + 3 * i → f1 a = 0) :=
    fun _ hi => threeSAT3Core_var_zero hval hsplit hone hi
  -- Define the satisfying assignment `σ`!
  let σ : ℕ → Bool := fun v =>
    if hm : v ∈ mv then
      !decide (∀ a : Fin (threeSAT3CoreDAG φ).arcs.length,
        (threeSAT3CoreDAG φ).arcs[a.val].1.1 = 2 + 3 * mv.idxOf v → f1 a = 0)
    else decide (0 < litCount φ v true)
  refine ⟨σ, (CNF.eval_eq_true_iff σ φ).2 fun c hc => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
  let vC : Fin (threeSAT3CoreDAG φ).numVerts :=
    ⟨1 + 3 * r + j, by rw [threeSAT3CoreDAG_numVerts]; omega⟩
  have hvCs : vC ≠ G.s := fun h => by
    have := congrArg Fin.val h; rw [FlowDAG.toStDAG_s_val, threeSAT3CoreDAG_source] at this
    dsimp [vC] at this; omega
  have hvCt : vC ≠ G.t := fun h => by
    have := congrArg Fin.val h; rw [FlowDAG.toStDAG_t_val, threeSAT3CoreDAG_sink] at this
    dsimp [vC] at this; omega
  -- `C_j` has an out-arc `((C_j, t), 1)` which forces `f1 = 1` on it, hence `∑_{in C_j} f1 > 0`
  have hf1_out_pos : 0 < ∑ a ∈ G.outArcs vC, f1 a := by
    have hmem1 : ((1 + 3 * r + j, t), 1) ∈ (threeSAT3CoreDAG φ).arcs := by
      have hcj_mem : (φ[j], j) ∈ φ.zipIdx := by
        rw [List.mem_iff_getElem]; exact ⟨j, by simp; omega, by simp⟩
      simp only [threeSAT3CoreDAG_arcs, clauseArcs_eq_flatMap, clauseBlock_eq_append,
        List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨(φ[j], j), hcj_mem, by simp [hr, hm, ht]⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hmem1
    let a1 : Fin (threeSAT3CoreDAG φ).arcs.length := ⟨idx, hidx⟩
    have ha1_out : a1 ∈ G.outArcs vC := by
      rw [StDAG.mem_outArcs, Fin.ext_iff, FlowDAG.toStDAG_src_val]
      exact congrArg (fun x => x.1.1) hget
    have hf1_a1 : f1 a1 = 1 := by
      have hs := hsum a1
      rw [FlowDAG.toStFlow_val] at hs
      have hval1 : (threeSAT3CoreDAG φ).arcs[a1.val].2 = 1 := by
        change (threeSAT3CoreDAG φ).arcs[idx].2 = 1
        rw [hget]
      omega
    have hle := Finset.single_le_sum (f := f1) (fun _ _ => Nat.zero_le _) ha1_out
    omega
  rw [← hc1 vC hvCs hvCt] at hf1_out_pos
  obtain ⟨a, ha_in, ha_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf1_out_pos.ne'
  have ha_tgt : (threeSAT3CoreDAG φ).arcs[a.val].1.2 = 1 + 3 * r + j := by
    rw [StDAG.mem_inArcs, Fin.ext_iff, FlowDAG.toStDAG_tgt_val] at ha_in; exact ha_in
  set aa := (threeSAT3CoreDAG φ).arcs[a.val] with haa
  have ha_mem : aa ∈ (threeSAT3CoreDAG φ).arcs := List.getElem_mem a.2
  -- Identify which arc `a` enters `C_j` with `f1 a ≠ 0`!
  simp only [threeSAT3CoreDAG_arcs, varFixedArcs_eq_flatMap, litWireArcs_eq_flatMap,
    varPadArcs_eq_flatMap, clauseArcs_eq_flatMap,
    List.mem_append, List.mem_flatMap, List.mem_range] at ha_mem
  rcases ha_mem with ((⟨k, hk, h⟩ | ⟨⟨c', j'⟩, hcj', lit, hlit, h⟩) | ⟨_, _, h⟩) |
    ⟨⟨c', j'⟩, _, h⟩
  · simp only [varFixedBlock_eq_list, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      (rw [h] at ha_tgt; simp at ha_tgt; omega)
  · -- `a` is a literal wire arc for `lit ∈ φ[j']`; target `1+3r+j' = 1+3r+j` ⇒ `j' = j`!
    have hc'_eq : c' = φ[j']'(by
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hcj'
        simp only [List.length_zipIdx] at hidx
        simp only [List.getElem_zipIdx, Nat.zero_add] at hget
        have := congrArg Prod.snd hget; dsimp at this; omega) := by
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hcj'
      simp only [List.length_zipIdx] at hidx
      simp only [List.getElem_zipIdx, Nat.zero_add] at hget
      have h1 := congrArg Prod.fst hget; have h2 := congrArg Prod.snd hget
      dsimp at h1 h2; subst h2; exact h1.symm
    simp only [litWireBlock_eq_ite] at h
    by_cases hmem : lit.1 ∈ mixedVars φ
    · simp only [hmem, decide_true, ↓reduceIte, List.mem_singleton] at h
      have hj'_eq : j' = j := by rw [h] at ha_tgt; simp at ha_tgt; omega
      subst j'
      rw [hc'_eq] at hlit
      refine (Clause.eval_eq_true_iff σ φ[j]).2 ⟨lit, hlit, ?_⟩
      have hmem' : lit.1 ∈ mv := hmv.symm ▸ hmem
      have hidx_lt : mv.idxOf lit.1 < r := hmv_len ▸ List.idxOf_lt_length_of_mem hmem'
      simp only [σ, hmem', ↓reduceDIte]
      cases hpol : lit.2
      · -- Negative literal: `a` leaves `3 + 3 * idx` with `f1 a ≠ 0`, so `2 + 3 * idx` has `f1 = 0`
        have hasrc : (threeSAT3CoreDAG φ).arcs[a.val].1.1 = 3 + 3 * mv.idxOf lit.1 := by
          rw [← haa, h]; simp [hpol, hmv]
        have hT0 : ∀ b : Fin (threeSAT3CoreDAG φ).arcs.length,
            (threeSAT3CoreDAG φ).arcs[b.val].1.1 = 2 + 3 * mv.idxOf lit.1 → f1 b = 0 :=
          (hvar_zero (mv.idxOf lit.1) hidx_lt).resolve_right fun hF0 => ha_pos (hF0 a hasrc)
        simp only [Bool.not_eq_false', decide_eq_true_eq]
        exact hT0
      · -- Positive literal: `a` leaves `2 + 3 * idx` with `f1 a ≠ 0`, so `¬ ∀ b, ...`!
        have hasrc : (threeSAT3CoreDAG φ).arcs[a.val].1.1 = 2 + 3 * mv.idxOf lit.1 := by
          rw [← haa, h]; simp [hpol, hmv]
        have hnotT0 : ¬ ∀ b : Fin (threeSAT3CoreDAG φ).arcs.length,
            (threeSAT3CoreDAG φ).arcs[b.val].1.1 = 2 + 3 * mv.idxOf lit.1 → f1 b = 0 :=
          fun hT0 => ha_pos (hT0 a hasrc)
        simp [hnotT0]
    · -- Pure literal!
      simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons, List.not_mem_nil, or_false] at h
      have hj'_eq : j' = j := by rcases h with h | h <;> (rw [h] at ha_tgt; simp at ha_tgt; omega)
      subst j'
      rw [hc'_eq] at hlit
      refine (Clause.eval_eq_true_iff σ φ[j]).2 ⟨lit, hlit, ?_⟩
      have hmem' : lit.1 ∉ mv := fun hm => hmem (hmv ▸ hm)
      simp only [σ, hmem', ↓reduceDIte]
      rcases lit with ⟨u, b⟩
      cases b
      · simp only [decide_eq_false_iff_not, not_lt, Nat.le_zero]
        by_contra hpos
        exact hmem' ((mem_mixedVars_iff φ u).2
          ⟨Nat.pos_of_ne_zero hpos,
            (litCount_pos_iff φ u false).2 ⟨φ[j], List.getElem_mem hj, hlit⟩⟩)
      · exact decide_eq_true ((litCount_pos_iff φ u true).2 ⟨φ[j], List.getElem_mem hj, hlit⟩)
  · simp only [List.mem_replicate] at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h] at ha_tgt; simp at ha_tgt; omega)
  · -- Padding arc `((0, C_j), 2)` has `f1 = 0`!
    simp only [clauseBlock_eq_append, List.mem_append, List.mem_replicate, List.mem_cons,
      List.not_mem_nil, or_false] at h
    rcases h with ⟨_, h⟩ | h | h | h
    · exact absurd (hsrc_f1_zero a (by rw [← haa, h]) (by rw [← haa, h]; simp)) ha_pos
    · rw [h] at ha_tgt; simp at ha_tgt; omega
    · rw [h] at ha_tgt; simp at ha_tgt; omega
    · rw [h] at ha_tgt; simp at ha_tgt; omega

/-- **Core semantic equivalence of the `ThreeSATThree` gadget**: a nonempty, empty-clause-free
`3SAT-3` formula `φ` is satisfiable iff `threeSAT3CoreDAG φ` admits a `{1, 2, 4}`-flow splitting
with `f₁(a) + f₂(a) + f₄(a) = 1` on every source-leaving arc. -/
private theorem threeSAT3Core_satisfiable_iff_split {φ : CNF ℕ}
    (hsyn : ThreeSATThree.syntaxCheck φ = true) (hne : φ ≠ []) (hnoE : ∀ c ∈ φ, c ≠ []) :
    let hval := threeSAT3CoreDAG_isValid hsyn hne hnoE
    let G := (threeSAT3CoreDAG φ).toStDAG hval
    let f := (threeSAT3CoreDAG φ).toStFlow hval
    φ.Satisfiable ↔
      ∃ f1 f2 f4 : Fin (threeSAT3CoreDAG φ).arcs.length → ℕ,
        IsFlowSplit124 G f f1 f2 f4 ∧ ∀ a ∈ G.outArcs G.s, f1 a + f2 a + f4 a = 1 :=
  ⟨threeSAT3Core_satisfiable_to_split hsyn hne hnoE,
    threeSAT3Core_split_to_satisfiable hsyn hne hnoE⟩

/-! ### Simultaneous NP-completeness theorems (including **Lemma 8**) -/

private lemma trivialYes_valid : (FlowDAG.mk 2 0 1 [((0, 1), 1)]).IsValid := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha; simp only [List.mem_singleton] at ha; subst ha; decide
  · intro a ha; simp only [List.mem_singleton] at ha; subst ha; decide
  · intro v hv
    have hlt : ∀ u w, Relation.TransGen (FlowDAG.mk 2 0 1 [((0, 1), 1)]).Adj u w → u < w := by
      intro u w htr
      induction htr with
      | single h =>
        obtain ⟨a, ha, rfl, rfl⟩ := h
        simp only [List.mem_singleton] at ha; subst ha; dsimp; omega
      | tail _ h ih =>
        obtain ⟨a, ha, rfl, rfl⟩ := h
        simp only [List.mem_singleton] at ha; subst ha; dsimp at *; omega
    exact Nat.lt_irrefl v (hlt v v hv)
  · intro v hv; simp at hv; interval_cases v <;> simp
  · intro v hv; simp at hv; interval_cases v <;> simp
  · intro v hv h0 h1; simp at hv h0 h1; omega

private lemma threeSAT3_reduction_iff (φ : CNF ℕ) :
    (threeSAT3ToKFD φ ∈ KFD ↔ φ ∈ ThreeSATThree) ∧
    (threeSAT3ToKFD φ ∈ UKFD {1, 2, 4} ↔ φ ∈ ThreeSATThree) ∧
    (threeSAT3ToUKFR φ ∈ UKFR {1, 2, 4} ↔ φ ∈ ThreeSATThree) := by
  by_cases hgood : (ThreeSATThree.syntaxCheck φ && !(φ.any fun c => c.isEmpty)) = true
  · have hgood' := hgood
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.isEmpty_iff] at hgood'
    rcases hgood' with ⟨hsyn, hnoE⟩
    obtain ⟨hwidth, hocc⟩ := (ThreeSATThree.syntaxCheck_iff φ).1 hsyn
    by_cases hemp : φ.isEmpty = true
    · have hnil : φ = [] := List.isEmpty_iff.1 hemp
      subst hnil
      have hsat : ([] : CNF ℕ) ∈ ThreeSATThree :=
        ⟨by simp, by simp [CNF.vars], ⟨fun _ => false, by simp [CNF.eval]⟩⟩
      have hval := trivialYes_valid
      have hd_eq : threeSAT3FlowDAG [] = FlowDAG.mk 2 0 1 [((0, 1), 1)] :=
        threeSAT3FlowDAG_of_empty hsyn
      have hdecomp : HasPrescribedWeightFlowDecomp (FlowDAG.mk 2 0 1 [((0, 1), 1)] |>.toStDAG hval)
          (FlowDAG.mk 2 0 1 [((0, 1), 1)] |>.toStFlow hval) 1 (fun _ => 1) := by
        refine ⟨fun _ => ⟨[⟨0, by decide⟩], by simp,
            by apply Fin.ext; simp [FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val],
            by apply Fin.ext; simp [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_t_val], by simp⟩,
          fun _ => Nat.one_pos, fun a => by fin_cases a; simp [FlowDAG.toStFlow_val]⟩
      refine ⟨⟨fun _ => hsat, fun _ => ?_⟩, ⟨fun _ => hsat, fun _ => ?_⟩,
        ⟨fun _ => hsat, fun _ => ?_⟩⟩
      · rw [mem_KFD_iff, threeSAT3ToKFD_dag, threeSAT3ToKFD_k, hd_eq]
        exact ⟨hval, by decide, 1, le_rfl, _, _, hdecomp.choose_spec⟩
      · rw [mem_UKFD_iff, threeSAT3ToKFD_dag, threeSAT3ToKFD_k, hd_eq]
        exact ⟨hval, by decide, _, _, hdecomp.choose_spec, fun _ => by simp⟩
      · have hu : threeSAT3ToUKFR [] =
            ⟨FlowDAG.mk 2 0 1 [((0, 1), 1)], [1]⟩ := by
          have h1 := threeSAT3ToUKFR_dag []
          have h2 := threeSAT3ToUKFR_weights []
          cases h : threeSAT3ToUKFR [] with
          | mk d w =>
            rw [h] at h1 h2
            dsimp only at h1 h2
            simp [h1, h2, hd_eq]
        rw [hu, mem_UKFR_iff]
        refine ⟨hval, by decide, by simp,
          fun _ => ⟨[⟨0, by decide⟩], by simp,
            by apply Fin.ext; simp [FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val],
            by apply Fin.ext; simp [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_t_val], by simp⟩,
          fun j => by fin_cases j; decide, fun a => by fin_cases a; simp [FlowDAG.toStFlow_val]⟩
    · have hne : φ ≠ [] := fun h => hemp (List.isEmpty_iff.2 h)
      have hd_eq : threeSAT3FlowDAG φ = threeSAT3CoreDAG φ :=
        threeSAT3FlowDAG_of_nonempty hgood (Bool.eq_false_iff.2 hemp)
      have hval := threeSAT3CoreDAG_isValid hsyn hne hnoE
      have h124 : ∀ a ∈ (threeSAT3CoreDAG φ).arcs, a.1.1 = (threeSAT3CoreDAG φ).source →
          a.2 ∈ ({1, 2, 4} : Set ℕ) := by
        intro a ha _
        simp only [threeSAT3CoreDAG_arcs, varFixedArcs_eq_flatMap, litWireArcs_eq_flatMap,
          varPadArcs_eq_flatMap, clauseArcs_eq_flatMap,
          List.mem_append, List.mem_flatMap, List.mem_range] at ha
        rcases ha with ((⟨_, _, ha⟩ | ⟨_, _, lit, _, ha⟩) | ⟨_, _, ha⟩) | ⟨_, _, ha⟩
        · simp only [varFixedBlock_eq_list, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl <;> simp
        · simp only [litWireBlock_eq_ite] at ha
          by_cases hmem : lit.1 ∈ mixedVars φ
          · simp only [hmem, decide_true, ↓reduceIte, List.mem_singleton] at ha; subst ha; simp
          · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> simp
        · simp only [List.mem_replicate] at ha
          rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
        · simp only [clauseBlock_eq_append, List.mem_append, List.mem_replicate, List.mem_cons,
            List.not_mem_nil, or_false] at ha
          rcases ha with ⟨_, rfl⟩ | rfl | rfl | rfl <;> simp
      have hws_pos : 0 < (((threeSAT3CoreDAG φ).arcs.filter
          fun a => a.1.1 == (threeSAT3CoreDAG φ).source).map Prod.snd).length := by
        have hne_out := ((threeSAT3CoreDAG φ).toStDAG hval).outArcs_nonempty_of_ne_t
          ((threeSAT3CoreDAG φ).toStDAG hval).s_ne_t
        obtain ⟨a0, ha0⟩ := hne_out
        have hsrc : (threeSAT3CoreDAG φ).arcs[a0.val].1.1 = (threeSAT3CoreDAG φ).source := by
          simpa [StDAG.mem_outArcs, Fin.ext_iff, FlowDAG.toStDAG_src_val,
            FlowDAG.toStDAG_s_val] using ha0
        rw [List.length_map]
        exact List.length_pos_of_mem (List.mem_filter.2 ⟨List.getElem_mem a0.2, beq_iff_eq.2 hsrc⟩)
      have htfae := hasFlowDecompLe_card_outArcs_s_tfae hval h124
      have hcore := threeSAT3Core_satisfiable_iff_split hsyn hne hnoE
      dsimp only at hcore
      have hmem3 : φ ∈ ThreeSATThree ↔ φ.Satisfiable :=
        ⟨fun h => h.2.2, fun h => ⟨hwidth, hocc, h⟩⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [mem_KFD_iff, threeSAT3ToKFD_dag, threeSAT3ToKFD_k, hd_eq]
        rw [hmem3, hcore, ← htfae.1]
        exact ⟨fun ⟨_, _, h⟩ => by simpa [List.length_map] using h,
          fun h => ⟨hval, by simpa [List.length_map] using hws_pos,
            by simpa [List.length_map] using h⟩⟩
      · rw [mem_UKFD_iff, threeSAT3ToKFD_dag, threeSAT3ToKFD_k, hd_eq]
        rw [hmem3, hcore, ← htfae.2.1]
        exact ⟨fun ⟨_, _, h⟩ => by simpa [List.length_map] using h,
          fun h => ⟨hval, by simpa [List.length_map] using hws_pos,
            by simpa [List.length_map] using h⟩⟩
      · have hu : threeSAT3ToUKFR φ =
            ⟨threeSAT3CoreDAG φ, (((threeSAT3CoreDAG φ).arcs.filter fun a =>
              a.1.1 == (threeSAT3CoreDAG φ).source).map Prod.snd)⟩ := by
          have h1 := threeSAT3ToUKFR_dag φ
          have h2 := threeSAT3ToUKFR_weights φ
          cases h : threeSAT3ToUKFR φ with
          | mk d w =>
            rw [h] at h1 h2
            dsimp only at h1 h2
            simp [h1, h2, hd_eq]
        rw [hu, mem_UKFR_iff]
        rw [hmem3, hcore, ← htfae.2.2]
        refine ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨hval, hws_pos, fun w hw => ?_, h⟩⟩
        simp only [List.mem_map, List.mem_filter, beq_iff_eq] at hw
        obtain ⟨a, ⟨ha, hsrc⟩, rfl⟩ := hw; exact h124 a ha hsrc
  · have hnot : φ ∉ ThreeSATThree := by
      intro hmem
      apply hgood
      simp only [Bool.and_eq_true, ThreeSATThree.syntaxCheck_iff, Bool.not_eq_true',
        List.any_eq_false, List.isEmpty_iff]
      refine ⟨⟨hmem.1, hmem.2.1⟩, fun c hc hemp => ?_⟩
      obtain ⟨σ, hσ⟩ := hmem.2.2
      have := (CNF.eval_eq_true_iff σ φ).1 hσ c hc
      simp [hemp, Clause.eval] at this
    have hd_eq : threeSAT3FlowDAG φ = FlowDAG.mk 0 0 0 [] :=
      threeSAT3FlowDAG_of_invalid hgood
    have hnot_val : ¬ (FlowDAG.mk 0 0 0 []).IsValid := fun h => by
      have := h.source_lt; dsimp at this; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_KFD_iff, threeSAT3ToKFD_dag, threeSAT3ToKFD_k, hd_eq]
      exact ⟨fun ⟨h, _⟩ => absurd h hnot_val, fun h => absurd h hnot⟩
    · rw [mem_UKFD_iff, threeSAT3ToKFD_dag, threeSAT3ToKFD_k, hd_eq]
      exact ⟨fun ⟨h, _⟩ => absurd h hnot_val, fun h => absurd h hnot⟩
    · have hu : threeSAT3ToUKFR φ = ⟨FlowDAG.mk 0 0 0 [], []⟩ := by
        have h1 := threeSAT3ToUKFR_dag φ
        have h2 := threeSAT3ToUKFR_weights φ
        cases h : threeSAT3ToUKFR φ with
        | mk d w =>
          rw [h] at h1 h2
          dsimp only at h1 h2
          simp [h1, h2, hd_eq]
      rw [hu, mem_UKFR_iff]
      exact ⟨fun ⟨h, _⟩ => absurd h hnot_val, fun h => absurd h hnot⟩

theorem polyTimeReducible_ThreeSATThree_KFD :
    PolyTimeReducible encCNF encKFD ThreeSATThree KFD :=
  ⟨threeSAT3ToKFD, computableInPolyTime_threeSAT3ToKFD,
    fun φ => (threeSAT3_reduction_iff φ).1.symm⟩

theorem polyTimeReducible_ThreeSATThree_UKFD_124 :
    PolyTimeReducible encCNF encKFD ThreeSATThree (UKFD {1, 2, 4}) :=
  ⟨threeSAT3ToKFD, computableInPolyTime_threeSAT3ToKFD,
    fun φ => (threeSAT3_reduction_iff φ).2.1.symm⟩

theorem polyTimeReducible_ThreeSATThree_UKFD_124_unary :
    PolyTimeReducible encCNF encKFDUnary ThreeSATThree (UKFD {1, 2, 4}) :=
  ⟨threeSAT3ToKFD, computableInPolyTime_threeSAT3ToKFD_unary,
    fun φ => (threeSAT3_reduction_iff φ).2.1.symm⟩

theorem polyTimeReducible_ThreeSATThree_UKFR_124 :
    PolyTimeReducible encCNF encUKFR ThreeSATThree (UKFR {1, 2, 4}) :=
  ⟨threeSAT3ToUKFR, computableInPolyTime_threeSAT3ToUKFR,
    fun φ => (threeSAT3_reduction_iff φ).2.2.symm⟩

/-- `$k$-Flow Decomposition` (`KFD`) is NP-complete. -/
theorem KFD_npComplete : NPComplete encKFD KFD :=
  ⟨KFD_mem_NP, ThreeSATThree_npHard.trans polyTimeReducible_ThreeSATThree_KFD⟩

/-- `{1, 2, 4}`-`$k$-Flow Decomposition` (`UKFD {1, 2, 4}`) is NP-complete (binary `k`). -/
theorem UKFD_124_npComplete : NPComplete encKFD (UKFD {1, 2, 4}) :=
  ⟨UKFD_124_mem_NP, ThreeSATThree_npHard.trans polyTimeReducible_ThreeSATThree_UKFD_124⟩

/-- `{1, 2, 4}`-`$k$-Flow Decomposition` (`UKFD {1, 2, 4}`) is NP-complete (unary `k`). -/
theorem UKFD_124_npComplete_unary : NPComplete encKFDUnary (UKFD {1, 2, 4}) :=
  ⟨UKFD_124_mem_NP_unary, ThreeSATThree_npHard.trans polyTimeReducible_ThreeSATThree_UKFD_124_unary⟩

/-- **Lemma 8 (`main.tex:928-938`)**: `{1, 2, 4}`-`$k$-Flow Routing` (`UKFR {1, 2, 4}`) is
NP-complete (in fact under polynomial-time many-one reductions). -/
theorem UKFR_124_npComplete : NPComplete encUKFR (UKFR {1, 2, 4}) :=
  ⟨UKFR_124_mem_NP, ThreeSATThree_npHard.trans polyTimeReducible_ThreeSATThree_UKFR_124⟩

end Papers.arxiv_1706_07851
