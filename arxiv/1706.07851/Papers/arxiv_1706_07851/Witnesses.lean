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

public import Papers.arxiv_1706_07851.DPAlgorithm
public import Papers.arxiv_1706_07851.FlowChain
public import Papers.arxiv_1706_07851.FPTExecILP
public import Papers.arxiv_1706_07851.Instances
public import Papers.arxiv_1706_07851.NoPolyKernel
public import Papers.arxiv_1706_07851.Preprocessing
public import Papers.arxiv_1706_07851.RoutingBounds
public import Papers.arxiv_1706_07851.WeightAssignment
public import Papers.arxiv_1706_07851.X3HS

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Witnesses (`arXiv:1706.07851`)

This module provides unconditional, concrete, non-degenerate intended-domain witnesses exercising
the core structures, decision problems, and main theorems of Kloster et al. (`arXiv:1706.07851`):

* A 4-vertex, 5-arc `s`-`t`-DAG (`witnessFlowDAG`) with total flow `7`, exact flow decomposition of
  size `3` using distinct weights `2, 1, 4 ∈ {1, 2, 4}`, and no size-`2` decomposition (`KFD` YES
  and NO witnesses, `UKFD {1, 2, 4}` YES witness, `UKFR {1, 2, 4}` YES witness, and DP/ILP
  executable witness).
* Joint-hypothesis instantiations of **Lemma 4** (`card_routing_le` at `k = 3`, paired with the
  `k = 1` counterexample `num_routings_counterexample_k_one`), **Lemma 6**
  (`contractOutDegOne_iff` and `contractInDegOne_iff`), and **Lemma 7** (`k_opt_lower_bound`,
  strictly tightening `|C₁| = 2` to `8/3 > 2`).
* Concrete YES witnesses for **`X3HS`** and **`KFWA`** together with a full-rank decomposition
  instantiation of the Section 6 remark (`x3hsDAG_exists_fullRank_decomp`).
* A concrete pair of distinct equivalent `UKFR {1, 2, 4}` instances witnessing
  `weightMultisetEquiv` and the AND-cross-composition `chainUKFRToKFD` / `chainUKFRToUKFR`.
-/

public section

namespace Papers.arxiv_1706_07851

open Finset

/-! ### 4-vertex, 5-arc diamond-with-diagonal flow DAG -/

/-- A 4-vertex, 5-arc `s`-`t`-DAG (`s = 0`, `t = 3`) with arcs
`(0→1, 3)`, `(0→2, 4)`, `(1→2, 1)`, `(1→3, 2)`, `(2→3, 5)` and total flow `7`.
It decomposes into 3 paths of weights `2, 1, 4`, has a size-3 middle top-cut, and has two
size-2 top-cuts (`{3, 4}` and `{2, 5}`) demonstrating strict tightness in Lemma 7. -/
@[expose] def witnessFlowDAG : FlowDAG :=
  ⟨4, 0, 3, [((0, 1), 3), ((0, 2), 4), ((1, 2), 1), ((1, 3), 2), ((2, 3), 5)]⟩

/-- `witnessFlowDAG` is a valid `FlowDAG`. -/
theorem witnessFlowDAG_isValid : witnessFlowDAG.IsValid := by
  have hlt : ∀ {u v : ℕ}, witnessFlowDAG.Adj u v → u < v := by
    rintro u v ⟨e, he, rfl, rfl⟩
    simp only [witnessFlowDAG, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide
  have htr : ∀ {u v : ℕ}, Relation.TransGen witnessFlowDAG.Adj u v → u < v := by
    intro u v h
    induction h with
    | single h1 => exact hlt h1
    | tail _ h1 ih => exact lt_trans ih (hlt h1)
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [witnessFlowDAG, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro e he
    simp only [witnessFlowDAG, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro u hu; exact Nat.lt_irrefl u (htr hu)
  · intro v hv
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by dsimp [witnessFlowDAG] at hv; omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  · intro v hv
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by dsimp [witnessFlowDAG] at hv; omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  · intro v hv hns hnt
    have : v = 1 ∨ v = 2 := by dsimp [witnessFlowDAG] at hv hns hnt; omega
    rcases this with rfl | rfl <;> decide

/-- Identity topological ordering `0 < 1 < 2 < 3` on `witnessFlowDAG.toStDAG`. -/
def witnessTopOrder : (witnessFlowDAG.toStDAG witnessFlowDAG_isValid).TopOrder where
  ord := finCongr (Fintype.card_fin witnessFlowDAG.numVerts).symm
  lt_of_arc := fun a => by
    change ((witnessFlowDAG.toStDAG witnessFlowDAG_isValid).src a).val <
      ((witnessFlowDAG.toStDAG witnessFlowDAG_isValid).tgt a).val
    rw [FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_tgt_val]
    fin_cases a <;> decide

private lemma witnessTopOrder_ord_val (v : Fin witnessFlowDAG.numVerts) :
    (witnessTopOrder.ord v).val = v.val := rfl

/-- The three concrete `s`-`t`-paths decomposing `witnessFlowDAG`:
`P 0 = [0→1, 1→3]` (weight `2`), `P 1 = [0→1, 1→2, 2→3]` (weight `1`),
`P 2 = [0→2, 2→3]` (weight `4`). -/
def witnessPaths : Fin 3 → StPath (witnessFlowDAG.toStDAG witnessFlowDAG_isValid)
  | ⟨0, _⟩ =>
    ⟨[⟨0, by decide⟩, ⟨3, by decide⟩], by decide,
      Fin.ext (by rw [FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val]; rfl),
      Fin.ext (by rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_t_val]; rfl),
      List.isChain_cons_cons.2 ⟨Fin.ext (by
        rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_src_val]; rfl), List.isChain_singleton _⟩⟩
  | ⟨1, _⟩ =>
    ⟨[⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩], by decide,
      Fin.ext (by rw [FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val]; rfl),
      Fin.ext (by rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_t_val]; rfl),
      List.isChain_cons_cons.2 ⟨Fin.ext (by
        rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_src_val]; rfl),
        List.isChain_cons_cons.2 ⟨Fin.ext (by
          rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_src_val]; rfl),
          List.isChain_singleton _⟩⟩⟩
  | ⟨2, _⟩ =>
    ⟨[⟨1, by decide⟩, ⟨4, by decide⟩], by decide,
      Fin.ext (by rw [FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val]; rfl),
      Fin.ext (by rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_t_val]; rfl),
      List.isChain_cons_cons.2 ⟨Fin.ext (by
        rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_src_val]; rfl), List.isChain_singleton _⟩⟩

/-- `witnessPaths` with weights `![2, 1, 4]` is an exact flow decomposition of `witnessFlowDAG`. -/
theorem witnessFlowDAG_isFlowDecomp :
    IsFlowDecomp (witnessFlowDAG.toStDAG witnessFlowDAG_isValid)
      (witnessFlowDAG.toStFlow witnessFlowDAG_isValid) 3 witnessPaths ![2, 1, 4] := by
  refine ⟨fun j => by fin_cases j <;> decide, fun a => ?_⟩
  rw [FlowDAG.toStFlow_val, Fin.sum_univ_three]
  fin_cases a <;> decide

/-- Concrete YES witness for `k`-FD (`⟨witnessFlowDAG, 3⟩ ∈ KFD`). -/
theorem witness_KFD_yes : (⟨witnessFlowDAG, 3⟩ : KFDInstance) ∈ KFD :=
  ⟨witnessFlowDAG_isValid, by decide, 3, le_rfl, witnessPaths, ![2, 1, 4],
    witnessFlowDAG_isFlowDecomp⟩

/-- Concrete NO witness for `k`-FD (`⟨witnessFlowDAG, 2⟩ ∉ KFD`), since `topCut 2` has 3 arcs. -/
theorem witness_KFD_no : (⟨witnessFlowDAG, 2⟩ : KFDInstance) ∉ KFD := by
  rintro ⟨hval, _, k', hk', P, w, hdec⟩
  have hcut := hdec.card_topCut_le witnessTopOrder (i := 2) (by decide) (by decide)
  have hcard : (witnessTopOrder.topCut 2).card = 3 := by
    have hmem : ∀ a : Fin witnessFlowDAG.arcs.length, a ∈ witnessTopOrder.topCut 2 ↔
        a = ⟨1, by decide⟩ ∨ a = ⟨2, by decide⟩ ∨ a = ⟨3, by decide⟩ := by
      intro a
      rw [StDAG.TopOrder.mem_topCut, witnessTopOrder_ord_val, witnessTopOrder_ord_val,
        FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_tgt_val]
      fin_cases a <;> decide
    have heq : witnessTopOrder.topCut 2 = {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
      ext a; simp only [hmem, mem_insert, mem_singleton]
    rw [heq]; decide
  dsimp only at hk'
  omega

/-- Concrete YES witness for `{1, 2, 4}`-`k`FD (`⟨witnessFlowDAG, 3⟩ ∈ UKFD {1, 2, 4}`). -/
theorem witness_UKFD_124_yes : (⟨witnessFlowDAG, 3⟩ : KFDInstance) ∈ UKFD {1, 2, 4} :=
  ⟨witnessFlowDAG_isValid, by decide, witnessPaths, ![2, 1, 4], witnessFlowDAG_isFlowDecomp,
    fun j => by fin_cases j <;> simp⟩

/-- Concrete YES witness for `{1, 2, 4}`-`k`FR (`⟨witnessFlowDAG, [2, 1, 4]⟩ ∈ UKFR {1, 2, 4}`). -/
theorem witness_UKFR_124_yes : (⟨witnessFlowDAG, [2, 1, 4]⟩ : UKFRInstance) ∈ UKFR {1, 2, 4} := by
  refine ⟨witnessFlowDAG_isValid, by decide, fun w hw => ?_, witnessPaths, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp
  · have hw_eq : (fun j : Fin ([2, 1, 4] : List ℕ).length => ([2, 1, 4] : List ℕ)[j.val]) =
        ![2, 1, 4] := by
      funext j; fin_cases j <;> rfl
    rw [hw_eq]
    exact witnessFlowDAG_isFlowDecomp

/-! ### Witnesses for Lemmas 3, 4, 6, 7 and Algorithm 1 -/

/-- Joint-hypothesis witness for **Lemma 3 (`lem:correctness`)**: `witnessFlowDAG` admits a
feasible linear system in `dpFinalTable` at `k = 3`. -/
theorem witness_lemma3_dpFinalTable :
    ∃ L ∈ dpFinalTable (witnessFlowDAG.toStDAG witnessFlowDAG_isValid) witnessTopOrder
      (witnessFlowDAG.toStFlow witnessFlowDAG_isValid) 3,
      ∃ w : Fin 3 → ℕ, (∀ j, 0 < w j) ∧ (fun j => (w j : ℚ)) ∈ L :=
  (hasExactFlowDecomp_iff_dpFinalTable _ witnessTopOrder _ 3).1
    ⟨witnessPaths, ![2, 1, 4], witnessFlowDAG_isFlowDecomp⟩

/-- Joint-hypothesis witness for **Lemma 4 (`lem:num_routings`)** at `k = 3` on `witnessFlowDAG`,
paired with the sharp `k = 1` counterexample `num_routings_counterexample_k_one`. -/
theorem witness_lemma4_routing_bound :
    (Fintype.card (Routing (witnessFlowDAG.toStDAG witnessFlowDAG_isValid) witnessTopOrder 2 3) :
        ℝ) ≤
      √(3 : ℝ) * ((649 / 1000 : ℝ) * 3) ^ 3 ∧
    √(1 : ℝ) * ((649 / 1000 : ℝ) * 1) ^ 1 <
      (Fintype.card { f : Fin 1 → Fin 1 // Function.Surjective f } : ℝ) :=
  ⟨card_routing_le _ witnessTopOrder 2 (by decide), num_routings_counterexample_k_one⟩

/-- Joint-hypothesis witness for **Lemma 6 (`lem:contracted`, out-degree 1 case)** on arc `2 → 3`
(index `4`) of `witnessFlowDAG`, preserving the `(2, 1, 4)` flow decomposition. -/
theorem witness_lemma6_outDegOne :
    let G := witnessFlowDAG.toStDAG witnessFlowDAG_isValid
    let f := witnessFlowDAG.toStFlow witnessFlowDAG_isValid
    let a₀ : Fin witnessFlowDAG.arcs.length := ⟨4, by decide⟩
    have huniq : ∀ a : Fin witnessFlowDAG.arcs.length, G.src a = G.src a₀ → a = a₀ := by
      intro a ha
      have h := congrArg Fin.val ha
      dsimp only [G] at h
      rw [FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_src_val] at h
      fin_cases a <;> simp_all [witnessFlowDAG, a₀]
    have hnotst : G.src a₀ ≠ G.s ∨ G.tgt a₀ ≠ G.t :=
      Or.inl fun h => by
        have hv := congrArg Fin.val h
        dsimp only [G] at hv
        rw [FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val] at hv
        simp [witnessFlowDAG, a₀] at hv
    HasPrescribedWeightFlowDecomp
      (contractOutDegOneDAG G a₀ huniq hnotst)
      (contractOutDegOneFlow G f a₀ huniq hnotst) 3 ![2, 1, 4] := by
  intro G f a₀ huniq hnotst
  exact (contractOutDegOne_iff G f a₀ huniq hnotst 3 ![2, 1, 4]).2
    ⟨witnessPaths, witnessFlowDAG_isFlowDecomp⟩

/-- Joint-hypothesis witness for **Lemma 6 (`lem:contracted`, in-degree 1 case)** on arc `0 → 1`
(index `0`) of `witnessFlowDAG`, preserving the `(2, 1, 4)` flow decomposition. -/
theorem witness_lemma6_inDegOne :
    let G := witnessFlowDAG.toStDAG witnessFlowDAG_isValid
    let f := witnessFlowDAG.toStFlow witnessFlowDAG_isValid
    let a₀ : Fin witnessFlowDAG.arcs.length := ⟨0, by decide⟩
    have huniq : ∀ a : Fin witnessFlowDAG.arcs.length, G.tgt a = G.tgt a₀ → a = a₀ := by
      intro a ha
      have h := congrArg Fin.val ha
      dsimp only [G] at h
      rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_tgt_val] at h
      fin_cases a <;> simp_all [witnessFlowDAG, a₀]
    have hnotst : G.src a₀ ≠ G.s ∨ G.tgt a₀ ≠ G.t :=
      Or.inr fun h => by
        have hv := congrArg Fin.val h
        dsimp only [G] at hv
        rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_t_val] at hv
        simp [witnessFlowDAG, a₀] at hv
    HasPrescribedWeightFlowDecomp
      (contractOutDegOneDAG G.reverse a₀ huniq hnotst.symm)
      (contractOutDegOneFlow G.reverse f.reverse a₀ huniq hnotst.symm) 3 ![2, 1, 4] := by
  intro G f a₀ huniq hnotst
  exact (contractInDegOne_iff G f a₀ huniq hnotst 3 ![2, 1, 4]).2
    ⟨witnessPaths, witnessFlowDAG_isFlowDecomp⟩

/-- Joint-hypothesis witness for **Lemma 7 (`lem:k_opt_bound`)** on `witnessFlowDAG`: the two
size-2 top-cuts `C₁ = topCut 1` (`{3, 4}`) and `C₂ = topCut 3` (`{2, 5}`) satisfy
`|C₁| = |C₂| = 2`, `M₁ ∩ M₂ = ∅`, and `|F₁| = 2 < 2 * |F₂| = 4`, yielding the strictly tighter
bound `8 / 3 > 2 = |C₁|`. -/
theorem witness_lemma7_strict_tighter :
    let f := witnessFlowDAG.toStFlow witnessFlowDAG_isValid
    let M₁ := cutFlowMultiset f (witnessTopOrder.topCut 1)
    let M₂ := cutFlowMultiset f (witnessTopOrder.topCut 3)
    let F₁ := M₁ - M₂
    let F₂ := M₂ - M₁
    (witnessTopOrder.topCut 1).card = 2 ∧
    (witnessTopOrder.topCut 3).card = 2 ∧
    ((witnessTopOrder.topCut 1).card : ℝ) <
      ((M₁ ∩ M₂).card : ℝ) + (2 / 3 : ℝ) * ((F₁.card : ℝ) + (F₂.card : ℝ)) ∧
    ((M₁ ∩ M₂).card : ℝ) + (2 / 3 : ℝ) * ((F₁.card : ℝ) + (F₂.card : ℝ)) ≤ (3 : ℝ) := by
  intro f M₁ M₂ F₁ F₂
  have hc1 : witnessTopOrder.topCut 1 = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    ext a
    rw [StDAG.TopOrder.mem_topCut, witnessTopOrder_ord_val, witnessTopOrder_ord_val,
      FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_tgt_val]
    simp only [mem_insert, mem_singleton]
    fin_cases a <;> decide
  have hc3 : witnessTopOrder.topCut 3 = {⟨3, by decide⟩, ⟨4, by decide⟩} := by
    ext a
    rw [StDAG.TopOrder.mem_topCut, witnessTopOrder_ord_val, witnessTopOrder_ord_val,
      FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_tgt_val]
    simp only [mem_insert, mem_singleton]
    fin_cases a <;> decide
  have hM1 : M₁ = {3, 4} := by
    have h01 : (⟨0, by decide⟩ : Fin witnessFlowDAG.arcs.length) ∉
        ({⟨1, by decide⟩} : Finset (Fin witnessFlowDAG.arcs.length)) := by decide
    dsimp only [M₁, f]
    rw [hc1, cutFlowMultiset_insert _ h01, cutFlowMultiset_singleton,
      FlowDAG.toStFlow_val, FlowDAG.toStFlow_val]
    rfl
  have hM2 : M₂ = {2, 5} := by
    have h34 : (⟨3, by decide⟩ : Fin witnessFlowDAG.arcs.length) ∉
        ({⟨4, by decide⟩} : Finset (Fin witnessFlowDAG.arcs.length)) := by decide
    dsimp only [M₂, f]
    rw [hc3, cutFlowMultiset_insert _ h34, cutFlowMultiset_singleton,
      FlowDAG.toStFlow_val, FlowDAG.toStFlow_val]
    rfl
  have hkb := k_opt_lower_bound f witnessTopOrder (i₁ := 1) (i₂ := 3)
    (by decide) (by decide) (by decide) (by decide)
    ⟨witnessPaths, ![2, 1, 4], witnessFlowDAG_isFlowDecomp⟩
  have hF1 : F₁.card = 2 := by
    have : F₁ = {3, 4} := by simp [F₁, hM1, hM2]
    rw [this]; decide
  have hF2 : F₂.card = 2 := by
    have : F₂ = {2, 5} := by simp [F₂, hM1, hM2]
    rw [this]; decide
  refine ⟨by rw [hc1]; decide, by rw [hc3]; decide, ?_, hkb.1⟩
  exact hkb.2.2 (show F₁.card < 2 * F₂.card by omega)

/-- Executable FPT decider witness (`kfdPadDecide`) agreeing on both `k = 3` (YES) and
`k = 2` (NO) for `witnessFlowDAG`. -/
theorem witness_kfdPadDecide :
    kfdPadDecide (⟨witnessFlowDAG, 3⟩, 2 ^ ((3 + 1) ^ 2)) = true ∧
    kfdPadDecide (⟨witnessFlowDAG, 2⟩, 2 ^ ((2 + 1) ^ 2)) = false := by
  refine ⟨(kfdPadDecide_iff ⟨witnessFlowDAG, 3⟩).1 witness_KFD_yes, ?_⟩
  cases h : kfdPadDecide (⟨witnessFlowDAG, 2⟩, 2 ^ ((2 + 1) ^ 2)) with
  | false => rfl
  | true => exact absurd ((kfdPadDecide_iff ⟨witnessFlowDAG, 2⟩).2 h) witness_KFD_no

/-! ### Witnesses for `X3HS`, `KFWA` (Theorem 12), and Section 6 full-rank remark -/

/-- A concrete 5-element, 2-triad YES instance of `X3HS`: triads `{0, 1, 2}` and `{2, 3, 4}`,
hit exactly once each by `{0, 3}`. -/
@[expose] def witnessX3HS : X3HSInstance := ⟨5, [((0, 1), 2), ((2, 3), 4)]⟩

/-- Concrete YES witness for `X3HS`. -/
theorem witness_X3HS_yes : witnessX3HS ∈ X3HS := by
  refine ⟨fun tr htr => ?_, {0, 3}, fun u hu => ?_, fun tr htr => ?_⟩
  · simp only [witnessX3HS, List.mem_cons, List.not_mem_nil, or_false] at htr
    rcases htr with rfl | rfl <;> decide
  · simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> decide
  · simp only [witnessX3HS, List.mem_cons, List.not_mem_nil, or_false] at htr
    rcases htr with rfl | rfl <;> decide

/-- Concrete YES witness for `KFWA` (`Theorem 12`) via `x3hsToKFWA`. -/
theorem witness_KFWA_yes : x3hsToKFWA witnessX3HS ∈ KFWA :=
  (mem_KFWA_x3hsToKFWA_iff witnessX3HS).2 witness_X3HS_yes

/-- Joint-hypothesis instantiation of the Section 6 remark (`x3hsDAG_exists_fullRank_decomp`) on
`witnessX3HS`: `x3hsDAG witnessX3HS` admits a full-rank flow decomposition of size `6`. -/
theorem witness_x3hsDAG_fullRank_decomp :
    let hsyn : x3hsSyntaxCheck witnessX3HS = true := by decide
    let hval := x3hsDAG_isValid hsyn (by decide)
    let G := (x3hsDAG witnessX3HS).toStDAG hval
    let f := (x3hsDAG witnessX3HS).toStFlow hval
    ∃ (P : Fin 6 → StPath G) (w : Fin 6 → ℕ),
      IsFlowDecomp G f 6 P w ∧ (pathFamilySystem f P).rank = 6 := by
  intro hsyn hval G f
  obtain ⟨P, w, hdec, _, hrank⟩ :=
    x3hsDAG_exists_fullRank_decomp witnessX3HS hsyn (by decide)
  exact ⟨P, w, hdec, hrank⟩

/-! ### Witness for AND-cross-composition (Theorem 10 / Corollary 11) -/

/-- A second valid `{1, 2, 4}`-`k`FR instance with the same weight multiset `{1, 2, 4}` as
`⟨witnessFlowDAG, [2, 1, 4]⟩`, using the 2-vertex parallel-arc gadget `gadgetDAG [4, 2, 1]`. -/
@[expose] def witnessUKFRSecond : UKFRInstance := ⟨gadgetDAG [4, 2, 1], [4, 2, 1]⟩

/-- Concrete non-degenerate witness for `weightMultisetEquiv` and `andCrossComposes_UKFR_124_KFD`
/ `andCrossComposes_UKFR_124_UKFR`: two distinct equivalent YES instances of `UKFR {1, 2, 4}`
whose chained cross-composition lies in both `KFD` and `UKFR {1, 2, 4}`. -/
theorem witness_andCrossComp_pair :
    let x₁ : UKFRInstance := ⟨witnessFlowDAG, [2, 1, 4]⟩
    let x₂ : UKFRInstance := witnessUKFRSecond
    x₁ ≠ x₂ ∧
    weightMultisetEquiv (x₁, x₂) = true ∧
    chainUKFRToKFD [x₁, x₂] ∈ KFD ∧
    chainUKFRToUKFR [x₁, x₂] ∈ UKFR {1, 2, 4} := by
  intro x₁ x₂
  have hne : x₁ ≠ x₂ := by
    intro h
    have := congrArg (fun x => x.dag.numVerts) h
    simp [x₁, x₂, witnessFlowDAG, witnessUKFRSecond, gadgetDAG_numVerts] at this
  have heq12 : weightMultisetEquiv (x₁, x₂) = true := by decide
  have hx2 : x₂ ∈ UKFR {1, 2, 4} := by
    have hpos : ∀ w ∈ ([4, 2, 1] : List ℕ), 0 < w := by decide
    have h124 : ∀ w ∈ ([4, 2, 1] : List ℕ), w ∈ ({1, 2, 4} : Set ℕ) := by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> simp
    exact ⟨(gadgetDAG_isNormValid (by decide) hpos).valid, by decide, h124,
      gadgetDAG_decomp_self (by decide) hpos⟩
  have hrel : ∀ a ∈ [x₁, x₂], ∀ b ∈ [x₁, x₂], weightMultisetEquiv (a, b) = true := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  have hall : ∀ a ∈ [x₁, x₂], a ∈ UKFR {1, 2, 4} := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact witness_UKFR_124_yes
    · exact hx2
  exact ⟨hne, heq12,
    (isANDCrossComposition_UKFR_124_KFD.mem_iff [x₁, x₂] (by decide) hrel).2 hall,
    ((isANDCrossComposition_UKFR_124_UKFR subset_rfl).mem_iff [x₁, x₂] (by decide) hrel).2 hall⟩

end Papers.arxiv_1706_07851
