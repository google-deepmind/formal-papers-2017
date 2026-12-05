module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Nenzi, Luca Bortolussi,
   Vincenzo Ciancia, Michele Loreti, and Mieke Massink, "Qualitative and Quantitative Monitoring
   of Spatio-Temporal Properties with SSTL", arXiv:1706.09334v4,
   https://arxiv.org/abs/1706.09334v4, LMCS 14(4:2), 2018, doi:10.23638/LMCS-14(4:2)2018.
   Original paper copyright (c) 2018 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md in this package.
-/

public import Papers.arxiv_1706_09334.QuantMonitor

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Statement Discrepancy Counterexamples for SSTL

Formalizes Lean counterexamples demonstrating two statement discrepancies in `arXiv:1706.09334v4`
(`SSTL.tex` and `algo.tex` / `appendix.tex`), proved under standard Lean axioms on genuine
`Papers.arxiv_1706_09334.WeightedSpace` and `Papers.arxiv_1706_09334.Formula` carriers satisfying
all standing paper hypotheses:

1. **Proposition 4.7 (`algo.tex`, Section 4.2)**: the claimed stabilization bound `d_G + 1` (for
   graph diameter `d_G`) fails under both the combinatorial hop-diameter reading and the weighted
   metric-diameter reading. Even on connected finite weighted graphs where the diameter `d_G` is
   strictly smaller than `|L| - 2`, local values can require up to `|L| - 1` iterations of `chi`
   to propagate around a barrier vertex with large `s₂` (see `chi_eq_surroundVal_of_ge` and
   `chi_pathGraph_sharp` in `QuantMonitor.lean` for the sharp bound `Fintype.card L - 1`).
2. **Remark 3.6 (`SSTL.tex`, Section 3.5, Correctness Property)**: for non-1-Lipschitz atomic
   predicate maps `f`, uniform closeness of primary traces `‖x₁ - x₂‖_∞ < ρ(φ, x₁, t, ℓ)` does
   not imply `(x₂, t, ℓ) ⊨ φ` unless Lipschitz continuity is imposed (see
   `boolSat_of_primarySupDist_lt_quantSat` in `Semantics.lean` for the 1-Lipschitz hypothesis and
   `boolSat_of_secondarySupDist_lt_quantSat` for secondary-signal perturbation).

## Main declarations

- `Papers.arxiv_1706_09334.sixBarWeightedSpace`: 6-vertex connected unit-weight graph (`0` adjacent
  to `1..5`, plus path `1-2-3-4-5`) of combinatorial diameter `d_G = 2`.
- `Papers.arxiv_1706_09334.prop4_7_hopDiameter_counterexample`: refutation of the `d_G + 1`
  iteration bound on `sixBarWeightedSpace`, showing
  `chi G s₁ s₂ 3 1 = 1 ≠ 0 = surroundVal G s₁ s₂ 1` (requiring `4 = d_G + 2` iterations).
- `Papers.arxiv_1706_09334.fiveWeightedFanSpace`: 5-vertex connected weighted graph (`0` adjacent
  to `1..4`, plus path `1-2-3-4`, all edge weights `1 / 3`) with weighted metric diameter
  `d_G = 2 / 3 < 1`.
- `Papers.arxiv_1706_09334.prop4_7_weightedDiameter_counterexample`: refutation of the `d_G + 1`
  bound under the weighted metric-diameter reading on `fiveWeightedFanSpace`, showing
  `chi G s₁ s₂ 2 1 = 1` vs. `surroundVal G s₁ s₂ 1 = 0` (requiring `3` iterations even though
  `d_G + 1 = 5 / 3 < 2` and `⌈d_G⌉ + 1 = 2`).
- `Papers.arxiv_1706_09334.remark3_6_primary_counterexample`: atomic formula with `f(x) = 2 * x`
  showing `primarySupDist x₁ x₂ = 3 / 2 < 2 = quantSat ...` while `¬ boolSat ... x₂ ...`.

## Source correspondence

- `algo.tex`, Section 4.2 (Proposition 4.7) and `appendix.tex`, Section A.2:
  `prop4_7_hopDiameter_counterexample`, `prop4_7_weightedDiameter_counterexample`.
- `SSTL.tex`, Section 3.5 (Remark 3.6, Correctness Property): `remark3_6_primary_counterexample`.

## Formalization notes

Documents both discrepancies above; see `README.md` (`## Formalization Notes`) and the repaired
theorems `Papers.arxiv_1706_09334.chi_eq_surroundVal_of_ge` and
`Papers.arxiv_1706_09334.boolSat_of_primarySupDist_lt_quantSat`.
-/

public section

namespace Papers.arxiv_1706_09334

section Prop4_7Counterexamples

/-! ### 1. Six-vertex unit-weight counterexample (combinatorial hop diameter `2`, fails at `3`) -/

/-- Adjacency relation for the 6-vertex connected graph (`0` adjacent to `1..5`, plus path
`1-2-3-4-5`). -/
@[expose] def sixBarAdj (u v : Fin 6) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
  (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
  (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
  (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
  (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0) ∨
  (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
  (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
  (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
  (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4)

/-- A 6-vertex connected unit-weight graph (`0` adjacent to `1..5`, plus path `1-2-3-4-5`) with
combinatorial diameter `2`. -/
@[expose] def sixBarWeightedSpace : WeightedSpace (Fin 6) where
  graph :=
    { Adj := sixBarAdj
      symm := ⟨by
        intro u v h
        fin_cases u <;> fin_cases v <;> simp [sixBarAdj] at h ⊢⟩
      loopless := ⟨by
        intro u h
        fin_cases u <;> simp [sixBarAdj] at h⟩ }
  weight := fun _ _ ↦ 1
  posEdgeWeight := ⟨fun _ _ _ ↦ one_pos, fun _ _ ↦ rfl⟩

private lemma sixBar_adj_iff (u v : Fin 6) :
    sixBarWeightedSpace.graph.Adj u v ↔ sixBarAdj u v := Iff.rfl

private lemma sixBar_diam_le_two :
    ∀ u v : Fin 6, sixBarWeightedSpace.graph.Reachable u v ∧
      sixBarWeightedSpace.graph.edist u v ≤ 2 := by
  intro u v
  by_cases huv : u = v
  · subst huv
    exact ⟨SimpleGraph.Reachable.rfl, by simp⟩
  · have hzero : ∀ w : Fin 6, w ≠ 0 → sixBarWeightedSpace.graph.Adj 0 w := by
      intro w hw
      rw [sixBar_adj_iff]
      fin_cases w <;> simp_all [sixBarAdj]
    by_cases h0u : u = 0
    · subst h0u
      have hadj : sixBarWeightedSpace.graph.Adj 0 v := hzero v (Ne.symm huv)
      exact ⟨hadj.reachable,
        (SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj .nil)).trans (by norm_num)⟩
    · by_cases h0v : v = 0
      · subst h0v
        have hadj : sixBarWeightedSpace.graph.Adj u 0 := (hzero u h0u).symm
        exact ⟨hadj.reachable,
          (SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj .nil)).trans (by norm_num)⟩
      · have h1 : sixBarWeightedSpace.graph.Adj u 0 := (hzero u h0u).symm
        have h2 : sixBarWeightedSpace.graph.Adj 0 v := hzero v h0v
        have hreach : sixBarWeightedSpace.graph.Reachable u v :=
          h1.reachable.trans h2.reachable
        have hed : sixBarWeightedSpace.graph.edist u v ≤ 2 := by
          calc
            sixBarWeightedSpace.graph.edist u v ≤
                sixBarWeightedSpace.graph.edist u 0 +
                  sixBarWeightedSpace.graph.edist 0 v :=
              SimpleGraph.edist_triangle
            _ ≤ 1 + 1 := add_le_add
                (SimpleGraph.edist_le (SimpleGraph.Walk.cons h1 .nil))
                (SimpleGraph.edist_le (SimpleGraph.Walk.cons h2 .nil))
            _ = 2 := by norm_num
        exact ⟨hreach, hed⟩

private lemma iInf₂_fin6 {α : Type*} [CompleteLattice α] (P : Fin 6 → Prop) (f : Fin 6 → α)
    [DecidablePred P] :
    (⨅ (x : Fin 6) (_ : P x), f x) =
      ((if P 0 then f 0 else ⊤) ⊓ (if P 1 then f 1 else ⊤) ⊓
       (if P 2 then f 2 else ⊤) ⊓ (if P 3 then f 3 else ⊤) ⊓
       (if P 4 then f 4 else ⊤) ⊓ (if P 5 then f 5 else ⊤)) := by
  apply le_antisymm
  · refine le_inf (le_inf (le_inf (le_inf (le_inf ?_ ?_) ?_) ?_) ?_) ?_ <;>
    · split_ifs with h
      · exact iInf₂_le _ h
      · exact le_top
  · refine le_iInf fun x ↦ le_iInf fun hx ↦ ?_
    fin_cases x <;> dsimp at hx
    · exact inf_le_left.trans (inf_le_left.trans (inf_le_left.trans
        (inf_le_left.trans (inf_le_left.trans (by simp [hx])))))
    · exact inf_le_left.trans (inf_le_left.trans (inf_le_left.trans
        (inf_le_left.trans (inf_le_right.trans (by simp [hx])))))
    · exact inf_le_left.trans (inf_le_left.trans (inf_le_left.trans
        (inf_le_right.trans (by simp [hx]))))
    · exact inf_le_left.trans (inf_le_left.trans (inf_le_right.trans (by simp [hx])))
    · exact inf_le_left.trans (inf_le_right.trans (by simp [hx]))
    · exact inf_le_right.trans (by simp [hx])

/-- Counterexample to the graph-diameter stabilization bound `d_G + 1` under combinatorial hop
diameter `d_G`: `sixBarWeightedSpace` is a connected finite unit-weight graph of diameter
`d_G = 2`, yet at `i = d_G + 1 = 3`, `chi sixBarWeightedSpace s₁ s₂ 3 1 = 1 ≠ 0 = surroundVal ... 1`
(requiring `4 = d_G + 2` iterations). -/
theorem prop4_7_hopDiameter_counterexample :
    let G := sixBarWeightedSpace
    let s₁ : Fin 6 → EReal := fun k ↦ if k = 5 then 0 else 1
    let s₂ : Fin 6 → EReal := fun k ↦ if k = 0 then 2 else 0
    (∀ u v : Fin 6, G.graph.Reachable u v ∧ G.graph.edist u v ≤ 2) ∧
      chi G s₁ s₂ 3 1 = 1 ∧ surroundVal G s₁ s₂ 1 = 0 ∧
      chi G s₁ s₂ 3 1 ≠ surroundVal G s₁ s₂ 1 := by
  classical
  intro G s₁ s₂
  have hdiam := sixBar_diam_le_two
  have hadj_step : ∀ (x : Fin 6) (f : Fin 6 → EReal),
      (⨅ y : Fin 6, ⨅ (_ : G.graph.Adj x y), max (f y) (s₂ y)) =
        ((if G.graph.Adj x 0 then max (f 0) (s₂ 0) else ⊤) ⊓
         (if G.graph.Adj x 1 then max (f 1) (s₂ 1) else ⊤) ⊓
         (if G.graph.Adj x 2 then max (f 2) (s₂ 2) else ⊤) ⊓
         (if G.graph.Adj x 3 then max (f 3) (s₂ 3) else ⊤) ⊓
         (if G.graph.Adj x 4 then max (f 4) (s₂ 4) else ⊤) ⊓
         (if G.graph.Adj x 5 then max (f 5) (s₂ 5) else ⊤)) :=
    fun x f ↦ iInf₂_fin6 (fun y ↦ G.graph.Adj x y) (fun y ↦ max (f y) (s₂ y))
  have hchi_succ : ∀ i (x : Fin 6),
      chi G s₁ s₂ (i + 1) x =
        min (chi G s₁ s₂ i x)
          ((if G.graph.Adj x 0 then max (chi G s₁ s₂ i 0) (s₂ 0) else ⊤) ⊓
           (if G.graph.Adj x 1 then max (chi G s₁ s₂ i 1) (s₂ 1) else ⊤) ⊓
           (if G.graph.Adj x 2 then max (chi G s₁ s₂ i 2) (s₂ 2) else ⊤) ⊓
           (if G.graph.Adj x 3 then max (chi G s₁ s₂ i 3) (s₂ 3) else ⊤) ⊓
           (if G.graph.Adj x 4 then max (chi G s₁ s₂ i 4) (s₂ 4) else ⊤) ⊓
           (if G.graph.Adj x 5 then max (chi G s₁ s₂ i 5) (s₂ 5) else ⊤)) := by
    intro i x
    rw [chi_succ, hadj_step]
  have h0_1 : chi G s₁ s₂ 0 1 = 1 := by simp [s₁]
  have h0_2 : chi G s₁ s₂ 0 2 = 1 := by simp [s₁]
  have h0_3 : chi G s₁ s₂ 0 3 = 1 := by simp [s₁]
  have h0_4 : chi G s₁ s₂ 0 4 = 1 := by simp [s₁]
  have h0_5 : chi G s₁ s₂ 0 5 = 0 := by simp [s₁]
  have h10 : G.graph.Adj 1 0 := by rw [sixBar_adj_iff]; simp [sixBarAdj]
  have h12 : G.graph.Adj 1 2 := by rw [sixBar_adj_iff]; simp [sixBarAdj]
  have h13 : ¬ G.graph.Adj 1 3 := by rw [sixBar_adj_iff]; simp [sixBarAdj]
  have h14 : ¬ G.graph.Adj 1 4 := by rw [sixBar_adj_iff]; simp [sixBarAdj]
  have h15 : ¬ G.graph.Adj 1 5 := by rw [sixBar_adj_iff]; simp [sixBarAdj]
  have h20 : G.graph.Adj 2 0 := by rw [sixBar_adj_iff]; simp [sixBarAdj]
  have h21 : G.graph.Adj 2 1 := by rw [sixBar_adj_iff]; simp [sixBarAdj]
  have h23 : G.graph.Adj 2 3 := by rw [sixBar_adj_iff]; simp [sixBarAdj]
  have h24 : ¬ G.graph.Adj 2 4 := by rw [sixBar_adj_iff]; simp [sixBarAdj]
  have h25 : ¬ G.graph.Adj 2 5 := by rw [sixBar_adj_iff]; simp [sixBarAdj]
  have h30 : G.graph.Adj 3 0 := by rw [sixBar_adj_iff]; simp [sixBarAdj]
  have h31 : ¬ G.graph.Adj 3 1 := by rw [sixBar_adj_iff]; simp [sixBarAdj]
  have h32 : G.graph.Adj 3 2 := by rw [sixBar_adj_iff]; simp [sixBarAdj]
  have h34 : G.graph.Adj 3 4 := by rw [sixBar_adj_iff]; simp [sixBarAdj]
  have h35 : ¬ G.graph.Adj 3 5 := by rw [sixBar_adj_iff]; simp [sixBarAdj]
  have hs20 : s₂ 0 = 2 := by simp [s₂]
  have hs21 : s₂ 1 = 0 := by simp [s₂]
  have hs22 : s₂ 2 = 0 := by simp [s₂]
  have hs23 : s₂ 3 = 0 := by simp [s₂]
  have hs24 : s₂ 4 = 0 := by simp [s₂]
  have hs25 : s₂ 5 = 0 := by simp [s₂]
  have hmax0 : ∀ i, max (chi G s₁ s₂ i 0) (s₂ 0) = 2 := by
    intro i
    have hle : chi G s₁ s₂ i 0 ≤ 2 := by
      calc
        chi G s₁ s₂ i 0 ≤ chi G s₁ s₂ 0 0 := chi_antitone G s₁ s₂ (Nat.zero_le i) 0
        _ = 1 := by simp [s₁]
        _ ≤ 2 := by norm_num
    rw [hs20, max_eq_right hle]
  have h1_1 : chi G s₁ s₂ 1 1 = 1 := by
    rw [hchi_succ, hmax0, h0_1, h0_2, hs22]
    simp [h10, h12, h13, h14, h15]
  have h1_2 : chi G s₁ s₂ 1 2 = 1 := by
    rw [hchi_succ, hmax0, h0_1, h0_2, h0_3, hs21, hs23]
    simp [h20, h21, h23, h24, h25]
  have h1_3 : chi G s₁ s₂ 1 3 = 1 := by
    rw [hchi_succ, hmax0, h0_2, h0_3, h0_4, hs22, hs24]
    simp [h30, h31, h32, h34, h35]
  have h2_1 : chi G s₁ s₂ 2 1 = 1 := by
    rw [hchi_succ, hmax0, h1_1, h1_2, hs22]
    simp [h10, h12, h13, h14, h15]
  have h2_2 : chi G s₁ s₂ 2 2 = 1 := by
    rw [hchi_succ, hmax0, h1_1, h1_2, h1_3, hs21, hs23]
    simp [h20, h21, h23, h24, h25]
  have h3_1 : chi G s₁ s₂ 3 1 = 1 := by
    rw [hchi_succ, hmax0, h2_1, h2_2, hs22]
    simp [h10, h12, h13, h14, h15]
  have hsurr : surroundVal G s₁ s₂ 1 = 0 := by
    have heq := chi_eq_surroundVal_of_ge G s₁ s₂ (i := 5) (by simp) 1
    rw [← heq]
    have h45 : G.graph.Adj 4 5 := by rw [sixBar_adj_iff]; simp [sixBarAdj]
    have h44 : chi G s₁ s₂ 1 4 ≤ 0 := by
      rw [chi_succ]
      refine min_le_of_right_le ((iInf₂_le 5 h45).trans ?_)
      simp [h0_5, hs25]
    have h23_le : chi G s₁ s₂ 2 3 ≤ 0 := by
      rw [chi_succ]
      exact min_le_of_right_le ((iInf₂_le 4 h34).trans (max_le h44 (by simp [hs24])))
    have h32_le : chi G s₁ s₂ 3 2 ≤ 0 := by
      rw [chi_succ]
      exact min_le_of_right_le ((iInf₂_le 3 h23).trans (max_le h23_le (by simp [hs23])))
    have h41_le : chi G s₁ s₂ 4 1 ≤ 0 := by
      rw [chi_succ]
      exact min_le_of_right_le ((iInf₂_le 2 h12).trans (max_le h32_le (by simp [hs22])))
    have h51_le : chi G s₁ s₂ 5 1 ≤ 0 :=
      (chi_antitone_step G s₁ s₂ 4 1).trans h41_le
    have h51_ge : 0 ≤ chi G s₁ s₂ 5 1 := by
      rw [heq, surroundVal_def]
      refine le_iSup₂_of_le {1} (Finset.mem_singleton_self 1) ?_
      refine le_min (le_iInf fun x ↦ le_iInf fun hx ↦ ?_) (le_iInf fun y ↦ le_iInf fun _ ↦ ?_)
      · rw [Finset.mem_singleton.mp hx]
        simp [s₁]
      · simp only [s₂]
        split_ifs <;> norm_num
    exact le_antisymm h51_le h51_ge
  refine ⟨hdiam, h3_1, hsurr, ?_⟩
  rw [h3_1, hsurr]
  norm_num

/-! ### 2. Five-vertex weighted counterexample (weighted metric diameter `2/3 < 1`, fails at `2`) -/

/-- Adjacency relation for the 5-vertex connected graph (`0` adjacent to `1..4`, plus path
`1-2-3-4`). -/
@[expose] def fiveFanAdj (u v : Fin 5) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
  (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
  (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
  (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
  (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
  (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
  (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)

/-- A 5-vertex connected weighted graph (`0` adjacent to `1..4`, plus path `1-2-3-4`) with
uniform edge weight `1 / 3`, giving weighted metric diameter `d_G = 2 / 3 < 1`. -/
@[expose] noncomputable def fiveWeightedFanSpace : WeightedSpace (Fin 5) where
  graph :=
    { Adj := fiveFanAdj
      symm := ⟨by
        intro u v h
        fin_cases u <;> fin_cases v <;> simp [fiveFanAdj] at h ⊢⟩
      loopless := ⟨by
        intro u h
        fin_cases u <;> simp [fiveFanAdj] at h⟩ }
  weight := fun _ _ ↦ (1 : ℝ) / 3
  posEdgeWeight := ⟨fun _ _ _ ↦ by norm_num, fun _ _ ↦ rfl⟩

private lemma fiveFan_adj_iff (u v : Fin 5) :
    fiveWeightedFanSpace.graph.Adj u v ↔ fiveFanAdj u v := Iff.rfl

private lemma fiveFan_weight_eq (u v : Fin 5) :
    fiveWeightedFanSpace.weight u v = (1 : ℝ) / 3 := rfl

private lemma fiveFan_weightedDist_le :
    ∀ u v : Fin 5, fiveWeightedFanSpace.graph.Reachable u v ∧
      fiveWeightedFanSpace.graph.weightedDist fiveWeightedFanSpace.weight u v ≤ (2 : ℝ) / 3 := by
  have hnn : ∀ ⦃x y : Fin 5⦄,
      fiveWeightedFanSpace.graph.Adj x y → 0 ≤ fiveWeightedFanSpace.weight x y :=
    fun _ _ _ ↦ by rw [fiveFan_weight_eq]; norm_num
  intro u v
  by_cases huv : u = v
  · subst huv
    refine ⟨SimpleGraph.Reachable.rfl, ?_⟩
    rw [SimpleGraph.weightedDist_self hnn]
    norm_num
  · have hzero : ∀ w : Fin 5, w ≠ 0 → fiveWeightedFanSpace.graph.Adj 0 w := by
      intro w hw
      rw [fiveFan_adj_iff]
      fin_cases w <;> simp_all [fiveFanAdj]
    by_cases h0u : u = 0
    · subst h0u
      have hadj : fiveWeightedFanSpace.graph.Adj 0 v := hzero v (Ne.symm huv)
      refine ⟨hadj.reachable, ?_⟩
      have hle := SimpleGraph.weightedDist_le_weight hnn (SimpleGraph.Walk.cons hadj .nil)
      rw [SimpleGraph.Walk.weight_cons, SimpleGraph.Walk.weight_nil, fiveFan_weight_eq] at hle
      linarith
    · by_cases h0v : v = 0
      · subst h0v
        have hadj : fiveWeightedFanSpace.graph.Adj u 0 := (hzero u h0u).symm
        refine ⟨hadj.reachable, ?_⟩
        have hle := SimpleGraph.weightedDist_le_weight hnn (SimpleGraph.Walk.cons hadj .nil)
        rw [SimpleGraph.Walk.weight_cons, SimpleGraph.Walk.weight_nil, fiveFan_weight_eq] at hle
        linarith
      · have h1 : fiveWeightedFanSpace.graph.Adj u 0 := (hzero u h0u).symm
        have h2 : fiveWeightedFanSpace.graph.Adj 0 v := hzero v h0v
        refine ⟨h1.reachable.trans h2.reachable, ?_⟩
        let p : fiveWeightedFanSpace.graph.Walk u v :=
          .cons h1 (.cons h2 .nil)
        have hle := SimpleGraph.weightedDist_le_weight hnn p
        rw [SimpleGraph.Walk.weight_cons, SimpleGraph.Walk.weight_cons,
          SimpleGraph.Walk.weight_nil, fiveFan_weight_eq, fiveFan_weight_eq] at hle
        linarith

private lemma iInf₂_fin5 {α : Type*} [CompleteLattice α] (P : Fin 5 → Prop) (f : Fin 5 → α)
    [DecidablePred P] :
    (⨅ (x : Fin 5) (_ : P x), f x) =
      ((if P 0 then f 0 else ⊤) ⊓ (if P 1 then f 1 else ⊤) ⊓
       (if P 2 then f 2 else ⊤) ⊓ (if P 3 then f 3 else ⊤) ⊓
       (if P 4 then f 4 else ⊤)) := by
  apply le_antisymm
  · refine le_inf (le_inf (le_inf (le_inf ?_ ?_) ?_) ?_) ?_ <;>
    · split_ifs with h
      · exact iInf₂_le _ h
      · exact le_top
  · refine le_iInf fun x ↦ le_iInf fun hx ↦ ?_
    fin_cases x <;> dsimp at hx
    · exact inf_le_left.trans (inf_le_left.trans (inf_le_left.trans
        (inf_le_left.trans (by simp [hx]))))
    · exact inf_le_left.trans (inf_le_left.trans (inf_le_left.trans
        (inf_le_right.trans (by simp [hx]))))
    · exact inf_le_left.trans (inf_le_left.trans (inf_le_right.trans (by simp [hx])))
    · exact inf_le_left.trans (inf_le_right.trans (by simp [hx]))
    · exact inf_le_right.trans (by simp [hx])

/-- Counterexample to the graph-diameter stabilization bound `d_G + 1` under weighted metric
diameter `d_G`: `fiveWeightedFanSpace` has weighted metric diameter `d_G = 2 / 3 < 1` (so both
`⌊d_G⌋ + 1` and `⌈d_G⌉ + 1` are at most `2`), yet `chi fiveWeightedFanSpace s₁ s₂ 2 1 = 1 ≠ 0`
(requiring `3` iterations). -/
theorem prop4_7_weightedDiameter_counterexample :
    let G := fiveWeightedFanSpace
    let s₁ : Fin 5 → EReal := fun k ↦ if k = 4 then 0 else 1
    let s₂ : Fin 5 → EReal := fun k ↦ if k = 0 then 2 else 0
    (∀ u v : Fin 5, G.graph.Reachable u v ∧
      G.graph.weightedDist G.weight u v ≤ (2 : ℝ) / 3) ∧
      chi G s₁ s₂ 2 1 = 1 ∧ surroundVal G s₁ s₂ 1 = 0 ∧
      chi G s₁ s₂ 2 1 ≠ surroundVal G s₁ s₂ 1 := by
  classical
  intro G s₁ s₂
  have hdiam := fiveFan_weightedDist_le
  have hadj_step : ∀ (x : Fin 5) (f : Fin 5 → EReal),
      (⨅ y : Fin 5, ⨅ (_ : G.graph.Adj x y), max (f y) (s₂ y)) =
        ((if G.graph.Adj x 0 then max (f 0) (s₂ 0) else ⊤) ⊓
         (if G.graph.Adj x 1 then max (f 1) (s₂ 1) else ⊤) ⊓
         (if G.graph.Adj x 2 then max (f 2) (s₂ 2) else ⊤) ⊓
         (if G.graph.Adj x 3 then max (f 3) (s₂ 3) else ⊤) ⊓
         (if G.graph.Adj x 4 then max (f 4) (s₂ 4) else ⊤)) :=
    fun x f ↦ iInf₂_fin5 (fun y ↦ G.graph.Adj x y) (fun y ↦ max (f y) (s₂ y))
  have hchi_succ : ∀ i (x : Fin 5),
      chi G s₁ s₂ (i + 1) x =
        min (chi G s₁ s₂ i x)
          ((if G.graph.Adj x 0 then max (chi G s₁ s₂ i 0) (s₂ 0) else ⊤) ⊓
           (if G.graph.Adj x 1 then max (chi G s₁ s₂ i 1) (s₂ 1) else ⊤) ⊓
           (if G.graph.Adj x 2 then max (chi G s₁ s₂ i 2) (s₂ 2) else ⊤) ⊓
           (if G.graph.Adj x 3 then max (chi G s₁ s₂ i 3) (s₂ 3) else ⊤) ⊓
           (if G.graph.Adj x 4 then max (chi G s₁ s₂ i 4) (s₂ 4) else ⊤)) := by
    intro i x
    rw [chi_succ, hadj_step]
  have h0_1 : chi G s₁ s₂ 0 1 = 1 := by simp [s₁]
  have h0_2 : chi G s₁ s₂ 0 2 = 1 := by simp [s₁]
  have h0_3 : chi G s₁ s₂ 0 3 = 1 := by simp [s₁]
  have h0_4 : chi G s₁ s₂ 0 4 = 0 := by simp [s₁]
  have h10 : G.graph.Adj 1 0 := by rw [fiveFan_adj_iff]; simp [fiveFanAdj]
  have h12 : G.graph.Adj 1 2 := by rw [fiveFan_adj_iff]; simp [fiveFanAdj]
  have h13 : ¬ G.graph.Adj 1 3 := by rw [fiveFan_adj_iff]; simp [fiveFanAdj]
  have h14 : ¬ G.graph.Adj 1 4 := by rw [fiveFan_adj_iff]; simp [fiveFanAdj]
  have h20 : G.graph.Adj 2 0 := by rw [fiveFan_adj_iff]; simp [fiveFanAdj]
  have h21 : G.graph.Adj 2 1 := by rw [fiveFan_adj_iff]; simp [fiveFanAdj]
  have h23 : G.graph.Adj 2 3 := by rw [fiveFan_adj_iff]; simp [fiveFanAdj]
  have h24 : ¬ G.graph.Adj 2 4 := by rw [fiveFan_adj_iff]; simp [fiveFanAdj]
  have h34 : G.graph.Adj 3 4 := by rw [fiveFan_adj_iff]; simp [fiveFanAdj]
  have hs20 : s₂ 0 = 2 := by simp [s₂]
  have hs21 : s₂ 1 = 0 := by simp [s₂]
  have hs22 : s₂ 2 = 0 := by simp [s₂]
  have hs23 : s₂ 3 = 0 := by simp [s₂]
  have hs24 : s₂ 4 = 0 := by simp [s₂]
  have hmax0 : ∀ i, max (chi G s₁ s₂ i 0) (s₂ 0) = 2 := by
    intro i
    have hle : chi G s₁ s₂ i 0 ≤ 2 := by
      calc
        chi G s₁ s₂ i 0 ≤ chi G s₁ s₂ 0 0 := chi_antitone G s₁ s₂ (Nat.zero_le i) 0
        _ = 1 := by simp [s₁]
        _ ≤ 2 := by norm_num
    rw [hs20, max_eq_right hle]
  have h1_1 : chi G s₁ s₂ 1 1 = 1 := by
    rw [hchi_succ, hmax0, h0_1, h0_2, hs22]
    simp [h10, h12, h13, h14]
  have h1_2 : chi G s₁ s₂ 1 2 = 1 := by
    rw [hchi_succ, hmax0, h0_1, h0_2, h0_3, hs21, hs23]
    simp [h20, h21, h23, h24]
  have h2_1 : chi G s₁ s₂ 2 1 = 1 := by
    rw [hchi_succ, hmax0, h1_1, h1_2, hs22]
    simp [h10, h12, h13, h14]
  have hsurr : surroundVal G s₁ s₂ 1 = 0 := by
    have heq := chi_eq_surroundVal_of_ge G s₁ s₂ (i := 4) (by simp) 1
    rw [← heq]
    have h1_3 : chi G s₁ s₂ 1 3 ≤ 0 := by
      rw [chi_succ]
      exact min_le_of_right_le ((iInf₂_le 4 h34).trans (by simp [h0_4, hs24]))
    have h2_2 : chi G s₁ s₂ 2 2 ≤ 0 := by
      rw [chi_succ]
      exact min_le_of_right_le ((iInf₂_le 3 h23).trans (max_le h1_3 (by simp [hs23])))
    have h3_1 : chi G s₁ s₂ 3 1 ≤ 0 := by
      rw [chi_succ]
      exact min_le_of_right_le ((iInf₂_le 2 h12).trans (max_le h2_2 (by simp [hs22])))
    have h4_1 : chi G s₁ s₂ 4 1 ≤ 0 :=
      (chi_antitone_step G s₁ s₂ 3 1).trans h3_1
    have h4_ge : 0 ≤ chi G s₁ s₂ 4 1 := by
      rw [heq, surroundVal_def]
      refine le_iSup₂_of_le {1} (Finset.mem_singleton_self 1) ?_
      refine le_min (le_iInf fun x ↦ le_iInf fun hx ↦ ?_) (le_iInf fun y ↦ le_iInf fun _ ↦ ?_)
      · rw [Finset.mem_singleton.mp hx]
        simp [s₁]
      · simp only [s₂]
        split_ifs <;> norm_num
    exact le_antisymm h4_1 h4_ge
  refine ⟨hdiam, h2_1, hsurr, ?_⟩
  rw [h2_1, hsurr]
  norm_num

end Prop4_7Counterexamples

section Remark3_6Counterexample

/-- Counterexample to primary-signal perturbation correctness without a Lipschitz assumption on
atomic predicates: on a 1-location weighted space with `f(u) = 2 * u`, constant traces `x₁ ≡ 1`
and `x₂ ≡ -1/2` satisfy `primarySupDist x₁ x₂ = 3 / 2 < 2 = quantSat G interp x₁ 0 () (.atom ())`,
yet `¬ boolSat G interp x₂ 0 () (.atom ())`. -/
theorem remark3_6_primary_counterexample :
    let G : WeightedSpace Unit :=
      { graph := ⊥
        weight := fun _ _ ↦ 1
        posEdgeWeight := ⟨fun _ _ h ↦ False.elim h, fun _ _ ↦ rfl⟩ }
    let interp : Unit → ℝ → ℝ := fun _ u ↦ 2 * u
    let x₁ : ℝ → Unit → ℝ := fun _ _ ↦ 1
    let x₂ : ℝ → Unit → ℝ := fun _ _ ↦ (-1 : ℝ) / 2
    primarySupDist x₁ x₂ = ((3 / 2 : ℝ) : EReal) ∧
      quantSat G interp x₁ 0 () (.atom ()) = (2 : ℝ) ∧
      primarySupDist x₁ x₂ < quantSat G interp x₁ 0 () (.atom ()) ∧
      boolSat G interp x₁ 0 () (.atom ()) ∧
      ¬ boolSat G interp x₂ 0 () (.atom ()) := by
  intro G interp x₁ x₂
  have hdist : primarySupDist x₁ x₂ = ((3 / 2 : ℝ) : EReal) := by
    have hconst : ∀ (t : ℝ) (ℓ : Unit), dist (x₁ t ℓ) (x₂ t ℓ) = (3 / 2 : ℝ) := by
      intro t ℓ
      rw [Real.dist_eq]
      simp only [x₁, x₂]
      norm_num
    rw [primarySupDist_def]
    have hsup : (⨆ (t : ℝ) (ℓ : Unit), ((dist (x₁ t ℓ) (x₂ t ℓ) : ℝ) : EReal)) =
        ((3 / 2 : ℝ) : EReal) := by
      apply le_antisymm
      · refine iSup_le fun t ↦ iSup_le fun ℓ ↦ ?_
        rw [hconst t ℓ]
      · exact le_iSup_of_le (0 : ℝ) (le_iSup_of_le () (by rw [hconst 0 ()]))
    rw [hsup, max_eq_right]
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    norm_num
  have hq : quantSat G interp x₁ 0 () (.atom ()) = (2 : ℝ) := by
    simp [interp, x₁]
  have hlt : primarySupDist x₁ x₂ < quantSat G interp x₁ 0 () (.atom ()) := by
    rw [hdist, hq, EReal.coe_lt_coe_iff]
    norm_num
  have hsat1 : boolSat G interp x₁ 0 () (.atom ()) := by
    simp [interp, x₁]
  have hsat2 : ¬ boolSat G interp x₂ 0 () (.atom ()) := by
    simp [interp, x₂]
    norm_num
  exact ⟨hdist, hq, hlt, hsat1, hsat2⟩

end Remark3_6Counterexample

end Papers.arxiv_1706_09334
