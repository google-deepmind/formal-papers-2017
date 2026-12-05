module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Henzinger, Dariusz Leniowski, Claire
   Mathieu, "Dynamic clustering to minimize the sum of radii", arXiv:1707.02577,
   https://arxiv.org/abs/1707.02577. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1707_02577.OfflineDP
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dynamic Sum-of-Radii Clustering Data Structure (Section 3.2 & Theorem 1)

Formalizes Section 3.2 (`main.tex:541-598`) and Theorem 1 (`thm:main`, `main.tex:280-290`) of
Monika Henzinger, Dariusz Leniowski, and Claire Mathieu,
*Dynamic clustering to minimize the sum of radii* (`arXiv:1707.02577`).

## Main definitions

* `PairHierarchy.findCandidatePairs` and `PairHierarchy.findHome`: top-down recursive search
  `Pairs(p, j, r)` (`main.tex:581-588`) finding all pairs `⟨j, r⟩ ∈ Π` with `p ∈ B(j, 7 * 5^r)`
  and selecting `home(p) = ⟨j*, r*⟩`, with exact step counting.
* `DynState` and `PairHierarchy.DynInvariant`: the annotated dependency tree `T_A` maintaining
  active clients, home pointers, `n_v`, `x_v`, `y_v = ∑_{w child of v} x_w`, and
  `posChildren v = {w ∈ children v | x_w > 0}`.
* `PairHierarchy.initDynState`, `PairHierarchy.updatePath`, `PairHierarchy.insertClient`,
  `PairHierarchy.deleteClient`, `PairHierarchy.costQuery`, `PairHierarchy.solutionQuery`:
  all dynamic data-structure operations with explicit worst-case step counts.
* `DynEvent`, `liveClients`, `PairHierarchy.runEvents`: execution semantics over arbitrary dynamic
  client arrival/departure sequences.

## Main results

* `PairHierarchy.findCandidatePairs_root_eq` and `PairHierarchy.findHome_spec`: exact correctness
  and `O(2^(6κ) log(W / f_min))` worst-case step bound for `findHome`.
* `PairHierarchy.insertClient_spec` and `PairHierarchy.deleteClient_spec`: invariant preservation
  and worst-case update time bounds (`≤ 5 * numLogRadii * 2^(6κ)` for insertions,
  `≤ numLogRadii + 1` for deletions).
* `PairHierarchy.costQuery_spec` and `PairHierarchy.solutionQuery_spec`: `O(1)` cost queries and
  `O(s log(W / f_min))` solution queries maintaining a `40 * 2^(2κ)`-approximation to `OPT`.
* `thm_main` (and `thm_main_diam`, `thm_main_log`): Theorem 1 (`thm:main`, `main.tex:280-290`).
-/

public section

namespace Papers.arxiv_1707_02577

universe u

/-- Dynamic state of the annotated dependency tree `T_A` and live client map (Section 3.2). -/
@[ext]
structure DynState (V : Type u) where
  /-- The finite set of currently active clients `C ⊆ V`. -/
  clients : Finset V
  /-- Stored minimum-logradius home pair `⟨j, r⟩ ∈ Π` for each active client `p ∈ C`. -/
  clientHome : V → FacilityPair V
  /-- Direct client count `n_v` at each tree node `v`. -/
  nCount : FacilityPair V → ℕ
  /-- Optimal subtree restricted cost `x_v` at each tree node `v`. -/
  xVal : FacilityPair V → ℝ
  /-- Cached sum `y_v = ∑_{w ∈ children v} x_w` of children's costs. -/
  yVal : FacilityPair V → ℝ
  /-- Cached set `positivechildren(v) = {w ∈ children v | x_w > 0}` for fast solution queries. -/
  posChildren : FacilityPair V → Finset (FacilityPair V)

/-- Dynamic update events: arrival (`insert p`) or departure (`delete p`) of a client `p ∈ V`. -/
inductive DynEvent (V : Type u) where
  /-- A client `p` arrives. -/
  | insert (p : V)
  /-- A client `p` departs. -/
  | delete (p : V)

/-- Exact set of live clients after processing a sequence of arrival/departure events. -/
noncomputable def liveClients {V : Type u} : List (DynEvent V) → Finset V := by
  classical
  exact List.foldl
    (fun C ev ↦ match ev with
      | .insert p => insert p C
      | .delete p => C.erase p)
    ∅

namespace PairHierarchy

variable {V : Type u} [MetricSpace V] {F : Finset V} {f : V → ℝ} {fMin W : ℝ}

section CandidateSearch

/-- Auxiliary recursion for `Pairs(p, j, r)` (`main.tex:581-584`), returning both the discovered
set of pairs `{v ∈ subtree u | p ∈ B(v.fac, 7 * 5^v.level)}` and the exact number of recursive
node tests executed. -/
noncomputable def findCandidatePairsAux (H : PairHierarchy F f fMin W) (p : V) :
    ℕ → FacilityPair V → Finset (FacilityPair V) × ℕ
  | 0, u => by
    classical
    exact if p ∈ Metric.closedBall u.fac (7 * (5 : ℝ) ^ u.level) then ({u}, 1) else (∅, 1)
  | k + 1, u => by
    classical
    exact if p ∈ Metric.closedBall u.fac (7 * (5 : ℝ) ^ u.level) then
      (insert u ((H.children u).biUnion fun w ↦ (findCandidatePairsAux H p k w).1),
       1 + ∑ w ∈ H.children u, (findCandidatePairsAux H p k w).2)
    else (∅, 1)

/-- Top-down recursive candidate-pair finder `Pairs(p, u)` (`main.tex:581-584`). -/
noncomputable def findCandidatePairs (H : PairHierarchy F f fMin W) (p : V)
    (u : FacilityPair V) : Finset (FacilityPair V) × ℕ :=
  H.findCandidatePairsAux p (H.levelIdx u) u

private theorem findCandidatePairs_eq_cases [DecidableEq (FacilityPair V)]
    (H : PairHierarchy F f fMin W) (p : V) {u : FacilityPair V} :
    (p ∉ Metric.closedBall u.fac (7 * (5 : ℝ) ^ u.level) →
      H.findCandidatePairs p u = (∅, 1)) ∧
    (p ∈ Metric.closedBall u.fac (7 * (5 : ℝ) ^ u.level) →
      (H.findCandidatePairs p u).1 =
        insert u ((H.children u).biUnion fun w ↦ (H.findCandidatePairs p w).1) ∧
      (H.findCandidatePairs p u).2 =
        1 + ∑ w ∈ H.children u, (H.findCandidatePairs p w).2) := by
  unfold findCandidatePairs
  cases hlv : H.levelIdx u with
  | zero =>
    have hch := H.children_eq_empty_of_levelIdx_zero hlv
    refine ⟨?_, ?_⟩
    · intro hnot
      simp only [findCandidatePairsAux, ite_eq_right hnot]
    · intro hmem
      simp only [findCandidatePairsAux, ite_eq_left hmem, hch, Finset.biUnion_empty,
        Finset.sum_empty]
      exact ⟨rfl, rfl⟩
  | succ k =>
    refine ⟨?_, ?_⟩
    · intro hnot
      simp only [findCandidatePairsAux, ite_eq_right hnot]
    · intro hmem
      simp only [findCandidatePairsAux, ite_eq_left hmem]
      constructor
      · ext v
        simp only [Finset.mem_insert, Finset.mem_biUnion]
        constructor
        · rintro (rfl | ⟨w, hw, hvw⟩)
          · exact Or.inl rfl
          · have h1 := H.levelIdx_child_add_one hw
            have hkw : H.levelIdx w = k := by omega
            exact Or.inr ⟨w, hw, hkw ▸ hvw⟩
        · rintro (rfl | ⟨w, hw, hvw⟩)
          · exact Or.inl rfl
          · have h1 := H.levelIdx_child_add_one hw
            have hkw : H.levelIdx w = k := by omega
            exact Or.inr ⟨w, hw, hkw ▸ hvw⟩
      · congr 1
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have h1 := H.levelIdx_child_add_one hw
        have hkw : H.levelIdx w = k := by omega
        rw [hkw]

/-- Correctness and exact step-count identity for `findCandidatePairs`:
1. `v ∈ (findCandidatePairs p u).1 ↔ v ∈ subtree u ∧ p ∈ B(v.fac, 7 * 5^v.level)`,
2. `(findCandidatePairs p u).2 = 1 + ∑ v ∈ (findCandidatePairs p u).1, (H.children v).card`. -/
theorem findCandidatePairs_spec (H : PairHierarchy F f fMin W) (p : V) {u : FacilityPair V}
    (hu : u ∈ H.pairs) :
    (∀ v, v ∈ (H.findCandidatePairs p u).1 ↔
      v ∈ H.subtree u ∧ p ∈ Metric.closedBall v.fac (7 * (5 : ℝ) ^ v.level)) ∧
    (H.findCandidatePairs p u).2 =
      1 + ∑ v ∈ (H.findCandidatePairs p u).1, (H.children v).card := by
  classical
  suffices h : ∀ k (u : FacilityPair V), u ∈ H.pairs → H.levelIdx u = k →
      (∀ v, v ∈ (H.findCandidatePairs p u).1 ↔
        v ∈ H.subtree u ∧ p ∈ Metric.closedBall v.fac (7 * (5 : ℝ) ^ v.level)) ∧
      (H.findCandidatePairs p u).2 =
        1 + ∑ v ∈ (H.findCandidatePairs p u).1, (H.children v).card from
    h (H.levelIdx u) u hu rfl
  intro k
  induction k with
  | zero =>
    intro u hu h0
    have hch := H.children_eq_empty_of_levelIdx_zero h0
    have hsub_u : H.subtree u = {u} := by
      ext v
      rw [H.mem_subtree_iff_eq_or_exists_child hu, hch, Finset.mem_singleton]
      simp
    have hcases := H.findCandidatePairs_eq_cases p (u := u)
    by_cases hmem : p ∈ Metric.closedBall u.fac (7 * (5 : ℝ) ^ u.level)
    · have ⟨h1, h2⟩ := hcases.2 hmem
      rw [h1, h2, hch, hsub_u]
      refine ⟨fun v ↦ ?_, by simp [hch]⟩
      simp only [Finset.biUnion_empty, Finset.mem_insert, Finset.notMem_empty, or_false,
        Finset.mem_singleton]
      exact ⟨fun hv ↦ ⟨hv, hv ▸ hmem⟩, fun hv ↦ hv.1⟩
    · rw [hcases.1 hmem, hsub_u]
      refine ⟨fun v ↦ ?_, by simp⟩
      simp only [Finset.notMem_empty, Finset.mem_singleton, false_iff, not_and]
      rintro rfl
      exact hmem
  | succ k ih =>
    intro u hu hk
    have hcases := H.findCandidatePairs_eq_cases p (u := u)
    by_cases hmem : p ∈ Metric.closedBall u.fac (7 * (5 : ℝ) ^ u.level)
    · have ⟨h1, h2⟩ := hcases.2 hmem
      have hset : ∀ v, v ∈ (H.findCandidatePairs p u).1 ↔
          v ∈ H.subtree u ∧ p ∈ Metric.closedBall v.fac (7 * (5 : ℝ) ^ v.level) := by
        intro v
        rw [h1]
        simp only [Finset.mem_insert, Finset.mem_biUnion]
        constructor
        · rintro (rfl | ⟨w, hw, hvw⟩)
          · exact ⟨H.self_mem_subtree hu, hmem⟩
          · have hwP := (H.mem_children_iff.mp hw).1
            have ihw := (ih w hwP (by have := H.levelIdx_child_add_one hw; omega)).1 v
            have ⟨hvsub, hvball⟩ := ihw.mp hvw
            exact ⟨(H.mem_subtree_iff_eq_or_exists_child hu).mpr (Or.inr ⟨w, hw, hvsub⟩), hvball⟩
        · rintro ⟨hvsub, hvball⟩
          rcases (H.mem_subtree_iff_eq_or_exists_child hu).mp hvsub with rfl | ⟨w, hw, hvw⟩
          · exact Or.inl rfl
          · have hwP := (H.mem_children_iff.mp hw).1
            have ihw := (ih w hwP (by have := H.levelIdx_child_add_one hw; omega)).1 v
            exact Or.inr ⟨w, hw, ihw.mpr ⟨hvw, hvball⟩⟩
      refine ⟨hset, ?_⟩
      have hdisj : (H.children u : Set (FacilityPair V)).PairwiseDisjoint
          (fun w ↦ (H.findCandidatePairs p w).1) := by
        intro w₁ hw₁ w₂ hw₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro v hv₁ hv₂
        have ih₁ := (ih w₁ (H.mem_children_iff.mp hw₁).1
          (by have := H.levelIdx_child_add_one hw₁; omega)).1 v
        have ih₂ := (ih w₂ (H.mem_children_iff.mp hw₂).1
          (by have := H.levelIdx_child_add_one hw₂; omega)).1 v
        exact Finset.disjoint_left.mp (H.child_subtrees_disjoint hw₁ hw₂ hne)
          (ih₁.mp hv₁).1 (ih₂.mp hv₂).1
      have hu_not_mem : u ∉ (H.children u).biUnion fun w ↦ (H.findCandidatePairs p w).1 := by
        rw [Finset.mem_biUnion]
        rintro ⟨w, hw, huw⟩
        have ihw := (ih w (H.mem_children_iff.mp hw).1
          (by have := H.levelIdx_child_add_one hw; omega)).1 u
        exact H.not_mem_child_subtree hw (ihw.mp huw).1
      rw [h1, h2, Finset.sum_insert hu_not_mem, Finset.sum_biUnion hdisj]
      have hstep_sum : ∑ w ∈ H.children u, (H.findCandidatePairs p w).2 =
          ∑ w ∈ H.children u, (1 + ∑ v ∈ (H.findCandidatePairs p w).1, (H.children v).card) := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hwP := (H.mem_children_iff.mp hw).1
        exact (ih w hwP (by have := H.levelIdx_child_add_one hw; omega)).2
      rw [hstep_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    · rw [hcases.1 hmem]
      refine ⟨fun v ↦ ?_, by simp⟩
      simp only [Finset.notMem_empty, false_iff, not_and]
      intro hvsub hvball
      have hanc : H.IsAncestor u v := H.mem_subtree_iff.mp hvsub
      exact hmem (hanc.big_ball_subset H hvball)

/-- At `H.root`, `findCandidatePairs p H.root` computes the exact set `H.coveringPairs p`. -/
theorem findCandidatePairs_root_eq (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) (p : V) :
    (H.findCandidatePairs p H.root).1 = H.coveringPairs p := by
  have h := (H.findCandidatePairs_spec p (H.root_mem_pairs hfMin hfW)).1
  ext v
  rw [h v, H.subtree_root_eq_pairs, H.mem_coveringPairs_iff]

/-- Doubling-dimension bounds on the candidate set size and step count of `findCandidatePairs` at
the root (`main.tex:592-597`):
- `|Pairs(p, root)| ≤ numLogRadii * 2^(2κ)`,
- `steps(Pairs(p, root)) ≤ 1 + numLogRadii * 2^(6κ)`. -/
theorem findCandidatePairs_root_bounds (H : PairHierarchy F f fMin W) {κ : ℝ}
    (hκ : HasDoublingDim V κ) (hfMin : 0 < fMin) (hfW : fMin ≤ W) (p : V) :
    (((H.findCandidatePairs p H.root).1.card : ℝ) ≤
        (numLogRadii fMin W : ℝ) * (2 : ℝ) ^ (2 * κ)) ∧
    (((H.findCandidatePairs p H.root).2 : ℝ) ≤
        1 + (numLogRadii fMin W : ℝ) * (2 : ℝ) ^ (6 * κ)) := by
  classical
  have hroot := H.root_mem_pairs hfMin hfW
  have ⟨_, hsteps_eq⟩ := H.findCandidatePairs_spec p hroot
  have hcov_eq := H.findCandidatePairs_root_eq hfMin hfW p
  set I := Finset.Icc (minLogRadius fMin) (maxLogRadius W)
  have hI_card : I.card = numLogRadii fMin W := card_Icc_logRadii fMin W
  have hpart : H.coveringPairs p =
      I.biUnion fun r ↦ (H.coveringPairs p).filter fun u ↦ u.level = r := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, I]
    constructor
    · intro hu
      have ⟨hlo, hhi, _⟩ := H.mem_pairs_iff.mp (H.mem_coveringPairs_iff.mp hu).1
      exact ⟨u.level, ⟨hlo, hhi⟩, hu, rfl⟩
    · rintro ⟨_, _, hu, _⟩
      exact hu
  have hdisj : (I : Set ℤ).PairwiseDisjoint
      (fun r ↦ (H.coveringPairs p).filter fun u ↦ u.level = r) := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    exact hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
  have hcard_le : ((H.coveringPairs p).card : ℝ) ≤
      (numLogRadii fMin W : ℝ) * (2 : ℝ) ^ (2 * κ) := by
    have hcard_sum : (H.coveringPairs p).card =
        ∑ r ∈ I, ((H.coveringPairs p).filter fun u ↦ u.level = r).card := by
      conv_lhs => rw [hpart]
      exact Finset.card_biUnion hdisj
    rw [hcard_sum, Nat.cast_sum]
    have hlevel_le : ∀ r ∈ I,
        (((H.coveringPairs p).filter fun u ↦ u.level = r).card : ℝ) ≤ (2 : ℝ) ^ (2 * κ) := by
      intro r _
      have hsub : ((H.coveringPairs p).filter fun u ↦ u.level = r) ⊆ H.pairsWithin p r 1 := by
        intro u hu
        have ⟨hcov, hlev⟩ := Finset.mem_filter.mp hu
        have ⟨huP, hball⟩ := H.mem_coveringPairs_iff.mp hcov
        rw [H.mem_pairsWithin_iff]
        refine ⟨huP, hlev, ?_⟩
        have hd : dist p u.fac ≤ 7 * (5 : ℝ) ^ r := hlev ▸ Metric.mem_closedBall.mp hball
        have h5 : (5 : ℝ) ^ (r + 1) = (5 : ℝ) ^ r * 5 :=
          zpow_add_one₀ (by norm_num : (5 : ℝ) ≠ 0) _
        have hpos : (0 : ℝ) < (5 : ℝ) ^ r := by positivity
        rw [pow_one, h5]
        linarith
      have h1 := H.lem_doubling_dimension hκ p r 1
      have hexp : (((1 + 1 : ℕ) : ℝ) * κ) = 2 * κ := by norm_num
      rw [hexp] at h1
      exact le_trans (by exact_mod_cast Finset.card_le_card hsub) h1
    have hsum := Finset.sum_le_sum hlevel_le
    rw [Finset.sum_const, nsmul_eq_mul, hI_card] at hsum
    exact hsum
  refine ⟨hcov_eq.symm ▸ hcard_le, ?_⟩
  rw [hsteps_eq, hcov_eq]
  have hsum_deg : (∑ v ∈ H.coveringPairs p, ((H.children v).card : ℝ)) ≤
      ((H.coveringPairs p).card : ℝ) * (2 : ℝ) ^ (4 * κ) := by
    have h1 := Finset.sum_le_sum fun v (_ : v ∈ H.coveringPairs p) ↦ H.lemma_degree hκ v
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have hmul : ((H.coveringPairs p).card : ℝ) * (2 : ℝ) ^ (4 * κ) ≤
      (numLogRadii fMin W : ℝ) * (2 : ℝ) ^ (6 * κ) := by
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * κ) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hcard_le hnn
    have hpow : (2 : ℝ) ^ (2 * κ) * (2 : ℝ) ^ (4 * κ) = (2 : ℝ) ^ (6 * κ) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    rwa [mul_assoc, hpow] at h1
  have hcast : ((1 + ∑ v ∈ H.coveringPairs p, (H.children v).card : ℕ) : ℝ) =
      1 + ∑ v ∈ H.coveringPairs p, ((H.children v).card : ℝ) := by
    push_cast
    rfl
  rw [hcast]
  linarith

/-- Complete insertion home-pair lookup (`main.tex:581-588`): runs `findCandidatePairs p H.root`
and scans the discovered set to select `home(p) = ⟨j*, r*⟩`, returning `(home(p), totalSteps)`. -/
noncomputable def findHome (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin) (hfW : fMin ≤ W)
    (hW : ∀ x y : V, dist x y ≤ W) (p : V) : FacilityPair V × ℕ :=
  let res := H.findCandidatePairs p H.root
  have hne : res.1.Nonempty := by
    rw [H.findCandidatePairs_root_eq hfMin hfW p]
    exact H.coveringPairs_nonempty hfMin hfW hW p
  (selectHomeFromCandidates p res.1 hne, res.2 + res.1.card)

/-- `findHome` returns the exact pair `H.home hfMin hfW hW p` in at most
`1 + numLogRadii * (2^(6κ) + 2^(2κ))` steps. -/
theorem findHome_spec (H : PairHierarchy F f fMin W) {κ : ℝ} (hκ : HasDoublingDim V κ)
    (hfMin : 0 < fMin) (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W) (p : V) :
    (H.findHome hfMin hfW hW p).1 = H.home hfMin hfW hW p ∧
      ((H.findHome hfMin hfW hW p).2 : ℝ) ≤
        1 + (numLogRadii fMin W : ℝ) * ((2 : ℝ) ^ (6 * κ) + (2 : ℝ) ^ (2 * κ)) := by
  have ⟨hcard, hsteps⟩ := H.findCandidatePairs_root_bounds hκ hfMin hfW p
  unfold findHome
  dsimp only
  refine ⟨?_, ?_⟩
  · exact H.selectHomeFromCandidates_eq_home hfMin hfW hW p _
      (H.findCandidatePairs_root_eq hfMin hfW p)
  · push_cast
    linarith

end CandidateSearch

section DynamicDataStructure

/-- The full structural invariant maintained by the annotated dependency tree `T_A`
(Section 3.2, `main.tex:546-560`). -/
structure DynInvariant (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W) (st : DynState V) : Prop where
  /-- Every active client maps to its exact home pair `H.home p`. -/
  home_eq : ∀ p ∈ st.clients, st.clientHome p = H.home hfMin hfW hW p
  /-- `n_v` equals the number of active clients directly assigned to `v`. -/
  nCount_eq : ∀ v ∈ H.pairs, st.nCount v = H.directCount hfMin hfW hW st.clients v
  /-- `y_v` equals the sum of `x_w` over all children `w` of `v`. -/
  yVal_eq : ∀ v ∈ H.pairs, st.yVal v = ∑ w ∈ H.children v, st.xVal w
  /-- `x_v` satisfies the bottom-up DP recurrence using `n_v` and `y_v`. -/
  xVal_eq : ∀ v ∈ H.pairs, st.xVal v =
    if 0 < st.nCount v then H.nodeCost v else min (H.nodeCost v) (st.yVal v)
  /-- `posChildren v` contains exactly those children `w` of `v` with `0 < x_w`. -/
  posChildren_eq : ∀ v ∈ H.pairs,
    st.posChildren v = (H.children v).filter fun w ↦ 0 < st.xVal w

/-- Under `DynInvariant`, `st.xVal v` equals the exact offline DP value
`H.dpCost (H.directCount st.clients) v` for every node `v ∈ H.pairs`. -/
theorem DynInvariant.xVal_eq_dpCost {H : PairHierarchy F f fMin W} {hfMin : 0 < fMin}
    {hfW : fMin ≤ W} {hW : ∀ x y : V, dist x y ≤ W} {st : DynState V}
    (hinv : H.DynInvariant hfMin hfW hW st) :
    ∀ v ∈ H.pairs, st.xVal v = H.dpCost (H.directCount hfMin hfW hW st.clients) v := by
  suffices h : ∀ k (v : FacilityPair V), v ∈ H.pairs → H.levelIdx v = k →
      st.xVal v = H.dpCost (H.directCount hfMin hfW hW st.clients) v from
    fun v hv ↦ h (H.levelIdx v) v hv rfl
  intro k
  induction k with
  | zero =>
    intro v hv h0
    rw [hinv.xVal_eq v hv, hinv.yVal_eq v hv, hinv.nCount_eq v hv, H.dpCost_eq _ hv,
      H.children_eq_empty_of_levelIdx_zero h0]
    simp
  | succ k ih =>
    intro v hv hk
    rw [hinv.xVal_eq v hv, hinv.yVal_eq v hv, hinv.nCount_eq v hv, H.dpCost_eq _ hv]
    have hsum : ∑ w ∈ H.children v, st.xVal w =
        ∑ w ∈ H.children v, H.dpCost (H.directCount hfMin hfW hW st.clients) w := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwP := (H.mem_children_iff.mp hw).1
      exact ih w hwP (by have := H.levelIdx_child_add_one hw; omega)
    rw [hsum]

/-- Initial empty dynamic state (`main.tex:563-564`): `C = ∅`, all `n_v, x_v, y_v = 0`,
`posChildren = ∅`. -/
noncomputable def initDynState (H : PairHierarchy F f fMin W) : DynState V :=
  { clients := ∅
    clientHome := fun _ ↦ H.root
    nCount := fun _ ↦ 0
    xVal := fun _ ↦ 0
    yVal := fun _ ↦ 0
    posChildren := fun _ ↦ ∅ }

/-- The initial dynamic state satisfies `DynInvariant`. -/
theorem initDynState_invariant (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin)
    (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W) (hf : ∀ j ∈ F, 0 < f j) :
    H.DynInvariant hfMin hfW hW H.initDynState := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact (Finset.notMem_empty _ hp).elim
  · intro v _
    simp [initDynState]
  · intro v _
    simp [initDynState]
  · intro v hv
    have hpos := H.nodeCost_pos hf hv
    simp [initDynState, min_eq_right (le_of_lt hpos)]
  · intro v _
    simp [initDynState]

/-- Single-node upward update at node `u`: recompute `x_u` from `(n_u, y_u)`, and if `u ≠ root`,
update `y_{parent u}` by `x_new - x_old` and maintain `posChildren (parent u)` in `O(1)` time. -/
noncomputable def updateNode (H : PairHierarchy F f fMin W) (st : DynState V)
    (u : FacilityPair V) : DynState V := by
  classical
  let xOld := st.xVal u
  let xNew := if 0 < st.nCount u then H.nodeCost u else min (H.nodeCost u) (st.yVal u)
  let xVal' := Function.update st.xVal u xNew
  exact if u = H.root then
    { st with xVal := xVal' }
  else
    let par := H.parent u
    let yVal' := Function.update st.yVal par (st.yVal par - xOld + xNew)
    let posPar' :=
      if 0 < xNew then insert u (st.posChildren par) else (st.posChildren par).erase u
    let posChildren' := Function.update st.posChildren par posPar'
    { st with xVal := xVal', yVal := yVal', posChildren := posChildren' }

/-- Auxiliary upward traversal updating `x`, `y`, and `posChildren` along `k + 1` nodes from `u`
to the root (`main.tex:570-573`). -/
noncomputable def updatePathAux (H : PairHierarchy F f fMin W) :
    ℕ → DynState V → FacilityPair V → DynState V × ℕ
  | 0, st, u => (H.updateNode st u, 1)
  | k + 1, st, u =>
    let st1 := H.updateNode st u
    let res := H.updatePathAux k st1 (H.parent u)
    (res.1, res.2 + 1)

/-- Upward path update starting at `u ∈ H.pairs` and walking to `H.root`, returning
`(updatedState, steps)`. -/
noncomputable def updatePath (H : PairHierarchy F f fMin W) (st : DynState V)
    (u : FacilityPair V) : DynState V × ℕ :=
  H.updatePathAux (maxLogRadius W - u.level).toNat st u

/-- Exact step count of `updatePathAux`. -/
private theorem updatePathAux_steps (H : PairHierarchy F f fMin W) (k : ℕ) (st : DynState V)
    (u : FacilityPair V) :
    (H.updatePathAux k st u).2 = k + 1 := by
  induction k generalizing st u with
  | zero => rfl
  | succ k ih =>
    simp only [updatePathAux]
    rw [ih]

/-- Loop invariant for upward path updates: `yVal` and `posChildren` are consistent everywhere,
and `xVal` satisfies the DP equation at every node `w ∈ H.pairs` that is NOT an ancestor of `u`. -/
private structure PartialInvariant (H : PairHierarchy F f fMin W) (st : DynState V)
    (u : FacilityPair V) : Prop where
  yVal_eq : ∀ w ∈ H.pairs, st.yVal w = ∑ c ∈ H.children w, st.xVal c
  posChildren_eq : ∀ w ∈ H.pairs,
    st.posChildren w = (H.children w).filter fun c ↦ 0 < st.xVal c
  xVal_eq_off : ∀ w ∈ H.pairs, ¬H.IsAncestor w u → st.xVal w =
    if 0 < st.nCount w then H.nodeCost w else min (H.nodeCost w) (st.yVal w)

/-- `updateNode` does not alter `clients`, `clientHome`, or `nCount`. -/
private theorem updateNode_preserves_base (H : PairHierarchy F f fMin W) (st : DynState V)
    (u : FacilityPair V) :
    (H.updateNode st u).clients = st.clients ∧
      (H.updateNode st u).clientHome = st.clientHome ∧
      (H.updateNode st u).nCount = st.nCount := by
  classical
  unfold updateNode
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

/-- Helper: updating `xVal` at a single node `u` shifts `∑ c ∈ children w, xVal c` iff
`w = H.parent u` (for `u ≠ H.root`), and leaves all other nodes' child sums unchanged. -/
private theorem updateNode_yVal_posChildren (H : PairHierarchy F f fMin W) {st : DynState V}
    {u : FacilityPair V} (hu : u ∈ H.pairs) (hpart : H.PartialInvariant st u) :
    (∀ w ∈ H.pairs, (H.updateNode st u).yVal w =
        ∑ c ∈ H.children w, (H.updateNode st u).xVal c) ∧
    (∀ w ∈ H.pairs, (H.updateNode st u).posChildren w =
        (H.children w).filter fun c ↦ 0 < (H.updateNode st u).xVal c) := by
  classical
  let xOld := st.xVal u
  let xNew := if 0 < st.nCount u then H.nodeCost u else min (H.nodeCost u) (st.yVal u)
  let xVal' := Function.update st.xVal u xNew
  by_cases hroot : u = H.root
  · have hu_not_child : ∀ w, u ∉ H.children w := by
      intro w hmem
      exact (H.mem_children_iff.mp hmem).2.1 hroot
    have hupd_eq : H.updateNode st u = { st with xVal := xVal' } := by
      unfold updateNode
      simp [hroot, xVal', xNew]
    rw [hupd_eq]
    constructor
    · intro w hw
      simp only
      rw [hpart.yVal_eq w hw]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hne : c ≠ u := fun h ↦ hu_not_child w (h ▸ hc)
      exact (Function.update_of_ne hne xNew st.xVal).symm
    · intro w hw
      simp only
      rw [hpart.posChildren_eq w hw]
      refine Finset.filter_congr fun c hc ↦ ?_
      have hne : c ≠ u := fun h ↦ hu_not_child w (h ▸ hc)
      simp only [xVal', Function.update_of_ne hne]
  · set par := H.parent u
    have hu_child_par : u ∈ H.children par := H.mem_children_iff.mpr ⟨hu, hroot, rfl⟩
    have hu_not_child_ne : ∀ w, w ≠ par → u ∉ H.children w := by
      intro w hwne hmem
      exact hwne (H.mem_children_iff.mp hmem).2.2.symm
    have hupd_eq : H.updateNode st u =
        { st with
          xVal := xVal'
          yVal := Function.update st.yVal par (st.yVal par - xOld + xNew)
          posChildren := Function.update st.posChildren par
            (if 0 < xNew then insert u (st.posChildren par)
             else (st.posChildren par).erase u) } := by
      unfold updateNode
      simp [hroot, xVal', xOld, xNew, par]
    rw [hupd_eq]
    constructor
    · intro w hw
      simp only
      by_cases hwpar : w = par
      · subst hwpar
        rw [Function.update_self, hpart.yVal_eq par hw]
        have hsum_old := Finset.add_sum_erase (H.children par) st.xVal hu_child_par
        have hsum_new := Finset.add_sum_erase (H.children par) xVal' hu_child_par
        have herase_eq : ∑ c ∈ (H.children par).erase u, xVal' c =
            ∑ c ∈ (H.children par).erase u, st.xVal c := by
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          exact Function.update_of_ne (Finset.ne_of_mem_erase hc) xNew st.xVal
        have hself : xVal' u = xNew := Function.update_self u xNew st.xVal
        linarith
      · rw [Function.update_of_ne hwpar, hpart.yVal_eq w hw]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hne : c ≠ u := fun h ↦ hu_not_child_ne w hwpar (h ▸ hc)
        exact (Function.update_of_ne hne xNew st.xVal).symm
    · intro w hw
      simp only
      by_cases hwpar : w = par
      · subst hwpar
        rw [Function.update_self, hpart.posChildren_eq par hw]
        ext c
        by_cases hcu : c = u
        · rw [hcu]
          have hself : xVal' u = xNew := Function.update_self u xNew st.xVal
          split_ifs with hpos
          · simp [hu_child_par, hself, hpos]
          · simp [hself, hpos]
        · have hne : xVal' c = st.xVal c := Function.update_of_ne hcu xNew st.xVal
          split_ifs <;> simp [hcu, hne]
      · rw [Function.update_of_ne hwpar, hpart.posChildren_eq w hw]
        refine Finset.filter_congr fun c hc ↦ ?_
        have hne : c ≠ u := fun h ↦ hu_not_child_ne w hwpar (h ▸ hc)
        simp only [xVal', Function.update_of_ne hne]

/-- Inductive preservation of `PartialInvariant` along `updatePathAux`, culminating in the full
`xVal` equation at every node in `H.pairs` upon reaching `H.root`. -/
private theorem updatePathAux_spec (H : PairHierarchy F f fMin W) (k : ℕ) :
    ∀ (st : DynState V) (u : FacilityPair V),
      u ∈ H.pairs → (maxLogRadius W - u.level).toNat = k → H.PartialInvariant st u →
      let st' := (H.updatePathAux k st u).1
      st'.clients = st.clients ∧
        st'.clientHome = st.clientHome ∧
        st'.nCount = st.nCount ∧
        (∀ w ∈ H.pairs, st'.yVal w = ∑ c ∈ H.children w, st'.xVal c) ∧
        (∀ w ∈ H.pairs, st'.posChildren w = (H.children w).filter fun c ↦ 0 < st'.xVal c) ∧
        (∀ w ∈ H.pairs, st'.xVal w =
          if 0 < st'.nCount w then H.nodeCost w else min (H.nodeCost w) (st'.yVal w)) := by
  classical
  induction k with
  | zero =>
    intro st u hu h0 hpart
    have hu_hi := (H.mem_pairs_iff.mp hu).2.1
    have hu_lev : u.level = maxLogRadius W := by omega
    have hu_root : u = H.root := H.eq_root_of_level_eq_max hu hu_lev
    have hbase := H.updateNode_preserves_base st u
    have ⟨hy, hpos⟩ := H.updateNode_yVal_posChildren hu hpart
    let xNew := if 0 < st.nCount u then H.nodeCost u else min (H.nodeCost u) (st.yVal u)
    have hupd_eq : H.updateNode st u = { st with xVal := Function.update st.xVal u xNew } := by
      unfold updateNode
      simp [hu_root, xNew]
    refine ⟨hbase.1, hbase.2.1, hbase.2.2, hy, hpos, ?_⟩
    intro w hw
    simp only [updatePathAux, hupd_eq]
    by_cases hwu : w = u
    · subst hwu
      simp [xNew]
    · rw [Function.update_of_ne hwu]
      have hnot_anc : ¬H.IsAncestor w u := by
        intro hanc
        have hle := hanc.level_le H
        have hwhi := (H.mem_pairs_iff.mp hw).2.1
        have hwlev : w.level = maxLogRadius W := by omega
        exact hwu ((H.eq_root_of_level_eq_max hw hwlev).trans hu_root.symm)
      exact hpart.xVal_eq_off w hw hnot_anc
  | succ k ih =>
    intro st u hu hk hpart
    have hu_hi := (H.mem_pairs_iff.mp hu).2.1
    have hu_lt : u.level < maxLogRadius W := by omega
    have hu_ne : u ≠ H.root := (H.ne_root_iff_level_lt_max hu).mpr hu_lt
    have hpar_mem : H.parent u ∈ H.pairs := H.parent_mem_pairs hu hu_ne
    have hpar_k : (maxLogRadius W - (H.parent u).level).toNat = k := by
      rw [H.parent_level]
      omega
    have hbase1 := H.updateNode_preserves_base st u
    have ⟨hy1, hpos1⟩ := H.updateNode_yVal_posChildren hu hpart
    let xNew := if 0 < st.nCount u then H.nodeCost u else min (H.nodeCost u) (st.yVal u)
    have hpart1 : H.PartialInvariant (H.updateNode st u) (H.parent u) := by
      refine ⟨hy1, hpos1, ?_⟩
      intro w hw hnot_anc_par
      have hupd_eq : H.updateNode st u =
          { st with
            xVal := Function.update st.xVal u xNew
            yVal := Function.update st.yVal (H.parent u) (st.yVal (H.parent u) - st.xVal u + xNew)
            posChildren := Function.update st.posChildren (H.parent u)
              (if 0 < xNew then insert u (st.posChildren (H.parent u))
               else (st.posChildren (H.parent u)).erase u) } := by
        unfold updateNode
        simp [hu_ne, xNew]
      have hw_ne_par : w ≠ H.parent u := by
        intro heq
        subst heq
        exact hnot_anc_par (H.isAncestor_refl hpar_mem)
      rw [hupd_eq]
      simp only [Function.update_of_ne hw_ne_par]
      by_cases hwu : w = u
      · subst hwu
        simp [xNew]
      · rw [Function.update_of_ne hwu]
        have hnot_anc_u : ¬H.IsAncestor w u := by
          intro hanc
          have hanc_par := H.isAncestor_parent hu hu_ne
          have hpar_le_w : (H.parent u).level ≤ w.level := by
            have := hanc.level_le H
            have hlt : u.level < w.level := by
              refine lt_of_le_of_ne this fun heq ↦ hwu ?_
              exact H.eq_of_isAncestor_same_level hanc (H.isAncestor_refl hu) heq.symm
            rw [H.parent_level]
            omega
          exact hnot_anc_par (H.isAncestor_of_isAncestor_of_level_le hanc_par hanc hpar_le_w)
        exact hpart.xVal_eq_off w hw hnot_anc_u
    have hrec := ih (H.updateNode st u) (H.parent u) hpar_mem hpar_k hpart1
    simp only [updatePathAux]
    exact ⟨hrec.1.trans hbase1.1, hrec.2.1.trans hbase1.2.1, hrec.2.2.1.trans hbase1.2.2,
      hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2⟩

/-- Cost query (`main.tex:566`, `thm:main`): returns `(x_root, 1)` in constant time (`1` step). -/
noncomputable def costQuery (H : PairHierarchy F f fMin W) (st : DynState V) : ℝ × ℕ :=
  (st.xVal H.root, 1)

/-- Cost query specification: runs in `1` step and returns a `40 * 2^(2κ)`-approximation to
`OPT(st.clients)`. -/
theorem costQuery_spec {hF : F.Nonempty}
    (H : PairHierarchy F f (minOpeningCost F hF f) W) {κ : ℝ}
    (hκ : HasDoublingDim V κ) (hf : ∀ j ∈ F, 0 < f j)
    (hfW : minOpeningCost F hF f ≤ W) (hW : ∀ x y : V, dist x y ≤ W)
    {st : DynState V} (hinv : H.DynInvariant (minOpeningCost_pos hF hf) hfW hW st) :
    let res := H.costQuery st
    res.2 = 1 ∧
      optCost F f (st.clients : Set V) ≤ res.1 ∧
      res.1 ≤ 40 * (2 : ℝ) ^ (2 * κ) * optCost F f (st.clients : Set V) := by
  have hfMin_pos := minOpeningCost_pos hF hf
  have hroot := H.root_mem_pairs hfMin_pos hfW
  have hx := hinv.xVal_eq_dpCost H.root hroot
  have happrox := H.dpCost_root_approx hκ hf hfW hW st.clients
  unfold costQuery
  dsimp only
  rw [hx]
  exact ⟨rfl, happrox.1, happrox.2⟩

/-- Solution query (`main.tex:532-539, 566`, `thm:main`): returns `(S, steps)` via fast
`positivechildren` top-down extraction from `H.root`. -/
noncomputable def solutionQuery (H : PairHierarchy F f fMin W) (st : DynState V) :
    Finset (FacilityPair V) × ℕ :=
  H.extractSolFast st.xVal st.posChildren H.root

/-- Solution query specification: returns an optimal restricted cover `S ⊆ H.pairs` (giving a
valid ball cover using `B(u.fac, 7 * 5^u.level)`) of cost `st.xVal H.root ≤ 40 * 2^(2κ) * OPT`
in at most `max 1 (S.card * numLogRadii fMin W)` steps (`O(s log(W / f_min))`). -/
theorem solutionQuery_spec {hF : F.Nonempty}
    (H : PairHierarchy F f (minOpeningCost F hF f) W) {κ : ℝ}
    (hκ : HasDoublingDim V κ) (hf : ∀ j ∈ F, 0 < f j)
    (hfW : minOpeningCost F hF f ≤ W) (hW : ∀ x y : V, dist x y ≤ W)
    {st : DynState V} (hinv : H.DynInvariant (minOpeningCost_pos hF hf) hfW hW st) :
    let res := H.solutionQuery st
    res.1 ⊆ H.pairs ∧
      (∀ p ∈ st.clients, ∃ u ∈ res.1,
        p ∈ Metric.closedBall u.fac (7 * (5 : ℝ) ^ u.level)) ∧
      (∑ u ∈ res.1, (f u.fac + 7 * (5 : ℝ) ^ u.level)) = st.xVal H.root ∧
      (∑ u ∈ res.1, (f u.fac + 7 * (5 : ℝ) ^ u.level)) ≤
        40 * (2 : ℝ) ^ (2 * κ) * optCost F f (st.clients : Set V) ∧
      res.2 ≤ max 1 (res.1.card * numLogRadii (minOpeningCost F hF f) W) := by
  have hfMin_pos := minOpeningCost_pos hF hf
  have hroot := H.root_mem_pairs hfMin_pos hfW
  have hspec := H.extractSolFast_spec hfMin_pos hfW hW hf st.clients st.xVal st.posChildren
    hinv.xVal_eq_dpCost hinv.posChildren_eq hroot
  have happrox := H.dpCost_root_approx hκ hf hfW hW st.clients
  have hx := hinv.xVal_eq_dpCost H.root hroot
  have hcost_eq : ∑ u ∈ (H.solutionQuery st).1, (f u.fac + 7 * (5 : ℝ) ^ u.level) =
      ∑ u ∈ (H.solutionQuery st).1, H.nodeCost u :=
    Finset.sum_congr rfl fun u _ ↦ (H.nodeCost_eq u).symm
  unfold solutionQuery at hcost_eq ⊢
  dsimp only
  refine ⟨H.subtree_root_eq_pairs ▸ hspec.1, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp_root : p ∈ H.area hfMin_pos hfW hW H.root := by
      rw [H.area_root_eq_univ hfMin_pos hfW hW]
      trivial
    obtain ⟨u, hu, hpu⟩ := hspec.2.1 p hp hp_root
    exact ⟨u, hu, H.lemma_area_contained_in_big_ball hfMin_pos hfW hW u hpu⟩
  · rw [hcost_eq, hspec.2.2.1]
  · rw [hcost_eq, hspec.2.2.1, hx]
    exact happrox.2
  · have hnn : 0 ≤ st.xVal H.root := hx ▸ H.dpCost_nonneg hf _ hroot
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [(hspec.2.2.2.1 h0.symm).2]
      exact le_max_left _ _
    · have h1 := (hspec.2.2.2.2 hpos).2
      have hlv : H.levelIdx H.root + 1 ≤ numLogRadii (minOpeningCost F hF f) W :=
        H.levelIdx_add_one_le_numLogRadii hfMin_pos hfW hroot
      exact le_trans (le_trans h1 (Nat.mul_le_mul_left _ hlv)) (le_max_right _ _)

/-- Client deletion (`main.tex:569-570`): looks up `v = st.clientHome p`, decrements `n_v`, and
updates the path from `v` up to `H.root`. No-op (in `1` step) if `p ∉ st.clients`. -/
noncomputable def deleteClient (H : PairHierarchy F f fMin W) (st : DynState V) (p : V) :
    DynState V × ℕ := by
  classical
  exact if p ∈ st.clients then
    let v := st.clientHome p
    let st0 : DynState V :=
      { st with
        clients := st.clients.erase p
        nCount := Function.update st.nCount v (st.nCount v - 1) }
    let res := H.updatePath st0 v
    (res.1, res.2 + 1)
  else (st, 1)

/-- Client deletion specification (`main.tex:569-570`): removes `p` from `st.clients`, preserves
`DynInvariant`, and takes at most `numLogRadii fMin W + 1` steps (`O(log(W / f_min))`). -/
theorem deleteClient_spec (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin) (hfW : fMin ≤ W)
    (hW : ∀ x y : V, dist x y ≤ W) {st : DynState V} (hinv : H.DynInvariant hfMin hfW hW st)
    (p : V) :
    let res := H.deleteClient st p
    (∀ q, q ∈ res.1.clients ↔ q ∈ st.clients ∧ q ≠ p) ∧
      H.DynInvariant hfMin hfW hW res.1 ∧
      res.2 ≤ numLogRadii fMin W + 1 := by
  classical
  by_cases hp : p ∈ st.clients
  · set v := st.clientHome p
    have hv_eq : v = H.home hfMin hfW hW p := hinv.home_eq p hp
    have hv_mem : v ∈ H.pairs := hv_eq ▸ (H.home_spec hfMin hfW hW p).1
    let st0 : DynState V :=
      { st with
        clients := st.clients.erase p
        nCount := Function.update st.nCount v (st.nCount v - 1) }
    have hpart0 : H.PartialInvariant st0 v := by
      refine ⟨hinv.yVal_eq, hinv.posChildren_eq, ?_⟩
      intro w hw hnot_anc
      have hw_ne : w ≠ v := by
        intro heq
        subst heq
        exact hnot_anc (H.isAncestor_refl hv_mem)
      simp only [st0, Function.update_of_ne hw_ne]
      exact hinv.xVal_eq w hw
    have hupd := H.updatePathAux_spec (maxLogRadius W - v.level).toNat st0 v hv_mem rfl hpart0
    have hsteps := H.updatePathAux_steps (maxLogRadius W - v.level).toNat st0 v
    have hdel : H.deleteClient st p =
        ((H.updatePathAux (maxLogRadius W - v.level).toNat st0 v).1,
          (H.updatePathAux (maxLogRadius W - v.level).toNat st0 v).2 + 1) := by
      unfold deleteClient updatePath
      simp [hp, v, st0]
    dsimp only
    rw [hdel]
    have hcl_iff : ∀ q, q ∈ (H.updatePathAux (maxLogRadius W - v.level).toNat st0 v).1.clients ↔
        q ∈ st.clients ∧ q ≠ p := by
      intro q
      rw [hupd.1]
      simp only [st0, Finset.mem_erase]
      tauto
    refine ⟨hcl_iff, ?_, ?_⟩
    · refine ⟨?_, ?_, hupd.2.2.2.1, hupd.2.2.2.2.2, hupd.2.2.2.2.1⟩
      · intro q hq
        dsimp only at hq ⊢
        rw [hupd.2.1]
        exact hinv.home_eq q ((hcl_iff q).mp hq).1
      · intro w hw
        dsimp only
        rw [hupd.2.2.1]
        have hn_old := hinv.nCount_eq w hw
        by_cases hwv : w = v
        · subst hwv
          have hdc := H.directCount_erase_self hfMin hfW hW hp hcl_iff
          rw [← hv_eq] at hdc
          rw [hdc]
          simp only [st0, Function.update_self, hn_old]
        · have hwne_h : w ≠ H.home hfMin hfW hW p := hv_eq ▸ hwv
          rw [H.directCount_erase_ne hfMin hfW hW hcl_iff hwne_h]
          simp only [st0, Function.update_of_ne hwv, hn_old]
    · dsimp only
      rw [hsteps]
      have hdep := H.depth_le_numLogRadii hfMin hfW hv_mem
      omega
  · have hdel : H.deleteClient st p = (st, 1) := by
      unfold deleteClient
      simp [hp]
    dsimp only
    rw [hdel]
    refine ⟨fun q ↦ ?_, hinv, ?_⟩
    · constructor
      · intro hq
        exact ⟨hq, fun heq ↦ hp (heq ▸ hq)⟩
      · exact fun h ↦ h.1
    · have hpos := numLogRadii_pos hfMin hfW
      omega

/-- Client insertion (`main.tex:572-597`): runs `findHome` to locate `v = home(p)`, inserts `p`
into `st.clients`, increments `n_v`, and updates the path from `v` up to `H.root`. No-op (in `1`
step) if `p ∈ st.clients`. -/
noncomputable def insertClient (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin) (hfW : fMin ≤ W)
    (hW : ∀ x y : V, dist x y ≤ W) (st : DynState V) (p : V) : DynState V × ℕ := by
  classical
  exact if p ∈ st.clients then (st, 1)
  else
    let found := H.findHome hfMin hfW hW p
    let v := found.1
    let st0 : DynState V :=
      { st with
        clients := insert p st.clients
        clientHome := Function.update st.clientHome p v
        nCount := Function.update st.nCount v (st.nCount v + 1) }
    let res := H.updatePath st0 v
    (res.1, found.2 + res.2 + 1)

/-- Client insertion specification (`main.tex:572-597`): adds `p` to `st.clients`, preserves
`DynInvariant`, and takes at most `5 * numLogRadii * 2^(6κ)` steps
(`O(2^(6κ) log(W / f_min))`). -/
theorem insertClient_spec (H : PairHierarchy F f fMin W) {κ : ℝ} (hκ : HasDoublingDim V κ)
    (hV : Nonempty V) (hfMin : 0 < fMin) (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W)
    {st : DynState V} (hinv : H.DynInvariant hfMin hfW hW st) (p : V) :
    let res := H.insertClient hfMin hfW hW st p
    (∀ q, q ∈ res.1.clients ↔ q = p ∨ q ∈ st.clients) ∧
      H.DynInvariant hfMin hfW hW res.1 ∧
      (res.2 : ℝ) ≤ 5 * (numLogRadii fMin W : ℝ) * (2 : ℝ) ^ (6 * κ) := by
  classical
  have hκ0 : 0 ≤ κ := hκ.nonneg hV
  have hpow2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * κ) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  have hpow6_ge2 : (2 : ℝ) ^ (2 * κ) ≤ (2 : ℝ) ^ (6 * κ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpow6_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * κ) := le_trans hpow2_ge1 hpow6_ge2
  have hnum_ge1 : (1 : ℝ) ≤ (numLogRadii fMin W : ℝ) := by
    exact_mod_cast numLogRadii_pos hfMin hfW
  by_cases hp : p ∈ st.clients
  · have hins : H.insertClient hfMin hfW hW st p = (st, 1) := by
      unfold insertClient
      simp [hp]
    dsimp only
    rw [hins]
    refine ⟨fun q ↦ ?_, hinv, ?_⟩
    · exact ⟨fun hq ↦ Or.inr hq, fun h ↦ h.elim (fun heq ↦ heq ▸ hp) id⟩
    · simp only [Nat.cast_one]
      nlinarith
  · have ⟨hv_eq, hfind_steps⟩ := H.findHome_spec hκ hfMin hfW hW p
    set v := (H.findHome hfMin hfW hW p).1
    have hv_mem : v ∈ H.pairs := hv_eq ▸ (H.home_spec hfMin hfW hW p).1
    let st0 : DynState V :=
      { st with
        clients := insert p st.clients
        clientHome := Function.update st.clientHome p v
        nCount := Function.update st.nCount v (st.nCount v + 1) }
    have hpart0 : H.PartialInvariant st0 v := by
      refine ⟨hinv.yVal_eq, hinv.posChildren_eq, ?_⟩
      intro w hw hnot_anc
      have hw_ne : w ≠ v := by
        intro heq
        subst heq
        exact hnot_anc (H.isAncestor_refl hv_mem)
      simp only [st0, Function.update_of_ne hw_ne]
      exact hinv.xVal_eq w hw
    have hupd := H.updatePathAux_spec (maxLogRadius W - v.level).toNat st0 v hv_mem rfl hpart0
    have hsteps := H.updatePathAux_steps (maxLogRadius W - v.level).toNat st0 v
    have hins : H.insertClient hfMin hfW hW st p =
        ((H.updatePathAux (maxLogRadius W - v.level).toNat st0 v).1,
          (H.findHome hfMin hfW hW p).2 +
            (H.updatePathAux (maxLogRadius W - v.level).toNat st0 v).2 + 1) := by
      unfold insertClient updatePath
      simp [hp, v, st0]
    dsimp only
    rw [hins]
    have hcl_iff : ∀ q, q ∈ (H.updatePathAux (maxLogRadius W - v.level).toNat st0 v).1.clients ↔
        q = p ∨ q ∈ st.clients := by
      intro q
      rw [hupd.1]
      simp only [st0, Finset.mem_insert]
    refine ⟨hcl_iff, ?_, ?_⟩
    · refine ⟨?_, ?_, hupd.2.2.2.1, hupd.2.2.2.2.2, hupd.2.2.2.2.1⟩
      · intro q hq
        dsimp only at hq ⊢
        rw [hupd.2.1]
        rcases (hcl_iff q).mp hq with rfl | hq_old
        · simp [st0, hv_eq]
        · have hq_ne : q ≠ p := fun heq ↦ hp (heq ▸ hq_old)
          simp only [st0, Function.update_of_ne hq_ne]
          exact hinv.home_eq q hq_old
      · intro w hw
        dsimp only
        rw [hupd.2.2.1]
        have hn_old := hinv.nCount_eq w hw
        by_cases hwv : w = v
        · subst hwv
          have hdc := H.directCount_insert_self hfMin hfW hW hp hcl_iff
          rw [← hv_eq] at hdc
          rw [hdc]
          simp only [st0, Function.update_self, hn_old]
        · have hwne_h : w ≠ H.home hfMin hfW hW p := hv_eq ▸ hwv
          rw [H.directCount_insert_ne hfMin hfW hW hcl_iff hwne_h]
          simp only [st0, Function.update_of_ne hwv, hn_old]
    · dsimp only
      rw [hsteps]
      have hdep : ((maxLogRadius W - v.level).toNat + 1 : ℝ) ≤ (numLogRadii fMin W : ℝ) := by
        exact_mod_cast H.depth_le_numLogRadii hfMin hfW hv_mem
      have hcast : (((H.findHome hfMin hfW hW p).2 +
          ((maxLogRadius W - v.level).toNat + 1) + 1 : ℕ) : ℝ) =
          ((H.findHome hfMin hfW hW p).2 : ℝ) +
            ((maxLogRadius W - v.level).toNat + 1 : ℝ) + 1 := by
        push_cast
        ring
      rw [hcast]
      nlinarith

/-- Process a single dynamic event (`insert p` or `delete p`), returning `(nextState, steps)`. -/
noncomputable def applyEvent (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin) (hfW : fMin ≤ W)
    (hW : ∀ x y : V, dist x y ≤ W) (st : DynState V) (ev : DynEvent V) : DynState V × ℕ :=
  match ev with
  | .insert p => H.insertClient hfMin hfW hW st p
  | .delete p => H.deleteClient st p

/-- Execute a sequence of dynamic events starting from `H.initDynState`, returning the resulting
state. -/
noncomputable def runEvents (H : PairHierarchy F f fMin W) (hfMin : 0 < fMin) (hfW : fMin ≤ W)
    (hW : ∀ x y : V, dist x y ≤ W) (events : List (DynEvent V)) : DynState V :=
  events.foldl (fun st ev ↦ (H.applyEvent hfMin hfW hW st ev).1) H.initDynState

/-- Every event step preserves `DynInvariant` and executes in worst-case time
`≤ 5 * numLogRadii * 2^(6κ)`. -/
theorem applyEvent_spec (H : PairHierarchy F f fMin W) {κ : ℝ} (hκ : HasDoublingDim V κ)
    (hV : Nonempty V) (hfMin : 0 < fMin) (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W)
    {st : DynState V} (hinv : H.DynInvariant hfMin hfW hW st) (ev : DynEvent V) :
    let res := H.applyEvent hfMin hfW hW st ev
    H.DynInvariant hfMin hfW hW res.1 ∧
      (res.2 : ℝ) ≤ 5 * (numLogRadii fMin W : ℝ) * (2 : ℝ) ^ (6 * κ) := by
  have hκ0 : 0 ≤ κ := hκ.nonneg hV
  have hpow6_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * κ) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  have hnum_ge1 : (1 : ℝ) ≤ (numLogRadii fMin W : ℝ) := by
    exact_mod_cast numLogRadii_pos hfMin hfW
  cases ev with
  | insert p =>
    have h := H.insertClient_spec hκ hV hfMin hfW hW hinv p
    exact ⟨h.2.1, h.2.2⟩
  | delete p =>
    have h := H.deleteClient_spec hfMin hfW hW hinv p
    have hcast : ((H.deleteClient st p).2 : ℝ) ≤ (numLogRadii fMin W : ℝ) + 1 := by
      exact_mod_cast h.2.2
    simp only [applyEvent]
    exact ⟨h.2.1, by nlinarith⟩

/-- After any finite sequence of dynamic arrival/departure events starting from `initDynState`,
`DynInvariant` holds and `st.clients = liveClients events`. -/
theorem runEvents_spec (H : PairHierarchy F f fMin W) {κ : ℝ} (hκ : HasDoublingDim V κ)
    (hV : Nonempty V) (hfMin : 0 < fMin) (hfW : fMin ≤ W) (hW : ∀ x y : V, dist x y ≤ W)
    (hf : ∀ j ∈ F, 0 < f j) (events : List (DynEvent V)) :
    (H.runEvents hfMin hfW hW events).clients = liveClients events ∧
      H.DynInvariant hfMin hfW hW (H.runEvents hfMin hfW hW events) := by
  classical
  have hfold : ∀ (evs : List (DynEvent V)) (st : DynState V) (C : Finset V),
      st.clients = C →
      H.DynInvariant hfMin hfW hW st →
      (evs.foldl (fun s ev ↦ (H.applyEvent hfMin hfW hW s ev).1) st).clients =
        evs.foldl (fun C ev ↦ match ev with | .insert p => insert p C | .delete p => C.erase p)
          C ∧
      H.DynInvariant hfMin hfW hW
        (evs.foldl (fun s ev ↦ (H.applyEvent hfMin hfW hW s ev).1) st) := by
    intro evs
    induction evs with
    | nil => intro st C hC hinv; exact ⟨hC, hinv⟩
    | cons ev rest ih =>
      intro st C hC hinv
      simp only [List.foldl_cons]
      cases ev with
      | insert p =>
        have h := H.insertClient_spec hκ hV hfMin hfW hW hinv p
        have hcl : (H.insertClient hfMin hfW hW st p).1.clients = insert p C := by
          ext q
          rw [h.1 q, Finset.mem_insert, hC]
        exact ih (H.insertClient hfMin hfW hW st p).1 (insert p C) hcl h.2.1
      | delete p =>
        have h := H.deleteClient_spec hfMin hfW hW hinv p
        have hcl : (H.deleteClient st p).1.clients = C.erase p := by
          ext q
          rw [h.1 q, Finset.mem_erase, hC]
          tauto
        exact ih (H.deleteClient st p).1 (C.erase p) hcl h.2.1
  have hinit := H.initDynState_invariant hfMin hfW hW hf
  have hres := hfold events H.initDynState ∅ rfl hinit
  unfold runEvents liveClients
  simpa using hres

end DynamicDataStructure

end PairHierarchy

/-- Summary of the dynamic clustering guarantees of Theorem 1 (`thm:main`, `main.tex:280-290`) with
logarithmic level bound `logBound` (`log_5(W / f_min) + 3` in general, or `7 * log(W / f_min)`
when `W ≥ 2 * f_min`): after any sequence of arrival/departure events, the data structure tracks
`liveClients events`, executes updates in `≤ 5 * 2^(6κ) * logBound` steps, answers cost queries
in `1` step within `[OPT, 40 * 2^(2κ) * OPT]`, and answers solution queries in
`≤ max 1 (s * logBound)` steps with a valid cover of cost `≤ 40 * 2^(2κ) * OPT`. -/
def DynamicGuarantees {V : Type u} [MetricSpace V] {F : Finset V} (hF : F.Nonempty)
    {f : V → ℝ} {W : ℝ} (H : PairHierarchy F f (minOpeningCost F hF f) W)
    (hf : ∀ j ∈ F, 0 < f j) (hfW : minOpeningCost F hF f ≤ W)
    (hW : ∀ x y : V, dist x y ≤ W) (κ logBound : ℝ) : Prop :=
  ∀ (events : List (DynEvent V)),
    let st := H.runEvents (minOpeningCost_pos hF hf) hfW hW events
    st.clients = liveClients events ∧
    (∀ ev : DynEvent V,
      ((H.applyEvent (minOpeningCost_pos hF hf) hfW hW st ev).2 : ℝ) ≤
        5 * (2 : ℝ) ^ (6 * κ) * logBound) ∧
    ((H.costQuery st).2 = 1 ∧
      optCost F f (liveClients events : Set V) ≤ (H.costQuery st).1 ∧
      (H.costQuery st).1 ≤
        40 * (2 : ℝ) ^ (2 * κ) * optCost F f (liveClients events : Set V)) ∧
    (let sol := H.solutionQuery st
     sol.1 ⊆ H.pairs ∧
     (∀ p ∈ liveClients events, ∃ u ∈ sol.1,
       p ∈ Metric.closedBall u.fac (7 * (5 : ℝ) ^ u.level)) ∧
     (∑ u ∈ sol.1, (f u.fac + 7 * (5 : ℝ) ^ u.level)) ≤
       40 * (2 : ℝ) ^ (2 * κ) * optCost F f (liveClients events : Set V) ∧
     (sol.2 : ℝ) ≤ max 1 ((sol.1.card : ℝ) * logBound))

/-- Characterization of `DynamicGuarantees`. -/
theorem dynamicGuarantees_iff {V : Type u} [MetricSpace V] {F : Finset V} (hF : F.Nonempty)
    {f : V → ℝ} {W : ℝ} {H : PairHierarchy F f (minOpeningCost F hF f) W}
    {hf : ∀ j ∈ F, 0 < f j} {hfW : minOpeningCost F hF f ≤ W}
    {hW : ∀ x y : V, dist x y ≤ W} {κ logBound : ℝ} :
    DynamicGuarantees hF H hf hfW hW κ logBound ↔
      ∀ (events : List (DynEvent V)),
        let st := H.runEvents (minOpeningCost_pos hF hf) hfW hW events
        st.clients = liveClients events ∧
        (∀ ev : DynEvent V,
          ((H.applyEvent (minOpeningCost_pos hF hf) hfW hW st ev).2 : ℝ) ≤
            5 * (2 : ℝ) ^ (6 * κ) * logBound) ∧
        ((H.costQuery st).2 = 1 ∧
          optCost F f (liveClients events : Set V) ≤ (H.costQuery st).1 ∧
          (H.costQuery st).1 ≤
            40 * (2 : ℝ) ^ (2 * κ) * optCost F f (liveClients events : Set V)) ∧
        (let sol := H.solutionQuery st
         sol.1 ⊆ H.pairs ∧
         (∀ p ∈ liveClients events, ∃ u ∈ sol.1,
           p ∈ Metric.closedBall u.fac (7 * (5 : ℝ) ^ u.level)) ∧
         (∑ u ∈ sol.1, (f u.fac + 7 * (5 : ℝ) ^ u.level)) ≤
           40 * (2 : ℝ) ^ (2 * κ) * optCost F f (liveClients events : Set V) ∧
         (sol.2 : ℝ) ≤ max 1 ((sol.1.card : ℝ) * logBound)) :=
  Iff.rfl

private theorem thm_main_of_logBound {V : Type u} [MetricSpace V] {κ : ℝ}
    (hκ : HasDoublingDim V κ) {F : Finset V} (hF : F.Nonempty) {f : V → ℝ} {W logBound : ℝ}
    (hf : ∀ j ∈ F, 0 < f j) (hfW : minOpeningCost F hF f ≤ W)
    (hW : ∀ x y : V, dist x y ≤ W)
    (hlog : (numLogRadii (minOpeningCost F hF f) W : ℝ) ≤ logBound) :
    ∃ (H : PairHierarchy F f (minOpeningCost F hF f) W),
      DynamicGuarantees hF H hf hfW hW κ logBound := by
  let H := buildPairHierarchy hF hf hfW hW
  have hfMin_pos := minOpeningCost_pos hF hf
  have hV : Nonempty V := by
    obtain ⟨j, _⟩ := hF
    exact ⟨j⟩
  refine ⟨H, fun events ↦ ?_⟩
  have ⟨hcl, hinv⟩ := H.runEvents_spec hκ hV hfMin_pos hfW hW hf events
  have hcost := H.costQuery_spec hκ hf hfW hW hinv
  have hsol := H.solutionQuery_spec hκ hf hfW hW hinv
  dsimp only
  refine ⟨hcl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ev
    have hev := (H.applyEvent_spec hκ hV hfMin_pos hfW hW hinv ev).2
    have hpow_nn : (0 : ℝ) ≤ 5 * (2 : ℝ) ^ (6 * κ) := by positivity
    have hmul : 5 * (2 : ℝ) ^ (6 * κ) * (numLogRadii (minOpeningCost F hF f) W : ℝ) ≤
        5 * (2 : ℝ) ^ (6 * κ) * logBound :=
      mul_le_mul_of_nonneg_left hlog hpow_nn
    linarith
  · rw [← hcl]
    exact hcost
  · exact hsol.1
  · rw [← hcl]
    exact hsol.2.1
  · rw [← hcl]
    exact hsol.2.2.2.1
  · have hcast : ((H.solutionQuery (H.runEvents hfMin_pos hfW hW events)).2 : ℝ) ≤
        max 1 (((H.solutionQuery (H.runEvents hfMin_pos hfW hW events)).1.card : ℝ) *
          (numLogRadii (minOpeningCost F hF f) W : ℝ)) := by
      exact_mod_cast hsol.2.2.2.2
    have hmul : ((H.solutionQuery (H.runEvents hfMin_pos hfW hW events)).1.card : ℝ) *
        (numLogRadii (minOpeningCost F hF f) W : ℝ) ≤
        ((H.solutionQuery (H.runEvents hfMin_pos hfW hW events)).1.card : ℝ) * logBound :=
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    exact le_trans hcast (max_le_max_left 1 hmul)

/-- **Theorem 1 (`thm:main`, `main.tex:280-290`)**:
For any metric space `(V, d)` of doubling dimension `κ`, diameter upper bound `W`, and finite
nonempty facility set `F ⊆ V` with positive opening costs `f_j` (`f_min ≤ W`), there exists a
dynamic sum-of-radii clustering algorithm (`PairHierarchy` + `DynState` operations) satisfying
`DynamicGuarantees` with `logBound = log_5(W / f_min) + 3`:
1. The maintained live client set matches `liveClients events`.
2. Every update (`insert` or `delete`) takes worst-case time at most
   `5 * 2^(6κ) * (log_5(W / f_min) + 3)` (`O(2^(6κ) log(W / f_min))`).
3. A cost query runs in constant time (`1` step) and returns a value in
   `[OPT(C), 40 * 2^(2κ) * OPT(C)]`.
4. A solution query runs in time at most `max 1 (s * (log_5(W / f_min) + 3))`
   (`O(s log(W / f_min))`, where `s` is the output size) and outputs a valid covering solution of
   cost at most `40 * 2^(2κ) * OPT(C)`. -/
theorem thm_main {V : Type u} [MetricSpace V] {κ : ℝ} (hκ : HasDoublingDim V κ)
    {F : Finset V} (hF : F.Nonempty) {f : V → ℝ} {W : ℝ}
    (hf : ∀ j ∈ F, 0 < f j) (hfW : minOpeningCost F hF f ≤ W)
    (hW : ∀ x y : V, dist x y ≤ W) :
    ∃ (H : PairHierarchy F f (minOpeningCost F hF f) W),
      DynamicGuarantees hF H hf hfW hW κ (Real.logb 5 (W / minOpeningCost F hF f) + 3) :=
  thm_main_of_logBound hκ hF hf hfW hW
    (numLogRadii_le_logb_add_three (minOpeningCost_pos hF hf) hfW)

/-- Multiplicative-`log` form of Theorem 1 (`thm:main`) when `W ≥ 2 * f_min`:
update time `≤ 35 * 2^(6κ) * log(W / f_min)` and solution query time
`≤ max 1 (7 * s * log(W / f_min))`. -/
theorem thm_main_log {V : Type u} [MetricSpace V] {κ : ℝ} (hκ : HasDoublingDim V κ)
    {F : Finset V} (hF : F.Nonempty) {f : V → ℝ} {W : ℝ}
    (hf : ∀ j ∈ F, 0 < f j) (h2fW : 2 * minOpeningCost F hF f ≤ W)
    (hW : ∀ x y : V, dist x y ≤ W) :
    ∃ (H : PairHierarchy F f (minOpeningCost F hF f) W),
      DynamicGuarantees hF H hf
        (by linarith [minOpeningCost_pos hF hf]) hW κ
        (7 * Real.log (W / minOpeningCost F hF f)) :=
  thm_main_of_logBound hκ hF hf (by linarith [minOpeningCost_pos hF hf]) hW
    (numLogRadii_le_seven_mul_log (minOpeningCost_pos hF hf) h2fW)

/-- Specialization of Theorem 1 (`thm:main`) using `W = Metric.diam (Set.univ : Set V)` directly
for a bounded metric space. -/
theorem thm_main_diam {V : Type u} [MetricSpace V] {κ : ℝ} (hκ : HasDoublingDim V κ)
    (hbdd : Bornology.IsBounded (Set.univ : Set V))
    {F : Finset V} (hF : F.Nonempty) {f : V → ℝ}
    (hf : ∀ j ∈ F, 0 < f j)
    (hfW : minOpeningCost F hF f ≤ Metric.diam (Set.univ : Set V)) :
    ∃ (H : PairHierarchy F f (minOpeningCost F hF f) (Metric.diam (Set.univ : Set V))),
      DynamicGuarantees hF H hf hfW
        (fun x y ↦ Metric.dist_le_diam_of_mem hbdd (Set.mem_univ x) (Set.mem_univ y)) κ
        (Real.logb 5 (Metric.diam (Set.univ : Set V) / minOpeningCost F hF f) + 3) :=
  thm_main hκ hF hf hfW
    (fun x y ↦ Metric.dist_le_diam_of_mem hbdd (Set.mem_univ x) (Set.mem_univ y))

end Papers.arxiv_1707_02577

end
