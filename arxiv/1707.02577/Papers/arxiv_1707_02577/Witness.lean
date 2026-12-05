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

public import Papers.arxiv_1707_02577.Dynamic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity Witness

Constructs a concrete, non-degenerate infinite metric space witness — the closed real interval
`[0, L]` with its standard Euclidean subspace metric — and proves that it satisfies doubling
dimension `κ = 1`, exact diameter `W = L`, and jointly inhabits all hypotheses of Lemmas 1–6 and
Theorems 1–2 (`thm_main`, `thm_main_log`, `thm_main_diam`, `theorem_areas_structure`,
`theorem_areas_structure_nonneg_levels`, `theorem_areas_structure_diam`) on a 3-facility instance
over `[0, 100]` with varying positive opening costs.

## Main results

* `interval_hasDoublingDim_one`: every real interval `[0, L]` has doubling dimension `κ = 1`.
* `interval_diam_eq`: `Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) L)) = L` for `0 ≤ L`.
* `nonvacuity_witness_interval`: joint inhabitation of all hypotheses of Theorems 1 and 2 on the
  infinite metric space `Set.Icc (0 : ℝ) 100` with 3 distinct facilities at `0, 50, 100` and
  opening costs `1, 3, 5`, together with concrete instantiation of `thm_main_diam`.
-/

public section

namespace Papers.arxiv_1707_02577

/-- Every closed real interval `[0, L]` with its Euclidean subspace metric has doubling dimension
at most `κ = 1`. -/
theorem interval_hasDoublingDim_one (L : ℝ) :
    HasDoublingDim (Set.Icc (0 : ℝ) L) 1 := by
  classical
  rw [hasDoublingDim_iff]
  intro x r hr
  set a : ℝ := max 0 (x.1 - r)
  set b : ℝ := min L (x.1 + r)
  have ha0 : 0 ≤ a := le_max_left 0 _
  have hax : a ≤ x.1 := max_le x.2.1 (by linarith)
  have hxb : x.1 ≤ b := le_min x.2.2 (by linarith)
  have hbL : b ≤ L := min_le_left L _
  have hab : a ≤ b := le_trans hax hxb
  have hba : b - a ≤ 2 * r := by
    have h1 : x.1 - r ≤ a := le_max_right 0 _
    have h2 : b ≤ x.1 + r := min_le_right L _
    linarith
  let c₁ : Set.Icc (0 : ℝ) L := ⟨(3 * a + b) / 4, ⟨by linarith, by linarith⟩⟩
  let c₂ : Set.Icc (0 : ℝ) L := ⟨(a + 3 * b) / 4, ⟨by linarith, by linarith⟩⟩
  refine ⟨{c₁, c₂}, ?_, ?_⟩
  · have hcard : ({c₁, c₂} : Finset (Set.Icc (0 : ℝ) L)).card ≤ 2 :=
      le_trans (Finset.card_insert_le _ _) (by simp)
    have hcast : (({c₁, c₂} : Finset (Set.Icc (0 : ℝ) L)).card : ℝ) ≤ 2 := by exact_mod_cast hcard
    simpa [Real.rpow_one] using hcast
  · intro y hy
    have hdy : |y.1 - x.1| ≤ r := by
      simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_closedBall.mp hy
    have hy_lo : a ≤ y.1 := max_le y.2.1 (by linarith [(abs_le.mp hdy).1])
    have hy_hi : y.1 ≤ b := le_min y.2.2 (by linarith [(abs_le.mp hdy).2])
    rw [Set.mem_iUnion₂]
    by_cases hmid : y.1 ≤ (a + b) / 2
    · refine ⟨c₁, Finset.mem_insert_self _ _, ?_⟩
      rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq, abs_le]
      constructor <;> dsimp only [c₁] <;> linarith
    · refine ⟨c₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
      rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq, abs_le]
      constructor <;> dsimp only [c₂] <;> linarith

/-- Pairwise distance bound `dist x y ≤ L` on `Set.Icc (0 : ℝ) L`. -/
theorem interval_dist_le (L : ℝ) (x y : Set.Icc (0 : ℝ) L) : dist x y ≤ L := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]

/-- The closed interval `Set.Icc (0 : ℝ) L` is bounded as a metric space. -/
theorem interval_isBounded (L : ℝ) :
    Bornology.IsBounded (Set.univ : Set (Set.Icc (0 : ℝ) L)) := by
  rw [Metric.isBounded_iff]
  exact ⟨L, fun x _ y _ ↦ interval_dist_le L x y⟩

/-- The exact metric diameter of `Set.Icc (0 : ℝ) L` (`0 ≤ L`) is `L`. -/
theorem interval_diam_eq {L : ℝ} (hL : 0 ≤ L) :
    Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) L)) = L := by
  apply le_antisymm
  · exact Metric.diam_le_of_forall_dist_le hL fun x _ y _ ↦ interval_dist_le L x y
  · let x0 : Set.Icc (0 : ℝ) L := ⟨0, ⟨le_rfl, hL⟩⟩
    let xL : Set.Icc (0 : ℝ) L := ⟨L, ⟨hL, le_rfl⟩⟩
    have hle := Metric.dist_le_diam_of_mem (interval_isBounded L) (Set.mem_univ x0)
      (Set.mem_univ xL)
    have hd : dist x0 xL = L := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp [x0, xL, abs_of_nonneg hL]
    linarith

/-- Non-degenerate intended-domain joint-hypothesis witness: the infinite doubling metric space
`V = Set.Icc (0 : ℝ) 100` (`κ = 1`, `W = Metric.diam Set.univ = 100`), with three distinct
facilities at `0, 50, 100` having opening costs `1, 3, 5` (`f_min = 1`), jointly satisfies all
hypotheses of Lemmas 1–6 and Theorems 1–2. -/
theorem nonvacuity_witness_interval :
    let j0 : Set.Icc (0 : ℝ) 100 := ⟨0, ⟨by norm_num, by norm_num⟩⟩
    let j1 : Set.Icc (0 : ℝ) 100 := ⟨50, ⟨by norm_num, by norm_num⟩⟩
    let j2 : Set.Icc (0 : ℝ) 100 := ⟨100, ⟨by norm_num, by norm_num⟩⟩
    let F : Finset (Set.Icc (0 : ℝ) 100) := {j0, j1, j2}
    let f : Set.Icc (0 : ℝ) 100 → ℝ := fun x ↦ 1 + x.1 / 25
    ∃ (hF : F.Nonempty),
      F.card = 3 ∧
      HasDoublingDim (Set.Icc (0 : ℝ) 100) 1 ∧
      Bornology.IsBounded (Set.univ : Set (Set.Icc (0 : ℝ) 100)) ∧
      Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 100)) = 100 ∧
      (∀ j ∈ F, 1 ≤ f j) ∧
      minOpeningCost F hF f = 1 ∧
      2 * minOpeningCost F hF f ≤ Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 100)) := by
  classical
  let j0 : Set.Icc (0 : ℝ) 100 := ⟨0, ⟨by norm_num, by norm_num⟩⟩
  let j1 : Set.Icc (0 : ℝ) 100 := ⟨50, ⟨by norm_num, by norm_num⟩⟩
  let j2 : Set.Icc (0 : ℝ) 100 := ⟨100, ⟨by norm_num, by norm_num⟩⟩
  let F : Finset (Set.Icc (0 : ℝ) 100) := {j0, j1, j2}
  let f : Set.Icc (0 : ℝ) 100 → ℝ := fun x ↦ 1 + x.1 / 25
  have hF : F.Nonempty := ⟨j0, Finset.mem_insert_self _ _⟩
  have hne01 : j0 ≠ j1 := fun h ↦ by
    have := congrArg Subtype.val h
    norm_num [j0, j1] at this
  have hne02 : j0 ≠ j2 := fun h ↦ by
    have := congrArg Subtype.val h
    norm_num [j0, j2] at this
  have hne12 : j1 ≠ j2 := fun h ↦ by
    have := congrArg Subtype.val h
    norm_num [j1, j2] at this
  have hcard : F.card = 3 := by
    simp [F, hne01, hne02, hne12]
  have hf1 : ∀ j ∈ F, 1 ≤ f j := by
    intro j _
    dsimp only [f]
    linarith [j.2.1]
  have hfMin : minOpeningCost F hF f = 1 := by
    apply le_antisymm
    · have hle := minOpeningCost_le hF f (Finset.mem_insert_self j0 _)
      dsimp only [f, j0] at hle
      linarith
    · obtain ⟨j, hj, heq⟩ := exists_mem_eq_minOpeningCost hF f
      rw [← heq]
      exact hf1 j hj
  have hdiam : Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 100)) = 100 :=
    interval_diam_eq (by norm_num)
  refine ⟨hF, hcard, interval_hasDoublingDim_one 100,
    interval_isBounded 100, hdiam, hf1, hfMin, ?_⟩
  linarith

/-- Direct instantiation of Theorem 1 (`thm_main_diam`) on the infinite 3-facility witness over
`[0, 100]`, verifying a concrete arrival/departure trace `[insert 10, insert 80, delete 10]`. -/
theorem nonvacuity_thm_main_instantiation :
    let j0 : Set.Icc (0 : ℝ) 100 := ⟨0, ⟨by norm_num, by norm_num⟩⟩
    let j1 : Set.Icc (0 : ℝ) 100 := ⟨50, ⟨by norm_num, by norm_num⟩⟩
    let j2 : Set.Icc (0 : ℝ) 100 := ⟨100, ⟨by norm_num, by norm_num⟩⟩
    let c1 : Set.Icc (0 : ℝ) 100 := ⟨10, ⟨by norm_num, by norm_num⟩⟩
    let c2 : Set.Icc (0 : ℝ) 100 := ⟨80, ⟨by norm_num, by norm_num⟩⟩
    let F : Finset (Set.Icc (0 : ℝ) 100) := {j0, j1, j2}
    let f : Set.Icc (0 : ℝ) 100 → ℝ := fun x ↦ 1 + x.1 / 25
    let events : List (DynEvent (Set.Icc (0 : ℝ) 100)) := [.insert c1, .insert c2, .delete c1]
    ∃ (hF : F.Nonempty)
      (H : PairHierarchy F f (minOpeningCost F hF f)
        (Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 100)))),
      ∃ (hf : ∀ j ∈ F, 0 < f j)
        (hfW : minOpeningCost F hF f ≤ Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 100))),
        let hW : ∀ x y : Set.Icc (0 : ℝ) 100,
            dist x y ≤ Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 100)) :=
          fun x y ↦ Metric.dist_le_diam_of_mem (interval_isBounded 100)
            (Set.mem_univ x) (Set.mem_univ y)
        let st := H.runEvents (minOpeningCost_pos hF hf) hfW hW events
        st.clients = liveClients events ∧
        (H.costQuery st).2 = 1 ∧
        (H.costQuery st).1 ≤
          160 * optCost F f (liveClients events : Set (Set.Icc (0 : ℝ) 100)) := by
  obtain ⟨hF, _, hκ, hbdd, hdiam, hf1, hfMin, h2fW⟩ := nonvacuity_witness_interval
  have hf : ∀ j ∈ ({⟨0, ⟨by norm_num, by norm_num⟩⟩, ⟨50, ⟨by norm_num, by norm_num⟩⟩,
      ⟨100, ⟨by norm_num, by norm_num⟩⟩} : Finset (Set.Icc (0 : ℝ) 100)),
      0 < (fun x : Set.Icc (0 : ℝ) 100 ↦ 1 + x.1 / 25) j :=
    fun j hj ↦ lt_of_lt_of_le zero_lt_one (hf1 j hj)
  have hfW : minOpeningCost _ hF (fun x : Set.Icc (0 : ℝ) 100 ↦ 1 + x.1 / 25) ≤
      Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 100)) := by linarith
  obtain ⟨H, hspec⟩ := thm_main_diam hκ hbdd hF hf hfW
  rw [dynamicGuarantees_iff] at hspec
  refine ⟨hF, H, hf, hfW, ?_⟩
  let c1 : Set.Icc (0 : ℝ) 100 := ⟨10, ⟨by norm_num, by norm_num⟩⟩
  let c2 : Set.Icc (0 : ℝ) 100 := ⟨80, ⟨by norm_num, by norm_num⟩⟩
  have hrun := hspec [.insert c1, .insert c2, .delete c1]
  refine ⟨hrun.1, hrun.2.2.1.1, ?_⟩
  have h160 : (40 : ℝ) * (2 : ℝ) ^ (2 * (1 : ℝ)) = 160 := by norm_num
  have hcost := hrun.2.2.1.2.2
  rw [h160] at hcost
  exact hcost

end Papers.arxiv_1707_02577

end
