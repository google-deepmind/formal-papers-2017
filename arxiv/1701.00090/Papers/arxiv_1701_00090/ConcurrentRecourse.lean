module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Shang, Felix T. S. Chan, Stephen Karungaru,
   Kenji Terada, Zuren Feng, and Liangjun Ke, "Two-stage robust optimization for orienteering
   problem with stochastic weights", arXiv:1701.00090 (v1), https://arxiv.org/abs/1701.00090.
   Original paper copyright (c) 2016–2017 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1701_00090.Deterministic

/-!
# Recourse-Concurrent MILP, Suffix Cancellation, and Backward Checking

Formalization of Section 3.2 of Ke Shang, Felix T. S. Chan, Stephen Karungaru, Kenji Terada, Zuren
Feng, and Liangjun Ke, *Two-stage robust optimization for orienteering problem with stochastic
weights* (`2ro.tex`, `arXiv:1701.00090v1`): `Recourse-Concurrent`
(`\label{eq:rc}`, `\eqref{2rm2:1}`, `\eqref{2rm2:2}`, `\eqref{2rm2:4}`–`\eqref{2rm2:6}`), suffix
cancellation, repaired Backward Checking equivalence, weight antitonicity, and 2D Euclidean
counterexamples for Algorithm 2 (`\label{algorithm:2}`).

## Main declarations

- **MILP (`\label{eq:rc}`)**: `Orienteering.offDiagOutSum`, `Orienteering.offDiagInSum`,
  `Orienteering.IsRCFeasible`, `Orienteering.IsRCFeasible.out_sum_le_one`,
  `Orienteering.IsRCFeasible.in_sum_le_one`, `Orienteering.IsRCFeasible.mono_weight`,
  `Orienteering.finite_isRCFeasible_y`, `Orienteering.rcObj`, `Orienteering.rcValue`,
  `Orienteering.IsRCOptimal`, `Orienteering.IsRCOptimal.rcObj_eq_rcValue`,
  `Orienteering.exists_isRCOptimal_of_nonempty`.
- **Suffix cancellation**: `Orienteering.suffixCancelFlow`, `Orienteering.suffixCancelFlow_zero`,
  `Orienteering.suffixCancelFlow_succ_length`, `Orienteering.isBinary_suffixCancelFlow`,
  `Orienteering.suffixCancelFlow_le_tourArcFlow`, `Orienteering.suffixCancelFlow_flow_subpath`,
  `Orienteering.rcObj_suffixCancelFlow`, `Orienteering.rcLength_suffixCancelFlow_of_pos_le`,
  `Orienteering.exists_eq_suffixCancelFlow_of_isRCFeasible`.
- **Backward Checking (`\label{algorithm:2}`)**: `Orienteering.backwardCheckingIndex`,
  `Orienteering.repairedBackwardCheckingRecourse`, `Orienteering.literalBackwardCheckingRecourse`,
  `Orienteering.rcValue_eq_repairedBackwardCheckingRecourse`,
  `Orienteering.rcValue_eq_literalBackwardCheckingRecourse_of_ge`,
  `Orienteering.rcValue_antitone_weight`,
  `Orienteering.exists_rcValue_ne_literalBackwardChecking_fin2`,
  `Orienteering.exists_rcValue_ne_literalBackwardChecking_fin1`.

## Source correspondence

- Section 3.2 (`\label{eq:rc}`, `\eqref{2rm2:1}`, `\eqref{2rm2:2}`,
  `\eqref{2rm2:4}`–`\eqref{2rm2:6}`): `Orienteering.IsRCFeasible`, `Orienteering.rcObj`,
  `Orienteering.rcValue`, `Orienteering.IsRCOptimal`, `Orienteering.exists_isRCOptimal_of_nonempty`,
  `Orienteering.suffixCancelFlow`, `Orienteering.exists_eq_suffixCancelFlow_of_isRCFeasible`.
- Section 3.2 (`\label{algorithm:2}`): `Orienteering.backwardCheckingIndex`,
  `Orienteering.repairedBackwardCheckingRecourse`, `Orienteering.literalBackwardCheckingRecourse`,
  `Orienteering.rcValue_eq_repairedBackwardCheckingRecourse`,
  `Orienteering.rcValue_eq_literalBackwardCheckingRecourse_of_ge`,
  `Orienteering.rcValue_antitone_weight`.

-/

@[expose] public section

namespace Papers.arxiv_1701_00090.Orienteering

open PaperLib

section OffDiagSums

/-- Off-diagonal outgoing flow sum `∑_{k ∈ N^+ \ {a}} y_{a k}`. -/
noncomputable def offDiagOutSum {N : Type*} [Fintype N] (y : Option N → Option N → ℝ)
    (a : Option N) : ℝ :=
  ∑ k : Option N, @ite ℝ (k = a) (Classical.propDecidable _) 0 (y a k)
lemma offDiagOutSum_def {N : Type*} [Fintype N] (y : Option N → Option N → ℝ) (a : Option N) :
    offDiagOutSum y a =
      ∑ k : Option N, @ite ℝ (k = a) (Classical.propDecidable _) 0 (y a k) := rfl

/-- Off-diagonal incoming flow sum `∑_{i ∈ N^+ \ {a}} y_{i a}`. -/
noncomputable def offDiagInSum {N : Type*} [Fintype N] (y : Option N → Option N → ℝ)
    (a : Option N) : ℝ :=
  ∑ i : Option N, @ite ℝ (i = a) (Classical.propDecidable _) 0 (y i a)
lemma offDiagInSum_def {N : Type*} [Fintype N] (y : Option N → Option N → ℝ) (a : Option N) :
    offDiagInSum y a =
      ∑ i : Option N, @ite ℝ (i = a) (Classical.propDecidable _) 0 (y i a) := rfl

@[simp] lemma offDiagOutSum_eq_sum_of_diag_zero {N : Type*} [Fintype N]
    {y : Option N → Option N → ℝ} (hdiag : ∀ a, y a a = 0) (a : Option N) :
    offDiagOutSum y a = ∑ k : Option N, y a k :=
  Finset.sum_congr rfl fun k _ ↦ by split_ifs with hk <;> [rw [hk, hdiag a]; rfl]
@[simp] lemma offDiagInSum_eq_sum_of_diag_zero {N : Type*} [Fintype N]
    {y : Option N → Option N → ℝ} (hdiag : ∀ a, y a a = 0) (a : Option N) :
    offDiagInSum y a = ∑ i : Option N, y i a :=
  Finset.sum_congr rfl fun i _ ↦ by split_ifs with hi <;> [rw [hi, hdiag a]; rfl]
lemma offDiagOutSum_zero {N : Type*} [Fintype N] (a : Option N) :
    offDiagOutSum (0 : Option N → Option N → ℝ) a = 0 := by simp
lemma offDiagInSum_zero {N : Type*} [Fintype N] (a : Option N) :
    offDiagInSum (0 : Option N → Option N → ℝ) a = 0 := by simp

end OffDiagSums

section RecourseConcurrent

/-- Feasibility predicate for `Recourse-Concurrent`. -/
def IsRCFeasible {N : Type*} [Fintype N] (dBar d : Option N → Option N → ℝ) (L : ℝ)
    (x y : Option N → Option N → ℝ) : Prop :=
  (∀ a b : Option N, Optimization.IsBinary (y a b)) ∧ (∀ a : Option N, y a a = 0) ∧
  (∀ a b : Option N, y a b ≤ x a b) ∧
  (∀ j : N, offDiagInSum y (some j) ≤ offDiagOutSum y (some j)) ∧
  tourArcWeightSum d x - tourArcWeightSum d y +
    ∑ j : N, (offDiagOutSum y (some j) - offDiagInSum y (some j)) * dBar (some j) none ≤ L
lemma isRCFeasible_def {N : Type*} [Fintype N] (dBar d : Option N → Option N → ℝ) (L : ℝ)
    (x y : Option N → Option N → ℝ) : IsRCFeasible dBar d L x y =
      ((∀ a b : Option N, Optimization.IsBinary (y a b)) ∧ (∀ a : Option N, y a a = 0) ∧
        (∀ a b : Option N, y a b ≤ x a b) ∧
        (∀ j : N, offDiagInSum y (some j) ≤ offDiagOutSum y (some j)) ∧
        tourArcWeightSum d x - tourArcWeightSum d y + ∑ j : N,
          (offDiagOutSum y (some j) - offDiagInSum y (some j)) * dBar (some j) none ≤ L) := rfl
section RCProjections
variable {N : Type*} [Fintype N] {dBar d : Option N → Option N → ℝ} {L : ℝ}
  {x y : Option N → Option N → ℝ}
@[simp, grind =] lemma isRCFeasible_iff : IsRCFeasible dBar d L x y ↔
    (∀ a b : Option N, Optimization.IsBinary (y a b)) ∧ (∀ a : Option N, y a a = 0) ∧
    (∀ a b : Option N, y a b ≤ x a b) ∧
    (∀ j : N, offDiagInSum y (some j) ≤ offDiagOutSum y (some j)) ∧
    tourArcWeightSum d x - tourArcWeightSum d y + ∑ j : N,
      (offDiagOutSum y (some j) - offDiagInSum y (some j)) * dBar (some j) none ≤ L := Iff.rfl
lemma IsRCFeasible.y_bin (h : IsRCFeasible dBar d L x y) (a b : Option N) :
    Optimization.IsBinary (y a b) := h.1 a b
lemma IsRCFeasible.y_diag (h : IsRCFeasible dBar d L x y) (a : Option N) : y a a = 0 := h.2.1 a
lemma IsRCFeasible.y_le_x (h : IsRCFeasible dBar d L x y) (a b : Option N) :
    y a b ≤ x a b := h.2.2.1 a b
lemma IsRCFeasible.flow_subpath (h : IsRCFeasible dBar d L x y) (j : N) :
    offDiagInSum y (some j) ≤ offDiagOutSum y (some j) := h.2.2.2.1 j
lemma IsRCFeasible.length_bound (h : IsRCFeasible dBar d L x y) : tourArcWeightSum d x -
    tourArcWeightSum d y + ∑ j : N, (offDiagOutSum y (some j) - offDiagInSum y (some j)) *
      dBar (some j) none ≤ L := h.2.2.2.2

/-- Outgoing cancelled flow at any vertex `a` is at most `1` under `IsMTZTourFlow`. -/
theorem IsRCFeasible.out_sum_le_one {u : N → ℝ} (hy : IsRCFeasible dBar d L x y)
    (hmtz : Optimization.IsMTZTourFlow x u) (a : Option N) : offDiagOutSum y a ≤ 1 := by
  rw [offDiagOutSum_eq_sum_of_diag_zero hy.y_diag a]
  calc ∑ k : Option N, y a k ≤ ∑ k : Option N, x a k := Finset.sum_le_sum fun k _ ↦ hy.y_le_x a k
    _ ≤ 1 := by rcases a with _ | i; exacts [hmtz.sum_out_none.le, hmtz.sum_out_some_le_one i]

/-- Incoming cancelled flow at any vertex `a` is at most `1` under `IsMTZTourFlow`. -/
theorem IsRCFeasible.in_sum_le_one {u : N → ℝ} (hy : IsRCFeasible dBar d L x y)
    (hmtz : Optimization.IsMTZTourFlow x u) (a : Option N) : offDiagInSum y a ≤ 1 := by
  rw [offDiagInSum_eq_sum_of_diag_zero hy.y_diag a]
  calc ∑ i : Option N, y i a ≤ ∑ i : Option N, x i a := Finset.sum_le_sum fun i _ ↦ hy.y_le_x i a
    _ ≤ 1 := by rcases a with _ | j; exacts [hmtz.sum_in_none.le, hmtz.sum_in_some_le_one j]
end RCProjections

/-- Monotonicity of `IsRCFeasible` under decreasing `d` and `dBar (·) none`. -/
theorem IsRCFeasible.mono_weight {N : Type*} [Fintype N]
    {dBar₁ dBar₂ d₁ d₂ : Option N → Option N → ℝ} {L : ℝ} {x y : Option N → Option N → ℝ}
    (hy : IsRCFeasible dBar₂ d₂ L x y) (hd : ∀ a b, d₁ a b ≤ d₂ a b)
    (hdBar : ∀ a, dBar₁ a none ≤ dBar₂ a none) : IsRCFeasible dBar₁ d₁ L x y := by
  refine ⟨hy.y_bin, hy.y_diag, hy.y_le_x, hy.flow_subpath, le_trans (add_le_add ?_ ?_)
    hy.length_bound⟩
  · simp only [tourArcWeightSum_def, ← Finset.sum_sub_distrib, ← mul_sub]
    exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
      mul_le_mul_of_nonneg_right (hd a b) (sub_nonneg.mpr (hy.y_le_x a b))
  · exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hdBar (some j)) (sub_nonneg.mpr (hy.flow_subpath j))

/-- The set of concurrent-recourse feasible flows `y` is finite whenever `N` is finite. -/
theorem finite_isRCFeasible_y {N : Type*} [Fintype N] (dBar d : Option N → Option N → ℝ)
    (L : ℝ) (x : Option N → Option N → ℝ) :
    {y : Option N → Option N → ℝ | IsRCFeasible dBar d L x y}.Finite := by
  classical
  refine (Set.finite_range fun (g : Option N → Option N → Bool) a b ↦
    if g a b then (1 : ℝ) else 0).subset fun y hy ↦ ⟨fun a b ↦ decide (y a b = 1),
      funext fun a ↦ funext fun b ↦ by rcases hy.y_bin a b with h | h <;> simp [h]⟩

/-- Objective `- ∑ j ∈ N, s j * offDiagInSum y (some j)` for concurrent recourse. -/
noncomputable def rcObj {N : Type*} [Fintype N] (s : N → ℝ) (y : Option N → Option N → ℝ) : ℝ :=
  -∑ j : N, s j * offDiagInSum y (some j)
lemma rcObj_def {N : Type*} [Fintype N] (s : N → ℝ) (y : Option N → Option N → ℝ) :
    rcObj s y = -∑ j : N, s j * offDiagInSum y (some j) := rfl
@[simp] lemma rcObj_zero {N : Type*} [Fintype N] (s : N → ℝ) :
    rcObj s (0 : Option N → Option N → ℝ) = 0 := by simp [rcObj_def]

/-- `rcObj s y ≤ 0` when `s ≥ 0` and `y ≥ 0`. -/
theorem rcObj_nonpos_of_nonneg {N : Type*} [Fintype N] {s : N → ℝ}
    {y : Option N → Option N → ℝ} (hs : ∀ i, 0 ≤ s i) (hy : ∀ a b, 0 ≤ y a b) : rcObj s y ≤ 0 :=
  neg_nonpos.mpr (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hs j)
    (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact le_rfl; exact hy i _]))

/-- Optimal concurrent-recourse value `RC(x, d)` of `Recourse-Concurrent`. -/
noncomputable def rcValue {N : Type*} [Fintype N] (s : N → ℝ)
    (dBar d : Option N → Option N → ℝ) (L : ℝ) (x : Option N → Option N → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ y, IsRCFeasible dBar d L x y ∧ v = rcObj s y}
lemma rcValue_def {N : Type*} [Fintype N] (s : N → ℝ) (dBar d : Option N → Option N → ℝ)
    (L : ℝ) (x : Option N → Option N → ℝ) :
    rcValue s dBar d L x = sSup {v : ℝ | ∃ y, IsRCFeasible dBar d L x y ∧ v = rcObj s y} := rfl

/-- Optimality predicate for a feasible concurrent-recourse flow `y`. -/
def IsRCOptimal {N : Type*} [Fintype N] (s : N → ℝ) (dBar d : Option N → Option N → ℝ)
    (L : ℝ) (x y : Option N → Option N → ℝ) : Prop :=
  IsRCFeasible dBar d L x y ∧ ∀ y', IsRCFeasible dBar d L x y' → rcObj s y' ≤ rcObj s y
lemma isRCOptimal_def {N : Type*} [Fintype N] (s : N → ℝ) (dBar d : Option N → Option N → ℝ)
    (L : ℝ) (x y : Option N → Option N → ℝ) : IsRCOptimal s dBar d L x y =
      (IsRCFeasible dBar d L x y ∧ ∀ y', IsRCFeasible dBar d L x y' → rcObj s y' ≤ rcObj s y) := rfl
section
variable {N : Type*} [Fintype N] {s : N → ℝ} {dBar d : Option N → Option N → ℝ} {L : ℝ}
  {x y : Option N → Option N → ℝ}
@[simp, grind =] lemma isRCOptimal_iff : IsRCOptimal s dBar d L x y ↔
    IsRCFeasible dBar d L x y ∧ ∀ y', IsRCFeasible dBar d L x y' → rcObj s y' ≤ rcObj s y := Iff.rfl
lemma IsRCOptimal.isRCFeasible (h : IsRCOptimal s dBar d L x y) :
    IsRCFeasible dBar d L x y := h.1
lemma IsRCOptimal.le (h : IsRCOptimal s dBar d L x y) {y' : Option N → Option N → ℝ}
    (hy' : IsRCFeasible dBar d L x y') : rcObj s y' ≤ rcObj s y := h.2 y' hy'

/-- Any `IsRCOptimal` flow attains `rcValue s dBar d L x`. -/
theorem IsRCOptimal.rcObj_eq_rcValue (h : IsRCOptimal s dBar d L x y) :
    rcObj s y = rcValue s dBar d L x := by
  have hg : IsGreatest {v : ℝ | ∃ y', IsRCFeasible dBar d L x y' ∧ v = rcObj s y'} (rcObj s y) :=
    ⟨⟨y, h.isRCFeasible, rfl⟩, fun _ ⟨_, hy', hEq⟩ ↦ hEq ▸ h.le hy'⟩
  rw [rcValue_def, hg.csSup_eq]
end

/-- Existence and attainment of an optimal concurrent-recourse solution whenever feasible. -/
theorem exists_isRCOptimal_of_nonempty {N : Type*} [Fintype N] (s : N → ℝ)
    (dBar d : Option N → Option N → ℝ) (L : ℝ) (x : Option N → Option N → ℝ)
    (hne : ∃ y, IsRCFeasible dBar d L x y) :
    ∃ y, IsRCOptimal s dBar d L x y ∧ rcObj s y = rcValue s dBar d L x := by
  have hS := finite_isRCFeasible_y dBar d L x
  obtain ⟨yStar, hyM, hyMax⟩ := hS.toFinset.exists_max_image (rcObj s)
    (let ⟨y, hy⟩ := hne; ⟨y, hS.mem_toFinset.mpr hy⟩)
  have hopt : IsRCOptimal s dBar d L x yStar :=
    ⟨hS.mem_toFinset.mp hyM, fun y' hy' ↦ hyMax y' (hS.mem_toFinset.mpr hy')⟩
  exact ⟨yStar, hopt, hopt.rcObj_eq_rcValue⟩

end RecourseConcurrent

section SuffixCancellation

/-- Suffix-cancellation indicator along `T` starting at arc index `k`: `0` for `k ≥ T.length + 1`,
and `1` iff `(a, b) = ((tourNodes T)[r], (tourNodes T)[r + 1])` for some `r ≥ k`. -/
noncomputable def suffixCancelFlow {N : Type*} (T : List N) (k : ℕ) (a b : Option N) : ℝ :=
  @ite ℝ (∃ (r : ℕ) (hr : r + 1 < (Optimization.tourNodes T).length),
      k ≤ r ∧ a = (Optimization.tourNodes T)[r] ∧ b = (Optimization.tourNodes T)[r + 1])
    (Classical.propDecidable _) 1 0
lemma suffixCancelFlow_def {N : Type*} (T : List N) (k : ℕ) (a b : Option N) :
    suffixCancelFlow T k a b = @ite ℝ (∃ (r : ℕ) (hr : r + 1 < (Optimization.tourNodes T).length),
      k ≤ r ∧ a = (Optimization.tourNodes T)[r] ∧ b = (Optimization.tourNodes T)[r + 1])
      (Classical.propDecidable _) 1 0 := rfl
lemma suffixCancelFlow_eq_one_iff {N : Type*} {T : List N} {k : ℕ} {a b : Option N} :
    suffixCancelFlow T k a b = 1 ↔ ∃ (r : ℕ) (hr : r + 1 < (Optimization.tourNodes T).length),
      k ≤ r ∧ a = (Optimization.tourNodes T)[r] ∧ b = (Optimization.tourNodes T)[r + 1] := by
  rw [suffixCancelFlow_def]; split_ifs with h
  exacts [⟨fun _ ↦ h, fun _ ↦ rfl⟩, ⟨fun h01 ↦ by norm_num at h01, fun he ↦ (h he).elim⟩]
lemma suffixCancelFlow_eq_zero_iff {N : Type*} {T : List N} {k : ℕ} {a b : Option N} :
    suffixCancelFlow T k a b = 0 ↔ ¬ ∃ (r : ℕ) (hr : r + 1 < (Optimization.tourNodes T).length),
      k ≤ r ∧ a = (Optimization.tourNodes T)[r] ∧ b = (Optimization.tourNodes T)[r + 1] := by
  rw [suffixCancelFlow_def]; split_ifs with h
  exacts [⟨fun h10 ↦ by norm_num at h10, fun hne ↦ (hne h).elim⟩, ⟨fun _ ↦ h, fun _ ↦ rfl⟩]

/-- Every entry of `suffixCancelFlow T k` is binary (`0` or `1`). -/
theorem isBinary_suffixCancelFlow {N : Type*} (T : List N) (k : ℕ) (a b : Option N) :
    Optimization.IsBinary (suffixCancelFlow T k a b) := by
  rw [suffixCancelFlow_def]; exact @Optimization.isBinary_ite _ (Classical.propDecidable _)

/-- At `k = 0`, `suffixCancelFlow T 0 = Optimization.tourArcFlow T`. -/
theorem suffixCancelFlow_zero {N : Type*} (T : List N) :
    suffixCancelFlow T 0 = Optimization.tourArcFlow T := by
  funext a b; by_cases harc : Optimization.IsTourArc T a b
  · obtain ⟨r, hr, ha, hb⟩ := Optimization.isTourArc_iff_getElem.mp harc
    rw [Optimization.tourArcFlow_eq_one_iff.mpr harc,
      suffixCancelFlow_eq_one_iff.mpr ⟨r, hr, Nat.zero_le r, ha.symm, hb.symm⟩]
  · rw [Optimization.tourArcFlow_eq_zero_iff.mpr harc, suffixCancelFlow_eq_zero_iff]
    exact fun ⟨r, hr, _, ha, hb⟩ ↦ harc (Optimization.isTourArc_iff_getElem.mpr
      ⟨r, hr, ha.symm, hb.symm⟩)

/-- For `T.length + 1 ≤ k`, `suffixCancelFlow T k = 0`. -/
theorem suffixCancelFlow_of_length_add_one_le {N : Type*} (T : List N) {k : ℕ}
    (hk : T.length + 1 ≤ k) : suffixCancelFlow T k = 0 := by
  funext a b; exact suffixCancelFlow_eq_zero_iff.mpr fun ⟨r, hr, hkr, _, _⟩ ↦ by
    rw [Optimization.length_tourNodes] at hr; omega
@[simp] lemma suffixCancelFlow_succ_length {N : Type*} (T : List N) :
    suffixCancelFlow T (T.length + 1) = 0 := suffixCancelFlow_of_length_add_one_le T le_rfl

/-- `suffixCancelFlow T k` is entrywise bounded by `Optimization.tourArcFlow T`. -/
theorem suffixCancelFlow_le_tourArcFlow {N : Type*} (T : List N) (k : ℕ) (a b : Option N) :
    suffixCancelFlow T k a b ≤ Optimization.tourArcFlow T a b := by
  rcases isBinary_suffixCancelFlow T k a b with h0 | h1
  · rw [h0]; exact (Optimization.isBinary_tourArcFlow T a b).nonneg
  · obtain ⟨r, hr, _, ha, hb⟩ := suffixCancelFlow_eq_one_iff.mp h1
    rw [h1, Optimization.tourArcFlow_eq_one_iff.mpr
      (Optimization.isTourArc_iff_getElem.mpr ⟨r, hr, ha.symm, hb.symm⟩)]

@[simp] lemma suffixCancelFlow_diag {N : Type*} {T : List N} (hne : T ≠ []) (hnd : T.Nodup)
    (k : ℕ) (a : Option N) : suffixCancelFlow T k a a = 0 :=
  le_antisymm ((suffixCancelFlow_le_tourArcFlow T k a a).trans_eq
    (Optimization.tourArcFlow_self hne hnd a)) (isBinary_suffixCancelFlow T k a a).nonneg

private lemma tourNodes_inj_on_prefix {N : Type*} {T : List N} (hnd : T.Nodup) {r₁ r₂ : ℕ}
    (hr₁ : r₁ < T.length + 1) (hr₂ : r₂ < T.length + 1)
    (heq : (Optimization.tourNodes T)[r₁]'(by simp; omega) =
      (Optimization.tourNodes T)[r₂]'(by simp; omega)) : r₁ = r₂ := by
  rcases r₁ with _ | m₁ <;> rcases r₂ with _ | m₂
  · rfl
  · rw [Optimization.tourNodes_getElem_zero,
      Optimization.tourNodes_getElem_customer T (by omega)] at heq; cases heq
  · rw [Optimization.tourNodes_getElem_customer T (by omega),
      Optimization.tourNodes_getElem_zero] at heq; cases heq
  · rw [Optimization.tourNodes_getElem_customer T (by omega),
      Optimization.tourNodes_getElem_customer T (by omega)] at heq
    exact congrArg Nat.succ ((List.Nodup.getElem_inj_iff hnd).mp (Option.some.inj heq))

private lemma offDiagInSum_getElem_of_le_tourArcFlow {N : Type*} [Fintype N] {T : List N}
    (hnd : T.Nodup) {y : Option N → Option N → ℝ} (hy0 : ∀ a b, 0 ≤ y a b)
    (hyx : ∀ a b, y a b ≤ Optimization.tourArcFlow T a b) (hy_diag : ∀ a, y a a = 0) {m : ℕ}
    (hm : m < T.length) : offDiagInSum y (some T[m]) =
      y ((Optimization.tourNodes T)[m]'(by simp; omega))
        ((Optimization.tourNodes T)[m + 1]'(by simp; omega)) := by
  classical
  have ha₀ : Optimization.IsTourArc T ((Optimization.tourNodes T)[m]'(by simp; omega))
      (some T[m]) := Optimization.isTourArc_iff_getElem.mpr
    ⟨m, by simp; omega, rfl, Optimization.tourNodes_getElem_customer T hm⟩
  rw [offDiagInSum_eq_sum_of_diag_zero hy_diag (some T[m]),
    ← Finset.add_sum_erase Finset.univ (fun i ↦ y i (some T[m])) (Finset.mem_univ _),
    Finset.sum_eq_zero fun i hi ↦ le_antisymm (Optimization.tourArcFlow_eq_zero_iff.mpr
      (fun h ↦ Finset.ne_of_mem_erase hi (h.left_unique hnd ha₀)) ▸ hyx i _) (hy0 i _),
    add_zero, Optimization.tourNodes_getElem_customer T hm]

private lemma offDiagOutSum_getElem_of_le_tourArcFlow {N : Type*} [Fintype N] {T : List N}
    (hnd : T.Nodup) {y : Option N → Option N → ℝ} (hy0 : ∀ a b, 0 ≤ y a b)
    (hyx : ∀ a b, y a b ≤ Optimization.tourArcFlow T a b) (hy_diag : ∀ a, y a a = 0) {m : ℕ}
    (hm : m < T.length) : offDiagOutSum y (some T[m]) =
      y ((Optimization.tourNodes T)[m + 1]'(by simp; omega))
        ((Optimization.tourNodes T)[m + 2]'(by simp; omega)) := by
  classical
  have hb₀ : Optimization.IsTourArc T (some T[m])
      ((Optimization.tourNodes T)[m + 2]'(by simp; omega)) := Optimization.isTourArc_iff_getElem.mpr
    ⟨m + 1, by simp; omega, Optimization.tourNodes_getElem_customer T hm, rfl⟩
  rw [offDiagOutSum_eq_sum_of_diag_zero hy_diag (some T[m]),
    ← Finset.add_sum_erase Finset.univ (fun b ↦ y (some T[m]) b) (Finset.mem_univ _),
    Finset.sum_eq_zero fun b hb ↦ le_antisymm (Optimization.tourArcFlow_eq_zero_iff.mpr
      (fun h ↦ Finset.ne_of_mem_erase hb (h.right_unique hnd hb₀)) ▸ hyx _ b) (hy0 _ b),
    add_zero, Optimization.tourNodes_getElem_customer T hm]

private lemma suffixCancelFlow_step_eq {N : Type*} {T : List N} (hnd : T.Nodup)
    (k : ℕ) {r : ℕ} (hr : r + 1 < (Optimization.tourNodes T).length) :
    suffixCancelFlow T k ((Optimization.tourNodes T)[r]'(by omega))
      ((Optimization.tourNodes T)[r + 1]'hr) = if k ≤ r then 1 else 0 := by
  rw [Optimization.length_tourNodes] at hr; by_cases hkr : k ≤ r
  · simp only [hkr, ↓reduceIte, suffixCancelFlow_eq_one_iff]
    exact ⟨r, by simp; omega, hkr, rfl, rfl⟩
  · simp only [hkr, ↓reduceIte, suffixCancelFlow_eq_zero_iff]
    rintro ⟨r', hr', _, ha, _⟩; rw [Optimization.length_tourNodes] at hr'
    have := tourNodes_inj_on_prefix hnd (by omega) (by omega) ha; omega

private lemma mem_drop_getElem_iff {N : Type*} {T : List N} (hnd : T.Nodup)
    {k m : ℕ} (hm : m < T.length) : T[m] ∈ T.drop k ↔ k ≤ m := by
  refine ⟨fun hmem ↦ ?_, fun hkm ↦ ?_⟩
  · obtain ⟨i, _, hEq⟩ := List.mem_iff_getElem.mp hmem
    rw [List.getElem_drop] at hEq; have := (List.Nodup.getElem_inj_iff hnd).mp hEq; omega
  · have hEq : T[m] = (T.drop k)[m - k]'(by simp; omega) := by
      rw [List.getElem_drop]; congr 1; omega
    rw [hEq]; exact List.getElem_mem _

private lemma ite_eq_classicalIte {P Q : Prop} [Decidable P] (h : P ↔ Q) :
    (if P then (1 : ℝ) else 0) = @ite ℝ Q (Classical.propDecidable _) 1 0 := by
  classical
  by_cases hp : P <;> [simp [hp, h.mp hp]; simp [hp, mt h.mpr hp]]

private lemma offDiag_notMem_zero {N : Type*} [Fintype N] {T : List N} (hnd : T.Nodup) (k : ℕ)
    {j : N} (hj : j ∉ T) : offDiagInSum (suffixCancelFlow T k) (some j) = 0 ∧
      offDiagOutSum (suffixCancelFlow T k) (some j) = 0 := by
  classical
  have h1 : offDiagInSum (suffixCancelFlow T k) (some j) ≤
      ∑ i : Option N, Optimization.tourArcFlow T i (some j) := Finset.sum_le_sum fun i _ ↦ by
    split_ifs <;> [exact (Optimization.isBinary_tourArcFlow T i (some j)).nonneg;
      exact suffixCancelFlow_le_tourArcFlow T k i (some j)]
  have h2 : offDiagOutSum (suffixCancelFlow T k) (some j) ≤
      ∑ b : Option N, Optimization.tourArcFlow T (some j) b := Finset.sum_le_sum fun b _ ↦ by
    split_ifs <;> [exact (Optimization.isBinary_tourArcFlow T (some j) b).nonneg;
      exact suffixCancelFlow_le_tourArcFlow T k (some j) b]
  rw [Optimization.sum_tourArcFlow_in_some hnd j] at h1
  rw [Optimization.sum_tourArcFlow_out_some hnd j] at h2
  simp only [hj, ↓reduceIte] at h1 h2
  have hn : ∀ a b, 0 ≤ suffixCancelFlow T k a b :=
    fun a b ↦ (isBinary_suffixCancelFlow T k a b).nonneg
  exact ⟨le_antisymm h1 (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact hn _ _]),
    le_antisymm h2 (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact hn _ _])⟩

/-- Exact incoming off-diagonal sum of `suffixCancelFlow T k` at customer `some j`. -/
theorem offDiagInSum_suffixCancelFlow {N : Type*} [Fintype N] {T : List N} (hnd : T.Nodup)
    (k : ℕ) (j : N) : offDiagInSum (suffixCancelFlow T k) (some j) =
      @ite ℝ (j ∈ T.drop k) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases hj : j ∈ T
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hj
    rw [offDiagInSum_getElem_of_le_tourArcFlow hnd
      (fun a b ↦ (isBinary_suffixCancelFlow T k a b).nonneg) (suffixCancelFlow_le_tourArcFlow T k)
      (suffixCancelFlow_diag (List.ne_nil_of_mem hj) hnd k) hm,
      suffixCancelFlow_step_eq hnd k (by simp; omega)]
    exact ite_eq_classicalIte (mem_drop_getElem_iff hnd hm).symm
  · rw [(offDiag_notMem_zero hnd k hj).1]; split_ifs with h
    exacts [False.elim (hj (List.mem_of_mem_drop h)), rfl]

/-- Exact outgoing off-diagonal sum of `suffixCancelFlow T k` at customer `some j`. -/
theorem offDiagOutSum_suffixCancelFlow {N : Type*} [Fintype N] {T : List N} (hnd : T.Nodup)
    (k : ℕ) (j : N) : offDiagOutSum (suffixCancelFlow T k) (some j) =
      @ite ℝ (j ∈ T.drop (k - 1)) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases hj : j ∈ T
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hj
    rw [offDiagOutSum_getElem_of_le_tourArcFlow hnd
      (fun a b ↦ (isBinary_suffixCancelFlow T k a b).nonneg) (suffixCancelFlow_le_tourArcFlow T k)
      (suffixCancelFlow_diag (List.ne_nil_of_mem hj) hnd k) hm,
      suffixCancelFlow_step_eq hnd k (by simp; omega)]
    exact ite_eq_classicalIte ⟨fun h ↦ (mem_drop_getElem_iff hnd hm).mpr (by omega),
      fun h ↦ by have := (mem_drop_getElem_iff hnd hm).mp h; omega⟩
  · rw [(offDiag_notMem_zero hnd k hj).2]; split_ifs with h
    exacts [False.elim (hj (List.mem_of_mem_drop h)), rfl]

/-- `suffixCancelFlow T k` satisfies the subpath flow inequality `offDiagInSum ≤ offDiagOutSum`
whenever `T.Nodup`. -/
theorem suffixCancelFlow_flow_subpath {N : Type*} [Fintype N] {T : List N} (hnd : T.Nodup)
    (k : ℕ) (j : N) : offDiagInSum (suffixCancelFlow T k) (some j) ≤
      offDiagOutSum (suffixCancelFlow T k) (some j) := by
  rw [offDiagInSum_suffixCancelFlow hnd k j, offDiagOutSum_suffixCancelFlow hnd k j]
  split_ifs with h1 h2 h2 <;> try exact le_rfl
  · have hsub : (T.drop (k - 1)).drop (k - (k - 1)) = T.drop k := by
      rw [List.drop_drop]; congr 1; omega
    exact False.elim (h2 (List.mem_of_mem_drop (hsub ▸ h1)))
  · exact zero_le_one

/-- Exact cancellation-boundary formula for `offDiagOutSum - offDiagInSum` along
`suffixCancelFlow T k` (`1 ≤ k ≤ T.length`). -/
theorem offDiagOutSum_sub_offDiagInSum_suffixCancelFlow {N : Type*} [Fintype N]
    {T : List N} (hnd : T.Nodup) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ T.length) (j : N) :
    offDiagOutSum (suffixCancelFlow T k) (some j) -
        offDiagInSum (suffixCancelFlow T k) (some j) =
      @ite ℝ (j = T[k - 1]'(by omega)) (Classical.propDecidable _) 1 0 := by
  classical
  rw [offDiagOutSum_suffixCancelFlow hnd k j, offDiagInSum_suffixCancelFlow hnd k j]
  by_cases hj : j ∈ T
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hj
    simp only [mem_drop_getElem_iff hnd hm, List.Nodup.getElem_inj_iff hnd]
    split_ifs <;> first | (norm_num; done) | omega
  · have hn : ∀ k', j ∉ T.drop k' := fun k' h ↦ hj (List.mem_of_mem_drop h)
    simp [hn, show j ≠ T[k - 1]'(by omega) from fun h ↦ hj (h ▸ List.getElem_mem _)]

/-- Exact objective value `rcObj s (suffixCancelFlow T k)` for `k ≤ T.length`. -/
theorem rcObj_suffixCancelFlow {N : Type*} [Fintype N] (s : N → ℝ) {T : List N}
    (hnd : T.Nodup) {k : ℕ} (hk : k ≤ T.length) : rcObj s (suffixCancelFlow T k) =
      -∑ r ∈ Finset.Ico k T.length, if hr : r < T.length then s T[r] else 0 := by
  classical
  rw [rcObj_def]; congr 1
  have hrew : (fun j : N ↦ s j * offDiagInSum (suffixCancelFlow T k) (some j)) =
      fun j : N ↦ if j ∈ T.drop k then s j else 0 :=
    funext fun j ↦ by rw [offDiagInSum_suffixCancelFlow hnd k j]; split_ifs <;> simp
  simp_rw [hrew, ← Finset.sum_filter]; symm
  refine Finset.sum_bij (fun r hr ↦ T[r]'(Finset.mem_Ico.mp hr).2)
    (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mem_drop_getElem_iff hnd (Finset.mem_Ico.mp hr).2).mpr (Finset.mem_Ico.mp hr).1⟩)
    (fun _ _ _ _ h ↦ (List.Nodup.getElem_inj_iff hnd).mp h) (fun j hj ↦ ?_)
    (fun r hr ↦ by simp [(Finset.mem_Ico.mp hr).2])
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_filter.mp hj).2
  have hki : k + i < T.length := by simp only [List.length_drop] at hi; omega
  exact ⟨k + i, Finset.mem_Ico.mpr ⟨by omega, hki⟩, List.getElem_drop.symm⟩

/-- At `k = 0`, `rcObj s (suffixCancelFlow T 0)` equals `-∑ r ∈ Finset.range T.length, s T[r]`. -/
theorem rcObj_suffixCancelFlow_zero {N : Type*} [Fintype N] (s : N → ℝ) {T : List N}
    (hnd : T.Nodup) : rcObj s (suffixCancelFlow T 0) =
      -∑ r ∈ Finset.range T.length, if hr : r < T.length then s T[r] else 0 := by
  rw [rcObj_suffixCancelFlow s hnd (Nat.zero_le _), Nat.Ico_zero_eq_range]

/-- At `k = T.length`, `rcObj s (suffixCancelFlow T T.length) = 0`. -/
theorem rcObj_suffixCancelFlow_length {N : Type*} [Fintype N] (s : N → ℝ) {T : List N}
    (hnd : T.Nodup) : rcObj s (suffixCancelFlow T T.length) = 0 := by
  rw [rcObj_suffixCancelFlow s hnd le_rfl]; simp

lemma rcObj_suffixCancelFlow_succ_length {N : Type*} [Fintype N] (s : N → ℝ)
    (T : List N) : rcObj s (suffixCancelFlow T (T.length + 1)) = 0 := by simp

private lemma tourArcWeightSum_sub_suffixCancelFlow {N : Type*} [Fintype N]
    (d : Option N → Option N → ℝ) {T : List N} (hnd : T.Nodup) {k : ℕ} (hk : k ≤ T.length + 1) :
    tourArcWeightSum d (Optimization.tourArcFlow T) - tourArcWeightSum d (suffixCancelFlow T k) =
      ∑ r ∈ Finset.range k, if hr : r + 1 < (Optimization.tourNodes T).length then
        d ((Optimization.tourNodes T)[r]'(by omega)) ((Optimization.tourNodes T)[r + 1]'hr)
      else 0 := by
  classical
  let f : Fin k → Option N × Option N := fun r ↦
    ((Optimization.tourNodes T)[r.1]'(by rw [Optimization.length_tourNodes]; omega),
      (Optimization.tourNodes T)[r.1 + 1]'(by rw [Optimization.length_tourNodes]; omega))
  have hf_inj : Function.Injective f := fun r₁ r₂ hEq ↦
    Fin.ext (tourNodes_inj_on_prefix hnd (by omega) (by omega) (congrArg Prod.fst hEq))
  have hval : ∀ p : Option N × Option N, Optimization.tourArcFlow T p.1 p.2 -
      suffixCancelFlow T k p.1 p.2 = if p ∈ Finset.univ.image f then 1 else 0 := fun p ↦ by
    by_cases hp : p ∈ Finset.univ.image f
    · obtain ⟨r, _, hpr⟩ := Finset.mem_image.mp hp; subst hpr
      rw [Optimization.tourArcFlow_eq_one_iff.mpr (Optimization.isTourArc_iff_getElem.mpr
          ⟨r.1, by rw [Optimization.length_tourNodes]; omega, rfl, rfl⟩),
        suffixCancelFlow_step_eq hnd k (by rw [Optimization.length_tourNodes]; omega)]
      simp only [show ¬ k ≤ r.1 by omega, ↓reduceIte, sub_zero, hp]
    · simp only [hp, ↓reduceIte]
      by_cases harc : Optimization.IsTourArc T p.1 p.2
      · obtain ⟨r, hr, ha, hb⟩ := Optimization.isTourArc_iff_getElem.mp harc
        have hrk : k ≤ r := by_contra fun hlt ↦
          hp (Finset.mem_image.mpr ⟨⟨r, by omega⟩, Finset.mem_univ _, Prod.ext ha hb⟩)
        rw [Optimization.tourArcFlow_eq_one_iff.mpr harc,
          suffixCancelFlow_eq_one_iff.mpr ⟨r, hr, hrk, ha.symm, hb.symm⟩, sub_self]
      · rw [Optimization.tourArcFlow_eq_zero_iff.mpr harc,
          le_antisymm ((suffixCancelFlow_le_tourArcFlow T k p.1 p.2).trans_eq
            (Optimization.tourArcFlow_eq_zero_iff.mpr harc))
            (isBinary_suffixCancelFlow T k p.1 p.2).nonneg, sub_zero]
  simp only [tourArcWeightSum_def, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [← Fintype.sum_prod_type fun p : Option N × Option N ↦
    d p.1 p.2 * (Optimization.tourArcFlow T p.1 p.2 - suffixCancelFlow T k p.1 p.2)]
  simp_rw [hval, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_image fun _ _ _ _ h ↦ hf_inj h]
  refine Finset.sum_bij (fun r _ ↦ r.1) (fun r _ ↦ Finset.mem_range.mpr r.2)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun r hr ↦ ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩)
    fun r _ ↦ ?_
  simp only [show r.1 + 1 < (Optimization.tourNodes T).length by
    rw [Optimization.length_tourNodes]; omega, ↓reduceDIte]; rfl

/-- Exact length-constraint LHS for `suffixCancelFlow T k` (`1 ≤ k ≤ T.length`): equals
`tourPrefixReturnLength d dBar T k`. -/
theorem rcLength_suffixCancelFlow_of_pos_le {N : Type*} [Fintype N]
    (d dBar : Option N → Option N → ℝ) {T : List N} (hnd : T.Nodup) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ T.length) :
    tourArcWeightSum d (Optimization.tourArcFlow T) -
        tourArcWeightSum d (suffixCancelFlow T k) +
        ∑ j : N, (offDiagOutSum (suffixCancelFlow T k) (some j) -
          offDiagInSum (suffixCancelFlow T k) (some j)) * dBar (some j) none =
      tourPrefixReturnLength d dBar T k := by
  classical
  have hdiff : tourArcWeightSum d (Optimization.tourArcFlow T) -
      tourArcWeightSum d (suffixCancelFlow T k) = tourPrefixDist d T k := by
    rw [tourArcWeightSum_sub_suffixCancelFlow d hnd (by omega), tourPrefixDist_def]
    simp only [hk1, hk2, and_self, ↓reduceDIte]
    conv_lhs => rw [(Nat.sub_add_cancel hk1).symm, Finset.sum_range_succ']
    rw [add_comm]; congr 1
    · simp only [show 0 + 1 < (Optimization.tourNodes T).length by
        rw [Optimization.length_tourNodes]; omega, ↓reduceDIte]
      rw [Optimization.tourNodes_getElem_zero, Optimization.tourNodes_getElem_customer T (by omega)]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have h1 : r + 1 < T.length := by rw [Finset.mem_range] at hr; omega
      simp only [show r + 1 + 1 < (Optimization.tourNodes T).length by
        rw [Optimization.length_tourNodes]; omega, h1, ↓reduceDIte]
      rw [Optimization.tourNodes_getElem_customer T (by omega),
        Optimization.tourNodes_getElem_customer T h1]
  simp_rw [offDiagOutSum_sub_offDiagInSum_suffixCancelFlow hnd hk1 hk2]
  simp [hdiff, tourPrefixReturnLength_eq_add d dBar hk1 hk2]

/-- Exact length-constraint LHS for `suffixCancelFlow T T.length` on `T ≠ []`, `T.Nodup`. -/
theorem rcLength_suffixCancelFlow_length {N : Type*} [Fintype N]
    (d dBar : Option N → Option N → ℝ) {T : List N} (hne : T ≠ []) (hnd : T.Nodup) :
    tourArcWeightSum d (Optimization.tourArcFlow T) -
        tourArcWeightSum d (suffixCancelFlow T T.length) +
        ∑ j : N, (offDiagOutSum (suffixCancelFlow T T.length) (some j) -
          offDiagInSum (suffixCancelFlow T T.length) (some j)) * dBar (some j) none =
      tourPrefixReturnLength d dBar T T.length :=
  rcLength_suffixCancelFlow_of_pos_le d dBar hnd (List.length_pos_of_ne_nil hne) le_rfl

/-- Exact length-constraint LHS for `suffixCancelFlow T 0` equals `0` on `T.Nodup`. -/
theorem rcLength_suffixCancelFlow_zero {N : Type*} [Fintype N]
    (d dBar : Option N → Option N → ℝ) {T : List N} (hnd : T.Nodup) :
    tourArcWeightSum d (Optimization.tourArcFlow T) -
        tourArcWeightSum d (suffixCancelFlow T 0) +
        ∑ j : N, (offDiagOutSum (suffixCancelFlow T 0) (some j) -
          offDiagInSum (suffixCancelFlow T 0) (some j)) * dBar (some j) none = 0 := by
  rw [show tourArcWeightSum d (Optimization.tourArcFlow T) - tourArcWeightSum d
    (suffixCancelFlow T 0) = 0 by rw [suffixCancelFlow_zero T, sub_self], zero_add]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [offDiagOutSum_suffixCancelFlow hnd 0 j, offDiagInSum_suffixCancelFlow hnd 0 j]; simp

/-- Exact length-constraint LHS for `suffixCancelFlow T (T.length + 1)`. -/
theorem rcLength_suffixCancelFlow_succ_length {N : Type*} [Fintype N]
    (d dBar : Option N → Option N → ℝ) (T : List N) :
    tourArcWeightSum d (Optimization.tourArcFlow T) -
        tourArcWeightSum d (suffixCancelFlow T (T.length + 1)) +
        ∑ j : N, (offDiagOutSum (suffixCancelFlow T (T.length + 1)) (some j) -
          offDiagInSum (suffixCancelFlow T (T.length + 1)) (some j)) * dBar (some j) none =
      tourArcWeightSum d (Optimization.tourArcFlow T) := by simp [tourArcWeightSum_def]

/-- Exact feasibility characterization of `suffixCancelFlow T k` (`0 ≤ k ≤ T.length + 1`). -/
theorem isRCFeasible_suffixCancelFlow_iff {N : Type*} [Fintype N]
    (dBar d : Option N → Option N → ℝ) (L : ℝ) {T : List N} (hne : T ≠ []) (hnd : T.Nodup)
    {k : ℕ} (hk : k ≤ T.length + 1) :
    IsRCFeasible dBar d L (Optimization.tourArcFlow T) (suffixCancelFlow T k) ↔
      if k = 0 then 0 ≤ L else if k ≤ T.length then tourPrefixReturnLength d dBar T k ≤ L
      else tourArcWeightSum d (Optimization.tourArcFlow T) ≤ L := by
  have hlhs : tourArcWeightSum d (Optimization.tourArcFlow T) -
      tourArcWeightSum d (suffixCancelFlow T k) + ∑ j : N, (offDiagOutSum (suffixCancelFlow T k)
        (some j) - offDiagInSum (suffixCancelFlow T k) (some j)) * dBar (some j) none =
      if k = 0 then 0 else if k ≤ T.length then tourPrefixReturnLength d dBar T k
      else tourArcWeightSum d (Optimization.tourArcFlow T) := by
    split_ifs with hk0 hkn
    · subst hk0; exact rcLength_suffixCancelFlow_zero d dBar hnd
    · exact rcLength_suffixCancelFlow_of_pos_le d dBar hnd (Nat.pos_of_ne_zero hk0) hkn
    · rw [show k = T.length + 1 by omega]; exact rcLength_suffixCancelFlow_succ_length d dBar T
  rw [isRCFeasible_iff, hlhs]
  exact ⟨fun h ↦ by split_ifs at h ⊢ <;> exact h.2.2.2.2, fun h ↦ ⟨isBinary_suffixCancelFlow T k,
    suffixCancelFlow_diag hne hnd k, suffixCancelFlow_le_tourArcFlow T k,
    suffixCancelFlow_flow_subpath hnd k, by split_ifs at h ⊢ <;> exact h⟩⟩

private lemma binary_monotone_suffix_cut (M : ℕ) {f : ℕ → ℝ}
    (hbin : ∀ r ≤ M, Optimization.IsBinary (f r)) (hmono : ∀ r < M, f r ≤ f (r + 1)) :
    ∃ k ≤ M + 1, ∀ r ≤ M, f r = if k ≤ r then 1 else 0 := by
  classical
  by_cases hex : ∃ r ≤ M, f r = 1
  · let k := Nat.find hex; have hks := Nat.find_spec hex
    refine ⟨k, Nat.le_succ_of_le hks.1, fun r hr ↦ ?_⟩; split_ifs with hkr
    · have hle : ∀ d : ℕ, k + d ≤ M → f k ≤ f (k + d) := fun d ↦ by
        induction d with | zero => exact fun _ ↦ le_rfl | succ d ih =>
          exact fun h ↦ (ih (by omega)).trans (hmono (k + d) (by omega))
      exact le_antisymm (hbin r hr).le_one
        (hks.2 ▸ by simpa [Nat.add_sub_cancel' hkr] using hle (r - k) (by omega))
    · exact (hbin r hr).eq_zero_of_ne_one fun hr1 ↦ Nat.find_min hex (lt_of_not_ge hkr) ⟨hr, hr1⟩
  · push Not at hex; refine ⟨M + 1, le_rfl, fun r hr ↦ ?_⟩
    rw [ite_eq_right_iff.mpr fun h ↦ by omega]; exact (hbin r hr).eq_zero_of_ne_one (hex r hr)

/-- Suffix classification theorem: every concurrent-recourse feasible flow `y` for
`Optimization.tourArcFlow T` (`T.Nodup`) equals `suffixCancelFlow T k` for some
`k ≤ T.length + 1`. -/
theorem exists_eq_suffixCancelFlow_of_isRCFeasible {N : Type*} [Fintype N]
    {dBar d : Option N → Option N → ℝ} {L : ℝ} {T : List N} (hnd : T.Nodup)
    {y : Option N → Option N → ℝ} (hy : IsRCFeasible dBar d L (Optimization.tourArcFlow T) y) :
    ∃ k ≤ T.length + 1, y = suffixCancelFlow T k := by
  let f : ℕ → ℝ := fun r ↦ if hr : r + 1 < (Optimization.tourNodes T).length then
    y ((Optimization.tourNodes T)[r]'(by omega)) ((Optimization.tourNodes T)[r + 1]'hr) else 0
  obtain ⟨k, hk, hfk⟩ := binary_monotone_suffix_cut T.length (f := f)
    (fun r hr ↦ by simp only [f, show r + 1 < (Optimization.tourNodes T).length by
      rw [Optimization.length_tourNodes]; omega, ↓reduceDIte]; exact hy.y_bin _ _)
    (fun r hr ↦ by
      simp only [f, show r + 1 < (Optimization.tourNodes T).length by
          rw [Optimization.length_tourNodes]; omega,
        show r + 1 + 1 < (Optimization.tourNodes T).length by
          rw [Optimization.length_tourNodes]; omega, ↓reduceDIte]
      rw [← offDiagInSum_getElem_of_le_tourArcFlow hnd (fun a b ↦ (hy.y_bin a b).nonneg)
          hy.y_le_x hy.y_diag hr, ← offDiagOutSum_getElem_of_le_tourArcFlow hnd
          (fun a b ↦ (hy.y_bin a b).nonneg) hy.y_le_x hy.y_diag hr]
      exact hy.flow_subpath T[r])
  refine ⟨k, hk, funext fun a ↦ funext fun b ↦ ?_⟩
  by_cases harc : Optimization.IsTourArc T a b
  · obtain ⟨r, hr, ha, hb⟩ := Optimization.isTourArc_iff_getElem.mp harc
    have hfr := hfk r (by rw [Optimization.length_tourNodes] at hr; omega)
    simp only [f, hr, ↓reduceDIte] at hfr; rw [← ha, ← hb, hfr, suffixCancelFlow_step_eq hnd k hr]
  · exact (le_antisymm (Optimization.tourArcFlow_eq_zero_iff.mpr harc ▸ hy.y_le_x a b)
      (hy.y_bin a b).nonneg).trans (suffixCancelFlow_eq_zero_iff.mpr fun ⟨r, hr, _, ha, hb⟩ ↦
        harc (Optimization.isTourArc_iff_getElem.mpr ⟨r, hr, ha.symm, hb.symm⟩)).symm

end SuffixCancellation

section BackwardChecking

/-- Largest prefix index `k ∈ {1, ..., T.length}` with `tourPrefixReturnLength d dBar T k ≤ L`,
or `0` if none exists. -/
noncomputable def backwardCheckingIndex {N : Type*} (d dBar : Option N → Option N → ℝ)
    (L : ℝ) (T : List N) : ℕ :=
  (@Finset.filter ℕ (fun k ↦ tourPrefixReturnLength d dBar T k ≤ L) (Classical.decPred _)
    (Finset.Icc 1 T.length)).sup id
lemma backwardCheckingIndex_def {N : Type*} (d dBar : Option N → Option N → ℝ) (L : ℝ)
    (T : List N) : backwardCheckingIndex d dBar L T =
      (@Finset.filter ℕ (fun k ↦ tourPrefixReturnLength d dBar T k ≤ L) (Classical.decPred _)
        (Finset.Icc 1 T.length)).sup id := rfl
/-- `backwardCheckingIndex d dBar L T` is always at most `T.length`. -/
theorem backwardCheckingIndex_le_length {N : Type*} (d dBar : Option N → Option N → ℝ)
    (L : ℝ) (T : List N) : backwardCheckingIndex d dBar L T ≤ T.length :=
  Finset.sup_le fun _ hk ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
/-- Maximality of `backwardCheckingIndex`. -/
theorem le_backwardCheckingIndex {N : Type*} {d dBar : Option N → Option N → ℝ} {L : ℝ}
    {T : List N} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ T.length)
    (hpre : tourPrefixReturnLength d dBar T k ≤ L) : k ≤ backwardCheckingIndex d dBar L T :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk2⟩, hpre⟩)

/-- `backwardCheckingIndex d dBar L T = 0` iff every `k ∈ {1, ..., T.length}` violates
`tourPrefixReturnLength d dBar T k ≤ L`. -/
theorem backwardCheckingIndex_eq_zero_iff {N : Type*} {d dBar : Option N → Option N → ℝ}
    {L : ℝ} {T : List N} : backwardCheckingIndex d dBar L T = 0 ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ T.length → L < tourPrefixReturnLength d dBar T k := by
  rw [backwardCheckingIndex_def, ← Nat.bot_eq_zero, Finset.sup_eq_bot_iff]
  simp only [Finset.mem_filter, Finset.mem_Icc, id_eq, Nat.bot_eq_zero]
  exact ⟨fun h k hk1 hk2 ↦ by by_contra hle; have h0 := h k ⟨⟨hk1, hk2⟩, not_lt.mp hle⟩; omega,
    fun h k ⟨⟨hk1, hk2⟩, hle⟩ ↦ False.elim ((h k hk1 hk2).not_ge hle)⟩

/-- Whenever `0 < backwardCheckingIndex d dBar L T`, its prefix return length is at most `L`. -/
theorem tourPrefixReturnLength_backwardCheckingIndex_le {N : Type*}
    {d dBar : Option N → Option N → ℝ} {L : ℝ} {T : List N}
    (hpos : 0 < backwardCheckingIndex d dBar L T) :
    tourPrefixReturnLength d dBar T (backwardCheckingIndex d dBar L T) ≤ L := by
  let S := @Finset.filter ℕ (fun k ↦ tourPrefixReturnLength d dBar T k ≤ L)
    (Classical.decPred _) (Finset.Icc 1 T.length)
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
    have : backwardCheckingIndex d dBar L T = 0 := by
      rw [backwardCheckingIndex_def]; change S.sup id = 0; rw [hemp, Finset.sup_empty]; rfl
    omega
  obtain ⟨k, hkM, hkEq⟩ := Finset.exists_mem_eq_sup S hne id
  rw [backwardCheckingIndex_def]; change tourPrefixReturnLength d dBar T (S.sup id) ≤ L
  rw [hkEq]; exact (Finset.mem_filter.mp hkM).2

/-- Repaired Backward Checking recourse function computing `rcValue` along `T`. -/
noncomputable def repairedBackwardCheckingRecourse {N : Type*} [Fintype N] (s : N → ℝ)
    (d dBar : Option N → Option N → ℝ) (L : ℝ) (T : List N) : ℝ :=
  @ite ℝ (tourArcWeightSum d (Optimization.tourArcFlow T) ≤ L) (Classical.propDecidable _) 0
    (if backwardCheckingIndex d dBar L T = 0
    then -∑ r ∈ Finset.range T.length, if hr : r < T.length then s T[r] else 0
    else -∑ r ∈ Finset.Ico (backwardCheckingIndex d dBar L T) T.length,
      if hr : r < T.length then s T[r] else 0)
lemma repairedBackwardCheckingRecourse_def {N : Type*} [Fintype N] (s : N → ℝ)
    (d dBar : Option N → Option N → ℝ) (L : ℝ) (T : List N) :
    repairedBackwardCheckingRecourse s d dBar L T =
      @ite ℝ (tourArcWeightSum d (Optimization.tourArcFlow T) ≤ L) (Classical.propDecidable _) 0
        (if backwardCheckingIndex d dBar L T = 0
        then -∑ r ∈ Finset.range T.length, if hr : r < T.length then s T[r] else 0
        else -∑ r ∈ Finset.Ico (backwardCheckingIndex d dBar L T) T.length,
          if hr : r < T.length then s T[r] else 0) := rfl

/-- Literal formalization of the backward-checking procedure testing expected-return prefix bounds
from `T.length` down to `1` with `k ≠ T.length` branch guards. -/
noncomputable def literalBackwardCheckingRecourse {N : Type*} (s : N → ℝ)
    (d dBar : Option N → Option N → ℝ) (L : ℝ) (T : List N) : ℝ :=
  let idx := backwardCheckingIndex d dBar L T
  let k := if idx = 0 then 1 else idx; let v := decide (idx = 0)
  if k ≠ T.length ∧ v = false then
    -∑ r ∈ Finset.Ico k T.length, if hr : r < T.length then s T[r] else 0
  else if k ≠ T.length ∧ v = true then
    -∑ r ∈ Finset.range T.length, if hr : r < T.length then s T[r] else 0
  else 0
lemma literalBackwardCheckingRecourse_def {N : Type*} (s : N → ℝ)
    (d dBar : Option N → Option N → ℝ) (L : ℝ) (T : List N) :
    literalBackwardCheckingRecourse s d dBar L T =
      (let idx := backwardCheckingIndex d dBar L T
      let k := if idx = 0 then 1 else idx; let v := decide (idx = 0)
      if k ≠ T.length ∧ v = false then
        -∑ r ∈ Finset.Ico k T.length, if hr : r < T.length then s T[r] else 0
      else if k ≠ T.length ∧ v = true then
        -∑ r ∈ Finset.range T.length, if hr : r < T.length then s T[r] else 0
      else 0) := rfl

private lemma rcObj_suffixCancelFlow_mono {N : Type*} [Fintype N] (s : N → ℝ) {T : List N}
    (hnd : T.Nodup) (hs : ∀ i, 0 ≤ s i) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hk₂ : k₂ ≤ T.length + 1) :
    rcObj s (suffixCancelFlow T k₁) ≤ rcObj s (suffixCancelFlow T k₂) := by
  by_cases h2 : k₂ = T.length + 1
  · subst h2; rw [rcObj_suffixCancelFlow_succ_length]
    exact rcObj_nonpos_of_nonneg hs fun a b ↦ (isBinary_suffixCancelFlow T k₁ a b).nonneg
  · have h2le : k₂ ≤ T.length := by omega
    rw [rcObj_suffixCancelFlow s hnd (hk.trans h2le), rcObj_suffixCancelFlow s hnd h2le]
    exact neg_le_neg (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hk)
      fun _ _ _ ↦ by split_ifs <;> [exact hs _; exact le_rfl])

/-- Optimal suffix-cancellation witness and exact repaired Backward Checking equivalence. -/
theorem exists_isRCOptimal_repairedBackwardChecking {N : Type*} [Fintype N]
    (s : N → ℝ) (dBar d : Option N → Option N → ℝ) (L : ℝ) {T : List N}
    (hne : T ≠ []) (hnd : T.Nodup) (hL : 0 ≤ L) (hs : ∀ i, 0 ≤ s i) :
    ∃ k ≤ T.length + 1,
      IsRCOptimal s dBar d L (Optimization.tourArcFlow T) (suffixCancelFlow T k) ∧
      rcValue s dBar d L (Optimization.tourArcFlow T) =
        repairedBackwardCheckingRecourse s d dBar L T := by
  let x := Optimization.tourArcFlow T
  let kStar := if tourArcWeightSum d x ≤ L then T.length + 1 else backwardCheckingIndex d dBar L T
  have hkStar_le : kStar ≤ T.length + 1 := by
    dsimp only [kStar]; split_ifs
    exacts [le_rfl, (backwardCheckingIndex_le_length d dBar L T).trans (Nat.le_succ _)]
  have hkStar_feas : IsRCFeasible dBar d L x (suffixCancelFlow T kStar) := by
    rw [isRCFeasible_suffixCancelFlow_iff dBar d L hne hnd hkStar_le]
    by_cases hfull : tourArcWeightSum d x ≤ L
    · simp only [kStar, hfull, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        show ¬ T.length + 1 ≤ T.length by omega]; exact hfull
    · by_cases hk0 : backwardCheckingIndex d dBar L T = 0
      · simp only [kStar, hfull, hk0, ↓reduceIte]; exact hL
      · simp only [kStar, hfull, hk0, ↓reduceIte, backwardCheckingIndex_le_length d dBar L T]
        exact tourPrefixReturnLength_backwardCheckingIndex_le (Nat.pos_of_ne_zero hk0)
  have hkStar_opt : IsRCOptimal s dBar d L x (suffixCancelFlow T kStar) := by
    refine ⟨hkStar_feas, fun y hy ↦ ?_⟩
    obtain ⟨k, hk_le, rfl⟩ := exists_eq_suffixCancelFlow_of_isRCFeasible hnd hy
    have hfk := (isRCFeasible_suffixCancelFlow_iff dBar d L hne hnd hk_le).mp hy
    refine rcObj_suffixCancelFlow_mono s hnd hs ?_ hkStar_le
    dsimp only [kStar]; split_ifs with hfull
    · exact hk_le
    · by_cases hk0 : k = 0
      · simp [hk0]
      · by_cases hlen : k ≤ T.length <;> simp only [hk0, hlen, ↓reduceIte] at hfk
        · exact le_backwardCheckingIndex (Nat.pos_of_ne_zero hk0) hlen hfk
        · exact False.elim (hfull hfk)
  refine ⟨kStar, hkStar_le, hkStar_opt, ?_⟩
  rw [← hkStar_opt.rcObj_eq_rcValue, repairedBackwardCheckingRecourse_def]; dsimp only [kStar]
  split_ifs with hfull h0
  exacts [rcObj_suffixCancelFlow_succ_length s T, by rw [h0, rcObj_suffixCancelFlow_zero s hnd],
    rcObj_suffixCancelFlow s hnd (backwardCheckingIndex_le_length d dBar L T)]

/-- Exact equivalence between `rcValue` and `repairedBackwardCheckingRecourse`. -/
theorem rcValue_eq_repairedBackwardCheckingRecourse {N : Type*} [Fintype N]
    (s : N → ℝ) (dBar d : Option N → Option N → ℝ) (L : ℝ) {T : List N}
    (hne : T ≠ []) (hnd : T.Nodup) (hL : 0 ≤ L) (hs : ∀ i, 0 ≤ s i) :
    rcValue s dBar d L (Optimization.tourArcFlow T) =
      repairedBackwardCheckingRecourse s d dBar L T :=
  (exists_isRCOptimal_repairedBackwardChecking s dBar d L hne hnd hL hs).choose_spec.2.2

/-- Conditional exactness of `literalBackwardCheckingRecourse` when `2 ≤ T.length`, `T.Nodup`,
`0 ≤ L`, `∀ i, 0 ≤ s i`, and `dBar (some (T.getLast _)) none ≤ d (some (T.getLast _)) none`. -/
theorem rcValue_eq_literalBackwardCheckingRecourse_of_ge {N : Type*} [Fintype N]
    (s : N → ℝ) (dBar d : Option N → Option N → ℝ) (L : ℝ) {T : List N}
    (hlen : 2 ≤ T.length) (hnd : T.Nodup) (hL : 0 ≤ L) (hs : ∀ i, 0 ≤ s i)
    (hlast : dBar (some (T.getLast (List.ne_nil_of_length_pos (by omega)))) none ≤
      d (some (T.getLast (List.ne_nil_of_length_pos (by omega)))) none) :
    rcValue s dBar d L (Optimization.tourArcFlow T) =
      literalBackwardCheckingRecourse s d dBar L T := by
  have hne : T ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [rcValue_eq_repairedBackwardCheckingRecourse s dBar d L hne hnd hL hs,
    repairedBackwardCheckingRecourse_def, literalBackwardCheckingRecourse_def]; dsimp only
  have hpre : tourPrefixReturnLength d dBar T T.length ≤
      tourArcWeightSum d (Optimization.tourArcFlow T) := by
    rw [← tourPrefixReturnLength_length_self d hne hnd, tourPrefixReturnLength_eq_add d dBar
      (by omega) le_rfl, tourPrefixReturnLength_eq_add d d (by omega) le_rfl]
    rw [List.getLast_eq_getElem hne] at hlast; linarith
  by_cases hfull : tourArcWeightSum d (Optimization.tourArcFlow T) ≤ L
  · have hidx := le_antisymm (backwardCheckingIndex_le_length d dBar L T)
      (le_backwardCheckingIndex (by omega) le_rfl (hpre.trans hfull))
    simp [hfull, hidx, show T.length ≠ 0 by omega]
  · by_cases hidx0 : backwardCheckingIndex d dBar L T = 0
    · simp [hfull, hidx0, show (1 : ℕ) ≠ T.length by omega]
    · by_cases hlen_eq : backwardCheckingIndex d dBar L T = T.length
      · simp [hfull, hlen_eq, show T.length ≠ 0 by omega]
      · simp [hfull, hidx0, hlen_eq]

/-- Antitonicity of `rcValue` in the arc weights `(d, dBar)` for any score function `s`. -/
theorem rcValue_antitone_weight {N : Type*} [Fintype N] (s : N → ℝ)
    {dBar₁ dBar₂ d₁ d₂ : Option N → Option N → ℝ} {L : ℝ} {T : List N}
    (hne : T ≠ []) (hnd : T.Nodup) (hL : 0 ≤ L)
    (hd : ∀ a b, d₁ a b ≤ d₂ a b) (hdBar : ∀ a, dBar₁ a none ≤ dBar₂ a none) :
    rcValue s dBar₂ d₂ L (Optimization.tourArcFlow T) ≤
      rcValue s dBar₁ d₁ L (Optimization.tourArcFlow T) := by
  let x := Optimization.tourArcFlow T; rw [rcValue_def, rcValue_def]
  have hset : {v : ℝ | ∃ y, IsRCFeasible dBar₁ d₁ L x y ∧ v = rcObj s y} =
      rcObj s '' {y | IsRCFeasible dBar₁ d₁ L x y} := by ext v; simp [eq_comm]
  refine csSup_le_csSup (hset ▸ ((finite_isRCFeasible_y dBar₁ d₁ L x).image (rcObj s)).bddAbove)
    ⟨rcObj s x, x, by have hx0 := (isRCFeasible_suffixCancelFlow_iff dBar₂ d₂ L hne hnd
      (Nat.zero_le _)).mpr (by simpa using hL); rwa [suffixCancelFlow_zero T] at hx0, rfl⟩
    fun v ⟨y, hy, hv⟩ ↦ ⟨y, hy.mono_weight hd hdBar, hv⟩

/-- Planar Euclidean counterexample (`n = 2` customers on `EuclideanSpace ℝ (Fin 2)`):
`rcValue = 0` whereas `literalBackwardCheckingRecourse = -(s 0 + s 1) < 0`. -/
theorem exists_rcValue_ne_literalBackwardChecking_fin2 :
    ∃ (pos : Option (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (s : Fin 2 → ℝ) (d : Option (Fin 2) → Option (Fin 2) → ℝ) (L : ℝ) (T : List (Fin 2)),
      let dBar := euclideanWeights pos; let dHat := (1 / 5 : ℝ) • dBar
      T ≠ [] ∧ T.Nodup ∧ T.length = 2 ∧ (∀ i : Fin 2, 0 < s i) ∧ 0 < L ∧
        IsFirstStageFeasible dBar dHat L (Optimization.tourArcFlow T)
          (Optimization.tourOrderPotential T) ∧
        d ∈ boxUncertaintySet dBar dHat 1 ∧
        rcValue s dBar d L (Optimization.tourArcFlow T) = 0 ∧
        literalBackwardCheckingRecourse s d dBar L T = -(s 0 + s 1) ∧
        literalBackwardCheckingRecourse s d dBar L T < 0 ∧
        rcValue s dBar d L (Optimization.tourArcFlow T) ≠
          literalBackwardCheckingRecourse s d dBar L T := by
  let pos : Option (Fin 2) → EuclideanSpace ℝ (Fin 2)
    | none => WithLp.toLp 2 ![0, 0] | some 0 => WithLp.toLp 2 ![24, 0]
    | some 1 => WithLp.toLp 2 ![12, 5]
  let s : Fin 2 → ℝ := ![10, 20]; let dBar := euclideanWeights pos
  let dHat : Option (Fin 2) → Option (Fin 2) → ℝ := (1 / 5 : ℝ) • dBar
  let d := lowerExtremeWeight dBar dHat 1; let L : ℝ := 41; let T : List (Fin 2) := [0, 1]
  have hne : T ≠ [] := List.cons_ne_nil _ _; have hnd : T.Nodup := by decide
  have hd0 : dBar none (some 0) = 24 :=
    euclideanWeights_toLp_fin2 rfl rfl (by norm_num) (by norm_num)
  have hd0' : dBar (some 0) none = 24 := by simpa [dBar, dist_comm] using hd0
  have hd1 : dBar (some 0) (some 1) = 13 :=
    euclideanWeights_toLp_fin2 rfl rfl (by norm_num) (by norm_num)
  have hd2 : dBar (some 1) none = 13 :=
    euclideanWeights_toLp_fin2 rfl rfl (by norm_num) (by norm_num)
  have hfirst : IsFirstStageFeasible dBar dHat L (Optimization.tourArcFlow T)
      (Optimization.tourOrderPotential T) := by
    refine ⟨Optimization.isMTZTourFlow_tourArcFlow_tourOrderPotential hne hnd, ?_⟩
    rw [tourArcWeightSum_tourArcFlow hne hnd, show T.length - 1 = 1 from rfl,
      Finset.sum_range_one]
    have hlt1 : 0 + 1 < T.length := by decide
    simp only [T, List.head_cons, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
      hlt1, ↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ, dHat, Pi.smul_apply,
      smul_eq_mul, hd0, hd1, hd2, L]
    norm_num
  have hd_eq : ∀ a b, d a b = (4 / 5 : ℝ) * dBar a b := fun a b ↦ by
    simp only [d, lowerExtremeWeight_apply, dHat, Pi.smul_apply, smul_eq_mul]; ring
  have hlen : tourArcWeightSum d (Optimization.tourArcFlow T) = 40 := by
    rw [tourArcWeightSum_tourArcFlow hne hnd d]
    simp only [T, List.head_cons, List.getLast_cons (List.cons_ne_nil _ _),
      List.getLast_singleton, List.length_cons, List.length_nil, Nat.add_sub_cancel,
      Finset.sum_range_one, Nat.zero_add, Nat.lt_add_one, ↓reduceDIte, List.getElem_cons_zero,
      List.getElem_cons_succ, hd_eq, hd0, hd1, hd2]; norm_num
  have hpre1 : tourPrefixReturnLength d dBar T 1 = 216 / 5 := by
    rw [tourPrefixReturnLength_one d dBar (by decide)]
    simp only [T, List.getElem_cons_zero, hd_eq, hd0, hd0']; norm_num
  have hpre2 : tourPrefixReturnLength d dBar T 2 = 213 / 5 := by
    rw [tourPrefixReturnLength_succ d dBar le_rfl (by decide), tourPrefixDist_one d (by decide)]
    simp only [T, Nat.sub_self, List.getElem_cons_zero, List.getElem_cons_succ, hd_eq,
      hd0, hd1, hd2]; norm_num
  have hidx : backwardCheckingIndex d dBar L T = 0 := backwardCheckingIndex_eq_zero_iff.mpr
    fun k hk1 hk2 ↦ by
      rcases show k = 1 ∨ k = 2 by simp [T] at hk2; omega with rfl | rfl <;>
        norm_num [L, hpre1, hpre2]
  have hrc : rcValue s dBar d L (Optimization.tourArcFlow T) = 0 := by
    rw [rcValue_eq_repairedBackwardCheckingRecourse s dBar d L hne hnd (by norm_num [L])
      (fun i ↦ by fin_cases i <;> norm_num [s]), repairedBackwardCheckingRecourse_def]
    exact ite_eq_left_iff.mpr fun h ↦ by linarith [hlen]
  have hlit : literalBackwardCheckingRecourse s d dBar L T = -(s 0 + s 1) := by
    rw [literalBackwardCheckingRecourse_def, hidx]; simp [T, Finset.sum_range_succ]
  refine ⟨pos, s, d, L, T, hne, hnd, rfl, fun i ↦ by fin_cases i <;> norm_num [s],
    by norm_num [L], hfirst, lowerExtremeWeight_mem_boxUncertaintySet dBar dHat zero_le_one, hrc,
    hlit, by rw [hlit]; norm_num [s], by rw [hrc, hlit]; norm_num [s]⟩

/-- Planar Euclidean counterexample (`n = 1` customer on `EuclideanSpace ℝ (Fin 2)`):
`rcValue = -s 0 < 0` while `literalBackwardCheckingRecourse = 0`. -/
theorem exists_rcValue_ne_literalBackwardChecking_fin1 :
    ∃ (pos : Option (Fin 1) → EuclideanSpace ℝ (Fin 2)) (s : Fin 1 → ℝ)
      (dHat d : Option (Fin 1) → Option (Fin 1) → ℝ) (L : ℝ) (T : List (Fin 1)),
      let dBar := euclideanWeights pos
      dHat = (1 / 5 : ℝ) • dBar ∧ T ≠ [] ∧ T.Nodup ∧ T.length = 1 ∧ 0 < s 0 ∧ 0 < L ∧
        IsFirstStageFeasible dBar dHat L (Optimization.tourArcFlow T)
          (Optimization.tourOrderPotential T) ∧
        d ∈ boxUncertaintySet dBar dHat 1 ∧
        rcValue s dBar d L (Optimization.tourArcFlow T) = -s 0 ∧
        rcValue s dBar d L (Optimization.tourArcFlow T) < 0 ∧
        literalBackwardCheckingRecourse s d dBar L T = 0 ∧
        rcValue s dBar d L (Optimization.tourArcFlow T) ≠
          literalBackwardCheckingRecourse s d dBar L T := by
  let pos : Option (Fin 1) → EuclideanSpace ℝ (Fin 2)
    | none => WithLp.toLp 2 ![0, 0] | some 0 => WithLp.toLp 2 ![3, 4]
  let s : Fin 1 → ℝ := ![10]; let dBar := euclideanWeights pos
  let dHat : Option (Fin 1) → Option (Fin 1) → ℝ := (1 / 5 : ℝ) • dBar
  let d := upperExtremeWeight dBar dHat 1; let L : ℝ := 10; let T : List (Fin 1) := [0]
  have hne : T ≠ [] := List.cons_ne_nil _ _; have hnd : T.Nodup := by decide
  have hd0 : dBar none (some 0) = 5 :=
    euclideanWeights_toLp_fin2 rfl rfl (by norm_num) (by norm_num)
  have hd0' : dBar (some 0) none = 5 := by simpa [dBar, dist_comm] using hd0
  have hfirst : IsFirstStageFeasible dBar dHat L (Optimization.tourArcFlow T)
      (Optimization.tourOrderPotential T) := by
    refine ⟨Optimization.isMTZTourFlow_tourArcFlow_tourOrderPotential hne hnd, ?_⟩
    rw [tourArcWeightSum_tourArcFlow hne hnd]
    simp only [T, List.head_cons, List.getLast_singleton, List.length_cons, List.length_nil,
      Nat.sub_self, Finset.sum_range_zero, add_zero, dHat, Pi.smul_apply, smul_eq_mul,
      hd0, hd0', L]
    norm_num
  have hd_eq : ∀ a b, d a b = (6 / 5 : ℝ) * dBar a b := fun a b ↦ by
    simp only [d, upperExtremeWeight_apply, dHat, Pi.smul_apply, smul_eq_mul]; ring
  have hlen : tourArcWeightSum d (Optimization.tourArcFlow T) = 12 := by
    rw [tourArcWeightSum_tourArcFlow hne hnd d]
    simp only [T, List.head_cons, List.getLast_singleton, List.length_cons, List.length_nil,
      Nat.sub_self, Finset.sum_range_zero, add_zero, hd_eq, hd0, hd0']; norm_num
  have hpre1 : tourPrefixReturnLength d dBar T 1 = 11 := by
    rw [tourPrefixReturnLength_one d dBar (by decide)]
    simp only [T, List.getElem_cons_zero, hd_eq, hd0, hd0']; norm_num
  have hidx : backwardCheckingIndex d dBar L T = 0 := backwardCheckingIndex_eq_zero_iff.mpr
    fun k hk1 hk2 ↦ by obtain rfl : k = 1 := (by simp [T] at hk2; omega); norm_num [L, hpre1]
  have hrc : rcValue s dBar d L (Optimization.tourArcFlow T) = -s 0 := by
    rw [rcValue_eq_repairedBackwardCheckingRecourse s dBar d L hne hnd (by norm_num [L])
      (fun i ↦ by fin_cases i; norm_num [s]), repairedBackwardCheckingRecourse_def,
      ite_eq_right_iff.mpr fun h ↦ by linarith [hlen], ite_eq_left_iff.mpr fun h ↦ (h hidx).elim]
    simp [T]
  refine ⟨pos, s, dHat, d, L, T, rfl, hne, hnd, rfl, by norm_num [s], by norm_num [L], hfirst,
    upperExtremeWeight_mem_boxUncertaintySet dBar dHat zero_le_one, hrc,
    by rw [hrc]; norm_num [s], by rw [literalBackwardCheckingRecourse_def, hidx]; simp [T],
    by rw [hrc, literalBackwardCheckingRecourse_def, hidx]; simp [T]; norm_num [s]⟩

end BackwardChecking

end Papers.arxiv_1701_00090.Orienteering
