module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anumat Srivastava, "On winning strategies
   for Banach-Mazur games", arXiv:1710.02229 (v2), https://arxiv.org/abs/1710.02229. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PositionalGame.GeometricLine
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.MetricSpace.Basic

import PaperLib.Topology.Baire.BanachCategory
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.Rat

/-!
# Topological Category, Baire Spaces, and Finite Positional Games

This module formalizes Section 1 of Anumat Srivastava, *"On winning strategies for Banach-Mazur
games"* (`arXiv:1710.02229v2`, lines 40–114), covering dense subsets of metric spaces, the
shrinking-closed-ball proof of the Baire Category Theorem on complete metric spaces, nowhere dense
subsets and their countable unions, subsets of first and second category together with comeagre
subsets and their distinction on $\mathbb{R}$, Baire space characterizations, and finite positional
games $(X, \mathcal{F})$ illustrated on classic $3 \times 3$ Tic-Tac-Toe.

## Main declarations

- `Papers.arxiv_1710_02229.dense_iff_closure_eq_univ`,
  `Papers.arxiv_1710_02229.dense_iff_union_frontier_eq_univ`:
  characterizations of dense subsets $T \subseteq X$ via $\overline{T} = X$ and
  $T \cup \partial T = X$.
- `Papers.arxiv_1710_02229.exists_closedBall_subset_inter_ball`,
  `Papers.arxiv_1710_02229.exists_nested_closedBall_seq`,
  `Papers.arxiv_1710_02229.baire_category_theorem`,
  `Papers.arxiv_1710_02229.baire_category_theorem_one_le`:
  the single shrinking-closed-ball step, the nested closed-ball Cauchy construction, and the
  $0$-indexed and $1$-indexed formulations of the Baire Category Theorem on complete metric spaces.
- `Papers.arxiv_1710_02229.isNowhereDense_iff_interior_closure_eq_empty`,
  `Papers.arxiv_1710_02229.interior_ratCast_eq_empty_and_not_isNowhereDense`,
  `Papers.arxiv_1710_02229.exists_seq_interior_eq_empty_iUnion_interior_univ`:
  characterization of nowhere dense sets via $\mathrm{int}(\overline{Y}) = \emptyset$ and concrete
  witnesses on $\mathbb{R}$ distinguishing $\mathrm{int}(Y) = \emptyset$ from
  $\mathrm{int}(\overline{Y}) = \emptyset$.
- `Papers.arxiv_1710_02229.interior_iUnion_eq_empty_of_isNowhereDense`,
  `Papers.arxiv_1710_02229.interior_biUnion_one_le_eq_empty_of_isNowhereDense`:
  countable unions of nowhere dense subsets of a complete metric space have empty interior, proved
  directly from `baire_category_theorem` applied to $X \setminus \overline{E_n}$.
- `Papers.arxiv_1710_02229.isMeagre_iff_exists_eq_iUnion_isNowhereDense`,
  `Papers.arxiv_1710_02229.IsSecondCategory`,
  `Papers.arxiv_1710_02229.isSecondCategory_def`,
  `Papers.arxiv_1710_02229.isSecondCategory_iff`,
  `Papers.arxiv_1710_02229.IsComeagre`,
  `Papers.arxiv_1710_02229.isComeagre_def`,
  `Papers.arxiv_1710_02229.isComeagre_iff`,
  `Papers.arxiv_1710_02229.isComeagre_iff_mem_residual`,
  `Papers.arxiv_1710_02229.IsComeagre.isSecondCategory`,
  `Papers.arxiv_1710_02229.isSecondCategory_not_isMeagre_not_isComeagre_Ioo_real`:
  meagre sets as exact countable unions of nowhere dense sets, second-category and comeagre
  predicates, comeagre-implies-second-category in nonempty Baire spaces, and $(0, 1) \subseteq
  \mathbb{R}$ as a second-category set that is neither meagre nor comeagre.
- `Papers.arxiv_1710_02229.baireSpace_iff_dense_iInter`,
  `Papers.arxiv_1710_02229.baireSpace_iff_forall_isOpen_nonempty_isSecondCategory`,
  `Papers.arxiv_1710_02229.baireSpace_of_complete_metricSpace`:
  dense-intersection and second-category characterizations of Baire spaces, and deduction from
  `baire_category_theorem` that every complete metric space is a Baire space.
- `Papers.arxiv_1710_02229.PositionalGame`,
  `Papers.arxiv_1710_02229.PositionalGame.winningSets`,
  `Papers.arxiv_1710_02229.PositionalGame.board`,
  `Papers.arxiv_1710_02229.PositionalGame.board_eq_univ`,
  `Papers.arxiv_1710_02229.PositionalGame.FirstPlayerWins`,
  `Papers.arxiv_1710_02229.PositionalGame.firstPlayerWins_def`,
  `Papers.arxiv_1710_02229.PositionalGame.firstPlayerWins_iff`,
  `Papers.arxiv_1710_02229.PositionalGame.FirstPlayerDraws`,
  `Papers.arxiv_1710_02229.PositionalGame.firstPlayerDraws_def`,
  `Papers.arxiv_1710_02229.PositionalGame.firstPlayerDraws_iff`,
  `Papers.arxiv_1710_02229.ticTacToePositionalGame`,
  `Papers.arxiv_1710_02229.board_card_ticTacToePositionalGame`,
  `Papers.arxiv_1710_02229.firstPlayerDraws_ticTacToePositionalGame`:
  finite positional games $(X, \mathcal{F})$ with achievement-game win/draw predicates and the
  concrete $3 \times 3$ Tic-Tac-Toe benchmark.

## Source correspondence

- Source file: `Banach-Mazur.tex` (`arXiv:1710.02229v2`), Section 1 (lines 40–114):
  - Definition 1.1 (lines 42–44): `dense_iff_closure_eq_univ`,
    `dense_iff_union_frontier_eq_univ`.
  - Theorem 1.2 (lines 46–69): `exists_closedBall_subset_inter_ball`,
    `exists_nested_closedBall_seq`, `baire_category_theorem`, `baire_category_theorem_one_le`.
  - Definition 1.3 (lines 72–77): `isNowhereDense_iff_interior_closure_eq_empty`,
    `interior_ratCast_eq_empty_and_not_isNowhereDense`,
    `exists_seq_interior_eq_empty_iUnion_interior_univ`.
  - Corollary 1.4 (lines 80–86): `interior_iUnion_eq_empty_of_isNowhereDense`,
    `interior_biUnion_one_le_eq_empty_of_isNowhereDense`.
  - Remark after Corollary 1.4 (lines 89–92): `isMeagre_iff_exists_eq_iUnion_isNowhereDense`,
    `IsSecondCategory`, `isSecondCategory_def`, `isSecondCategory_iff`, `IsComeagre`,
    `isComeagre_def`, `isComeagre_iff`, `isComeagre_iff_mem_residual`,
    `IsComeagre.isSecondCategory`, `isSecondCategory_not_isMeagre_not_isComeagre_Ioo_real`.
  - Definition 1.5 and following Remark (lines 95–101): `baireSpace_iff_dense_iInter`,
    `baireSpace_iff_forall_isOpen_nonempty_isSecondCategory`,
    `baireSpace_of_complete_metricSpace`.
  - Definition 1.6 (lines 104–107): `PositionalGame`, `PositionalGame.board`,
    `PositionalGame.board_eq_univ`, `PositionalGame.FirstPlayerWins`,
    `PositionalGame.firstPlayerWins_def`, `PositionalGame.firstPlayerWins_iff`,
    `PositionalGame.FirstPlayerDraws`, `PositionalGame.firstPlayerDraws_def`,
    `PositionalGame.firstPlayerDraws_iff`, `ticTacToePositionalGame`,
    `board_card_ticTacToePositionalGame`, `firstPlayerDraws_ticTacToePositionalGame`.
  - Definition 1.7 (lines 110–112): informal prose introducing perfect information in preparation
    for the full-history strategy formulation of the Banach–Mazur game in Sections 2–3.

## Formalization notes

- In Definition 1.3 (line 75 of `arXiv:1710.02229v2`), after stating verbally that a subset $Y$ of
  a metric space $X$ is nowhere dense if $\overline{Y}$ has no interior points, the displayed
  formula writes $\mathrm{int}(Y) = \emptyset$ rather than $\mathrm{int}(\overline{Y}) = \emptyset$.
  The theorem `isNowhereDense_iff_interior_closure_eq_empty` formalizes the verbal definition
  $\mathrm{int}(\overline{Y}) = \emptyset$, while `interior_ratCast_eq_empty_and_not_isNowhereDense`
  and `exists_seq_interior_eq_empty_iUnion_interior_univ` exhibit $\mathbb{Q} \subseteq \mathbb{R}$
  and $\mathbb{R} \setminus \mathbb{Q}$ showing that $\mathrm{int}(Y) = \emptyset$ neither implies
  nowhere density nor suffices for Corollary 1.4 on the complete metric space $\mathbb{R}$.
-/

public section

namespace Papers.arxiv_1710_02229

/-! ### Dense Subsets of Metric Spaces -/

section DenseSubsets

variable {X : Type*} [MetricSpace X] {T : Set X}

/-- A subset $T$ of a metric space $X$ is dense in $X$ if and only if its closure equals $X$. -/
theorem dense_iff_closure_eq_univ : Dense T ↔ closure T = Set.univ :=
  dense_iff_closure_eq

/-- A subset $T$ of a metric space $X$ is dense in $X$ if and only if $T \cup \partial T = X$. -/
theorem dense_iff_union_frontier_eq_univ : Dense T ↔ T ∪ frontier T = Set.univ := by
  rw [dense_iff_closure_eq, closure_eq_self_union_frontier]

end DenseSubsets

/-! ### Shrinking Closed Balls and the Baire Category Theorem -/

section BaireCategoryTheorem

/-- Given a dense open subset $U$ of a metric space $X$, a center $x \in X$, a radius $\varepsilon
> 0$, and an upper bound $\mathrm{bound} > 0$, there exist $y \in X$ and $r \in \mathbb{R}$ with
$0 < r < \mathrm{bound}$ whose closed ball $\overline{B(y; r)}$ is contained in
$U \cap B(x; \varepsilon)$. -/
theorem exists_closedBall_subset_inter_ball {X : Type*} [MetricSpace X] {U : Set X}
    (hUo : IsOpen U) (hUd : Dense U) (x : X) {ε bound : ℝ} (hε : 0 < ε) (hbound : 0 < bound) :
    ∃ y : X, ∃ r : ℝ, 0 < r ∧ r < bound ∧
      Metric.closedBall y r ⊆ U ∩ Metric.ball x ε := by
  obtain ⟨y, hyB, hyU⟩ :=
    hUd.inter_open_nonempty (Metric.ball x ε) Metric.isOpen_ball ⟨x, Metric.mem_ball_self hε⟩
  obtain ⟨δ, hδ, hδSub⟩ :=
    Metric.isOpen_iff.mp (hUo.inter Metric.isOpen_ball) y ⟨hyU, hyB⟩
  have hMin : 0 < min δ bound := lt_min hδ hbound
  refine ⟨y, min δ bound / 2, half_pos hMin, ?_, ?_⟩
  · exact (half_lt_self hMin).trans_le (min_le_right δ bound)
  · have hrδ : min δ bound / 2 < δ := (half_lt_self hMin).trans_le (min_le_left δ bound)
    exact (Metric.closedBall_subset_ball hrδ).trans hδSub

/-- In a complete metric space $X$, for any sequence $(U_n)_{n \in \mathbb{N}}$ of dense open
subsets and any open ball $B(x; \varepsilon)$ with $\varepsilon > 0$, there exist sequences
$(y_n)_{n \in \mathbb{N}}$ in $X$ and $(r_n)_{n \in \mathbb{N}}$ in $\mathbb{R}$ satisfying
$0 < r_n < \frac{1}{n + 1}$, $\overline{B(y_0; r_0)} \subseteq U_0 \cap B(x; \varepsilon)$, and
$\overline{B(y_{n + 1}; r_{n + 1})} \subseteq U_{n + 1} \cap B(y_n; r_n)$ for all $n$, whose centers
converge to a limit $z \in B(x; \varepsilon) \cap \bigcap_{n \in \mathbb{N}} U_n$. -/
theorem exists_nested_closedBall_seq {X : Type*} [MetricSpace X] [CompleteSpace X]
    {U : ℕ → Set X} (hUo : ∀ n, IsOpen (U n)) (hUd : ∀ n, Dense (U n))
    (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (y : ℕ → X) (r : ℕ → ℝ),
      (∀ n, 0 < r n ∧ r n < 1 / ((n : ℝ) + 1)) ∧
      Metric.closedBall (y 0) (r 0) ⊆ U 0 ∩ Metric.ball x ε ∧
      (∀ n, Metric.closedBall (y (n + 1)) (r (n + 1)) ⊆ U (n + 1) ∩ Metric.ball (y n) (r n)) ∧
      ∃ z : X, Filter.Tendsto y Filter.atTop (nhds z) ∧
        z ∈ Metric.ball x ε ∧ z ∈ ⋂ n, U n := by
  have hBoundPos : ∀ n : ℕ, 0 < (1 : ℝ) / ((n : ℝ) + 1) := fun n ↦ by positivity
  let hBase := exists_closedBall_subset_inter_ball (hUo 0) (hUd 0) x hε (hBoundPos 0)
  let base : { p : X × ℝ // 0 < p.2 } :=
    ⟨(hBase.choose, hBase.choose_spec.choose), hBase.choose_spec.choose_spec.1⟩
  let step : ℕ → { p : X × ℝ // 0 < p.2 } → { p : X × ℝ // 0 < p.2 } :=
    fun n p ↦
      let hNext := exists_closedBall_subset_inter_ball
        (hUo (n + 1)) (hUd (n + 1)) p.1.1 p.2 (hBoundPos (n + 1))
      ⟨(hNext.choose, hNext.choose_spec.choose), hNext.choose_spec.choose_spec.1⟩
  let seq : ℕ → { p : X × ℝ // 0 < p.2 } := Nat.rec base step
  let y : ℕ → X := fun n ↦ (seq n).1.1
  let r : ℕ → ℝ := fun n ↦ (seq n).1.2
  have hr : ∀ n, 0 < r n ∧ r n < 1 / ((n : ℝ) + 1) := by
    intro n
    cases n with
    | zero =>
      exact ⟨hBase.choose_spec.choose_spec.1, hBase.choose_spec.choose_spec.2.1⟩
    | succ n =>
      exact ⟨(seq (n + 1)).2,
        (exists_closedBall_subset_inter_ball
          (hUo (n + 1)) (hUd (n + 1)) (seq n).1.1 (seq n).2
          (hBoundPos (n + 1))).choose_spec.choose_spec.2.1⟩
  have hSub0 : Metric.closedBall (y 0) (r 0) ⊆ U 0 ∩ Metric.ball x ε :=
    hBase.choose_spec.choose_spec.2.2
  have hSubSucc :
      ∀ n, Metric.closedBall (y (n + 1)) (r (n + 1)) ⊆ U (n + 1) ∩ Metric.ball (y n) (r n) :=
    fun n ↦
      (exists_closedBall_subset_inter_ball
        (hUo (n + 1)) (hUd (n + 1)) (seq n).1.1 (seq n).2
        (hBoundPos (n + 1))).choose_spec.choose_spec.2.2
  have hNest : ∀ {n m : ℕ}, n ≤ m →
      Metric.closedBall (y m) (r m) ⊆ Metric.closedBall (y n) (r n) := by
    intro n m hnm
    induction m with
    | zero =>
      obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hnm
      exact Set.Subset.rfl
    | succ m ih =>
      rcases Nat.of_le_succ hnm with hle | rfl
      · exact ((hSubSucc m).trans Set.inter_subset_right).trans
          (Metric.ball_subset_closedBall.trans (ih hle))
      · exact Set.Subset.rfl
  have hyMem : ∀ {n m : ℕ}, n ≤ m → y m ∈ Metric.closedBall (y n) (r n) := fun hnm ↦
    hNest hnm (Metric.mem_closedBall_self (hr _).1.le)
  have hCauchy : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hδ)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmDist : dist (y m) (y N) < δ / 2 :=
      (Metric.mem_closedBall.mp (hyMem hm)).trans_lt ((hr N).2.trans hN)
    have hnDist : dist (y n) (y N) < δ / 2 :=
      (Metric.mem_closedBall.mp (hyMem hn)).trans_lt ((hr N).2.trans hN)
    calc dist (y m) (y n)
        ≤ dist (y m) (y N) + dist (y n) (y N) := dist_triangle_right (y m) (y n) (y N)
      _ < δ / 2 + δ / 2 := add_lt_add hmDist hnDist
      _ = δ := add_halves δ
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hzMem : ∀ n, z ∈ Metric.closedBall (y n) (r n) := fun n ↦
    Metric.isClosed_closedBall.mem_of_tendsto hz
      (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hyMem hm⟩)
  refine ⟨y, r, hr, hSub0, hSubSucc, z, hz, (hSub0 (hzMem 0)).2, Set.mem_iInter.mpr ?_⟩
  intro n
  cases n with
  | zero => exact (hSub0 (hzMem 0)).1
  | succ n => exact (hSubSucc n (hzMem (n + 1))).1

/-- Baire Category Theorem for $0$-indexed sequences: in a complete metric space $X$, the
intersection $\bigcap_{n \in \mathbb{N}} U_n$ of any sequence of dense open subsets is dense in
$X$. -/
theorem baire_category_theorem {X : Type*} [MetricSpace X] [CompleteSpace X]
    {U : ℕ → Set X} (hUo : ∀ n, IsOpen (U n)) (hUd : ∀ n, Dense (U n)) :
    Dense (⋂ n, U n) := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨_, _, _, _, _, z, _, hzBall, hzInter⟩ := exists_nested_closedBall_seq hUo hUd x hε
  exact ⟨z, hzBall, hzInter⟩

/-- Baire Category Theorem for $1$-indexed sequences: in a complete metric space $X$, if $U_n$ is
open and dense in $X$ for every $n \ge 1$, then $\bigcap_{n \ge 1} U_n$ is dense in $X$. -/
theorem baire_category_theorem_one_le {X : Type*} [MetricSpace X] [CompleteSpace X]
    {U : ℕ → Set X} (hUo : ∀ n ≥ 1, IsOpen (U n)) (hUd : ∀ n ≥ 1, Dense (U n)) :
    Dense (⋂ n ≥ 1, U n) := by
  have hEq : (⋂ n ≥ 1, U n) = ⋂ k : ℕ, U (k + 1) := by
    ext z
    simp only [Set.mem_iInter]
    refine ⟨fun h k ↦ h (k + 1) (Nat.le_add_left 1 k), fun h n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact h k
  rw [hEq]
  exact baire_category_theorem
    (fun k ↦ hUo (k + 1) (Nat.le_add_left 1 k))
    (fun k ↦ hUd (k + 1) (Nat.le_add_left 1 k))

end BaireCategoryTheorem

/-! ### Nowhere Dense Subsets and Empty-Interior Discrepancy Witnesses -/

section NowhereDense

/-- A subset $Y$ of a metric space $X$ is nowhere dense if and only if the interior of its closure
is empty ($\mathrm{int}(\overline{Y}) = \emptyset$). -/
theorem isNowhereDense_iff_interior_closure_eq_empty {X : Type*} [MetricSpace X] {Y : Set X} :
    IsNowhereDense Y ↔ interior (closure Y) = ∅ :=
  Iff.rfl

/-- On the complete metric space $\mathbb{R}$, the rational subset $\mathbb{Q} \subseteq \mathbb{R}$
has empty interior ($\mathrm{int}(\mathbb{Q}) = \emptyset$), whereas the interior of its closure is
all of $\mathbb{R}$ ($\mathrm{int}(\overline{\mathbb{Q}}) = \mathbb{R}$), so $\mathbb{Q}$ is not
nowhere dense in $\mathbb{R}$. -/
theorem interior_ratCast_eq_empty_and_not_isNowhereDense :
    interior (Set.range ((↑) : ℚ → ℝ)) = ∅ ∧
      interior (closure (Set.range ((↑) : ℚ → ℝ))) = Set.univ ∧
      ¬ IsNowhereDense (Set.range ((↑) : ℚ → ℝ)) := by
  have hInt : interior (Set.range ((↑) : ℚ → ℝ)) = ∅ :=
    baireSpace_iff_forall_isMeagre_interior_eq_empty.mp inferInstance _ isMeagre_range_ratCast_real
  have hIntCl : interior (closure (Set.range ((↑) : ℚ → ℝ))) = Set.univ := by
    rw [Rat.denseRange_cast.closure_eq, interior_univ]
  refine ⟨hInt, hIntCl, fun hNd ↦ ?_⟩
  rw [isNowhereDense_iff_interior_closure_eq_empty, hIntCl] at hNd
  exact Set.univ_nonempty.ne_empty hNd

/-- There exists a sequence $(E_n)_{n \in \mathbb{N}}$ of subsets of the complete metric space
$\mathbb{R}$ such that $\mathrm{int}(E_n) = \emptyset$ for every $n \in \mathbb{N}$, yet
$\mathrm{int}\left(\bigcup_{n \in \mathbb{N}} E_n\right) = \mathbb{R}$. -/
theorem exists_seq_interior_eq_empty_iUnion_interior_univ :
    ∃ E : ℕ → Set ℝ, (∀ n, interior (E n) = ∅) ∧ interior (⋃ n, E n) = Set.univ := by
  let Q : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  let E : ℕ → Set ℝ
    | 0 => Q
    | _ + 1 => Qᶜ
  refine ⟨E, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact interior_ratCast_eq_empty_and_not_isNowhereDense.1
    | succ _ =>
      change interior Qᶜ = ∅
      rw [interior_compl, Rat.denseRange_cast.closure_eq, Set.compl_univ]
  · have hUnion : (⋃ n, E n) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx : x ∈ Q
      · exact ⟨0, hx⟩
      · exact ⟨1, hx⟩
    rw [hUnion, interior_univ]

/-! ### Countable Unions of Nowhere Dense Sets in Complete Metric Spaces -/

/-- In a complete metric space $X$, the union $\bigcup_{n \in \mathbb{N}} E_n$ of any sequence of
nowhere dense subsets has empty interior, deduced directly from `baire_category_theorem` applied to
$U_n = X \setminus \overline{E_n}$. -/
theorem interior_iUnion_eq_empty_of_isNowhereDense {X : Type*} [MetricSpace X] [CompleteSpace X]
    {E : ℕ → Set X} (hE : ∀ n, IsNowhereDense (E n)) :
    interior (⋃ n, E n) = ∅ := by
  have hUo : ∀ n, IsOpen (closure (E n))ᶜ := fun _ ↦ isClosed_closure.isOpen_compl
  have hUd : ∀ n, Dense (closure (E n))ᶜ := fun n ↦ by
    rw [dense_iff_closure_eq_univ, closure_compl,
      isNowhereDense_iff_interior_closure_eq_empty.mp (hE n), Set.compl_empty]
  have hDenseInter : Dense (⋂ n, (closure (E n))ᶜ) := baire_category_theorem hUo hUd
  have hSub : (⋂ n, (closure (E n))ᶜ) ⊆ (⋃ n, E n)ᶜ := by
    rw [← Set.compl_iUnion]
    exact Set.compl_subset_compl.mpr (Set.iUnion_mono fun _ ↦ subset_closure)
  have hDenseCompl : Dense (⋃ n, E n)ᶜ := hDenseInter.mono hSub
  rw [dense_iff_closure_eq_univ, closure_compl] at hDenseCompl
  exact Set.compl_univ_iff.mp hDenseCompl

/-- $1$-indexed form: in a complete metric space $X$, if $E_n$ is nowhere dense in $X$ for every
$n \ge 1$, then $\bigcup_{n \ge 1} E_n$ has empty interior. -/
theorem interior_biUnion_one_le_eq_empty_of_isNowhereDense
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    {E : ℕ → Set X} (hE : ∀ n ≥ 1, IsNowhereDense (E n)) :
    interior (⋃ n ≥ 1, E n) = ∅ := by
  have hEq : (⋃ n ≥ 1, E n) = ⋃ k : ℕ, E (k + 1) := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨?_, fun ⟨k, hk⟩ ↦ ⟨k + 1, Nat.le_add_left 1 k, hk⟩⟩
    rintro ⟨n, hn, hx⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact ⟨k, hx⟩
  rw [hEq]
  exact interior_iUnion_eq_empty_of_isNowhereDense fun k ↦ hE (k + 1) (Nat.le_add_left 1 k)

end NowhereDense

/-! ### Meagre, Second-Category, and Comeagre Subsets -/

section CategoryNomenclature

/-- A subset $s$ of a topological space $X$ is meagre (of the first category) if and only if $s$ is
equal to a countable union $\bigcup_{n \in \mathbb{N}} E_n$ of nowhere dense subsets of $X$. -/
theorem isMeagre_iff_exists_eq_iUnion_isNowhereDense {X : Type*} [TopologicalSpace X] {s : Set X} :
    IsMeagre s ↔ ∃ E : ℕ → Set X, (∀ n, IsNowhereDense (E n)) ∧ s = ⋃ n, E n := by
  constructor
  · intro hs
    obtain ⟨S, hSnd, hScnt, hsSub⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hs
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · rw [Set.sUnion_empty, Set.subset_empty_iff] at hsSub
      exact ⟨fun _ ↦ ∅, fun _ ↦ isNowhereDense_empty, by simp [hsSub]⟩
    · obtain ⟨f, rfl⟩ := hScnt.exists_eq_range hSne
      rw [Set.sUnion_range] at hsSub
      refine ⟨fun n ↦ f n ∩ s, fun n ↦ (hSnd (f n) ⟨n, rfl⟩).mono Set.inter_subset_left, ?_⟩
      rw [← Set.iUnion_inter, Set.inter_eq_self_of_subset_right hsSub]
  · rintro ⟨E, hE, rfl⟩
    exact isMeagre_iUnion fun n ↦ (hE n).isMeagre

/-- A subset $s$ of a topological space $X$ is of the *second category* in $X$ if it is not of the
first category (that is, not meagre in $X$). -/
def IsSecondCategory {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ¬ IsMeagre s

/-- Explicit equational unfolding of `IsSecondCategory`. -/
lemma isSecondCategory_def {X : Type*} [TopologicalSpace X] (s : Set X) :
    IsSecondCategory s = ¬ IsMeagre s := by
  rfl

/-- Unfolding characterization of `IsSecondCategory`. -/
@[simp, grind =]
lemma isSecondCategory_iff {X : Type*} [TopologicalSpace X] {s : Set X} :
    IsSecondCategory s ↔ ¬ IsMeagre s := by
  rfl

/-- A subset $s$ of a topological space $X$ is *comeagre* in $X$ if its complement $X \setminus s$
is meagre in $X$. -/
def IsComeagre {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  IsMeagre sᶜ

/-- Explicit equational unfolding of `IsComeagre`. -/
lemma isComeagre_def {X : Type*} [TopologicalSpace X] (s : Set X) :
    IsComeagre s = IsMeagre sᶜ := by
  rfl

/-- Unfolding characterization of `IsComeagre`. -/
@[simp, grind =]
lemma isComeagre_iff {X : Type*} [TopologicalSpace X] {s : Set X} :
    IsComeagre s ↔ IsMeagre sᶜ := by
  rfl

/-- A subset $s$ of a topological space $X$ is comeagre if and only if $s$ belongs to the residual
filter `residual X`. -/
theorem isComeagre_iff_mem_residual {X : Type*} [TopologicalSpace X] {s : Set X} :
    IsComeagre s ↔ s ∈ residual X := by
  rw [isComeagre_iff, IsMeagre, compl_compl]

/-- In a nonempty Baire space $X$, every comeagre subset is of the second category in $X$. -/
theorem IsComeagre.isSecondCategory {X : Type*} [TopologicalSpace X] [Nonempty X] [BaireSpace X]
    {s : Set X} (hs : IsComeagre s) :
    IsSecondCategory s := by
  rw [isSecondCategory_iff]
  intro hm
  have hUniv : IsMeagre (Set.univ : Set X) := by
    rw [← Set.union_compl_self s]
    exact hm.union hs
  exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty hUniv

/-- In $\mathbb{R}$, the open unit interval $(0, 1)$ is of the second category and hence not meagre,
yet it is also not comeagre, witnessing that second category is strictly weaker than comeagre. -/
theorem isSecondCategory_not_isMeagre_not_isComeagre_Ioo_real :
    IsSecondCategory (Set.Ioo (0 : ℝ) 1) ∧
      ¬ IsMeagre (Set.Ioo (0 : ℝ) 1) ∧
      ¬ IsComeagre (Set.Ioo (0 : ℝ) 1) := by
  refine ⟨isSecondCategory_iff.mpr not_isMeagre_Ioo_zero_one_real,
    not_isMeagre_Ioo_zero_one_real, fun hc ↦ ?_⟩
  rw [isComeagre_iff] at hc
  have hSub : Set.Ioo (1 : ℝ) 2 ⊆ (Set.Ioo (0 : ℝ) 1)ᶜ := by
    intro x hx hx01
    exact lt_asymm hx.1 hx01.2
  exact not_isMeagre_of_isOpen isOpen_Ioo (Set.nonempty_Ioo.mpr one_lt_two) (hc.mono hSub)

end CategoryNomenclature

/-! ### Baire Spaces and Complete Metric Spaces -/

section BaireSpaces

/-- A topological space $X$ is a Baire space if and only if for every countable sequence
$(U_n)_{n \in \mathbb{N}}$ of dense open subsets of $X$, the intersection
$\bigcap_{n \in \mathbb{N}} U_n$ is dense in $X$. -/
theorem baireSpace_iff_dense_iInter {X : Type*} [TopologicalSpace X] :
    BaireSpace X ↔ ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ n, Dense (U n)) → Dense (⋂ n, U n) :=
  ⟨fun h U hUo hUd ↦ h.baire_property U hUo hUd, fun h ↦ ⟨h⟩⟩

/-- A topological space $X$ is a Baire space if and only if every nonempty open subset of $X$ is of
the second category in $X$. -/
theorem baireSpace_iff_forall_isOpen_nonempty_isSecondCategory {X : Type*} [TopologicalSpace X] :
    BaireSpace X ↔ ∀ U : Set X, IsOpen U → U.Nonempty → IsSecondCategory U := by
  simpa only [isSecondCategory_iff] using
    (baireSpace_iff_forall_isOpen_nonempty_not_isMeagre (X := X))

/-- Every complete metric space is a Baire space, deduced directly from
`baire_category_theorem`. -/
theorem baireSpace_of_complete_metricSpace (X : Type*) [MetricSpace X] [CompleteSpace X] :
    BaireSpace X :=
  baireSpace_iff_dense_iInter.mpr fun _ hUo hUd ↦ baire_category_theorem hUo hUd

end BaireSpaces

/-! ### Finite Positional Games -/

section PositionalGames

/-- A finite positional game $(X, \mathcal{F})$ on a finite set of positions $X$, specified by its
family `winningSets` ($\mathcal{F}$) of winning subsets of the board $X$. -/
@[ext]
structure PositionalGame (X : Type*) [Fintype X] where
  /-- The family $\mathcal{F}$ of winning subsets of the finite board $X$. -/
  winningSets : Set (Finset X)

namespace PositionalGame

/-- The finite board $X$ of a positional game $(X, \mathcal{F})$, represented as `Finset.univ`. -/
def board {X : Type*} [Fintype X] (_ : PositionalGame X) : Finset X :=
  Finset.univ

/-- The board of any positional game on $X$ equals `Finset.univ`. -/
@[simp, grind =]
lemma board_eq_univ {X : Type*} [Fintype X] (G : PositionalGame X) :
    G.board = Finset.univ := by
  rfl

/-- The first player has a winning strategy from the empty board in the Maker–Maker achievement
play of the finite positional game $G$. -/
def FirstPlayerWins {X : Type*} [Fintype X] [DecidableEq X] (G : PositionalGame X) : Prop :=
  Combinatorics.MoverWins G.board G.winningSets ∅ ∅

/-- Explicit equational unfolding of `PositionalGame.FirstPlayerWins`. -/
lemma firstPlayerWins_def {X : Type*} [Fintype X] [DecidableEq X] (G : PositionalGame X) :
    G.FirstPlayerWins = Combinatorics.MoverWins G.board G.winningSets ∅ ∅ := by
  rfl

/-- Unfolding characterization of `PositionalGame.FirstPlayerWins`. -/
@[simp, grind =]
lemma firstPlayerWins_iff {X : Type*} [Fintype X] [DecidableEq X] {G : PositionalGame X} :
    G.FirstPlayerWins ↔ Combinatorics.MoverWins Finset.univ G.winningSets ∅ ∅ := by
  rfl

/-- The first player can force at least a draw from the empty board in the Maker–Maker achievement
play of the finite positional game $G$. -/
def FirstPlayerDraws {X : Type*} [Fintype X] [DecidableEq X] (G : PositionalGame X) : Prop :=
  Combinatorics.MoverDraws G.board G.winningSets ∅ ∅

/-- Explicit equational unfolding of `PositionalGame.FirstPlayerDraws`. -/
lemma firstPlayerDraws_def {X : Type*} [Fintype X] [DecidableEq X] (G : PositionalGame X) :
    G.FirstPlayerDraws = Combinatorics.MoverDraws G.board G.winningSets ∅ ∅ := by
  rfl

/-- Unfolding characterization of `PositionalGame.FirstPlayerDraws`. -/
@[simp, grind =]
lemma firstPlayerDraws_iff {X : Type*} [Fintype X] [DecidableEq X] {G : PositionalGame X} :
    G.FirstPlayerDraws ↔ Combinatorics.MoverDraws Finset.univ G.winningSets ∅ ∅ := by
  rfl

end PositionalGame

/-- Classic $3 \times 3$ Tic-Tac-Toe realized as a finite positional game on the $9$-cell grid
$\mathrm{Fin}\,2 \to \mathrm{Fin}\,3$ with upward-closed geometric-line winning sets. -/
def ticTacToePositionalGame : PositionalGame (Fin 2 → Fin 3) where
  winningSets := Combinatorics.ticTacToeUpperFamily 3 2

/-- The board of `ticTacToePositionalGame` has cardinality $9$. -/
theorem board_card_ticTacToePositionalGame : ticTacToePositionalGame.board.card = 9 := by
  decide

/-- In $3 \times 3$ Tic-Tac-Toe (`ticTacToePositionalGame`), the first player can force at least a
draw from the empty board. -/
theorem firstPlayerDraws_ticTacToePositionalGame : ticTacToePositionalGame.FirstPlayerDraws := by
  exact Combinatorics.moverDraws_ticTacToe 3 2

end PositionalGames

end Papers.arxiv_1710_02229

end
