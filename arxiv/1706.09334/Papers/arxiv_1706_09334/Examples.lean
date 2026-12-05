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

public import Papers.arxiv_1706_09334.BoolMonitor
public import Papers.arxiv_1706_09334.QuantMonitor

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Concrete Spatial and Spatio-Temporal Examples from SSTL

Formalizes the concrete running examples and case-study property checks from `arXiv:1706.09334v4`,
verifying non-vacuity and intended behavior directly on the canonical `WeightedSpace`,
`Formula`, `boolSat`, `quantSat`, `boolSurround`, and `chi` declarations:

1. **9×5 Grid Example (`SSTL.tex`, Section 3.2, Figure 1)**: constructs the unit-weight 9×5 grid
   (`fig1WeightedSpace`), its node coloring (`green`, `blue`, `yellow`, `pink`, `orange`), exact
   Manhattan shortest-path distances, and machine-checked proofs of all caption claims:
   - `orange` at `(0, 0)` satisfies $\diamonddiamond_{[3, 5]} \mathrm{pink}$ (`pink` at `(1, 3)`,
     distance `4`),
   - `orange` at `(0, 0)` satisfies $\boxbox_{[2, 3]} \mathrm{yellow}$,
   - every green cell satisfies $\mathrm{green} \mathbin{\mathcal{S}_{[0, 100]}} \mathrm{blue}$,
   - the dark green cell `(6, 2)` (`(7, 3)` in 1-based indexing) satisfies
     $\mathrm{green} \mathbin{\mathcal{S}_{[2, 3]}} \mathrm{blue}$, while corner green cell
     `(5, 1)` (`(6, 2)` in 1-based indexing) fails $\mathrm{green} \mathbin{\mathcal{S}_{[2, 3]}}
     \mathrm{blue}$ (confirming the caption claim that only the center dark green cell satisfies
     the tight band).
2. **Turing Pattern Formation & Perturbation Formulas (`SSTL.tex`, §§3.3–3.5)**: defines the
   formulas $\phi_{\mathrm{spot}}$, $\phi_{\mathrm{spotFormation}}$, $\phi_{\mathrm{pattern}}$,
   and $\phi_{\mathrm{pert}}$ and proves intended-domain witness theorems establishing their
   Boolean and positive quantitative satisfaction on structured spatial grids, as well as a
   disruption witness failing $\phi_{\mathrm{pattern}}$.
3. **Bike-Sharing Case Study Properties (`caseStudy2.tex`, §6.2)**: defines $\phi_1$, $\phi_2$,
   $\phi_3$, $\psi_1$, $\psi_3$ and establishes intended-domain witnesses.

## Main declarations

- `Papers.arxiv_1706_09334.gridWeightedSpace`: canonical unit-weight 4-neighbor `n × m`
  rectangular grid.
- `Papers.arxiv_1706_09334.fig1WeightedSpace`: 9×5 unit-weight grid from Figure 1 (`SSTL.tex`).
- `Papers.arxiv_1706_09334.fig1_orange_satisfies_somewhere_pink`,
  `Papers.arxiv_1706_09334.fig1_orange_satisfies_everywhere_yellow`,
  `Papers.arxiv_1706_09334.fig1_all_green_satisfies_surrounded_wide`,
  `Papers.arxiv_1706_09334.fig1_darkGreen_satisfies_surrounded_tight`,
  `Papers.arxiv_1706_09334.fig1_nonCenterGreen_not_satisfies_surrounded_tight`: Figure 1 caption
  properties.
- `Papers.arxiv_1706_09334.spotFormula`, `Papers.arxiv_1706_09334.spotFormationFormula`,
  `Papers.arxiv_1706_09334.patternFormula`, `Papers.arxiv_1706_09334.pertFormula`: Turing
  reaction-diffusion properties with intended-domain satisfaction and falsification lemmas.
- `Papers.arxiv_1706_09334.bssPhi1`, `Papers.arxiv_1706_09334.bssPhi2`,
  `Papers.arxiv_1706_09334.bssPhi3`, `Papers.arxiv_1706_09334.bssPsi1`,
  `Papers.arxiv_1706_09334.bssPsi3`: bike-sharing properties with intended-domain witnesses.

## Source correspondence

- `SSTL.tex`, Section 3.2 (Figure 1): `gridWeightedSpace`, `fig1WeightedSpace`, and `fig1_*`
  theorems.
- `SSTL.tex`, Sections 3.3–3.5 (Examples 3.2–3.3, 3.8–3.10; Equations `(3.3)`–`(3.6)`):
  `spotFormula`, `spotFormationFormula`, `patternFormula`, `pertFormula`, `turing_pattern_witness`,
  `turing_pert_witness`.
- `caseStudy2.tex`, Section 6.2 (Equations `(6.1)`–`(6.5)`): `bssPhi1`, `bssPhi2`, `bssPhi3`,
  `bssPsi1`, `bssPsi3`, `bss_witness`.
-/

public section

namespace Papers.arxiv_1706_09334

section RectangularGrid

/-- Four-neighbor adjacency predicate on a rectangular grid `Fin w × Fin h`. -/
@[expose] def gridAdj {w h : ℕ} (p q : Fin w × Fin h) : Prop :=
  (p.2 = q.2 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1)) ∨
  (p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1))

/-- Unit-weight 4-neighbor rectangular grid graph on `Fin w × Fin h`. -/
@[expose] def gridWeightedSpace (w h : ℕ) : WeightedSpace (Fin w × Fin h) where
  graph :=
    { Adj := gridAdj
      symm := ⟨by
        intro p q hpq
        rcases hpq with ⟨h2, h1 | h1⟩ | ⟨h1, h2 | h2⟩
        · exact Or.inl ⟨h2.symm, Or.inr h1⟩
        · exact Or.inl ⟨h2.symm, Or.inl h1⟩
        · exact Or.inr ⟨h1.symm, Or.inr h2⟩
        · exact Or.inr ⟨h1.symm, Or.inl h2⟩⟩
      loopless := ⟨by
        intro p hp
        rcases hp with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega⟩ }
  weight := fun _ _ ↦ 1
  posEdgeWeight := ⟨fun _ _ _ ↦ one_pos, fun _ _ ↦ rfl⟩

private lemma grid_adj_manhattan {w h : ℕ} {p q : Fin w × Fin h}
    (hadj : (gridWeightedSpace w h).graph.Adj p q) :
    (p.1.1 - q.1.1 : ℤ).natAbs + (p.2.1 - q.2.1 : ℤ).natAbs = 1 := by
  change gridAdj p q at hadj
  rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h1, h2 | h2⟩
  · have : p.2.1 = q.2.1 := congrArg Fin.val h2
    omega
  · have : p.2.1 = q.2.1 := congrArg Fin.val h2
    omega
  · have : p.1.1 = q.1.1 := congrArg Fin.val h1
    omega
  · have : p.1.1 = q.1.1 := congrArg Fin.val h1
    omega

private lemma walk_manhattan_le_weight {w h : ℕ} {p q : Fin w × Fin h}
    (walk : (gridWeightedSpace w h).graph.Walk p q) :
    ((p.1.1 - q.1.1 : ℤ).natAbs + (p.2.1 - q.2.1 : ℤ).natAbs : ℝ) ≤
      walk.weight (gridWeightedSpace w h).weight := by
  induction walk with
  | nil => simp
  | @cons u v r hadj tail ih =>
    have hstep : ((u.1.1 - v.1.1 : ℤ).natAbs + (u.2.1 - v.2.1 : ℤ).natAbs : ℝ) = 1 := by
      exact_mod_cast grid_adj_manhattan hadj
    have htri : (u.1.1 - r.1.1 : ℤ).natAbs + (u.2.1 - r.2.1 : ℤ).natAbs ≤
        ((u.1.1 - v.1.1 : ℤ).natAbs + (u.2.1 - v.2.1 : ℤ).natAbs) +
        ((v.1.1 - r.1.1 : ℤ).natAbs + (v.2.1 - r.2.1 : ℤ).natAbs) := by
      omega
    have htriR : ((u.1.1 - r.1.1 : ℤ).natAbs + (u.2.1 - r.2.1 : ℤ).natAbs : ℝ) ≤
        ((u.1.1 - v.1.1 : ℤ).natAbs + (u.2.1 - v.2.1 : ℤ).natAbs : ℝ) +
        ((v.1.1 - r.1.1 : ℤ).natAbs + (v.2.1 - r.2.1 : ℤ).natAbs : ℝ) := by
      exact_mod_cast htri
    rw [SimpleGraph.Walk.weight_cons]
    have hw : (gridWeightedSpace w h).weight u v = 1 := rfl
    linarith

private lemma natAbs_sub_le {a b k : ℕ} (h1 : a ≤ b + k) (h2 : b ≤ a + k) :
    (a - b : ℤ).natAbs ≤ k := by
  by_cases hab : b ≤ a
  · rw [show (a - b : ℤ) = ((a - b : ℕ) : ℤ) by omega, Int.natAbs_natCast]
    omega
  · rw [show (a - b : ℤ) = -((b - a : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast]
    omega

private lemma exists_grid_walk_x {w h : ℕ} (y : Fin h) :
    ∀ (x₁ x₂ : ℕ) (hx₁ : x₁ < w) (hx₂ : x₂ < w),
      ∃ walk : (gridWeightedSpace w h).graph.Walk (⟨x₁, hx₁⟩, y) (⟨x₂, hx₂⟩, y),
        walk.weight (gridWeightedSpace w h).weight =
          ((x₁ - x₂ : ℤ).natAbs : ℝ) := by
  intro x₁ x₂ hx₁ hx₂
  by_cases hle : x₁ ≤ x₂
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction d with
    | zero =>
      refine ⟨.nil, ?_⟩
      simp
    | succ d ih =>
      obtain ⟨p, hp⟩ := ih (by omega)
      have hadj : (gridWeightedSpace w h).graph.Adj
          (⟨x₁ + d, by omega⟩, y) (⟨x₁ + (d + 1), hx₂⟩, y) :=
        Or.inl ⟨rfl, Or.inl rfl⟩
      refine ⟨p.concat hadj, ?_⟩
      rw [SimpleGraph.Walk.weight_concat, hp]
      have hw : (gridWeightedSpace w h).weight (⟨x₁ + d, by omega⟩, y)
          (⟨x₁ + (d + 1), hx₂⟩, y) = 1 := rfl
      rw [hw]
      have h1 : (x₁ - (x₁ + d : ℕ) : ℤ).natAbs = d := by omega
      have h2 : (x₁ - (x₁ + (d + 1) : ℕ) : ℤ).natAbs = d + 1 := by omega
      rw [h1, h2]
      push_cast
      ring
  · push Not at hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle.le
    clear hle
    induction d with
    | zero =>
      refine ⟨.nil, ?_⟩
      simp
    | succ d ih =>
      obtain ⟨p, hp⟩ := ih (by omega)
      have hadj : (gridWeightedSpace w h).graph.Adj
          (⟨x₂ + (d + 1), hx₁⟩, y) (⟨x₂ + d, by omega⟩, y) :=
        Or.inl ⟨rfl, Or.inr rfl⟩
      refine ⟨.cons hadj p, ?_⟩
      rw [SimpleGraph.Walk.weight_cons, hp]
      have hw : (gridWeightedSpace w h).weight (⟨x₂ + (d + 1), hx₁⟩, y)
          (⟨x₂ + d, by omega⟩, y) = 1 := rfl
      rw [hw]
      have h1 : ((x₂ + d : ℕ) - x₂ : ℤ).natAbs = d := by omega
      have h2 : ((x₂ + (d + 1) : ℕ) - x₂ : ℤ).natAbs = d + 1 := by omega
      rw [h1, h2]
      push_cast
      ring

private lemma exists_grid_walk_y {w h : ℕ} (x : Fin w) :
    ∀ (y₁ y₂ : ℕ) (hy₁ : y₁ < h) (hy₂ : y₂ < h),
      ∃ walk : (gridWeightedSpace w h).graph.Walk (x, ⟨y₁, hy₁⟩) (x, ⟨y₂, hy₂⟩),
        walk.weight (gridWeightedSpace w h).weight =
          ((y₁ - y₂ : ℤ).natAbs : ℝ) := by
  intro y₁ y₂ hy₁ hy₂
  by_cases hle : y₁ ≤ y₂
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction d with
    | zero =>
      refine ⟨.nil, ?_⟩
      simp
    | succ d ih =>
      obtain ⟨p, hp⟩ := ih (by omega)
      have hadj : (gridWeightedSpace w h).graph.Adj
          (x, ⟨y₁ + d, by omega⟩) (x, ⟨y₁ + (d + 1), hy₂⟩) :=
        Or.inr ⟨rfl, Or.inl rfl⟩
      refine ⟨p.concat hadj, ?_⟩
      rw [SimpleGraph.Walk.weight_concat, hp]
      have hw : (gridWeightedSpace w h).weight (x, ⟨y₁ + d, by omega⟩)
          (x, ⟨y₁ + (d + 1), hy₂⟩) = 1 := rfl
      rw [hw]
      have h1 : (y₁ - (y₁ + d : ℕ) : ℤ).natAbs = d := by omega
      have h2 : (y₁ - (y₁ + (d + 1) : ℕ) : ℤ).natAbs = d + 1 := by omega
      rw [h1, h2]
      push_cast
      ring
  · push Not at hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle.le
    clear hle
    induction d with
    | zero =>
      refine ⟨.nil, ?_⟩
      simp
    | succ d ih =>
      obtain ⟨p, hp⟩ := ih (by omega)
      have hadj : (gridWeightedSpace w h).graph.Adj
          (x, ⟨y₂ + (d + 1), hy₁⟩) (x, ⟨y₂ + d, by omega⟩) :=
        Or.inr ⟨rfl, Or.inr rfl⟩
      refine ⟨.cons hadj p, ?_⟩
      rw [SimpleGraph.Walk.weight_cons, hp]
      have hw : (gridWeightedSpace w h).weight (x, ⟨y₂ + (d + 1), hy₁⟩)
          (x, ⟨y₂ + d, by omega⟩) = 1 := rfl
      rw [hw]
      have h1 : ((y₂ + d : ℕ) - y₂ : ℤ).natAbs = d := by omega
      have h2 : ((y₂ + (d + 1) : ℕ) - y₂ : ℤ).natAbs = d + 1 := by omega
      rw [h1, h2]
      push_cast
      ring

/-- Shortest-path weighted distance on `gridWeightedSpace w h` equals the Manhattan `L¹` distance,
and every pair of grid locations is reachable. -/
theorem gridWeightedSpace_reachable_and_weightedDist {w h : ℕ} (p q : Fin w × Fin h) :
    (gridWeightedSpace w h).graph.Reachable p q ∧
      (gridWeightedSpace w h).graph.weightedDist (gridWeightedSpace w h).weight p q =
        ((p.1.1 - q.1.1 : ℤ).natAbs + (p.2.1 - q.2.1 : ℤ).natAbs : ℝ) := by
  obtain ⟨wx, hwx⟩ := exists_grid_walk_x (h := h) p.2 p.1.1 q.1.1 p.1.2 q.1.2
  obtain ⟨wy, hwy⟩ := exists_grid_walk_y (w := w) q.1 p.2.1 q.2.1 p.2.2 q.2.2
  let walk : (gridWeightedSpace w h).graph.Walk p q := wx.append wy
  have hreach : (gridWeightedSpace w h).graph.Reachable p q := ⟨walk⟩
  have hnn : ∀ ⦃u v : Fin w × Fin h⦄,
      (gridWeightedSpace w h).graph.Adj u v → 0 ≤ (gridWeightedSpace w h).weight u v :=
    fun _ _ _ ↦ zero_le_one
  refine ⟨hreach, le_antisymm ?_ ?_⟩
  · have hle := SimpleGraph.weightedDist_le_weight hnn walk
    rw [SimpleGraph.Walk.weight_append, hwx, hwy] at hle
    simpa [Nat.cast_add] using hle
  · have hne : {r : ℝ | ∃ w0 : (gridWeightedSpace w h).graph.Walk p q,
        w0.weight (gridWeightedSpace w h).weight = r}.Nonempty :=
      ⟨walk.weight (gridWeightedSpace w h).weight, walk, rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨w0, rfl⟩
    exact walk_manhattan_le_weight w0

lemma gridWeightedSpace_mem_distBand_iff {w h : ℕ} {p q : Fin w × Fin h} {d₁ d₂ : ℝ} :
    q ∈ (gridWeightedSpace w h).distBand p d₁ d₂ ↔
      d₁ ≤ ((p.1.1 - q.1.1 : ℤ).natAbs + (p.2.1 - q.2.1 : ℤ).natAbs : ℝ) ∧
      ((p.1.1 - q.1.1 : ℤ).natAbs + (p.2.1 - q.2.1 : ℤ).natAbs : ℝ) ≤ d₂ := by
  obtain ⟨hreach, hdist⟩ := gridWeightedSpace_reachable_and_weightedDist p q
  simp [WeightedSpace.mem_distBand_iff, hreach, hdist]

end RectangularGrid

section Figure1Example

/-- Node color labels for the 9×5 grid example. -/
inductive Fig1Color : Type
  | orange
  | yellow
  | pink
  | green
  | blue
  deriving DecidableEq

/-- The 9×5 unit-weight rectangular grid graph. -/
abbrev fig1WeightedSpace : WeightedSpace (Fin 9 × Fin 5) := gridWeightedSpace 9 5

/-- Color predicate assignments on the 9×5 grid (`0`-indexed `(x - 1, y - 1)` from the 1-based
grid coordinates `i ∈ {1..9}`, `j ∈ {1..5}`), where `(6, 2)` is the center green cell. -/
@[expose] def fig1HasColor (p : Fin 9 × Fin 5) : Fig1Color → Bool
  | .orange => p = (0, 0)
  | .pink => p = (1, 3)
  | .yellow =>
      p = (2, 0) ∨ p = (3, 0) ∨ p = (1, 1) ∨ p = (2, 1) ∨
      p = (0, 2) ∨ p = (1, 2) ∨ p = (0, 3)
  | .green => 5 ≤ p.1.1 ∧ p.1.1 ≤ 7 ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ 3
  | .blue =>
      (p.2.1 = 0 ∧ 5 ≤ p.1.1 ∧ p.1.1 ≤ 7) ∨
      (p.2.1 = 4 ∧ 5 ≤ p.1.1 ∧ p.1.1 ≤ 7) ∨
      (p.1.1 = 4 ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ 3) ∨
      (p.1.1 = 8 ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ 3)

/-- Atomic signal evaluator assigning `+1` when node `p` has color `c` and `-1` otherwise. -/
@[expose] def fig1Interp (c : Fig1Color) (colFn : Fig1Color → Bool) : ℝ :=
  if colFn c then 1 else -1

/-- Constant spatio-temporal trace for the 9×5 colored grid example. -/
@[expose] def fig1Trace : ℝ → Fin 9 × Fin 5 → Fig1Color → Bool :=
  fun _ p c ↦ fig1HasColor p c

/-- The orange point `(0, 0)` on the 9×5 grid satisfies $\diamonddiamond_{[3, 5]} \mathrm{pink}$
(witnessed by pink at `(1, 3)` at Manhattan distance 4). -/
theorem fig1_orange_satisfies_somewhere_pink :
    boolSat fig1WeightedSpace fig1Interp fig1Trace 0 (0, 0)
      (.somewhere 3 5 (.atom .pink)) := by
  rw [boolSat_somewhere]
  refine ⟨(1, 3), ?_, ?_⟩
  · rw [gridWeightedSpace_mem_distBand_iff]
    norm_num
  · simp [boolSat_atom, fig1Interp, fig1Trace, fig1HasColor]

/-- The orange point `(0, 0)` on the 9×5 grid satisfies $\boxbox_{[2, 3]} \mathrm{yellow}$
(every node at Manhattan distance 2 or 3 from `(0, 0)` is yellow). -/
theorem fig1_orange_satisfies_everywhere_yellow :
    boolSat fig1WeightedSpace fig1Interp fig1Trace 0 (0, 0)
      (.everywhere 2 3 (.atom .yellow)) := by
  rw [boolSat_everywhere]
  intro q hq
  rw [gridWeightedSpace_mem_distBand_iff] at hq
  simp only [boolSat_atom, fig1Interp, fig1Trace, fig1HasColor]
  fin_cases q <;> simp_all <;> norm_num at hq

/-- Every green point `p` on the 9×5 grid satisfies
$\mathrm{green} \mathbin{\mathcal{S}_{[0, 100]}} \mathrm{blue}$, witnessed by the full green
`3 × 3` square `A = {5, 6, 7} × {1, 2, 3}` whose external boundary is the blue ring. -/
theorem fig1_all_green_satisfies_surrounded_wide (p : Fin 9 × Fin 5)
    (hp : fig1HasColor p .green = true) :
    boolSat fig1WeightedSpace fig1Interp fig1Trace 0 p
      (.surrounded 0 100 (.atom .green) (.atom .blue)) := by
  rw [boolSat_surrounded]
  let A : Set (Fin 9 × Fin 5) := {q | fig1HasColor q .green = true}
  refine ⟨A, ?_, hp, ?_, ?_, ?_⟩
  · intro q hq
    rw [gridWeightedSpace_mem_distBand_iff]
    simp only [A, Set.mem_ofPred_eq, fig1HasColor, decide_eq_true_eq] at hq hp
    have hdxN : (p.1.1 - q.1.1 : ℤ).natAbs ≤ 2 := natAbs_sub_le (by omega) (by omega)
    have hdyN : (p.2.1 - q.2.1 : ℤ).natAbs ≤ 2 := natAbs_sub_le (by omega) (by omega)
    have hdx : ((p.1.1 - q.1.1 : ℤ).natAbs : ℝ) ≤ 2 := by exact_mod_cast hdxN
    have hdy : ((p.2.1 - q.2.1 : ℤ).natAbs : ℝ) ≤ 2 := by exact_mod_cast hdyN
    constructor <;> linarith
  · intro q hq
    simp only [boolSat_atom, fig1Interp, fig1Trace]
    simp only [A, Set.mem_ofPred_eq] at hq
    simp [hq]
  · intro r hr
    rw [WeightedSpace.mem_externalBoundary_iff] at hr
    rcases hr with ⟨hrA, q, hqA, hadj⟩
    rw [gridWeightedSpace_mem_distBand_iff]
    have hm := grid_adj_manhattan hadj
    simp only [A, Set.mem_ofPred_eq, fig1HasColor, decide_eq_true_eq] at hp hqA hrA
    have hdxN : (p.1.1 - r.1.1 : ℤ).natAbs ≤ (p.1.1 - q.1.1 : ℤ).natAbs +
        (q.1.1 - r.1.1 : ℤ).natAbs := by omega
    have hdyN : (p.2.1 - r.2.1 : ℤ).natAbs ≤ (p.2.1 - q.2.1 : ℤ).natAbs +
        (q.2.1 - r.2.1 : ℤ).natAbs := by omega
    have hpqx : (p.1.1 - q.1.1 : ℤ).natAbs ≤ 2 := natAbs_sub_le (by omega) (by omega)
    have hpqy : (p.2.1 - q.2.1 : ℤ).natAbs ≤ 2 := natAbs_sub_le (by omega) (by omega)
    have hbound : ((p.1.1 - r.1.1 : ℤ).natAbs + (p.2.1 - r.2.1 : ℤ).natAbs : ℝ) ≤ 5 := by
      have hi : (p.1.1 - r.1.1 : ℤ).natAbs + (p.2.1 - r.2.1 : ℤ).natAbs ≤ 5 := by omega
      exact_mod_cast hi
    exact ⟨by positivity, by linarith⟩
  · intro r hr
    rw [WeightedSpace.mem_externalBoundary_iff] at hr
    rcases hr with ⟨hrA, q, hqA, hadj⟩
    simp only [boolSat_atom, fig1Interp, fig1Trace]
    simp only [A, Set.mem_ofPred_eq, fig1HasColor, decide_eq_true_eq] at hrA hqA
    change gridAdj q r at hadj
    rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h1, h2 | h2⟩
    · have : r.2.1 = q.2.1 := congrArg Fin.val h2.symm
      have hblue : fig1HasColor r .blue = true := by
        simp only [fig1HasColor, decide_eq_true_eq]
        omega
      simp [hblue]
    · have : r.2.1 = q.2.1 := congrArg Fin.val h2.symm
      have hblue : fig1HasColor r .blue = true := by
        simp only [fig1HasColor, decide_eq_true_eq]
        omega
      simp [hblue]
    · have : r.1.1 = q.1.1 := congrArg Fin.val h1.symm
      have hblue : fig1HasColor r .blue = true := by
        simp only [fig1HasColor, decide_eq_true_eq]
        omega
      simp [hblue]
    · have : r.1.1 = q.1.1 := congrArg Fin.val h1.symm
      have hblue : fig1HasColor r .blue = true := by
        simp only [fig1HasColor, decide_eq_true_eq]
        omega
      simp [hblue]

/-- The center green cell `(6, 2)` (1-based `(7, 3)`) on the 9×5 grid satisfies
$\mathrm{green} \mathbin{\mathcal{S}_{[2, 3]}} \mathrm{blue}$, witnessed by the green `3 × 3`
square whose boundary nodes sit at Manhattan distance `2` (cross neighbors) or `3` (corners). -/
theorem fig1_darkGreen_satisfies_surrounded_tight :
    boolSat fig1WeightedSpace fig1Interp fig1Trace 0 (6, 2)
      (.surrounded 2 3 (.atom .green) (.atom .blue)) := by
  rw [boolSat_surrounded]
  let A : Set (Fin 9 × Fin 5) := {q | fig1HasColor q .green = true}
  refine ⟨A, ?_, by decide, ?_, ?_, ?_⟩
  · intro q hq
    rw [gridWeightedSpace_mem_distBand_iff]
    simp only [A, Set.mem_ofPred_eq, fig1HasColor, decide_eq_true_eq] at hq
    have hdx : ((6 : Fin 9).1 - q.1.1 : ℤ).natAbs ≤ 1 :=
      natAbs_sub_le (by dsimp; omega) (by dsimp; omega)
    have hdy : ((2 : Fin 5).1 - q.2.1 : ℤ).natAbs ≤ 1 :=
      natAbs_sub_le (by dsimp; omega) (by dsimp; omega)
    have hi : ((6 : Fin 9).1 - q.1.1 : ℤ).natAbs + ((2 : Fin 5).1 - q.2.1 : ℤ).natAbs ≤ 2 := by
      omega
    exact ⟨by positivity, by exact_mod_cast hi |>.trans (by norm_num)⟩
  · intro q hq
    simp only [boolSat_atom, fig1Interp, fig1Trace]
    simp only [A, Set.mem_ofPred_eq] at hq
    simp [hq]
  · intro r hr
    rw [WeightedSpace.mem_externalBoundary_iff] at hr
    rcases hr with ⟨hrA, q, hqA, hadj⟩
    rw [gridWeightedSpace_mem_distBand_iff]
    have hm := grid_adj_manhattan hadj
    simp only [A, Set.mem_ofPred_eq, fig1HasColor, decide_eq_true_eq] at hrA hqA
    change gridAdj q r at hadj
    have hcases : (r.1.1 = 4 ∧ 1 ≤ r.2.1 ∧ r.2.1 ≤ 3) ∨
        (r.1.1 = 8 ∧ 1 ≤ r.2.1 ∧ r.2.1 ≤ 3) ∨
        (r.2.1 = 0 ∧ 5 ≤ r.1.1 ∧ r.1.1 ≤ 7) ∨
        (r.2.1 = 4 ∧ 5 ≤ r.1.1 ∧ r.1.1 ≤ 7) := by
      rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h1, h2 | h2⟩
      · have : q.2.1 = r.2.1 := congrArg Fin.val h2; omega
      · have : q.2.1 = r.2.1 := congrArg Fin.val h2; omega
      · have : q.1.1 = r.1.1 := congrArg Fin.val h1; omega
      · have : q.1.1 = r.1.1 := congrArg Fin.val h1; omega
    have hbounds : 2 ≤ ((6 : Fin 9).1 - r.1.1 : ℤ).natAbs +
        ((2 : Fin 5).1 - r.2.1 : ℤ).natAbs ∧
        ((6 : Fin 9).1 - r.1.1 : ℤ).natAbs +
        ((2 : Fin 5).1 - r.2.1 : ℤ).natAbs ≤ 3 := by
      rcases hcases with ⟨hx, hy1, hy2⟩ | ⟨hx, hy1, hy2⟩ | ⟨hy, hx1, hx2⟩ | ⟨hy, hx1, hx2⟩
      · have hdx : ((6 : Fin 9).1 - r.1.1 : ℤ).natAbs = 2 := by
          change Int.natAbs ((6 : ℤ) - (r.1.1 : ℤ)) = 2; rw [hx]; decide
        have hdy : ((2 : Fin 5).1 - r.2.1 : ℤ).natAbs ≤ 1 :=
          natAbs_sub_le (by dsimp; omega) (by dsimp; omega)
        omega
      · have hdx : ((6 : Fin 9).1 - r.1.1 : ℤ).natAbs = 2 := by
          change Int.natAbs ((6 : ℤ) - (r.1.1 : ℤ)) = 2; rw [hx]; decide
        have hdy : ((2 : Fin 5).1 - r.2.1 : ℤ).natAbs ≤ 1 :=
          natAbs_sub_le (by dsimp; omega) (by dsimp; omega)
        omega
      · have hdy : ((2 : Fin 5).1 - r.2.1 : ℤ).natAbs = 2 := by
          change Int.natAbs ((2 : ℤ) - (r.2.1 : ℤ)) = 2; rw [hy]; decide
        have hdx : ((6 : Fin 9).1 - r.1.1 : ℤ).natAbs ≤ 1 :=
          natAbs_sub_le (by dsimp; omega) (by dsimp; omega)
        omega
      · have hdy : ((2 : Fin 5).1 - r.2.1 : ℤ).natAbs = 2 := by
          change Int.natAbs ((2 : ℤ) - (r.2.1 : ℤ)) = 2; rw [hy]; decide
        have hdx : ((6 : Fin 9).1 - r.1.1 : ℤ).natAbs ≤ 1 :=
          natAbs_sub_le (by dsimp; omega) (by dsimp; omega)
        omega
    exact ⟨by exact_mod_cast hbounds.1, by exact_mod_cast hbounds.2⟩
  · intro r hr
    rw [WeightedSpace.mem_externalBoundary_iff] at hr
    rcases hr with ⟨hrA, q, hqA, hadj⟩
    simp only [boolSat_atom, fig1Interp, fig1Trace]
    simp only [A, Set.mem_ofPred_eq, fig1HasColor, decide_eq_true_eq] at hrA hqA
    change gridAdj q r at hadj
    rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h1, h2 | h2⟩
    · have : r.2.1 = q.2.1 := congrArg Fin.val h2.symm
      have hblue : fig1HasColor r .blue = true := by
        simp only [fig1HasColor, decide_eq_true_eq]; omega
      simp [hblue]
    · have : r.2.1 = q.2.1 := congrArg Fin.val h2.symm
      have hblue : fig1HasColor r .blue = true := by
        simp only [fig1HasColor, decide_eq_true_eq]; omega
      simp [hblue]
    · have : r.1.1 = q.1.1 := congrArg Fin.val h1.symm
      have hblue : fig1HasColor r .blue = true := by
        simp only [fig1HasColor, decide_eq_true_eq]; omega
      simp [hblue]
    · have : r.1.1 = q.1.1 := congrArg Fin.val h1.symm
      have hblue : fig1HasColor r .blue = true := by
        simp only [fig1HasColor, decide_eq_true_eq]; omega
      simp [hblue]

/-- A non-center green node `(5, 1)` (1-based `(6, 2)`) on the 9×5 grid has an adjacent
non-green neighbor `(4, 1)` at distance `1`, so it cannot belong to any region whose external
boundary lies in `[2, 3]`; hence it fails $\mathrm{green} \mathbin{\mathcal{S}_{[2, 3]}}
\mathrm{blue}$. -/
theorem fig1_nonCenterGreen_not_satisfies_surrounded_tight :
    ¬ boolSat fig1WeightedSpace fig1Interp fig1Trace 0 (5, 1)
      (.surrounded 2 3 (.atom .green) (.atom .blue)) := by
  rw [boolSat_surrounded]
  rintro ⟨A, _, hmem, hgreen, hBsub, _⟩
  by_cases h41 : (4, 1) ∈ A
  · have h := hgreen (4, 1) h41
    simp [boolSat_atom, fig1Interp, fig1Trace, fig1HasColor] at h
    norm_num at h
  · have hadj : fig1WeightedSpace.graph.Adj (5, 1) (4, 1) := Or.inl ⟨rfl, Or.inr rfl⟩
    have hB : (4, 1) ∈ fig1WeightedSpace.externalBoundary A := ⟨h41, (5, 1), hmem, hadj⟩
    have hdist := hBsub hB
    rw [gridWeightedSpace_mem_distBand_iff] at hdist
    norm_num at hdist

end Figure1Example

section CaseStudyFormulas

/-- Atomic predicates for the Turing reaction-diffusion system:
low concentration of species `A` (`x_A ≤ h`), high concentration (`x_A > h`), perturbed cell
(`x_A ≥ h_pert`), and absorbed (`x_A < h'`). -/
inductive TuringAtom : Type
  | leThreshold (h : ℝ)
  | gtThreshold (h : ℝ)
  | gePert (hPert : ℝ)
  | ltAbsorb (hPrime : ℝ)

/-- Quantitative evaluator for `TuringAtom` on concentration values `xA : ℝ` (with strict
inequality margins represented symmetrically around the threshold so `0 ≤ interp` matches the
Boolean boundary). -/
@[expose] def turingInterp : TuringAtom → ℝ → ℝ
  | .leThreshold h, v => h - v
  | .gtThreshold h, v => v - h
  | .gePert hPert, v => v - hPert
  | .ltAbsorb hPrime, v => hPrime - v

/-- Formula $\phi_{\mathrm{spot}} := (x^A \le h) \mathbin{\mathcal{S}_{[d_1, d_2]}} (x^A > h)$. -/
@[expose] def spotFormula (h d₁ d₂ : ℝ) : Formula TuringAtom :=
  .surrounded d₁ d₂ (.atom (.leThreshold h)) (.atom (.gtThreshold h))

/-- Formula
$\phi_{\mathrm{spotFormation}} := \mathcal{F}_{[T_{\mathrm{p}}, T_{\mathrm{p}} + \delta]}
\mathcal{G}_{[0, T_{\mathrm{end}}]} \phi_{\mathrm{spot}}$. -/
@[expose] def spotFormationFormula (h d₁ d₂ tPat δ tEnd : ℝ) : Formula TuringAtom :=
  .eventually tPat (tPat + δ) (.always 0 tEnd (spotFormula h d₁ d₂))

/-- Formula
$\phi_{\mathrm{pattern}} := \boxbox_{[0, d_{\max}]} \diamonddiamond_{[0, d_{\mathrm{spot}}]}
\phi_{\mathrm{spot}}$. -/
@[expose] def patternFormula (h d₁ d₂ dMax dSpot : ℝ) : Formula TuringAtom :=
  .everywhere 0 dMax (.somewhere 0 dSpot (spotFormula h d₁ d₂))

/-- Formula $\phi_{\mathrm{pert}} := (x^A \ge h_{\mathrm{pert}}) \wedge
((\mathcal{F}_{[0, T_p]} \mathcal{G}_{[0, T_d]} (x^A < h')) \mathbin{\mathcal{S}_{[d_m, d_M]}}
(\mathcal{G}_{[0, T]} (x^A < h')))$. -/
@[expose] def pertFormula (hPert hPrime dM dMax tP tD tEnd : ℝ) : Formula TuringAtom :=
  .and (.atom (.gePert hPert))
    (.surrounded dM dMax
      (.eventually 0 tP (.always 0 tD (.atom (.ltAbsorb hPrime))))
      (.always 0 tEnd (.atom (.ltAbsorb hPrime))))

/-- Intended-domain witness for Turing spot and pattern formation (parameters
`h = 0.5, d₁ = 1, d₂ = 6, T_pattern = 19, δ = 1, T_end = 30`): on a `5 × 5` grid where the center
cell `(2, 2)` holds low species-A concentration `0.2` from time `19` onward (matching robustness
`+0.3`) and surrounding cells hold `0.8`, `(2, 2)` satisfies both `spotFormationFormula` (with
positive robustness `0.3`) and `patternFormula`, whereas a uniform constant trace `0.8` falsifies
`patternFormula`. -/
theorem turing_pattern_witness :
    let G := gridWeightedSpace 5 5
    let spotTrace : ℝ → Fin 5 × Fin 5 → ℝ := fun _ p ↦ if p = (2, 2) then 0.2 else 0.8
    let uniformTrace : ℝ → Fin 5 × Fin 5 → ℝ := fun _ _ ↦ 0.8
    boolSat₀ G turingInterp spotTrace (2, 2) (spotFormationFormula 0.5 1 6 19 1 30) ∧
      (0 : EReal) < quantSat₀ G turingInterp spotTrace (2, 2)
        (spotFormationFormula 0.5 1 6 19 1 30) ∧
      boolSat₀ G turingInterp spotTrace (0, 0) (patternFormula 0.5 1 6 8 4) ∧
      ¬ boolSat₀ G turingInterp uniformTrace (0, 0) (patternFormula 0.5 1 6 8 4) := by
  intro G spotTrace uniformTrace
  have hspot : ∀ t : ℝ, boolSat G turingInterp spotTrace t (2, 2) (spotFormula 0.5 1 6) := by
    intro t
    rw [spotFormula, boolSat_surrounded]
    refine ⟨{(2, 2)}, ?_, Set.mem_singleton _, ?_, ?_, ?_⟩
    · intro q hq
      rw [Set.mem_singleton_iff.mp hq, gridWeightedSpace_mem_distBand_iff]
      norm_num
    · intro q hq
      rw [Set.mem_singleton_iff.mp hq]
      simp [boolSat_atom, turingInterp, spotTrace]
      norm_num
    · intro r hr
      rw [WeightedSpace.mem_externalBoundary_iff] at hr
      rcases hr with ⟨hrA, q, hq, hadj⟩
      rw [Set.mem_singleton_iff.mp hq] at hadj
      rw [gridWeightedSpace_mem_distBand_iff]
      have hm := grid_adj_manhattan hadj
      have hmr : ((2 : Fin 5).1 - r.1.1 : ℤ).natAbs +
          ((2 : Fin 5).1 - r.2.1 : ℤ).natAbs = 1 := by
        simpa using hm
      have hmrR : (((2 : Fin 5).1 - r.1.1 : ℤ).natAbs +
          ((2 : Fin 5).1 - r.2.1 : ℤ).natAbs : ℝ) = 1 := by
        exact_mod_cast hmr
      constructor <;> linarith
    · intro r hr
      rw [WeightedSpace.mem_externalBoundary_iff] at hr
      rcases hr with ⟨hrA, _, hq, _⟩
      rw [Set.mem_singleton_iff] at hrA
      simp [boolSat_atom, turingInterp, spotTrace, hrA]
      norm_num
  have hsf : boolSat₀ G turingInterp spotTrace (2, 2) (spotFormationFormula 0.5 1 6 19 1 30) := by
    rw [boolSat₀_def, spotFormationFormula, boolSat_eventually]
    refine ⟨19, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [boolSat_always]
    intro t' _
    exact hspot t'
  have hq : ((0.3 : ℝ) : EReal) ≤ quantSat₀ G turingInterp spotTrace (2, 2)
      (spotFormationFormula 0.5 1 6 19 1 30) := by
    rw [quantSat₀_def, spotFormationFormula, quantSat_eventually]
    refine le_trans ?_ (le_iSup₂ (f := fun t' _ ↦
      quantSat G turingInterp spotTrace t' (2, 2) (.always 0 30 (spotFormula 0.5 1 6)))
      19 ⟨by norm_num, by norm_num⟩)
    rw [quantSat_always]
    refine le_iInf fun t' ↦ le_iInf fun _ ↦ ?_
    rw [spotFormula, quantSat_surrounded]
    refine le_trans ?_ (le_iSup₂ (f := fun A _ ↦
      min (⨅ ℓ' ∈ A, quantSat G turingInterp spotTrace t' ℓ' (.atom (.leThreshold 0.5)))
          (⨅ ℓ'' ∈ G.externalBoundaryFinset A,
            quantSat G turingInterp spotTrace t' ℓ'' (.atom (.gtThreshold 0.5))))
      {(2, 2)} ⟨?_, Finset.mem_singleton_self _, ?_⟩)
    · refine le_min (le_iInf fun ℓ' ↦ le_iInf fun hℓ' ↦ ?_)
        (le_iInf fun ℓ'' ↦ le_iInf fun hℓ'' ↦ ?_)
      · rw [Finset.mem_singleton.mp hℓ']
        simp only [quantSat_atom, turingInterp, spotTrace, ↓reduceIte]
        exact EReal.coe_le_coe_iff.mpr (by norm_num)
      · have hℓ''ne : ℓ'' ≠ (2, 2) := fun heq ↦
          ((WeightedSpace.mem_externalBoundaryFinset G).mp hℓ'').1
            (heq ▸ Finset.mem_singleton_self _)
        simp only [quantSat_atom, turingInterp, spotTrace, hℓ''ne, ↓reduceIte]
        exact EReal.coe_le_coe_iff.mpr (by norm_num)
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_singleton] at hq
      rw [hq, gridWeightedSpace_mem_distBand_iff]
      norm_num
    · intro r hr
      rw [WeightedSpace.mem_externalBoundary_iff] at hr
      rcases hr with ⟨_, q, hq, hadj⟩
      rw [Finset.mem_coe, Finset.mem_singleton] at hq
      rw [hq] at hadj
      rw [gridWeightedSpace_mem_distBand_iff]
      have hm : ((2 : Fin 5).1 - r.1.1 : ℤ).natAbs +
          ((2 : Fin 5).1 - r.2.1 : ℤ).natAbs = 1 := by
        simpa using grid_adj_manhattan hadj
      have hmrR : (((2 : Fin 5).1 - r.1.1 : ℤ).natAbs +
          ((2 : Fin 5).1 - r.2.1 : ℤ).natAbs : ℝ) = 1 := by
        exact_mod_cast hm
      constructor <;> linarith
  have hqpos : (0 : EReal) < quantSat₀ G turingInterp spotTrace (2, 2)
      (spotFormationFormula 0.5 1 6 19 1 30) :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num : (0 : ℝ) < 0.3)) hq
  have hpat : boolSat₀ G turingInterp spotTrace (0, 0) (patternFormula 0.5 1 6 8 4) := by
    rw [boolSat₀_def, patternFormula, boolSat_everywhere]
    intro ℓ' _
    rw [boolSat_somewhere]
    refine ⟨(2, 2), ?_, hspot 0⟩
    rw [gridWeightedSpace_mem_distBand_iff]
    have hlo : (0 : ℝ) ≤ ((ℓ'.1.1 - (2 : Fin 5).1 : ℤ).natAbs +
        (ℓ'.2.1 - (2 : Fin 5).1 : ℤ).natAbs : ℝ) := by positivity
    have hdxN : (ℓ'.1.1 - (2 : Fin 5).1 : ℤ).natAbs ≤ 2 :=
      natAbs_sub_le (by dsimp; omega) (by dsimp; omega)
    have hdyN : (ℓ'.2.1 - (2 : Fin 5).1 : ℤ).natAbs ≤ 2 :=
      natAbs_sub_le (by dsimp; omega) (by dsimp; omega)
    have hhi : ((ℓ'.1.1 - (2 : Fin 5).1 : ℤ).natAbs +
        (ℓ'.2.1 - (2 : Fin 5).1 : ℤ).natAbs : ℝ) ≤ 4 := by
      exact_mod_cast (by omega : (ℓ'.1.1 - (2 : Fin 5).1 : ℤ).natAbs +
        (ℓ'.2.1 - (2 : Fin 5).1 : ℤ).natAbs ≤ 4)
    exact ⟨hlo, hhi⟩
  have hnopat : ¬ boolSat₀ G turingInterp uniformTrace (0, 0) (patternFormula 0.5 1 6 8 4) := by
    intro hsat
    rw [boolSat₀_def, patternFormula, boolSat_everywhere] at hsat
    have h00 : (0, 0) ∈ G.distBand (0, 0) 0 8 := by
      rw [gridWeightedSpace_mem_distBand_iff]
      norm_num
    obtain ⟨ℓ', _, hspot'⟩ := (boolSat_somewhere ..).mp (hsat (0, 0) h00)
    rw [spotFormula, boolSat_surrounded] at hspot'
    rcases hspot' with ⟨A, _, hmem, hA, _, _⟩
    have hle := hA ℓ' hmem
    simp only [boolSat_atom, turingInterp, uniformTrace] at hle
    norm_num at hle
  exact ⟨hsf, hqpos, hpat, hnopat⟩

/-- Intended-domain witness for the nested spatio-temporal perturbation formula `pertFormula`
(parameters `hPert = 10, hPrime = 3, dM = 1, dMax = 2, tP = 1, tD = 10, tEnd = 20`): perturbing
`(2, 2)` to `11` for `t < 1` (then returning to `0`) satisfies `pertFormula` both qualitatively
(`boolSat₀`) and quantitatively (`0 < quantSat₀`). -/
theorem turing_pert_witness :
    let G := gridWeightedSpace 5 5
    let pertTrace : ℝ → Fin 5 × Fin 5 → ℝ :=
      fun t p ↦ if p = (2, 2) ∧ t < 1 then 11 else 0
    boolSat₀ G turingInterp pertTrace (2, 2) (pertFormula 10 3 1 2 1 10 20) ∧
      (0 : EReal) < quantSat₀ G turingInterp pertTrace (2, 2) (pertFormula 10 3 1 2 1 10 20) := by
  intro G pertTrace
  have hsub1 : ({(2, 2)} : Set (Fin 5 × Fin 5)) ⊆ G.distBand (2, 2) 0 2 := by
    intro q hq
    rw [Set.mem_singleton_iff.mp hq, gridWeightedSpace_mem_distBand_iff]
    norm_num
  have hsub2 : G.externalBoundary {(2, 2)} ⊆ G.distBand (2, 2) 1 2 := by
    intro r hr
    rw [WeightedSpace.mem_externalBoundary_iff] at hr
    rcases hr with ⟨_, q, hq, hadj⟩
    rw [Set.mem_singleton_iff.mp hq] at hadj
    rw [gridWeightedSpace_mem_distBand_iff]
    have hm : ((2 : Fin 5).1 - r.1.1 : ℤ).natAbs +
        ((2 : Fin 5).1 - r.2.1 : ℤ).natAbs = 1 := by
      simpa using grid_adj_manhattan hadj
    have hmrR : (((2 : Fin 5).1 - r.1.1 : ℤ).natAbs +
        ((2 : Fin 5).1 - r.2.1 : ℤ).natAbs : ℝ) = 1 := by
      exact_mod_cast hm
    constructor <;> linarith
  have hq : (0 : EReal) < quantSat₀ G turingInterp pertTrace (2, 2)
      (pertFormula 10 3 1 2 1 10 20) := by
    rw [quantSat₀_def, pertFormula, quantSat_and, lt_min_iff]
    refine ⟨?_, ?_⟩
    · simp only [quantSat_atom, turingInterp, pertTrace, zero_lt_one]
      exact EReal.coe_lt_coe_iff.mpr (by norm_num)
    · rw [quantSat_surrounded]
      refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num : (0 : ℝ) < 3))
        (le_trans ?_ (le_iSup₂ (f := fun A _ ↦
          min (⨅ ℓ' ∈ A, quantSat G turingInterp pertTrace 0 ℓ'
                (.eventually 0 1 (.always 0 10 (.atom (.ltAbsorb 3)))))
              (⨅ ℓ'' ∈ G.externalBoundaryFinset A, quantSat G turingInterp pertTrace 0 ℓ''
                (.always 0 20 (.atom (.ltAbsorb 3)))))
          {(2, 2)} ⟨by simp [hsub1], Finset.mem_singleton_self _, by simp [hsub2]⟩))
      refine le_min (le_iInf fun ℓ' ↦ le_iInf fun hℓ' ↦ ?_)
        (le_iInf fun ℓ'' ↦ le_iInf fun hℓ'' ↦ ?_)
      · rw [Finset.mem_singleton.mp hℓ']
        rw [quantSat_eventually]
        refine le_trans ?_ (le_iSup₂ (f := fun t' _ ↦
          quantSat G turingInterp pertTrace t' (2, 2) (.always 0 10 (.atom (.ltAbsorb 3))))
          1 ⟨by norm_num, by norm_num⟩)
        rw [quantSat_always]
        refine le_iInf fun t'' ↦ le_iInf fun ht'' ↦ ?_
        have ht''1 : ¬ t'' < 1 := by
          rcases ht'' with ⟨hlo, _⟩
          linarith
        simp only [quantSat_atom, turingInterp, pertTrace, ht''1, and_false, ↓reduceIte]
        exact EReal.coe_le_coe_iff.mpr (by norm_num)
      · have hℓ''ne : ℓ'' ≠ (2, 2) := fun heq ↦
          ((WeightedSpace.mem_externalBoundaryFinset G).mp hℓ'').1
            (heq ▸ Finset.mem_singleton_self _)
        rw [quantSat_always]
        refine le_iInf fun t' ↦ le_iInf fun _ ↦ ?_
        simp only [quantSat_atom, turingInterp, pertTrace, hℓ''ne, false_and, ↓reduceIte]
        exact EReal.coe_le_coe_iff.mpr (by norm_num)
  exact ⟨quantSat_pos_implies_boolSat G turingInterp pertTrace hq, hq⟩

/-- Atomic predicates for the bike-sharing case study:
`bikesPos` ($B > 0$, modeled as $B \ge 1$ on integer counts), `slotsPos` ($S > 0$, $S \ge 1$),
and `bikesZero` ($B = 0$, modeled as $-B \ge 0$ for nonnegative counts). -/
inductive BikeAtom : Type
  | bikesPos
  | slotsPos
  | bikesZero

/-- Quantitative atomic interpretation on bike/slot count pairs `(b, s) : ℝ × ℝ`. -/
@[expose] def bssInterp : BikeAtom → (ℝ × ℝ) → ℝ
  | .bikesPos, (b, _) => b - 1
  | .slotsPos, (_, s) => s - 1
  | .bikesZero, (b, _) => -b

/-- Bike-sharing property $\phi_1$:
$\mathcal{G}_{[0, T_{\mathrm{end}}]} (\diamonddiamond_{[0, d]} (B > 0) \wedge
\diamonddiamond_{[0, d]} (S > 0))$. -/
@[expose] def bssPhi1 (tEnd d : ℝ) : Formula BikeAtom :=
  .always 0 tEnd (.and (.somewhere 0 d (.atom .bikesPos)) (.somewhere 0 d (.atom .slotsPos)))

/-- Bike-sharing property $\phi_2$:
$\mathcal{G}_{[0, T_{\mathrm{end}}]} (\mathcal{F}_{[0, t]} ((B > 0) \wedge (S > 0)))$. -/
@[expose] def bssPhi2 (tEnd t : ℝ) : Formula BikeAtom :=
  .always 0 tEnd (.eventually 0 t (.and (.atom .bikesPos) (.atom .slotsPos)))

/-- Bike-sharing property $\phi_3$:
$\mathcal{G}_{[0, T_{\mathrm{end}}]} (B = 0 \to (B = 0) \mathbin{\mathcal{S}_{[0, d]}} (B > 0))$. -/
@[expose] def bssPhi3 (tEnd d : ℝ) : Formula BikeAtom :=
  .always 0 tEnd
    (.implies (.atom .bikesZero) (.surrounded 0 d (.atom .bikesZero) (.atom .bikesPos)))

/-- Bike-sharing property $\psi_1$:
$\mathcal{G}_{[0, T_{\mathrm{end}}]} (\diamonddiamond_{[0, d]} (\mathcal{F}_{[t_w, t_w]} (B > 0))
\wedge \diamonddiamond_{[0, d]} (\mathcal{F}_{[t_w, t_w]} (S > 0)))$. -/
@[expose] def bssPsi1 (tEnd d tw : ℝ) : Formula BikeAtom :=
  .always 0 tEnd
    (.and (.somewhere 0 d (.eventually tw tw (.atom .bikesPos)))
          (.somewhere 0 d (.eventually tw tw (.atom .slotsPos))))

/-- Bike-sharing property $\psi_3$:
$\mathcal{G}_{[0, T_{\mathrm{end}}]} (B = 0 \to
(B = 0) \mathbin{\mathcal{S}_{[0, d]}} (\mathcal{F}_{[t_w, t_w]} (B > 0)))$. -/
@[expose] def bssPsi3 (tEnd d tw : ℝ) : Formula BikeAtom :=
  .always 0 tEnd
    (.implies (.atom .bikesZero)
      (.surrounded 0 d (.atom .bikesZero) (.eventually tw tw (.atom .bikesPos))))

/-- Three-station bike-sharing network on `Fin 3` with symmetric inter-station distance `0.2` km
between consecutive stations (`0 — 1 — 2`). -/
@[expose] def bssWeightedSpace : WeightedSpace (Fin 3) where
  graph :=
    { Adj := fun i j ↦ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by omega⟩ }
  weight := fun _ _ ↦ 0.2
  posEdgeWeight := ⟨fun _ _ _ ↦ by norm_num, fun _ _ ↦ rfl⟩

/-- Intended-domain witness for the bike-sharing properties:
on a 3-station `0.2`-km network where station `0` stays empty of bikes `(0, 5)` and stations `1, 2`
have `(5, 5)`, station `0` satisfies `bssPhi1`, `bssPhi3`, `bssPsi1`, and `bssPsi3` at walking
distance `d = 0.2` km (`t_w = 2.4` min), while falsifying `bssPhi2` even for waiting time `t = 10`
min (illustrating that walking to a nearby station succeeds where waiting at a persistently empty
station fails). -/
theorem bss_witness :
    let G := bssWeightedSpace
    let bssTrace : ℝ → Fin 3 → ℝ × ℝ := fun _ i ↦ if i = 0 then (0, 5) else (5, 5)
    boolSat₀ G bssInterp bssTrace 0 (bssPhi1 40 0.2) ∧
      ¬ boolSat₀ G bssInterp bssTrace 0 (bssPhi2 40 10) ∧
      boolSat₀ G bssInterp bssTrace 0 (bssPhi3 40 0.2) ∧
      boolSat₀ G bssInterp bssTrace 0 (bssPsi1 40 0.2 2.4) ∧
      boolSat₀ G bssInterp bssTrace 0 (bssPsi3 40 0.2 2.4) := by
  intro G bssTrace
  have hadj01 : G.graph.Adj 0 1 := Or.inl rfl
  let walk01 : G.graph.Walk 0 1 := SimpleGraph.Walk.cons hadj01 .nil
  have hnn : ∀ ⦃u v : Fin 3⦄, G.graph.Adj u v → 0 ≤ G.weight u v := by
    intro u v _
    dsimp [G, bssWeightedSpace]
    norm_num
  have hdist01 : G.graph.weightedDist G.weight 0 1 ≤ 0.2 := by
    have hle := SimpleGraph.weightedDist_le_weight hnn walk01
    have hw : walk01.weight G.weight = 0.2 := by
      dsimp only [walk01]
      rw [SimpleGraph.Walk.weight_cons, SimpleGraph.Walk.weight_nil]
      simp [G, bssWeightedSpace]
    linarith
  have h01_band : (1 : Fin 3) ∈ G.distBand 0 0 0.2 := by
    rw [WeightedSpace.mem_distBand_iff]
    exact ⟨⟨walk01⟩, SimpleGraph.weightedDist_nonneg hnn 0 1, hdist01⟩
  have h00_band : (0 : Fin 3) ∈ G.distBand 0 0 0.2 := by
    rw [WeightedSpace.mem_distBand_iff]
    exact ⟨SimpleGraph.Reachable.rfl, SimpleGraph.weightedDist_nonneg hnn 0 0,
      (SimpleGraph.weightedDist_le_weight hnn .nil).trans (by norm_num)⟩
  have hB1 : ∀ t : ℝ, boolSat G bssInterp bssTrace t 1 (.atom .bikesPos) := by
    intro t
    simp [boolSat_atom, bssInterp, bssTrace]
  have hS1 : ∀ t : ℝ, boolSat G bssInterp bssTrace t 1 (.atom .slotsPos) := by
    intro t
    simp [boolSat_atom, bssInterp, bssTrace]
  have hB0 : ∀ t : ℝ, boolSat G bssInterp bssTrace t 0 (.atom .bikesZero) := by
    intro t
    simp [boolSat_atom, bssInterp, bssTrace]
  have hphi1 : boolSat₀ G bssInterp bssTrace 0 (bssPhi1 40 0.2) := by
    rw [boolSat₀_def, bssPhi1, boolSat_always]
    intro t _
    rw [boolSat_and]
    exact ⟨(boolSat_somewhere ..).mpr ⟨1, h01_band, hB1 t⟩,
      (boolSat_somewhere ..).mpr ⟨1, h01_band, hS1 t⟩⟩
  have hnophi2 : ¬ boolSat₀ G bssInterp bssTrace 0 (bssPhi2 40 10) := by
    intro hsat
    rw [boolSat₀_def, bssPhi2, boolSat_always] at hsat
    obtain ⟨t', _, hconj⟩ := (boolSat_eventually ..).mp (hsat 0 ⟨by norm_num, by norm_num⟩)
    have hpos := ((boolSat_and ..).mp hconj).1
    simp only [boolSat_atom, bssInterp, bssTrace, ↓reduceIte] at hpos
    norm_num at hpos
  have hB_ext_1 : ∀ r ∈ G.externalBoundary ({0} : Set (Fin 3)), r = 1 := by
    intro r hr
    rw [WeightedSpace.mem_externalBoundary_iff] at hr
    rcases hr with ⟨hr0, q, hq, hadj⟩
    rw [Set.mem_singleton_iff.mp hq] at hadj
    change (0 : Fin 3).1 + 1 = r.1 ∨ r.1 + 1 = (0 : Fin 3).1 at hadj
    fin_cases r <;> simp_all
  have hB_ext : G.externalBoundary ({0} : Set (Fin 3)) ⊆ G.distBand 0 0 0.2 := by
    intro r hr
    rw [hB_ext_1 r hr]
    exact h01_band
  have hphi3 : boolSat₀ G bssInterp bssTrace 0 (bssPhi3 40 0.2) := by
    rw [boolSat₀_def, bssPhi3, boolSat_always]
    intro t _
    rw [boolSat_implies]
    intro _
    rw [boolSat_surrounded]
    refine ⟨{0}, fun q hq ↦ (Set.mem_singleton_iff.mp hq) ▸ h00_band, Set.mem_singleton _,
      fun q hq ↦ (Set.mem_singleton_iff.mp hq) ▸ hB0 t, hB_ext, fun r hr ↦ ?_⟩
    rw [hB_ext_1 r hr]
    exact hB1 t
  have hpsi1 : boolSat₀ G bssInterp bssTrace 0 (bssPsi1 40 0.2 2.4) := by
    rw [boolSat₀_def, bssPsi1, boolSat_always]
    intro t _
    rw [boolSat_and]
    refine ⟨(boolSat_somewhere ..).mpr ⟨1, h01_band, ?_⟩,
      (boolSat_somewhere ..).mpr ⟨1, h01_band, ?_⟩⟩
    · rw [boolSat_eventually]
      exact ⟨t + 2.4, ⟨le_rfl, le_rfl⟩, hB1 _⟩
    · rw [boolSat_eventually]
      exact ⟨t + 2.4, ⟨le_rfl, le_rfl⟩, hS1 _⟩
  have hpsi3 : boolSat₀ G bssInterp bssTrace 0 (bssPsi3 40 0.2 2.4) := by
    rw [boolSat₀_def, bssPsi3, boolSat_always]
    intro t _
    rw [boolSat_implies]
    intro _
    rw [boolSat_surrounded]
    refine ⟨{0}, fun q hq ↦ (Set.mem_singleton_iff.mp hq) ▸ h00_band, Set.mem_singleton _,
      fun q hq ↦ (Set.mem_singleton_iff.mp hq) ▸ hB0 t, hB_ext, fun r hr ↦ ?_⟩
    rw [hB_ext_1 r hr, boolSat_eventually]
    exact ⟨t + 2.4, ⟨le_rfl, le_rfl⟩, hB1 _⟩
  exact ⟨hphi1, hnophi2, hphi3, hpsi1, hpsi3⟩

end CaseStudyFormulas

end Papers.arxiv_1706_09334
