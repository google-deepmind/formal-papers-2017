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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Clustering to Minimize the Sum of Radii: Core Definitions

Core mathematical definitions and foundational API for the Lean 4 formalization of
Monika Henzinger, Dariusz Leniowski, and Claire Mathieu,
*Dynamic clustering to minimize the sum of radii* (`arXiv:1707.02577`).

## Main definitions

* `HasDoublingDim`: doubling dimension bound `κ` of a metric space `(V, d)` (every closed ball of
  radius `r > 0` can be covered by at most `2^κ` closed balls of radius `r / 2`).
* `FacilityBall`, `IsValidBallCover`, `ballCoverCost`: ball-collection solutions and their costs.
* `FacilitySolution`, `IsValidFacilitySolution`, `facilitySolutionCost`: open-facility solutions
  and their equivalence with `IsValidBallCover`.
* `optCost`: optimal sum-of-radii clustering cost `OPT(C)` for a client set `C ⊆ V`.
* `minOpeningCost`, `minLogRadius`, `maxLogRadius`, `numLogRadii`: minimum facility opening cost
  `f_min` and discretized base-5 logradius parameters `ρ_min`, `ρ_max`.
* `FacilityPair`, `IsLaminar`: facility-logradius pairs `⟨j, r⟩` and laminar set families.

## Main results

* `HasDoublingDim.iterated_cover` and `HasDoublingDim.card_le_of_separated`: iterated covering
  and separated-subset packing bounds in doubling metric spaces.
* `optCost_eq_sInf_facilitySolution`: equivalence of ball-collection and open-facility formulations.
* `numLogRadii_le_logb_add_three`: explicit logarithmic bound on the number of logradii
  `ρ_max - ρ_min + 1 ≤ log_5(W / f_min) + 3`.
-/

public section

namespace Papers.arxiv_1707_02577

universe u

section DoublingDimension

/-- A metric space `(V, d)` has doubling dimension at most `κ` if every closed ball `B(x, r)` of
positive radius `r > 0` can be covered by at most `2^κ` closed balls of radius `r / 2`. -/
def HasDoublingDim (V : Type u) [MetricSpace V] (κ : ℝ) : Prop :=
  ∀ (x : V) (r : ℝ), 0 < r →
    ∃ S : Finset V, (S.card : ℝ) ≤ (2 : ℝ) ^ κ ∧
      Metric.closedBall x r ⊆ ⋃ y ∈ S, Metric.closedBall y (r / 2)

/-- Characterization of `HasDoublingDim`. -/
theorem hasDoublingDim_iff {V : Type u} [MetricSpace V] {κ : ℝ} :
    HasDoublingDim V κ ↔
      ∀ (x : V) (r : ℝ), 0 < r →
        ∃ S : Finset V, (S.card : ℝ) ≤ (2 : ℝ) ^ κ ∧
          Metric.closedBall x r ⊆ ⋃ y ∈ S, Metric.closedBall y (r / 2) :=
  Iff.rfl

/-- Any nonempty metric space with doubling dimension `κ` satisfies `0 ≤ κ`. -/
theorem HasDoublingDim.nonneg {V : Type u} [MetricSpace V] {κ : ℝ}
    (hκ : HasDoublingDim V κ) (hV : Nonempty V) : 0 ≤ κ := by
  obtain ⟨x⟩ := hV
  obtain ⟨S, hcard, hcov⟩ := hκ x 1 one_pos
  have hx : x ∈ ⋃ y ∈ S, Metric.closedBall y (1 / 2) :=
    hcov (Metric.mem_closedBall_self (by norm_num))
  rw [Set.mem_iUnion₂] at hx
  obtain ⟨y, hy, _⟩ := hx
  have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨y, hy⟩
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ κ := h1.trans hcard
  by_contra hlt
  push Not at hlt
  have hlt' : (2 : ℝ) ^ κ < (2 : ℝ) ^ (0 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
  rw [Real.rpow_zero] at hlt'
  linarith

/-- Iterating the doubling property `m` times covers any closed ball `B(x, r)` by at most
`2^(m * κ)` closed balls of radius `r / 2^m`. -/
theorem HasDoublingDim.iterated_cover {V : Type u} [MetricSpace V] {κ : ℝ}
    (hκ : HasDoublingDim V κ) (m : ℕ) (x : V) {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset V, (S.card : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * κ) ∧
      Metric.closedBall x r ⊆ ⋃ y ∈ S, Metric.closedBall y (r / (2 : ℝ) ^ m) := by
  classical
  induction m with
  | zero =>
    refine ⟨{x}, ?_, ?_⟩
    · simp
    · intro p hp
      simpa using hp
  | succ m ih =>
    obtain ⟨S, hScard, hScov⟩ := ih
    have hrm : 0 < r / (2 : ℝ) ^ m := by positivity
    have hex : ∀ y ∈ S, ∃ T : Finset V, (T.card : ℝ) ≤ (2 : ℝ) ^ κ ∧
        Metric.closedBall y (r / (2 : ℝ) ^ m) ⊆
          ⋃ z ∈ T, Metric.closedBall z (r / (2 : ℝ) ^ m / 2) :=
      fun y _ ↦ hκ y (r / (2 : ℝ) ^ m) hrm
    choose T hTcard hTcov using fun y ↦ hκ y (r / (2 : ℝ) ^ m) hrm
    refine ⟨S.biUnion T, ?_, ?_⟩
    · have h1 : ((S.biUnion T).card : ℝ) ≤ ∑ y ∈ S, ((T y).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have h2 : ∑ y ∈ S, ((T y).card : ℝ) ≤ ∑ _y ∈ S, (2 : ℝ) ^ κ :=
        Finset.sum_le_sum fun y _ ↦ hTcard y
      have h3 : (∑ _y ∈ S, (2 : ℝ) ^ κ) = (S.card : ℝ) * (2 : ℝ) ^ κ := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have h4 : (S.card : ℝ) * (2 : ℝ) ^ κ ≤ (2 : ℝ) ^ ((m : ℝ) * κ) * (2 : ℝ) ^ κ := by
        gcongr
      have h5 : (2 : ℝ) ^ ((m : ℝ) * κ) * (2 : ℝ) ^ κ = (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * κ) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        push_cast
        ring
      linarith
    · intro p hp
      have hpS := hScov hp
      rw [Set.mem_iUnion₂] at hpS
      obtain ⟨y, hyS, hpy⟩ := hpS
      have hpT := hTcov y hpy
      rw [Set.mem_iUnion₂] at hpT
      obtain ⟨z, hzT, hpz⟩ := hpT
      rw [Set.mem_iUnion₂]
      refine ⟨z, Finset.mem_biUnion.mpr ⟨y, hyS, hzT⟩, ?_⟩
      have heq : r / (2 : ℝ) ^ m / 2 = r / (2 : ℝ) ^ (m + 1) := by
        rw [div_div, pow_succ]
      rwa [heq] at hpz

/-- Any finite subset `P ⊆ B(x, r)` whose distinct points are pairwise at distance strictly
greater than `2 * (r / 2^m)` has cardinality at most `2^(m * κ)`. -/
theorem HasDoublingDim.card_le_of_separated {V : Type u} [MetricSpace V] {κ : ℝ}
    (hκ : HasDoublingDim V κ) (m : ℕ) (x : V) {r : ℝ} (hr : 0 < r)
    {P : Finset V} (hball : ∀ y ∈ P, y ∈ Metric.closedBall x r)
    (hsep : ∀ y ∈ P, ∀ z ∈ P, y ≠ z → 2 * (r / (2 : ℝ) ^ m) < dist y z) :
    (P.card : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * κ) := by
  classical
  obtain ⟨S, hScard, hScov⟩ := hκ.iterated_cover m x hr
  have hmap : ∀ y ∈ P, ∃ z ∈ S, y ∈ Metric.closedBall z (r / (2 : ℝ) ^ m) := by
    intro y hy
    have h := hScov (hball y hy)
    rw [Set.mem_iUnion₂] at h
    obtain ⟨z, hz, hzy⟩ := h
    exact ⟨z, hz, hzy⟩
  let g : V → V := fun y ↦ if h : y ∈ P then (hmap y h).choose else x
  have hg_mem : ∀ y ∈ P, g y ∈ S := by
    intro y hy
    simp only [g, dite_eq_left hy]
    exact (hmap y hy).choose_spec.1
  have hg_ball : ∀ y ∈ P, y ∈ Metric.closedBall (g y) (r / (2 : ℝ) ^ m) := by
    intro y hy
    simp only [g, dite_eq_left hy]
    exact (hmap y hy).choose_spec.2
  have hg_inj : Set.InjOn g P := by
    intro y hy z hz heq
    by_contra hne
    have hdy : dist y (g y) ≤ r / (2 : ℝ) ^ m := Metric.mem_closedBall.mp (hg_ball y hy)
    have hdz : dist z (g z) ≤ r / (2 : ℝ) ^ m := Metric.mem_closedBall.mp (hg_ball z hz)
    rw [← heq] at hdz
    have htri : dist y z ≤ dist y (g y) + dist (g y) z := dist_triangle y (g y) z
    rw [dist_comm (g y) z] at htri
    have hgt := hsep y hy z hz hne
    linarith
  have hle : P.card ≤ S.card := Finset.card_le_card_of_injOn g hg_mem hg_inj
  exact le_trans (by exact_mod_cast hle) hScard

end DoublingDimension

section ClusteringProblem

/-- A ball `B(center, radius)` centered at a facility `center` with radius `radius`. -/
@[ext]
structure FacilityBall (V : Type u) where
  /-- The center facility of the ball. -/
  center : V
  /-- The radius of the ball. -/
  radius : ℝ

/-- A finite collection of balls `B` is a valid clustering cover for client set `C` using
facilities from `F` if every ball is centered in `F` with nonnegative radius and every client
`c ∈ C` lies in some closed ball `B(b.center, b.radius)` with `b ∈ B`. -/
def IsValidBallCover {V : Type u} [MetricSpace V] (F : Finset V) (C : Set V)
    (B : Finset (FacilityBall V)) : Prop :=
  (∀ b ∈ B, b.center ∈ F ∧ 0 ≤ b.radius) ∧
    ∀ c ∈ C, ∃ b ∈ B, c ∈ Metric.closedBall b.center b.radius

/-- Characterization of `IsValidBallCover`. -/
theorem isValidBallCover_iff {V : Type u} [MetricSpace V] {F : Finset V} {C : Set V}
    {B : Finset (FacilityBall V)} :
    IsValidBallCover F C B ↔
      (∀ b ∈ B, b.center ∈ F ∧ 0 ≤ b.radius) ∧
        ∀ c ∈ C, ∃ b ∈ B, c ∈ Metric.closedBall b.center b.radius :=
  Iff.rfl

/-- Every ball in a valid cover is centered at a facility in `F`. -/
theorem IsValidBallCover.mem_fac {V : Type u} [MetricSpace V] {F : Finset V} {C : Set V}
    {B : Finset (FacilityBall V)} (hB : IsValidBallCover F C B) {b : FacilityBall V}
    (hb : b ∈ B) : b.center ∈ F :=
  (hB.1 b hb).1

/-- Every ball in a valid cover has nonnegative radius. -/
theorem IsValidBallCover.radius_nonneg {V : Type u} [MetricSpace V] {F : Finset V} {C : Set V}
    {B : Finset (FacilityBall V)} (hB : IsValidBallCover F C B) {b : FacilityBall V}
    (hb : b ∈ B) : 0 ≤ b.radius :=
  (hB.1 b hb).2

/-- Every client in `C` is covered by some ball in a valid cover `B`. -/
theorem IsValidBallCover.covers {V : Type u} [MetricSpace V] {F : Finset V} {C : Set V}
    {B : Finset (FacilityBall V)} (hB : IsValidBallCover F C B) {c : V} (hc : c ∈ C) :
    ∃ b ∈ B, c ∈ Metric.closedBall b.center b.radius :=
  hB.2 c hc

/-- Total cost `∑_{B(j, R) ∈ B} (f_j + R)` of a ball collection `B`. -/
def ballCoverCost {V : Type u} (f : V → ℝ) (B : Finset (FacilityBall V)) : ℝ :=
  ∑ b ∈ B, (f b.center + b.radius)

/-- Explicit sum formula for `ballCoverCost`. -/
theorem ballCoverCost_eq_sum {V : Type u} (f : V → ℝ) (B : Finset (FacilityBall V)) :
    ballCoverCost f B = ∑ b ∈ B, (f b.center + b.radius) := by
  rfl

/-- Any single ball's cost is bounded above by the total cost of a valid ball cover. -/
theorem ballCoverCost_single_le {V : Type u} [MetricSpace V] {F : Finset V} {C : Set V}
    {f : V → ℝ} {B : Finset (FacilityBall V)}
    (hf : ∀ j ∈ F, 0 ≤ f j) (hB : IsValidBallCover F C B) {b : FacilityBall V} (hb : b ∈ B) :
    f b.center + b.radius ≤ ballCoverCost f B := by
  unfold ballCoverCost
  refine Finset.single_le_sum (f := fun x ↦ f x.center + x.radius) (fun x hx ↦ ?_) hb
  linarith [hf x.center (hB.1 x hx).1, (hB.1 x hx).2]

@[simp]
theorem ballCoverCost_empty {V : Type u} (f : V → ℝ) :
    ballCoverCost f (∅ : Finset (FacilityBall V)) = 0 := by
  simp [ballCoverCost]

@[simp]
theorem ballCoverCost_singleton {V : Type u} (f : V → ℝ) (b : FacilityBall V) :
    ballCoverCost f {b} = f b.center + b.radius := by
  simp [ballCoverCost]

/-- Every valid ball cover has nonnegative cost when facility opening costs are nonnegative. -/
theorem ballCoverCost_nonneg {V : Type u} [MetricSpace V] {F : Finset V} {C : Set V}
    {f : V → ℝ} {B : Finset (FacilityBall V)}
    (hf : ∀ j ∈ F, 0 ≤ f j) (hB : IsValidBallCover F C B) :
    0 ≤ ballCoverCost f B := by
  unfold ballCoverCost
  refine Finset.sum_nonneg fun b hb ↦ ?_
  have ⟨hmem, hrad⟩ := hB.1 b hb
  linarith [hf b.center hmem]

/-- The empty ball collection validly covers the empty set of clients. -/
theorem isValidBallCover_empty {V : Type u} [MetricSpace V] (F : Finset V) :
    IsValidBallCover F (∅ : Set V) ∅ :=
  ⟨fun _ hb ↦ (Finset.notMem_empty _ hb).elim, fun _ hc ↦ hc.elim⟩

/-- A single ball centered at any facility `j ∈ F` with radius `W` covers every client set `C`
when `W` bounds all pairwise distances in `V`. -/
theorem isValidBallCover_singleton_of_diam {V : Type u} [MetricSpace V] {F : Finset V}
    {C : Set V} {j : V} {W : ℝ} (hj : j ∈ F) (hW0 : 0 ≤ W)
    (hW : ∀ x y : V, dist x y ≤ W) :
    IsValidBallCover F C {⟨j, W⟩} := by
  refine ⟨?_, ?_⟩
  · intro b hb
    rw [Finset.mem_singleton] at hb
    subst hb
    exact ⟨hj, hW0⟩
  · intro c _
    exact ⟨⟨j, W⟩, Finset.mem_singleton_self _, Metric.mem_closedBall.mpr (hW c j)⟩

/-- Optimal sum-of-radii clustering cost `OPT(C)` over all valid ball covers of `C`. -/
noncomputable def optCost {V : Type u} [MetricSpace V] (F : Finset V) (f : V → ℝ)
    (C : Set V) : ℝ :=
  sInf { cost : ℝ | ∃ B : Finset (FacilityBall V), IsValidBallCover F C B ∧
    ballCoverCost f B = cost }

/-- The set of costs of valid ball covers is bounded below by `0`. -/
theorem optCost_bddBelow {V : Type u} [MetricSpace V] {F : Finset V} {f : V → ℝ} {C : Set V}
    (hf : ∀ j ∈ F, 0 ≤ f j) :
    BddBelow { cost : ℝ | ∃ B : Finset (FacilityBall V), IsValidBallCover F C B ∧
      ballCoverCost f B = cost } := by
  refine ⟨0, ?_⟩
  rintro cost ⟨B, hB, rfl⟩
  exact ballCoverCost_nonneg hf hB

/-- `optCost` is at most the cost of any valid ball cover. -/
theorem optCost_le_of_isValidBallCover {V : Type u} [MetricSpace V] {F : Finset V} {f : V → ℝ}
    {C : Set V} {B : Finset (FacilityBall V)}
    (hf : ∀ j ∈ F, 0 ≤ f j) (hB : IsValidBallCover F C B) :
    optCost F f C ≤ ballCoverCost f B :=
  csInf_le (optCost_bddBelow hf) ⟨B, hB, rfl⟩

/-- `optCost` is nonnegative whenever facility opening costs are nonnegative. -/
theorem optCost_nonneg {V : Type u} [MetricSpace V] {F : Finset V} {f : V → ℝ} {C : Set V}
    (hf : ∀ j ∈ F, 0 ≤ f j) :
    0 ≤ optCost F f C := by
  unfold optCost
  exact Real.sInf_nonneg fun cost ⟨B, hB, hcost⟩ ↦ hcost ▸ ballCoverCost_nonneg hf hB

/-- `optCost` of the empty client set is `0`. -/
theorem optCost_empty {V : Type u} [MetricSpace V] {F : Finset V} {f : V → ℝ}
    (hf : ∀ j ∈ F, 0 ≤ f j) :
    optCost F f ∅ = 0 := by
  apply le_antisymm
  · have h := optCost_le_of_isValidBallCover hf (isValidBallCover_empty F)
    simpa using h
  · exact optCost_nonneg hf

/-- Any lower bound on all valid ball covers is a lower bound on `optCost`. -/
theorem le_optCost_of_forall {V : Type u} [MetricSpace V] {F : Finset V} {f : V → ℝ}
    {C : Set V} {W m : ℝ} (hF : F.Nonempty) (hW0 : 0 ≤ W) (hW : ∀ x y : V, dist x y ≤ W)
    (hm : ∀ B : Finset (FacilityBall V), IsValidBallCover F C B → m ≤ ballCoverCost f B) :
    m ≤ optCost F f C := by
  obtain ⟨j, hj⟩ := hF
  refine le_csInf ?_ ?_
  · exact ⟨ballCoverCost f {⟨j, W⟩}, {⟨j, W⟩},
      isValidBallCover_singleton_of_diam hj hW0 hW, rfl⟩
  · rintro cost ⟨B, hB, rfl⟩
    exact hm B hB

/-- Monotonicity of `optCost` in the client set `C`. -/
@[gcongr]
theorem optCost_mono {V : Type u} [MetricSpace V] {F : Finset V} {f : V → ℝ}
    {C₁ C₂ : Set V} {W : ℝ} (hF : F.Nonempty) (hf : ∀ j ∈ F, 0 ≤ f j)
    (hW0 : 0 ≤ W) (hW : ∀ x y : V, dist x y ≤ W) (hsub : C₁ ⊆ C₂) :
    optCost F f C₁ ≤ optCost F f C₂ := by
  refine le_optCost_of_forall hF hW0 hW fun B hB ↦ ?_
  exact optCost_le_of_isValidBallCover hf ⟨hB.1, fun c hc ↦ hB.2 c (hsub hc)⟩

/-- An open-facility clustering solution: a finite set of open facilities, each associated with a
single radius. -/
@[ext]
structure FacilitySolution (V : Type u) where
  /-- The finite set of open facilities. -/
  openFac : Finset V
  /-- The radius assigned to each facility. -/
  radius : V → ℝ

/-- Validity of a `FacilitySolution` covering client set `C` using facilities from `F`. -/
def IsValidFacilitySolution {V : Type u} [MetricSpace V] (F : Finset V) (C : Set V)
    (sol : FacilitySolution V) : Prop :=
  sol.openFac ⊆ F ∧ (∀ j ∈ sol.openFac, 0 ≤ sol.radius j) ∧
    ∀ c ∈ C, ∃ j ∈ sol.openFac, c ∈ Metric.closedBall j (sol.radius j)

/-- Cost `∑_{j ∈ openFac} (f_j + R_j)` of an open-facility solution. -/
def facilitySolutionCost {V : Type u} (f : V → ℝ) (sol : FacilitySolution V) : ℝ :=
  ∑ j ∈ sol.openFac, (f j + sol.radius j)

/-- Convert an open-facility solution to a ball collection of identical cost and coverage. -/
noncomputable def FacilitySolution.toBallCover {V : Type u} (sol : FacilitySolution V) :
    Finset (FacilityBall V) := by
  classical
  exact sol.openFac.image fun j ↦ ⟨j, sol.radius j⟩

/-- `FacilitySolution.toBallCover` preserves validity. -/
theorem FacilitySolution.toBallCover_isValid {V : Type u} [MetricSpace V] {F : Finset V}
    {C : Set V} {sol : FacilitySolution V} (hsol : IsValidFacilitySolution F C sol) :
    IsValidBallCover F C sol.toBallCover := by
  classical
  refine ⟨?_, ?_⟩
  · intro b hb
    unfold toBallCover at hb
    rw [Finset.mem_image] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    exact ⟨hsol.1 hj, hsol.2.1 j hj⟩
  · intro c hc
    obtain ⟨j, hj, hcj⟩ := hsol.2.2 c hc
    refine ⟨⟨j, sol.radius j⟩, ?_, hcj⟩
    unfold toBallCover
    exact Finset.mem_image.mpr ⟨j, hj, rfl⟩

/-- `FacilitySolution.toBallCover` preserves cost exactly. -/
theorem FacilitySolution.ballCoverCost_toBallCover {V : Type u} (f : V → ℝ)
    (sol : FacilitySolution V) :
    ballCoverCost f sol.toBallCover = facilitySolutionCost f sol := by
  classical
  unfold ballCoverCost facilitySolutionCost toBallCover
  rw [Finset.sum_image]
  intro j₁ _ j₂ _ h
  exact congrArg FacilityBall.center h

/-- Deduplicate a ball collection into a `FacilitySolution` assigning to each center its maximum
radius in `B`, preserving coverage and not increasing cost. -/
noncomputable def dedupToFacilitySolution {V : Type u} (B : Finset (FacilityBall V)) :
    FacilitySolution V := by
  classical
  exact
    { openFac := B.image FacilityBall.center
      radius := fun j ↦
        if h : (B.filter (fun b ↦ b.center = j)).Nonempty then
          (B.filter (fun b ↦ b.center = j)).sup' h FacilityBall.radius
        else 0 }

/-- `dedupToFacilitySolution` produces a valid `FacilitySolution` from any valid ball cover. -/
theorem dedupToFacilitySolution_isValid {V : Type u} [MetricSpace V] {F : Finset V} {C : Set V}
    {B : Finset (FacilityBall V)} (hB : IsValidBallCover F C B) :
    IsValidFacilitySolution F C (dedupToFacilitySolution B) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    unfold dedupToFacilitySolution at hj
    simp only [Finset.mem_image] at hj
    obtain ⟨b, hb, rfl⟩ := hj
    exact (hB.1 b hb).1
  · intro j hj
    unfold dedupToFacilitySolution at hj ⊢
    simp only [Finset.mem_image] at hj
    obtain ⟨b, hb, rfl⟩ := hj
    have hne : (B.filter (fun b' ↦ b'.center = b.center)).Nonempty :=
      ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩
    have hbF : b ∈ B.filter (fun b' ↦ b'.center = b.center) := Finset.mem_filter.mpr ⟨hb, rfl⟩
    simp only [dite_eq_left hne]
    exact le_trans (hB.1 b hb).2 (Finset.le_sup' FacilityBall.radius hbF)
  · intro c hc
    obtain ⟨b, hb, hcb⟩ := hB.2 c hc
    refine ⟨b.center, ?_, ?_⟩
    · unfold dedupToFacilitySolution
      exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
    · unfold dedupToFacilitySolution
      have hne : (B.filter (fun b' ↦ b'.center = b.center)).Nonempty :=
        ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩
      have hbF : b ∈ B.filter (fun b' ↦ b'.center = b.center) := Finset.mem_filter.mpr ⟨hb, rfl⟩
      simp only [dite_eq_left hne]
      have hle : b.radius ≤ (B.filter (fun b' ↦ b'.center = b.center)).sup' hne
          FacilityBall.radius :=
        Finset.le_sup' FacilityBall.radius hbF
      exact Metric.closedBall_subset_closedBall hle hcb

/-- Deduplicating a valid ball cover does not increase its cost. -/
theorem facilitySolutionCost_dedup_le {V : Type u} [MetricSpace V] {F : Finset V} {C : Set V}
    {f : V → ℝ} {B : Finset (FacilityBall V)}
    (hf : ∀ j ∈ F, 0 ≤ f j) (hB : IsValidBallCover F C B) :
    facilitySolutionCost f (dedupToFacilitySolution B) ≤ ballCoverCost f B := by
  classical
  unfold facilitySolutionCost ballCoverCost dedupToFacilitySolution
  simp only
  have hpart : ∑ b ∈ B, (f b.center + b.radius) =
      ∑ j ∈ B.image FacilityBall.center,
        ∑ b ∈ B.filter (fun b ↦ b.center = j), (f b.center + b.radius) :=
    (Finset.sum_fiberwise_of_maps_to (g := FacilityBall.center)
      (fun b hb ↦ Finset.mem_image_of_mem _ hb) _).symm
  rw [hpart]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [Finset.mem_image] at hj
  obtain ⟨b₀, hb₀, rfl⟩ := hj
  set S := B.filter (fun b ↦ b.center = b₀.center)
  have hne : S.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨hb₀, rfl⟩⟩
  simp only [dite_eq_left hne]
  obtain ⟨bmax, hbmax, hsup⟩ := Finset.exists_mem_eq_sup' hne FacilityBall.radius
  rw [hsup]
  have hsingle : f b₀.center + bmax.radius = f bmax.center + bmax.radius := by
    rw [(Finset.mem_filter.mp hbmax).2]
  rw [hsingle]
  refine Finset.single_le_sum (f := fun b ↦ f b.center + b.radius) (fun b hb ↦ ?_) hbmax
  have hbB := (Finset.mem_filter.mp hb).1
  linarith [hf b.center (hB.1 b hbB).1, (hB.1 b hbB).2]

/-- `optCost` over ball collections equals the infimum of costs over open-facility solutions. -/
theorem optCost_eq_sInf_facilitySolution {V : Type u} [MetricSpace V] {F : Finset V}
    {f : V → ℝ} {C : Set V} {W : ℝ}
    (hF : F.Nonempty) (hf : ∀ j ∈ F, 0 ≤ f j) (hW0 : 0 ≤ W) (hW : ∀ x y : V, dist x y ≤ W) :
    optCost F f C =
      sInf { cost : ℝ | ∃ sol : FacilitySolution V, IsValidFacilitySolution F C sol ∧
        facilitySolutionCost f sol = cost } := by
  obtain ⟨j₀, hj₀⟩ := hF
  have hneSol : { cost : ℝ | ∃ sol : FacilitySolution V, IsValidFacilitySolution F C sol ∧
      facilitySolutionCost f sol = cost }.Nonempty := by
    refine ⟨_, ⟨{j₀}, fun _ ↦ W⟩, ⟨?_, ?_, ?_⟩, rfl⟩
    · exact Finset.singleton_subset_iff.mpr hj₀
    · intro j _; exact hW0
    · intro c _; exact ⟨j₀, Finset.mem_singleton_self _, Metric.mem_closedBall.mpr (hW c j₀)⟩
  have hbddSol : BddBelow { cost : ℝ | ∃ sol : FacilitySolution V,
      IsValidFacilitySolution F C sol ∧ facilitySolutionCost f sol = cost } := by
    refine ⟨0, ?_⟩
    rintro cost ⟨sol, hsol, rfl⟩
    exact Finset.sum_nonneg fun j hj ↦ by linarith [hf j (hsol.1 hj), hsol.2.1 j hj]
  apply le_antisymm
  · refine le_csInf hneSol ?_
    rintro cost ⟨sol, hsol, rfl⟩
    rw [← sol.ballCoverCost_toBallCover f]
    exact optCost_le_of_isValidBallCover hf (sol.toBallCover_isValid hsol)
  · refine le_optCost_of_forall ⟨j₀, hj₀⟩ hW0 hW fun B hB ↦ ?_
    exact le_trans (csInf_le hbddSol ⟨dedupToFacilitySolution B,
      dedupToFacilitySolution_isValid hB, rfl⟩) (facilitySolutionCost_dedup_le hf hB)

end ClusteringProblem

section LogRadii

/-- The minimum facility opening cost `f_min = min_{j ∈ F} f_j`. -/
noncomputable def minOpeningCost {V : Type u} (F : Finset V) (hF : F.Nonempty)
    (f : V → ℝ) : ℝ :=
  F.inf' hF f

/-- `minOpeningCost` is at most `f j` for every facility `j ∈ F`. -/
theorem minOpeningCost_le {V : Type u} {F : Finset V} (hF : F.Nonempty) (f : V → ℝ)
    {j : V} (hj : j ∈ F) :
    minOpeningCost F hF f ≤ f j :=
  Finset.inf'_le f hj

/-- Some facility in `F` achieves `minOpeningCost`. -/
theorem exists_mem_eq_minOpeningCost {V : Type u} {F : Finset V} (hF : F.Nonempty) (f : V → ℝ) :
    ∃ j ∈ F, f j = minOpeningCost F hF f := by
  obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_inf' hF f
  exact ⟨j, hj, heq.symm⟩

/-- `minOpeningCost` is positive whenever every facility has positive opening cost. -/
theorem minOpeningCost_pos {V : Type u} {F : Finset V} (hF : F.Nonempty) {f : V → ℝ}
    (hf : ∀ j ∈ F, 0 < f j) :
    0 < minOpeningCost F hF f := by
  obtain ⟨j, hj, heq⟩ := exists_mem_eq_minOpeningCost hF f
  rw [← heq]
  exact hf j hj

/-- The minimum logradius `ρ_min = ⌊log_5 f_min⌋` (Section 2.1). -/
noncomputable def minLogRadius (fMin : ℝ) : ℤ :=
  ⌊Real.logb 5 fMin⌋

/-- The maximum logradius `ρ_max = ⌈log_5 W⌉` (Section 2.1). -/
noncomputable def maxLogRadius (W : ℝ) : ℤ :=
  ⌈Real.logb 5 W⌉

/-- The number of integer logradii in `[ρ_min, ρ_max]`, namely `ρ_max - ρ_min + 1`. -/
noncomputable def numLogRadii (fMin W : ℝ) : ℕ :=
  (maxLogRadius W - minLogRadius fMin + 1).toNat

/-- Helper: `5^z ≤ x ↔ (z : ℝ) ≤ log_5 x` for `x > 0`. -/
theorem zpow_five_le_iff_le_logb {x : ℝ} (hx : 0 < x) (z : ℤ) :
    (5 : ℝ) ^ z ≤ x ↔ (z : ℝ) ≤ Real.logb 5 x := by
  rw [← Real.rpow_intCast (5 : ℝ) z]
  constructor
  · intro h
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 5) (by positivity) h
    rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 5) (by norm_num : (5 : ℝ) ≠ 1)] at hlog
  · intro h
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5) h
    rwa [Real.rpow_logb (by norm_num : (0 : ℝ) < 5) (by norm_num : (5 : ℝ) ≠ 1) hx] at hpow

/-- Helper: `x ≤ 5^z ↔ log_5 x ≤ (z : ℝ)` for `x > 0`. -/
theorem le_zpow_five_iff_logb_le {x : ℝ} (hx : 0 < x) (z : ℤ) :
    x ≤ (5 : ℝ) ^ z ↔ Real.logb 5 x ≤ (z : ℝ) := by
  rw [← Real.rpow_intCast (5 : ℝ) z]
  constructor
  · intro h
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 5) hx h
    rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 5) (by norm_num : (5 : ℝ) ≠ 1)] at hlog
  · intro h
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5) h
    rwa [Real.rpow_logb (by norm_num : (0 : ℝ) < 5) (by norm_num : (5 : ℝ) ≠ 1) hx] at hpow

/-- Helper: `x < 5^z ↔ log_5 x < (z : ℝ)` for `x > 0`. -/
theorem lt_zpow_five_iff_logb_lt {x : ℝ} (hx : 0 < x) (z : ℤ) :
    x < (5 : ℝ) ^ z ↔ Real.logb 5 x < (z : ℝ) := by
  rw [← Real.rpow_intCast (5 : ℝ) z]
  constructor
  · intro h
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 5) hx h
    rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 5) (by norm_num : (5 : ℝ) ≠ 1)] at hlog
  · intro h
    have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 5) h
    rwa [Real.rpow_logb (by norm_num : (0 : ℝ) < 5) (by norm_num : (5 : ℝ) ≠ 1) hx] at hpow

/-- `minLogRadius fMin ≤ log_5 fMin`. -/
theorem minLogRadius_le_logb (fMin : ℝ) : (minLogRadius fMin : ℝ) ≤ Real.logb 5 fMin := by
  exact Int.floor_le (Real.logb 5 fMin)

/-- `⌈log_5 x⌉ ≤ maxLogRadius W` whenever `0 < x ≤ W`. -/
theorem ceil_logb_le_maxLogRadius {x W : ℝ} (hx : 0 < x) (hxW : x ≤ W) :
    ⌈Real.logb 5 x⌉ ≤ maxLogRadius W := by
  exact Int.ceil_mono (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 5) hx hxW)

/-- `5^(minLogRadius fMin) ≤ fMin`. -/
theorem zpow_minLogRadius_le {fMin : ℝ} (hf : 0 < fMin) :
    (5 : ℝ) ^ minLogRadius fMin ≤ fMin :=
  (zpow_five_le_iff_le_logb hf _).mpr (Int.floor_le (Real.logb 5 fMin))

/-- `fMin < 5^(minLogRadius fMin + 1)`. -/
theorem lt_zpow_minLogRadius_add_one {fMin : ℝ} (hf : 0 < fMin) :
    fMin < (5 : ℝ) ^ (minLogRadius fMin + 1) := by
  rw [lt_zpow_five_iff_logb_lt hf]
  push_cast
  exact Int.lt_floor_add_one (Real.logb 5 fMin)

/-- `W ≤ 5^(maxLogRadius W)`. -/
theorem le_zpow_maxLogRadius {W : ℝ} (hW : 0 < W) :
    W ≤ (5 : ℝ) ^ maxLogRadius W :=
  (le_zpow_five_iff_logb_le hW _).mpr (Int.le_ceil (Real.logb 5 W))

/-- `5^(maxLogRadius W) < 5 * W`. -/
theorem zpow_maxLogRadius_lt_five_mul {W : ℝ} (hW : 0 < W) :
    (5 : ℝ) ^ maxLogRadius W < 5 * W := by
  have h1 : (maxLogRadius W : ℝ) < Real.logb 5 W + 1 := Int.ceil_lt_add_one (Real.logb 5 W)
  have h2 : (5 : ℝ) ^ (maxLogRadius W : ℝ) < (5 : ℝ) ^ (Real.logb 5 W + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 5) h1
  rw [Real.rpow_intCast, Real.rpow_add (by norm_num : (0 : ℝ) < 5), Real.rpow_one,
    Real.rpow_logb (by norm_num : (0 : ℝ) < 5) (by norm_num : (5 : ℝ) ≠ 1) hW, mul_comm] at h2
  exact h2

/-- `minLogRadius fMin ≤ maxLogRadius W` whenever `0 < fMin ≤ W`. -/
theorem minLogRadius_le_maxLogRadius {fMin W : ℝ} (hf : 0 < fMin) (hW : fMin ≤ W) :
    minLogRadius fMin ≤ maxLogRadius W := by
  have hlog : Real.logb 5 fMin ≤ Real.logb 5 W :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 5) hf hW
  have hle : (minLogRadius fMin : ℝ) ≤ (maxLogRadius W : ℝ) :=
    le_trans (Int.floor_le _) (le_trans hlog (Int.le_ceil _))
  exact_mod_cast hle

/-- If `1 ≤ fMin`, then `0 ≤ minLogRadius fMin` so all logradii are non-negative integers. -/
theorem minLogRadius_nonneg {fMin : ℝ} (hf : 1 ≤ fMin) : 0 ≤ minLogRadius fMin := by
  unfold minLogRadius
  exact Int.floor_nonneg.mpr (Real.logb_nonneg (by norm_num : (1 : ℝ) < 5) hf)

/-- There is at least one logradius when `0 < fMin ≤ W`. -/
theorem numLogRadii_pos {fMin W : ℝ} (hf : 0 < fMin) (hW : fMin ≤ W) :
    0 < numLogRadii fMin W := by
  unfold numLogRadii
  have hle := minLogRadius_le_maxLogRadius hf hW
  omega

/-- Cast of `numLogRadii fMin W` to `ℤ`. -/
theorem numLogRadii_intCast {fMin W : ℝ} (hf : 0 < fMin) (hW : fMin ≤ W) :
    (numLogRadii fMin W : ℤ) = maxLogRadius W - minLogRadius fMin + 1 := by
  unfold numLogRadii
  have hle := minLogRadius_le_maxLogRadius hf hW
  omega

/-- The integer interval `Finset.Icc (minLogRadius fMin) (maxLogRadius W)` has cardinality
`numLogRadii fMin W`. -/
theorem card_Icc_logRadii (fMin W : ℝ) :
    (Finset.Icc (minLogRadius fMin) (maxLogRadius W)).card = numLogRadii fMin W := by
  unfold numLogRadii
  rw [Int.card_Icc]
  congr 1
  omega

/-- Explicit upper bound on the number of logradii:
`ρ_max - ρ_min + 1 ≤ log_5(W / f_min) + 3`. -/
theorem numLogRadii_le_logb_add_three {fMin W : ℝ} (hf : 0 < fMin) (hW : fMin ≤ W) :
    (numLogRadii fMin W : ℝ) ≤ Real.logb 5 (W / fMin) + 3 := by
  have hcast : (numLogRadii fMin W : ℝ) =
      (maxLogRadius W : ℝ) - (minLogRadius fMin : ℝ) + 1 := by
    have h := numLogRadii_intCast hf hW
    have h' : ((numLogRadii fMin W : ℤ) : ℝ) = ((maxLogRadius W - minLogRadius fMin + 1 : ℤ) : ℝ) :=
      congrArg Int.cast h
    push_cast at h'
    exact h'
  rw [hcast, Real.logb_div (ne_of_gt (lt_of_lt_of_le hf hW)) (ne_of_gt hf)]
  have h1 : (maxLogRadius W : ℝ) < Real.logb 5 W + 1 := Int.ceil_lt_add_one _
  have h2 : Real.logb 5 fMin - 1 < (minLogRadius fMin : ℝ) := Int.sub_one_lt_floor _
  linarith

/-- Purely multiplicative logarithmic bound `numLogRadii ≤ 7 * log(W / f_min)` whenever
`W ≥ 2 * f_min`. -/
theorem numLogRadii_le_seven_mul_log {fMin W : ℝ} (hf : 0 < fMin) (hW : 2 * fMin ≤ W) :
    (numLogRadii fMin W : ℝ) ≤ 7 * Real.log (W / fMin) := by
  have hle : fMin ≤ W := by linarith
  have hbase := numLogRadii_le_logb_add_three hf hle
  have hratio : (2 : ℝ) ≤ W / fMin := (le_div_iff₀ hf).mpr hW
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlog5 : (1 : ℝ) ≤ Real.log 5 := by
    have h4 : Real.log (4 : ℝ) ≤ Real.log 5 := Real.log_le_log (by norm_num) (by norm_num)
    have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    linarith
  have hlog_ge : Real.log 2 ≤ Real.log (W / fMin) :=
    Real.log_le_log (by norm_num) hratio
  have hlog_pos : 0 < Real.log (W / fMin) := by linarith
  have hlogb_le : Real.logb 5 (W / fMin) ≤ Real.log (W / fMin) := by
    rw [Real.logb]
    exact div_le_self (le_of_lt hlog_pos) hlog5
  linarith

end LogRadii

section PairsAndLaminar

/-- A facility-logradius pair `⟨j, r⟩` consisting of a facility `j ∈ V` and an integer logradius
`r : ℤ`. -/
@[ext]
structure FacilityPair (V : Type u) where
  /-- The facility `j`. -/
  fac : V
  /-- The integer logradius `r`. -/
  level : ℤ

/-- A collection `𝒜` of subsets of `α` is *laminar* if for any `A, B ∈ 𝒜`, either `A ∩ B = ∅`,
`A ⊆ B`, or `B ⊆ A` (Section 2.4). -/
def IsLaminar {α : Type u} (𝒜 : Set (Set α)) : Prop :=
  ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ∩ B = ∅ ∨ A ⊆ B ∨ B ⊆ A

/-- Characterization of `IsLaminar`. -/
theorem isLaminar_iff {α : Type u} {𝒜 : Set (Set α)} :
    IsLaminar 𝒜 ↔ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ∩ B = ∅ ∨ A ⊆ B ∨ B ⊆ A :=
  Iff.rfl

/-- Characterization of `IsLaminar` using `Disjoint`. -/
theorem isLaminar_iff_disjoint {α : Type u} {𝒜 : Set (Set α)} :
    IsLaminar 𝒜 ↔ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A := by
  simp only [IsLaminar, Set.disjoint_iff_inter_eq_empty]

end PairsAndLaminar

end Papers.arxiv_1707_02577

end
