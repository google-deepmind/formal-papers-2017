module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, "A Duality Between
   Depth-Three Formulas and Approximation by Depth-Two", arXiv:1705.03588,
   https://arxiv.org/abs/1705.03588. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import PaperLib.Computability.Circuit.DepthThree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Core Definitions for Duality Between Depth-Three Formulas and Depth-Two Approximation

Defines the finite probability distributions (`DistOn`), general circuit classes (`CircuitClass`),
one-sided correlation per size (`corrAtDist`, `maxOneSidedCorr`), minimum `OR ∘ 𝒞` size
(`minOrClassSize`), CNF and monotone CNF specializations (`cnfCorr`, `monotoneCnfCorr`),
depth-three circuit size with clause sharing (`depthThreeCircuitSize`), and hypergraph minimum
hitting-set quantities (`IsHittingSet`, `minHittingSetSize`, `numMinHittingSets`, `hypergraphT`)
from Sections 1–3 of Shuichi Hirahara, "A Duality Between Depth-Three Formulas and Approximation
by Depth-Two" (`arXiv:1705.03588`).
-/

public section

namespace Papers.arxiv_1705_03588

open Finset Cslib Cslib.Logic.PL PaperLib.Circuit

/-! ### Accepting sets and finite probability distributions -/

/-- The set `f⁻¹(1)` of accepting inputs of a Boolean function `f`. -/
def ones {n : ℕ} (f : BooleanFunction n) : Finset (BitString n) :=
  univ.filter fun x ↦ f x = true

/-- Explicit filter form of `ones f`. -/
theorem ones_eq_filter {n : ℕ} (f : BooleanFunction n) :
    ones f = univ.filter (fun x : BitString n ↦ f x = true) := by
  simp [ones]

/-- Cardinality of `BooleanFunction n` is `2 ^ (2 ^ n)`. -/
theorem card_booleanFunction (n : ℕ) : Fintype.card (BooleanFunction n) = 2 ^ (2 ^ n) := by
  change Fintype.card (BitString n → Bool) = 2 ^ (2 ^ n)
  simp

/-- Membership in `ones f` holds iff `f x = true`. -/
@[simp] theorem mem_ones {n : ℕ} {f : BooleanFunction n} {x : BitString n} :
    x ∈ ones f ↔ f x = true := by
  simp [ones]

/-- A finite probability distribution supported on a `Finset` `S`. -/
@[ext] structure DistOn {α : Type*} (S : Finset α) where
  /-- Probability mass assigned to each element. -/
  prob : α → ℝ
  /-- All probability masses are nonnegative. -/
  nonneg : ∀ x, 0 ≤ prob x
  /-- Elements outside `S` receive probability mass `0`. -/
  zero_of_notMem : ∀ x, x ∉ S → prob x = 0
  /-- The probability masses over `S` sum to `1`. -/
  sum_eq_one : ∑ x ∈ S, prob x = 1

namespace DistOn

variable {α : Type*} {S : Finset α}

/-- Probability of a Boolean event `p` under a distribution `μ` on `S`. -/
def probEvent (μ : DistOn S) (p : α → Bool) : ℝ :=
  ∑ x ∈ S, if p x = true then μ.prob x else 0

/-- Expansion of `probEvent μ p` as a finite sum over `S`. -/
theorem probEvent_eq_sum (μ : DistOn S) (p : α → Bool) :
    μ.probEvent p = ∑ x ∈ S, if p x = true then μ.prob x else 0 := by
  simp [probEvent]

/-- `probEvent μ p` equals the sum of `μ.prob x` over `x ∈ S` with `p x = true`. -/
theorem probEvent_eq_sum_filter (μ : DistOn S) (p : α → Bool) :
    μ.probEvent p = ∑ x ∈ S.filter fun x ↦ p x = true, μ.prob x := by
  rw [probEvent, Finset.sum_filter]

/-- Event probabilities are nonnegative. -/
theorem probEvent_nonneg (μ : DistOn S) (p : α → Bool) : 0 ≤ μ.probEvent p :=
  Finset.sum_nonneg fun x _ ↦ by
    split_ifs
    · exact μ.nonneg x
    · exact le_rfl

/-- Event probabilities are at most `1`. -/
theorem probEvent_le_one (μ : DistOn S) (p : α → Bool) : μ.probEvent p ≤ 1 := by
  rw [← μ.sum_eq_one, probEvent]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact μ.nonneg x

/-- Event probabilities are monotone in the event predicate. -/
theorem probEvent_mono (μ : DistOn S) {p q : α → Bool}
    (hpq : ∀ x ∈ S, p x = true → q x = true) :
    μ.probEvent p ≤ μ.probEvent q := by
  refine Finset.sum_le_sum fun x hx ↦ ?_
  split_ifs with hp hq hq
  · exact le_rfl
  · exact (hq (hpq x hx hp)).elim
  · exact μ.nonneg x
  · exact le_rfl

/-- Event probabilities agree for predicates that agree on `S`. -/
theorem probEvent_congr (μ : DistOn S) {p q : α → Bool}
    (hpq : ∀ x ∈ S, p x = q x) :
    μ.probEvent p = μ.probEvent q :=
  Finset.sum_congr rfl fun x hx ↦ by rw [hpq x hx]

/-- Event probability of the constant `true` predicate is `1`. -/
@[simp] theorem probEvent_const_true (μ : DistOn S) :
    μ.probEvent (fun _ ↦ true) = 1 := by
  simpa [probEvent] using μ.sum_eq_one

/-- Event probability of the constant `false` predicate is `0`. -/
@[simp] theorem probEvent_const_false (μ : DistOn S) :
    μ.probEvent (fun _ ↦ false) = 0 := by
  simp [probEvent]

/-- The uniform distribution on a nonempty `Finset` `S`. -/
noncomputable def uniform [DecidableEq α] {S : Finset α} (hS : S.Nonempty) : DistOn S where
  prob x := if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0
  nonneg x := by
    split_ifs
    · positivity
    · exact le_rfl
  zero_of_notMem x hx := by simp [hx]
  sum_eq_one := by
    have hpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
    calc ∑ x ∈ S, (if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0)
        = ∑ _x ∈ S, (1 : ℝ) / (S.card : ℝ) :=
          Finset.sum_congr rfl fun x hx ↦ by simp [hx]
      _ = (S.card : ℝ) * (1 / (S.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by field_simp

/-- Evaluation of `DistOn.uniform` on a point of `S`. -/
theorem uniform_prob_of_mem [DecidableEq α] {S : Finset α} (hS : S.Nonempty) {x : α} (hx : x ∈ S) :
    (uniform hS).prob x = 1 / (S.card : ℝ) := by
  simp [uniform, hx]

/-- Probability of an event under the uniform distribution on `S`. -/
theorem probEvent_uniform [DecidableEq α] {S : Finset α} (hS : S.Nonempty) (p : α → Bool) :
    (uniform hS).probEvent p = ((S.filter fun x ↦ p x = true).card : ℝ) / (S.card : ℝ) := by
  rw [probEvent_eq_sum_filter]
  calc ∑ x ∈ S.filter fun x ↦ p x = true, (uniform hS).prob x
      = ∑ _x ∈ S.filter fun x ↦ p x = true, (1 : ℝ) / (S.card : ℝ) :=
        Finset.sum_congr rfl fun x hx ↦ uniform_prob_of_mem hS (Finset.mem_filter.mp hx).1
    _ = ((S.filter fun x ↦ p x = true).card : ℝ) * (1 / (S.card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((S.filter fun x ↦ p x = true).card : ℝ) / (S.card : ℝ) := by ring

end DistOn

/-! ### General circuit classes and one-sided correlation per size -/

/-- One-sided error condition `g⁻¹(1) ⊆ f⁻¹(1)` (`g ≤ f` pointwise). -/
abbrev OneSidedSub {n : ℕ} (g f : BooleanFunction n) : Prop :=
  ∀ x, g x = true → f x = true

/-- Pointwise characterization of `OneSidedSub`. -/
theorem oneSidedSub_iff {n : ℕ} {g f : BooleanFunction n} :
    OneSidedSub g f ↔ ∀ x, g x = true → f x = true :=
  Iff.rfl

/-- A Boolean circuit or formula class over `n` variables with representation type `C`. -/
structure CircuitClass (C : Type*) (n : ℕ) where
  /-- Set of valid circuits belonging to the class. -/
  mem : Set C
  /-- Semantic evaluation map to Boolean functions on `n` bits. -/
  eval : C → BooleanFunction n
  /-- Size measure of each circuit. -/
  size : C → ℕ

namespace CircuitClass

variable {C : Type*} {n : ℕ}

/-- Circuits in `𝒞` making one-sided error with respect to `f` (`φ⁻¹(1) ⊆ f⁻¹(1)`). -/
abbrev valid (𝒞 : CircuitClass C n) (f : BooleanFunction n) : Set C :=
  {φ | φ ∈ 𝒞.mem ∧ OneSidedSub (𝒞.eval φ) f}

/-- Membership in `𝒞.valid f`. -/
theorem mem_valid_iff {𝒞 : CircuitClass C n} {f : BooleanFunction n} {φ : C} :
    φ ∈ 𝒞.valid f ↔ φ ∈ 𝒞.mem ∧ OneSidedSub (𝒞.eval φ) f :=
  Iff.rfl

/-- One-sided correlation per size of a single circuit `φ` under `μ` (with `0 / 0 = 0`). -/
noncomputable def corrPerSize (𝒞 : CircuitClass C n) {f : BooleanFunction n}
    (μ : DistOn (ones f)) (φ : C) : ℝ :=
  μ.probEvent (𝒞.eval φ) / (𝒞.size φ : ℝ)

/-- Expansion of `corrPerSize` as probability divided by circuit size. -/
theorem corrPerSize_eq (𝒞 : CircuitClass C n) {f : BooleanFunction n}
    (μ : DistOn (ones f)) (φ : C) :
    𝒞.corrPerSize μ φ = μ.probEvent (𝒞.eval φ) / (𝒞.size φ : ℝ) := by
  simp [corrPerSize]

/-- Correlation per size is nonnegative. -/
theorem corrPerSize_nonneg (𝒞 : CircuitClass C n) {f : BooleanFunction n}
    (μ : DistOn (ones f)) (φ : C) : 0 ≤ 𝒞.corrPerSize μ φ :=
  div_nonneg (μ.probEvent_nonneg _) (Nat.cast_nonneg _)

/-- Maximum one-sided correlation per size `D_μ^𝒞(f)` with respect to `μ`. -/
noncomputable def corrAtDist (𝒞 : CircuitClass C n) (f : BooleanFunction n)
    (μ : DistOn (ones f)) : ℝ :=
  sSup {r : ℝ | ∃ φ ∈ 𝒞.valid f, 𝒞.corrPerSize μ φ = r}

/-- Minimum over distributions `μ` on `f⁻¹(1)` of `D_μ^𝒞(f)`, written `D^𝒞(f)`. -/
noncomputable def maxOneSidedCorr (𝒞 : CircuitClass C n) (f : BooleanFunction n) : ℝ :=
  sInf {r : ℝ | ∃ μ : DistOn (ones f), 𝒞.corrAtDist f μ = r}

/-- Minimum size of an `OR ∘ 𝒞` formula computing `f`, where size sums `𝒞.size φ` over children. -/
noncomputable def minOrSize (𝒞 : CircuitClass C n) (f : BooleanFunction n) : ℕ :=
  sInf {s : ℕ | ∃ F : List C, (∀ φ ∈ F, φ ∈ 𝒞.mem) ∧
    (∀ x, (F.any fun φ ↦ 𝒞.eval φ x) = f x) ∧ (F.map 𝒞.size).sum = s}

/-- A class `𝒞` is *admissible* for `f` if `f⁻¹(1)` is nonempty, every `φ ∈ 𝒞.valid f` accepting
some point has positive size, and `f` is computable as an `OR` of members of `𝒞`. -/
structure Admissible (𝒞 : CircuitClass C n) (f : BooleanFunction n) : Prop where
  /-- `f⁻¹(1)` is nonempty. -/
  ones_nonempty : (ones f).Nonempty
  /-- Every one-sided approximator accepting at least one input has positive size. -/
  pos_size_of_accepts : ∀ φ ∈ 𝒞.valid f, (∃ x, 𝒞.eval φ x = true) → 0 < 𝒞.size φ
  /-- `f` is computable by some finite disjunction of circuits in `𝒞`. -/
  computable : ∃ F : List C, (∀ φ ∈ F, φ ∈ 𝒞.mem) ∧ ∀ x, (F.any fun φ ↦ 𝒞.eval φ x) = f x

/-- `minOrSize 𝒞 f` is bounded above by the size of any `OR ∘ 𝒞` formula computing `f`. -/
theorem minOrSize_le {𝒞 : CircuitClass C n} {f : BooleanFunction n} {F : List C}
    (hmem : ∀ φ ∈ F, φ ∈ 𝒞.mem) (hev : ∀ x, (F.any fun φ ↦ 𝒞.eval φ x) = f x) :
    𝒞.minOrSize f ≤ (F.map 𝒞.size).sum :=
  Nat.sInf_le ⟨F, hmem, hev, rfl⟩

namespace Admissible

/-- If `𝒞` is admissible for `f`, then `minOrSize 𝒞 f` is attained by a valid `OR ∘ 𝒞` formula. -/
theorem exists_orFormula_of_minOrSize {𝒞 : CircuitClass C n} {f : BooleanFunction n}
    (hadm : 𝒞.Admissible f) :
    ∃ F : List C, (∀ φ ∈ F, φ ∈ 𝒞.mem) ∧
      (∀ x, (F.any fun φ ↦ 𝒞.eval φ x) = f x) ∧ (F.map 𝒞.size).sum = 𝒞.minOrSize f := by
  obtain ⟨F₀, hmem₀, hev₀⟩ := hadm.computable
  exact Nat.sInf_mem
    (s := {s | ∃ F : List C, (∀ φ ∈ F, φ ∈ 𝒞.mem) ∧
      (∀ x, (F.any fun φ ↦ 𝒞.eval φ x) = f x) ∧ (F.map 𝒞.size).sum = s})
    ⟨(F₀.map 𝒞.size).sum, F₀, hmem₀, hev₀, rfl⟩

/-- Under admissibility, `minOrSize 𝒞 f` is strictly positive. -/
theorem minOrSize_pos {𝒞 : CircuitClass C n} {f : BooleanFunction n}
    (hadm : 𝒞.Admissible f) : 0 < 𝒞.minOrSize f := by
  obtain ⟨F, hmem, hev, hsz⟩ := exists_orFormula_of_minOrSize hadm
  obtain ⟨x, hx⟩ := hadm.ones_nonempty
  have hfx : f x = true := mem_ones.mp hx
  obtain ⟨φ, hφF, hφx⟩ := List.any_eq_true.mp ((hev x).trans hfx)
  have hvalid : φ ∈ 𝒞.valid f := by
    refine ⟨hmem φ hφF, fun y hy ↦ ?_⟩
    rw [← hev y]
    exact List.any_eq_true.mpr ⟨φ, hφF, hy⟩
  have hpos : 0 < 𝒞.size φ := hadm.pos_size_of_accepts φ hvalid ⟨x, hφx⟩
  have hle : 𝒞.size φ ≤ (F.map 𝒞.size).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨φ, hφF, rfl⟩)
  omega

/-- Every `φ ∈ 𝒞.valid f` has `corrPerSize μ φ ≤ 1` when `𝒞` is admissible for `f`. -/
theorem corrPerSize_le_one {𝒞 : CircuitClass C n} {f : BooleanFunction n}
    (hadm : 𝒞.Admissible f) (μ : DistOn (ones f)) {φ : C} (hφ : φ ∈ 𝒞.valid f) :
    𝒞.corrPerSize μ φ ≤ 1 := by
  rw [corrPerSize]
  by_cases hacc : ∃ x, 𝒞.eval φ x = true
  · have hpos : (1 : ℝ) ≤ (𝒞.size φ : ℝ) := by
      exact_mod_cast hadm.pos_size_of_accepts φ hφ hacc
    exact (div_le_one (by linarith)).mpr ((μ.probEvent_le_one _).trans hpos)
  · push Not at hacc
    have hzero : μ.probEvent (𝒞.eval φ) = 0 := by
      rw [μ.probEvent_congr (q := fun _ ↦ false) (fun x _ ↦ Bool.eq_false_iff.mpr (hacc x)),
        DistOn.probEvent_const_false]
    rw [hzero, zero_div]
    exact zero_le_one

/-- Under admissibility, the set of correlations `{r | ∃ φ ∈ 𝒞.valid f, corrPerSize μ φ = r}` is
nonempty and bounded above by `1`. -/
theorem bddAbove_corrSet {𝒞 : CircuitClass C n} {f : BooleanFunction n}
    (hadm : 𝒞.Admissible f) (μ : DistOn (ones f)) :
    BddAbove {r : ℝ | ∃ φ ∈ 𝒞.valid f, 𝒞.corrPerSize μ φ = r} :=
  ⟨1, by rintro r ⟨φ, hφ, rfl⟩; exact corrPerSize_le_one hadm μ hφ⟩

/-- Under admissibility, `𝒞.valid f` is nonempty. -/
theorem valid_nonempty {𝒞 : CircuitClass C n} {f : BooleanFunction n}
    (hadm : 𝒞.Admissible f) : (𝒞.valid f).Nonempty := by
  obtain ⟨F, hmem, hev⟩ := hadm.computable
  obtain ⟨x, hx⟩ := hadm.ones_nonempty
  obtain ⟨φ, hφF, _⟩ := List.any_eq_true.mp ((hev x).trans (mem_ones.mp hx))
  exact ⟨φ, hmem φ hφF, fun y hy ↦ (hev y) ▸ List.any_eq_true.mpr ⟨φ, hφF, hy⟩⟩

/-- For every `φ ∈ 𝒞.valid f`, `corrPerSize μ φ ≤ corrAtDist 𝒞 f μ`. -/
theorem corrPerSize_le_corrAtDist {𝒞 : CircuitClass C n} {f : BooleanFunction n}
    (hadm : 𝒞.Admissible f) (μ : DistOn (ones f)) {φ : C} (hφ : φ ∈ 𝒞.valid f) :
    𝒞.corrPerSize μ φ ≤ 𝒞.corrAtDist f μ :=
  le_csSup (bddAbove_corrSet hadm μ) ⟨φ, hφ, rfl⟩

/-- `corrAtDist 𝒞 f μ ≤ b` if every `φ ∈ 𝒞.valid f` satisfies `corrPerSize μ φ ≤ b`. -/
theorem corrAtDist_le {𝒞 : CircuitClass C n} {f : BooleanFunction n}
    (hadm : 𝒞.Admissible f) (μ : DistOn (ones f)) {b : ℝ}
    (hb : ∀ φ ∈ 𝒞.valid f, 𝒞.corrPerSize μ φ ≤ b) :
    𝒞.corrAtDist f μ ≤ b := by
  obtain ⟨φ₀, hφ₀⟩ := valid_nonempty hadm
  exact csSup_le ⟨_, φ₀, hφ₀, rfl⟩ (by rintro r ⟨φ, hφ, rfl⟩; exact hb φ hφ)

/-- Under admissibility, `corrAtDist 𝒞 f μ` is attained by some `φ ∈ 𝒞.valid f`. -/
theorem exists_valid_corrPerSize_eq_corrAtDist {𝒞 : CircuitClass C n} {f : BooleanFunction n}
    (hadm : 𝒞.Admissible f) (μ : DistOn (ones f)) :
    ∃ φ ∈ 𝒞.valid f, 𝒞.corrPerSize μ φ = 𝒞.corrAtDist f μ := by
  classical
  -- Group `𝒞.valid f` by truth table `g : BooleanFunction n`, taking minimal size per truth table.
  let T : Finset (BooleanFunction n) :=
    univ.filter fun g ↦ ∃ φ ∈ 𝒞.valid f, 𝒞.eval φ = g
  have hTne : T.Nonempty := by
    obtain ⟨φ₀, hφ₀⟩ := valid_nonempty hadm
    exact ⟨𝒞.eval φ₀, mem_filter.mpr ⟨mem_univ _, φ₀, hφ₀, rfl⟩⟩
  let minSz (g : BooleanFunction n) : ℕ :=
    sInf {s : ℕ | ∃ φ ∈ 𝒞.valid f, 𝒞.eval φ = g ∧ 𝒞.size φ = s}
  have hexMin : ∀ g ∈ T, ∃ φ ∈ 𝒞.valid f, 𝒞.eval φ = g ∧ 𝒞.size φ = minSz g := by
    intro g hg
    obtain ⟨φ₀, hφ₀, hev₀⟩ := (mem_filter.mp hg).2
    exact Nat.sInf_mem
      (s := {s | ∃ φ ∈ 𝒞.valid f, 𝒞.eval φ = g ∧ 𝒞.size φ = s})
      ⟨𝒞.size φ₀, φ₀, hφ₀, hev₀, rfl⟩
  let val (g : BooleanFunction n) : ℝ := μ.probEvent g / (minSz g : ℝ)
  obtain ⟨gStar, hgStar, hmax⟩ := T.exists_max_image val hTne
  obtain ⟨φStar, hφStar, hφStarEv, hφStarSz⟩ := hexMin gStar hgStar
  refine ⟨φStar, hφStar, le_antisymm (corrPerSize_le_corrAtDist hadm μ hφStar)
    (corrAtDist_le hadm μ ?_)⟩
  intro φ hφ
  have hmem : 𝒞.eval φ ∈ T := mem_filter.mpr ⟨mem_univ _, φ, hφ, rfl⟩
  have hszLe : minSz (𝒞.eval φ) ≤ 𝒞.size φ := Nat.sInf_le ⟨φ, hφ, rfl, rfl⟩
  have hstep : 𝒞.corrPerSize μ φ ≤ val (𝒞.eval φ) := by
    rw [corrPerSize]
    by_cases hacc : ∃ x, 𝒞.eval φ x = true
    · obtain ⟨φ', hφ', hev', hsz'⟩ := hexMin (𝒞.eval φ) hmem
      have hpos : (0 : ℝ) < (minSz (𝒞.eval φ) : ℝ) := by
        rw [← hsz']
        exact_mod_cast hadm.pos_size_of_accepts φ' hφ' (hev'.symm ▸ hacc)
      exact div_le_div_of_nonneg_left (μ.probEvent_nonneg _) hpos (by exact_mod_cast hszLe)
    · push Not at hacc
      have hzero : μ.probEvent (𝒞.eval φ) = 0 := by
        rw [μ.probEvent_congr (q := fun _ ↦ false) (fun x _ ↦ Bool.eq_false_iff.mpr (hacc x)),
          DistOn.probEvent_const_false]
      simp [val, hzero]
  have hvalEq : val gStar = 𝒞.corrPerSize μ φStar := by
    rw [corrPerSize, hφStarEv, hφStarSz]
  exact hstep.trans ((hmax _ hmem).trans_eq hvalEq)

/-- `corrAtDist 𝒞 f μ` is nonnegative under admissibility. -/
theorem corrAtDist_nonneg {𝒞 : CircuitClass C n} {f : BooleanFunction n}
    (hadm : 𝒞.Admissible f) (μ : DistOn (ones f)) : 0 ≤ 𝒞.corrAtDist f μ := by
  obtain ⟨φ, hφ, hEq⟩ := exists_valid_corrPerSize_eq_corrAtDist hadm μ
  rw [← hEq]
  exact corrPerSize_nonneg 𝒞 μ φ

/-- `maxOneSidedCorr 𝒞 f ≤ corrAtDist 𝒞 f μ` for every distribution `μ` on `f⁻¹(1)`. -/
theorem maxOneSidedCorr_le_corrAtDist {𝒞 : CircuitClass C n} {f : BooleanFunction n}
    (hadm : 𝒞.Admissible f) (μ : DistOn (ones f)) :
    𝒞.maxOneSidedCorr f ≤ 𝒞.corrAtDist f μ :=
  csInf_le ⟨0, by rintro r ⟨ν, rfl⟩; exact corrAtDist_nonneg hadm ν⟩ ⟨μ, rfl⟩

/-- `b ≤ maxOneSidedCorr 𝒞 f` if every distribution `μ` satisfies `b ≤ corrAtDist 𝒞 f μ`. -/
theorem le_maxOneSidedCorr {𝒞 : CircuitClass C n} {f : BooleanFunction n}
    (hadm : 𝒞.Admissible f) {b : ℝ} (hb : ∀ μ : DistOn (ones f), b ≤ 𝒞.corrAtDist f μ) :
    b ≤ 𝒞.maxOneSidedCorr f := by
  classical
  exact le_csInf ⟨_, DistOn.uniform hadm.ones_nonempty, rfl⟩ (by rintro r ⟨μ, rfl⟩; exact hb μ)

end Admissible

end CircuitClass

/-! ### Standard circuit classes: CNF, monotone CNF, monotone 2-CNF, and `AC⁰[p]` -/

/-- The class of all CNF formulas on `n` variables, with size equal to clause count. -/
@[expose] def cnfClass (n : ℕ) : CircuitClass (CNF (Fin n)) n where
  mem := Set.univ
  eval φ x := φ.eval x
  size := List.length

/-- The class of monotone CNF formulas on `n` variables, with size equal to clause count. -/
@[expose] def monotoneCnfClass (n : ℕ) : CircuitClass (CNF (Fin n)) n where
  mem := {φ | IsMonotoneCNF φ}
  eval φ x := φ.eval x
  size := List.length

/-- The class of monotone CNF formulas with clause width at most `2` (bottom fan-in `2`). -/
@[expose] def monotoneTwoCnfClass (n : ℕ) : CircuitClass (CNF (Fin n)) n where
  mem := {φ | IsMonotoneCNF φ ∧ ∀ c ∈ φ, c.length ≤ 2}
  eval φ x := φ.eval x
  size := List.length

/-- The class of `AC⁰[p]` circuits of depth at most `d` on `n` variables. -/
@[expose] def ac0ModClass (p d n : ℕ) :
    CircuitClass (Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.extSignature n 1) n where
  mem := {C | C.depth ≤ d}
  eval C x := C.eval (Cslib.Circuits.Boolean.Unbounded.extInterpretation
    (Cslib.Circuits.Boolean.modGate p)) x 0
  size C := C.size

/-- Evaluation of `cnfClass n`. -/
theorem cnfClass_eval (n : ℕ) (φ : CNF (Fin n)) : (cnfClass n).eval φ = fun x ↦ φ.eval x := by
  simp [cnfClass]

/-- Size of `cnfClass n`. -/
theorem cnfClass_size (n : ℕ) (φ : CNF (Fin n)) : (cnfClass n).size φ = φ.length := by
  simp [cnfClass]

/-- Evaluation of `monotoneCnfClass n`. -/
theorem monotoneCnfClass_eval (n : ℕ) (φ : CNF (Fin n)) :
    (monotoneCnfClass n).eval φ = fun x ↦ φ.eval x := by simp [monotoneCnfClass]

/-- Size of `monotoneCnfClass n`. -/
theorem monotoneCnfClass_size (n : ℕ) (φ : CNF (Fin n)) :
    (monotoneCnfClass n).size φ = φ.length := by simp [monotoneCnfClass]

/-- Evaluation of `monotoneTwoCnfClass n`. -/
theorem monotoneTwoCnfClass_eval (n : ℕ) (φ : CNF (Fin n)) :
    (monotoneTwoCnfClass n).eval φ = fun x ↦ φ.eval x := by simp [monotoneTwoCnfClass]

/-- Size of `monotoneTwoCnfClass n`. -/
theorem monotoneTwoCnfClass_size (n : ℕ) (φ : CNF (Fin n)) :
    (monotoneTwoCnfClass n).size φ = φ.length := by simp [monotoneTwoCnfClass]

/-- Evaluation of `ac0ModClass p d n`. -/
theorem ac0ModClass_eval (p d n : ℕ)
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.extSignature n 1)
    (x : BitString n) :
    (ac0ModClass p d n).eval C x =
      C.eval (Cslib.Circuits.Boolean.Unbounded.extInterpretation
        (Cslib.Circuits.Boolean.modGate p)) x 0 := by simp [ac0ModClass]

/-- `cnfClass.minOrSize` coincides with `minDepthThreeSize`. -/
theorem minOrSize_cnfClass_eq {n : ℕ} (f : BooleanFunction n) :
    (cnfClass n).minOrSize f = minDepthThreeSize f := by
  rw [CircuitClass.minOrSize, minDepthThreeSize_eq_sInf]
  simp only [cnfClass, Set.mem_univ, DepthThreeFormula.eval_eq_any,
    DepthThreeFormula.size_eq_sum_map_length, implies_true, true_and]

/-- `monotoneCnfClass.minOrSize` coincides with `minMonotoneDepthThreeSize`. -/
theorem minOrSize_monotoneCnfClass_eq {n : ℕ} (f : BooleanFunction n) :
    (monotoneCnfClass n).minOrSize f = minMonotoneDepthThreeSize f := by
  rw [CircuitClass.minOrSize, minMonotoneDepthThreeSize_eq_sInf]
  simp only [monotoneCnfClass, Set.mem_ofPred_eq, DepthThreeFormula.eval_eq_any,
    DepthThreeFormula.size_eq_sum_map_length, DepthThreeFormula.isMonotone_iff]

/-- `cnfClass n` is admissible for any Boolean function `f` with `0 < minDepthThreeSize f`. -/
theorem admissible_cnfClass {n : ℕ} {f : BooleanFunction n} (hpos : 0 < minDepthThreeSize f) :
    (cnfClass n).Admissible f := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := (minDepthThreeSize_pos_iff f).mp hpos
  refine ⟨⟨x, mem_ones.mpr hx⟩, ?_, ?_⟩
  · intro φ hφ _
    by_contra hle
    have hnil : φ = [] := List.eq_nil_of_length_eq_zero (by simpa [cnfClass] using hle)
    have hfy : f y = true := hφ.2 y (by simp [cnfClass, hnil])
    exact Bool.noConfusion (hfy.symm.trans hy)
  · obtain ⟨F, hF⟩ := exists_depthThree_eval_eq f
    exact ⟨F, fun _ _ ↦ trivial, fun x ↦ (DepthThreeFormula.eval_eq_any F x).symm.trans (hF x)⟩

/-- `monotoneCnfClass n` is admissible for any monotone `f` with
`0 < minMonotoneDepthThreeSize f`. -/
theorem admissible_monotoneCnfClass {n : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    (hpos : 0 < minMonotoneDepthThreeSize f) : (monotoneCnfClass n).Admissible f := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := (minMonotoneDepthThreeSize_pos_iff hf).mp hpos
  refine ⟨⟨x, mem_ones.mpr hx⟩, ?_, ?_⟩
  · intro φ hφ _
    by_contra hle
    have hnil : φ = [] := List.eq_nil_of_length_eq_zero (by simpa [monotoneCnfClass] using hle)
    have hfy : f y = true := hφ.2 y (by simp [monotoneCnfClass, hnil])
    exact Bool.noConfusion (hfy.symm.trans hy)
  · obtain ⟨F, hmF, hF⟩ := exists_monotoneDepthThree_eval_eq hf
    exact ⟨F, DepthThreeFormula.isMonotone_iff.mp hmF,
      fun x ↦ (DepthThreeFormula.eval_eq_any F x).symm.trans (hF x)⟩

/-- One-sided correlation per size `D_μ(f)` for CNF formulas. -/
noncomputable abbrev cnfCorrAtDist {n : ℕ} (f : BooleanFunction n) (μ : DistOn (ones f)) : ℝ :=
  (cnfClass n).corrAtDist f μ

/-- Maximum one-sided correlation per size `D(f)` for CNF formulas. -/
noncomputable abbrev cnfCorr {n : ℕ} (f : BooleanFunction n) : ℝ :=
  (cnfClass n).maxOneSidedCorr f

/-- One-sided correlation per size `D_μ⁺(f)` for monotone CNF formulas. -/
noncomputable abbrev monotoneCnfCorrAtDist {n : ℕ} (f : BooleanFunction n)
    (μ : DistOn (ones f)) : ℝ :=
  (monotoneCnfClass n).corrAtDist f μ

/-- Maximum one-sided correlation per size `D⁺(f)` for monotone CNF formulas. -/
noncomputable abbrev monotoneCnfCorr {n : ℕ} (f : BooleanFunction n) : ℝ :=
  (monotoneCnfClass n).maxOneSidedCorr f

/-! ### Depth-three circuits with clause sharing -/

/-- Size of a depth-three `OR ∘ AND ∘ OR` circuit (allowing bottom clauses to be shared across
middle `AND` gates): the number of middle `AND` gates plus the number of distinct bottom clauses
(identified as sets of literals),
  matching `CslibFrontier.Logics.Propositional.Parity.DepthThree`. -/
def depthThreeCircuitSize {n : ℕ} (Fs : DepthThreeFormula n) : ℕ :=
  Fs.length + #(Fs.flatten.map List.toFinset).toFinset

/-- Explicit formula for `depthThreeCircuitSize`. -/
theorem depthThreeCircuitSize_eq {n : ℕ} (Fs : DepthThreeFormula n) :
    depthThreeCircuitSize Fs = Fs.length + #(Fs.flatten.map List.toFinset).toFinset := by
  simp [depthThreeCircuitSize]

/-- Minimum depth-three circuit size (with shared bottom clauses) for computing `f`. -/
noncomputable def minDepthThreeCircuitSize {n : ℕ} (f : BooleanFunction n) : ℕ :=
  sInf {s : ℕ | ∃ Fs : DepthThreeFormula n, (∀ x, Fs.eval x = f x) ∧
    depthThreeCircuitSize Fs = s}

/-- `minDepthThreeCircuitSize f` is bounded above by the circuit size of any depth-three formula
computing `f`. -/
theorem minDepthThreeCircuitSize_le {n : ℕ} {f : BooleanFunction n} {Fs : DepthThreeFormula n}
    (hev : ∀ x, Fs.eval x = f x) : minDepthThreeCircuitSize f ≤ depthThreeCircuitSize Fs :=
  Nat.sInf_le ⟨Fs, hev, rfl⟩

/-- Every Boolean function `f` is computed by a depth-three formula attaining
`minDepthThreeCircuitSize f`. -/
theorem exists_of_minDepthThreeCircuitSize {n : ℕ} (f : BooleanFunction n) :
    ∃ Fs : DepthThreeFormula n, (∀ x, Fs.eval x = f x) ∧
      depthThreeCircuitSize Fs = minDepthThreeCircuitSize f := by
  obtain ⟨Fs₀, hFs₀⟩ := exists_depthThree_eval_eq f
  exact Nat.sInf_mem (s := {s : ℕ | ∃ Fs : DepthThreeFormula n, (∀ x, Fs.eval x = f x) ∧
    depthThreeCircuitSize Fs = s}) ⟨depthThreeCircuitSize Fs₀, Fs₀, hFs₀, rfl⟩

/-- Minimum size of a depth-three monotone circuit with bottom fan-in at most `2` computing `f`. -/
noncomputable def minMonotoneBottomTwoCircuitSize {n : ℕ} (f : BooleanFunction n) : ℕ :=
  sInf {s : ℕ | ∃ Fs : DepthThreeFormula n,
    (∀ φ ∈ Fs, IsMonotoneCNF φ ∧ ∀ c ∈ φ, c.length ≤ 2) ∧
    (∀ x, Fs.eval x = f x) ∧ depthThreeCircuitSize Fs = s}

/-- `minMonotoneBottomTwoCircuitSize f` is bounded above by the circuit size of any monotone
bottom-fan-in-2 depth-three formula computing `f`. -/
theorem minMonotoneBottomTwoCircuitSize_le {n : ℕ} {f : BooleanFunction n}
    {Fs : DepthThreeFormula n} (hmem : ∀ φ ∈ Fs, IsMonotoneCNF φ ∧ ∀ c ∈ φ, c.length ≤ 2)
    (hev : ∀ x, Fs.eval x = f x) :
    minMonotoneBottomTwoCircuitSize f ≤ depthThreeCircuitSize Fs :=
  Nat.sInf_le ⟨Fs, hmem, hev, rfl⟩

/-- Existence of a monotone bottom-fan-in-2 depth-three formula attaining
`minMonotoneBottomTwoCircuitSize f` whenever some such formula computes `f`. -/
theorem exists_of_minMonotoneBottomTwoCircuitSize {n : ℕ} {f : BooleanFunction n}
    (hex : ∃ Fs : DepthThreeFormula n, (∀ φ ∈ Fs, IsMonotoneCNF φ ∧ ∀ c ∈ φ, c.length ≤ 2) ∧
      ∀ x, Fs.eval x = f x) :
    ∃ Fs : DepthThreeFormula n, (∀ φ ∈ Fs, IsMonotoneCNF φ ∧ ∀ c ∈ φ, c.length ≤ 2) ∧
      (∀ x, Fs.eval x = f x) ∧ depthThreeCircuitSize Fs = minMonotoneBottomTwoCircuitSize f := by
  obtain ⟨Fs₀, hm₀, hev₀⟩ := hex
  exact Nat.sInf_mem (s := {s : ℕ | ∃ Fs : DepthThreeFormula n,
    (∀ φ ∈ Fs, IsMonotoneCNF φ ∧ ∀ c ∈ φ, c.length ≤ 2) ∧
    (∀ x, Fs.eval x = f x) ∧ depthThreeCircuitSize Fs = s})
    ⟨depthThreeCircuitSize Fs₀, Fs₀, hm₀, hev₀, rfl⟩

/-! ### Hypergraph hitting sets (Section 3) -/

/-- A subset `S ⊆ Fin n` is a *hitting set* of a hypergraph `ℋ` if it intersects every edge of
`ℋ`. -/
def IsHittingSet {n : ℕ} (ℋ : Finset (Finset (Fin n))) (S : Finset (Fin n)) : Prop :=
  ∀ e ∈ ℋ, (e ∩ S).Nonempty

/-- Edge-intersection characterization of `IsHittingSet`. -/
theorem isHittingSet_iff {n : ℕ} {ℋ : Finset (Finset (Fin n))} {S : Finset (Fin n)} :
    IsHittingSet ℋ S ↔ ∀ e ∈ ℋ, (e ∩ S).Nonempty :=
  Iff.rfl

/-- Decidability of `IsHittingSet`. -/
instance instDecidableIsHittingSet {n : ℕ} (ℋ : Finset (Finset (Fin n))) (S : Finset (Fin n)) :
    Decidable (IsHittingSet ℋ S) :=
  inferInstanceAs (Decidable (∀ e ∈ ℋ, (e ∩ S).Nonempty))

/-- Minimum cardinality `τ(ℋ)` of a hitting set of `ℋ` (returns `0` if `ℋ` has no hitting set). -/
noncomputable def minHittingSetSize {n : ℕ} (ℋ : Finset (Finset (Fin n))) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset (Fin n), IsHittingSet ℋ S ∧ S.card = k}

/-- `minHittingSetSize ℋ` is at most the cardinality of any hitting set of `ℋ`. -/
theorem minHittingSetSize_le {n : ℕ} {ℋ : Finset (Finset (Fin n))} {S : Finset (Fin n)}
    (hS : IsHittingSet ℋ S) : minHittingSetSize ℋ ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

/-- Lower bound on `minHittingSetSize ℋ` from a uniform lower bound on all hitting sets. -/
theorem le_minHittingSetSize {n : ℕ} {ℋ : Finset (Finset (Fin n))} {τ : ℕ}
    (hex : ∃ S : Finset (Fin n), IsHittingSet ℋ S)
    (hle : ∀ S : Finset (Fin n), IsHittingSet ℋ S → τ ≤ S.card) :
    τ ≤ minHittingSetSize ℋ := by
  obtain ⟨S₀, hS₀⟩ := hex
  refine le_csInf ⟨S₀.card, S₀, hS₀, rfl⟩ ?_
  rintro k ⟨S, hS, rfl⟩
  exact hle S hS

/-- Number `t(ℋ)` of minimum hitting sets of `ℋ`. -/
noncomputable def numMinHittingSets {n : ℕ} (ℋ : Finset (Finset (Fin n))) : ℕ :=
  #{S : Finset (Fin n) | IsHittingSet ℋ S ∧ S.card = minHittingSetSize ℋ}

/-- Explicit cardinality formula for `numMinHittingSets`. -/
theorem numMinHittingSets_eq {n : ℕ} (ℋ : Finset (Finset (Fin n))) :
    numMinHittingSets ℋ = #{S : Finset (Fin n) | IsHittingSet ℋ S ∧
      S.card = minHittingSetSize ℋ} := by
  simp [numMinHittingSets]

/-- The extremal hypergraph quantity `T(n, τ) := max_{ℋ : τ(ℋ) = τ} t(ℋ) / |ℋ|` over nonempty
hypergraphs on `n` vertices that admit a hitting set of minimum size `τ`. -/
noncomputable def hypergraphT (n τ : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ ℋ : Finset (Finset (Fin n)), (∃ S, IsHittingSet ℋ S) ∧
    minHittingSetSize ℋ = τ ∧ 0 < ℋ.card ∧
    (numMinHittingSets ℋ : ℝ) / (ℋ.card : ℝ) = r}

/-- Explicit supremum characterization of `hypergraphT`. -/
theorem hypergraphT_eq_sSup (n τ : ℕ) :
    hypergraphT n τ =
      sSup {r : ℝ | ∃ ℋ : Finset (Finset (Fin n)), (∃ S, IsHittingSet ℋ S) ∧
        minHittingSetSize ℋ = τ ∧ 0 < ℋ.card ∧
        (numMinHittingSets ℋ : ℝ) / (ℋ.card : ℝ) = r} := by
  simp [hypergraphT]

end Papers.arxiv_1705_03588
