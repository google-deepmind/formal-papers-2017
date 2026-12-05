module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Bin Xiao, Nguyen Van Tuyen, Jen-Chih Yao,
   Ching-Feng Wen, "Locally Lipschitz vector optimization problems: second-order constraint
   qualifications, regularity condition and KKT necessary optimality conditions",
   arXiv:1710.03989 (v4), https://arxiv.org/abs/1710.03989v4. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1710_03989.Preliminaries

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-Order Constraint Qualifications and Regularity Conditions

This module formalizes second-order and first-order constraint qualifications and Abadie-type
regularity conditions for inequality-constrained locally Lipschitz vector optimization on a real
normed space `X` under standard Lean axioms:

- **Lexicographic order on products**: non-strict and strict lexicographic orders `lexLe` and
  `lexLt` on `α × β`, together with characterizations against `(0, 0)`.
- **Active index sets, sublevel sets, and critical directions**: `activeSet`, `levelSet`,
  `activeDirSet`, `objZeroDirSet`, `IsCriticalDirection`, and `criticalDirections`.
- **Second-order pairs and linearized approximation sets**: `secondOrderObjPair`,
  `secondOrderConPair`, `secondOrderLinearizedLevelSet`, `firstOrderLinearizedLevelSet`,
  `secondOrderLinearizedCone`, `secondOrderStrictLinearizedCone`, `zangwillCone`, and
  `zangwillLinearizedSet`.
- **Second- and first-order constraint qualifications and regularity conditions**: `HasZSCQ`,
  `HasASCQ`, `HasMFSCQ`, `HasWASRC`, and their zero-direction specializations `HasZCQ`, `HasACQ`,
  `HasMFCQ`, and `HasWARC`.
- **Implication hierarchy and sharp finiteness characterization**: the implication chains
  `HasZSCQ → HasASCQ → HasWASRC` and `HasMFSCQ → HasASCQ → HasWASRC` (together with their
  first-order specializations), the sharp equivalence `HasMFCQ.hasMFSCQ_iff_forall_ne_top`
  characterizing when `HasMFCQ` implies `HasMFSCQ` along a critical direction via finiteness
  `clarkeSecondDirDeriv (fun x ↦ g x j) xBar u ≠ ⊤` on `activeDirSet g xBar u`, and an explicit
  counterexample on `EuclideanSpace ℝ (Fin 2)` satisfying all standing assumptions where unguarded
  implication fails.

## Main declarations

- `Papers.arxiv_1710_03989.lexLe`, `Papers.arxiv_1710_03989.lexLt`,
  `Papers.arxiv_1710_03989.activeSet`, `Papers.arxiv_1710_03989.levelSet`,
  `Papers.arxiv_1710_03989.activeDirSet`, `Papers.arxiv_1710_03989.objZeroDirSet`,
  `Papers.arxiv_1710_03989.IsCriticalDirection`, `Papers.arxiv_1710_03989.criticalDirections`.
- `Papers.arxiv_1710_03989.secondOrderObjPair`, `Papers.arxiv_1710_03989.secondOrderConPair`,
  `Papers.arxiv_1710_03989.secondOrderLinearizedLevelSet`,
  `Papers.arxiv_1710_03989.firstOrderLinearizedLevelSet`,
  `Papers.arxiv_1710_03989.secondOrderLinearizedCone`,
  `Papers.arxiv_1710_03989.secondOrderStrictLinearizedCone`,
  `Papers.arxiv_1710_03989.zangwillCone`, `Papers.arxiv_1710_03989.zangwillLinearizedSet`.
- `Papers.arxiv_1710_03989.HasZSCQ`, `Papers.arxiv_1710_03989.HasASCQ`,
  `Papers.arxiv_1710_03989.HasMFSCQ`, `Papers.arxiv_1710_03989.HasWASRC`,
  `Papers.arxiv_1710_03989.HasZCQ`, `Papers.arxiv_1710_03989.HasACQ`,
  `Papers.arxiv_1710_03989.HasMFCQ`, `Papers.arxiv_1710_03989.HasWARC`.
- `Papers.arxiv_1710_03989.HasZSCQ.hasASCQ`, `Papers.arxiv_1710_03989.HasASCQ.hasWASRC`,
  `Papers.arxiv_1710_03989.HasMFSCQ.hasASCQ`,
  `Papers.arxiv_1710_03989.HasMFCQ.hasMFSCQ_of_ne_top`,
  `Papers.arxiv_1710_03989.HasMFCQ.hasMFSCQ_iff_forall_ne_top`.
- `Papers.arxiv_1710_03989.prop31CounterexampleObj`,
  `Papers.arxiv_1710_03989.prop31CounterexampleCon`,
  `Papers.arxiv_1710_03989.isGeoffrionProperlyEfficient_prop31Counterexample`,
  `Papers.arxiv_1710_03989.hasMFCQ_prop31Counterexample`,
  `Papers.arxiv_1710_03989.mem_criticalDirections_prop31Counterexample`,
  `Papers.arxiv_1710_03989.clarkeSecondDirDeriv_prop31Counterexample_eq_top`,
  `Papers.arxiv_1710_03989.secondOrderTangentSet_prop31Counterexample_eq_empty`,
  `Papers.arxiv_1710_03989.not_hasMFSCQ_prop31Counterexample`.

## Source correspondence

Anchored to `POST-D-18-00159-R1.tex` (`arXiv:1710.03989v4`,
lines 264–496):

- Active sets, lexicographic order, and critical directions (lines 274–300): `lexLe`, `lexLt`,
  `activeSet`, `levelSet`, `activeDirSet`, `objZeroDirSet`, `IsCriticalDirection`,
  `criticalDirections`.
- Second-order approximation sets (lines 301–328): `secondOrderObjPair`, `secondOrderConPair`,
  `secondOrderLinearizedLevelSet`, `firstOrderLinearizedLevelSet`, `secondOrderLinearizedCone`,
  `secondOrderStrictLinearizedCone`, `secondOrderStrictLinearizedCone_eq_of_mem_criticalDirections`,
  `zangwillCone`, `zangwillLinearizedSet`.
- Definition 3.1 (`\label{def-SOCQ}`, lines 329–349) and Definition 3.2 (`\label{def3.2}`, lines
  353–355):
  `HasZSCQ`, `HasASCQ`, `HasMFSCQ`, `HasWASRC`, `HasZCQ`, `HasACQ`, `HasMFCQ`, `HasWARC`.
- Proposition 3.1 (`\label{relations-CQ}`, lines 359–472) and Figure 1 (`\label{Fig1}`,
  lines 474–483): `HasZSCQ.hasASCQ`, `HasASCQ.hasWASRC`, `HasZSCQ.hasWASRC`, `HasZCQ.hasACQ`,
  `HasACQ.hasWARC`, `HasZCQ.hasWARC`, `HasMFSCQ.hasASCQ`, `HasMFSCQ.hasWASRC`, `HasMFCQ.hasACQ`,
  `HasMFCQ.hasWARC`, `HasMFCQ.hasMFSCQ_of_ne_top`, and `HasMFCQ.hasMFSCQ_iff_forall_ne_top`.

## Formalization notes

- **Statement discrepancy on Proposition 3.1(iii)** (`arXiv:1710.03989v4`,
  lines 368–370 and 463–471): Proposition 3.1(iii) states without an upper-finiteness hypothesis on
  `g_j^{\circ\circ}(\bar x, u)` that `L_0^2(Q_0; \bar x, 0) \neq \emptyset` (`MFCQ`) implies
  `L_0^2(Q_0; \bar x, u) \neq \emptyset` (`MFSCQ`) for every critical direction
  `u \in \mathcal{C}(\bar x)`. In the proof (lines 467–470), choosing `t > 0` large enough so that
  `t g_j^\circ(\bar x, v^0) + g_j^{\circ\circ}(\bar x, u) < 0` for `j \in J(\bar x; u)` implicitly
  treats `g_j^{\circ\circ}(\bar x, u)` as `< +\infty`; however, for a constraint that is locally
  Lipschitz (and even `C^1` with strict Fréchet derivative at `\bar x`), the Páles–Zeidan
  second-order upper generalized directional derivative `g_j^{\circ\circ}(\bar x, u)` can equal
  `+\infty`, in which case `g_j^\circ(\bar x, v) + g_j^{\circ\circ}(\bar x, u) = +\infty` for all
  `v \in X` and `L_0^2(Q_0; \bar x, u) = \emptyset`. Section `Prop31Counterexample` below gives an
  explicit `C^1` two-objective problem on `EuclideanSpace ℝ (Fin 2)` (`prop31CounterexampleObj`,
  `prop31CounterexampleCon`) where `0` is globally Geoffrion properly efficient, all objective and
  constraint functions are strictly Fréchet differentiable (hence locally Lipschitz) at `0`, `MFCQ`
  holds at `0`, and `u = (1, 0)` is a critical direction, yet `g_1^{\circ\circ}(0, u) = \top` and
  `MFSCQ` fails (`not_hasMFSCQ_prop31Counterexample`, with `T^2(Q_0; 0, u) = \emptyset`). The sharp
  repaired statement (`HasMFCQ.hasMFSCQ_of_ne_top` and `HasMFCQ.hasMFSCQ_iff_forall_ne_top`) adds
  the necessary and sufficient condition
  `∀ j ∈ activeDirSet g xBar u, clarkeSecondDirDeriv (fun x ↦ g x j) xBar u ≠ ⊤`.
-/

@[expose] public section

namespace Papers.arxiv_1710_03989

open Filter Set
open scoped Topology

/-! ### Lexicographic order on pairs -/

section LexOrder

/-- Non-strict lexicographic order `a ≤_lex b` on `α × β`: `a.1 < b.1`, or `a.1 = b.1 ∧ a.2 ≤ b.2`.
-/
def lexLe {α β : Type*} [LT α] [LE β] (a b : α × β) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

/-- Definitional equality for `lexLe`. -/
theorem lexLe_def {α β : Type*} [LT α] [LE β] (a b : α × β) :
    lexLe a b = (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) := rfl

/-- Logical characterization of `lexLe`. -/
@[simp, grind =]
theorem lexLe_iff {α β : Type*} [LT α] [LE β] {a b : α × β} :
    lexLe a b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2) := Iff.rfl

/-- Strict lexicographic order `a <_lex b` on `α × β`: `a.1 < b.1`, or `a.1 = b.1 ∧ a.2 < b.2`. -/
def lexLt {α β : Type*} [LT α] [LT β] (a b : α × β) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- Definitional equality for `lexLt`. -/
theorem lexLt_def {α β : Type*} [LT α] [LT β] (a b : α × β) :
    lexLt a b = (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) := rfl

/-- Logical characterization of `lexLt`. -/
@[simp, grind =]
theorem lexLt_iff {α β : Type*} [LT α] [LT β] {a b : α × β} :
    lexLt a b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) := Iff.rfl

/-- Strict lexicographic inequality implies non-strict lexicographic inequality. -/
theorem lexLe_of_lexLt {α β : Type*} [LT α] [Preorder β] {a b : α × β} (h : lexLt a b) :
    lexLe a b :=
  h.elim Or.inl fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, h2.le⟩

/-- Characterization of `lexLe a (0, 0)` when the first coordinate carries a linear order. -/
theorem lexLe_zero_iff {α β : Type*} [LinearOrder α] [Zero α] [LE β] [Zero β] {a : α × β} :
    lexLe a (0, 0) ↔ a.1 ≤ 0 ∧ (a.1 = 0 → a.2 ≤ 0) := by
  rw [lexLe_iff]
  refine ⟨?_, fun ⟨hle, himp⟩ ↦ (lt_or_eq_of_le hle).elim Or.inl fun h ↦ Or.inr ⟨h, himp h⟩⟩
  rintro (hlt | ⟨heq, hle⟩)
  · exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩
  · exact ⟨heq.le, fun _ ↦ hle⟩

/-- Characterization of `lexLt a (0, 0)` when the first coordinate carries a linear order. -/
theorem lexLt_zero_iff {α β : Type*} [LinearOrder α] [Zero α] [LT β] [Zero β] {a : α × β} :
    lexLt a (0, 0) ↔ a.1 ≤ 0 ∧ (a.1 = 0 → a.2 < 0) := by
  rw [lexLt_iff]
  refine ⟨?_, fun ⟨hle, himp⟩ ↦ (lt_or_eq_of_le hle).elim Or.inl fun h ↦ Or.inr ⟨h, himp h⟩⟩
  rintro (hlt | ⟨heq, hlt2⟩)
  · exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩
  · exact ⟨heq.le, fun _ ↦ hlt2⟩

end LexOrder

/-! ### Active index sets, sublevel set, and critical directions -/

section ActiveSetsAndCriticalDirections

/-- The active constraint index set `J(xBar) = {j : J | g xBar j = 0}` at `xBar : X`. -/
def activeSet {X J : Type*} (g : X → J → ℝ) (xBar : X) : Set J := {j : J | g xBar j = 0}

/-- Definitional equality for `activeSet`. -/
theorem activeSet_def {X J : Type*} (g : X → J → ℝ) (xBar : X) :
    activeSet g xBar = {j : J | g xBar j = 0} := rfl

/-- Membership characterization for `activeSet`. -/
@[simp, grind =]
theorem mem_activeSet_iff {X J : Type*} {g : X → J → ℝ} {xBar : X} {j : J} :
    j ∈ activeSet g xBar ↔ g xBar j = 0 := Iff.rfl

/-- At `xBar ∈ feasibleSet g`, every inactive constraint satisfies `g xBar j < 0`. -/
theorem lt_zero_of_notMem_activeSet {X J : Type*} {g : X → J → ℝ} {xBar : X} {j : J}
    (hxBar : xBar ∈ feasibleSet g) (hj : j ∉ activeSet g xBar) : g xBar j < 0 :=
  lt_of_le_of_ne (mem_feasibleSet_iff.mp hxBar j) (by simpa only [mem_activeSet_iff] using hj)

/-- The feasible objective sublevel set `Q = feasibleSet g ∩ {x : X | ∀ i : I, f x i ≤ f xBar i}`.
-/
def levelSet {X I J : Type*} (f : X → I → ℝ) (g : X → J → ℝ) (xBar : X) : Set X :=
  feasibleSet g ∩ {x : X | ∀ i : I, f x i ≤ f xBar i}

/-- Definitional equality for `levelSet`. -/
theorem levelSet_def {X I J : Type*} (f : X → I → ℝ) (g : X → J → ℝ) (xBar : X) :
    levelSet f g xBar = feasibleSet g ∩ {x : X | ∀ i : I, f x i ≤ f xBar i} := rfl

/-- Membership characterization for `levelSet`. -/
@[simp, grind =]
theorem mem_levelSet_iff {X I J : Type*} {f : X → I → ℝ} {g : X → J → ℝ} {xBar x : X} :
    x ∈ levelSet f g xBar ↔ x ∈ feasibleSet g ∧ ∀ i : I, f x i ≤ f xBar i := Iff.rfl

/-- Every point of `levelSet f g xBar` is feasible. -/
theorem levelSet_subset_feasibleSet {X I J : Type*} (f : X → I → ℝ) (g : X → J → ℝ) (xBar : X) :
    levelSet f g xBar ⊆ feasibleSet g := Set.inter_subset_left

/-- Any feasible reference point `xBar ∈ feasibleSet g` belongs to `levelSet f g xBar`. -/
theorem mem_levelSet_self {X I J : Type*} {f : X → I → ℝ} {g : X → J → ℝ} {xBar : X}
    (hxBar : xBar ∈ feasibleSet g) : xBar ∈ levelSet f g xBar := ⟨hxBar, fun _ ↦ le_rfl⟩

variable {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The directional active constraint index set
`J(xBar; u) = {j ∈ activeSet g xBar | g_j°(xBar, u) = 0}`. -/
def activeDirSet (g : X → J → ℝ) (xBar u : X) : Set J :=
  {j ∈ activeSet g xBar | VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u = 0}

/-- Definitional equality for `activeDirSet`. -/
theorem activeDirSet_def (g : X → J → ℝ) (xBar u : X) :
    activeDirSet g xBar u =
      {j ∈ activeSet g xBar | VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u = 0} := rfl

/-- Membership characterization for `activeDirSet`. -/
@[simp, grind =]
theorem mem_activeDirSet_iff {g : X → J → ℝ} {xBar u : X} {j : J} :
    j ∈ activeDirSet g xBar u ↔
      j ∈ activeSet g xBar ∧ VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u = 0 :=
  Iff.rfl

/-- `activeDirSet g xBar u` is contained in `activeSet g xBar`. -/
theorem activeDirSet_subset_activeSet (g : X → J → ℝ) (xBar u : X) :
    activeDirSet g xBar u ⊆ activeSet g xBar := fun _ hj ↦ hj.1

/-- At `u = 0`, `activeDirSet g xBar 0` coincides with `activeSet g xBar`. -/
@[simp]
theorem activeDirSet_zero (g : X → J → ℝ) (xBar : X) :
    activeDirSet g xBar 0 = activeSet g xBar := by ext j; simp

/-- The directional zero-derivative objective index set
`I(xBar; u) = {i : I | f_i°(xBar, u) = 0}`. -/
def objZeroDirSet (f : X → I → ℝ) (xBar u : X) : Set I :=
  {i : I | VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u = 0}

/-- Definitional equality for `objZeroDirSet`. -/
theorem objZeroDirSet_def (f : X → I → ℝ) (xBar u : X) :
    objZeroDirSet f xBar u =
      {i : I | VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u = 0} := rfl

/-- Membership characterization for `objZeroDirSet`. -/
@[simp, grind =]
theorem mem_objZeroDirSet_iff {f : X → I → ℝ} {xBar u : X} {i : I} :
    i ∈ objZeroDirSet f xBar u ↔
      VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u = 0 := Iff.rfl

/-- At `u = 0`, `objZeroDirSet f xBar 0` is all of `Set.univ`. -/
@[simp]
theorem objZeroDirSet_zero (f : X → I → ℝ) (xBar : X) :
    objZeroDirSet f xBar 0 = Set.univ := by ext i; simp

/-- `u` is a critical direction for `(f, g)` at `xBar` if `f_i°(xBar, u) ≤ 0` for all `i : I`,
`f_i°(xBar, u) = 0` for at least one `i : I`, and `g_j°(xBar, u) ≤ 0` for all
`j ∈ activeSet g xBar`. -/
def IsCriticalDirection (f : X → I → ℝ) (g : X → J → ℝ) (xBar u : X) : Prop :=
  (∀ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u ≤ 0) ∧
    (∃ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u = 0) ∧
    (∀ j ∈ activeSet g xBar, VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0)

/-- Definitional equality for `IsCriticalDirection`. -/
theorem isCriticalDirection_def (f : X → I → ℝ) (g : X → J → ℝ) (xBar u : X) :
    IsCriticalDirection f g xBar u =
      ((∀ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u ≤ 0) ∧
        (∃ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u = 0) ∧
        (∀ j ∈ activeSet g xBar,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0)) := rfl

/-- Logical characterization of `IsCriticalDirection`. -/
@[simp, grind =]
theorem isCriticalDirection_iff {f : X → I → ℝ} {g : X → J → ℝ} {xBar u : X} :
    IsCriticalDirection f g xBar u ↔
      (∀ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u ≤ 0) ∧
        (∃ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u = 0) ∧
        (∀ j ∈ activeSet g xBar,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0) := Iff.rfl

/-- The set `C(xBar) = {u : X | IsCriticalDirection f g xBar u}` of critical directions at
`xBar`. -/
def criticalDirections (f : X → I → ℝ) (g : X → J → ℝ) (xBar : X) : Set X :=
  {u : X | IsCriticalDirection f g xBar u}

/-- Definitional equality for `criticalDirections`. -/
theorem criticalDirections_def (f : X → I → ℝ) (g : X → J → ℝ) (xBar : X) :
    criticalDirections f g xBar = {u : X | IsCriticalDirection f g xBar u} := rfl

/-- Membership characterization for `criticalDirections`. -/
@[simp, grind =]
theorem mem_criticalDirections_iff {f : X → I → ℝ} {g : X → J → ℝ} {xBar u : X} :
    u ∈ criticalDirections f g xBar ↔ IsCriticalDirection f g xBar u := Iff.rfl

/-- When `[Nonempty I]`, `0` is a critical direction at `xBar`. -/
theorem isCriticalDirection_zero [Nonempty I] (f : X → I → ℝ) (g : X → J → ℝ) (xBar : X) :
    IsCriticalDirection f g xBar 0 :=
  let ⟨i₀⟩ := ‹Nonempty I›
  ⟨fun _ ↦ by simp, ⟨i₀, by simp⟩, fun _ _ ↦ by simp⟩

/-- When `[Nonempty I]`, `0 ∈ criticalDirections f g xBar`. -/
theorem zero_mem_criticalDirections [Nonempty I] (f : X → I → ℝ) (g : X → J → ℝ) (xBar : X) :
    (0 : X) ∈ criticalDirections f g xBar :=
  isCriticalDirection_zero f g xBar

end ActiveSetsAndCriticalDirections

/-! ### Second-order pairs and linearized approximation sets -/

section SecondOrderApproximationSets

variable {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The second-order objective derivative pair
`F_i^2(xBar; u, v) = (f_i°(xBar, u), f_i°(xBar, v) + f_i°°(xBar, u)) ∈ EReal × EReal`. -/
noncomputable def secondOrderObjPair (f : X → I → ℝ) (xBar u v : X) (i : I) : EReal × EReal :=
  (VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u,
    VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar v +
      clarkeSecondDirDeriv (fun x ↦ f x i) xBar u)

/-- Definitional equality for `secondOrderObjPair`. -/
theorem secondOrderObjPair_def (f : X → I → ℝ) (xBar u v : X) (i : I) :
    secondOrderObjPair f xBar u v i =
      (VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u,
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar v +
          clarkeSecondDirDeriv (fun x ↦ f x i) xBar u) := rfl

/-- Evaluation rule for `secondOrderObjPair`. -/
@[simp, grind =]
theorem secondOrderObjPair_apply (f : X → I → ℝ) (xBar u v : X) (i : I) :
    secondOrderObjPair f xBar u v i =
      (VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u,
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar v +
          clarkeSecondDirDeriv (fun x ↦ f x i) xBar u) := rfl

/-- At `u = 0`, `secondOrderObjPair f xBar 0 v i = (0, f_i°(xBar, v))`. -/
theorem secondOrderObjPair_zero_u (f : X → I → ℝ) (xBar v : X) (i : I) :
    secondOrderObjPair f xBar 0 v i =
      (0, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar v) := by simp

/-- The second-order constraint derivative pair
`G_j^2(xBar; u, v) = (g_j°(xBar, u), g_j°(xBar, v) + g_j°°(xBar, u)) ∈ EReal × EReal`. -/
noncomputable def secondOrderConPair (g : X → J → ℝ) (xBar u v : X) (j : J) : EReal × EReal :=
  (VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u,
    VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v +
      clarkeSecondDirDeriv (fun x ↦ g x j) xBar u)

/-- Definitional equality for `secondOrderConPair`. -/
theorem secondOrderConPair_def (g : X → J → ℝ) (xBar u v : X) (j : J) :
    secondOrderConPair g xBar u v j =
      (VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u,
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v +
          clarkeSecondDirDeriv (fun x ↦ g x j) xBar u) := rfl

/-- Evaluation rule for `secondOrderConPair`. -/
@[simp, grind =]
theorem secondOrderConPair_apply (g : X → J → ℝ) (xBar u v : X) (j : J) :
    secondOrderConPair g xBar u v j =
      (VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u,
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v +
          clarkeSecondDirDeriv (fun x ↦ g x j) xBar u) := rfl

/-- At `u = 0`, `secondOrderConPair g xBar 0 v j = (0, g_j°(xBar, v))`. -/
theorem secondOrderConPair_zero_u (g : X → J → ℝ) (xBar v : X) (j : J) :
    secondOrderConPair g xBar 0 v j =
      (0, VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v) := by simp

/-- The second-order linearized sublevel set `L^2(Q; xBar, u)`. -/
def secondOrderLinearizedLevelSet (f : X → I → ℝ) (g : X → J → ℝ) (xBar u : X) : Set X :=
  {v : X |
    (∀ i : I, lexLe (secondOrderObjPair f xBar u v i) (0, 0)) ∧
      (∀ j ∈ activeSet g xBar, lexLe (secondOrderConPair g xBar u v j) (0, 0))}

/-- Definitional equality for `secondOrderLinearizedLevelSet`. -/
theorem secondOrderLinearizedLevelSet_def (f : X → I → ℝ) (g : X → J → ℝ) (xBar u : X) :
    secondOrderLinearizedLevelSet f g xBar u =
      {v : X |
        (∀ i : I, lexLe (secondOrderObjPair f xBar u v i) (0, 0)) ∧
          (∀ j ∈ activeSet g xBar, lexLe (secondOrderConPair g xBar u v j) (0, 0))} := rfl

/-- Membership characterization for `secondOrderLinearizedLevelSet`. -/
@[simp, grind =]
theorem mem_secondOrderLinearizedLevelSet_iff {f : X → I → ℝ} {g : X → J → ℝ} {xBar u v : X} :
    v ∈ secondOrderLinearizedLevelSet f g xBar u ↔
      (∀ i : I, lexLe (secondOrderObjPair f xBar u v i) (0, 0)) ∧
        (∀ j ∈ activeSet g xBar, lexLe (secondOrderConPair g xBar u v j) (0, 0)) := Iff.rfl

/-- The first-order linearized sublevel set `L(Q; xBar) := L^2(Q; xBar, 0)`. -/
def firstOrderLinearizedLevelSet (f : X → I → ℝ) (g : X → J → ℝ) (xBar : X) : Set X :=
  secondOrderLinearizedLevelSet f g xBar 0

/-- Definitional equality for `firstOrderLinearizedLevelSet`. -/
theorem firstOrderLinearizedLevelSet_def (f : X → I → ℝ) (g : X → J → ℝ) (xBar : X) :
    firstOrderLinearizedLevelSet f g xBar = secondOrderLinearizedLevelSet f g xBar 0 := rfl

/-- First-order directional derivative characterization of `firstOrderLinearizedLevelSet`. -/
@[simp, grind =]
theorem mem_firstOrderLinearizedLevelSet_iff {f : X → I → ℝ} {g : X → J → ℝ} {xBar v : X} :
    v ∈ firstOrderLinearizedLevelSet f g xBar ↔
      (∀ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar v ≤ 0) ∧
        (∀ j ∈ activeSet g xBar,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v ≤ 0) := by
  simp [firstOrderLinearizedLevelSet_def]

/-- The second-order linearized constraint set `L^2(Q_0; xBar, u)`. -/
def secondOrderLinearizedCone (g : X → J → ℝ) (xBar u : X) : Set X :=
  {v : X | ∀ j ∈ activeSet g xBar, lexLe (secondOrderConPair g xBar u v j) (0, 0)}

/-- Definitional equality for `secondOrderLinearizedCone`. -/
theorem secondOrderLinearizedCone_def (g : X → J → ℝ) (xBar u : X) :
    secondOrderLinearizedCone g xBar u =
      {v : X | ∀ j ∈ activeSet g xBar, lexLe (secondOrderConPair g xBar u v j) (0, 0)} := rfl

/-- Membership characterization for `secondOrderLinearizedCone`. -/
@[simp, grind =]
theorem mem_secondOrderLinearizedCone_iff {g : X → J → ℝ} {xBar u v : X} :
    v ∈ secondOrderLinearizedCone g xBar u ↔
      ∀ j ∈ activeSet g xBar, lexLe (secondOrderConPair g xBar u v j) (0, 0) := Iff.rfl

/-- At `u = 0`, `secondOrderLinearizedCone g xBar 0` is the first-order linearized constraint cone.
-/
@[simp]
theorem secondOrderLinearizedCone_zero (g : X → J → ℝ) (xBar : X) :
    secondOrderLinearizedCone g xBar 0 =
      {v : X | ∀ j ∈ activeSet g xBar,
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v ≤ 0} := by ext v; simp

/-- Membership in `secondOrderLinearizedCone g xBar 0` via Clarke directional derivatives. -/
theorem mem_secondOrderLinearizedCone_zero_iff {g : X → J → ℝ} {xBar v : X} :
    v ∈ secondOrderLinearizedCone g xBar 0 ↔
      ∀ j ∈ activeSet g xBar, VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v ≤ 0 := by
  simp

/-- Inclusion `L^2(Q; xBar, u) ⊆ L^2(Q_0; xBar, u)`. -/
theorem secondOrderLinearizedLevelSet_subset_secondOrderLinearizedCone
    (f : X → I → ℝ) (g : X → J → ℝ) (xBar u : X) :
    secondOrderLinearizedLevelSet f g xBar u ⊆ secondOrderLinearizedCone g xBar u :=
  fun _ hv ↦ hv.2

/-- The strict second-order linearized constraint set `L_0^2(Q_0; xBar, u)`. -/
def secondOrderStrictLinearizedCone (g : X → J → ℝ) (xBar u : X) : Set X :=
  {v : X | ∀ j ∈ activeSet g xBar, lexLt (secondOrderConPair g xBar u v j) (0, 0)}

/-- Definitional equality for `secondOrderStrictLinearizedCone`. -/
theorem secondOrderStrictLinearizedCone_def (g : X → J → ℝ) (xBar u : X) :
    secondOrderStrictLinearizedCone g xBar u =
      {v : X | ∀ j ∈ activeSet g xBar, lexLt (secondOrderConPair g xBar u v j) (0, 0)} := rfl

/-- Membership characterization for `secondOrderStrictLinearizedCone`. -/
@[simp, grind =]
theorem mem_secondOrderStrictLinearizedCone_iff {g : X → J → ℝ} {xBar u v : X} :
    v ∈ secondOrderStrictLinearizedCone g xBar u ↔
      ∀ j ∈ activeSet g xBar, lexLt (secondOrderConPair g xBar u v j) (0, 0) := Iff.rfl

/-- At `u = 0`, `secondOrderStrictLinearizedCone g xBar 0` consists of directions making all active
Clarke directional derivatives strictly negative. -/
theorem secondOrderStrictLinearizedCone_zero (g : X → J → ℝ) (xBar : X) :
    secondOrderStrictLinearizedCone g xBar 0 =
      {v : X | ∀ j ∈ activeSet g xBar,
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v < 0} := by ext v; simp

/-- Membership in `secondOrderStrictLinearizedCone g xBar 0` via strict negativity of active Clarke
directional derivatives. -/
theorem mem_secondOrderStrictLinearizedCone_zero_iff {g : X → J → ℝ} {xBar v : X} :
    v ∈ secondOrderStrictLinearizedCone g xBar 0 ↔
      ∀ j ∈ activeSet g xBar, VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v < 0 := by
  simp

/-- Inclusion `L_0^2(Q_0; xBar, u) ⊆ L^2(Q_0; xBar, u)`. -/
theorem secondOrderStrictLinearizedCone_subset_secondOrderLinearizedCone
    (g : X → J → ℝ) (xBar u : X) :
    secondOrderStrictLinearizedCone g xBar u ⊆ secondOrderLinearizedCone g xBar u :=
  fun _ hv j hj ↦ lexLe_of_lexLt (hv j hj)

/-- Whenever `g_j°(xBar, u) ≤ 0` for all `j ∈ activeSet g xBar`, `L_0^2(Q_0; xBar, u)` simplifies
to `{v : X | ∀ j ∈ activeDirSet g xBar u, g_j°(xBar, v) + g_j°°(xBar, u) < 0}`. -/
theorem secondOrderStrictLinearizedCone_eq_of_clarkeDirDeriv_nonpos {g : X → J → ℝ} {xBar u : X}
    (hu : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0) :
    secondOrderStrictLinearizedCone g xBar u =
      {v : X | ∀ j ∈ activeDirSet g xBar u,
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v +
          clarkeSecondDirDeriv (fun x ↦ g x j) xBar u < 0} := by
  ext v
  refine ⟨fun hv j hj ↦ ?_, fun hv j hj ↦ ?_⟩
  · have hlex := hv j hj.1
    rw [secondOrderConPair_apply, lexLt_zero_iff] at hlex
    exact hlex.2 hj.2
  · rw [secondOrderConPair_apply, lexLt_zero_iff]
    exact ⟨hu j hj, fun hj0 ↦ hv j ⟨hj, hj0⟩⟩

/-- For any critical direction `u ∈ criticalDirections f g xBar`, `L_0^2(Q_0; xBar, u)` equals
`{v : X | ∀ j ∈ activeDirSet g xBar u, g_j°(xBar, v) + g_j°°(xBar, u) < 0}`. -/
theorem secondOrderStrictLinearizedCone_eq_of_mem_criticalDirections
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar u : X} (hu : u ∈ criticalDirections f g xBar) :
    secondOrderStrictLinearizedCone g xBar u =
      {v : X | ∀ j ∈ activeDirSet g xBar u,
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v +
          clarkeSecondDirDeriv (fun x ↦ g x j) xBar u < 0} :=
  secondOrderStrictLinearizedCone_eq_of_clarkeDirDeriv_nonpos hu.2.2

/-- The Zangwill second-order feasible parabolic arc set `A(xBar; u)`. -/
def zangwillCone (g : X → J → ℝ) (xBar u : X) : Set X :=
  {v : X | ∀ j ∈ activeDirSet g xBar u,
    ∃ δ > (0 : ℝ), ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      g (xBar + t • u + ((1 / 2 : ℝ) * t ^ 2) • v) j ≤ 0}

/-- Definitional equality for `zangwillCone`. -/
theorem zangwillCone_def (g : X → J → ℝ) (xBar u : X) :
    zangwillCone g xBar u =
      {v : X | ∀ j ∈ activeDirSet g xBar u,
        ∃ δ > (0 : ℝ), ∀ t ∈ Set.Ioo (0 : ℝ) δ,
          g (xBar + t • u + ((1 / 2 : ℝ) * t ^ 2) • v) j ≤ 0} := rfl

/-- Membership characterization for `zangwillCone`. -/
@[simp, grind =]
theorem mem_zangwillCone_iff {g : X → J → ℝ} {xBar u v : X} :
    v ∈ zangwillCone g xBar u ↔
      ∀ j ∈ activeDirSet g xBar u,
        ∃ δ > (0 : ℝ), ∀ t ∈ Set.Ioo (0 : ℝ) δ,
          g (xBar + t • u + ((1 / 2 : ℝ) * t ^ 2) • v) j ≤ 0 := Iff.rfl

/-- The Zangwill second-order linearized set `B(xBar; u)`. -/
def zangwillLinearizedSet (g : X → J → ℝ) (xBar u : X) : Set X :=
  {v : X | ∀ j ∈ activeDirSet g xBar u,
    VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v +
      clarkeSecondDirDeriv (fun x ↦ g x j) xBar u ≤ 0}

/-- Definitional equality for `zangwillLinearizedSet`. -/
theorem zangwillLinearizedSet_def (g : X → J → ℝ) (xBar u : X) :
    zangwillLinearizedSet g xBar u =
      {v : X | ∀ j ∈ activeDirSet g xBar u,
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v +
          clarkeSecondDirDeriv (fun x ↦ g x j) xBar u ≤ 0} := rfl

/-- Membership characterization for `zangwillLinearizedSet`. -/
@[simp, grind =]
theorem mem_zangwillLinearizedSet_iff {g : X → J → ℝ} {xBar u v : X} :
    v ∈ zangwillLinearizedSet g xBar u ↔
      ∀ j ∈ activeDirSet g xBar u,
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v +
          clarkeSecondDirDeriv (fun x ↦ g x j) xBar u ≤ 0 := Iff.rfl

/-- At `u = 0`, `zangwillLinearizedSet g xBar 0` is the first-order linearized constraint cone. -/
@[simp]
theorem zangwillLinearizedSet_zero (g : X → J → ℝ) (xBar : X) :
    zangwillLinearizedSet g xBar 0 =
      {v : X | ∀ j ∈ activeSet g xBar,
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v ≤ 0} := by ext v; simp

/-- Inclusion `L^2(Q_0; xBar, u) ⊆ B(xBar; u)`. -/
theorem secondOrderLinearizedCone_subset_zangwillLinearizedSet (g : X → J → ℝ) (xBar u : X) :
    secondOrderLinearizedCone g xBar u ⊆ zangwillLinearizedSet g xBar u := by
  intro v hv j hj
  have hlex := hv j hj.1
  rw [secondOrderConPair_apply, lexLe_zero_iff] at hlex
  exact hlex.2 hj.2

/-- Whenever `g_j°(xBar, u) ≤ 0` for all `j ∈ activeSet g xBar`, `L^2(Q_0; xBar, u) = B(xBar; u)`.
-/
theorem secondOrderLinearizedCone_eq_zangwillLinearizedSet_of_clarkeDirDeriv_nonpos
    {g : X → J → ℝ} {xBar u : X}
    (hu : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0) :
    secondOrderLinearizedCone g xBar u = zangwillLinearizedSet g xBar u := by
  refine Subset.antisymm (secondOrderLinearizedCone_subset_zangwillLinearizedSet g xBar u) ?_
  intro v hv j hj
  rw [secondOrderConPair_apply, lexLe_zero_iff]
  exact ⟨hu j hj, fun hj0 ↦ hv j ⟨hj, hj0⟩⟩

/-- For `u ∈ criticalDirections f g xBar`, `L^2(Q_0; xBar, u) = B(xBar; u)`. -/
theorem secondOrderLinearizedCone_eq_zangwillLinearizedSet_of_mem_criticalDirections
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar u : X} (hu : u ∈ criticalDirections f g xBar) :
    secondOrderLinearizedCone g xBar u = zangwillLinearizedSet g xBar u :=
  secondOrderLinearizedCone_eq_zangwillLinearizedSet_of_clarkeDirDeriv_nonpos hu.2.2

end SecondOrderApproximationSets

/-! ### Second- and first-order constraint qualifications and regularity conditions -/

section ConstraintQualificationDefs

variable {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Zangwill second-order constraint qualification (`ZSCQ`) at `xBar` for direction `u`:
`B(xBar; u) ⊆ closure A(xBar; u)`. -/
def HasZSCQ (g : X → J → ℝ) (xBar u : X) : Prop :=
  zangwillLinearizedSet g xBar u ⊆ closure (zangwillCone g xBar u)

/-- Definitional equality for `HasZSCQ`. -/
theorem hasZSCQ_def (g : X → J → ℝ) (xBar u : X) :
    HasZSCQ g xBar u = (zangwillLinearizedSet g xBar u ⊆ closure (zangwillCone g xBar u)) := rfl

/-- Logical characterization of `HasZSCQ`. -/
@[simp, grind =]
theorem hasZSCQ_iff {g : X → J → ℝ} {xBar u : X} :
    HasZSCQ g xBar u ↔ zangwillLinearizedSet g xBar u ⊆ closure (zangwillCone g xBar u) := Iff.rfl

/-- Abadie second-order constraint qualification (`ASCQ`) at `xBar` for direction `u`:
`L^2(Q_0; xBar, u) ⊆ T^2(Q_0; xBar, u)`. -/
def HasASCQ (g : X → J → ℝ) (xBar u : X) : Prop :=
  secondOrderLinearizedCone g xBar u ⊆ secondOrderTangentSet (feasibleSet g) xBar u

/-- Definitional equality for `HasASCQ`. -/
theorem hasASCQ_def (g : X → J → ℝ) (xBar u : X) :
    HasASCQ g xBar u =
      (secondOrderLinearizedCone g xBar u ⊆ secondOrderTangentSet (feasibleSet g) xBar u) := rfl

/-- Logical characterization of `HasASCQ`. -/
@[simp, grind =]
theorem hasASCQ_iff {g : X → J → ℝ} {xBar u : X} :
    HasASCQ g xBar u ↔
      secondOrderLinearizedCone g xBar u ⊆ secondOrderTangentSet (feasibleSet g) xBar u := Iff.rfl

/-- Mangasarian–Fromovitz second-order constraint qualification (`MFSCQ`) at `xBar` for direction
`u`: `L_0^2(Q_0; xBar, u)` is nonempty. -/
def HasMFSCQ (g : X → J → ℝ) (xBar u : X) : Prop :=
  (secondOrderStrictLinearizedCone g xBar u).Nonempty

/-- Definitional equality for `HasMFSCQ`. -/
theorem hasMFSCQ_def (g : X → J → ℝ) (xBar u : X) :
    HasMFSCQ g xBar u = (secondOrderStrictLinearizedCone g xBar u).Nonempty := rfl

/-- Logical characterization of `HasMFSCQ`. -/
@[simp, grind =]
theorem hasMFSCQ_iff {g : X → J → ℝ} {xBar u : X} :
    HasMFSCQ g xBar u ↔ (secondOrderStrictLinearizedCone g xBar u).Nonempty := Iff.rfl

/-- Weak Abadie second-order regularity condition (`WASRC`) at `xBar` for direction `u`:
`L^2(Q; xBar, u) ⊆ T^2(Q_0; xBar, u)`. -/
def HasWASRC (f : X → I → ℝ) (g : X → J → ℝ) (xBar u : X) : Prop :=
  secondOrderLinearizedLevelSet f g xBar u ⊆ secondOrderTangentSet (feasibleSet g) xBar u

/-- Definitional equality for `HasWASRC`. -/
theorem hasWASRC_def (f : X → I → ℝ) (g : X → J → ℝ) (xBar u : X) :
    HasWASRC f g xBar u =
      (secondOrderLinearizedLevelSet f g xBar u ⊆ secondOrderTangentSet (feasibleSet g) xBar u) :=
  rfl

/-- Logical characterization of `HasWASRC`. -/
@[simp, grind =]
theorem hasWASRC_iff {f : X → I → ℝ} {g : X → J → ℝ} {xBar u : X} :
    HasWASRC f g xBar u ↔
      secondOrderLinearizedLevelSet f g xBar u ⊆ secondOrderTangentSet (feasibleSet g) xBar u :=
  Iff.rfl

/-- First-order Zangwill constraint qualification (`ZCQ`) at `xBar`: `HasZSCQ g xBar 0`. -/
def HasZCQ (g : X → J → ℝ) (xBar : X) : Prop := HasZSCQ g xBar 0

/-- Definitional equality for `HasZCQ`. -/
theorem hasZCQ_def (g : X → J → ℝ) (xBar : X) : HasZCQ g xBar = HasZSCQ g xBar 0 := rfl

/-- First-order Abadie constraint qualification (`ACQ`) at `xBar`: `HasASCQ g xBar 0`. -/
def HasACQ (g : X → J → ℝ) (xBar : X) : Prop := HasASCQ g xBar 0

/-- Definitional equality for `HasACQ`. -/
theorem hasACQ_def (g : X → J → ℝ) (xBar : X) : HasACQ g xBar = HasASCQ g xBar 0 := rfl

/-- Characterization of `HasACQ` via inclusion in `posTangentConeAt (feasibleSet g) xBar`. -/
theorem hasACQ_iff_subset_posTangentConeAt {g : X → J → ℝ} {xBar : X} :
    HasACQ g xBar ↔
      {v : X | ∀ j ∈ activeSet g xBar,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v ≤ 0} ⊆
        posTangentConeAt (feasibleSet g) xBar := by
  rw [hasACQ_def, hasASCQ_iff, secondOrderLinearizedCone_zero, secondOrderTangentSet_zero]

/-- First-order Mangasarian–Fromovitz constraint qualification (`MFCQ`) at `xBar`:
`HasMFSCQ g xBar 0`. -/
def HasMFCQ (g : X → J → ℝ) (xBar : X) : Prop := HasMFSCQ g xBar 0

/-- Definitional equality for `HasMFCQ`. -/
theorem hasMFCQ_def (g : X → J → ℝ) (xBar : X) : HasMFCQ g xBar = HasMFSCQ g xBar 0 := rfl

/-- Existential characterization of `HasMFCQ`. -/
theorem hasMFCQ_iff_exists {g : X → J → ℝ} {xBar : X} :
    HasMFCQ g xBar ↔
      ∃ v : X, ∀ j ∈ activeSet g xBar,
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v < 0 := by
  rw [hasMFCQ_def, hasMFSCQ_iff, secondOrderStrictLinearizedCone_zero]; rfl

/-- First-order weak Abadie regularity condition (`WARC`) at `xBar`: `HasWASRC f g xBar 0`. -/
def HasWARC (f : X → I → ℝ) (g : X → J → ℝ) (xBar : X) : Prop := HasWASRC f g xBar 0

/-- Definitional equality for `HasWARC`. -/
theorem hasWARC_def (f : X → I → ℝ) (g : X → J → ℝ) (xBar : X) :
    HasWARC f g xBar = HasWASRC f g xBar 0 := rfl

/-- Characterization of `HasWARC` via inclusion `L(Q; xBar) ⊆ T(Q_0; xBar)`. -/
theorem hasWARC_iff_subset_posTangentConeAt {f : X → I → ℝ} {g : X → J → ℝ} {xBar : X} :
    HasWARC f g xBar ↔
      firstOrderLinearizedLevelSet f g xBar ⊆ posTangentConeAt (feasibleSet g) xBar := by
  rw [hasWARC_def, hasWASRC_iff, firstOrderLinearizedLevelSet_def, secondOrderTangentSet_zero]

end ConstraintQualificationDefs

/-! ### Relations between constraint qualifications and regularity conditions -/

section RelationsBetweenCQs

/-- Diagonal extraction helper producing `v ∈ secondOrderTangentSet Ω xBar u` from eventual
parabolic membership along `1 / (h + 1)` for each `vSeq k` (`vSeq → v`). -/
private lemma mem_secondOrderTangentSet_of_forall_eventually {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Ω : Set X} {xBar u v : X} {vSeq : ℕ → X}
    (hv : Tendsto vSeq atTop (𝓝 v))
    (hev : ∀ k : ℕ, ∀ᶠ h : ℕ in atTop,
      xBar + ((1 : ℝ) / ((h : ℝ) + 1)) • u +
        ((1 / 2 : ℝ) * ((1 : ℝ) / ((h : ℝ) + 1)) ^ 2) • vSeq k ∈ Ω) :
    v ∈ secondOrderTangentSet Ω xBar u := by
  choose H hH using fun k ↦ eventually_atTop.mp (hev k)
  let n : ℕ → ℕ := fun k ↦ max k (H k)
  let t : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((n k : ℝ) + 1)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp [t]; positivity
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ (ht_pos k).le) (fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hkn : (k : ℝ) + 1 ≤ (n k : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (le_max_left k (H k))
    exact one_div_le_one_div_of_le (by positivity) hkn
  exact mem_secondOrderTangentSet_iff.mpr
    ⟨t, vSeq, ht_pos, ht_lim, hv, fun k ↦ hH k (n k) (le_max_right k (H k))⟩

/-- Eventual strict negativity along `xBar + t_h • u + ((1 / 2) * t_h ^ 2) • w` for any constraint
index `j ∉ activeDirSet g xBar u` when `g_j°(xBar, u) ≤ 0` on `activeSet g xBar`. -/
private lemma eventually_constraint_lt_zero_of_notMem_activeDirSet {X J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {g : X → J → ℝ} {xBar u w : X} {j : J}
    (hxBar : xBar ∈ feasibleSet g)
    (hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar)
    (hContG : ∀ j, j ∉ activeSet g xBar → ContinuousAt (fun x ↦ g x j) xBar)
    (hu : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0)
    (hj_notDir : j ∉ activeDirSet g xBar u)
    {t : ℕ → ℝ} (ht_pos : ∀ h, 0 < t h) (ht_lim : Tendsto t atTop (𝓝 0)) :
    ∀ᶠ h in atTop, g (xBar + t h • u + ((1 / 2 : ℝ) * t h ^ 2) • w) j < 0 := by
  by_cases hj_act : j ∈ activeSet g xBar
  · have hj0 : g xBar j = 0 := mem_activeSet_iff.mp hj_act
    have hlt0 : VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u < 0 :=
      lt_of_le_of_ne (hu j hj_act) fun heq ↦ hj_notDir ⟨hj_act, heq⟩
    let uSeq : ℕ → X := fun h ↦ u + ((1 / 2 : ℝ) * t h) • w
    have huSeq_lim : Tendsto uSeq atTop (𝓝 u) := by
      have hcoef : Tendsto (fun h ↦ (1 / 2 : ℝ) * t h) atTop (𝓝 0) := by
        simpa using ht_lim.const_mul (1 / 2 : ℝ)
      simpa [uSeq] using (tendsto_const_nhds (x := u)).add (hcoef.smul_const w)
    refine (eventually_lt_of_clarkeDirDeriv_lt_zero (hLipG j hj_act) hlt0 ht_pos ht_lim
      huSeq_lim).mono fun h hh ↦ ?_
    have hrew : xBar + t h • u + ((1 / 2 : ℝ) * t h ^ 2) • w = xBar + t h • uSeq h := by
      dsimp [uSeq]; rw [smul_add, smul_smul, ← add_assoc]; congr 2; ring
    rwa [hrew, ← hj0]
  · have hlt0 : g xBar j < 0 := lt_zero_of_notMem_activeSet hxBar hj_act
    have hx_lim :
        Tendsto (fun h ↦ xBar + t h • u + ((1 / 2 : ℝ) * t h ^ 2) • w) atTop (𝓝 xBar) := by
      have h1 : Tendsto (fun h ↦ xBar + t h • u) atTop (𝓝 xBar) := by
        simpa using (tendsto_const_nhds (x := xBar)).add (ht_lim.smul_const u)
      have h2 : Tendsto (fun h ↦ (1 / 2 : ℝ) * t h ^ 2) atTop (𝓝 0) := by
        simpa using (ht_lim.pow 2).const_mul (1 / 2 : ℝ)
      simpa using h1.add (h2.smul_const w)
    exact ((hContG j hj_act).tendsto.comp hx_lim).eventually (Iio_mem_nhds hlt0)

/-- Zangwill's second-order constraint qualification implies Abadie's second-order constraint
qualification (`ZSCQ → ASCQ`) under `[Finite J]`, local Lipschitz continuity of active constraints,
and continuity of inactive constraints at `xBar`. -/
theorem HasZSCQ.hasASCQ {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite J]
    {g : X → J → ℝ} {xBar u : X} (hxBar : xBar ∈ feasibleSet g)
    (hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar)
    (hContG : ∀ j, j ∉ activeSet g xBar → ContinuousAt (fun x ↦ g x j) xBar)
    (hZ : HasZSCQ g xBar u) : HasASCQ g xBar u := by
  rw [hasASCQ_iff]
  intro v hv
  have hu_nonpos : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0 := fun j hj ↦ by
    have hlex := mem_secondOrderLinearizedCone_iff.mp hv j hj
    rw [secondOrderConPair_apply, lexLe_zero_iff] at hlex; exact hlex.1
  obtain ⟨vSeq, hvSeq_mem, hvSeq_lim⟩ := mem_closure_iff_seq_limit.mp
    (hasZSCQ_iff.mp hZ (secondOrderLinearizedCone_subset_zangwillLinearizedSet g xBar u hv))
  let tBase : ℕ → ℝ := fun h ↦ (1 : ℝ) / ((h : ℝ) + 1)
  have htBase_pos : ∀ h, 0 < tBase h := fun h ↦ by dsimp [tBase]; positivity
  have htBase_lim : Tendsto tBase atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine mem_secondOrderTangentSet_of_forall_eventually hvSeq_lim fun k ↦ ?_
  simp_rw [mem_feasibleSet_iff]
  refine Filter.eventually_all.mpr fun j ↦ ?_
  by_cases hj_dir : j ∈ activeDirSet g xBar u
  · obtain ⟨δ, hδ_pos, hδ⟩ := mem_zangwillCone_iff.mp (hvSeq_mem k) j hj_dir
    exact (htBase_lim.eventually (Iio_mem_nhds hδ_pos)).mono fun h hh ↦
      hδ (tBase h) ⟨htBase_pos h, hh⟩
  · exact (eventually_constraint_lt_zero_of_notMem_activeDirSet hxBar hLipG hContG hu_nonpos
      hj_dir htBase_pos htBase_lim).mono fun _ hh ↦ hh.le

/-- Abadie's second-order constraint qualification unconditionally implies the weak Abadie
second-order regularity condition (`ASCQ → WASRC`). -/
theorem HasASCQ.hasWASRC {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → I → ℝ) {g : X → J → ℝ} {xBar u : X} (hA : HasASCQ g xBar u) :
    HasWASRC f g xBar u :=
  (secondOrderLinearizedLevelSet_subset_secondOrderLinearizedCone f g xBar u).trans hA

/-- Zangwill's second-order constraint qualification implies `WASRC` (`ZSCQ → WASRC`). -/
theorem HasZSCQ.hasWASRC {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite J]
    (f : X → I → ℝ) {g : X → J → ℝ} {xBar u : X} (hxBar : xBar ∈ feasibleSet g)
    (hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar)
    (hContG : ∀ j, j ∉ activeSet g xBar → ContinuousAt (fun x ↦ g x j) xBar)
    (hZ : HasZSCQ g xBar u) : HasWASRC f g xBar u :=
  (hZ.hasASCQ hxBar hLipG hContG).hasWASRC f

/-- First-order implication `ZCQ → ACQ`. -/
theorem HasZCQ.hasACQ {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite J]
    {g : X → J → ℝ} {xBar : X} (hxBar : xBar ∈ feasibleSet g)
    (hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar)
    (hContG : ∀ j, j ∉ activeSet g xBar → ContinuousAt (fun x ↦ g x j) xBar)
    (hZ : HasZCQ g xBar) : HasACQ g xBar :=
  HasZSCQ.hasASCQ hxBar hLipG hContG hZ

/-- First-order implication `ACQ → WARC`. -/
theorem HasACQ.hasWARC {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → I → ℝ) {g : X → J → ℝ} {xBar : X} (hA : HasACQ g xBar) :
    HasWARC f g xBar :=
  HasASCQ.hasWASRC f hA

/-- First-order implication `ZCQ → WARC`. -/
theorem HasZCQ.hasWARC {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite J]
    (f : X → I → ℝ) {g : X → J → ℝ} {xBar : X} (hxBar : xBar ∈ feasibleSet g)
    (hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar)
    (hContG : ∀ j, j ∉ activeSet g xBar → ContinuousAt (fun x ↦ g x j) xBar)
    (hZ : HasZCQ g xBar) : HasWARC f g xBar :=
  (hZ.hasACQ hxBar hLipG hContG).hasWARC f

/-- Mangasarian–Fromovitz's second-order constraint qualification implies Abadie's second-order
constraint qualification (`MFSCQ → ASCQ`). -/
theorem HasMFSCQ.hasASCQ {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite J]
    {g : X → J → ℝ} {xBar u : X} (hxBar : xBar ∈ feasibleSet g)
    (hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar)
    (hContG : ∀ j, j ∉ activeSet g xBar → ContinuousAt (fun x ↦ g x j) xBar)
    (hMF : HasMFSCQ g xBar u) : HasASCQ g xBar u := by
  obtain ⟨v₀, hv₀⟩ := hasMFSCQ_iff.mp hMF
  rw [hasASCQ_iff]
  intro v hv
  have hu_nonpos : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0 := fun j hj ↦ by
    have hlex := mem_secondOrderLinearizedCone_iff.mp hv j hj
    rw [secondOrderConPair_apply, lexLe_zero_iff] at hlex; exact hlex.1
  let s : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 2)
  have hs_pos : ∀ k, 0 < s k := fun k ↦ by dsimp [s]; positivity
  have hs_lt_one : ∀ k, s k < 1 := fun k ↦ by dsimp [s]; rw [div_lt_one (by positivity)]; linarith
  have hs_lim : Tendsto s atTop (𝓝 0) := by
    refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ ?_
    dsimp [s]; push_cast; ring_nf
  let vSeq : ℕ → X := fun k ↦ s k • v₀ + (1 - s k) • v
  have hvSeq_lim : Tendsto vSeq atTop (𝓝 v) := by
    have h1 : Tendsto (fun k ↦ s k • v₀) atTop (𝓝 (0 : X)) := by simpa using hs_lim.smul_const v₀
    have h2 : Tendsto (fun k ↦ (1 - s k) • v) atTop (𝓝 v) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hs_lim).smul_const v
    simpa [vSeq] using h1.add h2
  let tBase : ℕ → ℝ := fun h ↦ (1 : ℝ) / ((h : ℝ) + 1)
  have htBase_pos : ∀ h, 0 < tBase h := fun h ↦ by dsimp [tBase]; positivity
  have htBase_lim : Tendsto tBase atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine mem_secondOrderTangentSet_of_forall_eventually hvSeq_lim fun k ↦ ?_
  simp_rw [mem_feasibleSet_iff]
  refine Filter.eventually_all.mpr fun j ↦ ?_
  by_cases hj_dir : j ∈ activeDirSet g xBar u
  · obtain ⟨hj_act, hj0⟩ := mem_activeDirSet_iff.mp hj_dir
    let F : X → ℝ := fun x ↦ g x j
    obtain ⟨L, hL⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.mp (hLipG j hj_act)
    have hv₀_lt :
        VariationalAnalysis.clarkeDirDeriv F xBar v₀ + clarkeSecondDirDeriv F xBar u < 0 :=
      (secondOrderStrictLinearizedCone_eq_of_clarkeDirDeriv_nonpos hu_nonpos ▸ hv₀) j hj_dir
    have hv_le : VariationalAnalysis.clarkeDirDeriv F xBar v + clarkeSecondDirDeriv F xBar u ≤ 0 :=
      secondOrderLinearizedCone_subset_zangwillLinearizedSet g xBar u hv j hj_dir
    have hvk_lt :
        VariationalAnalysis.clarkeDirDeriv F xBar (vSeq k) + clarkeSecondDirDeriv F xBar u < 0 := by
      let r₀ : ℝ := (VariationalAnalysis.clarkeDirDeriv F xBar v₀).toReal
      let rv : ℝ := (VariationalAnalysis.clarkeDirDeriv F xBar v).toReal
      let rk : ℝ := (VariationalAnalysis.clarkeDirDeriv F xBar (vSeq k)).toReal
      have hr₀ : (r₀ : EReal) = VariationalAnalysis.clarkeDirDeriv F xBar v₀ :=
        hL.coe_toReal_clarkeDirDeriv v₀
      have hrv : (rv : EReal) = VariationalAnalysis.clarkeDirDeriv F xBar v :=
        hL.coe_toReal_clarkeDirDeriv v
      have hrk : (rk : EReal) = VariationalAnalysis.clarkeDirDeriv F xBar (vSeq k) :=
        hL.coe_toReal_clarkeDirDeriv (vSeq k)
      have h1s_pos : 0 < 1 - s k := sub_pos.mpr (hs_lt_one k)
      have hrk_le : rk ≤ s k * r₀ + (1 - s k) * rv := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_mul, EReal.coe_mul, hrk, hr₀, hrv,
          ← VariationalAnalysis.clarkeDirDeriv_smul_right_of_pos F xBar v₀ (hs_pos k),
          ← VariationalAnalysis.clarkeDirDeriv_smul_right_of_pos F xBar v h1s_pos]
        exact hL.clarkeDirDeriv_add_le (s k • v₀) ((1 - s k) • v)
      rw [← hr₀] at hv₀_lt; rw [← hrv] at hv_le; rw [← hrk]
      generalize clarkeSecondDirDeriv F xBar u = z at hv₀_lt hv_le ⊢
      induction z with
      | bot => rw [EReal.add_bot]; exact EReal.bot_lt_coe 0
      | top => rw [EReal.coe_add_top] at hv₀_lt; exact False.elim (not_top_lt hv₀_lt)
      | coe d =>
        change (r₀ : EReal) + (d : EReal) < ((0 : ℝ) : EReal) at hv₀_lt
        change (rv : EReal) + (d : EReal) ≤ ((0 : ℝ) : EReal) at hv_le
        change (rk : EReal) + (d : EReal) < ((0 : ℝ) : EReal)
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hv₀_lt ⊢
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hv_le
        nlinarith [hs_pos k, h1s_pos]
    refine (eventually_secondOrder_lt_of_clarkeDirDeriv_eq_zero (hLipG j hj_act) hj0 hvk_lt
      htBase_pos htBase_lim tendsto_const_nhds).mono fun h hh ↦ ?_
    have hj_zero : F xBar = 0 := mem_activeSet_iff.mp hj_act
    linarith
  · exact (eventually_constraint_lt_zero_of_notMem_activeDirSet hxBar hLipG hContG hu_nonpos
      hj_dir htBase_pos htBase_lim).mono fun _ hh ↦ hh.le

/-- Mangasarian–Fromovitz's second-order constraint qualification implies `WASRC`
(`MFSCQ → WASRC`). -/
theorem HasMFSCQ.hasWASRC {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite J]
    (f : X → I → ℝ) {g : X → J → ℝ} {xBar u : X} (hxBar : xBar ∈ feasibleSet g)
    (hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar)
    (hContG : ∀ j, j ∉ activeSet g xBar → ContinuousAt (fun x ↦ g x j) xBar)
    (hMF : HasMFSCQ g xBar u) : HasWASRC f g xBar u :=
  (hMF.hasASCQ hxBar hLipG hContG).hasWASRC f

/-- First-order implication `MFCQ → ACQ`. -/
theorem HasMFCQ.hasACQ {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite J]
    {g : X → J → ℝ} {xBar : X} (hxBar : xBar ∈ feasibleSet g)
    (hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar)
    (hContG : ∀ j, j ∉ activeSet g xBar → ContinuousAt (fun x ↦ g x j) xBar)
    (hMF : HasMFCQ g xBar) : HasACQ g xBar :=
  HasMFSCQ.hasASCQ hxBar hLipG hContG hMF

/-- First-order implication `MFCQ → WARC`. -/
theorem HasMFCQ.hasWARC {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite J]
    (f : X → I → ℝ) {g : X → J → ℝ} {xBar : X} (hxBar : xBar ∈ feasibleSet g)
    (hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar)
    (hContG : ∀ j, j ∉ activeSet g xBar → ContinuousAt (fun x ↦ g x j) xBar)
    (hMF : HasMFCQ g xBar) : HasWARC f g xBar :=
  (hMF.hasACQ hxBar hLipG hContG).hasWARC f

/-- Necessity of upper finiteness: under local Lipschitz active constraints, `HasMFSCQ g xBar u`
implies `clarkeSecondDirDeriv (fun x ↦ g x j) xBar u ≠ ⊤` for all `j ∈ activeDirSet g xBar u`. -/
theorem HasMFSCQ.clarkeSecondDirDeriv_ne_top {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → J → ℝ} {xBar u : X}
    (hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar)
    (hMF : HasMFSCQ g xBar u) :
    ∀ j ∈ activeDirSet g xBar u, clarkeSecondDirDeriv (fun x ↦ g x j) xBar u ≠ ⊤ := by
  obtain ⟨v, hv⟩ := hasMFSCQ_iff.mp hMF
  intro j hj
  obtain ⟨L, hL⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.mp (hLipG j hj.1)
  have hlex := mem_secondOrderStrictLinearizedCone_iff.mp hv j hj.1
  rw [secondOrderConPair_apply, lexLt_zero_iff] at hlex
  have hlt := hlex.2 hj.2
  rw [← hL.coe_toReal_clarkeDirDeriv v] at hlt
  intro htop
  rw [htop, EReal.coe_add_top] at hlt
  exact not_top_lt hlt

/-- Sharp second-order Mangasarian–Fromovitz propagation along critical directions: under
`[Finite J]` and local Lipschitz continuity of active constraints at `xBar`, `HasMFCQ g xBar`
implies `HasMFSCQ g xBar u` for `u ∈ criticalDirections f g xBar` whenever
`clarkeSecondDirDeriv (fun x ↦ g x j) xBar u ≠ ⊤` for all `j ∈ activeDirSet g xBar u`. -/
theorem HasMFCQ.hasMFSCQ_of_ne_top {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Finite J] {f : X → I → ℝ} {g : X → J → ℝ} {xBar u : X}
    (hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar)
    (hMFCQ : HasMFCQ g xBar) (hu : u ∈ criticalDirections f g xBar)
    (hfin : ∀ j ∈ activeDirSet g xBar u, clarkeSecondDirDeriv (fun x ↦ g x j) xBar u ≠ ⊤) :
    HasMFSCQ g xBar u := by
  obtain ⟨v₀, hv₀⟩ := hasMFCQ_iff_exists.mp hMFCQ
  rw [hasMFSCQ_iff, secondOrderStrictLinearizedCone_eq_of_mem_criticalDirections hu]
  have hev_j : ∀ j : J, ∀ᶠ t : ℝ in atTop,
      j ∈ activeDirSet g xBar u →
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar (u + t • v₀) +
          clarkeSecondDirDeriv (fun x ↦ g x j) xBar u < 0 := fun j ↦ by
    by_cases hj : j ∈ activeDirSet g xBar u
    · obtain ⟨hj_act, hj0⟩ := mem_activeDirSet_iff.mp hj
      let F : X → ℝ := fun x ↦ g x j
      obtain ⟨L, hL⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.mp (hLipG j hj_act)
      let r₀ : ℝ := (VariationalAnalysis.clarkeDirDeriv F xBar v₀).toReal
      have hr₀_coe : (r₀ : EReal) = VariationalAnalysis.clarkeDirDeriv F xBar v₀ :=
        hL.coe_toReal_clarkeDirDeriv v₀
      have hr₀_neg : r₀ < 0 := EReal.coe_lt_coe_iff.mp (by rw [hr₀_coe]; exact hv₀ j hj_act)
      have hne_top : clarkeSecondDirDeriv F xBar u ≠ ⊤ := hfin j hj
      generalize clarkeSecondDirDeriv F xBar u = z at hne_top ⊢
      induction z with
      | bot =>
        refine Filter.eventually_of_mem (Filter.Ioi_mem_atTop (0 : ℝ)) fun t _ _ ↦ ?_
        rw [EReal.add_bot]; exact EReal.bot_lt_coe 0
      | top => exact False.elim (hne_top rfl)
      | coe d =>
        have hpos_nr : 0 < -r₀ := neg_pos.mpr hr₀_neg
        refine Filter.eventually_of_mem
          (Filter.Ioi_mem_atTop (max 0 ((|d| + 1) / (-r₀)))) fun t ht _ ↦ ?_
        have ht_pos : 0 < t := (le_max_left _ _).trans_lt ht
        have hprod : |d| + 1 < t * (-r₀) :=
          (div_lt_iff₀ hpos_nr).mp ((le_max_right _ _).trans_lt ht)
        have hsum_neg : t * r₀ + d < 0 := by linarith [le_abs_self d]
        have hsub :
            VariationalAnalysis.clarkeDirDeriv F xBar (u + t • v₀) ≤ ((t * r₀ : ℝ) : EReal) := by
          calc VariationalAnalysis.clarkeDirDeriv F xBar (u + t • v₀)
              ≤ VariationalAnalysis.clarkeDirDeriv F xBar u +
                  VariationalAnalysis.clarkeDirDeriv F xBar (t • v₀) :=
                hL.clarkeDirDeriv_add_le u (t • v₀)
            _ = ((t * r₀ : ℝ) : EReal) := by
                rw [hj0, VariationalAnalysis.clarkeDirDeriv_smul_right_of_pos F xBar v₀ ht_pos,
                  ← hr₀_coe, zero_add, EReal.coe_mul]
        calc VariationalAnalysis.clarkeDirDeriv F xBar (u + t • v₀) + (d : EReal)
            ≤ ((t * r₀ : ℝ) : EReal) + (d : EReal) := add_le_add_left hsub (d : EReal)
          _ = ((t * r₀ + d : ℝ) : EReal) := (EReal.coe_add (t * r₀) d).symm
          _ < ((0 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr hsum_neg
    · exact Eventually.of_forall fun _ hmem ↦ False.elim (hj hmem)
  obtain ⟨t, ht⟩ := (Filter.eventually_all.mpr hev_j).exists
  exact ⟨u + t • v₀, fun j hj ↦ ht j hj⟩

/-- Exact characterization of `HasMFSCQ g xBar u` along a critical direction `u` when
`HasMFCQ g xBar` holds: `HasMFSCQ g xBar u` holds if and only if
`clarkeSecondDirDeriv (fun x ↦ g x j) xBar u ≠ ⊤` for all `j ∈ activeDirSet g xBar u`. -/
theorem HasMFCQ.hasMFSCQ_iff_forall_ne_top {X I J : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Finite J] {f : X → I → ℝ} {g : X → J → ℝ} {xBar u : X}
    (hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar)
    (hMFCQ : HasMFCQ g xBar) (hu : u ∈ criticalDirections f g xBar) :
    HasMFSCQ g xBar u ↔
      ∀ j ∈ activeDirSet g xBar u, clarkeSecondDirDeriv (fun x ↦ g x j) xBar u ≠ ⊤ :=
  ⟨HasMFSCQ.clarkeSecondDirDeriv_ne_top hLipG, hMFCQ.hasMFSCQ_of_ne_top hLipG hu⟩

end RelationsBetweenCQs

/-! ### Counterexample to unguarded `MFCQ → MFSCQ` along a critical direction -/

section Prop31Counterexample

/-- Pointwise Lipschitz-difference bound for `s ↦ |s| * Real.sqrt |s|` on `ℝ`. -/
private lemma abs_abs_mul_sqrt_sub_le (s t : ℝ) :
    |(|s| * Real.sqrt |s| - |t| * Real.sqrt |t|)| ≤
      (Real.sqrt |s| + Real.sqrt |t|) * |s - t| := by
  let a : ℝ := Real.sqrt |s|
  let b : ℝ := Real.sqrt |t|
  have ha : 0 ≤ a := Real.sqrt_nonneg |s|
  have hb : 0 ≤ b := Real.sqrt_nonneg |t|
  have ha2 : a ^ 2 = |s| := Real.sq_sqrt (abs_nonneg s)
  have hb2 : b ^ 2 = |t| := Real.sq_sqrt (abs_nonneg t)
  have hs3 : |s| * Real.sqrt |s| = a ^ 3 := by change |s| * a = a ^ 3; rw [← ha2]; ring
  have ht3 : |t| * Real.sqrt |t| = b ^ 3 := by change |t| * b = b ^ 3; rw [← hb2]; ring
  have hquad_nn : 0 ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith [mul_nonneg ha hb]
  have hab_nn : 0 ≤ a + b := add_nonneg ha hb
  rw [hs3, ht3]
  calc |a ^ 3 - b ^ 3|
      = |(a - b) * (a ^ 2 + a * b + b ^ 2)| := by ring_nf
    _ = |a - b| * (a ^ 2 + a * b + b ^ 2) := by rw [abs_mul, abs_of_nonneg hquad_nn]
    _ ≤ |a - b| * (a + b) ^ 2 := by
        exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg ha hb]) (abs_nonneg _)
    _ = |(a - b) * (a + b)| * (a + b) := by rw [abs_mul, abs_of_nonneg hab_nn]; ring
    _ = |a ^ 2 - b ^ 2| * (a + b) := by ring_nf
    _ = |(|s| - |t|)| * (a + b) := by rw [ha2, hb2]
    _ ≤ |s - t| * (a + b) := mul_le_mul_of_nonneg_right (abs_abs_sub_abs_le_abs_sub s t) hab_nn
    _ = (Real.sqrt |s| + Real.sqrt |t|) * |s - t| := by change _ = (a + b) * |s - t|; ring

/-- Every function strictly Fréchet differentiable at `xBar` is locally Lipschitz at `xBar`. -/
private lemma isLocallyLipschitzAt_of_hasStrictFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → ℝ} {f' : E →L[ℝ] ℝ} {xBar : E}
    (hF : HasStrictFDerivAt F f' xBar) :
    VariationalAnalysis.IsLocallyLipschitzAt F xBar := by
  have hbound := hF.isLittleO.bound (zero_lt_one : (0 : ℝ) < 1)
  rw [nhds_prod_eq] at hbound
  obtain ⟨U, hU, V, hV, hsub⟩ := Filter.mem_prod_iff.mp hbound
  refine VariationalAnalysis.isLocallyLipschitzAt_iff.mpr
    ⟨‖f'‖ + 1, VariationalAnalysis.isLocallyLipschitzWithAt_iff.mpr
      ⟨by positivity, U ∩ V, Filter.inter_mem hU hV, fun x hx y hy ↦ ?_⟩⟩
  have hxy := hsub (Set.mk_mem_prod hx.1 hy.2)
  change ‖F x - F y - f' (x - y)‖ ≤ 1 * ‖x - y‖ at hxy
  rw [Real.norm_eq_abs, one_mul] at hxy
  have hlin : |f' (x - y)| ≤ ‖f'‖ * ‖x - y‖ := by
    simpa only [Real.norm_eq_abs] using f'.le_opNorm (x - y)
  calc |F x - F y|
      = |(F x - F y - f' (x - y)) + f' (x - y)| := by ring_nf
    _ ≤ |F x - F y - f' (x - y)| + |f' (x - y)| := abs_add_le _ _
    _ ≤ ‖x - y‖ + ‖f'‖ * ‖x - y‖ := add_le_add hxy hlin
    _ = (‖f'‖ + 1) * ‖x - y‖ := by ring

/-- Strict Fréchet differentiability of `x ↦ |x 0| * Real.sqrt |x 0|` at `0` on
`EuclideanSpace ℝ (Fin 2)` with derivative `0`. -/
private lemma hasStrictFDerivAt_abs_mul_sqrt_zero :
    HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| * Real.sqrt |x 0|)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let δ : ℝ := (c / 2) ^ 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hprod :
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ ×ˢ
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ ∈
          𝓝 ((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 2))) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Metric.ball_mem_nhds 0 hδ) (Metric.ball_mem_nhds 0 hδ)
  filter_upwards [hprod] with p ⟨hx, hy⟩
  have hx0 : |p.1 0| ≤ δ := by
    have h1 : ‖p.1 0‖ ≤ ‖p.1‖ := PiLp.norm_apply_le p.1 0
    have h2 : ‖p.1‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    rw [Real.norm_eq_abs] at h1; exact h1.trans h2.le
  have hy0 : |p.2 0| ≤ δ := by
    have h1 : ‖p.2 0‖ ≤ ‖p.2‖ := PiLp.norm_apply_le p.2 0
    have h2 : ‖p.2‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hy
    rw [Real.norm_eq_abs] at h1; exact h1.trans h2.le
  have hsq_x : Real.sqrt |p.1 0| ≤ c / 2 :=
    (Real.sqrt_le_sqrt hx0).trans_eq (Real.sqrt_sq (by linarith))
  have hsq_y : Real.sqrt |p.2 0| ≤ c / 2 :=
    (Real.sqrt_le_sqrt hy0).trans_eq (Real.sqrt_sq (by linarith))
  have hcoord : |p.1 0 - p.2 0| ≤ ‖p.1 - p.2‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (p.1 - p.2) 0
  simp only [zero_apply, sub_zero, Real.norm_eq_abs]
  calc |(|p.1 0| * Real.sqrt |p.1 0| - |p.2 0| * Real.sqrt |p.2 0|)|
      ≤ (Real.sqrt |p.1 0| + Real.sqrt |p.2 0|) * |p.1 0 - p.2 0| :=
        abs_abs_mul_sqrt_sub_le (p.1 0) (p.2 0)
    _ ≤ (c / 2 + c / 2) * ‖p.1 - p.2‖ := by gcongr
    _ = c * ‖p.1 - p.2‖ := by ring

/-- Objective map `f : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ` for the counterexample to unguarded
second-order Mangasarian–Fromovitz propagation:
`f(x) = (-x_2 + x_1^2, -x_2 + 2 x_1^2)`. -/
noncomputable def prop31CounterexampleObj (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then -(x 1) + (x 0) ^ 2 else -(x 1) + 2 * (x 0) ^ 2

/-- Definitional equality for `prop31CounterexampleObj`. -/
theorem prop31CounterexampleObj_def (x : EuclideanSpace ℝ (Fin 2)) :
    prop31CounterexampleObj x =
      fun i ↦ if i = 0 then -(x 1) + (x 0) ^ 2 else -(x 1) + 2 * (x 0) ^ 2 := rfl

/-- Constraint map `g : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ` for the counterexample to unguarded
second-order Mangasarian–Fromovitz propagation:
`g_1(x) = x_2 + |x_1| * \sqrt{|x_1|}`. -/
noncomputable def prop31CounterexampleCon (x : EuclideanSpace ℝ (Fin 2)) : Fin 1 → ℝ :=
  fun _ ↦ x 1 + |x 0| * Real.sqrt |x 0|

/-- Definitional equality for `prop31CounterexampleCon`. -/
theorem prop31CounterexampleCon_def (x : EuclideanSpace ℝ (Fin 2)) :
    prop31CounterexampleCon x = fun _ ↦ x 1 + |x 0| * Real.sqrt |x 0| := rfl

/-- Strict Fréchet derivative of each coordinate of `prop31CounterexampleObj` at `0`. -/
private lemma hasStrictFDerivAt_prop31CounterexampleObj (i : Fin 2) :
    HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ prop31CounterexampleObj x i)
      (-(EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0 := by
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have h0 : HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) L₀ 0 := L₀.hasStrictFDerivAt
  have h1 : HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) L₁ 0 := L₁.hasStrictFDerivAt
  have hsq : HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    have hmul := h0.fun_mul h0
    simpa [L₀, sq] using hmul
  by_cases hi : i = 0
  · subst hi
    change HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(x 1) + (x 0) ^ 2) (-L₁) 0
    simpa using h1.fun_neg.fun_add hsq
  · have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ prop31CounterexampleObj x i) =
        fun x ↦ -(x 1) + 2 * (x 0) ^ 2 := by ext x; simp [prop31CounterexampleObj, hi]
    rw [hfun]
    have h2sq : HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * (x 0) ^ 2)
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by simpa using hsq.const_mul (2 : ℝ)
    simpa using h1.fun_neg.fun_add h2sq

/-- Strict Fréchet derivative of `prop31CounterexampleCon` at `0`. -/
private lemma hasStrictFDerivAt_prop31CounterexampleCon (j : Fin 1) :
    HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ prop31CounterexampleCon x j)
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have h1 : HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) L₁ 0 := L₁.hasStrictFDerivAt
  change HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 + |x 0| * Real.sqrt |x 0|) L₁ 0
  simpa using h1.fun_add hasStrictFDerivAt_abs_mul_sqrt_zero

/-- The origin `0 : EuclideanSpace ℝ (Fin 2)` belongs to `feasibleSet prop31CounterexampleCon`. -/
theorem zero_mem_feasibleSet_prop31Counterexample :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ feasibleSet prop31CounterexampleCon := by
  rw [mem_feasibleSet_iff]; intro _; simp [prop31CounterexampleCon]

/-- The origin `0` is globally Geoffrion properly efficient for `prop31CounterexampleObj` on
`feasibleSet prop31CounterexampleCon`. -/
theorem isGeoffrionProperlyEfficient_prop31Counterexample :
    Multiobjective.IsGeoffrionProperlyEfficient
      (feasibleSet prop31CounterexampleCon) prop31CounterexampleObj 0 := by
  have hnonneg : ∀ x ∈ feasibleSet prop31CounterexampleCon, ∀ i : Fin 2,
      prop31CounterexampleObj 0 i ≤ prop31CounterexampleObj x i := by
    intro x hx i
    have hx_con : x 1 + |x 0| * Real.sqrt |x 0| ≤ 0 := mem_feasibleSet_iff.mp hx 0
    have hprod_nn : 0 ≤ |x 0| * Real.sqrt |x 0| := by positivity
    have hx1_nonpos : x 1 ≤ 0 := by linarith
    have hsq_nn : 0 ≤ (x 0) ^ 2 := sq_nonneg (x 0)
    by_cases hi : i = 0 <;>
      simp only [prop31CounterexampleObj, hi, ↓reduceIte, PiLp.zero_apply] <;> linarith
  refine Multiobjective.isGeoffrionProperlyEfficient_iff.mpr
    ⟨Multiobjective.isEfficient_of_forall_isMinOn zero_mem_feasibleSet_prop31Counterexample
      (fun i x hx ↦ hnonneg x hx i),
      1, zero_lt_one, fun x hx i hlt ↦ absurd hlt (not_lt_of_ge (hnonneg x hx i))⟩

/-- Local Geoffrion proper efficiency of `0` for `(prop31CounterexampleObj,
prop31CounterexampleCon)`. -/
theorem isLocallyGeoffrionProperlyEfficient_prop31Counterexample :
    IsLocallyGeoffrionProperlyEfficient
      (feasibleSet prop31CounterexampleCon) prop31CounterexampleObj 0 :=
  isLocallyGeoffrionProperlyEfficient_of_isGeoffrionProperlyEfficient
    isGeoffrionProperlyEfficient_prop31Counterexample

/-- Every objective component of `prop31CounterexampleObj` is locally Lipschitz at `0`. -/
theorem isLocallyLipschitzAt_prop31CounterexampleObj :
    ∀ i : Fin 2,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ prop31CounterexampleObj x i) 0 :=
  fun i ↦ isLocallyLipschitzAt_of_hasStrictFDerivAt (hasStrictFDerivAt_prop31CounterexampleObj i)

/-- Every constraint component of `prop31CounterexampleCon` is locally Lipschitz at `0`. -/
theorem isLocallyLipschitzAt_prop31CounterexampleCon :
    ∀ j : Fin 1,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ prop31CounterexampleCon x j) 0 :=
  fun j ↦ isLocallyLipschitzAt_of_hasStrictFDerivAt (hasStrictFDerivAt_prop31CounterexampleCon j)

/-- First-order Mangasarian–Fromovitz constraint qualification holds at `0` for
`prop31CounterexampleCon` (witnessed by `(0, -1)`). -/
theorem hasMFCQ_prop31Counterexample :
    HasMFCQ prop31CounterexampleCon 0 := by
  rw [hasMFCQ_iff_exists]
  refine ⟨EuclideanSpace.single 1 (-1 : ℝ), fun j _ ↦ ?_⟩
  rw [(hasStrictFDerivAt_prop31CounterexampleCon j).clarkeDirDeriv_eq]
  simp

/-- The horizontal unit vector `e_0 = (1, 0)` belongs to `criticalDirections` at `0` for
`(prop31CounterexampleObj, prop31CounterexampleCon)`. -/
theorem mem_criticalDirections_prop31Counterexample :
    EuclideanSpace.single 0 (1 : ℝ) ∈
      criticalDirections prop31CounterexampleObj prop31CounterexampleCon 0 := by
  rw [mem_criticalDirections_iff, isCriticalDirection_iff]
  refine ⟨fun i ↦ ?_, ⟨0, ?_⟩, fun j _ ↦ ?_⟩
  · rw [(hasStrictFDerivAt_prop31CounterexampleObj i).clarkeDirDeriv_eq]; simp
  · rw [(hasStrictFDerivAt_prop31CounterexampleObj 0).clarkeDirDeriv_eq]; simp
  · rw [(hasStrictFDerivAt_prop31CounterexampleCon j).clarkeDirDeriv_eq]; simp

/-- Along the critical direction `e_0 = (1, 0)`, the Páles–Zeidan second-order upper generalized
directional derivative of `prop31CounterexampleCon · 0` at `0` equals `⊤`. -/
theorem clarkeSecondDirDeriv_prop31Counterexample_eq_top :
    clarkeSecondDirDeriv (fun x ↦ prop31CounterexampleCon x 0) 0
      (EuclideanSpace.single 0 (1 : ℝ)) = ⊤ := by
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ prop31CounterexampleCon x 0
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hu0 : VariationalAnalysis.clarkeDirDeriv F 0 u = 0 := by
    rw [(hasStrictFDerivAt_prop31CounterexampleCon 0).clarkeDirDeriv_eq]; simp [u]
  have hF0 : F 0 = 0 := by simp [F, prop31CounterexampleCon]
  have hge : ∀ M : ℝ, ((M : ℝ) : EReal) ≤ clarkeSecondDirDeriv F 0 u := fun M ↦ by
    let B : ℝ := max M 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    let δ : ℝ := (2 / B) ^ 2
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ((M : ℝ) : EReal) ≤
          (((F (0 + t • u) : EReal) - (F 0 : EReal) -
              (t : EReal) * VariationalAnalysis.clarkeDirDeriv F 0 u) /
            (((1 / 2 : ℝ) * t ^ 2 : ℝ) : EReal)) := by
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ⟨ht_pos, ht_lt⟩
      rw [hF0, hu0, EReal.coe_zero, sub_zero, mul_zero, sub_zero, ← EReal.coe_div,
        EReal.coe_le_coe_iff]
      have hFu : F (0 + t • u) = t * Real.sqrt t := by
        simp [F, u, prop31CounterexampleCon, abs_of_pos ht_pos]
      rw [hFu, le_div_iff₀ (by positivity)]
      have hsqrt_lt : Real.sqrt t ≤ 2 / B :=
        (Real.sqrt_le_sqrt ht_lt.le).trans_eq (Real.sqrt_sq (by positivity))
      have hB_mul : B * ((1 / 2 : ℝ) * t ^ 2) ≤ t * Real.sqrt t := by
        have htsq : t ^ 2 = t * (Real.sqrt t * Real.sqrt t) := by
          rw [Real.mul_self_sqrt ht_pos.le]; ring
        have hmul : B * Real.sqrt t ≤ 2 := (le_div_iff₀' hB_pos).mp hsqrt_lt
        have hprod_nn : 0 ≤ t * Real.sqrt t := by positivity
        calc B * ((1 / 2 : ℝ) * t ^ 2)
            = (1 / 2 : ℝ) * (B * Real.sqrt t) * (t * Real.sqrt t) := by rw [htsq]; ring
          _ ≤ (1 / 2 : ℝ) * 2 * (t * Real.sqrt t) := by nlinarith
          _ = t * Real.sqrt t := by ring
      exact (mul_le_mul_of_nonneg_right (le_max_left M 1) (by positivity)).trans hB_mul
    rw [clarkeSecondDirDeriv_def]
    refine le_of_eq_of_le (Filter.limsup_const (f := 𝓝[>] (0 : ℝ)) ((M : ℝ) : EReal)).symm ?_
    rw [Filter.limsup_eq, Filter.limsup_eq]
    exact sInf_le_sInf fun b hb ↦ (hev.and hb).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2
  change clarkeSecondDirDeriv F 0 u = ⊤
  generalize clarkeSecondDirDeriv F 0 u = z at hge ⊢
  induction z with
  | bot => exact False.elim (EReal.coe_ne_bot 0 (le_bot_iff.mp (hge 0)))
  | top => rfl
  | coe r => linarith [EReal.coe_le_coe_iff.mp (hge (r + 1))]

/-- Along `e_0 = (1, 0)`, the second-order tangent set to `feasibleSet prop31CounterexampleCon` at
`0` is empty. -/
theorem secondOrderTangentSet_prop31Counterexample_eq_empty :
    secondOrderTangentSet (feasibleSet prop31CounterexampleCon) 0
      (EuclideanSpace.single 0 (1 : ℝ)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨t, w, ht_pos, ht0, hw, hmem⟩ := mem_secondOrderTangentSet_iff.mp hv
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hw0 : Tendsto (fun k ↦ w k 0) atTop (𝓝 (v 0)) :=
    ((EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.tendsto v).comp hw
  have hw1 : Tendsto (fun k ↦ w k 1) atTop (𝓝 (v 1)) :=
    ((EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.tendsto v).comp hw
  have hcoef0 : Tendsto (fun k ↦ 1 + (1 / 2 : ℝ) * t k * w k 0) atTop (𝓝 1) := by
    have hprod : Tendsto (fun k ↦ (1 / 2 : ℝ) * t k * w k 0) atTop (𝓝 0) := by
      simpa using (ht0.const_mul (1 / 2 : ℝ)).mul hw0
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hprod
  have hev_half : ∀ᶠ k in atTop, (1 / 2 : ℝ) ≤ t k * (w k 1) ^ 2 := by
    refine (hcoef0.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun k hk ↦ ?_
    have htk : 0 < t k := ht_pos k
    have hfeas : prop31CounterexampleCon (0 + t k • u + ((1 / 2 : ℝ) * t k ^ 2) • w k) 0 ≤ 0 :=
      mem_feasibleSet_iff.mp (hmem k) 0
    have hx0_eq :
        (0 + t k • u + ((1 / 2 : ℝ) * t k ^ 2) • w k) 0 =
          t k * (1 + (1 / 2 : ℝ) * t k * w k 0) := by simp [u]; ring
    have hx1_eq :
        (0 + t k • u + ((1 / 2 : ℝ) * t k ^ 2) • w k) 1 = (1 / 2 : ℝ) * t k ^ 2 * w k 1 := by
      simp [u]
    change (0 + t k • u + ((1 / 2 : ℝ) * t k ^ 2) • w k) 1 +
      |(0 + t k • u + ((1 / 2 : ℝ) * t k ^ 2) • w k) 0| *
        Real.sqrt |(0 + t k • u + ((1 / 2 : ℝ) * t k ^ 2) • w k) 0| ≤ 0 at hfeas
    rw [hx0_eq, hx1_eq] at hfeas
    have hx0_gt : (1 / 2 : ℝ) * t k < t k * (1 + (1 / 2 : ℝ) * t k * w k 0) := by nlinarith
    have hx0_pos : 0 < t k * (1 + (1 / 2 : ℝ) * t k * w k 0) := by linarith
    rw [abs_of_pos hx0_pos] at hfeas
    have hlower :
        ((1 / 2 : ℝ) * t k) * Real.sqrt ((1 / 2 : ℝ) * t k) ≤
          (t k * (1 + (1 / 2 : ℝ) * t k * w k 0)) *
            Real.sqrt (t k * (1 + (1 / 2 : ℝ) * t k * w k 0)) :=
      mul_le_mul hx0_gt.le (Real.sqrt_le_sqrt hx0_gt.le) (Real.sqrt_nonneg _) (by positivity)
    have hbound :
        ((1 / 2 : ℝ) * t k) * Real.sqrt ((1 / 2 : ℝ) * t k) ≤
          ((1 / 2 : ℝ) * t k) * (t k * (-w k 1)) := by linarith
    have hsqrt_le : Real.sqrt ((1 / 2 : ℝ) * t k) ≤ t k * (-w k 1) :=
      le_of_mul_le_mul_left hbound (by positivity)
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hsqrt_le
    rw [Real.mul_self_sqrt (by positivity)] at hsq
    have hprod_le : t k * (1 / 2 : ℝ) ≤ t k * (t k * (w k 1) ^ 2) := by linarith
    exact le_of_mul_le_mul_left hprod_le htk
  have hlim_rhs : Tendsto (fun k ↦ t k * (w k 1) ^ 2) atTop (𝓝 0) := by
    simpa using ht0.mul (hw1.pow 2)
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs hev_half]

/-- Despite `HasMFCQ prop31CounterexampleCon 0`, local Lipschitz continuity of all objectives and
constraints at `0`, global Geoffrion proper efficiency of `0`, and criticality of
`e_0 = (1, 0)`, `HasMFSCQ prop31CounterexampleCon 0 (1, 0)` fails. -/
theorem not_hasMFSCQ_prop31Counterexample :
    ¬ HasMFSCQ prop31CounterexampleCon 0 (EuclideanSpace.single 0 (1 : ℝ)) := by
  rw [hasMFCQ_prop31Counterexample.hasMFSCQ_iff_forall_ne_top
    (fun j _ ↦ isLocallyLipschitzAt_prop31CounterexampleCon j)
    mem_criticalDirections_prop31Counterexample]
  intro hfin
  have hmem : (0 : Fin 1) ∈
      activeDirSet prop31CounterexampleCon 0 (EuclideanSpace.single 0 (1 : ℝ)) := by
    rw [mem_activeDirSet_iff, mem_activeSet_iff]
    refine ⟨by simp [prop31CounterexampleCon], ?_⟩
    rw [(hasStrictFDerivAt_prop31CounterexampleCon 0).clarkeDirDeriv_eq]; simp
  exact hfin 0 hmem clarkeSecondDirDeriv_prop31Counterexample_eq_top

end Prop31Counterexample

end Papers.arxiv_1710_03989
