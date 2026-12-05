module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Harekrishna Das, and
   Nijamuddin Ali, "Study of LG-Holling type III predator-prey model with disease in predator",
   arXiv:1706.09144 (v1, 2017-06-28), https://arxiv.org/abs/1706.09144. Original paper copyright
   (c) 2017 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Leslie–Gower Holling Type-III Eco-Epidemiological Model Formulation

Model formulation, state-space domains, vector field, exact Jacobian matrix, smoothness,
Fréchet differentiability, local Lipschitz regularity, and concrete rational parameter sets for the
three-species Leslie–Gower predator–prey system with Holling type-III functional response and
disease in the predator population (Shaikh, Das, and Ali, `arXiv:1706.09144`, Section 2 and
Table 2).

## Main declarations

* `Papers.arxiv_1706_09144.LeslieGowerParams`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.IsPositive`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.IsBiological`: model parameter record matching Table
  1 and its
  positivity and biological feasibility (`a₃ ≤ a₂`) predicates.
* `Papers.arxiv_1706_09144.nonnegOrthant`, `Papers.arxiv_1706_09144.posOrthant`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.domainStrip`: canonical state-space domains on `Fin 3
  → ℝ`,
  with inclusion, openness, closedness, and membership characterizations.
* `Papers.arxiv_1706_09144.LeslieGowerParams.vectorField`: right-hand side of equations
  `(2.1a)-(2.1c)` on
  `Fin 3 → ℝ`.
* `Papers.arxiv_1706_09144.LeslieGowerParams.jacobian`: exact `3 × 3` Jacobian matrix `(mᵢⱼ)`.
* `Papers.arxiv_1706_09144.LeslieGowerParams.hasFDerivAt_vectorField`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.contDiffAt_vectorField`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.contDiffOn_vectorField`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.continuousOn_vectorField`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.locallyLipschitzOn_vectorField`: differentiability,
  `C^ω`
  smoothness, and local Lipschitzness on `P.domainStrip` whenever `0 < P.k₁`.
* `Papers.arxiv_1706_09144.paramS1`, `Papers.arxiv_1706_09144.paramS2`,
  `Papers.arxiv_1706_09144.paramS3`,
  `Papers.arxiv_1706_09144.paramS4`, `Papers.arxiv_1706_09144.paramGlobalWeighted`,
  `Papers.arxiv_1706_09144.paramGlobalLaSalle`, `Papers.arxiv_1706_09144.paramPersistent`,
  `Papers.arxiv_1706_09144.paramCounterexampleSection5`,
  `Papers.arxiv_1706_09144.paramSection5Witness`: exact rational Table 2
  parameter sets and analytical witness parameter sets with `IsBiological` proofs.

## Source correspondence

Anchored to `AASK_HKD_NA.tex`:
- Section 2 (`\label{model-1}`, `\label{model-4-eq1}`–`\label{model-4-eq3}`, Table 1, L104–157):
  `LeslieGowerParams`, `IsPositive`, `IsBiological`, `nonnegOrthant`, `posOrthant`, `domainStrip`,
  `vectorField`, `jacobian`, and regularity theorems on `domainStrip`.
- Section 7 (Table 2, `\label{LG_typeIII_set of parameters}`, L494–506): `paramS1`, `paramS2`,
  `paramS3`, `paramS4`, alongside concrete witness parameter sets `paramGlobalWeighted`,
  `paramGlobalLaSalle`, and `paramPersistent`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Matrix Set Topology

namespace Papers.arxiv_1706_09144

/-! ### 1. Model Parameters and Positivity Predicates -/

/-- Parameter record for the Leslie–Gower Holling type-III predator–prey model with disease in
predators (Table 1). -/
@[ext]
structure LeslieGowerParams where
  /-- Intrinsic growth rate `a₁` of the prey population. -/
  a₁ : ℝ
  /-- Intrinsic growth rate `a₂` of the susceptible predator population. -/
  a₂ : ℝ
  /-- Intrinsic growth rate `a₃` of the infected predator population. -/
  a₃ : ℝ
  /-- Intra-specific competition rate `b₁` of the prey population. -/
  b₁ : ℝ
  /-- Predation rate `c₁` of the susceptible predator. -/
  c₁ : ℝ
  /-- Death rate `c₂` due to intra-specific competition of susceptible predators. -/
  c₂ : ℝ
  /-- Death rate `c₃` due to intra-specific competition of infected predators. -/
  c₃ : ℝ
  /-- Disease incidence rate `θ`. -/
  theta : ℝ
  /-- Half saturation constant `k₁` of the prey. -/
  k₁ : ℝ
  /-- Measure `k₂` of alternative food for predators. -/
  k₂ : ℝ
  /-- Dimensionless predation reduction factor `p ∈ [0, 1]` for infected predators. -/
  p : ℝ

namespace LeslieGowerParams

/-- Standing parameter positivity and fraction bounds (`0 ≤ c₁`, `0 ≤ p ≤ 1`, and strict
positivity of all remaining demographic, competition, incidence, and saturation constants). -/
def IsPositive (P : LeslieGowerParams) : Prop :=
  0 < P.a₁ ∧ 0 < P.a₂ ∧ 0 < P.a₃ ∧ 0 < P.b₁ ∧ 0 ≤ P.c₁ ∧ 0 < P.c₂ ∧ 0 < P.c₃ ∧
    0 < P.theta ∧ 0 < P.k₁ ∧ 0 < P.k₂ ∧ 0 ≤ P.p ∧ P.p ≤ 1

/-- Definitional equality for `LeslieGowerParams.IsPositive`. -/
theorem isPositive_def (P : LeslieGowerParams) :
    P.IsPositive = (0 < P.a₁ ∧ 0 < P.a₂ ∧ 0 < P.a₃ ∧ 0 < P.b₁ ∧ 0 ≤ P.c₁ ∧ 0 < P.c₂ ∧
      0 < P.c₃ ∧ 0 < P.theta ∧ 0 < P.k₁ ∧ 0 < P.k₂ ∧ 0 ≤ P.p ∧ P.p ≤ 1) := rfl

@[simp, grind =]
theorem isPositive_iff {P : LeslieGowerParams} :
    P.IsPositive ↔ 0 < P.a₁ ∧ 0 < P.a₂ ∧ 0 < P.a₃ ∧ 0 < P.b₁ ∧ 0 ≤ P.c₁ ∧ 0 < P.c₂ ∧
      0 < P.c₃ ∧ 0 < P.theta ∧ 0 < P.k₁ ∧ 0 < P.k₂ ∧ 0 ≤ P.p ∧ P.p ≤ 1 := Iff.rfl

namespace IsPositive

theorem a₁_pos {P : LeslieGowerParams} (h : P.IsPositive) : 0 < P.a₁ := h.1
theorem a₂_pos {P : LeslieGowerParams} (h : P.IsPositive) : 0 < P.a₂ := h.2.1
theorem a₃_pos {P : LeslieGowerParams} (h : P.IsPositive) : 0 < P.a₃ := h.2.2.1
theorem b₁_pos {P : LeslieGowerParams} (h : P.IsPositive) : 0 < P.b₁ := h.2.2.2.1
theorem c₁_nonneg {P : LeslieGowerParams} (h : P.IsPositive) : 0 ≤ P.c₁ := h.2.2.2.2.1
theorem c₂_pos {P : LeslieGowerParams} (h : P.IsPositive) : 0 < P.c₂ := h.2.2.2.2.2.1
theorem c₃_pos {P : LeslieGowerParams} (h : P.IsPositive) : 0 < P.c₃ := h.2.2.2.2.2.2.1
theorem theta_pos {P : LeslieGowerParams} (h : P.IsPositive) : 0 < P.theta := h.2.2.2.2.2.2.2.1
theorem k₁_pos {P : LeslieGowerParams} (h : P.IsPositive) : 0 < P.k₁ := h.2.2.2.2.2.2.2.2.1
theorem k₂_pos {P : LeslieGowerParams} (h : P.IsPositive) : 0 < P.k₂ := h.2.2.2.2.2.2.2.2.2.1
theorem p_nonneg {P : LeslieGowerParams} (h : P.IsPositive) : 0 ≤ P.p := h.2.2.2.2.2.2.2.2.2.2.1
theorem p_le_one {P : LeslieGowerParams} (h : P.IsPositive) : P.p ≤ 1 := h.2.2.2.2.2.2.2.2.2.2.2

end IsPositive

/-- Biological parameter regime: `P.IsPositive` together with `P.a₃ ≤ P.a₂` (the growth rate of
infected predators does not exceed that of susceptible predators). -/
def IsBiological (P : LeslieGowerParams) : Prop :=
  P.IsPositive ∧ P.a₃ ≤ P.a₂

/-- Definitional equality for `LeslieGowerParams.IsBiological`. -/
theorem isBiological_def (P : LeslieGowerParams) :
    P.IsBiological = (P.IsPositive ∧ P.a₃ ≤ P.a₂) := rfl

@[simp, grind =]
theorem isBiological_iff {P : LeslieGowerParams} :
    P.IsBiological ↔ P.IsPositive ∧ P.a₃ ≤ P.a₂ := Iff.rfl

namespace IsBiological

theorem isPositive {P : LeslieGowerParams} (h : P.IsBiological) : P.IsPositive := h.1
theorem a₃_le_a₂ {P : LeslieGowerParams} (h : P.IsBiological) : P.a₃ ≤ P.a₂ := h.2
theorem a₁_pos {P : LeslieGowerParams} (h : P.IsBiological) : 0 < P.a₁ := h.1.a₁_pos
theorem a₂_pos {P : LeslieGowerParams} (h : P.IsBiological) : 0 < P.a₂ := h.1.a₂_pos
theorem a₃_pos {P : LeslieGowerParams} (h : P.IsBiological) : 0 < P.a₃ := h.1.a₃_pos
theorem b₁_pos {P : LeslieGowerParams} (h : P.IsBiological) : 0 < P.b₁ := h.1.b₁_pos
theorem c₁_nonneg {P : LeslieGowerParams} (h : P.IsBiological) : 0 ≤ P.c₁ := h.1.c₁_nonneg
theorem c₂_pos {P : LeslieGowerParams} (h : P.IsBiological) : 0 < P.c₂ := h.1.c₂_pos
theorem c₃_pos {P : LeslieGowerParams} (h : P.IsBiological) : 0 < P.c₃ := h.1.c₃_pos
theorem theta_pos {P : LeslieGowerParams} (h : P.IsBiological) : 0 < P.theta := h.1.theta_pos
theorem k₁_pos {P : LeslieGowerParams} (h : P.IsBiological) : 0 < P.k₁ := h.1.k₁_pos
theorem k₂_pos {P : LeslieGowerParams} (h : P.IsBiological) : 0 < P.k₂ := h.1.k₂_pos
theorem p_nonneg {P : LeslieGowerParams} (h : P.IsBiological) : 0 ≤ P.p := h.1.p_nonneg
theorem p_le_one {P : LeslieGowerParams} (h : P.IsBiological) : P.p ≤ 1 := h.1.p_le_one

end IsBiological

end LeslieGowerParams

/-! ### 2. State Space Regions on `Fin 3 → ℝ` -/

/-- The nonnegative orthant `{s : Fin 3 → ℝ | ∀ i, 0 ≤ s i}` of biologically feasible population
states. -/
def nonnegOrthant : Set (Fin 3 → ℝ) := {s | ∀ i, 0 ≤ s i}

/-- Definitional equality for `Papers.arxiv_1706_09144.nonnegOrthant`. -/
theorem nonnegOrthant_def : nonnegOrthant = {s : Fin 3 → ℝ | ∀ i, 0 ≤ s i} := rfl

@[simp, grind =]
theorem mem_nonnegOrthant_iff {s : Fin 3 → ℝ} : s ∈ nonnegOrthant ↔ ∀ i, 0 ≤ s i := Iff.rfl

/-- The origin lies in `Papers.arxiv_1706_09144.nonnegOrthant`. -/
theorem zero_mem_nonnegOrthant : (0 : Fin 3 → ℝ) ∈ nonnegOrthant := fun _ ↦ le_rfl

/-- The nonnegative orthant is closed in `Fin 3 → ℝ`. -/
theorem isClosed_nonnegOrthant : IsClosed nonnegOrthant := by
  have heq : nonnegOrthant = ⋂ i : Fin 3, (fun s : Fin 3 → ℝ ↦ s i) ⁻¹' Ici 0 := by
    ext s; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)

/-- The strictly positive orthant `{s : Fin 3 → ℝ | ∀ i, 0 < s i}` of interior population
states. -/
def posOrthant : Set (Fin 3 → ℝ) := {s | ∀ i, 0 < s i}

/-- Definitional equality for `Papers.arxiv_1706_09144.posOrthant`. -/
theorem posOrthant_def : posOrthant = {s : Fin 3 → ℝ | ∀ i, 0 < s i} := rfl

@[simp, grind =]
theorem mem_posOrthant_iff {s : Fin 3 → ℝ} : s ∈ posOrthant ↔ ∀ i, 0 < s i := Iff.rfl

/-- Every point of `Papers.arxiv_1706_09144.posOrthant` belongs to
`Papers.arxiv_1706_09144.nonnegOrthant`. -/
theorem posOrthant_subset_nonnegOrthant : posOrthant ⊆ nonnegOrthant :=
  fun _ hs i ↦ (hs i).le

/-- The positive orthant is open in `Fin 3 → ℝ`. -/
theorem isOpen_posOrthant : IsOpen posOrthant := by
  have heq : posOrthant = ⋂ i : Fin 3, (fun s : Fin 3 → ℝ ↦ s i) ⁻¹' Ioi 0 := by
    ext s; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)

namespace LeslieGowerParams

/-- The open half-space strip `{s : Fin 3 → ℝ | -P.k₂ < s 0}` on which `P.k₂ + s 0 > 0`. -/
def domainStrip (P : LeslieGowerParams) : Set (Fin 3 → ℝ) := {s | -P.k₂ < s 0}

/-- Definitional equality for `LeslieGowerParams.domainStrip`. -/
theorem domainStrip_def (P : LeslieGowerParams) :
    P.domainStrip = {s : Fin 3 → ℝ | -P.k₂ < s 0} := rfl

@[simp, grind =]
theorem mem_domainStrip_iff {P : LeslieGowerParams} {s : Fin 3 → ℝ} :
    s ∈ P.domainStrip ↔ -P.k₂ < s 0 := Iff.rfl

/-- Whenever `0 < P.k₂`, the nonnegative orthant is contained in `P.domainStrip`. -/
theorem nonnegOrthant_subset_domainStrip (P : LeslieGowerParams) (hk₂ : 0 < P.k₂) :
    nonnegOrthant ⊆ P.domainStrip :=
  fun _ hs ↦ lt_of_lt_of_le (neg_lt_zero.mpr hk₂) (hs 0)

/-- Whenever `0 < P.k₂`, the positive orthant is contained in `P.domainStrip`. -/
theorem posOrthant_subset_domainStrip (P : LeslieGowerParams) (hk₂ : 0 < P.k₂) :
    posOrthant ⊆ P.domainStrip :=
  posOrthant_subset_nonnegOrthant.trans (P.nonnegOrthant_subset_domainStrip hk₂)

/-- `P.domainStrip` is open in `Fin 3 → ℝ`. -/
theorem isOpen_domainStrip (P : LeslieGowerParams) : IsOpen P.domainStrip :=
  isOpen_lt continuous_const (continuous_apply 0)

/-- For `s ∈ P.domainStrip`, the Leslie–Gower denominator `P.k₂ + s 0` is strictly positive. -/
theorem k₂_add_pos_of_mem_domainStrip {P : LeslieGowerParams} {s : Fin 3 → ℝ}
    (hs : s ∈ P.domainStrip) : 0 < P.k₂ + s 0 := by
  rw [mem_domainStrip_iff] at hs
  linarith

/-- Whenever `0 < P.k₁`, the Holling type-III denominator `P.k₁ + x ^ 2` is strictly positive. -/
theorem k₁_add_sq_pos {P : LeslieGowerParams} (hk₁ : 0 < P.k₁) (x : ℝ) : 0 < P.k₁ + x ^ 2 :=
  add_pos_of_pos_of_nonneg hk₁ (sq_nonneg x)

/-! ### 3. Vector Field `(2.1a)-(2.1c)` -/

/-- Right-hand side vector field of the Leslie–Gower Holling type-III eco-epidemiological system
`(2.1a)-(2.1c)` on `Fin 3 → ℝ`, with state coordinates `(x, y, z) = (s 0, s 1, s 2)`. -/
noncomputable def vectorField (P : LeslieGowerParams) (s : Fin 3 → ℝ) : Fin 3 → ℝ := fun i ↦
  match i with
  | 0 => P.a₁ * s 0 - P.b₁ * s 0 ^ 2 - P.c₁ * s 0 ^ 2 * s 1 / (P.k₁ + s 0 ^ 2) -
      P.p * P.c₁ * s 0 ^ 2 * s 2 / (P.k₁ + s 0 ^ 2)
  | 1 => P.a₂ * s 1 - P.c₂ * s 1 * (s 1 + s 2) / (P.k₂ + s 0) - P.theta * s 1 * s 2
  | 2 => P.theta * s 1 * s 2 + P.a₃ * s 2 - P.c₃ * s 2 * (s 1 + s 2) / (P.k₂ + s 0)

/-- Definitional equality for `LeslieGowerParams.vectorField`. -/
theorem vectorField_def (P : LeslieGowerParams) (s : Fin 3 → ℝ) :
    P.vectorField s = fun i ↦
      match i with
      | 0 => P.a₁ * s 0 - P.b₁ * s 0 ^ 2 - P.c₁ * s 0 ^ 2 * s 1 / (P.k₁ + s 0 ^ 2) -
          P.p * P.c₁ * s 0 ^ 2 * s 2 / (P.k₁ + s 0 ^ 2)
      | 1 => P.a₂ * s 1 - P.c₂ * s 1 * (s 1 + s 2) / (P.k₂ + s 0) - P.theta * s 1 * s 2
      | 2 => P.theta * s 1 * s 2 + P.a₃ * s 2 - P.c₃ * s 2 * (s 1 + s 2) / (P.k₂ + s 0) :=
  rfl

@[simp, grind =]
theorem vectorField_apply_zero (P : LeslieGowerParams) (s : Fin 3 → ℝ) :
    P.vectorField s 0 = P.a₁ * s 0 - P.b₁ * s 0 ^ 2 -
      P.c₁ * s 0 ^ 2 * s 1 / (P.k₁ + s 0 ^ 2) -
      P.p * P.c₁ * s 0 ^ 2 * s 2 / (P.k₁ + s 0 ^ 2) := rfl

@[simp, grind =]
theorem vectorField_apply_one (P : LeslieGowerParams) (s : Fin 3 → ℝ) :
    P.vectorField s 1 =
      P.a₂ * s 1 - P.c₂ * s 1 * (s 1 + s 2) / (P.k₂ + s 0) - P.theta * s 1 * s 2 := rfl

@[simp, grind =]
theorem vectorField_apply_two (P : LeslieGowerParams) (s : Fin 3 → ℝ) :
    P.vectorField s 2 =
      P.theta * s 1 * s 2 + P.a₃ * s 2 - P.c₃ * s 2 * (s 1 + s 2) / (P.k₂ + s 0) := rfl

/-! ### 4. Exact Jacobian Matrix -/

/-- Exact `3 × 3` Jacobian matrix `J = (mᵢⱼ)` of the system `(2.1a)-(2.1c)` at state `s`. -/
noncomputable def jacobian (P : LeslieGowerParams) (s : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => P.a₁ - 2 * P.b₁ * s 0 - 2 * P.c₁ * s 0 * s 1 / (s 0 ^ 2 + P.k₁) +
        2 * P.c₁ * s 0 ^ 3 * s 1 / (s 0 ^ 2 + P.k₁) ^ 2 -
        2 * P.p * P.c₁ * s 0 * s 2 / (s 0 ^ 2 + P.k₁) +
        2 * P.p * P.c₁ * s 0 ^ 3 * s 2 / (s 0 ^ 2 + P.k₁) ^ 2
    | 0, 1 => -(P.c₁ * s 0 ^ 2 / (s 0 ^ 2 + P.k₁))
    | 0, 2 => -(P.p * P.c₁ * s 0 ^ 2 / (s 0 ^ 2 + P.k₁))
    | 1, 0 => P.c₂ * s 1 * (s 1 + s 2) / (s 0 + P.k₂) ^ 2
    | 1, 1 => P.a₂ - P.c₂ * (2 * s 1 + s 2) / (s 0 + P.k₂) - P.theta * s 2
    | 1, 2 => -(P.c₂ * s 1 / (s 0 + P.k₂)) - P.theta * s 1
    | 2, 0 => P.c₃ * s 2 * (s 1 + s 2) / (s 0 + P.k₂) ^ 2
    | 2, 1 => P.theta * s 2 - P.c₃ * s 2 / (s 0 + P.k₂)
    | 2, 2 => P.theta * s 1 + P.a₃ - P.c₃ * (s 1 + 2 * s 2) / (s 0 + P.k₂)

/-- Definitional equality for `LeslieGowerParams.jacobian`. -/
theorem jacobian_def (P : LeslieGowerParams) (s : Fin 3 → ℝ) :
    P.jacobian s = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => P.a₁ - 2 * P.b₁ * s 0 - 2 * P.c₁ * s 0 * s 1 / (s 0 ^ 2 + P.k₁) +
          2 * P.c₁ * s 0 ^ 3 * s 1 / (s 0 ^ 2 + P.k₁) ^ 2 -
          2 * P.p * P.c₁ * s 0 * s 2 / (s 0 ^ 2 + P.k₁) +
          2 * P.p * P.c₁ * s 0 ^ 3 * s 2 / (s 0 ^ 2 + P.k₁) ^ 2
      | 0, 1 => -(P.c₁ * s 0 ^ 2 / (s 0 ^ 2 + P.k₁))
      | 0, 2 => -(P.p * P.c₁ * s 0 ^ 2 / (s 0 ^ 2 + P.k₁))
      | 1, 0 => P.c₂ * s 1 * (s 1 + s 2) / (s 0 + P.k₂) ^ 2
      | 1, 1 => P.a₂ - P.c₂ * (2 * s 1 + s 2) / (s 0 + P.k₂) - P.theta * s 2
      | 1, 2 => -(P.c₂ * s 1 / (s 0 + P.k₂)) - P.theta * s 1
      | 2, 0 => P.c₃ * s 2 * (s 1 + s 2) / (s 0 + P.k₂) ^ 2
      | 2, 1 => P.theta * s 2 - P.c₃ * s 2 / (s 0 + P.k₂)
      | 2, 2 => P.theta * s 1 + P.a₃ - P.c₃ * (s 1 + 2 * s 2) / (s 0 + P.k₂) := rfl

@[simp, grind =]
theorem jacobian_apply_zero_zero (P : LeslieGowerParams) (s : Fin 3 → ℝ) :
    P.jacobian s 0 0 = P.a₁ - 2 * P.b₁ * s 0 - 2 * P.c₁ * s 0 * s 1 / (s 0 ^ 2 + P.k₁) +
      2 * P.c₁ * s 0 ^ 3 * s 1 / (s 0 ^ 2 + P.k₁) ^ 2 -
      2 * P.p * P.c₁ * s 0 * s 2 / (s 0 ^ 2 + P.k₁) +
      2 * P.p * P.c₁ * s 0 ^ 3 * s 2 / (s 0 ^ 2 + P.k₁) ^ 2 := rfl

@[simp, grind =]
theorem jacobian_apply_zero_one (P : LeslieGowerParams) (s : Fin 3 → ℝ) :
    P.jacobian s 0 1 = -(P.c₁ * s 0 ^ 2 / (s 0 ^ 2 + P.k₁)) := rfl

@[simp, grind =]
theorem jacobian_apply_zero_two (P : LeslieGowerParams) (s : Fin 3 → ℝ) :
    P.jacobian s 0 2 = -(P.p * P.c₁ * s 0 ^ 2 / (s 0 ^ 2 + P.k₁)) := rfl

@[simp, grind =]
theorem jacobian_apply_one_zero (P : LeslieGowerParams) (s : Fin 3 → ℝ) :
    P.jacobian s 1 0 = P.c₂ * s 1 * (s 1 + s 2) / (s 0 + P.k₂) ^ 2 := rfl

@[simp, grind =]
theorem jacobian_apply_one_one (P : LeslieGowerParams) (s : Fin 3 → ℝ) :
    P.jacobian s 1 1 = P.a₂ - P.c₂ * (2 * s 1 + s 2) / (s 0 + P.k₂) - P.theta * s 2 := rfl

@[simp, grind =]
theorem jacobian_apply_one_two (P : LeslieGowerParams) (s : Fin 3 → ℝ) :
    P.jacobian s 1 2 = -(P.c₂ * s 1 / (s 0 + P.k₂)) - P.theta * s 1 := rfl

@[simp, grind =]
theorem jacobian_apply_two_zero (P : LeslieGowerParams) (s : Fin 3 → ℝ) :
    P.jacobian s 2 0 = P.c₃ * s 2 * (s 1 + s 2) / (s 0 + P.k₂) ^ 2 := rfl

@[simp, grind =]
theorem jacobian_apply_two_one (P : LeslieGowerParams) (s : Fin 3 → ℝ) :
    P.jacobian s 2 1 = P.theta * s 2 - P.c₃ * s 2 / (s 0 + P.k₂) := rfl

@[simp, grind =]
theorem jacobian_apply_two_two (P : LeslieGowerParams) (s : Fin 3 → ℝ) :
    P.jacobian s 2 2 = P.theta * s 1 + P.a₃ - P.c₃ * (s 1 + 2 * s 2) / (s 0 + P.k₂) := rfl

/-! ### 5. Smoothness, Fréchet Derivative, and Local Lipschitz Regularity -/

private lemma hasFDerivAt_fun_div {f g : (Fin 3 → ℝ) → ℝ} {f' g' : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {s : Fin 3 → ℝ} (hf : HasFDerivAt f f' s) (hg : HasFDerivAt g g' s) (hg₀ : g s ≠ 0) :
    HasFDerivAt (fun x ↦ f x / g x) ((1 / g s) • f' - (f s / g s ^ 2) • g') s := by
  have hinv : HasFDerivAt (fun x ↦ (g x)⁻¹) ((-(g s ^ 2)⁻¹) • g') s := by
    refine ((hasFDerivAt_inv hg₀).comp s hg).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, smul_eq_mul]
    ring
  simpa only [div_eq_mul_inv] using (hf.fun_mul hinv).congr_fderiv (by
    ext v
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring)

private lemma hasFDerivAt_vectorField_zero (P : LeslieGowerParams) (hk₁ : 0 < P.k₁)
    (s : Fin 3 → ℝ) :
    HasFDerivAt (fun x ↦ P.vectorField x 0)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).comp
        (LinearMap.toContinuousLinearMap (P.jacobian s).mulVecLin)) s := by
  let hx (i : Fin 3) := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 ↦ ℝ) i s
  have hx0sq := (hx 0).pow 2
  have hden := (hasFDerivAt_const P.k₁ s).fun_add hx0sq
  have hden_ne : P.k₁ + s 0 ^ 2 ≠ 0 := (P.k₁_add_sq_pos hk₁ (s 0)).ne'
  have hnum1 := (hx0sq.const_mul P.c₁).fun_mul (hx 1)
  have hnum2 := (hx0sq.const_mul (P.p * P.c₁)).fun_mul (hx 2)
  have hq1 := hasFDerivAt_fun_div hnum1 hden hden_ne
  have hq2 := hasFDerivAt_fun_div hnum2 hden hden_ne
  have hpoly := ((hx 0).const_mul P.a₁).fun_sub (hx0sq.const_mul P.b₁)
  refine ((hpoly.fun_sub hq1).fun_sub hq2).congr_fderiv ?_
  ext v
  simp only [sub_apply, add_apply, smul_apply, zero_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, jacobian_apply_zero_zero, jacobian_apply_zero_one,
    jacobian_apply_zero_two, smul_eq_mul, nsmul_eq_mul]
  have hden_ne' : s 0 ^ 2 + P.k₁ ≠ 0 := by rw [add_comm]; exact hden_ne
  field_simp [hden_ne, hden_ne']
  ring

private lemma hasFDerivAt_vectorField_one (P : LeslieGowerParams) {s : Fin 3 → ℝ}
    (hs : s ∈ P.domainStrip) :
    HasFDerivAt (fun x ↦ P.vectorField x 1)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).comp
        (LinearMap.toContinuousLinearMap (P.jacobian s).mulVecLin)) s := by
  let hx (i : Fin 3) := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 ↦ ℝ) i s
  have hden := (hasFDerivAt_const P.k₂ s).fun_add (hx 0)
  have hden_ne : P.k₂ + s 0 ≠ 0 := (P.k₂_add_pos_of_mem_domainStrip hs).ne'
  have hnum := ((hx 1).const_mul P.c₂).fun_mul ((hx 1).fun_add (hx 2))
  have hq := hasFDerivAt_fun_div hnum hden hden_ne
  have hlin := (hx 1).const_mul P.a₂
  have hcross := ((hx 1).const_mul P.theta).fun_mul (hx 2)
  refine ((hlin.fun_sub hq).fun_sub hcross).congr_fderiv ?_
  ext v
  simp only [sub_apply, add_apply, smul_apply, zero_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, jacobian_apply_one_zero, jacobian_apply_one_one,
    jacobian_apply_one_two, smul_eq_mul]
  have hden_ne' : s 0 + P.k₂ ≠ 0 := by rw [add_comm]; exact hden_ne
  field_simp [hden_ne, hden_ne']
  ring

private lemma hasFDerivAt_vectorField_two (P : LeslieGowerParams) {s : Fin 3 → ℝ}
    (hs : s ∈ P.domainStrip) :
    HasFDerivAt (fun x ↦ P.vectorField x 2)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).comp
        (LinearMap.toContinuousLinearMap (P.jacobian s).mulVecLin)) s := by
  let hx (i : Fin 3) := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 ↦ ℝ) i s
  have hden := (hasFDerivAt_const P.k₂ s).fun_add (hx 0)
  have hden_ne : P.k₂ + s 0 ≠ 0 := (P.k₂_add_pos_of_mem_domainStrip hs).ne'
  have hnum := ((hx 2).const_mul P.c₃).fun_mul ((hx 1).fun_add (hx 2))
  have hq := hasFDerivAt_fun_div hnum hden hden_ne
  have hcross := ((hx 1).const_mul P.theta).fun_mul (hx 2)
  have hlin := (hx 2).const_mul P.a₃
  refine ((hcross.fun_add hlin).fun_sub hq).congr_fderiv ?_
  ext v
  simp only [sub_apply, add_apply, smul_apply, zero_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, jacobian_apply_two_zero, jacobian_apply_two_one,
    jacobian_apply_two_two, smul_eq_mul]
  have hden_ne' : s 0 + P.k₂ ≠ 0 := by rw [add_comm]; exact hden_ne
  field_simp [hden_ne, hden_ne']
  ring

/-- **Fréchet differentiability of `P.vectorField` on `P.domainStrip`**: whenever `0 < P.k₁` and
`s ∈ P.domainStrip`, the vector field `P.vectorField` is Fréchet differentiable at `s` with
derivative given by `LinearMap.toContinuousLinearMap (P.jacobian s).mulVecLin`. -/
theorem hasFDerivAt_vectorField (P : LeslieGowerParams) (hk₁ : 0 < P.k₁) {s : Fin 3 → ℝ}
    (hs : s ∈ P.domainStrip) :
    HasFDerivAt P.vectorField (LinearMap.toContinuousLinearMap (P.jacobian s).mulVecLin) s := by
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · exact hasFDerivAt_vectorField_zero P hk₁ s
  · exact hasFDerivAt_vectorField_one P hs
  · exact hasFDerivAt_vectorField_two P hs

/-- **Arbitrary-order smoothness at a point**: whenever `0 < P.k₁` and `s ∈ P.domainStrip`,
`P.vectorField` is `C^n` (including analytic `C^ω`, `n = ⊤`) at `s` for every
`n : WithTop ℕ∞`. -/
theorem contDiffAt_vectorField (P : LeslieGowerParams) (hk₁ : 0 < P.k₁) {s : Fin 3 → ℝ}
    (hs : s ∈ P.domainStrip) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n P.vectorField s := by
  refine contDiffAt_pi' fun i ↦ ?_
  have hx0 : ContDiffAt ℝ n (fun x : Fin 3 → ℝ ↦ x 0) s :=
    contDiffAt_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0 s
  have hx1 : ContDiffAt ℝ n (fun x : Fin 3 → ℝ ↦ x 1) s :=
    contDiffAt_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1 s
  have hx2 : ContDiffAt ℝ n (fun x : Fin 3 → ℝ ↦ x 2) s :=
    contDiffAt_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2 s
  have hden₁ : ContDiffAt ℝ n (fun x : Fin 3 → ℝ ↦ P.k₁ + x 0 ^ 2) s :=
    contDiffAt_const.add (hx0.pow 2)
  have hden₁_ne : P.k₁ + s 0 ^ 2 ≠ 0 := (P.k₁_add_sq_pos hk₁ (s 0)).ne'
  have hden₂ : ContDiffAt ℝ n (fun x : Fin 3 → ℝ ↦ P.k₂ + x 0) s := contDiffAt_const.add hx0
  have hden₂_ne : P.k₂ + s 0 ≠ 0 := (P.k₂_add_pos_of_mem_domainStrip hs).ne'
  fin_cases i
  · exact (((contDiffAt_const.mul hx0).sub (contDiffAt_const.mul (hx0.pow 2))).sub
      (((contDiffAt_const.mul (hx0.pow 2)).mul hx1).fun_div hden₁ hden₁_ne)).sub
      (((contDiffAt_const.mul (hx0.pow 2)).mul hx2).fun_div hden₁ hden₁_ne)
  · exact ((contDiffAt_const.mul hx1).sub
      (((contDiffAt_const.mul hx1).mul (hx1.add hx2)).fun_div hden₂ hden₂_ne)).sub
      ((contDiffAt_const.mul hx1).mul hx2)
  · exact (((contDiffAt_const.mul hx1).mul hx2).add (contDiffAt_const.mul hx2)).sub
      (((contDiffAt_const.mul hx2).mul (hx1.add hx2)).fun_div hden₂ hden₂_ne)

/-- Whenever `0 < P.k₁`, `P.vectorField` is `C^ω` (`ContDiffOn ℝ ⊤`) on `P.domainStrip`. -/
theorem contDiffOn_vectorField (P : LeslieGowerParams) (hk₁ : 0 < P.k₁) :
    ContDiffOn ℝ ⊤ P.vectorField P.domainStrip :=
  fun _ hs ↦ (P.contDiffAt_vectorField hk₁ hs ⊤).contDiffWithinAt

/-- Whenever `0 < P.k₁`, `P.vectorField` is continuous on `P.domainStrip`. -/
theorem continuousOn_vectorField (P : LeslieGowerParams) (hk₁ : 0 < P.k₁) :
    ContinuousOn P.vectorField P.domainStrip :=
  (P.contDiffOn_vectorField hk₁).continuousOn

/-- Whenever `0 < P.k₁`, `P.vectorField` is locally Lipschitz on `P.domainStrip`. -/
theorem locallyLipschitzOn_vectorField (P : LeslieGowerParams) (hk₁ : 0 < P.k₁) :
    LocallyLipschitzOn P.domainStrip P.vectorField := fun _ hs ↦ by
  obtain ⟨K, t, ht, hlip⟩ := (P.contDiffAt_vectorField hk₁ hs 1).exists_lipschitzOnWith
  exact ⟨K, t, nhdsWithin_le_nhds ht, hlip⟩

end LeslieGowerParams

/-! ### 6. Concrete Parameter Sets and Exact Rational Witnesses -/

/-- Parameter set `S₁` from Table 2 (`a₁ = 4.5`, `a₂ = 3.8`, `a₃ = 0.005`, `b₁ = 0.075`,
`k₁ = 100`, `k₂ = 160`, `c₁ = 2.8`, `c₂ = 1.97`, `c₃ = 1.95`, `θ = 0.0937`, `p = 0.047`). -/
noncomputable def paramS1 : LeslieGowerParams where
  a₁ := 9 / 2
  a₂ := 19 / 5
  a₃ := 1 / 200
  b₁ := 3 / 40
  c₁ := 14 / 5
  c₂ := 197 / 100
  c₃ := 39 / 20
  theta := 937 / 10000
  k₁ := 100
  k₂ := 160
  p := 47 / 1000

theorem paramS1_def :
    paramS1 = ⟨9 / 2, 19 / 5, 1 / 200, 3 / 40, 14 / 5, 197 / 100, 39 / 20, 937 / 10000,
      100, 160, 47 / 1000⟩ := rfl

@[simp, grind =] theorem paramS1_a₁ : paramS1.a₁ = 9 / 2 := rfl
@[simp, grind =] theorem paramS1_a₂ : paramS1.a₂ = 19 / 5 := rfl
@[simp, grind =] theorem paramS1_a₃ : paramS1.a₃ = 1 / 200 := rfl
@[simp, grind =] theorem paramS1_b₁ : paramS1.b₁ = 3 / 40 := rfl
@[simp, grind =] theorem paramS1_c₁ : paramS1.c₁ = 14 / 5 := rfl
@[simp, grind =] theorem paramS1_c₂ : paramS1.c₂ = 197 / 100 := rfl
@[simp, grind =] theorem paramS1_c₃ : paramS1.c₃ = 39 / 20 := rfl
@[simp, grind =] theorem paramS1_theta : paramS1.theta = 937 / 10000 := rfl
@[simp, grind =] theorem paramS1_k₁ : paramS1.k₁ = 100 := rfl
@[simp, grind =] theorem paramS1_k₂ : paramS1.k₂ = 160 := rfl
@[simp, grind =] theorem paramS1_p : paramS1.p = 47 / 1000 := rfl

/-- Parameter set `S₂` from Table 2 (`a₁ = 4.5`, `a₂ = 3.8`, `a₃ = 0.005`, `b₁ = 0.075`,
`k₁ = 100`, `k₂ = 20`, `c₁ = 2.8`, `c₂ = 1.97`, `c₃ = 0.005`, `θ = 0.0937`, `p = 0.047`). -/
noncomputable def paramS2 : LeslieGowerParams where
  a₁ := 9 / 2
  a₂ := 19 / 5
  a₃ := 1 / 200
  b₁ := 3 / 40
  c₁ := 14 / 5
  c₂ := 197 / 100
  c₃ := 1 / 200
  theta := 937 / 10000
  k₁ := 100
  k₂ := 20
  p := 47 / 1000

theorem paramS2_def :
    paramS2 = ⟨9 / 2, 19 / 5, 1 / 200, 3 / 40, 14 / 5, 197 / 100, 1 / 200, 937 / 10000,
      100, 20, 47 / 1000⟩ := rfl

@[simp, grind =] theorem paramS2_a₁ : paramS2.a₁ = 9 / 2 := rfl
@[simp, grind =] theorem paramS2_a₂ : paramS2.a₂ = 19 / 5 := rfl
@[simp, grind =] theorem paramS2_a₃ : paramS2.a₃ = 1 / 200 := rfl
@[simp, grind =] theorem paramS2_b₁ : paramS2.b₁ = 3 / 40 := rfl
@[simp, grind =] theorem paramS2_c₁ : paramS2.c₁ = 14 / 5 := rfl
@[simp, grind =] theorem paramS2_c₂ : paramS2.c₂ = 197 / 100 := rfl
@[simp, grind =] theorem paramS2_c₃ : paramS2.c₃ = 1 / 200 := rfl
@[simp, grind =] theorem paramS2_theta : paramS2.theta = 937 / 10000 := rfl
@[simp, grind =] theorem paramS2_k₁ : paramS2.k₁ = 100 := rfl
@[simp, grind =] theorem paramS2_k₂ : paramS2.k₂ = 20 := rfl
@[simp, grind =] theorem paramS2_p : paramS2.p = 47 / 1000 := rfl

/-- Parameter set `S₃` from Table 2 (`a₁ = 5.0`, `a₂ = 7.8`, `a₃ = 1.5`, `b₁ = 0.0005`,
`k₁ = 50`, `k₂ = 55`, `c₁ = 1.7`, `c₂ = 1.05`, `c₃ = 1.0`, `θ = 0.0217`, `p = 0.73`). -/
noncomputable def paramS3 : LeslieGowerParams where
  a₁ := 5
  a₂ := 39 / 5
  a₃ := 3 / 2
  b₁ := 1 / 2000
  c₁ := 17 / 10
  c₂ := 21 / 20
  c₃ := 1
  theta := 217 / 10000
  k₁ := 50
  k₂ := 55
  p := 73 / 100

theorem paramS3_def :
    paramS3 = ⟨5, 39 / 5, 3 / 2, 1 / 2000, 17 / 10, 21 / 20, 1, 217 / 10000,
      50, 55, 73 / 100⟩ := rfl

@[simp, grind =] theorem paramS3_a₁ : paramS3.a₁ = 5 := rfl
@[simp, grind =] theorem paramS3_a₂ : paramS3.a₂ = 39 / 5 := rfl
@[simp, grind =] theorem paramS3_a₃ : paramS3.a₃ = 3 / 2 := rfl
@[simp, grind =] theorem paramS3_b₁ : paramS3.b₁ = 1 / 2000 := rfl
@[simp, grind =] theorem paramS3_c₁ : paramS3.c₁ = 17 / 10 := rfl
@[simp, grind =] theorem paramS3_c₂ : paramS3.c₂ = 21 / 20 := rfl
@[simp, grind =] theorem paramS3_c₃ : paramS3.c₃ = 1 := rfl
@[simp, grind =] theorem paramS3_theta : paramS3.theta = 217 / 10000 := rfl
@[simp, grind =] theorem paramS3_k₁ : paramS3.k₁ = 50 := rfl
@[simp, grind =] theorem paramS3_k₂ : paramS3.k₂ = 55 := rfl
@[simp, grind =] theorem paramS3_p : paramS3.p = 73 / 100 := rfl

/-- Parameter set `S₄` from Table 2 (`a₁ = 4.0`, `a₂ = 6.0`, `a₃ = 0.05`, `b₁ = 0.005`,
`k₁ = 100`, `k₂ = 200`, `c₁ = 0.08`, `c₂ = 0.7`, `c₃ = 0.50`, `θ = 0.002537`, `p = 0.93`). -/
noncomputable def paramS4 : LeslieGowerParams where
  a₁ := 4
  a₂ := 6
  a₃ := 1 / 20
  b₁ := 1 / 200
  c₁ := 2 / 25
  c₂ := 7 / 10
  c₃ := 1 / 2
  theta := 2537 / 1000000
  k₁ := 100
  k₂ := 200
  p := 93 / 100

theorem paramS4_def :
    paramS4 = ⟨4, 6, 1 / 20, 1 / 200, 2 / 25, 7 / 10, 1 / 2, 2537 / 1000000,
      100, 200, 93 / 100⟩ := rfl

@[simp, grind =] theorem paramS4_a₁ : paramS4.a₁ = 4 := rfl
@[simp, grind =] theorem paramS4_a₂ : paramS4.a₂ = 6 := rfl
@[simp, grind =] theorem paramS4_a₃ : paramS4.a₃ = 1 / 20 := rfl
@[simp, grind =] theorem paramS4_b₁ : paramS4.b₁ = 1 / 200 := rfl
@[simp, grind =] theorem paramS4_c₁ : paramS4.c₁ = 2 / 25 := rfl
@[simp, grind =] theorem paramS4_c₂ : paramS4.c₂ = 7 / 10 := rfl
@[simp, grind =] theorem paramS4_c₃ : paramS4.c₃ = 1 / 2 := rfl
@[simp, grind =] theorem paramS4_theta : paramS4.theta = 2537 / 1000000 := rfl
@[simp, grind =] theorem paramS4_k₁ : paramS4.k₁ = 100 := rfl
@[simp, grind =] theorem paramS4_k₂ : paramS4.k₂ = 200 := rfl
@[simp, grind =] theorem paramS4_p : paramS4.p = 93 / 100 := rfl

/-- Exact rational parameter set witnessing weighted global asymptotic stability. -/
noncomputable def paramGlobalWeighted : LeslieGowerParams where
  a₁ := 223 / 220
  a₂ := 5 / 2
  a₃ := 1 / 2
  b₁ := 1
  c₁ := 1 / 10
  c₂ := 2
  c₃ := 1
  theta := 1 / 2
  k₁ := 10
  k₂ := 1
  p := 1 / 2

theorem paramGlobalWeighted_def :
    paramGlobalWeighted = ⟨223 / 220, 5 / 2, 1 / 2, 1, 1 / 10, 2, 1, 1 / 2, 10, 1, 1 / 2⟩ := rfl

@[simp, grind =] theorem paramGlobalWeighted_a₁ : paramGlobalWeighted.a₁ = 223 / 220 := rfl
@[simp, grind =] theorem paramGlobalWeighted_a₂ : paramGlobalWeighted.a₂ = 5 / 2 := rfl
@[simp, grind =] theorem paramGlobalWeighted_a₃ : paramGlobalWeighted.a₃ = 1 / 2 := rfl
@[simp, grind =] theorem paramGlobalWeighted_b₁ : paramGlobalWeighted.b₁ = 1 := rfl
@[simp, grind =] theorem paramGlobalWeighted_c₁ : paramGlobalWeighted.c₁ = 1 / 10 := rfl
@[simp, grind =] theorem paramGlobalWeighted_c₂ : paramGlobalWeighted.c₂ = 2 := rfl
@[simp, grind =] theorem paramGlobalWeighted_c₃ : paramGlobalWeighted.c₃ = 1 := rfl
@[simp, grind =] theorem paramGlobalWeighted_theta : paramGlobalWeighted.theta = 1 / 2 := rfl
@[simp, grind =] theorem paramGlobalWeighted_k₁ : paramGlobalWeighted.k₁ = 10 := rfl
@[simp, grind =] theorem paramGlobalWeighted_k₂ : paramGlobalWeighted.k₂ = 1 := rfl
@[simp, grind =] theorem paramGlobalWeighted_p : paramGlobalWeighted.p = 1 / 2 := rfl

/-- Exact rational parameter set witnessing LaSalle global asymptotic stability. -/
noncomputable def paramGlobalLaSalle : LeslieGowerParams where
  a₁ := 56 / 55
  a₂ := 6 / 5
  a₃ := 4 / 5
  b₁ := 1
  c₁ := 1 / 10
  c₂ := 1
  c₃ := 1
  theta := 1 / 5
  k₁ := 10
  k₂ := 1
  p := 1

theorem paramGlobalLaSalle_def :
    paramGlobalLaSalle = ⟨56 / 55, 6 / 5, 4 / 5, 1, 1 / 10, 1, 1, 1 / 5, 10, 1, 1⟩ := rfl

@[simp, grind =] theorem paramGlobalLaSalle_a₁ : paramGlobalLaSalle.a₁ = 56 / 55 := rfl
@[simp, grind =] theorem paramGlobalLaSalle_a₂ : paramGlobalLaSalle.a₂ = 6 / 5 := rfl
@[simp, grind =] theorem paramGlobalLaSalle_a₃ : paramGlobalLaSalle.a₃ = 4 / 5 := rfl
@[simp, grind =] theorem paramGlobalLaSalle_b₁ : paramGlobalLaSalle.b₁ = 1 := rfl
@[simp, grind =] theorem paramGlobalLaSalle_c₁ : paramGlobalLaSalle.c₁ = 1 / 10 := rfl
@[simp, grind =] theorem paramGlobalLaSalle_c₂ : paramGlobalLaSalle.c₂ = 1 := rfl
@[simp, grind =] theorem paramGlobalLaSalle_c₃ : paramGlobalLaSalle.c₃ = 1 := rfl
@[simp, grind =] theorem paramGlobalLaSalle_theta : paramGlobalLaSalle.theta = 1 / 5 := rfl
@[simp, grind =] theorem paramGlobalLaSalle_k₁ : paramGlobalLaSalle.k₁ = 10 := rfl
@[simp, grind =] theorem paramGlobalLaSalle_k₂ : paramGlobalLaSalle.k₂ = 1 := rfl
@[simp, grind =] theorem paramGlobalLaSalle_p : paramGlobalLaSalle.p = 1 := rfl

/-- Exact rational parameter set witnessing persistence. -/
noncomputable def paramPersistent : LeslieGowerParams where
  a₁ := 1
  a₂ := 2
  a₃ := 1 / 4
  b₁ := 1
  c₁ := 1 / 4
  c₂ := 2
  c₃ := 2
  theta := 1 / 5
  k₁ := 4
  k₂ := 10
  p := 1 / 2

theorem paramPersistent_def :
    paramPersistent = ⟨1, 2, 1 / 4, 1, 1 / 4, 2, 2, 1 / 5, 4, 10, 1 / 2⟩ := rfl

@[simp, grind =] theorem paramPersistent_a₁ : paramPersistent.a₁ = 1 := rfl
@[simp, grind =] theorem paramPersistent_a₂ : paramPersistent.a₂ = 2 := rfl
@[simp, grind =] theorem paramPersistent_a₃ : paramPersistent.a₃ = 1 / 4 := rfl
@[simp, grind =] theorem paramPersistent_b₁ : paramPersistent.b₁ = 1 := rfl
@[simp, grind =] theorem paramPersistent_c₁ : paramPersistent.c₁ = 1 / 4 := rfl
@[simp, grind =] theorem paramPersistent_c₂ : paramPersistent.c₂ = 2 := rfl
@[simp, grind =] theorem paramPersistent_c₃ : paramPersistent.c₃ = 2 := rfl
@[simp, grind =] theorem paramPersistent_theta : paramPersistent.theta = 1 / 5 := rfl
@[simp, grind =] theorem paramPersistent_k₁ : paramPersistent.k₁ = 4 := rfl
@[simp, grind =] theorem paramPersistent_k₂ : paramPersistent.k₂ = 10 := rfl
@[simp, grind =] theorem paramPersistent_p : paramPersistent.p = 1 / 2 := rfl

/-- `paramS1` satisfies biological feasibility. -/
theorem paramS1_isBiological : paramS1.IsBiological := by
  simp only [LeslieGowerParams.isBiological_iff, LeslieGowerParams.isPositive_iff,
    paramS1_a₁, paramS1_a₂, paramS1_a₃, paramS1_b₁, paramS1_c₁, paramS1_c₂, paramS1_c₃,
    paramS1_theta, paramS1_k₁, paramS1_k₂, paramS1_p]
  norm_num

/-- `paramS1` has strictly positive predation rate `c₁`. -/
theorem paramS1_c₁_pos : 0 < paramS1.c₁ := by rw [paramS1_c₁]; norm_num

/-- `paramS2` satisfies biological feasibility. -/
theorem paramS2_isBiological : paramS2.IsBiological := by
  simp only [LeslieGowerParams.isBiological_iff, LeslieGowerParams.isPositive_iff,
    paramS2_a₁, paramS2_a₂, paramS2_a₃, paramS2_b₁, paramS2_c₁, paramS2_c₂, paramS2_c₃,
    paramS2_theta, paramS2_k₁, paramS2_k₂, paramS2_p]
  norm_num

/-- `paramS2` has strictly positive predation rate `c₁`. -/
theorem paramS2_c₁_pos : 0 < paramS2.c₁ := by rw [paramS2_c₁]; norm_num

/-- `paramS3` satisfies biological feasibility. -/
theorem paramS3_isBiological : paramS3.IsBiological := by
  simp only [LeslieGowerParams.isBiological_iff, LeslieGowerParams.isPositive_iff,
    paramS3_a₁, paramS3_a₂, paramS3_a₃, paramS3_b₁, paramS3_c₁, paramS3_c₂, paramS3_c₃,
    paramS3_theta, paramS3_k₁, paramS3_k₂, paramS3_p]
  norm_num

/-- `paramS3` has strictly positive predation rate `c₁`. -/
theorem paramS3_c₁_pos : 0 < paramS3.c₁ := by rw [paramS3_c₁]; norm_num

/-- `paramS4` satisfies biological feasibility. -/
theorem paramS4_isBiological : paramS4.IsBiological := by
  simp only [LeslieGowerParams.isBiological_iff, LeslieGowerParams.isPositive_iff,
    paramS4_a₁, paramS4_a₂, paramS4_a₃, paramS4_b₁, paramS4_c₁, paramS4_c₂, paramS4_c₃,
    paramS4_theta, paramS4_k₁, paramS4_k₂, paramS4_p]
  norm_num

/-- `paramS4` has strictly positive predation rate `c₁`. -/
theorem paramS4_c₁_pos : 0 < paramS4.c₁ := by rw [paramS4_c₁]; norm_num

/-- `paramGlobalWeighted` satisfies biological feasibility. -/
theorem paramGlobalWeighted_isBiological : paramGlobalWeighted.IsBiological := by
  simp only [LeslieGowerParams.isBiological_iff, LeslieGowerParams.isPositive_iff,
    paramGlobalWeighted_a₁, paramGlobalWeighted_a₂, paramGlobalWeighted_a₃,
    paramGlobalWeighted_b₁, paramGlobalWeighted_c₁, paramGlobalWeighted_c₂,
    paramGlobalWeighted_c₃, paramGlobalWeighted_theta, paramGlobalWeighted_k₁,
    paramGlobalWeighted_k₂, paramGlobalWeighted_p]
  norm_num

/-- `paramGlobalLaSalle` satisfies biological feasibility. -/
theorem paramGlobalLaSalle_isBiological : paramGlobalLaSalle.IsBiological := by
  simp only [LeslieGowerParams.isBiological_iff, LeslieGowerParams.isPositive_iff,
    paramGlobalLaSalle_a₁, paramGlobalLaSalle_a₂, paramGlobalLaSalle_a₃,
    paramGlobalLaSalle_b₁, paramGlobalLaSalle_c₁, paramGlobalLaSalle_c₂,
    paramGlobalLaSalle_c₃, paramGlobalLaSalle_theta, paramGlobalLaSalle_k₁,
    paramGlobalLaSalle_k₂, paramGlobalLaSalle_p]
  norm_num

/-- `paramPersistent` satisfies biological feasibility. -/
theorem paramPersistent_isBiological : paramPersistent.IsBiological := by
  simp only [LeslieGowerParams.isBiological_iff, LeslieGowerParams.isPositive_iff,
    paramPersistent_a₁, paramPersistent_a₂, paramPersistent_a₃,
    paramPersistent_b₁, paramPersistent_c₁, paramPersistent_c₂,
    paramPersistent_c₃, paramPersistent_theta, paramPersistent_k₁,
    paramPersistent_k₂, paramPersistent_p]
  norm_num

/-- Exact rational biological parameter set witnessing that Section 5.1 conditions `(i)`–`(iii)`
at `E_* = (2, 1, 4)` do not imply `rhA₃ > 0` (`rhA₃ = -3028 / 45 < 0`, so `E_*` is unstable). -/
noncomputable def paramCounterexampleSection5 : LeslieGowerParams where
  a₁ := 898 / 100
  a₂ := 29 / 3
  a₃ := 4 / 3
  b₁ := 169 / 100
  c₁ := 10
  c₂ := 1
  c₃ := 2
  theta := 2
  k₁ := 1
  k₂ := 1
  p := 1 / 10

theorem paramCounterexampleSection5_def :
    paramCounterexampleSection5 =
      ⟨898 / 100, 29 / 3, 4 / 3, 169 / 100, 10, 1, 2, 2, 1, 1, 1 / 10⟩ := rfl

@[simp, grind =] theorem paramCounterexampleSection5_a₁ :
    paramCounterexampleSection5.a₁ = 898 / 100 := rfl
@[simp, grind =] theorem paramCounterexampleSection5_a₂ :
    paramCounterexampleSection5.a₂ = 29 / 3 := rfl
@[simp, grind =] theorem paramCounterexampleSection5_a₃ :
    paramCounterexampleSection5.a₃ = 4 / 3 := rfl
@[simp, grind =] theorem paramCounterexampleSection5_b₁ :
    paramCounterexampleSection5.b₁ = 169 / 100 := rfl
@[simp, grind =] theorem paramCounterexampleSection5_c₁ :
    paramCounterexampleSection5.c₁ = 10 := rfl
@[simp, grind =] theorem paramCounterexampleSection5_c₂ :
    paramCounterexampleSection5.c₂ = 1 := rfl
@[simp, grind =] theorem paramCounterexampleSection5_c₃ :
    paramCounterexampleSection5.c₃ = 2 := rfl
@[simp, grind =] theorem paramCounterexampleSection5_theta :
    paramCounterexampleSection5.theta = 2 := rfl
@[simp, grind =] theorem paramCounterexampleSection5_k₁ :
    paramCounterexampleSection5.k₁ = 1 := rfl
@[simp, grind =] theorem paramCounterexampleSection5_k₂ :
    paramCounterexampleSection5.k₂ = 1 := rfl
@[simp, grind =] theorem paramCounterexampleSection5_p :
    paramCounterexampleSection5.p = 1 / 10 := rfl

/-- `paramCounterexampleSection5` satisfies biological feasibility. -/
theorem paramCounterexampleSection5_isBiological : paramCounterexampleSection5.IsBiological := by
  simp only [LeslieGowerParams.isBiological_iff, LeslieGowerParams.isPositive_iff,
    paramCounterexampleSection5_a₁, paramCounterexampleSection5_a₂,
    paramCounterexampleSection5_a₃, paramCounterexampleSection5_b₁,
    paramCounterexampleSection5_c₁, paramCounterexampleSection5_c₂,
    paramCounterexampleSection5_c₃, paramCounterexampleSection5_theta,
    paramCounterexampleSection5_k₁, paramCounterexampleSection5_k₂,
    paramCounterexampleSection5_p]
  norm_num

/-- Exact rational biological parameter set witnessing all hypotheses of the repaired Section 5.1
stability theorem at `E_* = (2, 1, 4)` (`rhA₃ = 3616 / 45 > 0`). -/
noncomputable def paramSection5Witness : LeslieGowerParams where
  a₁ := 192 / 5
  a₂ := 29 / 3
  a₃ := 4 / 3
  b₁ := 10
  c₁ := 10
  c₂ := 1
  c₃ := 2
  theta := 2
  k₁ := 1
  k₂ := 1
  p := 9 / 10

theorem paramSection5Witness_def :
    paramSection5Witness = ⟨192 / 5, 29 / 3, 4 / 3, 10, 10, 1, 2, 2, 1, 1, 9 / 10⟩ := rfl

@[simp, grind =] theorem paramSection5Witness_a₁ : paramSection5Witness.a₁ = 192 / 5 := rfl
@[simp, grind =] theorem paramSection5Witness_a₂ : paramSection5Witness.a₂ = 29 / 3 := rfl
@[simp, grind =] theorem paramSection5Witness_a₃ : paramSection5Witness.a₃ = 4 / 3 := rfl
@[simp, grind =] theorem paramSection5Witness_b₁ : paramSection5Witness.b₁ = 10 := rfl
@[simp, grind =] theorem paramSection5Witness_c₁ : paramSection5Witness.c₁ = 10 := rfl
@[simp, grind =] theorem paramSection5Witness_c₂ : paramSection5Witness.c₂ = 1 := rfl
@[simp, grind =] theorem paramSection5Witness_c₃ : paramSection5Witness.c₃ = 2 := rfl
@[simp, grind =] theorem paramSection5Witness_theta : paramSection5Witness.theta = 2 := rfl
@[simp, grind =] theorem paramSection5Witness_k₁ : paramSection5Witness.k₁ = 1 := rfl
@[simp, grind =] theorem paramSection5Witness_k₂ : paramSection5Witness.k₂ = 1 := rfl
@[simp, grind =] theorem paramSection5Witness_p : paramSection5Witness.p = 9 / 10 := rfl

/-- `paramSection5Witness` satisfies biological feasibility. -/
theorem paramSection5Witness_isBiological : paramSection5Witness.IsBiological := by
  simp only [LeslieGowerParams.isBiological_iff, LeslieGowerParams.isPositive_iff,
    paramSection5Witness_a₁, paramSection5Witness_a₂, paramSection5Witness_a₃,
    paramSection5Witness_b₁, paramSection5Witness_c₁, paramSection5Witness_c₂,
    paramSection5Witness_c₃, paramSection5Witness_theta, paramSection5Witness_k₁,
    paramSection5Witness_k₂, paramSection5Witness_p]
  norm_num

end Papers.arxiv_1706_09144
