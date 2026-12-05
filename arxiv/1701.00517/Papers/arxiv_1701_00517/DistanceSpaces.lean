module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitrofan M. Choban, Vasile Berinde, "A
   general concept of multiple fixed point for mappings defined on spaces with a distance",
   arXiv:1701.00517 (v1), https://arxiv.org/abs/1701.00517. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Topology.BMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.RegularSemimetric
public import PaperLib.Topology.MetricSpace.QuasiMetric.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Distance Spaces, Structural Classes, and Canonical Bridges (Section 2)

This module formalizes the distance-space hierarchy from Section 2 of Choban and Berinde
(`arXiv:1701.00517v1`), bridging directly to canonical `PaperLib` carriers
(`Metric.IsSemimetric`, `Metric.IsRegularSemimetric`, `Metric.IsT0QuasiMetric`,
`QuasiUniformity.IsMetricDist`, `BMetric.IsBMetric`, `Metric.semimetricTopology`,
`Metric.IsSemimetricCauchy`, and `Metric.IsSemimetricComplete`):

1. **Distance-space classes**: `IsDistance`, `IsSymmetric`, `IsQuasimetric`, `IsMetric`,
   `IsNDistance`, `IsNSymmetric`, `IsFDistance`, `IsFSymmetric`, `IsSDistance`, `IsSSymmetric`,
   `IsHDistance`, and `IsCDistance`.
2. **Convergence and contraction maps**: `DistanceConvergesTo`, `IsContractive`, `IsContraction`,
   and `IsStronglyAsymptoticallyRegular`.
3. **Canonical bridges & hierarchy**: equivalences with `Metric.IsSemimetric`,
   `Metric.IsRegularSemimetric`, `Metric.IsT0QuasiMetric`, `QuasiUniformity.IsMetricDist`, and
   `BMetric.IsBMetric`, plus the structural implication chain up to `IsCDistance` and Proposition
   4.1(1) (`IsCDistance.eq_zero_iff`).

## Main declarations

- `IsDistance`, `IsSymmetric`, `IsQuasimetric`, `IsMetric`, `IsNDistance`, `IsNSymmetric`,
  `IsFDistance`, `IsFSymmetric`, `IsSDistance`, `IsSSymmetric`, `IsHDistance`, `IsCDistance`.
- `DistanceConvergesTo`, `IsContractive`, `IsContraction`, `IsStronglyAsymptoticallyRegular`.
- `isSymmetric_iff_isSemimetric`, `isFSymmetric_iff_isRegularSemimetric`,
  `isQuasimetric_iff_isT0QuasiMetric`, `isMetric_iff_isMetricDist`,
  `IsSSymmetric.isBMetric_max_one`.
- `IsSDistance.isFDistance`, `IsNSymmetric.isHDistance`, `IsCDistance.eq_zero_iff`,
  `IsCDistance.isClosed_singleton`.

## Source correspondence

- `main.tex` (`arXiv:1701.00517v1`, Section 2 and Prop. 4.1(1)):
  - Lines 197–203: `IsDistance`.
  - Lines 213–223: `DistanceConvergesTo`, `Metric.IsSemimetricCauchy`,
    `Metric.IsSemimetricComplete`.
  - Lines 226–235: `IsSymmetric`, `IsQuasimetric`, `IsMetric`.
  - Lines 237–264: `IsNDistance`, `IsNSymmetric`, `IsFDistance`, `IsFSymmetric`, `IsSDistance`,
    `IsSDistance.isFDistance`.
  - Lines 269–277: `IsHDistance`, `IsCDistance`.
  - Lines 278–294: `IsContractive`, `IsContraction`, `IsStronglyAsymptoticallyRegular`.
  - Lines 431–433 (Proposition 4.1(1)): `IsCDistance.eq_zero_iff`.

## Implementation notes

All Section 2 definitions and Proposition 4.1(1) are formalized directly on canonical `PaperLib`
carriers without statement modifications.
-/

@[expose] public section

namespace Papers.arxiv_1701_00517

open Filter Set
open scoped Topology

section Definitions

variable {X : Type*}

/-- A real-valued binary function $d : X \times X \to \mathbb{R}$ is a *distance* if
$d(x, y) \ge 0$ for all $x, y$ and $d(x, y) + d(y, x) = 0 \iff x = y$. -/
def IsDistance (d : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧ ∀ x y, d x y + d y x = 0 ↔ x = y

/-- Definitional unfolding of `IsDistance`. -/
lemma isDistance_def (d : X → X → ℝ) :
    IsDistance d = ((∀ x y, 0 ≤ d x y) ∧ ∀ x y, d x y + d y x = 0 ↔ x = y) := rfl

/-- Characterization of `IsDistance`. -/
@[simp, grind =]
lemma isDistance_iff {d : X → X → ℝ} :
    IsDistance d ↔ (∀ x y, 0 ≤ d x y) ∧ ∀ x y, d x y + d y x = 0 ↔ x = y := Iff.rfl

lemma IsDistance.nonneg {d : X → X → ℝ} (hd : IsDistance d) (x y : X) : 0 ≤ d x y := hd.1 x y

lemma IsDistance.add_eq_zero_iff {d : X → X → ℝ} (hd : IsDistance d) {x y : X} :
    d x y + d y x = 0 ↔ x = y := hd.2 x y

lemma IsDistance.self {d : X → X → ℝ} (hd : IsDistance d) (x : X) : d x x = 0 := by
  have h : d x x + d x x = 0 := hd.add_eq_zero_iff.mpr rfl
  linarith

lemma IsDistance.eq_of_eq_zero_of_eq_zero {d : X → X → ℝ} (hd : IsDistance d) {x y : X}
    (hxy : d x y = 0) (hyx : d y x = 0) : x = y :=
  hd.add_eq_zero_iff.mp (by linarith)

lemma IsDistance.pos_or_pos_of_ne {d : X → X → ℝ} (hd : IsDistance d) {x y : X} (hne : x ≠ y) :
    0 < d x y ∨ 0 < d y x := by
  by_contra! h
  exact hne (hd.eq_of_eq_zero_of_eq_zero
    (le_antisymm h.1 (hd.nonneg x y)) (le_antisymm h.2 (hd.nonneg y x)))

lemma IsDistance.isPremetric {d : X → X → ℝ} (hd : IsDistance d) :
    QuasiUniformity.IsPremetric d :=
  QuasiUniformity.isPremetric_iff.mpr ⟨hd.nonneg, hd.self⟩

/-- A distance $d$ is *symmetric* if $d(x, y) = d(y, x)$ for all $x, y \in X$. -/
def IsSymmetric (d : X → X → ℝ) : Prop :=
  IsDistance d ∧ ∀ x y, d x y = d y x

/-- Definitional unfolding of `IsSymmetric`. -/
lemma isSymmetric_def (d : X → X → ℝ) :
    IsSymmetric d = (IsDistance d ∧ ∀ x y, d x y = d y x) := rfl

/-- Characterization of `IsSymmetric`. -/
@[simp, grind =]
lemma isSymmetric_iff {d : X → X → ℝ} :
    IsSymmetric d ↔ IsDistance d ∧ ∀ x y, d x y = d y x := Iff.rfl

lemma IsSymmetric.isDistance {d : X → X → ℝ} (hd : IsSymmetric d) : IsDistance d := hd.1
lemma IsSymmetric.comm {d : X → X → ℝ} (hd : IsSymmetric d) (x y : X) : d x y = d y x := hd.2 x y

lemma IsSymmetric.eq_zero_iff {d : X → X → ℝ} (hd : IsSymmetric d) {x y : X} :
    d x y = 0 ↔ x = y := by
  rw [← hd.isDistance.add_eq_zero_iff, hd.comm y x]
  constructor <;> intro h <;> linarith

lemma IsSymmetric.pos_of_ne {d : X → X → ℝ} (hd : IsSymmetric d) {x y : X} (hne : x ≠ y) :
    0 < d x y :=
  lt_of_le_of_ne (hd.isDistance.nonneg x y) (Ne.symm (mt hd.eq_zero_iff.mp hne))

/-- Equivalence between `IsSymmetric` and the canonical `Metric.IsSemimetric`. -/
theorem isSymmetric_iff_isSemimetric {d : X → X → ℝ} :
    IsSymmetric d ↔ Metric.IsSemimetric d := by
  rw [Metric.isSemimetric_iff]
  refine ⟨fun hd ↦ ⟨hd.isDistance.nonneg, fun _ _ ↦ hd.eq_zero_iff, hd.comm⟩,
    fun ⟨hnn, heq, hcomm⟩ ↦ ?_⟩
  refine ⟨⟨hnn, fun x y ↦ ?_⟩, hcomm⟩
  rw [hcomm y x, ← heq x y]
  constructor <;> intro h <;> linarith [hnn x y]

/-- A distance $d$ is a *quasimetric* if $d(x, z) \le d(x, y) + d(y, z)$ for all $x, y, z$. -/
def IsQuasimetric (d : X → X → ℝ) : Prop :=
  IsDistance d ∧ ∀ x y z, d x z ≤ d x y + d y z

/-- Definitional unfolding of `IsQuasimetric`. -/
lemma isQuasimetric_def (d : X → X → ℝ) :
    IsQuasimetric d = (IsDistance d ∧ ∀ x y z, d x z ≤ d x y + d y z) := rfl

/-- Characterization of `IsQuasimetric`. -/
@[simp, grind =]
lemma isQuasimetric_iff {d : X → X → ℝ} :
    IsQuasimetric d ↔ IsDistance d ∧ ∀ x y z, d x z ≤ d x y + d y z := Iff.rfl

lemma IsQuasimetric.isDistance {d : X → X → ℝ} (hd : IsQuasimetric d) : IsDistance d := hd.1
lemma IsQuasimetric.triangle {d : X → X → ℝ} (hd : IsQuasimetric d) (x y z : X) :
    d x z ≤ d x y + d y z := hd.2 x y z

/-- Equivalence between `IsQuasimetric` and the canonical `Metric.IsT0QuasiMetric`. -/
theorem isQuasimetric_iff_isT0QuasiMetric {d : X → X → ℝ} :
    IsQuasimetric d ↔ PaperLib.Metric.IsT0QuasiMetric d := by
  rw [PaperLib.Metric.isT0QuasiMetric_iff, QuasiUniformity.isQuasiPseudometric_iff,
    QuasiUniformity.isPremetric_iff]
  refine ⟨fun hd ↦ ⟨⟨⟨hd.isDistance.nonneg, hd.isDistance.self⟩, hd.triangle⟩,
    fun _ _ h₁ h₂ ↦ hd.isDistance.eq_of_eq_zero_of_eq_zero h₁ h₂⟩,
    fun ⟨⟨⟨hnn, hself⟩, htri⟩, hsep⟩ ↦ ?_⟩
  refine ⟨⟨hnn, fun x y ↦ ?_⟩, htri⟩
  constructor
  · intro hsum
    exact hsep (by linarith [hnn x y, hnn y x]) (by linarith [hnn x y, hnn y x])
  · intro hxy
    subst hxy
    simp [hself]

/-- A distance $d$ is a *metric* if it is simultaneously symmetric and a quasimetric. -/
def IsMetric (d : X → X → ℝ) : Prop :=
  IsSymmetric d ∧ IsQuasimetric d

/-- Definitional unfolding of `IsMetric`. -/
lemma isMetric_def (d : X → X → ℝ) :
    IsMetric d = (IsSymmetric d ∧ IsQuasimetric d) := rfl

/-- Characterization of `IsMetric`. -/
@[simp, grind =]
lemma isMetric_iff {d : X → X → ℝ} :
    IsMetric d ↔ IsSymmetric d ∧ IsQuasimetric d := Iff.rfl

lemma IsMetric.isSymmetric {d : X → X → ℝ} (hd : IsMetric d) : IsSymmetric d := hd.1
lemma IsMetric.isQuasimetric {d : X → X → ℝ} (hd : IsMetric d) : IsQuasimetric d := hd.2

/-- Equivalence between `IsMetric` and the canonical `QuasiUniformity.IsMetricDist`. -/
theorem isMetric_iff_isMetricDist {d : X → X → ℝ} :
    IsMetric d ↔ QuasiUniformity.IsMetricDist d := by
  rw [QuasiUniformity.isMetricDist_iff, QuasiUniformity.isPseudometric_iff,
    QuasiUniformity.isQuasiPseudometric_iff, QuasiUniformity.isPremetric_iff]
  refine ⟨fun hd ↦ ⟨⟨⟨⟨hd.isSymmetric.isDistance.nonneg, hd.isSymmetric.isDistance.self⟩,
    hd.isQuasimetric.triangle⟩, hd.isSymmetric.comm⟩,
    fun _ _ h ↦ hd.isSymmetric.eq_zero_iff.mp h⟩,
    fun ⟨⟨⟨⟨hnn, hself⟩, htri⟩, hcomm⟩, hsep⟩ ↦ ?_⟩
  have hsym : IsSymmetric d := isSymmetric_iff_isSemimetric.mpr
    (Metric.isSemimetric_iff.mpr ⟨hnn, fun x y ↦ ⟨fun h ↦ hsep h, fun h ↦ h ▸ hself x⟩, hcomm⟩)
  exact ⟨hsym, hsym.isDistance, htri⟩

/-- A distance $d$ is an *$N$-distance* if for each $x \in X$ and $\varepsilon > 0$ there exists
$\delta > 0$ such that $d(x, y) \le \delta$ and $d(y, z) \le \delta$ imply $d(x, z) \le
\varepsilon$. -/
def IsNDistance (d : X → X → ℝ) : Prop :=
  IsDistance d ∧
    ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ y z : X, d x y ≤ δ → d y z ≤ δ → d x z ≤ ε

/-- Definitional unfolding of `IsNDistance`. -/
lemma isNDistance_def (d : X → X → ℝ) :
    IsNDistance d =
      (IsDistance d ∧
        ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ y z : X, d x y ≤ δ → d y z ≤ δ → d x z ≤ ε) := rfl

/-- Characterization of `IsNDistance`. -/
@[simp, grind =]
lemma isNDistance_iff {d : X → X → ℝ} :
    IsNDistance d ↔
      IsDistance d ∧
        ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ y z : X, d x y ≤ δ → d y z ≤ δ → d x z ≤ ε := Iff.rfl

lemma IsNDistance.isDistance {d : X → X → ℝ} (hd : IsNDistance d) : IsDistance d := hd.1

lemma IsNDistance.exists_le {d : X → X → ℝ} (hd : IsNDistance d) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y z : X, d x y ≤ δ → d y z ≤ δ → d x z ≤ ε := hd.2 x ε hε

lemma IsNDistance.exists_lt {d : X → X → ℝ} (hd : IsNDistance d) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y z : X, d x y < δ → d y z < δ → d x z < ε := by
  obtain ⟨δ, hδ, htri⟩ := hd.exists_le x (half_pos hε)
  exact ⟨δ, hδ, fun y z hxy hyz ↦ (htri y z hxy.le hyz.le).trans_lt (half_lt_self hε)⟩

/-- An *$N$-symmetric* space is a symmetric $N$-distance space. -/
def IsNSymmetric (d : X → X → ℝ) : Prop :=
  IsSymmetric d ∧ IsNDistance d

/-- Definitional unfolding of `IsNSymmetric`. -/
lemma isNSymmetric_def (d : X → X → ℝ) :
    IsNSymmetric d = (IsSymmetric d ∧ IsNDistance d) := rfl

/-- Characterization of `IsNSymmetric`. -/
@[simp, grind =]
lemma isNSymmetric_iff {d : X → X → ℝ} :
    IsNSymmetric d ↔ IsSymmetric d ∧ IsNDistance d := Iff.rfl

lemma IsNSymmetric.isSymmetric {d : X → X → ℝ} (hd : IsNSymmetric d) : IsSymmetric d := hd.1
lemma IsNSymmetric.isNDistance {d : X → X → ℝ} (hd : IsNSymmetric d) : IsNDistance d := hd.2

/-- A distance $d$ is an *$F$-distance* (or *Fr\'echet distance*) if for every $\varepsilon > 0$
there exists $\delta > 0$ such that $d(x, y) \le \delta$ and $d(y, z) \le \delta$ imply
$d(x, z) \le \varepsilon$ uniformly over $x, y, z \in X$. -/
def IsFDistance (d : X → X → ℝ) : Prop :=
  IsDistance d ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x y z : X, d x y ≤ δ → d y z ≤ δ → d x z ≤ ε

/-- Definitional unfolding of `IsFDistance`. -/
lemma isFDistance_def (d : X → X → ℝ) :
    IsFDistance d =
      (IsDistance d ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x y z : X, d x y ≤ δ → d y z ≤ δ → d x z ≤ ε) := rfl

/-- Characterization of `IsFDistance`. -/
@[simp, grind =]
lemma isFDistance_iff {d : X → X → ℝ} :
    IsFDistance d ↔
      IsDistance d ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x y z : X, d x y ≤ δ → d y z ≤ δ → d x z ≤ ε := Iff.rfl

lemma IsFDistance.isDistance {d : X → X → ℝ} (hd : IsFDistance d) : IsDistance d := hd.1

lemma IsFDistance.exists_le {d : X → X → ℝ} (hd : IsFDistance d) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y z : X, d x y ≤ δ → d y z ≤ δ → d x z ≤ ε := hd.2 ε hε

lemma IsFDistance.isNDistance {d : X → X → ℝ} (hd : IsFDistance d) : IsNDistance d :=
  ⟨hd.isDistance, fun x _ hε ↦ let ⟨δ, hδ, h⟩ := hd.exists_le hε; ⟨δ, hδ, h x⟩⟩

/-- An *$F$-symmetric* space is a symmetric $F$-distance space. -/
def IsFSymmetric (d : X → X → ℝ) : Prop :=
  IsSymmetric d ∧ IsFDistance d

/-- Definitional unfolding of `IsFSymmetric`. -/
lemma isFSymmetric_def (d : X → X → ℝ) :
    IsFSymmetric d = (IsSymmetric d ∧ IsFDistance d) := rfl

/-- Characterization of `IsFSymmetric`. -/
@[simp, grind =]
lemma isFSymmetric_iff {d : X → X → ℝ} :
    IsFSymmetric d ↔ IsSymmetric d ∧ IsFDistance d := Iff.rfl

lemma IsFSymmetric.isSymmetric {d : X → X → ℝ} (hd : IsFSymmetric d) : IsSymmetric d := hd.1
lemma IsFSymmetric.isFDistance {d : X → X → ℝ} (hd : IsFSymmetric d) : IsFDistance d := hd.2
lemma IsFSymmetric.isNSymmetric {d : X → X → ℝ} (hd : IsFSymmetric d) : IsNSymmetric d :=
  ⟨hd.isSymmetric, hd.isFDistance.isNDistance⟩

/-- Equivalence between `IsFSymmetric` and the canonical `Metric.IsRegularSemimetric`. -/
theorem isFSymmetric_iff_isRegularSemimetric {d : X → X → ℝ} :
    IsFSymmetric d ↔ Metric.IsRegularSemimetric d := by
  rw [Metric.isRegularSemimetric_iff]
  refine ⟨fun hd ↦ ⟨isSymmetric_iff_isSemimetric.mp hd.isSymmetric, fun ε hε ↦ ?_⟩,
    fun ⟨hsem, hreg⟩ ↦ ?_⟩
  · obtain ⟨δ, hδ, htri⟩ := hd.isFDistance.exists_le (half_pos hε)
    exact ⟨δ, hδ, fun x y z hxy hyz ↦ (htri x y z hxy.le hyz.le).trans_lt (half_lt_self hε)⟩
  · have hsym := isSymmetric_iff_isSemimetric.mpr hsem
    refine ⟨hsym, hsym.isDistance, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, htri⟩ := hreg ε hε
    exact ⟨δ / 2, half_pos hδ, fun x y z hxy hyz ↦
      (htri x y z (hxy.trans_lt (half_lt_self hδ)) (hyz.trans_lt (half_lt_self hδ))).le⟩

/-- A distance $d$ is an *$s$-distance* (with $s > 0$) if
$d(x, y) \le s (d(x, z) + d(z, y))$ for all $x, y, z \in X$. -/
def IsSDistance (s : ℝ) (d : X → X → ℝ) : Prop :=
  0 < s ∧ IsDistance d ∧ ∀ x y z : X, d x y ≤ s * (d x z + d z y)

/-- Definitional unfolding of `IsSDistance`. -/
lemma isSDistance_def (s : ℝ) (d : X → X → ℝ) :
    IsSDistance s d = (0 < s ∧ IsDistance d ∧ ∀ x y z : X, d x y ≤ s * (d x z + d z y)) := rfl

/-- Characterization of `IsSDistance`. -/
@[simp, grind =]
lemma isSDistance_iff {s : ℝ} {d : X → X → ℝ} :
    IsSDistance s d ↔ 0 < s ∧ IsDistance d ∧ ∀ x y z : X, d x y ≤ s * (d x z + d z y) := Iff.rfl

lemma IsSDistance.pos {s : ℝ} {d : X → X → ℝ} (hd : IsSDistance s d) : 0 < s := hd.1
lemma IsSDistance.isDistance {s : ℝ} {d : X → X → ℝ} (hd : IsSDistance s d) : IsDistance d := hd.2.1
lemma IsSDistance.triangle {s : ℝ} {d : X → X → ℝ} (hd : IsSDistance s d) (x y z : X) :
    d x y ≤ s * (d x z + d z y) := hd.2.2 x y z

/-- Every $s$-distance is an $F$-distance (Section 2). -/
theorem IsSDistance.isFDistance {s : ℝ} {d : X → X → ℝ} (hd : IsSDistance s d) : IsFDistance d := by
  have hs : 0 < s := hd.pos
  refine ⟨hd.isDistance, fun ε hε ↦ ⟨ε / (2 * s), by positivity, fun x y z hxy hyz ↦ ?_⟩⟩
  have h1 : d x z ≤ s * (d x y + d y z) := hd.triangle x z y
  have h2 : s * (d x y + d y z) ≤ s * (2 * (ε / (2 * s))) :=
    mul_le_mul_of_nonneg_left (by linarith) hs.le
  have hsne : s ≠ 0 := hs.ne'
  have h3 : s * (2 * (ε / (2 * s))) = ε := by field_simp [hsne]
  linarith

/-- A symmetric $s$-distance space. -/
def IsSSymmetric (s : ℝ) (d : X → X → ℝ) : Prop :=
  IsSymmetric d ∧ IsSDistance s d

/-- Definitional unfolding of `IsSSymmetric`. -/
lemma isSSymmetric_def (s : ℝ) (d : X → X → ℝ) :
    IsSSymmetric s d = (IsSymmetric d ∧ IsSDistance s d) := rfl

/-- Characterization of `IsSSymmetric`. -/
@[simp, grind =]
lemma isSSymmetric_iff {s : ℝ} {d : X → X → ℝ} :
    IsSSymmetric s d ↔ IsSymmetric d ∧ IsSDistance s d := Iff.rfl

lemma IsSSymmetric.isSymmetric {s : ℝ} {d : X → X → ℝ} (hd : IsSSymmetric s d) :
    IsSymmetric d := hd.1
lemma IsSSymmetric.isSDistance {s : ℝ} {d : X → X → ℝ} (hd : IsSSymmetric s d) :
    IsSDistance s d := hd.2

lemma IsSSymmetric.isFSymmetric {s : ℝ} {d : X → X → ℝ} (hd : IsSSymmetric s d) :
    IsFSymmetric d :=
  ⟨hd.isSymmetric, hd.isSDistance.isFDistance⟩

/-- Every symmetric $s$-distance with $1 \le s$ is a canonical `BMetric.IsBMetric`. -/
theorem IsSSymmetric.isBMetric_of_one_le {s : ℝ} {d : X → X → ℝ} (hd : IsSSymmetric s d)
    (hs : 1 ≤ s) : BMetric.IsBMetric s d :=
  BMetric.isBMetric_iff.mpr ⟨hs, hd.isSymmetric.isDistance.nonneg,
    fun _ _ ↦ hd.isSymmetric.eq_zero_iff, hd.isSymmetric.comm, hd.isSDistance.triangle⟩

/-- Every symmetric $s$-distance with $s > 0$ is a `BMetric.IsBMetric` with constant `max s 1`. -/
theorem IsSSymmetric.isBMetric_max_one {s : ℝ} {d : X → X → ℝ} (hd : IsSSymmetric s d) :
    BMetric.IsBMetric (max s 1) d := by
  refine BMetric.isBMetric_iff.mpr ⟨le_max_right s 1, hd.isSymmetric.isDistance.nonneg,
    fun _ _ ↦ hd.isSymmetric.eq_zero_iff, hd.isSymmetric.comm, fun x y z ↦ ?_⟩
  exact (hd.isSDistance.triangle x y z).trans (mul_le_mul_of_nonneg_right (le_max_left s 1)
    (add_nonneg (hd.isSymmetric.isDistance.nonneg x z) (hd.isSymmetric.isDistance.nonneg z y)))

/-- If $d$ is an $s$-distance with $s < 1$, then $X$ has at most one element. -/
theorem IsSDistance.subsingleton_of_lt_one {s : ℝ} {d : X → X → ℝ} (hd : IsSDistance s d)
    (hs : s < 1) : Subsingleton X := by
  refine ⟨fun x y ↦ ?_⟩
  have h1 : d x y ≤ s * (d x y + d y y) := hd.triangle x y y
  have h2 : d y x ≤ s * (d y x + d x x) := hd.triangle y x x
  rw [hd.isDistance.self y, add_zero] at h1
  rw [hd.isDistance.self x, add_zero] at h2
  have hxy0 : d x y = 0 := by nlinarith [hd.isDistance.nonneg x y]
  have hyx0 : d y x = 0 := by nlinarith [hd.isDistance.nonneg y x]
  exact hd.isDistance.eq_of_eq_zero_of_eq_zero hxy0 hyx0

/-- A distance $d$ is an *$H$-distance* if any two distinct points $x \ne y$ have disjoint open
balls $B(x, d, \delta)$ and $B(y, d, \delta)$ for some $\delta > 0$. -/
def IsHDistance (d : X → X → ℝ) : Prop :=
  IsDistance d ∧
    ∀ ⦃x y : X⦄, x ≠ y → ∃ δ > 0,
      Disjoint (QuasiUniformity.forwardOpenBall d x δ)
        (QuasiUniformity.forwardOpenBall d y δ)

/-- Definitional unfolding of `IsHDistance`. -/
lemma isHDistance_def (d : X → X → ℝ) :
    IsHDistance d =
      (IsDistance d ∧
        ∀ ⦃x y : X⦄, x ≠ y → ∃ δ > 0,
          Disjoint (QuasiUniformity.forwardOpenBall d x δ)
            (QuasiUniformity.forwardOpenBall d y δ)) := rfl

/-- Characterization of `IsHDistance`. -/
@[simp, grind =]
lemma isHDistance_iff {d : X → X → ℝ} :
    IsHDistance d ↔
      IsDistance d ∧
        ∀ ⦃x y : X⦄, x ≠ y → ∃ δ > 0,
          Disjoint (QuasiUniformity.forwardOpenBall d x δ)
            (QuasiUniformity.forwardOpenBall d y δ) := Iff.rfl

lemma IsHDistance.isDistance {d : X → X → ℝ} (hd : IsHDistance d) : IsDistance d := hd.1

/-- Sequential convergence in a distance space $(X, d)$: $u_n \to x$ iff
$\lim_{n \to \infty} d(x, u_n) = 0$. -/
def DistanceConvergesTo (d : X → X → ℝ) (u : ℕ → X) (x : X) : Prop :=
  Tendsto (fun n ↦ d x (u n)) atTop (nhds 0)

/-- Definitional unfolding of `DistanceConvergesTo`. -/
lemma distanceConvergesTo_def (d : X → X → ℝ) (u : ℕ → X) (x : X) :
    DistanceConvergesTo d u x = Tendsto (fun n ↦ d x (u n)) atTop (nhds 0) := rfl

/-- Characterization of `DistanceConvergesTo`. -/
@[simp, grind =]
lemma distanceConvergesTo_iff {d : X → X → ℝ} {u : ℕ → X} {x : X} :
    DistanceConvergesTo d u x ↔ Tendsto (fun n ↦ d x (u n)) atTop (nhds 0) := Iff.rfl

/-- $\varepsilon$-$N$ characterization of `DistanceConvergesTo` for any distance $d$. -/
theorem IsDistance.convergesTo_iff_eps {d : X → X → ℝ} (hd : IsDistance d) {u : ℕ → X} {x : X} :
    DistanceConvergesTo d u x ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, d x (u n) < ε := by
  rw [distanceConvergesTo_iff, Metric.tendsto_atTop]
  refine forall₂_congr fun ε _ ↦ exists_congr fun N ↦ forall₂_congr fun n _ ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg x (u n))]

/-- Shifting a convergent sequence preserves its limit. -/
theorem DistanceConvergesTo.shift {d : X → X → ℝ} {u : ℕ → X} {x : X}
    (hu : DistanceConvergesTo d u x) (k : ℕ) :
    DistanceConvergesTo d (fun n ↦ u (n + k)) x :=
  hu.comp (tendsto_add_atTop_nat k)

/-- Subsequences of a convergent sequence converge to the same limit. -/
theorem DistanceConvergesTo.subseq {d : X → X → ℝ} {u : ℕ → X} {x : X}
    (hu : DistanceConvergesTo d u x) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    DistanceConvergesTo d (u ∘ φ) x :=
  hu.comp hφ

/-- A distance $d$ is a *$C$-distance* (or *Cauchy distance*) if every convergent Cauchy sequence
in $(X, d)$ has a unique limit. -/
def IsCDistance (d : X → X → ℝ) : Prop :=
  IsDistance d ∧
    ∀ (u : ℕ → X) (x y : X),
      Metric.IsSemimetricCauchy d u →
      DistanceConvergesTo d u x → DistanceConvergesTo d u y → x = y

/-- Definitional unfolding of `IsCDistance`. -/
lemma isCDistance_def (d : X → X → ℝ) :
    IsCDistance d =
      (IsDistance d ∧
        ∀ (u : ℕ → X) (x y : X),
          Metric.IsSemimetricCauchy d u →
          DistanceConvergesTo d u x → DistanceConvergesTo d u y → x = y) := rfl

/-- Characterization of `IsCDistance`. -/
@[simp, grind =]
lemma isCDistance_iff {d : X → X → ℝ} :
    IsCDistance d ↔
      IsDistance d ∧
        ∀ (u : ℕ → X) (x y : X),
          Metric.IsSemimetricCauchy d u →
          DistanceConvergesTo d u x → DistanceConvergesTo d u y → x = y := Iff.rfl

lemma IsCDistance.isDistance {d : X → X → ℝ} (hd : IsCDistance d) : IsDistance d := hd.1

/-- A self-mapping $\varphi : X \to X$ is *contractive* on $(X, d)$ if
$d(\varphi(x), \varphi(y)) < d(x, y)$ whenever $d(x, y) > 0$. -/
def IsContractive (d : X → X → ℝ) (φ : X → X) : Prop :=
  ∀ x y : X, 0 < d x y → d (φ x) (φ y) < d x y

/-- Definitional unfolding of `IsContractive`. -/
lemma isContractive_def (d : X → X → ℝ) (φ : X → X) :
    IsContractive d φ = (∀ x y : X, 0 < d x y → d (φ x) (φ y) < d x y) := rfl

/-- Characterization of `IsContractive`. -/
@[simp, grind =]
lemma isContractive_iff {d : X → X → ℝ} {φ : X → X} :
    IsContractive d φ ↔ ∀ x y : X, 0 < d x y → d (φ x) (φ y) < d x y := Iff.rfl

/-- A self-mapping $\varphi : X \to X$ is a *contraction* on $(X, d)$ if there exists
$\lambda \in [0, 1)$ with $d(\varphi(x), \varphi(y)) \le \lambda d(x, y)$ for all $x, y$. -/
def IsContraction (d : X → X → ℝ) (φ : X → X) : Prop :=
  ∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 ∧ ∀ x y : X, d (φ x) (φ y) ≤ lam * d x y

/-- Definitional unfolding of `IsContraction`. -/
lemma isContraction_def (d : X → X → ℝ) (φ : X → X) :
    IsContraction d φ =
      (∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 ∧ ∀ x y : X, d (φ x) (φ y) ≤ lam * d x y) := rfl

/-- Characterization of `IsContraction`. -/
@[simp, grind =]
lemma isContraction_iff {d : X → X → ℝ} {φ : X → X} :
    IsContraction d φ ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 ∧ ∀ x y : X, d (φ x) (φ y) ≤ lam * d x y := Iff.rfl

/-- A self-mapping $\varphi : X \to X$ is *strongly asymptotically regular* on $(X, d)$ if
$d(\varphi^n(x), \varphi^{n+1}(x)) + d(\varphi^{n+1}(x), \varphi^n(x)) \to 0$ for all $x$. -/
def IsStronglyAsymptoticallyRegular (d : X → X → ℝ) (φ : X → X) : Prop :=
  ∀ x : X,
    Tendsto (fun n ↦ d (φ^[n] x) (φ^[n + 1] x) + d (φ^[n + 1] x) (φ^[n] x)) atTop (nhds 0)

/-- Definitional unfolding of `IsStronglyAsymptoticallyRegular`. -/
lemma isStronglyAsymptoticallyRegular_def (d : X → X → ℝ) (φ : X → X) :
    IsStronglyAsymptoticallyRegular d φ =
      (∀ x : X,
        Tendsto (fun n ↦ d (φ^[n] x) (φ^[n + 1] x) + d (φ^[n + 1] x) (φ^[n] x))
          atTop (nhds 0)) := rfl

/-- Characterization of `IsStronglyAsymptoticallyRegular`. -/
@[simp, grind =]
lemma isStronglyAsymptoticallyRegular_iff {d : X → X → ℝ} {φ : X → X} :
    IsStronglyAsymptoticallyRegular d φ ↔
      ∀ x : X,
        Tendsto (fun n ↦ d (φ^[n] x) (φ^[n + 1] x) + d (φ^[n + 1] x) (φ^[n] x))
          atTop (nhds 0) := Iff.rfl

end Definitions

section HierarchyAndBridges

variable {X : Type*}

/-- `Metric.semimetricTopology d` coincides with `Metric.weakMetricTopology d`. -/
theorem semimetricTopology_eq_weakMetricTopology (d : X → X → ℝ) :
    Metric.semimetricTopology d = Metric.weakMetricTopology d := by
  ext U
  rw [Metric.isOpen_semimetricTopology_iff, Metric.isOpen_weakMetricTopology_iff]
  rfl

/-- `Metric.semimetricTopology d` coincides with `BMetric.inducedTopology d`. -/
theorem semimetricTopology_eq_bMetricInducedTopology (d : X → X → ℝ) :
    Metric.semimetricTopology d = BMetric.inducedTopology d := by
  ext U
  rw [Metric.isOpen_semimetricTopology_iff, BMetric.isOpen_inducedTopology_iff]
  rfl

/-- For symmetric distances, `BMetric.ConvergesTo` agrees with `DistanceConvergesTo`. -/
theorem IsSymmetric.bMetricConvergesTo_iff {d : X → X → ℝ} (hd : IsSymmetric d)
    {u : ℕ → X} {x : X} :
    BMetric.ConvergesTo d u x ↔ DistanceConvergesTo d u x := by
  simp only [BMetric.convergesTo_iff, distanceConvergesTo_iff]
  exact iff_of_eq (congrArg (fun f ↦ Tendsto f atTop (nhds 0)) (funext fun n ↦ hd.comm (u n) x))

/-- For symmetric distances, `BMetric.IsCauchySeq` agrees with `Metric.IsSemimetricCauchy`. -/
theorem IsSymmetric.bMetricIsCauchySeq_iff {d : X → X → ℝ} (_hd : IsSymmetric d) {u : ℕ → X} :
    BMetric.IsCauchySeq d u ↔ Metric.IsSemimetricCauchy d u := by
  simp only [BMetric.isCauchySeq_iff, Metric.isSemimetricCauchy_iff]
  exact forall₂_congr fun _ _ ↦ exists_congr fun _ ↦
    ⟨fun h m n hm hn ↦ h m hm n hn, fun h m hm n hn ↦ h hm hn⟩

/-- For symmetric distances, `BMetric.IsComplete` agrees with `Metric.IsSemimetricComplete`. -/
theorem IsSymmetric.bMetricIsComplete_iff {d : X → X → ℝ} (hd : IsSymmetric d) :
    BMetric.IsComplete d ↔ Metric.IsSemimetricComplete d := by
  simp only [BMetric.isComplete_iff, Metric.isSemimetricComplete_iff]
  refine forall_congr' fun u ↦ imp_congr hd.bMetricIsCauchySeq_iff (exists_congr fun x ↦ ?_)
  exact iff_of_eq (congrArg (fun f ↦ Tendsto f atTop (nhds 0)) (funext fun n ↦ hd.comm (u n) x))

/-- Every quasimetric is an $F$-distance. -/
theorem IsQuasimetric.isFDistance {d : X → X → ℝ} (hd : IsQuasimetric d) : IsFDistance d := by
  refine ⟨hd.isDistance, fun ε hε ↦ ⟨ε / 2, half_pos hε, fun x y z hxy hyz ↦ ?_⟩⟩
  linarith [hd.triangle x y z]

/-- Every quasimetric is an $N$-distance. -/
theorem IsQuasimetric.isNDistance {d : X → X → ℝ} (hd : IsQuasimetric d) : IsNDistance d :=
  hd.isFDistance.isNDistance

/-- Every metric is an $F$-symmetric distance. -/
theorem IsMetric.isFSymmetric {d : X → X → ℝ} (hd : IsMetric d) : IsFSymmetric d :=
  ⟨hd.isSymmetric, hd.isQuasimetric.isFDistance⟩

/-- Every $N$-symmetric space is an $H$-distance space (first half of Theorem 4.4(3)). -/
theorem IsNSymmetric.isHDistance {d : X → X → ℝ} (hd : IsNSymmetric d) : IsHDistance d := by
  refine ⟨hd.isSymmetric.isDistance, fun x y hxy ↦ ?_⟩
  have hpos : 0 < d x y := hd.isSymmetric.pos_of_ne hxy
  obtain ⟨δ, hδ, htri⟩ := hd.isNDistance.exists_le x (half_pos hpos)
  refine ⟨δ, hδ, Set.disjoint_left.mpr fun z hzx hzy ↦ ?_⟩
  have hxz : d x z ≤ δ := le_of_lt hzx
  have hyz : d z y ≤ δ := by
    rw [hd.isSymmetric.comm z y]
    exact le_of_lt hzy
  have hle := htri z y hxz hyz
  linarith

/-- Proposition 4.1(1): in a $C$-distance space $(X, d)$, $d(x, y) = 0 \iff x = y$. -/
theorem IsCDistance.eq_zero_iff {d : X → X → ℝ} (hd : IsCDistance d) {x y : X} :
    d x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun hxy ↦ by subst hxy; exact hd.isDistance.self x⟩
  let u : ℕ → X := fun _ ↦ y
  have hcauchy : Metric.IsSemimetricCauchy d u := by
    rw [Metric.isSemimetricCauchy_iff]
    intro ε hε
    exact ⟨0, fun _ _ _ _ ↦ by simpa [u, hd.isDistance.self y] using hε⟩
  have huy : DistanceConvergesTo d u y := by
    simp [DistanceConvergesTo, u, hd.isDistance.self y]
  have hux : DistanceConvergesTo d u x := by
    simp [DistanceConvergesTo, u, h0]
  exact hd.2 u x y hcauchy hux huy

/-- In a $C$-distance space, every singleton is closed in `Metric.semimetricTopology d`. -/
theorem IsCDistance.isClosed_singleton {d : X → X → ℝ} (hd : IsCDistance d) (b : X) :
    @IsClosed X (Metric.semimetricTopology d) {b} := by
  let _ : TopologicalSpace X := Metric.semimetricTopology d
  rw [← isOpen_compl_iff, Metric.isOpen_semimetricTopology_iff]
  intro x hx
  have hne : x ≠ b := hx
  have hpos : 0 < d x b := lt_of_le_of_ne (hd.isDistance.nonneg x b)
    (Ne.symm (mt hd.eq_zero_iff.mp hne))
  refine ⟨d x b, hpos, fun y hy hmem ↦ ?_⟩
  simp only [Set.mem_singleton_iff] at hmem
  subst hmem
  exact lt_irrefl _ (Set.mem_ofPred_eq.mp hy)

end HierarchyAndBridges

end Papers.arxiv_1701_00517
