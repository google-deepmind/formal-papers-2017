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

public import Papers.arxiv_1701_00517.DistanceTopology

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Compactness.Compact

/-!
# Product Distances on $X^m$ and Structural Preservation (Section 2, Proposition 2.3)

This module formalizes the two product distances $d^m$ (`prodMaxDist`) and $\bar{d}^m$
(`prodSumDist`) on `Fin m → X` from Section 2 of Choban and Berinde (`arXiv:1701.00517v1`) and
proves all ten preservation and equivalence assertions of Proposition 2.3, together with product
topology and compactness transfer for $N$-distance spaces.

## Main declarations

- `prodMaxDist`, `prodSumDist`, and their comparison and coordinatewise characterization lemmas.
- `isDistance_prodMaxDist`, `isDistance_prodSumDist`.
- Proposition 2.3(1)–(10):
  - (1) `isSymmetric_prodMaxDist`, `isSymmetric_prodSumDist`.
  - (2) `isQuasimetric_prodMaxDist`, `isQuasimetric_prodSumDist`.
  - (3) `isMetric_prodMaxDist`, `isMetric_prodSumDist`.
  - (4) `isFDistance_prodMaxDist`, `isFDistance_prodSumDist`.
  - (5) `isNDistance_prodMaxDist`, `isNDistance_prodSumDist`.
  - (6) `isHDistance_prodMaxDist`, `isHDistance_prodSumDist`.
  - (7) `isCDistance_prodMaxDist`, `isCDistance_prodSumDist`.
  - (8) `isSemimetricComplete_prodMaxDist`, `isSemimetricComplete_prodSumDist`.
  - (9) `isSDistance_prodMaxDist`, `isSDistance_prodSumDist`, `isSSymmetric_prodMaxDist`,
    `isSSymmetric_prodSumDist`.
  - (10) `areUniformlyEquiv_prodMaxDist_prodSumDist`,
    `distanceConvergesTo_prodMaxDist_iff_prodSumDist`,
    `isSemimetricCauchy_prodMaxDist_iff_prodSumDist`,
    `semimetricTopology_prodMaxDist_eq_prodSumDist`.
- `semimetricTopology_prodMaxDist_eq_pi` and `compactSpace_prodMaxDist`.

## Source correspondence

- `main.tex` (`arXiv:1701.00517v1`, Section 2):
  - Lines 300–304: `prodMaxDist`, `prodSumDist`, `isDistance_prodMaxDist`, `isDistance_prodSumDist`.
  - Lines 306–336 (Proposition 2.3 items 1–10): all ten preservation and uniform
    equivalence theorems above.

## Implementation notes

All ten assertions of Proposition 2.3 and the product-topology and compactness transfer theorems
are formalized directly for arbitrary $m \in \mathbb{N}$ on `Fin m → X`.
-/

public section

namespace Papers.arxiv_1701_00517

open Filter Set Finset
open scoped Topology

section ProductDefinitions

variable {X : Type*}

/-- The supremum product distance $d^m(x, y) = \sup_{i < m} d(x_i, y_i)$ on `Fin m → X`
(with $d^0 = 0$ on the empty product `Fin 0 → X`). -/
@[expose] noncomputable def prodMaxDist {m : ℕ} (d : X → X → ℝ) (x y : Fin m → X) : ℝ :=
  if hm : 0 < m then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun i ↦ d (x i) (y i))
  else 0

/-- Definitional unfolding of `prodMaxDist`. -/
lemma prodMaxDist_def {m : ℕ} (d : X → X → ℝ) (x y : Fin m → X) :
    prodMaxDist d x y =
      if hm : 0 < m then
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun i ↦ d (x i) (y i))
      else 0 := rfl

/-- On `Fin 0 → X`, `prodMaxDist` vanishes identically. -/
@[simp]
lemma prodMaxDist_zero (d : X → X → ℝ) (x y : Fin 0 → X) :
    prodMaxDist d x y = 0 := by
  simp [prodMaxDist_def]

/-- For positive $m$, `prodMaxDist` is the finite supremum `Finset.univ.sup'`. -/
lemma prodMaxDist_eq_sup' {m : ℕ} [NeZero m] (d : X → X → ℝ) (x y : Fin m → X) :
    prodMaxDist d x y = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ d (x i) (y i)) := by
  have hm : 0 < m := NeZero.pos m
  simp only [prodMaxDist_def, hm, ↓reduceDIte]

/-- Every coordinate distance is bounded above by `prodMaxDist`. -/
lemma le_prodMaxDist {m : ℕ} (d : X → X → ℝ) (x y : Fin m → X) (i : Fin m) :
    d (x i) (y i) ≤ prodMaxDist d x y := by
  have hm : 0 < m := i.pos
  simp only [prodMaxDist_def, hm, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ d (x j) (y j)) (Finset.mem_univ i)

/-- For `[NeZero m]`, `prodMaxDist d x y ≤ r` iff `d (x i) (y i) ≤ r` for every `i`. -/
lemma prodMaxDist_le_iff {m : ℕ} [NeZero m] {d : X → X → ℝ} {x y : Fin m → X} {r : ℝ} :
    prodMaxDist d x y ≤ r ↔ ∀ i : Fin m, d (x i) (y i) ≤ r := by
  rw [prodMaxDist_eq_sup', Finset.sup'_le_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- For `[NeZero m]`, `prodMaxDist d x y < r` iff `d (x i) (y i) < r` for every `i`. -/
lemma prodMaxDist_lt_iff {m : ℕ} [NeZero m] {d : X → X → ℝ} {x y : Fin m → X} {r : ℝ} :
    prodMaxDist d x y < r ↔ ∀ i : Fin m, d (x i) (y i) < r := by
  rw [prodMaxDist_eq_sup', Finset.sup'_lt_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- For any `m : ℕ` and `0 ≤ r`, `prodMaxDist d x y ≤ r` holds whenever every coordinate is
`≤ r`. -/
lemma prodMaxDist_le_of_forall {m : ℕ} {d : X → X → ℝ} {x y : Fin m → X} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i : Fin m, d (x i) (y i) ≤ r) : prodMaxDist d x y ≤ r := by
  by_cases hm : 0 < m
  · simp only [prodMaxDist_def, hm, ↓reduceDIte, Finset.sup'_le_iff]
    exact fun i _ ↦ h i
  · simp only [prodMaxDist_def, hm, ↓reduceDIte]
    exact hr

/-- For any `m : ℕ` and `0 < r`, `prodMaxDist d x y < r` holds whenever every coordinate is
`< r`. -/
lemma prodMaxDist_lt_of_forall {m : ℕ} {d : X → X → ℝ} {x y : Fin m → X} {r : ℝ} (hr : 0 < r)
    (h : ∀ i : Fin m, d (x i) (y i) < r) : prodMaxDist d x y < r := by
  by_cases hm : 0 < m
  · simp only [prodMaxDist_def, hm, ↓reduceDIte, Finset.sup'_lt_iff]
    exact fun i _ ↦ h i
  · simp only [prodMaxDist_def, hm, ↓reduceDIte]
    exact hr

/-- The sum product distance $\bar{d}^m(x, y) = \sum_{i < m} d(x_i, y_i)$ on `Fin m → X`. -/
@[expose] def prodSumDist {m : ℕ} (d : X → X → ℝ) (x y : Fin m → X) : ℝ :=
  ∑ i : Fin m, d (x i) (y i)

/-- Definitional unfolding of `prodSumDist`. -/
lemma prodSumDist_def {m : ℕ} (d : X → X → ℝ) (x y : Fin m → X) :
    prodSumDist d x y = ∑ i : Fin m, d (x i) (y i) := rfl

/-- Evaluation of `prodSumDist`. -/
@[simp]
lemma prodSumDist_apply {m : ℕ} (d : X → X → ℝ) (x y : Fin m → X) :
    prodSumDist d x y = ∑ i : Fin m, d (x i) (y i) := rfl

lemma prodMaxDist_nonneg {m : ℕ} {d : X → X → ℝ} (hd : IsDistance d) (x y : Fin m → X) :
    0 ≤ prodMaxDist d x y := by
  by_cases hm : 0 < m
  · exact (hd.nonneg (x ⟨0, hm⟩) (y ⟨0, hm⟩)).trans (le_prodMaxDist d x y ⟨0, hm⟩)
  · simp only [prodMaxDist_def, hm, ↓reduceDIte, le_refl]

lemma prodMaxDist_self {m : ℕ} {d : X → X → ℝ} (hd : IsDistance d) (x : Fin m → X) :
    prodMaxDist d x x = 0 :=
  le_antisymm (prodMaxDist_le_of_forall le_rfl fun i ↦ (hd.self (x i)).le)
    (prodMaxDist_nonneg hd x x)

lemma prodSumDist_nonneg {m : ℕ} {d : X → X → ℝ} (hd : IsDistance d) (x y : Fin m → X) :
    0 ≤ prodSumDist d x y :=
  Finset.sum_nonneg fun i _ ↦ hd.nonneg (x i) (y i)

lemma prodSumDist_self {m : ℕ} {d : X → X → ℝ} (hd : IsDistance d) (x : Fin m → X) :
    prodSumDist d x x = 0 := by
  simp [prodSumDist_apply, hd.self]

/-- Every coordinate distance is bounded above by `prodSumDist`. -/
lemma le_prodSumDist {m : ℕ} {d : X → X → ℝ} (hd : IsDistance d) (x y : Fin m → X) (i : Fin m) :
    d (x i) (y i) ≤ prodSumDist d x y :=
  Finset.single_le_sum (fun j _ ↦ hd.nonneg (x j) (y j)) (Finset.mem_univ i)

/-- Comparison $d^m(x, y) \le \bar{d}^m(x, y)$. -/
theorem prodMaxDist_le_prodSumDist {m : ℕ} {d : X → X → ℝ} (hd : IsDistance d) (x y : Fin m → X) :
    prodMaxDist d x y ≤ prodSumDist d x y :=
  prodMaxDist_le_of_forall (prodSumDist_nonneg hd x y) (le_prodSumDist hd x y)

/-- Comparison $\bar{d}^m(x, y) \le m \, d^m(x, y)$. -/
theorem prodSumDist_le_natCast_mul_prodMaxDist {m : ℕ} {d : X → X → ℝ} (x y : Fin m → X) :
    prodSumDist d x y ≤ (m : ℝ) * prodMaxDist d x y := by
  calc prodSumDist d x y = ∑ i : Fin m, d (x i) (y i) := rfl
    _ ≤ ∑ _i : Fin m, prodMaxDist d x y :=
      Finset.sum_le_sum fun i _ ↦ le_prodMaxDist d x y i
    _ = (m : ℝ) * prodMaxDist d x y := by
      simp

end ProductDefinitions

section Prop21

variable {X : Type*}

/-- $(X^m, d^m)$ is a distance space whenever $(X, d)$ is a distance space (Section 2). -/
theorem isDistance_prodMaxDist {d : X → X → ℝ} (hd : IsDistance d) (m : ℕ) :
    IsDistance (prodMaxDist d (m := m)) := by
  refine ⟨prodMaxDist_nonneg hd, fun x y ↦ ⟨fun hsum ↦ ?_, fun hxy ↦ ?_⟩⟩
  · ext i
    have h1 : d (x i) (y i) ≤ prodMaxDist d x y := le_prodMaxDist d x y i
    have h2 : d (y i) (x i) ≤ prodMaxDist d y x := le_prodMaxDist d y x i
    have hnn1 : 0 ≤ d (x i) (y i) := hd.nonneg (x i) (y i)
    have hnn2 : 0 ≤ d (y i) (x i) := hd.nonneg (y i) (x i)
    exact hd.add_eq_zero_iff.mp (by linarith)
  · subst hxy
    simp [prodMaxDist_self hd]

/-- $(X^m, \bar{d}^m)$ is a distance space whenever $(X, d)$ is a distance space (Section 2). -/
theorem isDistance_prodSumDist {d : X → X → ℝ} (hd : IsDistance d) (m : ℕ) :
    IsDistance (prodSumDist d (m := m)) := by
  refine ⟨prodSumDist_nonneg hd, fun x y ↦ ⟨fun hsum ↦ ?_, fun hxy ↦ ?_⟩⟩
  · ext i
    have h1 : d (x i) (y i) ≤ prodSumDist d x y := le_prodSumDist hd x y i
    have h2 : d (y i) (x i) ≤ prodSumDist d y x := le_prodSumDist hd y x i
    have hnn1 : 0 ≤ d (x i) (y i) := hd.nonneg (x i) (y i)
    have hnn2 : 0 ≤ d (y i) (x i) := hd.nonneg (y i) (x i)
    exact hd.add_eq_zero_iff.mp (by linarith)
  · subst hxy
    simp [hd.self]

/-- Proposition 2.3(1) for $d^m$: if $d$ is symmetric, then so is $d^m$. -/
theorem isSymmetric_prodMaxDist {d : X → X → ℝ} (hd : IsSymmetric d) (m : ℕ) :
    IsSymmetric (prodMaxDist d (m := m)) := by
  refine ⟨isDistance_prodMaxDist hd.isDistance m, fun x y ↦ ?_⟩
  simp only [prodMaxDist_def, hd.comm]

/-- Proposition 2.3(1) for $\bar{d}^m$: if $d$ is symmetric, then so is $\bar{d}^m$. -/
theorem isSymmetric_prodSumDist {d : X → X → ℝ} (hd : IsSymmetric d) (m : ℕ) :
    IsSymmetric (prodSumDist d (m := m)) := by
  refine ⟨isDistance_prodSumDist hd.isDistance m, fun x y ↦ ?_⟩
  simp only [prodSumDist_apply, hd.comm]

/-- Proposition 2.3(2) for $d^m$: if $d$ is a quasimetric, then so is $d^m$. -/
theorem isQuasimetric_prodMaxDist {d : X → X → ℝ} (hd : IsQuasimetric d) (m : ℕ) :
    IsQuasimetric (prodMaxDist d (m := m)) := by
  refine ⟨isDistance_prodMaxDist hd.isDistance m, fun x y z ↦ ?_⟩
  refine prodMaxDist_le_of_forall
    (add_nonneg (prodMaxDist_nonneg hd.isDistance x y) (prodMaxDist_nonneg hd.isDistance y z))
    fun i ↦ ?_
  calc d (x i) (z i) ≤ d (x i) (y i) + d (y i) (z i) := hd.triangle (x i) (y i) (z i)
    _ ≤ prodMaxDist d x y + prodMaxDist d y z :=
      add_le_add (le_prodMaxDist d x y i) (le_prodMaxDist d y z i)

/-- Proposition 2.3(2) for $\bar{d}^m$: if $d$ is a quasimetric, then so is $\bar{d}^m$. -/
theorem isQuasimetric_prodSumDist {d : X → X → ℝ} (hd : IsQuasimetric d) (m : ℕ) :
    IsQuasimetric (prodSumDist d (m := m)) := by
  refine ⟨isDistance_prodSumDist hd.isDistance m, fun x y z ↦ ?_⟩
  simp only [prodSumDist_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ hd.triangle (x i) (y i) (z i)

/-- Proposition 2.3(3) for $d^m$: if $d$ is a metric, then so is $d^m$. -/
theorem isMetric_prodMaxDist {d : X → X → ℝ} (hd : IsMetric d) (m : ℕ) :
    IsMetric (prodMaxDist d (m := m)) :=
  ⟨isSymmetric_prodMaxDist hd.isSymmetric m, isQuasimetric_prodMaxDist hd.isQuasimetric m⟩

/-- Proposition 2.3(3) for $\bar{d}^m$: if $d$ is a metric, then so is $\bar{d}^m$. -/
theorem isMetric_prodSumDist {d : X → X → ℝ} (hd : IsMetric d) (m : ℕ) :
    IsMetric (prodSumDist d (m := m)) :=
  ⟨isSymmetric_prodSumDist hd.isSymmetric m, isQuasimetric_prodSumDist hd.isQuasimetric m⟩

/-- Proposition 2.3(4) for $d^m$: if $d$ is an $F$-distance, then so is $d^m$. -/
theorem isFDistance_prodMaxDist {d : X → X → ℝ} (hd : IsFDistance d) (m : ℕ) :
    IsFDistance (prodMaxDist d (m := m)) := by
  refine ⟨isDistance_prodMaxDist hd.isDistance m, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, htri⟩ := hd.exists_le hε
  refine ⟨δ, hδ, fun x y z hxy hyz ↦ prodMaxDist_le_of_forall hε.le fun i ↦ ?_⟩
  exact htri (x i) (y i) (z i) ((le_prodMaxDist d x y i).trans hxy)
    ((le_prodMaxDist d y z i).trans hyz)

/-- Proposition 2.3(4) for $\bar{d}^m$: if $d$ is an $F$-distance, then so is $\bar{d}^m$. -/
theorem isFDistance_prodSumDist {d : X → X → ℝ} (hd : IsFDistance d) (m : ℕ) :
    IsFDistance (prodSumDist d (m := m)) := by
  refine ⟨isDistance_prodSumDist hd.isDistance m, fun ε hε ↦ ?_⟩
  by_cases hm : m = 0
  · subst hm
    refine ⟨1, zero_lt_one, fun x y z _ _ ↦ ?_⟩
    simp [prodSumDist_apply, hε.le]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    obtain ⟨δ, hδ, htri⟩ := hd.exists_le (div_pos hε hm_pos)
    refine ⟨δ, hδ, fun x y z hxy hyz ↦ ?_⟩
    calc prodSumDist d x z = ∑ i : Fin m, d (x i) (z i) := rfl
      _ ≤ ∑ _i : Fin m, ε / (m : ℝ) := Finset.sum_le_sum fun i _ ↦
        htri (x i) (y i) (z i) ((le_prodSumDist hd.isDistance x y i).trans hxy)
          ((le_prodSumDist hd.isDistance y z i).trans hyz)
      _ = (m : ℝ) * (ε / (m : ℝ)) := by simp
      _ = ε := mul_div_cancel₀ ε hm_pos.ne'

/-- Proposition 2.3(5) for $d^m$: if $d$ is an $N$-distance, then so is $d^m$. -/
theorem isNDistance_prodMaxDist {d : X → X → ℝ} (hd : IsNDistance d) (m : ℕ) :
    IsNDistance (prodMaxDist d (m := m)) := by
  refine ⟨isDistance_prodMaxDist hd.isDistance m, fun x ε hε ↦ ?_⟩
  by_cases hm : m = 0
  · subst hm
    refine ⟨1, zero_lt_one, fun y z _ _ ↦ ?_⟩
    simp [hε.le]
  · have : NeZero m := ⟨hm⟩
    choose δ hδ_pos hδ_tri using fun i : Fin m ↦ hd.exists_le (x i) hε
    let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ_pos i
    refine ⟨δ₀, hδ₀_pos, fun y z hxy hyz ↦ prodMaxDist_le_of_forall hε.le fun i ↦ ?_⟩
    have hδi : δ₀ ≤ δ i := Finset.inf'_le δ (Finset.mem_univ i)
    exact hδ_tri i (y i) (z i) ((le_prodMaxDist d x y i).trans (hxy.trans hδi))
      ((le_prodMaxDist d y z i).trans (hyz.trans hδi))

/-- Proposition 2.3(5) for $\bar{d}^m$: if $d$ is an $N$-distance, then so is $\bar{d}^m$. -/
theorem isNDistance_prodSumDist {d : X → X → ℝ} (hd : IsNDistance d) (m : ℕ) :
    IsNDistance (prodSumDist d (m := m)) := by
  refine ⟨isDistance_prodSumDist hd.isDistance m, fun x ε hε ↦ ?_⟩
  by_cases hm : m = 0
  · subst hm
    refine ⟨1, zero_lt_one, fun y z _ _ ↦ ?_⟩
    simp [prodSumDist_apply, hε.le]
  · have : NeZero m := ⟨hm⟩
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    choose δ hδ_pos hδ_tri using fun i : Fin m ↦ hd.exists_le (x i) (div_pos hε hm_pos)
    let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ_pos i
    refine ⟨δ₀, hδ₀_pos, fun y z hxy hyz ↦ ?_⟩
    have hcoord : ∀ i : Fin m, d (x i) (z i) ≤ ε / (m : ℝ) := fun i ↦ by
      have hδi : δ₀ ≤ δ i := Finset.inf'_le δ (Finset.mem_univ i)
      exact hδ_tri i (y i) (z i)
        ((le_prodSumDist hd.isDistance x y i).trans (hxy.trans hδi))
        ((le_prodSumDist hd.isDistance y z i).trans (hyz.trans hδi))
    calc prodSumDist d x z = ∑ i : Fin m, d (x i) (z i) := rfl
      _ ≤ ∑ _i : Fin m, ε / (m : ℝ) := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (m : ℝ) * (ε / (m : ℝ)) := by simp
      _ = ε := mul_div_cancel₀ ε hm_pos.ne'

/-- Proposition 2.3(6) for $d^m$: if $d$ is an $H$-distance, then so is $d^m$. -/
theorem isHDistance_prodMaxDist {d : X → X → ℝ} (hd : IsHDistance d) (m : ℕ) :
    IsHDistance (prodMaxDist d (m := m)) := by
  refine ⟨isDistance_prodMaxDist hd.isDistance m, fun x y hxy ↦ ?_⟩
  have hex : ∃ i : Fin m, x i ≠ y i := by
    by_contra! hall
    exact hxy (funext hall)
  obtain ⟨i, hi⟩ := hex
  obtain ⟨δ, hδ, hdisj⟩ := hd.2 hi
  refine ⟨δ, hδ, Set.disjoint_left.mpr fun z hzx hzy ↦ ?_⟩
  have h1 : d (x i) (z i) < δ := (le_prodMaxDist d x z i).trans_lt hzx
  have h2 : d (y i) (z i) < δ := (le_prodMaxDist d y z i).trans_lt hzy
  exact (Set.disjoint_left.mp hdisj) h1 h2

/-- Proposition 2.3(6) for $\bar{d}^m$: if $d$ is an $H$-distance, then so is $\bar{d}^m$. -/
theorem isHDistance_prodSumDist {d : X → X → ℝ} (hd : IsHDistance d) (m : ℕ) :
    IsHDistance (prodSumDist d (m := m)) := by
  refine ⟨isDistance_prodSumDist hd.isDistance m, fun x y hxy ↦ ?_⟩
  obtain ⟨δ, hδ, hdisj⟩ := (isHDistance_prodMaxDist hd m).2 hxy
  refine ⟨δ, hδ, Set.disjoint_left.mpr fun z hzx hzy ↦ ?_⟩
  have h1 : prodMaxDist d x z < δ := (prodMaxDist_le_prodSumDist hd.isDistance x z).trans_lt hzx
  have h2 : prodMaxDist d y z < δ := (prodMaxDist_le_prodSumDist hd.isDistance y z).trans_lt hzy
  exact (Set.disjoint_left.mp hdisj) h1 h2

/-- Proposition 2.3(10): $d^m$ and $\bar{d}^m$ are uniformly equivalent on `Fin m → X`. -/
theorem areUniformlyEquiv_prodMaxDist_prodSumDist {d : X → X → ℝ}
    (hd : IsDistance d) (m : ℕ) :
    Metric.AreUniformlyEquiv (prodMaxDist d (m := m)) (prodSumDist d (m := m)) := by
  rw [Metric.areUniformlyEquiv_iff]
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ⟨ε, hε, fun x y hxy ↦
    (prodMaxDist_le_prodSumDist hd x y).trans_lt hxy⟩⟩
  by_cases hm : m = 0
  · subst hm
    refine ⟨1, zero_lt_one, fun x y _ ↦ ?_⟩
    simp [prodSumDist_apply, hε]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    refine ⟨ε / (m : ℝ), div_pos hε hm_pos, fun x y hxy ↦ ?_⟩
    calc prodSumDist d x y ≤ (m : ℝ) * prodMaxDist d x y :=
          prodSumDist_le_natCast_mul_prodMaxDist x y
      _ < (m : ℝ) * (ε / (m : ℝ)) := mul_lt_mul_of_pos_left hxy hm_pos
      _ = ε := mul_div_cancel₀ ε hm_pos.ne'

/-- Proposition 2.3(10): $d^m$-convergence and $\bar{d}^m$-convergence agree. -/
theorem distanceConvergesTo_prodMaxDist_iff_prodSumDist {m : ℕ} {d : X → X → ℝ}
    (hd : IsDistance d) {u : ℕ → Fin m → X} {x : Fin m → X} :
    DistanceConvergesTo (prodMaxDist d) u x ↔ DistanceConvergesTo (prodSumDist d) u x := by
  simp only [distanceConvergesTo_iff]
  exact (areUniformlyEquiv_prodMaxDist_prodSumDist hd m).tendsto_zero_iff
    (prodMaxDist_nonneg hd) (prodSumDist_nonneg hd)

/-- Proposition 2.3(10): $d^m$-Cauchy sequences and $\bar{d}^m$-Cauchy sequences agree. -/
theorem isSemimetricCauchy_prodMaxDist_iff_prodSumDist {m : ℕ} {d : X → X → ℝ}
    (hd : IsDistance d) {u : ℕ → Fin m → X} :
    Metric.IsSemimetricCauchy (prodMaxDist d) u ↔ Metric.IsSemimetricCauchy (prodSumDist d) u :=
  (areUniformlyEquiv_prodMaxDist_prodSumDist hd m).isSemimetricCauchy_iff

/-- Proposition 2.3(10): $d^m$ and $\bar{d}^m$ induce the same topology on `Fin m → X`. -/
theorem semimetricTopology_prodMaxDist_eq_prodSumDist {d : X → X → ℝ}
    (hd : IsDistance d) (m : ℕ) :
    Metric.semimetricTopology (prodMaxDist d (m := m)) =
      Metric.semimetricTopology (prodSumDist d (m := m)) :=
  (areUniformlyEquiv_prodMaxDist_prodSumDist hd m).semimetricTopology_eq

/-- Coordinatewise characterization of convergence in `prodMaxDist d`. -/
theorem distanceConvergesTo_prodMaxDist_iff {m : ℕ} {d : X → X → ℝ} (hd : IsDistance d)
    {u : ℕ → Fin m → X} {x : Fin m → X} :
    DistanceConvergesTo (prodMaxDist d) u x ↔
      ∀ i : Fin m, DistanceConvergesTo d (fun n ↦ u n i) (x i) := by
  constructor
  · intro h i
    rw [hd.convergesTo_iff_eps]
    intro ε hε
    obtain ⟨N, hN⟩ := ((isDistance_prodMaxDist hd m).convergesTo_iff_eps.mp h) ε hε
    exact ⟨N, fun n hn ↦ (le_prodMaxDist d x (u n) i).trans_lt (hN n hn)⟩
  · intro hall
    rw [(isDistance_prodMaxDist hd m).convergesTo_iff_eps]
    intro ε hε
    by_cases hm : m = 0
    · subst hm
      exact ⟨0, fun n _ ↦ by simp [hε]⟩
    · have : NeZero m := ⟨hm⟩
      choose N hN using fun i : Fin m ↦ (hd.convergesTo_iff_eps.mp (hall i)) ε hε
      refine ⟨Finset.univ.sup N, fun n hn ↦ (prodMaxDist_lt_iff).mpr fun i ↦ ?_⟩
      exact hN i n ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans hn)

/-- Coordinatewise characterization of Cauchy sequences in `prodMaxDist d`. -/
theorem isSemimetricCauchy_prodMaxDist_iff {m : ℕ} {d : X → X → ℝ} (_hd : IsDistance d)
    {u : ℕ → Fin m → X} :
    Metric.IsSemimetricCauchy (prodMaxDist d) u ↔
      ∀ i : Fin m, Metric.IsSemimetricCauchy d (fun n ↦ u n i) := by
  simp only [Metric.isSemimetricCauchy_iff]
  constructor
  · intro h i ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun k l hk hl ↦ (le_prodMaxDist d (u k) (u l) i).trans_lt (hN hk hl)⟩
  · intro hall ε hε
    by_cases hm : m = 0
    · subst hm
      exact ⟨0, fun k l _ _ ↦ by simp [hε]⟩
    · have : NeZero m := ⟨hm⟩
      choose N hN using fun i : Fin m ↦ hall i ε hε
      refine ⟨Finset.univ.sup N, fun k l hk hl ↦ (prodMaxDist_lt_iff).mpr fun i ↦ ?_⟩
      have hiN : N i ≤ Finset.univ.sup N := Finset.le_sup (f := N) (Finset.mem_univ i)
      exact hN i (hiN.trans hk) (hiN.trans hl)

/-- Proposition 2.3(7) for $d^m$: if $(X, d)$ is a $C$-distance space, then so is $(X^m, d^m)$. -/
theorem isCDistance_prodMaxDist {d : X → X → ℝ} (hd : IsCDistance d) (m : ℕ) :
    IsCDistance (prodMaxDist d (m := m)) := by
  refine ⟨isDistance_prodMaxDist hd.isDistance m, fun u x y hcauchy hux huy ↦ ?_⟩
  rw [isSemimetricCauchy_prodMaxDist_iff hd.isDistance] at hcauchy
  rw [distanceConvergesTo_prodMaxDist_iff hd.isDistance] at hux huy
  ext i
  exact hd.2 (fun n ↦ u n i) (x i) (y i) (hcauchy i) (hux i) (huy i)

/-- Proposition 2.3(7) for $\bar{d}^m$: if $(X, d)$ is a $C$-distance space, then so is
$(X^m, \bar{d}^m)$. -/
theorem isCDistance_prodSumDist {d : X → X → ℝ} (hd : IsCDistance d) (m : ℕ) :
    IsCDistance (prodSumDist d (m := m)) := by
  refine ⟨isDistance_prodSumDist hd.isDistance m, fun u x y hcauchy hux huy ↦ ?_⟩
  rw [← isSemimetricCauchy_prodMaxDist_iff_prodSumDist hd.isDistance] at hcauchy
  rw [← distanceConvergesTo_prodMaxDist_iff_prodSumDist hd.isDistance] at hux huy
  exact (isCDistance_prodMaxDist hd m).2 u x y hcauchy hux huy

/-- Proposition 2.3(8) for $d^m$: completeness of $(X, d)$ implies completeness of $(X^m, d^m)$. -/
theorem isSemimetricComplete_prodMaxDist {d : X → X → ℝ} (hd : IsDistance d)
    (hc : Metric.IsSemimetricComplete d) (m : ℕ) :
    Metric.IsSemimetricComplete (prodMaxDist d (m := m)) := by
  rw [Metric.isSemimetricComplete_iff] at hc ⊢
  intro u hu
  rw [isSemimetricCauchy_prodMaxDist_iff hd] at hu
  choose x hx using fun i : Fin m ↦ hc (fun n ↦ u n i) (hu i)
  exact ⟨x, (distanceConvergesTo_prodMaxDist_iff hd).mpr hx⟩

/-- Proposition 2.3(8) for $\bar{d}^m$: completeness of $(X, d)$ implies completeness of
$(X^m, \bar{d}^m)$. -/
theorem isSemimetricComplete_prodSumDist {d : X → X → ℝ} (hd : IsDistance d)
    (hc : Metric.IsSemimetricComplete d) (m : ℕ) :
    Metric.IsSemimetricComplete (prodSumDist d (m := m)) := by
  rw [← (areUniformlyEquiv_prodMaxDist_prodSumDist hd m).isSemimetricComplete_iff
    (prodMaxDist_nonneg hd) (prodSumDist_nonneg hd)]
  exact isSemimetricComplete_prodMaxDist hd hc m

/-- Proposition 2.3(9) for $d^m$: if $d$ is an $s$-distance, then so is $d^m$. -/
theorem isSDistance_prodMaxDist {s : ℝ} {d : X → X → ℝ} (hd : IsSDistance s d) (m : ℕ) :
    IsSDistance s (prodMaxDist d (m := m)) := by
  refine ⟨hd.pos, isDistance_prodMaxDist hd.isDistance m, fun x y z ↦ ?_⟩
  refine prodMaxDist_le_of_forall (mul_nonneg hd.pos.le
    (add_nonneg (prodMaxDist_nonneg hd.isDistance x z) (prodMaxDist_nonneg hd.isDistance z y)))
    fun i ↦ ?_
  calc d (x i) (y i) ≤ s * (d (x i) (z i) + d (z i) (y i)) := hd.triangle (x i) (y i) (z i)
    _ ≤ s * (prodMaxDist d x z + prodMaxDist d z y) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (le_prodMaxDist d x z i) (le_prodMaxDist d z y i)) hd.pos.le

/-- Proposition 2.3(9) for $\bar{d}^m$: if $d$ is an $s$-distance, then so is $\bar{d}^m$. -/
theorem isSDistance_prodSumDist {s : ℝ} {d : X → X → ℝ} (hd : IsSDistance s d) (m : ℕ) :
    IsSDistance s (prodSumDist d (m := m)) := by
  refine ⟨hd.pos, isDistance_prodSumDist hd.isDistance m, fun x y z ↦ ?_⟩
  calc prodSumDist d x y = ∑ i : Fin m, d (x i) (y i) := rfl
    _ ≤ ∑ i : Fin m, s * (d (x i) (z i) + d (z i) (y i)) :=
      Finset.sum_le_sum fun i _ ↦ hd.triangle (x i) (y i) (z i)
    _ = s * ∑ i : Fin m, (d (x i) (z i) + d (z i) (y i)) := by
      rw [Finset.mul_sum]
    _ = s * (prodSumDist d x z + prodSumDist d z y) := by
      rw [Finset.sum_add_distrib, prodSumDist_apply, prodSumDist_apply]

/-- Symmetric $s$-distance spaces are closed under $d^m$. -/
theorem isSSymmetric_prodMaxDist {s : ℝ} {d : X → X → ℝ} (hd : IsSSymmetric s d) (m : ℕ) :
    IsSSymmetric s (prodMaxDist d (m := m)) :=
  ⟨isSymmetric_prodMaxDist hd.isSymmetric m, isSDistance_prodMaxDist hd.isSDistance m⟩

/-- Symmetric $s$-distance spaces are closed under $\bar{d}^m$. -/
theorem isSSymmetric_prodSumDist {s : ℝ} {d : X → X → ℝ} (hd : IsSSymmetric s d) (m : ℕ) :
    IsSSymmetric s (prodSumDist d (m := m)) :=
  ⟨isSymmetric_prodSumDist hd.isSymmetric m, isSDistance_prodSumDist hd.isSDistance m⟩

end Prop21

section ProductTopology

variable {X : Type*}

/-- For an $N$-distance space $(X, d)$, `Metric.semimetricTopology (prodMaxDist d)` coincides with
the product topology on `Fin m → X`. -/
theorem semimetricTopology_prodMaxDist_eq_pi {d : X → X → ℝ} (hd : IsNDistance d)
    (m : ℕ) :
    Metric.semimetricTopology (prodMaxDist d (m := m)) =
      @Pi.topologicalSpace (Fin m) (fun _ ↦ X) (fun _ ↦ Metric.semimetricTopology d) := by
  let tX : TopologicalSpace X := Metric.semimetricTopology d
  let tProd : TopologicalSpace (Fin m → X) := @Pi.topologicalSpace (Fin m) (fun _ ↦ X) (fun _ ↦ tX)
  let tMax : TopologicalSpace (Fin m → X) := Metric.semimetricTopology (prodMaxDist d (m := m))
  let _ : TopologicalSpace X := tX
  ext U
  rw [Metric.isOpen_semimetricTopology_iff, isOpen_pi_iff]
  constructor
  · intro hU x hxU
    obtain ⟨r, hr, hrU⟩ := hU x hxU
    choose V hV_sub hV_open hxV using fun i : Fin m ↦
      _root_.mem_nhds_iff.mp (hd.forwardOpenBall_mem_nhds (x i) hr)
    refine ⟨Finset.univ, V, fun i _ ↦ ⟨hV_open i, hxV i⟩, fun y hy ↦ hrU ?_⟩
    exact prodMaxDist_lt_of_forall hr fun i ↦ hV_sub i (hy i (Finset.mem_univ i))
  · intro hU x hxU
    obtain ⟨I, V, hV, hVU⟩ := hU x hxU
    by_cases hI : I.Nonempty
    · choose r hr_pos hrV using fun i : I ↦
        (Metric.isOpen_semimetricTopology_iff.mp (hV i.1 i.2).1) (x i.1) (hV i.1 i.2).2
      have hneI : (Finset.univ : Finset I).Nonempty := Finset.univ_nonempty_iff.mpr hI.coe_sort
      let r₀ : ℝ := Finset.univ.inf' hneI r
      have hr₀_pos : 0 < r₀ := (Finset.lt_inf'_iff hneI).mpr fun i _ ↦ hr_pos i
      refine ⟨r₀, hr₀_pos, fun y hy ↦ hVU fun i hiI ↦ hrV ⟨i, hiI⟩ ?_⟩
      have hr_le : r₀ ≤ r ⟨i, hiI⟩ := Finset.inf'_le r (Finset.mem_univ ⟨i, hiI⟩)
      exact (le_prodMaxDist d x y i).trans_lt (lt_of_lt_of_le hy hr_le)
    · rw [Finset.not_nonempty_iff_eq_empty] at hI
      subst hI
      refine ⟨1, zero_lt_one, fun y _ ↦ hVU fun i hi ↦ absurd hi (Finset.notMem_empty i)⟩

/-- If $(X, d)$ is a compact $N$-distance space, then $(X^m, d^m)$ is compact. -/
theorem compactSpace_prodMaxDist {d : X → X → ℝ} (hd : IsNDistance d)
    (hcomp : @CompactSpace X (Metric.semimetricTopology d)) (m : ℕ) :
    @CompactSpace (Fin m → X) (Metric.semimetricTopology (prodMaxDist d (m := m))) := by
  rw [semimetricTopology_prodMaxDist_eq_pi hd m]
  let _ : TopologicalSpace X := Metric.semimetricTopology d
  exact Pi.compactSpace

end ProductTopology

end Papers.arxiv_1701_00517
