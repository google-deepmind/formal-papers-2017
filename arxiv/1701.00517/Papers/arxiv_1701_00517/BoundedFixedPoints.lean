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

public import Papers.arxiv_1701_00517.MultipleContractions

import Mathlib.Topology.MetricSpace.Basic

/-!
# Bounded Orbits and Multiple Fixed Points in $C$-Distance Spaces (Section 4)

This module formalizes the first half of Section 4 of Choban and Berinde (`arXiv:1701.00517v1`):
Picard orbits $O(F, \lambda, a)$, $(F, \lambda)$-boundedness, Proposition 4.1(2), Corollary 4.2,
and Theorem 4.3, together with explicit counterexamples repairing subtle edge cases in
Proposition 4.1(2) and Corollary 4.2.

## Main declarations

- `picardSeq`, `IsOrbitBounded`, `isOrbitBounded_iff_prodSumDist`, `IsSpaceBounded`.
- `prop_4_1_part2_isMultipleFixedPt` and `prop_4_1_part2_of_continuousAt` (Proposition 4.1(2)),
  plus `exists_not_isMultipleFixedPt_of_discontinuous`.
- Corollary 4.2:
  - Continuity: `first_coro_4_1_continuous_F_prodMaxDist`,
    `first_coro_4_1_continuous_F_prodSumDist`, `first_coro_4_1_continuous_lambdaMap_prodMaxDist`,
    `first_coro_4_1_continuous_lambdaMap_prodSumDist`.
  - Nonemptiness & closedness of fixed-point locus:
    `first_coro_4_1_nonempty_fixedPt_prodMaxDist`, `first_coro_4_1_nonempty_fixedPt_prodSumDist`,
    `first_coro_4_1_isClosed_fixedPt_of_isHDistance_prodMaxDist`,
    `first_coro_4_1_isClosed_fixedPt_of_isHDistance_prodSumDist`,
    `first_coro_4_1_isClosed_fixedPt_of_le_one_prodMaxDist`.
  - Uniqueness for $k \le 1$: `first_coro_4_1_existsUnique_prodMaxDist`,
    `first_coro_4_1_existsUnique_prodSumDist`.
  - Edge-case counterexamples: `exists_first_coro_4_1_fixedPt_not_closed_of_one_lt`,
    `exists_first_coro_4_1_not_unique_prodSumDist`.
- Theorem 4.3: `theorem_4_1_part1`, unconditional `theorem_4_1_part2` (arbitrary $\lambda$), and
  `theorem_4_1_part2_of_card_le` (direct $\bar{d}^m$-contraction route under `card ≤ m`).

## Source correspondence

- `main.tex` (`arXiv:1701.00517v1`, Section 4):
  - Lines 422–430: `picardSeq`, `IsOrbitBounded`, `isOrbitBounded_iff_prodSumDist`,
    `IsSpaceBounded`.
  - Lines 436–447 (Proposition 4.1(2)): `prop_4_1_part2_isMultipleFixedPt`,
    `prop_4_1_part2_of_continuousAt`.
  - Lines 450–463 (Corollary 4.2): continuity, nonemptiness, closedness, and uniqueness theorems
    above.
  - Lines 466–481 (Theorem 4.3): `theorem_4_1_part1`, `theorem_4_1_part2`,
    `theorem_4_1_part2_of_card_le`.

## Implementation notes

- In Proposition 4.1(2) (lines 436–441), the statement omits continuity of $\lambda F$; on
  $(\mathbb{R}, |\cdot|)$ with $m = 1$, $F(0) = 1$ and $F(x) = x / 2$ for $x \ne 0$, the Picard
  sequence from $1$ is Cauchy and converges to $0$, yet $0$ is not a fixed point
  (`exists_not_isMultipleFixedPt_of_discontinuous`).
- In Corollary 4.2 (lines 450–463):
  1. For $k > 1$ in a complete $C$-distance space that is not an $H$-distance space,
     $\mathrm{Fix}(F)$ need not be closed (`exists_first_coro_4_1_fixedPt_not_closed_of_one_lt`).
     Closedness holds for all $k > 0$ when $(X, d)$ is an $H$-distance space, and for all complete
     $C$-distance spaces when $\rho = d^m$ and $k \le 1$.
  2. For $\rho = \bar{d}^m$ and $k \le 1$, uniqueness holds whenever $m \cdot k \le 1$ (in
     particular for $m = 1$), whereas for $m = 2$, $k = 1 \le 1$, surjective $\lambda_0 = (0, 1)$,
     $\lambda_1 = (1, 0)$, and $F(x_0, x_1) = (x_0 + x_1) / 2$, every constant pair $(c, c)$ is a
     fixed point (`exists_first_coro_4_1_not_unique_prodSumDist`).
- In Theorem 4.3(2), although $\lambda F$ need not be a $\bar{d}^m$-contraction for non-surjective
  $\lambda$ (see `MultipleContractions.lean`), `IsBarLambdaContraction.isLambdaContraction` and the
  equivalence of $d^m$ and $\bar{d}^m$ (Proposition 2.3(10)) yield `theorem_4_1_part2`
  unconditionally for arbitrary $\lambda$.
-/

public section

namespace Papers.arxiv_1701_00517

open Filter Set Finset
open scoped Topology

section OrbitsAndBoundedness

variable {X : Type*}

/-- The Picard orbit $O(F, \lambda, a)$ of $\lambda F$ starting at $a \in X^m$, indexed by
$n \in \mathbb{N}$ via $a(n) = (\lambda F)^n(a)$. -/
@[expose] def picardSeq {m : ℕ} (F : (Fin m → X) → X) (lam : Fin m → Fin m → Fin m)
    (a : Fin m → X) (n : ℕ) : Fin m → X :=
  (lambdaMap F lam)^[n] a

/-- Definitional unfolding of `picardSeq`. -/
lemma picardSeq_def {m : ℕ} (F : (Fin m → X) → X) (lam : Fin m → Fin m → Fin m)
    (a : Fin m → X) (n : ℕ) :
    picardSeq F lam a n = (lambdaMap F lam)^[n] a := rfl

/-- Zero-step evaluation of `picardSeq`. -/
@[simp]
lemma picardSeq_zero {m : ℕ} (F : (Fin m → X) → X) (lam : Fin m → Fin m → Fin m)
    (a : Fin m → X) :
    picardSeq F lam a 0 = a := rfl

/-- Step recurrence of `picardSeq`. -/
@[simp]
lemma picardSeq_succ {m : ℕ} (F : (Fin m → X) → X) (lam : Fin m → Fin m → Fin m)
    (a : Fin m → X) (n : ℕ) :
    picardSeq F lam a (n + 1) = lambdaMap F lam (picardSeq F lam a n) :=
  Function.iterate_succ_apply' (lambdaMap F lam) n a

/-- An orbit $O(F, \lambda, a)$ is *$(F, \lambda)$-bounded* if
$\sup_{n \in \mathbb{N}} (d^m(a, a(n)) + d^m(a(n), a)) < \infty$. -/
@[expose] def IsOrbitBounded {m : ℕ} (d : X → X → ℝ) (F : (Fin m → X) → X)
    (lam : Fin m → Fin m → Fin m) (a : Fin m → X) : Prop :=
  ∃ M : ℝ, ∀ n : ℕ,
    prodMaxDist d a (picardSeq F lam a n) + prodMaxDist d (picardSeq F lam a n) a ≤ M

/-- Definitional unfolding of `IsOrbitBounded`. -/
lemma isOrbitBounded_def {m : ℕ} (d : X → X → ℝ) (F : (Fin m → X) → X)
    (lam : Fin m → Fin m → Fin m) (a : Fin m → X) :
    IsOrbitBounded d F lam a =
      (∃ M : ℝ, ∀ n : ℕ,
        prodMaxDist d a (picardSeq F lam a n) + prodMaxDist d (picardSeq F lam a n) a ≤ M) := rfl

/-- Characterization of `IsOrbitBounded`. -/
@[simp]
lemma isOrbitBounded_iff {m : ℕ} {d : X → X → ℝ} {F : (Fin m → X) → X}
    {lam : Fin m → Fin m → Fin m} {a : Fin m → X} :
    IsOrbitBounded d F lam a ↔
      ∃ M : ℝ, ∀ n : ℕ,
        prodMaxDist d a (picardSeq F lam a n) + prodMaxDist d (picardSeq F lam a n) a ≤ M :=
  Iff.rfl

/-- Equivalence of $(F, \lambda)$-boundedness with respect to $d^m$ and $\bar{d}^m$
(Section 4, lines 425–428). -/
theorem isOrbitBounded_iff_prodSumDist {m : ℕ} {d : X → X → ℝ} (hd : IsDistance d)
    (F : (Fin m → X) → X) (lam : Fin m → Fin m → Fin m) (a : Fin m → X) :
    IsOrbitBounded d F lam a ↔
      ∃ M : ℝ, ∀ n : ℕ,
        prodSumDist d a (picardSeq F lam a n) + prodSumDist d (picardSeq F lam a n) a ≤ M := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨(m : ℝ) * M, fun n ↦ ?_⟩
    have h1 := prodSumDist_le_natCast_mul_prodMaxDist (d := d) a (picardSeq F lam a n)
    have h2 := prodSumDist_le_natCast_mul_prodMaxDist (d := d) (picardSeq F lam a n) a
    have hmul :
        (m : ℝ) * (prodMaxDist d a (picardSeq F lam a n) +
          prodMaxDist d (picardSeq F lam a n) a) ≤ (m : ℝ) * M :=
      mul_le_mul_of_nonneg_left (hM n) (Nat.cast_nonneg m)
    linarith
  · rintro ⟨M, hM⟩
    refine ⟨M, fun n ↦ ?_⟩
    have h1 := prodMaxDist_le_prodSumDist hd a (picardSeq F lam a n)
    have h2 := prodMaxDist_le_prodSumDist hd (picardSeq F lam a n) a
    have hMn := hM n
    linarith

/-- A distance space $(X, d)$ is *$(F, \lambda)$-bounded* if every Picard sequence
$O(F, \lambda, a)$ is $(F, \lambda)$-bounded. -/
@[expose] def IsSpaceBounded {m : ℕ} (d : X → X → ℝ) (F : (Fin m → X) → X)
    (lam : Fin m → Fin m → Fin m) : Prop :=
  ∀ a : Fin m → X, IsOrbitBounded d F lam a

/-- Definitional unfolding of `IsSpaceBounded`. -/
lemma isSpaceBounded_def {m : ℕ} (d : X → X → ℝ) (F : (Fin m → X) → X)
    (lam : Fin m → Fin m → Fin m) :
    IsSpaceBounded d F lam = (∀ a : Fin m → X, IsOrbitBounded d F lam a) := rfl

/-- Characterization of `IsSpaceBounded`. -/
@[simp]
lemma isSpaceBounded_iff {m : ℕ} {d : X → X → ℝ} {F : (Fin m → X) → X}
    {lam : Fin m → Fin m → Fin m} :
    IsSpaceBounded d F lam ↔ ∀ a : Fin m → X, IsOrbitBounded d F lam a := Iff.rfl

end OrbitsAndBoundedness

section Prop41Part2

variable {X : Type*}

/-- Proposition 4.1(2): in a $C$-distance space $(X, d)$, if $O(F, \lambda, a)$
is a Cauchy sequence converging to $b$ in $d^m$ and $\lambda F$ is sequentially continuous along
the orbit at $b$, then $b$ is a $\lambda$-multiple fixed point of $F$. -/
theorem prop_4_1_part2_isMultipleFixedPt {m : ℕ} {d : X → X → ℝ} (hd : IsCDistance d)
    {F : (Fin m → X) → X} {lam : Fin m → Fin m → Fin m} {a b : Fin m → X}
    (hcauchy : Metric.IsSemimetricCauchy (prodMaxDist d) (picardSeq F lam a))
    (hlim : DistanceConvergesTo (prodMaxDist d) (picardSeq F lam a) b)
    (hcont : DistanceConvergesTo (prodMaxDist d)
      (fun n ↦ lambdaMap F lam (picardSeq F lam a n)) (lambdaMap F lam b)) :
    IsMultipleFixedPt F lam b := by
  have hcauchy_shift :
      Metric.IsSemimetricCauchy (prodMaxDist d) (fun n ↦ picardSeq F lam a (n + 1)) := by
    rw [Metric.isSemimetricCauchy_iff] at hcauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    exact ⟨N, fun k l hk hl ↦ hN (by omega) (by omega)⟩
  have hlim1 : DistanceConvergesTo (prodMaxDist d) (fun n ↦ picardSeq F lam a (n + 1)) b :=
    hlim.shift 1
  have hlim2 :
      DistanceConvergesTo (prodMaxDist d) (fun n ↦ picardSeq F lam a (n + 1))
        (lambdaMap F lam b) := by
    simpa only [picardSeq_succ] using hcont
  exact (isCDistance_prodMaxDist hd m).2 (fun n ↦ picardSeq F lam a (n + 1))
    (lambdaMap F lam b) b hcauchy_shift hlim2 hlim1

/-- Proposition 4.1(2) under topological continuity of $\lambda F$ when $(X, d)$ is also an
$N$-distance space. -/
theorem prop_4_1_part2_of_continuousAt {m : ℕ} {d : X → X → ℝ} (hdC : IsCDistance d)
    (hdN : IsNDistance d) {F : (Fin m → X) → X} {lam : Fin m → Fin m → Fin m} {a b : Fin m → X}
    (hcauchy : Metric.IsSemimetricCauchy (prodMaxDist d) (picardSeq F lam a))
    (hlim : DistanceConvergesTo (prodMaxDist d) (picardSeq F lam a) b)
    (hcont : @ContinuousAt (Fin m → X) (Fin m → X)
      (Metric.semimetricTopology (prodMaxDist d))
      (Metric.semimetricTopology (prodMaxDist d)) (lambdaMap F lam) b) :
    IsMultipleFixedPt F lam b := by
  have hdN_prod := isNDistance_prodMaxDist hdN m
  let _ : TopologicalSpace (Fin m → X) := Metric.semimetricTopology (prodMaxDist d)
  have htend :
      Tendsto (fun n ↦ lambdaMap F lam (picardSeq F lam a n)) atTop
        (@nhds (Fin m → X) (Metric.semimetricTopology (prodMaxDist d)) (lambdaMap F lam b)) :=
    hcont.tendsto.comp hlim.tendsto_semimetricTopology
  have hseq :
      DistanceConvergesTo (prodMaxDist d)
        (fun n ↦ lambdaMap F lam (picardSeq F lam a n)) (lambdaMap F lam b) := by
    rw [distanceConvergesTo_iff]
    exact hdN_prod.tendsto_semimetricTopology_iff.mp htend
  exact prop_4_1_part2_isMultipleFixedPt hdC hcauchy hlim hseq

private lemma isMetric_real_dist : IsMetric (dist : ℝ → ℝ → ℝ) :=
  isMetric_iff_isMetricDist.mpr (QuasiUniformity.isMetricDist_iff.mpr
    ⟨QuasiUniformity.isPseudometric_dist ℝ, fun _ _ h ↦ dist_eq_zero.mp h⟩)

/-- Counterexample showing Proposition 4.1(2) requires continuity of $\lambda F$: on
$(\mathbb{R}, |\cdot|)$ with $m = 1$, $F(0) = 1$ and $F(x) = x / 2$ for $x \ne 0$, the Picard
sequence starting at $1$ is Cauchy and converges to $0$, yet $0$ is not a fixed point. -/
theorem exists_not_isMultipleFixedPt_of_discontinuous :
    ∃ (F : (Fin 1 → ℝ) → ℝ) (lam : Fin 1 → Fin 1 → Fin 1) (a b : Fin 1 → ℝ),
      IsCDistance (dist : ℝ → ℝ → ℝ) ∧
      Metric.IsSemimetricCauchy (prodMaxDist (dist : ℝ → ℝ → ℝ)) (picardSeq F lam a) ∧
      DistanceConvergesTo (prodMaxDist (dist : ℝ → ℝ → ℝ)) (picardSeq F lam a) b ∧
      ¬ IsMultipleFixedPt F lam b := by
  classical
  let F : (Fin 1 → ℝ) → ℝ := fun x ↦ if x 0 = 0 then 1 else x 0 / 2
  let lam : Fin 1 → Fin 1 → Fin 1 := fun _ _ ↦ 0
  let a : Fin 1 → ℝ := fun _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 0
  have hdC : IsCDistance (dist : ℝ → ℝ → ℝ) := isMetric_real_dist.isFSymmetric.isCDistance
  have horb : ∀ n : ℕ, picardSeq F lam a n = fun _ ↦ (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      ext i
      fin_cases i
      simp [picardSeq_zero, a]
    | succ n ih =>
      ext i
      fin_cases i
      rw [picardSeq_succ, lambdaMap_apply]
      have hne : (picardSeq F lam a n) (lam 0 0) ≠ 0 := by
        rw [ih]
        positivity
      dsimp only [F]
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne), ih]
      ring
  have hlim : DistanceConvergesTo (prodMaxDist (dist : ℝ → ℝ → ℝ)) (picardSeq F lam a) b := by
    rw [distanceConvergesTo_prodMaxDist_iff hdC.isDistance]
    intro i
    fin_cases i
    simp only [distanceConvergesTo_iff, horb, b, Real.dist_eq, zero_sub, abs_neg]
    have habs : (fun n : ℕ ↦ |(1 / 2 : ℝ) ^ n|) = fun n : ℕ ↦ (1 / 2 : ℝ) ^ n := by
      ext n
      exact abs_of_pos (by positivity)
    rw [habs]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hcauchy :
      Metric.IsSemimetricCauchy (prodMaxDist (dist : ℝ → ℝ → ℝ)) (picardSeq F lam a) := by
    have hfsym : IsFSymmetric (prodMaxDist (dist : ℝ → ℝ → ℝ) (m := 1)) :=
      ⟨isSymmetric_prodMaxDist isMetric_real_dist.isSymmetric 1,
        isFDistance_prodMaxDist isMetric_real_dist.isFSymmetric.isFDistance 1⟩
    exact hfsym.isSemimetricCauchy_of_distanceConvergesTo hlim
  refine ⟨F, lam, a, b, hdC, hcauchy, hlim, ?_⟩
  rw [isMultipleFixedPt_iff_forall]
  intro hfix
  have h0 := hfix 0
  simp [F, b] at h0

end Prop41Part2

section FirstCorollary41

variable {X : Type*}

private lemma lipschitz_step_of_strict_lt {m : ℕ} {d : X → X → ℝ} (hd : IsCDistance d)
    {ρ : (Fin m → X) → (Fin m → X) → ℝ} (hρ_self : ∀ x, ρ x x = 0)
    {F : (Fin m → X) → X} {k : ℝ}
    (hlt : ∀ x y : Fin m → X, x ≠ y → d (F x) (F y) < k * ρ x y)
    (x y : Fin m → X) :
    d (F x) (F y) ≤ k * ρ x y := by
  by_cases hxy : x = y
  · subst hxy
    simp [hd.isDistance.self, hρ_self x]
  · exact (hlt x y hxy).le

private lemma continuous_of_lipschitz_dist {Y Z : Type*} {dY : Y → Y → ℝ} {dZ : Z → Z → ℝ}
    {g : Y → Z} {C : ℝ} (hC : 0 < C) (hlip : ∀ x y : Y, dZ (g x) (g y) ≤ C * dY x y) :
    @Continuous Y Z (Metric.semimetricTopology dY) (Metric.semimetricTopology dZ) g := by
  let _ : TopologicalSpace Y := Metric.semimetricTopology dY
  let _ : TopologicalSpace Z := Metric.semimetricTopology dZ
  rw [continuous_def]
  intro U hU
  rw [Metric.isOpen_semimetricTopology_iff] at hU ⊢
  intro x hxU
  obtain ⟨r, hr, hrU⟩ := hU (g x) hxU
  refine ⟨r / C, div_pos hr hC, fun y hy ↦ hrU ?_⟩
  change dZ (g x) (g y) < r
  calc dZ (g x) (g y) ≤ C * dY x y := hlip x y
    _ < C * (r / C) := mul_lt_mul_of_pos_left hy hC
    _ = r := mul_div_cancel₀ r hC.ne'

/-- Corollary 4.2(1) for $\rho = d^m$: $F$ is continuous from $(X^m, d^m)$ to $(X, d)$. -/
theorem first_coro_4_1_continuous_F_prodMaxDist {m : ℕ} {d : X → X → ℝ} (hd : IsCDistance d)
    {F : (Fin m → X) → X} {k : ℝ} (hk : 0 < k)
    (hlt : ∀ x y : Fin m → X, x ≠ y → d (F x) (F y) < k * prodMaxDist d x y) :
    @Continuous (Fin m → X) X
      (Metric.semimetricTopology (prodMaxDist d)) (Metric.semimetricTopology d) F :=
  continuous_of_lipschitz_dist hk
    (lipschitz_step_of_strict_lt hd (prodMaxDist_self hd.isDistance) hlt)

/-- Corollary 4.2(1) for $\rho = \bar{d}^m$: $F$ is continuous from $(X^m, \bar{d}^m)$ to
$(X, d)$. -/
theorem first_coro_4_1_continuous_F_prodSumDist {m : ℕ} {d : X → X → ℝ} (hd : IsCDistance d)
    {F : (Fin m → X) → X} {k : ℝ} (hk : 0 < k)
    (hlt : ∀ x y : Fin m → X, x ≠ y → d (F x) (F y) < k * prodSumDist d x y) :
    @Continuous (Fin m → X) X
      (Metric.semimetricTopology (prodSumDist d)) (Metric.semimetricTopology d) F :=
  continuous_of_lipschitz_dist hk
    (lipschitz_step_of_strict_lt hd (prodSumDist_self hd.isDistance) hlt)

/-- Corollary 4.2(1) for $\rho = d^m$: $\lambda F$ is continuous on $(X^m, d^m)$. -/
theorem first_coro_4_1_continuous_lambdaMap_prodMaxDist {m : ℕ} {d : X → X → ℝ}
    (hd : IsCDistance d) {F : (Fin m → X) → X} (lam : Fin m → Fin m → Fin m) {k : ℝ} (hk : 0 < k)
    (hlt : ∀ x y : Fin m → X, x ≠ y → d (F x) (F y) < k * prodMaxDist d x y) :
    @Continuous (Fin m → X) (Fin m → X)
      (Metric.semimetricTopology (prodMaxDist d))
      (Metric.semimetricTopology (prodMaxDist d)) (lambdaMap F lam) := by
  have hlipF := lipschitz_step_of_strict_lt hd (prodMaxDist_self hd.isDistance) hlt
  refine continuous_of_lipschitz_dist hk fun a b ↦
    prop_3_1_prodMaxDist_lambdaMap_le hd.isDistance F lam hk.le a b fun i ↦ ?_
  exact (hlipF (fun j ↦ a (lam i j)) (fun j ↦ b (lam i j))).trans
    (mul_le_mul_of_nonneg_left (prodMaxDist_comp_le hd.isDistance a b (lam i)) hk.le)

/-- Corollary 4.2(1) for $\rho = \bar{d}^m$: $\lambda F$ is continuous on
$(X^m, \bar{d}^m)$. -/
theorem first_coro_4_1_continuous_lambdaMap_prodSumDist {m : ℕ} {d : X → X → ℝ}
    (hd : IsCDistance d) {F : (Fin m → X) → X} (lam : Fin m → Fin m → Fin m) {k : ℝ} (hk : 0 < k)
    (hlt : ∀ x y : Fin m → X, x ≠ y → d (F x) (F y) < k * prodSumDist d x y) :
    @Continuous (Fin m → X) (Fin m → X)
      (Metric.semimetricTopology (prodSumDist d))
      (Metric.semimetricTopology (prodSumDist d)) (lambdaMap F lam) := by
  have hlipF := lipschitz_step_of_strict_lt hd (prodSumDist_self hd.isDistance) hlt
  by_cases hm : m = 0
  · subst hm
    refine continuous_of_lipschitz_dist hk fun a b ↦ ?_
    simp [prodSumDist_apply]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    refine continuous_of_lipschitz_dist (mul_pos hk (pow_pos hm_pos 2)) fun a b ↦ ?_
    calc prodSumDist d (lambdaMap F lam a) (lambdaMap F lam b)
        = ∑ i : Fin m, d (F (fun j ↦ a (lam i j))) (F (fun j ↦ b (lam i j))) := rfl
      _ ≤ ∑ i : Fin m, k * prodSumDist d (fun j ↦ a (lam i j)) (fun j ↦ b (lam i j)) :=
        Finset.sum_le_sum fun i _ ↦ hlipF _ _
      _ ≤ ∑ _i : Fin m, k * ((m : ℝ) * prodSumDist d a b) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ hk.le
        calc prodSumDist d (fun j ↦ a (lam i j)) (fun j ↦ b (lam i j))
            ≤ (m : ℝ) * prodMaxDist d (fun j ↦ a (lam i j)) (fun j ↦ b (lam i j)) :=
              prodSumDist_le_natCast_mul_prodMaxDist _ _
          _ ≤ (m : ℝ) * prodMaxDist d a b :=
              mul_le_mul_of_nonneg_left
                (prodMaxDist_comp_le hd.isDistance a b (lam i)) (Nat.cast_nonneg m)
          _ ≤ (m : ℝ) * prodSumDist d a b :=
              mul_le_mul_of_nonneg_left
                (prodMaxDist_le_prodSumDist hd.isDistance a b) (Nat.cast_nonneg m)
      _ = (k * (m : ℝ) ^ 2) * prodSumDist d a b := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma first_coro_4_1_fixedPt_of_orbit_cauchy {m : ℕ} {d : X → X → ℝ} (hd : IsCDistance d)
    (hc : Metric.IsSemimetricComplete d) {F : (Fin m → X) → X} (lam : Fin m → Fin m → Fin m)
    {C : ℝ} (hC : 0 < C)
    (hlip : ∀ a b : Fin m → X,
      prodMaxDist d (lambdaMap F lam a) (lambdaMap F lam b) ≤ C * prodMaxDist d a b)
    (a : Fin m → X)
    (horb_cauchy : Metric.IsSemimetricCauchy (prodMaxDist d) (picardSeq F lam a)) :
    ∃ b : Fin m → X,
      DistanceConvergesTo (prodMaxDist d) (picardSeq F lam a) b ∧ IsMultipleFixedPt F lam b := by
  obtain ⟨b, hb⟩ :=
    (Metric.isSemimetricComplete_iff.mp (isSemimetricComplete_prodMaxDist hd.isDistance hc m))
      (picardSeq F lam a) horb_cauchy
  have hseq :
      DistanceConvergesTo (prodMaxDist d)
        (fun n ↦ lambdaMap F lam (picardSeq F lam a n)) (lambdaMap F lam b) := by
    rw [(isDistance_prodMaxDist hd.isDistance m).convergesTo_iff_eps]
    intro ε hε
    obtain ⟨N, hN⟩ :=
      ((isDistance_prodMaxDist hd.isDistance m).convergesTo_iff_eps.mp hb) (ε / C) (div_pos hε hC)
    refine ⟨N, fun n hn ↦ ?_⟩
    calc prodMaxDist d (lambdaMap F lam b) (lambdaMap F lam (picardSeq F lam a n))
        ≤ C * prodMaxDist d b (picardSeq F lam a n) := hlip b (picardSeq F lam a n)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (hN n hn) hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  exact ⟨b, hb, prop_4_1_part2_isMultipleFixedPt hd horb_cauchy hb hseq⟩

/-- Corollary 4.2(2a) for $\rho = d^m$: when $X$ is nonempty, $\mathrm{Fix}_\lambda(F)$ is
non-empty for every $k > 0$. -/
theorem first_coro_4_1_nonempty_fixedPt_prodMaxDist [Nonempty X] {m : ℕ} {d : X → X → ℝ}
    (hd : IsCDistance d) (hc : Metric.IsSemimetricComplete d) {F : (Fin m → X) → X}
    (lam : Fin m → Fin m → Fin m) {k : ℝ} (hk : 0 < k)
    (hlt : ∀ x y : Fin m → X, x ≠ y → d (F x) (F y) < k * prodMaxDist d x y)
    (horb : ∀ a : Fin m → X, Metric.IsSemimetricCauchy (prodMaxDist d) (picardSeq F lam a)) :
    {b : Fin m → X | IsMultipleFixedPt F lam b}.Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let a : Fin m → X := fun _ ↦ x₀
  have hlipF := lipschitz_step_of_strict_lt hd (prodMaxDist_self hd.isDistance) hlt
  obtain ⟨b, _, hfix⟩ :=
    first_coro_4_1_fixedPt_of_orbit_cauchy hd hc lam hk
      (fun u v ↦ prop_3_1_prodMaxDist_lambdaMap_le hd.isDistance F lam hk.le u v fun i ↦
        (hlipF _ _).trans
          (mul_le_mul_of_nonneg_left (prodMaxDist_comp_le hd.isDistance u v _) hk.le))
      a (horb a)
  exact ⟨b, hfix⟩

/-- Corollary 4.2(2a) for $\rho = \bar{d}^m$: when $X$ is nonempty, $\mathrm{Fix}_\lambda(F)$
is non-empty for every $k > 0$. -/
theorem first_coro_4_1_nonempty_fixedPt_prodSumDist [Nonempty X] {m : ℕ} {d : X → X → ℝ}
    (hd : IsCDistance d) (hc : Metric.IsSemimetricComplete d) {F : (Fin m → X) → X}
    (lam : Fin m → Fin m → Fin m) {k : ℝ} (hk : 0 < k)
    (hlt : ∀ x y : Fin m → X, x ≠ y → d (F x) (F y) < k * prodSumDist d x y)
    (horb : ∀ a : Fin m → X, Metric.IsSemimetricCauchy (prodSumDist d) (picardSeq F lam a)) :
    {b : Fin m → X | IsMultipleFixedPt F lam b}.Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let a : Fin m → X := fun _ ↦ x₀
  have hlipF := lipschitz_step_of_strict_lt hd (prodSumDist_self hd.isDistance) hlt
  have hlipMax :
      ∀ u v : Fin m → X,
        prodMaxDist d (lambdaMap F lam u) (lambdaMap F lam v) ≤
          (k * (m : ℝ)) * prodMaxDist d u v := fun u v ↦
    prop_3_1_prodMaxDist_lambdaMap_le hd.isDistance F lam
      (mul_nonneg hk.le (Nat.cast_nonneg m)) u v fun i ↦ by
      calc d (F (fun j ↦ u (lam i j))) (F (fun j ↦ v (lam i j)))
          ≤ k * prodSumDist d (fun j ↦ u (lam i j)) (fun j ↦ v (lam i j)) := hlipF _ _
        _ ≤ k * ((m : ℝ) * prodMaxDist d (fun j ↦ u (lam i j)) (fun j ↦ v (lam i j))) :=
          mul_le_mul_of_nonneg_left (prodSumDist_le_natCast_mul_prodMaxDist _ _) hk.le
        _ ≤ k * ((m : ℝ) * prodMaxDist d u v) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (prodMaxDist_comp_le hd.isDistance u v _)
              (Nat.cast_nonneg m)) hk.le
        _ = (k * (m : ℝ)) * prodMaxDist d u v := by ring
  by_cases hm : m = 0
  · subst hm
    refine ⟨a, ?_⟩
    rw [Set.mem_ofPred_eq, isMultipleFixedPt_iff_forall]
    intro i
    exact Fin.elim0 i
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hcauchy_max :=
      (isSemimetricCauchy_prodMaxDist_iff_prodSumDist hd.isDistance).mpr (horb a)
    obtain ⟨b, _, hfix⟩ :=
      first_coro_4_1_fixedPt_of_orbit_cauchy hd hc lam (mul_pos hk hm_pos) hlipMax a hcauchy_max
    exact ⟨b, hfix⟩

/-- Corollary 4.2(2b) for $H$-distance spaces ($\rho = d^m$): $\mathrm{Fix}_\lambda(F)$ is
closed in $(X^m, d^m)$ for every $k > 0$. -/
theorem first_coro_4_1_isClosed_fixedPt_of_isHDistance_prodMaxDist {m : ℕ} {d : X → X → ℝ}
    (hd : IsHDistance d) {F : (Fin m → X) → X} (lam : Fin m → Fin m → Fin m) {k : ℝ} (hk : 0 < k)
    (hlt : ∀ x y : Fin m → X, x ≠ y → d (F x) (F y) < k * prodMaxDist d x y) :
    @IsClosed (Fin m → X) (Metric.semimetricTopology (prodMaxDist d))
      {b : Fin m → X | IsMultipleFixedPt F lam b} := by
  have hdC := hd.isCDistance
  have hlipF := lipschitz_step_of_strict_lt hdC (prodMaxDist_self hd.isDistance) hlt
  rw [isClosed_semimetricTopology_iff_distanceConvergesTo (isDistance_prodMaxDist hd.isDistance m)]
  intro u b hu hlim
  have hlim2 :
      DistanceConvergesTo (prodMaxDist d) u (lambdaMap F lam b) := by
    rw [(isDistance_prodMaxDist hd.isDistance m).convergesTo_iff_eps] at hlim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hlim (ε / k) (div_pos hε hk)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hun : lambdaMap F lam (u n) = u n := hu n
    rw [← hun]
    calc prodMaxDist d (lambdaMap F lam b) (lambdaMap F lam (u n))
        ≤ k * prodMaxDist d b (u n) :=
          prop_3_1_prodMaxDist_lambdaMap_le hd.isDistance F lam hk.le b (u n) fun i ↦
            (hlipF _ _).trans
              (mul_le_mul_of_nonneg_left (prodMaxDist_comp_le hd.isDistance b (u n) _) hk.le)
      _ < k * (ε / k) := mul_lt_mul_of_pos_left (hN n hn) hk
      _ = ε := mul_div_cancel₀ ε hk.ne'
  exact (isHDistance_iff_unique_limit (isDistance_prodMaxDist hd.isDistance m)).mp
    (isHDistance_prodMaxDist hd m) u (lambdaMap F lam b) b hlim2 hlim

/-- Corollary 4.2(2b) for $H$-distance spaces ($\rho = \bar{d}^m$): $\mathrm{Fix}_\lambda(F)$
is closed in $(X^m, \bar{d}^m)$ for every $k > 0$. -/
theorem first_coro_4_1_isClosed_fixedPt_of_isHDistance_prodSumDist {m : ℕ} {d : X → X → ℝ}
    (hd : IsHDistance d) {F : (Fin m → X) → X} (lam : Fin m → Fin m → Fin m) {k : ℝ} (hk : 0 < k)
    (hlt : ∀ x y : Fin m → X, x ≠ y → d (F x) (F y) < k * prodSumDist d x y) :
    @IsClosed (Fin m → X) (Metric.semimetricTopology (prodSumDist d))
      {b : Fin m → X | IsMultipleFixedPt F lam b} := by
  rw [← semimetricTopology_prodMaxDist_eq_prodSumDist hd.isDistance m]
  by_cases hm : m = 0
  · subst hm
    have huniv : {b : Fin 0 → X | IsMultipleFixedPt F lam b} = Set.univ := by
      ext b
      rw [Set.mem_ofPred_eq, isMultipleFixedPt_iff]
      simp only [Set.mem_univ, iff_true]
      ext i
      exact Fin.elim0 i
    rw [huniv]
    let _ : TopologicalSpace (Fin 0 → X) := Metric.semimetricTopology (prodMaxDist d)
    exact isClosed_univ
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    refine first_coro_4_1_isClosed_fixedPt_of_isHDistance_prodMaxDist hd lam (mul_pos hk hm_pos) ?_
    intro x y hxy
    calc d (F x) (F y) < k * prodSumDist d x y := hlt x y hxy
      _ ≤ k * ((m : ℝ) * prodMaxDist d x y) :=
        mul_le_mul_of_nonneg_left (prodSumDist_le_natCast_mul_prodMaxDist x y) hk.le
      _ = (k * (m : ℝ)) * prodMaxDist d x y := by ring

/-- Corollary 4.2(3) for $\rho = d^m$: when $0 < k \le 1$, $F$ has a unique
$\lambda$-multiple fixed point. -/
theorem first_coro_4_1_existsUnique_prodMaxDist [Nonempty X] {m : ℕ} {d : X → X → ℝ}
    (hd : IsCDistance d) (hc : Metric.IsSemimetricComplete d) {F : (Fin m → X) → X}
    (lam : Fin m → Fin m → Fin m) {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1)
    (hlt : ∀ x y : Fin m → X, x ≠ y → d (F x) (F y) < k * prodMaxDist d x y)
    (horb : ∀ a : Fin m → X, Metric.IsSemimetricCauchy (prodMaxDist d) (picardSeq F lam a)) :
    ∃! b : Fin m → X, IsMultipleFixedPt F lam b := by
  obtain ⟨b, hb⟩ := first_coro_4_1_nonempty_fixedPt_prodMaxDist hd hc lam hk0 hlt horb
  refine ⟨b, hb, fun c hc_fix ↦ ?_⟩
  by_contra hne
  by_cases hm : m = 0
  · subst hm
    exact hne (Subsingleton.elim c b)
  · have : NeZero m := ⟨hm⟩
    have hpos : 0 < prodMaxDist d c b := by
      have hex : ∃ i : Fin m, c i ≠ b i := by
        by_contra! hall
        exact hne (funext hall)
      obtain ⟨i, hi⟩ := hex
      have hdi_pos : 0 < d (c i) (b i) :=
        lt_of_le_of_ne (hd.isDistance.nonneg (c i) (b i)) (Ne.symm (mt hd.eq_zero_iff.mp hi))
      exact lt_of_lt_of_le hdi_pos (le_prodMaxDist d c b i)
    have hlt_all : ∀ i : Fin m, d (c i) (b i) < prodMaxDist d c b := fun i ↦ by
      by_cases hci : c i = b i
      · rw [hci, hd.isDistance.self (b i)]
        exact hpos
      · have harg_ne : (fun j ↦ c (lam i j)) ≠ (fun j ↦ b (lam i j)) := by
          intro heq
          apply hci
          rw [isMultipleFixedPt_iff_forall.mp hc_fix i, isMultipleFixedPt_iff_forall.mp hb i, heq]
        rw [isMultipleFixedPt_iff_forall.mp hc_fix i, isMultipleFixedPt_iff_forall.mp hb i]
        calc d (F (fun j ↦ c (lam i j))) (F (fun j ↦ b (lam i j)))
            < k * prodMaxDist d (fun j ↦ c (lam i j)) (fun j ↦ b (lam i j)) :=
              hlt _ _ harg_ne
          _ ≤ 1 * prodMaxDist d (fun j ↦ c (lam i j)) (fun j ↦ b (lam i j)) :=
              mul_le_mul_of_nonneg_right hk1 (prodMaxDist_nonneg hd.isDistance _ _)
          _ ≤ prodMaxDist d c b := by
              rw [one_mul]
              exact prodMaxDist_comp_le hd.isDistance c b (lam i)
    exact lt_irrefl _ ((prodMaxDist_lt_iff).mpr hlt_all)

/-- Corollary 4.2(2b) when $k \le 1$ ($\rho = d^m$): $\mathrm{Fix}_\lambda(F)$ is a
singleton, hence closed in $(X^m, d^m)$ even without the $H$-distance hypothesis. -/
theorem first_coro_4_1_isClosed_fixedPt_of_le_one_prodMaxDist [Nonempty X] {m : ℕ}
    {d : X → X → ℝ} (hd : IsCDistance d) (hc : Metric.IsSemimetricComplete d)
    {F : (Fin m → X) → X} (lam : Fin m → Fin m → Fin m) {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1)
    (hlt : ∀ x y : Fin m → X, x ≠ y → d (F x) (F y) < k * prodMaxDist d x y)
    (horb : ∀ a : Fin m → X, Metric.IsSemimetricCauchy (prodMaxDist d) (picardSeq F lam a)) :
    @IsClosed (Fin m → X) (Metric.semimetricTopology (prodMaxDist d))
      {b : Fin m → X | IsMultipleFixedPt F lam b} := by
  obtain ⟨b, hb, huniq⟩ :=
    first_coro_4_1_existsUnique_prodMaxDist hd hc lam hk0 hk1 hlt horb
  have hset : {c : Fin m → X | IsMultipleFixedPt F lam c} = {b} := by
    ext c
    exact ⟨fun hc_fix ↦ huniq c hc_fix, fun hcb ↦ hcb ▸ hb⟩
  rw [hset]
  exact (isCDistance_prodMaxDist hd m).isClosed_singleton b

/-- Corollary 4.2(3) for $\rho = \bar{d}^m$: when $m \cdot k \le 1$ (in particular when
$m = 1$ and $k \le 1$), $F$ has a unique $\lambda$-multiple fixed point. -/
theorem first_coro_4_1_existsUnique_prodSumDist [Nonempty X] {m : ℕ} {d : X → X → ℝ}
    (hd : IsCDistance d) (hc : Metric.IsSemimetricComplete d) {F : (Fin m → X) → X}
    (lam : Fin m → Fin m → Fin m) {k : ℝ} (hk0 : 0 < k) (hmk : (m : ℝ) * k ≤ 1)
    (hlt : ∀ x y : Fin m → X, x ≠ y → d (F x) (F y) < k * prodSumDist d x y)
    (horb : ∀ a : Fin m → X, Metric.IsSemimetricCauchy (prodSumDist d) (picardSeq F lam a)) :
    ∃! b : Fin m → X, IsMultipleFixedPt F lam b := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨fun i ↦ Fin.elim0 i, ?_, fun c _ ↦ Subsingleton.elim _ _⟩
    dsimp only
    rw [isMultipleFixedPt_iff_forall]
    intro i
    exact Fin.elim0 i
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    refine first_coro_4_1_existsUnique_prodMaxDist hd hc lam (mul_pos hk0 hm_pos)
      (by linarith) ?_ fun a ↦
        (isSemimetricCauchy_prodMaxDist_iff_prodSumDist hd.isDistance).mpr (horb a)
    intro x y hxy
    calc d (F x) (F y) < k * prodSumDist d x y := hlt x y hxy
      _ ≤ k * ((m : ℝ) * prodMaxDist d x y) :=
        mul_le_mul_of_nonneg_left (prodSumDist_le_natCast_mul_prodMaxDist x y) hk0.le
      _ = (k * (m : ℝ)) * prodMaxDist d x y := by ring

end FirstCorollary41

section FirstCorollary41Counterexamples

/-- Distance on `ℕ ⊕ Bool` where `Sum.inr true` and `Sum.inr false` are both limits of
`Sum.inl n` at distance $2^{-n}$ from the left and distance $1$ from the right. -/
noncomputable def twoLimitCDist : ℕ ⊕ Bool → ℕ ⊕ Bool → ℝ
  | Sum.inl n, Sum.inl l => if n = l then 0 else 1
  | Sum.inl _, Sum.inr _ => 1
  | Sum.inr _, Sum.inl n => (1 / 2 : ℝ) ^ n
  | Sum.inr b₁, Sum.inr b₂ => if b₁ = b₂ then 0 else 1

private lemma twoLimitCDist_nonneg (x y : ℕ ⊕ Bool) : 0 ≤ twoLimitCDist x y := by
  cases x <;> cases y <;> dsimp only [twoLimitCDist]
  · split_ifs <;> norm_num
  · exact zero_le_one
  · positivity
  · split_ifs <;> norm_num

private lemma twoLimitCDist_self (x : ℕ ⊕ Bool) : twoLimitCDist x x = 0 := by
  cases x <;> simp [twoLimitCDist]

private lemma eq_of_twoLimitCDist_eq_zero {x c : ℕ ⊕ Bool} (h : twoLimitCDist x c = 0) : x = c := by
  cases x with
  | inl n =>
    cases c with
    | inl l =>
      dsimp only [twoLimitCDist] at h
      split_ifs at h with hnl
      · rw [hnl]
      · norm_num at h
    | inr b =>
      change (1 : ℝ) = 0 at h
      norm_num at h
  | inr b =>
    cases c with
    | inl n =>
      change (1 / 2 : ℝ) ^ n = 0 at h
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
      linarith
    | inr b' =>
      dsimp only [twoLimitCDist] at h
      split_ifs at h with hbb
      · rw [hbb]
      · norm_num at h

private lemma isCDistance_and_complete_twoLimitCDist :
    IsCDistance twoLimitCDist ∧ Metric.IsSemimetricComplete twoLimitCDist := by
  have hdist : IsDistance twoLimitCDist := by
    refine ⟨twoLimitCDist_nonneg, fun x y ↦ ?_⟩
    cases x with
    | inl n =>
      cases y with
      | inl l =>
        by_cases hnl : n = l
        · subst hnl; simp [twoLimitCDist]
        · simp [twoLimitCDist, hnl, Ne.symm hnl]
      | inr b =>
        change 1 + (1 / 2 : ℝ) ^ n = 0 ↔ Sum.inl n = Sum.inr b
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
        simp only [reduceCtorEq, iff_false]
        linarith
    | inr b =>
      cases y with
      | inl n =>
        change (1 / 2 : ℝ) ^ n + 1 = 0 ↔ Sum.inr b = Sum.inl n
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
        simp only [reduceCtorEq, iff_false]
        linarith
      | inr b' =>
        by_cases hbb : b = b'
        · subst hbb; simp [twoLimitCDist]
        · simp [twoLimitCDist, hbb, Ne.symm hbb]
  have hev : ∀ u : ℕ → ℕ ⊕ Bool, Metric.IsSemimetricCauchy twoLimitCDist u →
      ∃ c : ℕ ⊕ Bool, ∃ N : ℕ, ∀ n ≥ N, u n = c := by
    intro u hu
    rw [Metric.isSemimetricCauchy_iff] at hu
    obtain ⟨N, hN⟩ := hu (1 / 2) (by norm_num)
    refine ⟨u N, N, fun n hn ↦ ?_⟩
    have hlt := hN le_rfl hn
    cases h1 : u N <;> cases h2 : u n <;> simp only [h1, h2, twoLimitCDist] at hlt
    · split_ifs at hlt with h
      · rw [h]
      · linarith
    · linarith
    · have h1' := hN hn le_rfl
      simp only [h1, h2, twoLimitCDist] at h1'
      linarith
    · split_ifs at hlt with h
      · rw [h]
      · linarith
  refine ⟨⟨hdist, fun u x y hcauchy hux huy ↦ ?_⟩, ?_⟩
  · obtain ⟨c, N, hN⟩ := hev u hcauchy
    have hcx : twoLimitCDist x c = 0 := by
      by_contra hne
      have hpos : 0 < twoLimitCDist x c :=
        lt_of_le_of_ne (twoLimitCDist_nonneg x c) (Ne.symm hne)
      obtain ⟨M, hM⟩ := (hdist.convergesTo_iff_eps.mp hux) (twoLimitCDist x c) hpos
      have hlt := hM (max N M) (le_max_right N M)
      rw [hN (max N M) (le_max_left N M)] at hlt
      exact lt_irrefl _ hlt
    have hcy : twoLimitCDist y c = 0 := by
      by_contra hne
      have hpos : 0 < twoLimitCDist y c :=
        lt_of_le_of_ne (twoLimitCDist_nonneg y c) (Ne.symm hne)
      obtain ⟨M, hM⟩ := (hdist.convergesTo_iff_eps.mp huy) (twoLimitCDist y c) hpos
      have hlt := hM (max N M) (le_max_right N M)
      rw [hN (max N M) (le_max_left N M)] at hlt
      exact lt_irrefl _ hlt
    rw [eq_of_twoLimitCDist_eq_zero hcx, eq_of_twoLimitCDist_eq_zero hcy]
  · rw [Metric.isSemimetricComplete_iff]
    intro u hu
    obtain ⟨c, N, hN⟩ := hev u hu
    refine ⟨c, hdist.convergesTo_iff_eps.mpr fun ε hε ↦ ⟨N, fun n hn ↦ ?_⟩⟩
    rw [hN n hn, twoLimitCDist_self]
    exact hε

/-- Counterexample showing $\mathrm{Fix}(F)$ need not be closed in Corollary 4.2 when
$k > 1$ and $(X, d)$ is a complete $C$-distance space (not an $H$-distance space). -/
theorem exists_first_coro_4_1_fixedPt_not_closed_of_one_lt :
    ∃ (X : Type) (d : X → X → ℝ) (F : (Fin 1 → X) → X) (lam : Fin 1 → Fin 1 → Fin 1) (k : ℝ),
      IsCDistance d ∧ Metric.IsSemimetricComplete d ∧ 0 < k ∧
      (∀ x y : Fin 1 → X, x ≠ y → d (F x) (F y) < k * prodMaxDist d x y) ∧
      (∀ a : Fin 1 → X, Metric.IsSemimetricCauchy (prodMaxDist d) (picardSeq F lam a)) ∧
      ¬ @IsClosed (Fin 1 → X) (Metric.semimetricTopology (prodMaxDist d))
        {b : Fin 1 → X | IsMultipleFixedPt F lam b} := by
  let f₀ : ℕ ⊕ Bool → ℕ ⊕ Bool
    | Sum.inl n => Sum.inl n
    | Sum.inr _ => Sum.inr false
  let F : (Fin 1 → ℕ ⊕ Bool) → ℕ ⊕ Bool := fun x ↦ f₀ (x 0)
  let lam : Fin 1 → Fin 1 → Fin 1 := fun _ _ ↦ 0
  obtain ⟨hdC, hcomp⟩ := isCDistance_and_complete_twoLimitCDist
  refine ⟨ℕ ⊕ Bool, twoLimitCDist, F, lam, 2, hdC, hcomp, by norm_num, ?_, ?_, ?_⟩
  · intro x y hxy
    have hx0y0 : x 0 ≠ y 0 := fun h ↦ hxy (funext fun i ↦ by fin_cases i; exact h)
    have hmax : prodMaxDist twoLimitCDist x y = twoLimitCDist (x 0) (y 0) := by
      simp [prodMaxDist_def]
    rw [hmax]
    change twoLimitCDist (f₀ (x 0)) (f₀ (y 0)) < 2 * twoLimitCDist (x 0) (y 0)
    cases hx : x 0 with
    | inl n =>
      cases hy : y 0 with
      | inl l =>
        have hnl : n ≠ l := fun h ↦ hx0y0 (by rw [hx, hy, h])
        simp [f₀, twoLimitCDist, hnl]
      | inr b =>
        simp [f₀, twoLimitCDist]
    | inr b =>
      cases hy : y 0 with
      | inl n =>
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
        simp only [f₀, twoLimitCDist]
        linarith
      | inr b' =>
        have hbb : b ≠ b' := fun h ↦ hx0y0 (by rw [hx, hy, h])
        simp [f₀, twoLimitCDist, hbb]
  · intro a
    rw [Metric.isSemimetricCauchy_iff]
    intro ε hε
    refine ⟨1, fun k l hk hl ↦ ?_⟩
    have hstep : ∀ n ≥ 1, picardSeq F lam a n = fun _ ↦ f₀ (a 0) := by
      intro n hn
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
      induction r with
      | zero =>
        ext i
        fin_cases i
        dsimp only [Nat.add_zero, picardSeq_succ, picardSeq_zero, lambdaMap_apply, F, lam]
        rfl
      | succ r ih =>
        ext i
        fin_cases i
        rw [Nat.add_succ, picardSeq_succ, lambdaMap_apply, ih (by omega)]
        dsimp only [F]
        cases ha : a 0 <;> simp [f₀]
    rw [hstep k hk, hstep l hl, (isDistance_prodMaxDist hdC.isDistance 1).self]
    exact hε
  · intro hclosed
    rw [isClosed_semimetricTopology_iff_distanceConvergesTo
      (isDistance_prodMaxDist hdC.isDistance 1)] at hclosed
    let u : ℕ → Fin 1 → ℕ ⊕ Bool := fun n _ ↦ Sum.inl n
    let p : Fin 1 → ℕ ⊕ Bool := fun _ ↦ Sum.inr true
    have hu_mem : ∀ n : ℕ, u n ∈ {b : Fin 1 → ℕ ⊕ Bool | IsMultipleFixedPt F lam b} := by
      intro n
      rw [Set.mem_ofPred_eq, isMultipleFixedPt_iff_forall]
      intro i
      fin_cases i
      simp [u, F, f₀]
    have hlim : DistanceConvergesTo (prodMaxDist twoLimitCDist) u p := by
      rw [distanceConvergesTo_prodMaxDist_iff hdC.isDistance]
      intro i
      fin_cases i
      simp only [distanceConvergesTo_iff, p, u, twoLimitCDist]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hp_mem := hclosed u p hu_mem hlim
    rw [Set.mem_ofPred_eq, isMultipleFixedPt_iff_forall] at hp_mem
    have h0 := hp_mem 0
    simp [p, F, f₀] at h0

/-- Counterexample showing uniqueness in Corollary 4.2(3) fails for $\rho = \bar{d}^2$
and $k \le 1$ even when every $\lambda_i$ is surjective: on $(\mathbb{R}, |\cdot|)$ with $m = 2$,
$\lambda_0 = (0, 1)$, $\lambda_1 = (1, 0)$, and $F(x_0, x_1) = (x_0 + x_1) / 2$, every constant
pair $(c, c)$ ($c \in \mathbb{R}$) is a $\lambda$-multiple fixed point. -/
theorem exists_first_coro_4_1_not_unique_prodSumDist :
    ∃ (F : (Fin 2 → ℝ) → ℝ) (lam : Fin 2 → Fin 2 → Fin 2),
      (∀ i : Fin 2, Function.Surjective (lam i)) ∧
      (∀ x y : Fin 2 → ℝ, x ≠ y →
        dist (F x) (F y) < 1 * prodSumDist (dist : ℝ → ℝ → ℝ) x y) ∧
      (∀ a : Fin 2 → ℝ,
        Metric.IsSemimetricCauchy (prodSumDist (dist : ℝ → ℝ → ℝ)) (picardSeq F lam a)) ∧
      ∀ c : ℝ, IsMultipleFixedPt F lam (fun _ ↦ c) := by
  let F : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0 + x 1) / 2
  let lam : Fin 2 → Fin 2 → Fin 2 := fun i j ↦ i + j
  refine ⟨F, lam, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact fun j ↦ ⟨j, zero_add j⟩
    · intro j
      refine ⟨j - 1, ?_⟩
      fin_cases j <;> decide
  · intro x y hxy
    have hpos : 0 < prodSumDist (dist : ℝ → ℝ → ℝ) x y := by
      have hex : ∃ i : Fin 2, x i ≠ y i := by
        by_contra! hall
        exact hxy (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact lt_of_lt_of_le (dist_pos.mpr hi)
        (le_prodSumDist isMetric_real_dist.isSymmetric.isDistance x y i)
    simp only [F, Real.dist_eq, prodSumDist_apply, Fin.sum_univ_two, one_mul] at hpos ⊢
    have hhalf : |(x 0 + x 1) / 2 - (y 0 + y 1) / 2| ≤ (|x 0 - y 0| + |x 1 - y 1|) / 2 := by
      have hsub : (x 0 + x 1) / 2 - (y 0 + y 1) / 2 = ((x 0 - y 0) + (x 1 - y 1)) / 2 := by ring
      rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    linarith
  · intro a
    rw [Metric.isSemimetricCauchy_iff]
    intro ε hε
    refine ⟨1, fun k l hk hl ↦ ?_⟩
    have hstep : ∀ n ≥ 1, picardSeq F lam a n = fun _ ↦ (a 0 + a 1) / 2 := by
      intro n hn
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
      induction r with
      | zero =>
        ext i
        fin_cases i
        · rw [Nat.add_zero, picardSeq_succ, picardSeq_zero, lambdaMap_apply]
          dsimp only [F, lam]
          norm_num [Fin.add_def]
        · rw [Nat.add_zero, picardSeq_succ, picardSeq_zero, lambdaMap_apply]
          dsimp only [F, lam]
          norm_num [Fin.add_def]
          ring
      | succ r ih =>
        ext i
        fin_cases i
        · rw [Nat.add_succ, picardSeq_succ, lambdaMap_apply, ih (by omega)]
          dsimp only [F, lam]
          ring
        · rw [Nat.add_succ, picardSeq_succ, lambdaMap_apply, ih (by omega)]
          dsimp only [F, lam]
          ring
    rw [hstep k hk, hstep l hl]
    simp [prodSumDist_apply, hε]
  · intro c
    rw [isMultipleFixedPt_iff_forall]
    intro i
    simp only [F]
    ring

end FirstCorollary41Counterexamples

section Theorem41

variable {X : Type*}

/-- One-dimensional contraction principle on a complete $C$-distance space $(Y, \rho)$ whose
orbits are $T$-bounded (Proposition 3.4 of Choban 2016, used in Theorem 4.3). -/
theorem contraction_cauchy_and_unique_fixedPt_of_bounded {Y : Type*} [Nonempty Y] {ρ : Y → Y → ℝ}
    (hd : IsCDistance ρ) (hc : Metric.IsSemimetricComplete ρ) {T : Y → Y}
    (hcontr : IsContraction ρ T)
    (hbdd : ∀ y : Y, ∃ M : ℝ, ∀ n : ℕ, ρ y (T^[n] y) + ρ (T^[n] y) y ≤ M) :
    (∀ y : Y, Metric.IsSemimetricCauchy ρ (fun n ↦ T^[n] y) ∧
      ∃ b : Y, DistanceConvergesTo ρ (fun n ↦ T^[n] y) b) ∧
    ∃! b : Y, Function.IsFixedPt T b := by
  obtain ⟨α, hα0, hα1, hlip⟩ := isContraction_iff.mp hcontr
  have hiter : ∀ (k : ℕ) (u v : Y), ρ (T^[k] u) (T^[k] v) ≤ α ^ k * ρ u v := by
    intro k u v
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      calc ρ (T (T^[k] u)) (T (T^[k] v)) ≤ α * ρ (T^[k] u) (T^[k] v) := hlip _ _
        _ ≤ α * (α ^ k * ρ u v) := mul_le_mul_of_nonneg_left ih hα0
        _ = α ^ (k + 1) * ρ u v := by rw [pow_succ']; ring
  have horb_all : ∀ y : Y, Metric.IsSemimetricCauchy ρ (fun n ↦ T^[n] y) ∧
      ∃ b : Y, DistanceConvergesTo ρ (fun n ↦ T^[n] y) b := by
    intro y
    obtain ⟨M, hM⟩ := hbdd y
    have hM0 : 0 ≤ M := by
      have h0 := hM 0
      simp only [Function.iterate_zero, id_eq, hd.isDistance.self] at h0
      linarith
    have hcauchy : Metric.IsSemimetricCauchy ρ (fun n ↦ T^[n] y) := by
      rw [Metric.isSemimetricCauchy_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : 0 < M + 1)) hα1
      refine ⟨N, fun p q hp hq ↦ ?_⟩
      by_cases hpq : p ≤ q
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hpq
        have h1 : ρ (T^[p] y) (T^[p + r] y) ≤ α ^ p * M := by
          have hadd : T^[p + r] y = T^[p] (T^[r] y) := Function.iterate_add_apply T p r y
          rw [hadd]
          calc ρ (T^[p] y) (T^[p] (T^[r] y)) ≤ α ^ p * ρ y (T^[r] y) := hiter p y (T^[r] y)
            _ ≤ α ^ p * M :=
              mul_le_mul_of_nonneg_left
                (by linarith [hM r, hd.isDistance.nonneg (T^[r] y) y]) (pow_nonneg hα0 p)
        have hpow : α ^ p ≤ α ^ N := pow_le_pow_of_le_one hα0 hα1.le hp
        calc ρ (T^[p] y) (T^[p + r] y) ≤ α ^ p * M := h1
          _ ≤ α ^ N * (M + 1) := by nlinarith [pow_nonneg hα0 p, pow_nonneg hα0 N]
          _ < (ε / (M + 1)) * (M + 1) :=
            mul_lt_mul_of_pos_right hN (by linarith)
          _ = ε := div_mul_cancel₀ ε (by linarith)
      · push Not at hpq
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hpq.le
        have h1 : ρ (T^[q + r] y) (T^[q] y) ≤ α ^ q * M := by
          have hadd : T^[q + r] y = T^[q] (T^[r] y) := Function.iterate_add_apply T q r y
          rw [hadd]
          calc ρ (T^[q] (T^[r] y)) (T^[q] y) ≤ α ^ q * ρ (T^[r] y) y := hiter q (T^[r] y) y
            _ ≤ α ^ q * M :=
              mul_le_mul_of_nonneg_left
                (by linarith [hM r, hd.isDistance.nonneg y (T^[r] y)]) (pow_nonneg hα0 q)
        have hpow : α ^ q ≤ α ^ N := pow_le_pow_of_le_one hα0 hα1.le hq
        calc ρ (T^[q + r] y) (T^[q] y) ≤ α ^ q * M := h1
          _ ≤ α ^ N * (M + 1) := by nlinarith [pow_nonneg hα0 q, pow_nonneg hα0 N]
          _ < (ε / (M + 1)) * (M + 1) :=
            mul_lt_mul_of_pos_right hN (by linarith)
          _ = ε := div_mul_cancel₀ ε (by linarith)
    exact ⟨hcauchy, Metric.isSemimetricComplete_iff.mp hc (fun n ↦ T^[n] y) hcauchy⟩
  refine ⟨horb_all, ?_⟩
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨hcauchy, b, hb⟩ := horb_all y₀
  have hshift : Metric.IsSemimetricCauchy ρ (fun n ↦ T^[n + 1] y₀) := by
    rw [Metric.isSemimetricCauchy_iff] at hcauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    exact ⟨N, fun k l hk hl ↦ hN (by omega) (by omega)⟩
  have hlim1 : DistanceConvergesTo ρ (fun n ↦ T^[n + 1] y₀) b := hb.shift 1
  have hlim2 : DistanceConvergesTo ρ (fun n ↦ T^[n + 1] y₀) (T b) := by
    rw [hd.isDistance.convergesTo_iff_eps] at hb ⊢
    intro ε hε
    by_cases hαz : α = 0
    · refine ⟨0, fun n _ ↦ ?_⟩
      rw [Function.iterate_succ_apply']
      have h0 := hlip b (T^[n] y₀)
      rw [hαz, zero_mul] at h0
      linarith
    · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
      obtain ⟨N, hN⟩ := hb (ε / α) (div_pos hε hα_pos)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Function.iterate_succ_apply']
      calc ρ (T b) (T (T^[n] y₀)) ≤ α * ρ b (T^[n] y₀) := hlip b (T^[n] y₀)
        _ < α * (ε / α) := mul_lt_mul_of_pos_left (hN n hn) hα_pos
        _ = ε := mul_div_cancel₀ ε hα_pos.ne'
  have hfix : Function.IsFixedPt T b := hd.2 (fun n ↦ T^[n + 1] y₀) (T b) b hshift hlim2 hlim1
  refine ⟨b, hfix, fun c hc_fix ↦ ?_⟩
  have hle : ρ c b ≤ α * ρ c b := by
    calc ρ c b = ρ (T c) (T b) := by rw [hc_fix, hfix]
      _ ≤ α * ρ c b := hlip c b
  have h0 : ρ c b = 0 := by nlinarith [hd.isDistance.nonneg c b]
  exact hd.eq_zero_iff.mp h0

/-- Theorem 4.3(1): in a $(F, \lambda)$-bounded complete $C$-distance space
$(X, d)$, if $F : X^m \to X$ is a $\lambda$-contraction, then every Picard sequence of $\lambda F$
is a convergent Cauchy sequence and $F$ has a unique $\lambda$-multiple fixed point. -/
theorem theorem_4_1_part1 [Nonempty X] {m : ℕ} {d : X → X → ℝ} (hd : IsCDistance d)
    (hc : Metric.IsSemimetricComplete d) {F : (Fin m → X) → X} (lam : Fin m → Fin m → Fin m)
    (hbdd : IsSpaceBounded d F lam) (hF : IsLambdaContraction d F) :
    (∀ a : Fin m → X,
      Metric.IsSemimetricCauchy (prodMaxDist d) (picardSeq F lam a) ∧
        ∃ b : Fin m → X, DistanceConvergesTo (prodMaxDist d) (picardSeq F lam a) b) ∧
    ∃! b : Fin m → X, IsMultipleFixedPt F lam b :=
  contraction_cauchy_and_unique_fixedPt_of_bounded
    (isCDistance_prodMaxDist hd m) (isSemimetricComplete_prodMaxDist hd.isDistance hc m)
    (hF.isContraction_lambdaMap hd.isDistance lam) hbdd

/-- Theorem 4.3(2): in a $(F, \lambda)$-bounded complete $C$-distance space $(X, d)$, if
$F : X^m \to X$ is a $\bar{\lambda}$-contraction, then for **arbitrary** $\lambda$ (without
surjectivity or multiplicity restrictions, including Berinde–Borcut's triple fixed point), every
Picard sequence of $\lambda F$ is a convergent Cauchy sequence in $\bar{d}^m$ and $F$ has a unique
$\lambda$-multiple fixed point. Proved via `IsBarLambdaContraction.isLambdaContraction` and
Proposition 2.3(10). -/
theorem theorem_4_1_part2 [Nonempty X] {m : ℕ} {d : X → X → ℝ} (hd : IsCDistance d)
    (hc : Metric.IsSemimetricComplete d) {F : (Fin m → X) → X} (lam : Fin m → Fin m → Fin m)
    (hbdd : IsSpaceBounded d F lam) (hF : IsBarLambdaContraction d F) :
    (∀ a : Fin m → X,
      Metric.IsSemimetricCauchy (prodSumDist d) (picardSeq F lam a) ∧
        ∃ b : Fin m → X, DistanceConvergesTo (prodSumDist d) (picardSeq F lam a) b) ∧
    ∃! b : Fin m → X, IsMultipleFixedPt F lam b := by
  obtain ⟨horb, huniq⟩ := theorem_4_1_part1 hd hc lam hbdd hF.isLambdaContraction
  refine ⟨fun a ↦ ?_, huniq⟩
  obtain ⟨hcauchy, b, hconv⟩ := horb a
  exact ⟨(isSemimetricCauchy_prodMaxDist_iff_prodSumDist hd.isDistance).mp hcauchy,
    b, (distanceConvergesTo_prodMaxDist_iff_prodSumDist hd.isDistance).mp hconv⟩

/-- Direct $\bar{d}^m$-contraction proof of Theorem 4.3(2) for index families satisfying the sharp
coordinate-multiplicity bound `∀ r, card ≤ m` via `prop_3_2_prodSumDist_lambdaMap_le_of_card_le`.
Note that Berinde–Borcut's triple-fixed-point family violates this multiplicity bound at index `1`
(multiplicity `4 > 3`, `card_filter_berindeBorcutLam_one`), whereas `theorem_4_1_part2` above holds
unconditionally for arbitrary $\lambda$. -/
theorem theorem_4_1_part2_of_card_le [Nonempty X] {m : ℕ} [NeZero m] {d : X → X → ℝ}
    (hd : IsCDistance d) (hc : Metric.IsSemimetricComplete d) {F : (Fin m → X) → X}
    {lam : Fin m → Fin m → Fin m} (hbdd : IsSpaceBounded d F lam)
    (hF : IsBarLambdaContraction d F)
    (hcard : ∀ r : Fin m,
      (Finset.univ.filter fun p : Fin m × Fin m ↦ lam p.1 p.2 = r).card ≤ m) :
    (∀ a : Fin m → X,
      Metric.IsSemimetricCauchy (prodSumDist d) (picardSeq F lam a) ∧
        ∃ b : Fin m → X, DistanceConvergesTo (prodSumDist d) (picardSeq F lam a) b) ∧
    ∃! b : Fin m → X, IsMultipleFixedPt F lam b := by
  obtain ⟨k, hk0, hk1, hlip⟩ := isBarLambdaContraction_iff.mp hF
  have hcontr : IsContraction (prodSumDist d) (lambdaMap F lam) :=
    ⟨k, hk0, hk1, fun a b ↦ prop_3_2_prodSumDist_lambdaMap_le_of_card_le hd.isDistance F lam hk0 a b
      (fun i ↦ hlip _ _) hcard⟩
  have hbdd_sum :
      ∀ a : Fin m → X, ∃ M : ℝ, ∀ n : ℕ,
        prodSumDist d a (picardSeq F lam a n) + prodSumDist d (picardSeq F lam a n) a ≤ M :=
    fun a ↦ (isOrbitBounded_iff_prodSumDist hd.isDistance F lam a).mp (hbdd a)
  exact contraction_cauchy_and_unique_fixedPt_of_bounded
    (isCDistance_prodSumDist hd m) (isSemimetricComplete_prodSumDist hd.isDistance hc m)
    hcontr hbdd_sum

end Theorem41

end Papers.arxiv_1701_00517
