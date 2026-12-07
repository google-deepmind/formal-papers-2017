module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitrofan M. Choban, Vasile Berinde, "Two
   open problems in the fixed point theory of contractive type mappings on first-countable
   quasimetric spaces", arXiv:1701.00519 (v1), https://arxiv.org/abs/1701.00519. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Topology.MetricSpace.QuasiMetric.Basic
public import Mathlib.Topology.Sequences

import Mathlib.Tactic

/-!
# Distance Spaces, $N$/$F$/$H$-Distances, Induced Topologies, and Contractions

This module formalizes the foundational definitions and topological characterizations from Sections
1 and 4 of Mitrofan M. Choban and Vasile Berinde, *Two open problems in the fixed point theory of
contractive type mappings on first-countable quasimetric spaces* (`arXiv:1701.00519v1`).

## Main declarations

- `IsDistance`, `isDistance_iff_add_eq_zero`, `isDistance_of_isT0QuasiMetric`: distance spaces on
  canonical `QuasiUniformity.IsPremetric` and `Metric.IsT0QuasiMetric` carriers.
- `associateFunctional`, `associateFunctional_eq_of_isT0QuasiMetric`,
  `exists_isT0QuasiMetric_associateFunctional_not_symm`: the chain-infimum functional $\bar\rho$ of
  Equation `(1)` and non-symmetry on quasimetric spaces.
- `sequentialSpace_weakMetricTopology`, `t0Space_weakMetricTopology_of_ball_nhds`,
  `not_t0Space_weakMetricTopology_of_isDistance`: the $d$-open topology
  $\mathcal{T}(d) = \mathrm{Metric.weakMetricTopology}\,d$ is sequential, is $T_0$ when forward
  open balls are neighborhoods of their centers, and can fail $T_0$-separation for arbitrary
  distances without ball regularity.
- `ConvergesTo`, `IsCauchySeq`, `IsComplete`: sequential convergence, two-sided Cauchy sequences,
  and completeness in distance spaces.
- `IsSymmetricDistance`, `IsNDistance`, `IsFDistance`, `IsHDistance`,
  `IsNDistance.isHDistance_of_symm`, `isHDistance_iff_unique_limit`,
  `IsNDistance.firstCountableTopology`, `IsNDistance.t2Space_of_isHDistance`: $N$-distances,
  Fréchet $F$-distances, Hausdorff $H$-distances, Nedev's limit-uniqueness characterization, and
  first-countability / Hausdorffness of $(X, \mathcal{T}(d))$.
- `IsLipschitzWith`, `IsContractionWith`, `IsNonexpansive`,
  `IsLipschitzWith.continuous_weakMetricTopology`: contractive and Lipschitz self-maps.
- `IsLocalBMetric`, `DislocatedConvergesTo`, `IsDislocatedComplete`: local $b$-metric inequality,
  dislocated convergence ($s$-limit), and dislocated completeness.

## Source correspondence

- `main.tex`, Section 1 (Equation `(1)`, lines 163–271), Section 2 (Equation `(2)`, lines 277–291),
  and Section 4 (lines 900–919).

## Formalization notes

See `README.md` (`## Formalization Notes`) regarding $T_0$-separation of $\mathcal{T}(d)$ for
general distance functions without ball regularity (Section 1, line 199, disproved in
`not_t0Space_weakMetricTopology_of_isDistance`).
-/

public section

open Filter Function PaperLib Set TopologicalSpace Topology
open scoped NNReal

namespace Papers.arxiv_1701_00519

/-! ### Distance Spaces and Associate Functional -/

section Distance

variable {X : Type*}

/-- A nonnegative binary function $d : X \times X \to \mathbb{R}$ is a *distance* on $X$ if
$d(x, y) + d(y, x) = 0 \iff x = y$, equivalently `QuasiUniformity.IsPremetric d` together with
mutual zero-distance separation. -/
@[expose]
def IsDistance (d : X → X → ℝ) : Prop :=
  QuasiUniformity.IsPremetric d ∧ ∀ ⦃x y : X⦄, d x y = 0 → d y x = 0 → x = y

/-- Definitional unfolding of `IsDistance`. -/
lemma isDistance_def (d : X → X → ℝ) :
    IsDistance d =
      (QuasiUniformity.IsPremetric d ∧ ∀ ⦃x y : X⦄, d x y = 0 → d y x = 0 → x = y) := rfl

/-- Characterization of `IsDistance` via premetric axioms and mutual vanishing. -/
@[simp, grind =]
lemma isDistance_iff {d : X → X → ℝ} :
    IsDistance d ↔
      QuasiUniformity.IsPremetric d ∧ ∀ ⦃x y : X⦄, d x y = 0 → d y x = 0 → x = y := Iff.rfl

lemma IsDistance.isPremetric {d : X → X → ℝ} (hd : IsDistance d) :
    QuasiUniformity.IsPremetric d := hd.1

lemma IsDistance.nonneg {d : X → X → ℝ} (hd : IsDistance d) (x y : X) : 0 ≤ d x y :=
  hd.1.nonneg x y

lemma IsDistance.self {d : X → X → ℝ} (hd : IsDistance d) (x : X) : d x x = 0 :=
  hd.1.self x

lemma IsDistance.eq_of_eq_zero {d : X → X → ℝ} (hd : IsDistance d) {x y : X}
    (hxy : d x y = 0) (hyx : d y x = 0) : x = y :=
  hd.2 hxy hyx

/-- Equivalence with the paper's two axioms $(i_m)$ $d(x, y) \ge 0$ and $(ii_m)$
$d(x, y) + d(y, x) = 0 \iff x = y$. -/
theorem isDistance_iff_add_eq_zero {d : X → X → ℝ} :
    IsDistance d ↔ (∀ x y, 0 ≤ d x y) ∧ ∀ x y, d x y + d y x = 0 ↔ x = y := by
  refine ⟨fun hd ↦ ⟨hd.nonneg, fun x y ↦ ⟨fun h ↦ hd.eq_of_eq_zero
      (le_antisymm (by linarith [hd.nonneg y x]) (hd.nonneg x y))
      (le_antisymm (by linarith [hd.nonneg x y]) (hd.nonneg y x)),
    fun h ↦ by simp [h, hd.self]⟩⟩, fun ⟨hpos, hsum⟩ ↦ ?_⟩
  refine ⟨⟨hpos, fun x ↦ ?_⟩, fun x y hxy hyx ↦ (hsum x y).mp (by linarith)⟩
  have h0 : d x x + d x x = 0 := (hsum x x).mpr rfl
  linarith [hpos x x]

/-- Every $T_0$-quasi-metric (`Metric.IsT0QuasiMetric`) is a distance. -/
theorem isDistance_of_isT0QuasiMetric {d : X → X → ℝ} [hd : Metric.IsT0QuasiMetric d] :
    IsDistance d :=
  ⟨Metric.IsT0QuasiMetric.isPremetric d, fun _ _ h1 h2 ↦
    Metric.IsT0QuasiMetric.eq_zero_and_eq_zero_iff.mp ⟨h1, h2⟩⟩

/-- Every weak metric (`Metric.IsWeakMetric`) is a distance. -/
theorem isDistance_of_isWeakMetric {d : X → X → ℝ} (hd : Metric.IsWeakMetric d) :
    IsDistance d :=
  ⟨hd.isQuasiPseudometric.isPremetric, fun _ _ h _ ↦ hd.eq_of_eq_zero h⟩

/-- Sum along a finite intermediate chain $x \to z_1 \to \dots \to z_n \to y$. -/
@[expose]
def chainSum (ρ : X → X → ℝ) (x y : X) : List X → ℝ
  | [] => ρ x y
  | z :: zs => ρ x z + chainSum ρ z y zs

private lemma chainSum_nonneg {ρ : X → X → ℝ} (hpos : ∀ u v, 0 ≤ ρ u v)
    (x y : X) (zs : List X) : 0 ≤ chainSum ρ x y zs := by
  induction zs generalizing x with
  | nil => exact hpos x y
  | cons z zs ih => exact add_nonneg (hpos x z) (ih z)

private lemma le_chainSum_of_triangle {ρ : X → X → ℝ}
    (htri : ∀ u v w, ρ u w ≤ ρ u v + ρ v w) (x y : X) (zs : List X) :
    ρ x y ≤ chainSum ρ x y zs := by
  induction zs generalizing x with
  | nil => exact le_rfl
  | cons z zs ih =>
    have h1 := htri x z y
    have h2 := ih z
    change ρ x y ≤ ρ x z + chainSum ρ z y zs
    linarith

/-- The associate functional $\bar\rho(x, y) = \inf \{\rho(x, z_1) + \dots + \rho(z_n, y)\}$ of
Equation `(1)` (`main.tex`, Section 1, lines 166–172). -/
@[expose]
noncomputable def associateFunctional (ρ : X → X → ℝ) (x y : X) : ℝ :=
  sInf (Set.range (chainSum ρ x y))

/-- Definitional unfolding of `associateFunctional`. -/
lemma associateFunctional_def (ρ : X → X → ℝ) (x y : X) :
    associateFunctional ρ x y = sInf (Set.range (chainSum ρ x y)) := rfl

/-- When $\rho$ is a $T_0$-quasi-metric, the triangle inequality forces $\bar\rho = \rho$. -/
theorem associateFunctional_eq_of_isT0QuasiMetric {ρ : X → X → ℝ} [hd : Metric.IsT0QuasiMetric ρ]
    (x y : X) : associateFunctional ρ x y = ρ x y := by
  rw [associateFunctional_def]
  refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨[], rfl⟩) (le_csInf ⟨ρ x y, ⟨[], rfl⟩⟩ ?_)
  · rintro _ ⟨zs, rfl⟩
    exact chainSum_nonneg (Metric.IsT0QuasiMetric.nonneg ρ) x y zs
  · rintro _ ⟨zs, rfl⟩
    exact le_chainSum_of_triangle (Metric.IsT0QuasiMetric.triangle ρ) x y zs

/-- On a two-point space, there exists a quasimetric $\rho$ whose associate functional $\bar\rho$
is not symmetric and hence is not a metric. -/
theorem exists_isT0QuasiMetric_associateFunctional_not_symm :
    ∃ (ρ : Bool → Bool → ℝ), Metric.IsT0QuasiMetric ρ ∧
      associateFunctional ρ false true ≠ associateFunctional ρ true false := by
  let ρ : Bool → Bool → ℝ := fun a b ↦
    match a, b with
    | false, false => 0
    | true, true => 0
    | false, true => 1
    | true, false => 2
  have hq : Metric.IsT0QuasiMetric ρ :=
    Metric.isT0QuasiMetric_iff.mpr
      ⟨⟨⟨fun a b ↦ by cases a <;> cases b <;> norm_num [ρ],
        fun a ↦ by cases a <;> rfl⟩,
        fun a b c ↦ by cases a <;> cases b <;> cases c <;> norm_num [ρ]⟩,
        fun a b h1 h2 ↦ by cases a <;> cases b <;> simp [ρ] at h1 h2 ⊢⟩
  refine ⟨ρ, hq, ?_⟩
  rw [associateFunctional_eq_of_isT0QuasiMetric, associateFunctional_eq_of_isT0QuasiMetric]
  norm_num [ρ]

end Distance

/-! ### Topology $\mathcal{T}(d)$, Convergence, Cauchy Sequences, and Completeness -/

section TopologyAndConvergence

variable {X : Type*}

/-- A sequence $u : \mathbb{N} \to X$ *converges* to $x \in X$ with respect to $d$ if
$\lim_{n \to \infty} d(x, u_n) = 0$. -/
@[expose]
def ConvergesTo (d : X → X → ℝ) (u : ℕ → X) (x : X) : Prop :=
  Filter.Tendsto (fun n ↦ d x (u n)) Filter.atTop (nhds 0)

/-- Definitional unfolding of `ConvergesTo`. -/
lemma convergesTo_def (d : X → X → ℝ) (u : ℕ → X) (x : X) :
    ConvergesTo d u x = Filter.Tendsto (fun n ↦ d x (u n)) Filter.atTop (nhds 0) := rfl

/-- Characterization of `ConvergesTo`. -/
@[simp, grind =]
lemma convergesTo_iff {d : X → X → ℝ} {u : ℕ → X} {x : X} :
    ConvergesTo d u x ↔ Filter.Tendsto (fun n ↦ d x (u n)) Filter.atTop (nhds 0) := Iff.rfl

/-- $\varepsilon$-$N$ characterization of `ConvergesTo` for a distance function. -/
lemma convergesTo_iff_eps {d : X → X → ℝ} (hd : IsDistance d) {u : ℕ → X} {x : X} :
    ConvergesTo d u x ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → d x (u n) < ε := by
  rw [convergesTo_iff, Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg x (u n))] at h1
    exact h1
  · obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg x (u n))]
    exact hN n hn

/-- Convergence $\lim_{n \to \infty} d(x, u_n) = 0$ implies convergence in $\mathcal{T}(d)$. -/
theorem ConvergesTo.tendsto_weakMetricTopology {d : X → X → ℝ} {u : ℕ → X} {x : X}
    (hu : ConvergesTo d u x) :
    Filter.Tendsto u Filter.atTop (@nhds X (Metric.weakMetricTopology d) x) := by
  let _ : TopologicalSpace X := Metric.weakMetricTopology d
  rw [tendsto_nhds]
  intro U hU hxU
  obtain ⟨r, hr, hball⟩ := (Metric.isOpen_weakMetricTopology_iff).mp hU x hxU
  have hev : ∀ᶠ n in Filter.atTop, d x (u n) < r :=
    hu.eventually (Iio_mem_nhds hr)
  exact hev.mono fun n hn ↦ hball hn

/-- Shifting a sequence by one preserves `ConvergesTo`. -/
lemma convergesTo_shift_iff (d : X → X → ℝ) (u : ℕ → X) (x : X) :
    ConvergesTo d (fun n ↦ u (n + 1)) x ↔ ConvergesTo d u x :=
  tendsto_add_atTop_iff_nat 1 (f := fun n ↦ d x (u n))

/-- A constant sequence converges to its value in any distance space. -/
lemma convergesTo_const {d : X → X → ℝ} (hd : IsDistance d) (x : X) :
    ConvergesTo d (fun _ ↦ x) x := by
  simp [convergesTo_iff, hd.self x]

/-- Every distance space $(X, \mathcal{T}(d))$ is a sequential space: any sequentially closed
subset is $\mathcal{T}(d)$-closed. -/
theorem sequentialSpace_weakMetricTopology {d : X → X → ℝ} (hd : IsDistance d) :
    @SequentialSpace X (Metric.weakMetricTopology d) := by
  let _ : TopologicalSpace X := Metric.weakMetricTopology d
  refine SequentialSpace.mk fun s hs ↦ ?_
  rw [← isOpen_compl_iff, Metric.isOpen_weakMetricTopology_iff]
  intro x hx
  by_contra! hnot
  have hmem : ∀ n : ℕ, ∃ y : X, y ∈ QuasiUniformity.forwardOpenBall d x (1 / ((n : ℝ) + 1)) ∧
      y ∈ s := by
    intro n
    have hsub := hnot (1 / ((n : ℝ) + 1)) (by positivity)
    rw [not_subset] at hsub
    obtain ⟨y, hyb, hyc⟩ := hsub
    rw [mem_compl_iff, not_not] at hyc
    exact ⟨y, hyb, hyc⟩
  choose u hu_ball hu_s using hmem
  have hconv : ConvergesTo d u x := by
    rw [convergesTo_iff_eps hd]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ (hu_ball n).trans_le ?_⟩
    have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    exact (one_div_le_one_div_of_le (by positivity) hle).trans hN.le
  exact hx (hs hu_s hconv.tendsto_weakMetricTopology)

/-- Whenever forward open balls are $\mathcal{T}(d)$-neighborhoods of their centers, $(X,
\mathcal{T}(d))$ is a $T_0$-space. -/
theorem t0Space_weakMetricTopology_of_ball_nhds {d : X → X → ℝ} (hd : IsDistance d)
    (hball : ∀ x : X, ∀ r > 0,
      QuasiUniformity.forwardOpenBall d x r ∈ @nhds X (Metric.weakMetricTopology d) x) :
    @T0Space X (Metric.weakMetricTopology d) := by
  let _ : TopologicalSpace X := Metric.weakMetricTopology d
  rw [t0Space_iff_inseparable]
  intro x y hxy
  have h1 : d x y = 0 := by
    refine le_antisymm (le_of_not_gt fun hgt ↦ ?_) (hd.nonneg x y)
    have hmem : QuasiUniformity.forwardOpenBall d x (d x y) ∈ nhds x := hball x (d x y) hgt
    rw [hxy.nhds_eq] at hmem
    have hy : y ∈ QuasiUniformity.forwardOpenBall d x (d x y) := mem_of_mem_nhds hmem
    rw [QuasiUniformity.mem_forwardOpenBall] at hy
    exact lt_irrefl _ hy
  have h2 : d y x = 0 := by
    refine le_antisymm (le_of_not_gt fun hgt ↦ ?_) (hd.nonneg y x)
    have hmem : QuasiUniformity.forwardOpenBall d y (d y x) ∈ nhds y := hball y (d y x) hgt
    rw [← hxy.nhds_eq] at hmem
    have hx : x ∈ QuasiUniformity.forwardOpenBall d y (d y x) := mem_of_mem_nhds hmem
    rw [QuasiUniformity.mem_forwardOpenBall] at hx
    exact lt_irrefl _ hx
  exact hd.eq_of_eq_zero h1 h2

/-- Counterexample showing that $(X, \mathcal{T}(d))$ need not be a $T_0$-space for an arbitrary
distance function $d$ without forward-ball neighborhood regularity (`main.tex`, Section 1,
line 199): on $X = \{a, b\} \cup \mathbb{N}$ (`Bool ⊕ ℕ`), set $d(x, x) = 0$,
$d(a, b) = d(b, a) = 1$, $d(a, n) = d(b, n) = 2^{-n}$, $d(n, a) = d(n, b) = 0$, and
$d(m, n) = 1$ for $m \ne n$. Then `IsDistance d` holds, yet $a \ne b$ share the exact same
$\mathcal{T}(d)$-open neighborhoods. -/
theorem not_t0Space_weakMetricTopology_of_isDistance :
    ∃ (X : Type) (d : X → X → ℝ), IsDistance d ∧ ¬ @T0Space X (Metric.weakMetricTopology d) := by
  let d : Bool ⊕ ℕ → Bool ⊕ ℕ → ℝ := fun x y ↦
    match x, y with
    | .inl b₁, .inl b₂ => if b₁ = b₂ then 0 else 1
    | .inl _, .inr n => (1 / 2 : ℝ) ^ n
    | .inr _, .inl _ => 0
    | .inr m, .inr n => if m = n then 0 else 1
  have hd : IsDistance d := by
    refine ⟨⟨fun x y ↦ ?_, fun x ↦ ?_⟩, fun x y hxy hyx ↦ ?_⟩
    · cases x <;> cases y <;> simp only [d] <;> positivity
    · cases x <;> simp [d]
    · cases x with
      | inl b₁ =>
        cases y with
        | inl b₂ =>
          simp only [d] at hxy
          by_cases hb : b₁ = b₂
          · simp [hb]
          · simp [hb] at hxy
        | inr n =>
          simp only [d] at hxy
          exact absurd hxy (by positivity)
      | inr m =>
        cases y with
        | inl _ =>
          simp only [d] at hyx
          exact absurd hyx (by positivity)
        | inr n =>
          simp only [d] at hxy
          by_cases hmn : m = n
          · simp [hmn]
          · simp [hmn] at hxy
  refine ⟨Bool ⊕ ℕ, d, hd, fun ht0 ↦ ?_⟩
  let _ : TopologicalSpace (Bool ⊕ ℕ) := Metric.weakMetricTopology d
  have h_insep : Inseparable (Sum.inl true : Bool ⊕ ℕ) (Sum.inl false) := by
    rw [inseparable_iff_forall_isOpen]
    intro U hU
    rw [Metric.isOpen_weakMetricTopology_iff] at hU
    refine ⟨fun htrue ↦ ?_, fun hfalse ↦ ?_⟩
    · obtain ⟨r, hr, hball⟩ := hU (Sum.inl true) htrue
      obtain ⟨n, hn⟩ :=
        ((tendsto_order.mp (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num))).2 r hr).exists
      have hnU : (Sum.inr n : Bool ⊕ ℕ) ∈ U := hball (by simpa [d] using hn)
      obtain ⟨s, hs, hball_n⟩ := hU (Sum.inr n) hnU
      exact hball_n (by simpa [d] using hs)
    · obtain ⟨r, hr, hball⟩ := hU (Sum.inl false) hfalse
      obtain ⟨n, hn⟩ :=
        ((tendsto_order.mp (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num))).2 r hr).exists
      have hnU : (Sum.inr n : Bool ⊕ ℕ) ∈ U := hball (by simpa [d] using hn)
      obtain ⟨s, hs, hball_n⟩ := hU (Sum.inr n) hnU
      exact hball_n (by simpa [d] using hs)
  have _ : T0Space (Bool ⊕ ℕ) := ht0
  have heq : (Sum.inl true : Bool ⊕ ℕ) = Sum.inl false := h_insep.eq
  cases heq

/-- A sequence $u : \mathbb{N} \to X$ is *Cauchy* (fundamental) in $(X, d)$ if
$\lim_{n, m \to \infty} d(u_n, u_m) = 0$. -/
@[expose]
def IsCauchySeq (d : X → X → ℝ) (u : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → d (u m) (u n) < ε

/-- Definitional unfolding of `IsCauchySeq`. -/
lemma isCauchySeq_def (d : X → X → ℝ) (u : ℕ → X) :
    IsCauchySeq d u =
      (∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → d (u m) (u n) < ε) := rfl

/-- Characterization of `IsCauchySeq`. -/
@[simp, grind =]
lemma isCauchySeq_iff {d : X → X → ℝ} {u : ℕ → X} :
    IsCauchySeq d u ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → d (u m) (u n) < ε := Iff.rfl

/-- Every strictly monotone subsequence of a Cauchy sequence is Cauchy. -/
lemma IsCauchySeq.subseq {d : X → X → ℝ} {u : ℕ → X} (hu : IsCauchySeq d u)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsCauchySeq d (u ∘ φ) := fun ε hε ↦
  let ⟨N, hN⟩ := hu ε hε
  ⟨N, fun m n hm hn ↦ hN (φ m) (φ n) (hm.trans (hφ.id_le m)) (hn.trans (hφ.id_le n))⟩

/-- A Cauchy sequence in a distance space satisfies $\lim_{n \to \infty} d(u_n, u_{n+1}) = 0$. -/
theorem IsCauchySeq.tendsto_step_zero {d : X → X → ℝ} (hd : IsDistance d) {u : ℕ → X}
    (hu : IsCauchySeq d u) :
    Filter.Tendsto (fun n ↦ d (u n) (u (n + 1))) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hu ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg (u n) (u (n + 1)))]
  exact hN n (n + 1) hn (Nat.le_succ_of_le hn)

/-- A constant sequence is Cauchy in any distance space. -/
lemma isCauchySeq_const {d : X → X → ℝ} (hd : IsDistance d) (x : X) :
    IsCauchySeq d (fun _ ↦ x) := fun ε hε ↦
  ⟨0, fun _ _ _ _ ↦ by simpa [hd.self x] using hε⟩

/-- A distance space $(X, d)$ is *complete* if every Cauchy sequence converges to some point in
$X$. -/
@[expose]
def IsComplete (d : X → X → ℝ) : Prop :=
  ∀ u : ℕ → X, IsCauchySeq d u → ∃ x : X, ConvergesTo d u x

/-- Definitional unfolding of `IsComplete`. -/
lemma isComplete_def (d : X → X → ℝ) :
    IsComplete d = (∀ u : ℕ → X, IsCauchySeq d u → ∃ x : X, ConvergesTo d u x) := rfl

/-- Characterization of `IsComplete`. -/
@[simp, grind =]
lemma isComplete_iff {d : X → X → ℝ} :
    IsComplete d ↔ ∀ u : ℕ → X, IsCauchySeq d u → ∃ x : X, ConvergesTo d u x := Iff.rfl

end TopologyAndConvergence

/-! ### Symmetric Distances, $N$-Distances, $F$-Distances, and $H$-Distances -/

section DistanceClasses

variable {X : Type*}

/-- A distance $d$ is *symmetric* if $d(x, y) = d(y, x)$ for all $x, y \in X$. -/
@[expose]
def IsSymmetricDistance (d : X → X → ℝ) : Prop :=
  IsDistance d ∧ ∀ x y : X, d x y = d y x

/-- Definitional unfolding of `IsSymmetricDistance`. -/
lemma isSymmetricDistance_def (d : X → X → ℝ) :
    IsSymmetricDistance d = (IsDistance d ∧ ∀ x y : X, d x y = d y x) := rfl

/-- Characterization of `IsSymmetricDistance`. -/
@[simp, grind =]
lemma isSymmetricDistance_iff {d : X → X → ℝ} :
    IsSymmetricDistance d ↔ IsDistance d ∧ ∀ x y : X, d x y = d y x := Iff.rfl

lemma IsSymmetricDistance.isDistance {d : X → X → ℝ} (hd : IsSymmetricDistance d) :
    IsDistance d := hd.1

lemma IsSymmetricDistance.symm {d : X → X → ℝ} (hd : IsSymmetricDistance d) (x y : X) :
    d x y = d y x := hd.2 x y

/-- A distance $d$ on $X$ is an *$N$-distance* (condition `(N)`) if for each $x \in X$ and
$\varepsilon > 0$ there exists $\delta > 0$ such that $d(x, y) \le \delta$ and $d(y, z) \le \delta$
imply $d(x, z) \le \varepsilon$. -/
@[expose]
def IsNDistance (d : X → X → ℝ) : Prop :=
  IsDistance d ∧ ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ y z : X, d x y ≤ δ → d y z ≤ δ → d x z ≤ ε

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

lemma IsNDistance.exists_delta {d : X → X → ℝ} (hd : IsNDistance d) (x : X) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ y z : X, d x y ≤ δ → d y z ≤ δ → d x z ≤ ε :=
  hd.2 x ε hε

/-- A distance $d$ on $X$ is an *$F$-distance* or *Fréchet distance* (condition `(F)`) if for
each $\varepsilon > 0$ there exists $\delta > 0$ such that $d(x, y) \le \delta$ and
$d(y, z) \le \delta$ imply $d(x, z) \le \varepsilon$. -/
@[expose]
def IsFDistance (d : X → X → ℝ) : Prop :=
  IsDistance d ∧ ∀ ε > 0, ∃ δ > 0, ∀ x y z : X, d x y ≤ δ → d y z ≤ δ → d x z ≤ ε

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

/-- Every $F$-distance is an $N$-distance. -/
theorem IsFDistance.isNDistance {d : X → X → ℝ} (hd : IsFDistance d) : IsNDistance d :=
  ⟨hd.1, fun _ ε hε ↦ let ⟨δ, hδ, h⟩ := hd.2 ε hε; ⟨δ, hδ, fun y z ↦ h _ y z⟩⟩

/-- Every $T_0$-quasi-metric is an $F$-distance. -/
theorem isFDistance_of_isT0QuasiMetric {d : X → X → ℝ} [hd : Metric.IsT0QuasiMetric d] :
    IsFDistance d :=
  ⟨isDistance_of_isT0QuasiMetric, fun ε hε ↦ ⟨ε / 2, half_pos hε, fun x y z hxy hyz ↦
    (Metric.IsT0QuasiMetric.triangle d x y z).trans (by linarith)⟩⟩

/-- Every $T_0$-quasi-metric is an $N$-distance. -/
theorem isNDistance_of_isT0QuasiMetric {d : X → X → ℝ} [Metric.IsT0QuasiMetric d] :
    IsNDistance d :=
  (isFDistance_of_isT0QuasiMetric (d := d)).isNDistance

/-- A distance space $(X, d)$ is an *$H$-distance space* if for any two distinct points
$x, y \in X$ there exists $\delta > 0$ such that $d(x, z) + d(y, z) \ge \delta$ for all $z \in X$.
-/
@[expose]
def IsHDistance (d : X → X → ℝ) : Prop :=
  IsDistance d ∧ ∀ ⦃x y : X⦄, x ≠ y → ∃ δ > 0, ∀ z : X, δ ≤ d x z + d y z

/-- Definitional unfolding of `IsHDistance`. -/
lemma isHDistance_def (d : X → X → ℝ) :
    IsHDistance d =
      (IsDistance d ∧ ∀ ⦃x y : X⦄, x ≠ y → ∃ δ > 0, ∀ z : X, δ ≤ d x z + d y z) := rfl

/-- Characterization of `IsHDistance`. -/
@[simp, grind =]
lemma isHDistance_iff {d : X → X → ℝ} :
    IsHDistance d ↔
      IsDistance d ∧ ∀ ⦃x y : X⦄, x ≠ y → ∃ δ > 0, ∀ z : X, δ ≤ d x z + d y z := Iff.rfl

lemma IsHDistance.isDistance {d : X → X → ℝ} (hd : IsHDistance d) : IsDistance d := hd.1

/-- Equivalent ball-disjointness formulation of `IsHDistance`: distinct points $x \ne y$ admit
$\delta > 0$ with $B(x, d, \delta) \cap B(y, d, \delta) = \emptyset$. -/
theorem isHDistance_iff_disjoint_balls {d : X → X → ℝ} :
    IsHDistance d ↔ IsDistance d ∧ ∀ ⦃x y : X⦄, x ≠ y →
      ∃ δ > 0, Disjoint (QuasiUniformity.forwardOpenBall d x δ)
        (QuasiUniformity.forwardOpenBall d y δ) := by
  refine ⟨fun hd ↦ ⟨hd.1, fun x y hxy ↦ ?_⟩, fun ⟨hd, hdisj⟩ ↦ ⟨hd, fun x y hxy ↦ ?_⟩⟩
  · obtain ⟨δ, hδ, hsum⟩ := hd.2 hxy
    refine ⟨δ / 2, half_pos hδ, Set.disjoint_left.mpr fun z hxz hyz ↦ ?_⟩
    rw [QuasiUniformity.mem_forwardOpenBall] at hxz hyz
    linarith [hsum z]
  · obtain ⟨δ, hδ, hdisj⟩ := hdisj hxy
    refine ⟨δ, hδ, fun z ↦ ?_⟩
    by_contra! hlt
    have hxz : z ∈ QuasiUniformity.forwardOpenBall d x δ := by
      rw [QuasiUniformity.mem_forwardOpenBall]
      linarith [hd.nonneg y z]
    have hyz : z ∈ QuasiUniformity.forwardOpenBall d y δ := by
      rw [QuasiUniformity.mem_forwardOpenBall]
      linarith [hd.nonneg x z]
    exact Set.disjoint_left.mp hdisj hxz hyz

/-- Any symmetric $N$-distance is an $H$-distance (`main.tex` line 269). -/
theorem IsNDistance.isHDistance_of_symm {d : X → X → ℝ} (hN : IsNDistance d)
    (hsymm : ∀ x y : X, d x y = d y x) : IsHDistance d := by
  refine ⟨hN.isDistance, fun x y hxy ↦ ?_⟩
  have hpos : 0 < d x y := by
    refine lt_of_le_of_ne (hN.isDistance.nonneg x y) (Ne.symm fun h0 ↦ hxy ?_)
    exact hN.isDistance.eq_of_eq_zero h0 ((hsymm y x).trans h0)
  obtain ⟨δ, hδ, htri⟩ := hN.exists_delta x (half_pos hpos)
  refine ⟨δ, hδ, fun z ↦ ?_⟩
  by_contra! hlt
  have hxz : d x z ≤ δ := by linarith [hN.isDistance.nonneg y z]
  have hzy : d z y ≤ δ := by rw [hsymm]; linarith [hN.isDistance.nonneg x z]
  linarith [htri z y hxz hzy]

/-- In an $H$-distance space, every convergent sequence has a unique limit point. -/
theorem IsHDistance.eq_of_convergesTo {d : X → X → ℝ} (hd : IsHDistance d) {u : ℕ → X}
    {x y : X} (hx : ConvergesTo d u x) (hy : ConvergesTo d u y) : x = y := by
  by_contra hxy
  obtain ⟨δ, hδ, hsum⟩ := hd.2 hxy
  rw [convergesTo_iff_eps hd.isDistance] at hx hy
  obtain ⟨N₁, hN₁⟩ := hx (δ / 2) (half_pos hδ)
  obtain ⟨N₂, hN₂⟩ := hy (δ / 2) (half_pos hδ)
  let N := max N₁ N₂
  have h1 := hN₁ N (le_max_left N₁ N₂)
  have h2 := hN₂ N (le_max_right N₁ N₂)
  linarith [hsum (u N)]

/-- Nedev's theorem (Nedev [SN], Theorem 3): a distance space $(X, d)$ is an $H$-distance space if
and only if every convergent sequence has a unique limit point. -/
theorem isHDistance_iff_unique_limit {d : X → X → ℝ} (hd : IsDistance d) :
    IsHDistance d ↔ ∀ (u : ℕ → X) (x y : X), ConvergesTo d u x → ConvergesTo d u y → x = y := by
  refine ⟨fun hH u x y hx hy ↦ hH.eq_of_convergesTo hx hy, fun huniq ↦ ⟨hd, fun x y hxy ↦ ?_⟩⟩
  by_contra! hnot
  have hex : ∀ n : ℕ, ∃ z : X, d x z + d y z < 1 / ((n : ℝ) + 1) :=
    fun n ↦ hnot (1 / ((n : ℝ) + 1)) (by positivity)
  choose u hu using hex
  have hx : ConvergesTo d u x := by
    rw [convergesTo_iff_eps hd]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    have h1 := (one_div_le_one_div_of_le (by positivity) hle).trans hN.le
    linarith [hu n, hd.nonneg y (u n)]
  have hy : ConvergesTo d u y := by
    rw [convergesTo_iff_eps hd]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    have h1 := (one_div_le_one_div_of_le (by positivity) hle).trans hN.le
    linarith [hu n, hd.nonneg x (u n)]
  exact hxy (huniq u x y hx hy)

/-- In an $N$-distance space, every forward open ball $B(x, d, r)$ ($r > 0$) is a
$\mathcal{T}(d)$-neighborhood of $x$. -/
theorem IsNDistance.forwardOpenBall_mem_nhds {d : X → X → ℝ} (hN : IsNDistance d) (x : X)
    {r : ℝ} (hr : 0 < r) :
    QuasiUniformity.forwardOpenBall d x r ∈ @nhds X (Metric.weakMetricTopology d) x := by
  let _ : TopologicalSpace X := Metric.weakMetricTopology d
  obtain ⟨δ, hδ, htri⟩ := hN.exists_delta x (half_pos hr)
  let U : Set X := {y : X | ∃ s > 0, QuasiUniformity.forwardOpenBall d y s ⊆
    QuasiUniformity.forwardOpenBall d x r}
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_weakMetricTopology_iff]
    intro y ⟨s, hs, hsub⟩
    obtain ⟨δy, hδy, htri_y⟩ := hN.exists_delta y (half_pos hs)
    refine ⟨δy, hδy, fun z hz ↦ ⟨δy, hδy, fun w hw ↦ hsub ?_⟩⟩
    rw [QuasiUniformity.mem_forwardOpenBall] at hz hw ⊢
    exact (htri_y z w hz.le hw.le).trans_lt (half_lt_self hs)
  have hxU : x ∈ U := ⟨δ, hδ, fun y hy ↦ by
    rw [QuasiUniformity.mem_forwardOpenBall] at hy ⊢
    have hxx : d x x ≤ δ := by simpa [hN.isDistance.self x] using hδ.le
    exact (htri x y hxx hy.le).trans_lt (half_lt_self hr)⟩
  exact Filter.mem_of_superset (hU_open.mem_nhds hxU) fun y ⟨s, hs, hsub⟩ ↦
    hsub (by simpa [QuasiUniformity.mem_forwardOpenBall, hN.isDistance.self y] using hs)

/-- Every $N$-distance space $(X, \mathcal{T}(d))$ is first-countable (Nedev [SN], Theorem 4). -/
theorem IsNDistance.firstCountableTopology {d : X → X → ℝ} (hN : IsNDistance d) :
    @FirstCountableTopology X (Metric.weakMetricTopology d) := by
  let _ : TopologicalSpace X := Metric.weakMetricTopology d
  refine FirstCountableTopology.mk fun x ↦ ?_
  have hb : (nhds x).HasCountableBasis (fun _ : ℕ ↦ True)
      (fun n : ℕ ↦ QuasiUniformity.forwardOpenBall d x (1 / ((n : ℝ) + 1))) := by
    refine ⟨⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨n, _, hsub⟩ ↦
      Filter.mem_of_superset (hN.forwardOpenBall_mem_nhds x (by positivity)) hsub⟩⟩,
      Set.to_countable _⟩
    obtain ⟨V, hV_sub, hV_open, hxV⟩ := mem_nhds_iff.mp hU
    obtain ⟨r, hr, hball⟩ := (Metric.isOpen_weakMetricTopology_iff).mp hV_open x hxV
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    refine ⟨n, trivial, fun y hy ↦ hV_sub (hball ?_)⟩
    rw [QuasiUniformity.mem_forwardOpenBall] at hy ⊢
    exact hy.trans hn
  exact hb.isCountablyGenerated

/-- In an $N$-distance space, convergence in $\mathcal{T}(d)$ coincides with `ConvergesTo d`. -/
theorem IsNDistance.tendsto_weakMetricTopology_iff {d : X → X → ℝ} (hN : IsNDistance d)
    {u : ℕ → X} {x : X} :
    Filter.Tendsto u Filter.atTop (@nhds X (Metric.weakMetricTopology d) x) ↔
      ConvergesTo d u x := by
  let _ : TopologicalSpace X := Metric.weakMetricTopology d
  refine ⟨fun hu ↦ ?_, ConvergesTo.tendsto_weakMetricTopology⟩
  rw [convergesTo_iff_eps hN.isDistance]
  intro ε hε
  have hev := hu.eventually (hN.forwardOpenBall_mem_nhds x hε)
  rw [Filter.eventually_atTop] at hev
  exact hev

/-- A space $(X, \mathcal{T}(d))$ equipped with both an $N$-distance and an $H$-distance is
Hausdorff (`T2Space`). -/
theorem IsNDistance.t2Space_of_isHDistance {d : X → X → ℝ} (hN : IsNDistance d)
    (hH : IsHDistance d) :
    @T2Space X (Metric.weakMetricTopology d) := by
  let _ : TopologicalSpace X := Metric.weakMetricTopology d
  refine t2Space_iff_disjoint_nhds.mpr fun {x y} hxy ↦ ?_
  obtain ⟨δ, hδ, hdisj⟩ := (isHDistance_iff_disjoint_balls.mp hH).2 hxy
  exact Filter.disjoint_of_disjoint_of_mem hdisj
    (hN.forwardOpenBall_mem_nhds x hδ) (hN.forwardOpenBall_mem_nhds y hδ)

/-- If $d$ is simultaneously an $N$-distance and an $H$-distance, then $d(x, y) = 0 \iff x = y$. -/
theorem IsNDistance.eq_zero_iff_of_isHDistance {d : X → X → ℝ} (hN : IsNDistance d)
    (hH : IsHDistance d) {x y : X} : d x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ hN.isDistance.self x⟩
  have hconv_x : ConvergesTo d (fun _ ↦ y) x := by
    simp [convergesTo_iff, h0]
  have hconv_y : ConvergesTo d (fun _ ↦ y) y := convergesTo_const hN.isDistance y
  exact hH.eq_of_convergesTo hconv_x hconv_y

end DistanceClasses

/-! ### Lipschitz, Contractive, and Nonexpansive Mappings -/

section Mappings

variable {X : Type*}

/-- A self-map $\varphi : X \to X$ is *$\lambda$-Lipschitzian* ($\lambda \ge 0$) with respect to
$d$ if $d(\varphi(x), \varphi(y)) \le \lambda \cdot d(x, y)$ for all $x, y \in X$ (Equation `(2)`,
`main.tex`, Section 2, line 284). -/
@[expose]
def IsLipschitzWith (d : X → X → ℝ) (lam : ℝ) (φ : X → X) : Prop :=
  0 ≤ lam ∧ ∀ x y : X, d (φ x) (φ y) ≤ lam * d x y

/-- Definitional unfolding of `IsLipschitzWith`. -/
lemma isLipschitzWith_def (d : X → X → ℝ) (lam : ℝ) (φ : X → X) :
    IsLipschitzWith d lam φ = (0 ≤ lam ∧ ∀ x y : X, d (φ x) (φ y) ≤ lam * d x y) := rfl

/-- Characterization of `IsLipschitzWith`. -/
@[simp, grind =]
lemma isLipschitzWith_iff {d : X → X → ℝ} {lam : ℝ} {φ : X → X} :
    IsLipschitzWith d lam φ ↔ 0 ≤ lam ∧ ∀ x y : X, d (φ x) (φ y) ≤ lam * d x y := Iff.rfl

/-- A self-map $\varphi : X \to X$ is a *$\lambda$-contraction* if it is $\lambda$-Lipschitzian
with $0 \le \lambda < 1$. -/
@[expose]
def IsContractionWith (d : X → X → ℝ) (lam : ℝ) (φ : X → X) : Prop :=
  0 ≤ lam ∧ lam < 1 ∧ ∀ x y : X, d (φ x) (φ y) ≤ lam * d x y

/-- Definitional unfolding of `IsContractionWith`. -/
lemma isContractionWith_def (d : X → X → ℝ) (lam : ℝ) (φ : X → X) :
    IsContractionWith d lam φ =
      (0 ≤ lam ∧ lam < 1 ∧ ∀ x y : X, d (φ x) (φ y) ≤ lam * d x y) := rfl

/-- Characterization of `IsContractionWith`. -/
@[simp, grind =]
lemma isContractionWith_iff {d : X → X → ℝ} {lam : ℝ} {φ : X → X} :
    IsContractionWith d lam φ ↔
      0 ≤ lam ∧ lam < 1 ∧ ∀ x y : X, d (φ x) (φ y) ≤ lam * d x y := Iff.rfl

lemma IsContractionWith.isLipschitzWith {d : X → X → ℝ} {lam : ℝ} {φ : X → X}
    (hφ : IsContractionWith d lam φ) : IsLipschitzWith d lam φ :=
  ⟨hφ.1, hφ.2.2⟩

lemma IsContractionWith.isQuasiContractionWith {d : X → X → ℝ} {lam : ℝ} {φ : X → X}
    (hφ : IsContractionWith d lam φ) : Metric.IsQuasiContractionWith d lam φ :=
  hφ.2.2

/-- A self-map $\varphi : X \to X$ is *nonexpansive* if it is $1$-Lipschitzian. -/
@[expose]
def IsNonexpansive (d : X → X → ℝ) (φ : X → X) : Prop :=
  IsLipschitzWith d 1 φ

/-- Definitional unfolding of `IsNonexpansive`. -/
lemma isNonexpansive_def (d : X → X → ℝ) (φ : X → X) :
    IsNonexpansive d φ = IsLipschitzWith d 1 φ := rfl

/-- Characterization of `IsNonexpansive`. -/
@[simp, grind =]
lemma isNonexpansive_iff {d : X → X → ℝ} {φ : X → X} :
    IsNonexpansive d φ ↔ ∀ x y : X, d (φ x) (φ y) ≤ d x y := by
  simp [IsNonexpansive, isLipschitzWith_iff]

/-- Every $\lambda$-Lipschitzian self-map on a distance space $(X, d)$ is continuous with respect
to $\mathcal{T}(d)$. -/
theorem IsLipschitzWith.continuous_weakMetricTopology {d : X → X → ℝ} (hd : IsDistance d)
    {lam : ℝ} {φ : X → X} (hφ : IsLipschitzWith d lam φ) :
    @Continuous X X (Metric.weakMetricTopology d) (Metric.weakMetricTopology d) φ := by
  let _ : TopologicalSpace X := Metric.weakMetricTopology d
  rw [continuous_def]
  intro U hU
  rw [Metric.isOpen_weakMetricTopology_iff] at hU ⊢
  intro x hx
  obtain ⟨r, hr, hball⟩ := hU (φ x) hx
  have hpos : 0 < 1 + lam := by linarith [hφ.1]
  refine ⟨r / (1 + lam), div_pos hr hpos, fun y hy ↦ hball ?_⟩
  rw [QuasiUniformity.mem_forwardOpenBall] at hy ⊢
  have h1 : lam * d x y ≤ (1 + lam) * d x y :=
    mul_le_mul_of_nonneg_right (by linarith) (hd.nonneg x y)
  have h2 : (1 + lam) * d x y < r := (lt_div_iff₀' hpos).mp hy
  exact (hφ.2 x y).trans_lt (h1.trans_lt h2)

end Mappings

/-! ### Local $b$-Metric Condition and Dislocated Completeness -/

section LocalBMetricAndDislocated

variable {X : Type*}

/-- The local quasi-triangle condition of Theorem 2.6: there exist $\delta > 0$
and $a \ge 1$ such that $d(x, y) \le \delta$ and $d(y, z) \le \delta$ imply
$d(x, z) \le a [d(x, y) + d(y, z)]$. -/
@[expose]
def IsLocalBMetric (d : X → X → ℝ) (δ a : ℝ) : Prop :=
  IsDistance d ∧ 0 < δ ∧ 1 ≤ a ∧
    ∀ x y z : X, d x y ≤ δ → d y z ≤ δ → d x z ≤ a * (d x y + d y z)

/-- Definitional unfolding of `IsLocalBMetric`. -/
lemma isLocalBMetric_def (d : X → X → ℝ) (δ a : ℝ) :
    IsLocalBMetric d δ a =
      (IsDistance d ∧ 0 < δ ∧ 1 ≤ a ∧
        ∀ x y z : X, d x y ≤ δ → d y z ≤ δ → d x z ≤ a * (d x y + d y z)) := rfl

/-- Characterization of `IsLocalBMetric`. -/
@[simp, grind =]
lemma isLocalBMetric_iff {d : X → X → ℝ} {δ a : ℝ} :
    IsLocalBMetric d δ a ↔
      IsDistance d ∧ 0 < δ ∧ 1 ≤ a ∧
        ∀ x y z : X, d x y ≤ δ → d y z ≤ δ → d x z ≤ a * (d x y + d y z) := Iff.rfl

/-- Any distance satisfying `IsLocalBMetric d δ a` is an $N$-distance. -/
theorem IsLocalBMetric.isNDistance {d : X → X → ℝ} {δ a : ℝ} (hb : IsLocalBMetric d δ a) :
    IsNDistance d := by
  refine ⟨hb.1, fun x ε hε ↦ ?_⟩
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one hb.2.2.1
  let δ' := min δ (ε / (2 * a))
  have hδ' : 0 < δ' := lt_min hb.2.1 (div_pos hε (by linarith))
  refine ⟨δ', hδ', fun y z hxy hyz ↦ ?_⟩
  have h1 : d x y ≤ δ := hxy.trans (min_le_left _ _)
  have h2 : d y z ≤ δ := hyz.trans (min_le_left _ _)
  have h3 : d x y ≤ ε / (2 * a) := hxy.trans (min_le_right _ _)
  have h4 : d y z ≤ ε / (2 * a) := hyz.trans (min_le_right _ _)
  have hsum : d x y + d y z ≤ ε / a := by
    have : ε / (2 * a) + ε / (2 * a) = ε / a := by field_simp; ring
    linarith
  calc d x z ≤ a * (d x y + d y z) := hb.2.2.2 x y z h1 h2
    _ ≤ a * (ε / a) := mul_le_mul_of_nonneg_left hsum ha.le
    _ = ε := mul_div_cancel₀ ε ha.ne'

/-- A sequence $u : \mathbb{N} \to X$ is *dislocated convergent* ($s$-convergent) to $x \in X$ if
$\lim_{n \to \infty} (d(u_n, x) + d(x, u_n)) = 0$. -/
@[expose]
def DislocatedConvergesTo (d : X → X → ℝ) (u : ℕ → X) (x : X) : Prop :=
  Filter.Tendsto (fun n ↦ Metric.sumSymmetrizeDist d (u n) x) Filter.atTop (nhds 0)

/-- Definitional unfolding of `DislocatedConvergesTo`. -/
lemma dislocatedConvergesTo_def (d : X → X → ℝ) (u : ℕ → X) (x : X) :
    DislocatedConvergesTo d u x =
      Filter.Tendsto (fun n ↦ Metric.sumSymmetrizeDist d (u n) x) Filter.atTop (nhds 0) := rfl

/-- Characterization of `DislocatedConvergesTo`. -/
@[simp, grind =]
lemma dislocatedConvergesTo_iff {d : X → X → ℝ} {u : ℕ → X} {x : X} :
    DislocatedConvergesTo d u x ↔
      Filter.Tendsto (fun n ↦ Metric.sumSymmetrizeDist d (u n) x) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- A distance space $(X, d)$ is *dislocated complete* if every Cauchy sequence in $(X, d)$ is
dislocated convergent to some point in $X$. -/
@[expose]
def IsDislocatedComplete (d : X → X → ℝ) : Prop :=
  ∀ u : ℕ → X, IsCauchySeq d u → ∃ x : X, DislocatedConvergesTo d u x

/-- Definitional unfolding of `IsDislocatedComplete`. -/
lemma isDislocatedComplete_def (d : X → X → ℝ) :
    IsDislocatedComplete d =
      (∀ u : ℕ → X, IsCauchySeq d u → ∃ x : X, DislocatedConvergesTo d u x) := rfl

/-- Characterization of `IsDislocatedComplete`. -/
@[simp, grind =]
lemma isDislocatedComplete_iff {d : X → X → ℝ} :
    IsDislocatedComplete d ↔
      ∀ u : ℕ → X, IsCauchySeq d u → ∃ x : X, DislocatedConvergesTo d u x := Iff.rfl

end LocalBMetricAndDislocated

end Papers.arxiv_1701_00519
