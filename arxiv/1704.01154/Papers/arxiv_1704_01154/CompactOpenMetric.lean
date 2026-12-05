module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Lamport, Richard Palais, "On the
   Glitch Phenomenon", arXiv:1704.01154 (v1), https://arxiv.org/abs/1704.01154v1. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Compact-Open Metric and Sequence Convergence on `C(ℝ, S)`

This module formalizes the metric-space and compact-open convergence framework on spaces of
continuous functions `C(ℝ, S)` from `arXiv:1704.01154v1` (lines 325–377):

- For a pseudo-metric space `(S, d)` and `r ≥ 0`, the interval supremum distance
  `intervalSupDist r f g = sup_{t ∈ [-r, r]} dist (f t) (g t)`.
- Characterization of sequential convergence in the compact-open topology on `C(ℝ, S)` by
  uniform convergence `intervalSupDist r (f n) f → 0` for every `r > 0`.
- The explicit Fréchet metric
  `frechetDist f g = ∑' n : ℕ, (1 / 2) ^ (n + 1) * (d^{n+1}(f, g) / (1 + d^{n+1}(f, g)))`,
  inducing the compact-open topology on `C(ℝ, S)`.
- The two illustrative sequence examples in `C(ℝ, ℝ)`:
  1. The tent sequence converging pointwise to `0` without converging in the compact-open
     topology (`intervalSupDist 1 (tentSeq n) 0 = 1` for all `n ≥ 1`).
  2. The shifted exponential sequence `t ↦ exp (t - n)` converging to `0` in the compact-open
     topology despite growing without bound as `t → +∞`.

## Main declarations

- `Papers.arxiv_1704_01154.intervalSupDist`: supremum distance on `[-r, r]`.
- `Papers.arxiv_1704_01154.tendsto_compactOpen_iff_forall_intervalSupDist`: sequential
  compact-open convergence iff `intervalSupDist r (f n) f → 0` for all `r > 0`.
- `Papers.arxiv_1704_01154.frechetDist`: explicit Fréchet metric on `C(ℝ, S)`.
- `Papers.arxiv_1704_01154.frechetMetricSpace`: `MetricSpace C(ℝ, S)` compatible with the
  compact-open topology.
- `Papers.arxiv_1704_01154.tendsto_frechetDist_zero_iff`: `frechetDist (f n) f → 0` iff
  `f n → f` in the compact-open topology.
- `Papers.arxiv_1704_01154.tentSeq`, `Papers.arxiv_1704_01154.expShiftSeq`: the two
  sequence examples from `arXiv:1704.01154v1`.

## Source correspondence

- `main.tex` (`arXiv:1704.01154v1`), lines 325–377.

## Formalization Notes

- Typographical notes (lines 325–377): line 373 writes `$f_n(t)=e^{x-n}$` with `$x$` for `$t$`
  (formalized as `t ↦ Real.exp (t - n)`). No substantive mathematical discrepancy.
-/

@[expose] public section

namespace Papers.arxiv_1704_01154

open Filter Set Topology

section IntervalSupDist

variable {S : Type*} [PseudoMetricSpace S]

/-- For `r ≥ 0` and continuous maps `f, g : C(ℝ, S)`, `intervalSupDist r f g` is the maximum
distance between `f t` and `g t` over `t ∈ [-r, r]`, and `0` when `r < 0`. -/
noncomputable def intervalSupDist (r : ℝ) (f g : C(ℝ, S)) : ℝ :=
  if 0 ≤ r then sSup ((fun t : ℝ ↦ dist (f t) (g t)) '' Icc (-r) r) else 0

lemma intervalSupDist_def (r : ℝ) (f g : C(ℝ, S)) :
    intervalSupDist r f g =
      if 0 ≤ r then sSup ((fun t : ℝ ↦ dist (f t) (g t)) '' Icc (-r) r) else 0 :=
  rfl

lemma intervalSupDist_of_nonneg {r : ℝ} (hr : 0 ≤ r) (f g : C(ℝ, S)) :
    intervalSupDist r f g = sSup ((fun t : ℝ ↦ dist (f t) (g t)) '' Icc (-r) r) := by
  simp [intervalSupDist_def, hr]

private lemma image_dist_nonempty {r : ℝ} (hr : 0 ≤ r) (f g : C(ℝ, S)) :
    ((fun t : ℝ ↦ dist (f t) (g t)) '' Icc (-r) r).Nonempty :=
  ⟨dist (f 0) (g 0), 0, ⟨by linarith, hr⟩, rfl⟩

private lemma image_dist_bddAbove (r : ℝ) (f g : C(ℝ, S)) :
    BddAbove ((fun t : ℝ ↦ dist (f t) (g t)) '' Icc (-r) r) :=
  (isCompact_Icc.image (f.continuous.dist g.continuous)).bddAbove

/-- Distance at any point `t ∈ [-r, r]` is bounded by `intervalSupDist r f g`. -/
theorem dist_le_intervalSupDist {r t : ℝ} (ht : t ∈ Icc (-r) r) (f g : C(ℝ, S)) :
    dist (f t) (g t) ≤ intervalSupDist r f g := by
  have hr : 0 ≤ r := by linarith [ht.1, ht.2]
  rw [intervalSupDist_of_nonneg hr]
  exact le_csSup (image_dist_bddAbove r f g) ⟨t, ht, rfl⟩

/-- `intervalSupDist r f g` is always non-negative. -/
theorem intervalSupDist_nonneg (r : ℝ) (f g : C(ℝ, S)) :
    0 ≤ intervalSupDist r f g := by
  by_cases hr : 0 ≤ r
  · exact le_trans dist_nonneg (dist_le_intervalSupDist ⟨by linarith, hr⟩ f g)
  · simp [intervalSupDist_def, hr]

/-- `intervalSupDist r f f = 0`. -/
@[simp]
theorem intervalSupDist_self (r : ℝ) (f : C(ℝ, S)) :
    intervalSupDist r f f = 0 := by
  by_cases hr : 0 ≤ r
  · rw [intervalSupDist_of_nonneg hr]
    apply le_antisymm
    · refine csSup_le (image_dist_nonempty hr f f) ?_
      rintro _ ⟨t, _, rfl⟩
      simp
    · exact le_csSup_of_le (image_dist_bddAbove r f f) ⟨0, ⟨by linarith, hr⟩, rfl⟩ (by simp)
  · simp [intervalSupDist_def, hr]

/-- Symmetry of `intervalSupDist`. -/
theorem intervalSupDist_comm (r : ℝ) (f g : C(ℝ, S)) :
    intervalSupDist r f g = intervalSupDist r g f := by
  by_cases hr : 0 ≤ r
  · simp only [intervalSupDist_of_nonneg hr, dist_comm]
  · simp [intervalSupDist_def, hr]

/-- Upper-bound characterization of `intervalSupDist r f g` for `r ≥ 0` and any `C : ℝ`. -/
theorem intervalSupDist_le_iff {r C : ℝ} (hr : 0 ≤ r) (f g : C(ℝ, S)) :
    intervalSupDist r f g ≤ C ↔ ∀ t ∈ Icc (-r) r, dist (f t) (g t) ≤ C := by
  refine ⟨fun h t ht ↦ le_trans (dist_le_intervalSupDist ht f g) h, fun h ↦ ?_⟩
  rw [intervalSupDist_of_nonneg hr]
  refine csSup_le (image_dist_nonempty hr f g) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

/-- Triangle inequality for `intervalSupDist`. -/
theorem intervalSupDist_triangle (r : ℝ) (f g h : C(ℝ, S)) :
    intervalSupDist r f h ≤ intervalSupDist r f g + intervalSupDist r g h := by
  by_cases hr : 0 ≤ r
  · rw [intervalSupDist_le_iff hr]
    intro t ht
    exact le_trans (dist_triangle (f t) (g t) (h t))
      (add_le_add (dist_le_intervalSupDist ht f g) (dist_le_intervalSupDist ht g h))
  · simp [intervalSupDist_def, hr]

/-- Monotonicity of `intervalSupDist` in the interval radius `r`. -/
theorem intervalSupDist_mono {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) (f g : C(ℝ, S)) :
    intervalSupDist r₁ f g ≤ intervalSupDist r₂ f g := by
  rw [intervalSupDist_le_iff hr₁]
  intro t ht
  exact dist_le_intervalSupDist ⟨by linarith [ht.1], le_trans ht.2 h⟩ f g

/-- On `[-r, r]` with `r ≥ 0`, `intervalSupDist r f g` attains the supremum at some point. -/
theorem exists_mem_Icc_dist_eq_intervalSupDist {r : ℝ} (hr : 0 ≤ r) (f g : C(ℝ, S)) :
    ∃ t ∈ Icc (-r) r, dist (f t) (g t) = intervalSupDist r f g := by
  rw [intervalSupDist_of_nonneg hr]
  have hne : (Icc (-r) r).Nonempty := ⟨0, ⟨by linarith, hr⟩⟩
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (f.continuous.dist g.continuous).continuousOn
  refine ⟨y, hy, le_antisymm (le_csSup (image_dist_bddAbove r f g) ⟨y, hy, rfl⟩) ?_⟩
  refine csSup_le (image_dist_nonempty hr f g) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hmax ht

end IntervalSupDist

section CompactOpenConvergence

variable {S : Type*} [MetricSpace S]

/-- Sequential convergence in the compact-open topology on `C(ℝ, S)` holds if and only if
`intervalSupDist r (f n) f → 0` for every `r > 0`. -/
theorem tendsto_compactOpen_iff_forall_intervalSupDist {f : ℕ → C(ℝ, S)} {g : C(ℝ, S)} :
    Tendsto f atTop (𝓝 g) ↔
      ∀ r : ℝ, 0 < r → Tendsto (fun n ↦ intervalSupDist r (f n) g) atTop (𝓝 0) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  constructor
  · intro h r hr
    obtain ⟨R, hR⟩ := (isCompact_Icc (a := -r) (b := r)).isBounded.subset_closedBall (0 : ℝ)
    set r' : ℝ := max 1 R
    have hr' : 0 < r' := lt_of_lt_of_le zero_lt_one (le_max_left 1 R)
    have hK_sub : Icc (-r) r ⊆ Icc (-r') r' := by
      intro t ht
      have hdist : |t| ≤ R := by simpa [Real.dist_eq] using hR ht
      rw [abs_le] at hdist
      exact ⟨by linarith [le_max_right (1 : ℝ) R], le_trans hdist.2 (le_max_right 1 R)⟩
    have hunif := Metric.tendstoUniformlyOn_iff.mp (h (Icc (-r') r') isCompact_Icc)
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hunif ε hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalSupDist_nonneg r (f n) g)]
    obtain ⟨t, ht, hEq⟩ := exists_mem_Icc_dist_eq_intervalSupDist hr.le (f n) g
    rw [← hEq, dist_comm]
    exact hn t (hK_sub ht)
  · intro h K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    set r : ℝ := max 1 R
    have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left 1 R)
    have hK_sub : K ⊆ Icc (-r) r := by
      intro t ht
      have hdist : |t| ≤ R := by simpa [Real.dist_eq] using hR ht
      rw [abs_le] at hdist
      exact ⟨by linarith [le_max_right (1 : ℝ) R], le_trans hdist.2 (le_max_right 1 R)⟩
    have hlim := Metric.tendsto_nhds.mp (h r hr) ε hε
    filter_upwards [hlim] with n hn t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalSupDist_nonneg r (f n) g)] at hn
    rw [dist_comm]
    exact lt_of_le_of_lt (dist_le_intervalSupDist (hK_sub ht) (f n) g) hn

/-- A function `φ : X → C(ℝ, S)` is continuous in the compact-open topology iff for every `r > 0`
and `x₀ : X`, `intervalSupDist r (φ x) (φ x₀) → 0` as `x → x₀`. -/
theorem continuous_compactOpen_iff_intervalSupDist {X : Type*} [TopologicalSpace X]
    {φ : X → C(ℝ, S)} :
    Continuous φ ↔ ∀ x₀ : X, ∀ r : ℝ, 0 < r →
      Tendsto (fun x ↦ intervalSupDist r (φ x) (φ x₀)) (𝓝 x₀) (𝓝 0) := by
  rw [continuous_iff_continuousAt]
  refine ⟨fun h x₀ r hr ↦ ?_, fun h x₀ ↦ ?_⟩
  · have hlim := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp (h x₀)
      (Icc (-r) r) isCompact_Icc
    rw [Metric.tendstoUniformlyOn_iff] at hlim
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hlim ε hε] with x hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalSupDist_nonneg r (φ x) (φ x₀))]
    obtain ⟨t, ht, hEq⟩ := exists_mem_Icc_dist_eq_intervalSupDist hr.le (φ x) (φ x₀)
    rw [← hEq, dist_comm]
    exact hx t ht
  · rw [ContinuousAt, ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    set r : ℝ := max 1 R
    have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left 1 R)
    have hK_sub : K ⊆ Icc (-r) r := by
      intro t ht
      have hdist : |t| ≤ R := by simpa [Real.dist_eq] using hR ht
      rw [abs_le] at hdist
      exact ⟨by linarith [le_max_right (1 : ℝ) R], le_trans hdist.2 (le_max_right 1 R)⟩
    have hlim := Metric.tendsto_nhds.mp (h x₀ r hr) ε hε
    filter_upwards [hlim] with x hx t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalSupDist_nonneg r (φ x) (φ x₀))] at hx
    rw [dist_comm]
    exact lt_of_le_of_lt (dist_le_intervalSupDist (hK_sub ht) (φ x) (φ x₀)) hx

end CompactOpenConvergence

section FrechetMetric

variable {S : Type*} [MetricSpace S]

private noncomputable def boundedTerm (n : ℕ) (f g : C(ℝ, S)) : ℝ :=
  (1 / 2 : ℝ) ^ (n + 1) * (intervalSupDist (n + 1) f g / (1 + intervalSupDist (n + 1) f g))

private lemma boundedTerm_nonneg (n : ℕ) (f g : C(ℝ, S)) : 0 ≤ boundedTerm n f g := by
  unfold boundedTerm
  have hd := intervalSupDist_nonneg (n + 1) f g
  exact mul_nonneg (by positivity) (div_nonneg hd (by linarith))

private lemma boundedTerm_le_pow (n : ℕ) (f g : C(ℝ, S)) :
    boundedTerm n f g ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  unfold boundedTerm
  have hd := intervalSupDist_nonneg (n + 1) f g
  have hfrac : intervalSupDist (n + 1) f g / (1 + intervalSupDist (n + 1) f g) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  exact mul_le_of_le_one_right (by positivity) hfrac

private lemma summable_boundedTerm (f g : C(ℝ, S)) : Summable (fun n ↦ boundedTerm n f g) := by
  refine Summable.of_nonneg_of_le (fun n ↦ boundedTerm_nonneg n f g)
    (fun n ↦ boundedTerm_le_pow n f g) ?_
  exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
    (add_left_injective 1)

private lemma div_one_add_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (1 + a) ≤ b / (1 + b) := by
  have hb : 0 ≤ b := le_trans ha hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma div_one_add_triangle {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (habc : a ≤ b + c) :
    a / (1 + a) ≤ b / (1 + b) + c / (1 + c) := by
  calc
    a / (1 + a) ≤ (b + c) / (1 + (b + c)) := div_one_add_mono ha habc
    _ = b / (1 + b + c) + c / (1 + b + c) := by ring
    _ ≤ b / (1 + b) + c / (1 + c) := by
      refine add_le_add ?_ ?_
      · exact div_le_div_of_nonneg_left hb (by linarith) (by linarith)
      · exact div_le_div_of_nonneg_left hc (by linarith) (by linarith)

/-- The explicit Fréchet-type metric `d^*(f, g) = ∑_{r=1}^∞ 2^{-r} d^r(f, g) / (1 + d^r(f, g))`
on `C(ℝ, S)` from `arXiv:1704.01154v1` (lines 364–366). -/
noncomputable def frechetDist (f g : C(ℝ, S)) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) *
    (intervalSupDist (n + 1) f g / (1 + intervalSupDist (n + 1) f g))

private lemma frechetDist_eq_tsum (f g : C(ℝ, S)) :
    frechetDist f g = ∑' n : ℕ, boundedTerm n f g :=
  rfl

/-- `frechetDist f g` is non-negative. -/
theorem frechetDist_nonneg (f g : C(ℝ, S)) : 0 ≤ frechetDist f g :=
  tsum_nonneg fun n ↦ boundedTerm_nonneg n f g

/-- `frechetDist f f = 0`. -/
@[simp]
theorem frechetDist_self (f : C(ℝ, S)) : frechetDist f f = 0 := by
  simp [frechetDist_eq_tsum, boundedTerm]

/-- Symmetry of `frechetDist`. -/
theorem frechetDist_comm (f g : C(ℝ, S)) : frechetDist f g = frechetDist g f := by
  simp [frechetDist_eq_tsum, boundedTerm, intervalSupDist_comm]

/-- Triangle inequality for `frechetDist`. -/
theorem frechetDist_triangle (f g h : C(ℝ, S)) :
    frechetDist f h ≤ frechetDist f g + frechetDist g h := by
  rw [frechetDist_eq_tsum, frechetDist_eq_tsum, frechetDist_eq_tsum,
    ← (summable_boundedTerm f g).tsum_add (summable_boundedTerm g h)]
  refine (summable_boundedTerm f h).tsum_le_tsum (fun n ↦ ?_)
    ((summable_boundedTerm f g).add (summable_boundedTerm g h))
  unfold boundedTerm
  have h1 := intervalSupDist_nonneg (n + 1) f h
  have h2 := intervalSupDist_nonneg (n + 1) f g
  have h3 := intervalSupDist_nonneg (n + 1) g h
  have htri := intervalSupDist_triangle (n + 1) f g h
  calc
    (1 / 2 : ℝ) ^ (n + 1) * (intervalSupDist (n + 1) f h / (1 + intervalSupDist (n + 1) f h))
      ≤ (1 / 2 : ℝ) ^ (n + 1) *
          (intervalSupDist (n + 1) f g / (1 + intervalSupDist (n + 1) f g) +
           intervalSupDist (n + 1) g h / (1 + intervalSupDist (n + 1) g h)) :=
        mul_le_mul_of_nonneg_left (div_one_add_triangle h1 h2 h3 htri) (by positivity)
    _ = (1 / 2 : ℝ) ^ (n + 1) *
          (intervalSupDist (n + 1) f g / (1 + intervalSupDist (n + 1) f g)) +
        (1 / 2 : ℝ) ^ (n + 1) *
          (intervalSupDist (n + 1) g h / (1 + intervalSupDist (n + 1) g h)) := by ring

/-- Lower bound on `frechetDist f g` by any single `(n + 1)`-th summand. -/
theorem boundedTerm_le_frechetDist (n : ℕ) (f g : C(ℝ, S)) :
    (1 / 2 : ℝ) ^ (n + 1) *
        (intervalSupDist (n + 1) f g / (1 + intervalSupDist (n + 1) f g)) ≤
      frechetDist f g :=
  (summable_boundedTerm f g).le_tsum n (fun k _ ↦ boundedTerm_nonneg k f g)

/-- Definiteness of `frechetDist`: `frechetDist f g = 0 ↔ f = g`. -/
@[simp]
theorem frechetDist_eq_zero_iff (f g : C(ℝ, S)) : frechetDist f g = 0 ↔ f = g := by
  refine ⟨fun h0 ↦ ?_, fun hEq ↦ hEq ▸ frechetDist_self f⟩
  ext t
  obtain ⟨n, hn⟩ := exists_nat_gt |t|
  have hterm : boundedTerm n f g = 0 :=
    le_antisymm (h0 ▸ boundedTerm_le_frechetDist n f g) (boundedTerm_nonneg n f g)
  unfold boundedTerm at hterm
  have hpow : (1 / 2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  have hfrac : intervalSupDist (n + 1) f g / (1 + intervalSupDist (n + 1) f g) = 0 :=
    (mul_eq_zero.mp hterm).resolve_left hpow
  have hd : intervalSupDist (n + 1) f g = 0 := by
    have hd_nonneg := intervalSupDist_nonneg (n + 1) f g
    rw [div_eq_zero_iff] at hfrac
    rcases hfrac with hzero | hdenom
    · exact hzero
    · linarith
  have ht_mem : t ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
    rw [abs_lt] at hn
    exact ⟨by linarith, by linarith⟩
  have hdist : dist (f t) (g t) ≤ 0 := hd ▸ dist_le_intervalSupDist ht_mem f g
  exact dist_le_zero.mp hdist

/-- `frechetDist (f n) f → 0` if and only if `f n → f` in the compact-open topology on
`C(ℝ, S)` (`arXiv:1704.01154v1`, lines 364–366). -/
theorem tendsto_frechetDist_zero_iff {f : ℕ → C(ℝ, S)} {g : C(ℝ, S)} :
    Tendsto (fun k ↦ frechetDist (f k) g) atTop (𝓝 0) ↔ Tendsto f atTop (𝓝 g) := by
  rw [tendsto_compactOpen_iff_forall_intervalSupDist]
  constructor
  · intro h r hr
    obtain ⟨N, hN⟩ := exists_nat_ge r
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ : ℝ := min (1 / 2) (ε / 2)
    have hδ : 0 < δ := lt_min (by norm_num) (half_pos hε)
    have hlim := Metric.tendsto_nhds.mp h ((1 / 2 : ℝ) ^ (N + 1) * δ) (by positivity)
    filter_upwards [hlim] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (frechetDist_nonneg (f k) g)] at hk
    have hterm := lt_of_le_of_lt (boundedTerm_le_frechetDist N (f k) g) hk
    have hfrac : intervalSupDist (N + 1) (f k) g / (1 + intervalSupDist (N + 1) (f k) g) < δ :=
      lt_of_mul_lt_mul_left hterm (by positivity)
    have hfrac_half :
        intervalSupDist (N + 1) (f k) g / (1 + intervalSupDist (N + 1) (f k) g) < 1 / 2 :=
      lt_of_lt_of_le hfrac (min_le_left _ _)
    have hfrac_eps :
        intervalSupDist (N + 1) (f k) g / (1 + intervalSupDist (N + 1) (f k) g) < ε / 2 :=
      lt_of_lt_of_le hfrac (min_le_right _ _)
    have hdN_nonneg := intervalSupDist_nonneg (N + 1) (f k) g
    have hdN_lt_one : intervalSupDist (N + 1) (f k) g < 1 := by
      rw [div_lt_iff₀ (by linarith)] at hfrac_half
      linarith
    have hdN_lt_eps : intervalSupDist (N + 1) (f k) g < ε := by
      rw [div_lt_iff₀ (by linarith)] at hfrac_eps
      nlinarith
    have hdr_le : intervalSupDist r (f k) g ≤ intervalSupDist (N + 1) (f k) g :=
      intervalSupDist_mono hr.le (by linarith) (f k) g
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalSupDist_nonneg r (f k) g)]
    exact lt_of_le_of_lt hdr_le hdN_lt_eps
  · intro h
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    have hfin : ∀ n ∈ Finset.range M, ∀ᶠ k in atTop,
        boundedTerm n (f k) g < (ε / 2) / (M + 1) := by
      intro n _
      have hn := Metric.tendsto_nhds.mp (h (n + 1) (by positivity)) ((ε / 2) / (M + 1))
        (by positivity)
      filter_upwards [hn] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalSupDist_nonneg (n + 1) (f k) g)] at hk
      unfold boundedTerm
      have hd_nonneg := intervalSupDist_nonneg (n + 1) (f k) g
      have hfrac_le :
          intervalSupDist (n + 1) (f k) g / (1 + intervalSupDist (n + 1) (f k) g) ≤
            intervalSupDist (n + 1) (f k) g :=
        div_le_self hd_nonneg (by linarith)
      calc
        (1 / 2 : ℝ) ^ (n + 1) *
            (intervalSupDist (n + 1) (f k) g / (1 + intervalSupDist (n + 1) (f k) g))
          ≤ 1 * intervalSupDist (n + 1) (f k) g := by
            refine mul_le_mul (pow_le_one₀ (by positivity) (by norm_num)) hfrac_le
              (div_nonneg hd_nonneg (by linarith)) zero_le_one
        _ = intervalSupDist (n + 1) (f k) g := one_mul _
        _ < (ε / 2) / (M + 1) := hk
    rw [← Filter.eventually_all_finset (Finset.range M)] at hfin
    filter_upwards [hfin] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (frechetDist_nonneg (f k) g), frechetDist_eq_tsum,
      ← (summable_boundedTerm (f k) g).sum_add_tsum_nat_add M]
    have hhead : ∑ n ∈ Finset.range M, boundedTerm n (f k) g ≤ ε / 2 := by
      calc
        ∑ n ∈ Finset.range M, boundedTerm n (f k) g
          ≤ ∑ _n ∈ Finset.range M, ((ε / 2) / (M + 1)) :=
            Finset.sum_le_sum fun n hn ↦ (hk n hn).le
        _ = (M : ℝ) * ((ε / 2) / (M + 1)) := by simp
        _ ≤ ε / 2 := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
    have htail : ∑' n : ℕ, boundedTerm (n + M) (f k) g ≤ (1 / 2 : ℝ) ^ M := by
      have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + M + 1)) :=
        (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
          (fun _ _ h ↦ by omega)
      calc
        ∑' n : ℕ, boundedTerm (n + M) (f k) g
          ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + M + 1) :=
            ((summable_boundedTerm (f k) g).comp_injective (add_left_injective M)).tsum_le_tsum
              (fun n ↦ boundedTerm_le_pow (n + M) (f k) g) hgeom
        _ = (1 / 2 : ℝ) ^ (M + 1) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
            have hrew : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + M + 1)) =
                fun n : ℕ ↦ (1 / 2 : ℝ) ^ (M + 1) * (1 / 2 : ℝ) ^ n := by
              ext n
              rw [← pow_add]
              ring_nf
            rw [hrew, tsum_mul_left]
        _ = (1 / 2 : ℝ) ^ M := by
            rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
            ring
    linarith

/-- The `MetricSpace` structure on `C(ℝ, S)` induced by `frechetDist`, compatible with the
compact-open topology. -/
@[instance_reducible]
noncomputable def frechetMetricSpace : MetricSpace C(ℝ, S) :=
  MetricSpace.ofDistTopology frechetDist frechetDist_self frechetDist_comm frechetDist_triangle
    (fun s ↦ by
      rw [isOpen_iff_mem_nhds]
      refine ⟨fun hs f hf ↦ ?_, fun h f hf ↦ ?_⟩
      · by_contra! hno
        have hseq : ∀ n : ℕ, ∃ g : C(ℝ, S), frechetDist f g < 1 / (n + 1 : ℝ) ∧ g ∉ s :=
          fun n ↦ hno (1 / (n + 1 : ℝ)) (by positivity)
        choose g hg_dist hg_not using hseq
        have hlim : Tendsto (fun n ↦ frechetDist (g n) f) atTop (𝓝 0) := by
          refine squeeze_zero (fun n ↦ frechetDist_nonneg (g n) f) (fun n ↦ ?_)
            tendsto_one_div_add_atTop_nhds_zero_nat
          rw [frechetDist_comm]
          exact (hg_dist n).le
        have hconv := (tendsto_frechetDist_zero_iff.mp hlim).eventually (hs f hf)
        obtain ⟨n, hn⟩ := hconv.exists
        exact hg_not n hn
      · obtain ⟨ε, hε, hball⟩ := h f hf
        obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
        have hnhds : ∀ n ∈ Finset.range M,
            {g : C(ℝ, S) | intervalSupDist (n + 1) f g < (ε / 2) / (M + 1)} ∈ 𝓝 f := by
          intro n _
          have hcont : Continuous (fun g : C(ℝ, S) ↦ intervalSupDist (n + 1) f g) := by
            rw [continuous_iff_continuousAt]
            intro g₀
            have hlim :=
              (continuous_compactOpen_iff_intervalSupDist.mp continuous_id) g₀ (n + 1)
                (by positivity)
            rw [Metric.tendsto_nhds] at hlim
            rw [ContinuousAt, Metric.tendsto_nhds]
            intro δ hδ
            filter_upwards [hlim δ hδ] with g hg
            dsimp only [id_eq] at hg
            rw [Real.dist_eq, sub_zero,
              abs_of_nonneg (intervalSupDist_nonneg (n + 1) g g₀)] at hg
            rw [Real.dist_eq]
            have h1 : intervalSupDist (n + 1) f g ≤
                intervalSupDist (n + 1) f g₀ + intervalSupDist (n + 1) g₀ g :=
              intervalSupDist_triangle (n + 1) f g₀ g
            have h2 : intervalSupDist (n + 1) f g₀ ≤
                intervalSupDist (n + 1) f g + intervalSupDist (n + 1) g g₀ :=
              intervalSupDist_triangle (n + 1) f g g₀
            rw [intervalSupDist_comm (n + 1) g₀ g] at h1
            rw [abs_lt]
            exact ⟨by linarith, by linarith⟩
          exact (isOpen_lt hcont continuous_const).mem_nhds
            (by simp only [mem_ofPred_eq, intervalSupDist_self]; positivity)
        have hall : ∀ᶠ g in 𝓝 f, ∀ n ∈ Finset.range M,
            intervalSupDist (n + 1) f g < (ε / 2) / (M + 1) :=
          (Filter.eventually_all_finset (Finset.range M)).mpr hnhds
        filter_upwards [hall] with g hg
        refine hball g ?_
        rw [frechetDist_eq_tsum, ← (summable_boundedTerm f g).sum_add_tsum_nat_add M]
        have hhead : ∑ n ∈ Finset.range M, boundedTerm n f g ≤ ε / 2 := by
          calc
            ∑ n ∈ Finset.range M, boundedTerm n f g
              ≤ ∑ _n ∈ Finset.range M, ((ε / 2) / (M + 1)) := by
                refine Finset.sum_le_sum fun n hn ↦ ?_
                unfold boundedTerm
                have hd := intervalSupDist_nonneg (n + 1) f g
                calc
                  (1 / 2 : ℝ) ^ (n + 1) *
                      (intervalSupDist (n + 1) f g / (1 + intervalSupDist (n + 1) f g))
                    ≤ 1 * intervalSupDist (n + 1) f g :=
                      mul_le_mul (pow_le_one₀ (by positivity) (by norm_num))
                        (div_le_self hd (by linarith)) (div_nonneg hd (by linarith)) zero_le_one
                  _ = intervalSupDist (n + 1) f g := one_mul _
                  _ ≤ (ε / 2) / (M + 1) := (hg n hn).le
            _ = (M : ℝ) * ((ε / 2) / (M + 1)) := by simp
            _ ≤ ε / 2 := by
                rw [mul_div_assoc', div_le_iff₀ (by positivity)]
                nlinarith
        have htail : ∑' n : ℕ, boundedTerm (n + M) f g ≤ (1 / 2 : ℝ) ^ M := by
          have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + M + 1)) :=
            (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
              (fun _ _ h ↦ by omega)
          calc
            ∑' n : ℕ, boundedTerm (n + M) f g
              ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + M + 1) :=
                ((summable_boundedTerm f g).comp_injective (add_left_injective M)).tsum_le_tsum
                  (fun n ↦ boundedTerm_le_pow (n + M) f g) hgeom
            _ = (1 / 2 : ℝ) ^ (M + 1) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
                have hrew : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + M + 1)) =
                    fun n : ℕ ↦ (1 / 2 : ℝ) ^ (M + 1) * (1 / 2 : ℝ) ^ n := by
                  ext n
                  rw [← pow_add]
                  ring_nf
                rw [hrew, tsum_mul_left]
            _ = (1 / 2 : ℝ) ^ M := by
                rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
                ring
        linarith)
    (fun f g h ↦ (frechetDist_eq_zero_iff f g).mp h)

end FrechetMetric

section SequenceExamples

/-- The tent sequence `f_n : C(ℝ, ℝ)` from `arXiv:1704.01154v1` (lines 369–373): `f_0 = 0`, and
for `n ≥ 1`, `f_n(t)` equals `n * t` on `[0, 1/n]`, `2 - n * t` on `[1/n, 2/n]`, and `0`
elsewhere. -/
noncomputable def tentSeq (n : ℕ) : C(ℝ, ℝ) where
  toFun t := max 0 (min ((n : ℝ) * t) (2 - (n : ℝ) * t))
  continuous_toFun :=
    continuous_const.max ((continuous_const.mul continuous_id).min
      (continuous_const.sub (continuous_const.mul continuous_id)))

@[simp]
lemma tentSeq_zero : tentSeq 0 = 0 := by
  ext t
  simp [tentSeq]

lemma tentSeq_apply (n : ℕ) (t : ℝ) :
    tentSeq n t = max 0 (min ((n : ℝ) * t) (2 - (n : ℝ) * t)) :=
  rfl

lemma tentSeq_nonneg (n : ℕ) (t : ℝ) : 0 ≤ tentSeq n t :=
  le_max_left 0 _

lemma tentSeq_le_one (n : ℕ) (t : ℝ) : tentSeq n t ≤ 1 := by
  rw [tentSeq_apply]
  refine max_le zero_le_one ?_
  by_cases h : (n : ℝ) * t ≤ 1
  · exact le_trans (min_le_left _ _) h
  · push Not at h
    exact le_trans (min_le_right _ _) (by linarith)

/-- Pointwise convergence `tentSeq n t → 0` for every `t : ℝ` (`arXiv:1704.01154v1`, line 371). -/
theorem tendsto_tentSeq_pointwise (t : ℝ) :
    Tendsto (fun n ↦ tentSeq n t) atTop (𝓝 0) := by
  by_cases ht : t ≤ 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [tentSeq_apply]
    have hnt : (n : ℝ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) ht
    exact (max_eq_left (le_trans (min_le_left _ _) hnt)).symm
  · push Not at ht
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / t)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hN_lt : 2 / t < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
    have hnt : 2 < (n : ℝ) * t := (div_lt_iff₀ ht).mp hN_lt
    rw [tentSeq_apply]
    exact (max_eq_left (le_trans (min_le_right _ _) (by linarith))).symm

/-- For every `n ≥ 1`, `intervalSupDist 1 (tentSeq n) 0 = 1` (`arXiv:1704.01154v1`, line 372). -/
theorem intervalSupDist_tentSeq_one {n : ℕ} (hn : 1 ≤ n) :
    intervalSupDist 1 (tentSeq n) 0 = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  apply le_antisymm
  · rw [intervalSupDist_le_iff zero_le_one]
    intro t _
    rw [ContinuousMap.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg (tentSeq_nonneg n t)]
    exact tentSeq_le_one n t
  · have hmem : (1 / (n : ℝ)) ∈ Icc (-1 : ℝ) 1 := by
      have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      refine ⟨by linarith [one_div_nonneg.mpr hn_pos.le], ?_⟩
      exact div_le_one_of_le₀ h1 hn_pos.le
    have hval : dist (tentSeq n (1 / (n : ℝ))) ((0 : C(ℝ, ℝ)) (1 / (n : ℝ))) = 1 := by
      rw [ContinuousMap.zero_apply, Real.dist_eq, sub_zero, tentSeq_apply,
        mul_one_div_cancel hn_pos.ne']
      norm_num
    exact le_trans (le_of_eq hval.symm) (dist_le_intervalSupDist hmem (tentSeq n) 0)

/-- `tentSeq` does not converge to `0` in the compact-open topology (`arXiv:1704.01154v1`,
lines 372–373). -/
theorem not_tendsto_tentSeq_compactOpen :
    ¬ Tendsto tentSeq atTop (𝓝 (0 : C(ℝ, ℝ))) := by
  intro hlim
  have h1 := (tendsto_compactOpen_iff_forall_intervalSupDist.mp hlim) 1 zero_lt_one
  have hev : (fun n ↦ intervalSupDist 1 (tentSeq n) 0) =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact intervalSupDist_tentSeq_one hn
  have h1' : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := h1.congr' hev
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1')

/-- The shifted exponential sequence `f_n(t) = exp (t - n)` in `C(ℝ, ℝ)` (`arXiv:1704.01154v1`,
lines 373–376). -/
noncomputable def expShiftSeq (n : ℕ) : C(ℝ, ℝ) where
  toFun t := Real.exp (t - (n : ℝ))
  continuous_toFun := by fun_prop

lemma expShiftSeq_apply (n : ℕ) (t : ℝ) :
    expShiftSeq n t = Real.exp (t - (n : ℝ)) :=
  rfl

/-- Each `expShiftSeq n` is strictly increasing on `ℝ`. -/
theorem strictMono_expShiftSeq (n : ℕ) : StrictMono (expShiftSeq n) :=
  fun _ _ h ↦ Real.exp_lt_exp.mpr (by linarith)

/-- Each `expShiftSeq n` grows without bound as `t → +∞` (`arXiv:1704.01154v1`, line 376). -/
theorem tendsto_expShiftSeq_atTop (n : ℕ) :
    Tendsto (expShiftSeq n) atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)

/-- For every `r ≥ 0` and `n : ℕ`, `intervalSupDist r (expShiftSeq n) 0 = exp r * exp (-n)`
(`arXiv:1704.01154v1`, line 374). -/
theorem intervalSupDist_expShiftSeq {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    intervalSupDist r (expShiftSeq n) 0 = Real.exp r * Real.exp (-(n : ℝ)) := by
  apply le_antisymm
  · rw [intervalSupDist_le_iff hr]
    intro t ht
    rw [ContinuousMap.zero_apply, Real.dist_eq, sub_zero, expShiftSeq_apply,
      abs_of_nonneg (Real.exp_nonneg _), sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2) (Real.exp_nonneg _)
  · have hmem : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
    have hval : dist (expShiftSeq n r) ((0 : C(ℝ, ℝ)) r) = Real.exp r * Real.exp (-(n : ℝ)) := by
      rw [ContinuousMap.zero_apply, Real.dist_eq, sub_zero, expShiftSeq_apply,
        abs_of_nonneg (Real.exp_nonneg _), sub_eq_add_neg, Real.exp_add]
    exact le_trans (le_of_eq hval.symm) (dist_le_intervalSupDist hmem (expShiftSeq n) 0)

/-- `expShiftSeq` converges to `0` in the compact-open topology on `C(ℝ, ℝ)`
(`arXiv:1704.01154v1`, lines 374–375). -/
theorem tendsto_expShiftSeq_compactOpen :
    Tendsto expShiftSeq atTop (𝓝 (0 : C(ℝ, ℝ))) := by
  rw [tendsto_compactOpen_iff_forall_intervalSupDist]
  intro r hr
  have hrew : (fun n : ℕ ↦ intervalSupDist r (expShiftSeq n) 0) =
      fun n : ℕ ↦ Real.exp r * Real.exp (-(n : ℝ)) := by
    ext n
    exact intervalSupDist_expShiftSeq hr.le n
  rw [hrew]
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  simpa using hexp.const_mul (Real.exp r)

end SequenceExamples

end Papers.arxiv_1704_01154
