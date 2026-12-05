module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Frank, "Interpolating Between Choices
   for the Approximate Intermediate Value Theorem", arXiv:1701.02227 (v3,
   InterpolatingIVT-dec2017b.tex; published in Logical Methods in Computer Science 16(3), 2020,
   DOI: 10.23638/LMCS-16(3:5)2020), https://arxiv.org/abs/1701.02227. Original paper copyright
   (c) 2017 Matthew Frank, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.MetricSpace.CauSeqFilter

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolating Bisection for the Approximate Intermediate Value Theorem

This module formalizes Matthew Frank's interpolating bisection algorithm from Sections 1–2 of
*Interpolating Between Choices for the Approximate Intermediate Value Theorem*
(`arXiv:1701.02227v3`, staged source `InterpolatingIVT-dec2017b.tex`), covering **Theorem 1.1**,
**Claim 2.1**, and the Section 1 non-strict and classical-bisection remarks. Working over Mathlib's
real numbers `ℝ` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the
formalization follows Frank's proof structure directly: defining the interval sequence algebraically
without sign-branching or rational approximants, proving Cauchy convergence with an explicit
modulus, and deducing Theorem 1.1 from Claim 2.1 using pointwise continuity at the single limit
point (without compactness, uniform continuity, or the exact Intermediate Value Theorem).

Given `f : ℝ → ℝ`, endpoints `a b : ℝ`, and tolerance `ε : ℝ`, we define the coupled sequence of
intervals `[a_n, b_n]` (`1`-indexed via `n ≥ 1`, with `0`-indexed recurrence `interpIntervalZero`),
midpoints `c_n = (a_n + b_n) / 2`, and continuous interpolation weights
`d_n = max 0 (min (1/2 + f(c_n) / ε) 1)` such that
`a_{n+1} = c_n - d_n * (b - a) / 2^n` and `b_{n+1} = b_n - d_n * (b - a) / 2^n`.

## Main declarations

* `Papers.arxiv_1701_02227.interpWeightOf`, `Papers.arxiv_1701_02227.interpStep`: the single-step
  interpolation weight and interval transition map, together with continuity
  (`Papers.arxiv_1701_02227.continuousOn_interpWeightOf`,
  `Papers.arxiv_1701_02227.continuousOn_interpStep`) on `[a, b] × [a, b]`.
* `Papers.arxiv_1701_02227.interpInterval`: the `1`-indexed interval endpoint pair `(a_n, b_n)`
  (with `n = 1` giving `(a, b)`).
* `Papers.arxiv_1701_02227.interpLeft`, `Papers.arxiv_1701_02227.interpRight`,
  `Papers.arxiv_1701_02227.interpMid`, `Papers.arxiv_1701_02227.interpWeight`: the sequences
  `a_n`, `b_n`, `c_n`, and `d_n` from Section 2.
* `Papers.arxiv_1701_02227.interpRight_sub_interpLeft`: the interval length identity
  `b_n - a_n = (b - a) / 2^(n - 1)`.
* `Papers.arxiv_1701_02227.interpLeft_succ_eq_convex`,
  `Papers.arxiv_1701_02227.interpRight_succ_eq_convex`: convex interpolation between the right half
  `[c_n, b_n]` (`d_n = 0`) and left half `[a_n, c_n]` (`d_n = 1`).
* `Papers.arxiv_1701_02227.interpWeight_eq_of_abs_le`: affine formula `d_n = 1/2 + f(c_n) / ε` when
  `|f(c_n)| ≤ ε/2`.
* `Papers.arxiv_1701_02227.interpInterval_subset_succ`: nesting
  `[a_{n+1}, b_{n+1}] ⊆ [a_n, b_n]`.
* `Papers.arxiv_1701_02227.abs_interpMid_sub_le`: explicit Cauchy modulus
  `|c_m - c_n| ≤ (b - a) / 2^(m - 1)` for `1 ≤ m ≤ n`.
* `Papers.arxiv_1701_02227.cauchySeq_interpMid`, `Papers.arxiv_1701_02227.tendsto_interpMid`: Cauchy
  property and convergence of `c_n` to `c = Papers.arxiv_1701_02227.interpLimit f a b ε ∈ [a, b]`.
* `Papers.arxiv_1701_02227.interpMid_trichotomy`: approximate trichotomy
  `f(c_n) < -ε/2 ∨ |f(c_n)| < ε ∨ ε/2 < f(c_n)`.
* `Papers.arxiv_1701_02227.interpBisection_claim`: **Claim 2.1** — for every `m ≥ 1`, either
  `(∃ j, 1 ≤ j ∧ j ≤ m ∧ |f (c_j)| < ε)` or `(f (a_m) < 0 ∧ f (b_m) > 0)`.
* `Papers.arxiv_1701_02227.approx_intermediate_value_strict`: **Theorem 1.1** — if `f` is continuous
  on `[a, b]` with `a ≤ b` and `f a < 0 < f b`, then for every `ε > 0` there exists `x ∈ [a, b]`
  with `|f x| < ε`.
* `Papers.arxiv_1701_02227.interpBisection_claim_nonStrict`,
  `Papers.arxiv_1701_02227.approx_intermediate_value_from_claim_nonStrict`,
  `Papers.arxiv_1701_02227.approx_intermediate_value_nonStrict`: the Section 1 non-strict variant
  for `f a ≤ 0 ≤ f b`, still yielding strict `|f x| < ε` directly from the `ε`-interpolating
  sequence.
* `Papers.arxiv_1701_02227.classicalBisectionInterval`,
  `Papers.arxiv_1701_02227.classicalBisectionInterval_succ_eq`: comparison with classical bisection
  from Section 1.

## Source correspondence

* Section 1, Theorem 1.1 (`InterpolatingIVT-dec2017b.tex`, lines 58–60):
  `Papers.arxiv_1701_02227.approx_intermediate_value_strict`.
* Section 1, non-strict variant remark (`InterpolatingIVT-dec2017b.tex`, line 72):
  `Papers.arxiv_1701_02227.interpBisection_claim_nonStrict`,
  `Papers.arxiv_1701_02227.approx_intermediate_value_from_claim_nonStrict`,
  `Papers.arxiv_1701_02227.approx_intermediate_value_nonStrict`.
* Section 1, classical bisection and continuous interpolation comparison
  (`InterpolatingIVT-dec2017b.tex`, line 74):
  `Papers.arxiv_1701_02227.classicalBisectionInterval`,
  `Papers.arxiv_1701_02227.classicalBisectionInterval_succ_eq`,
  `Papers.arxiv_1701_02227.continuousOn_interpWeightOf`,
  `Papers.arxiv_1701_02227.continuousOn_interpStep`,
  `Papers.arxiv_1701_02227.interpLeft_succ_eq_convex`,
  `Papers.arxiv_1701_02227.interpRight_succ_eq_convex`.
* Section 2, inductive definitions of `a_n, b_n, c_n, d_n` (`InterpolatingIVT-dec2017b.tex`,
  lines 78–85): `Papers.arxiv_1701_02227.interpLeft`, `Papers.arxiv_1701_02227.interpRight`,
  `Papers.arxiv_1701_02227.interpMid`, `Papers.arxiv_1701_02227.interpWeight`,
  `Papers.arxiv_1701_02227.interpRight_sub_interpLeft`.
* Section 2, nesting, Cauchy bound, convergence, and regime diagram
  (`InterpolatingIVT-dec2017b.tex`, lines 87–115):
  `Papers.arxiv_1701_02227.interpWeight_mem_Icc`,
  `Papers.arxiv_1701_02227.interpWeight_eq_of_abs_le`,
  `Papers.arxiv_1701_02227.interpWeight_mem_Ioo_of_abs_lt`,
  `Papers.arxiv_1701_02227.interpInterval_subset_succ`,
  `Papers.arxiv_1701_02227.abs_interpMid_sub_le`,
  `Papers.arxiv_1701_02227.cauchySeq_interpMid`,
  `Papers.arxiv_1701_02227.exists_tendsto_interpMid`,
  `Papers.arxiv_1701_02227.tendsto_interpMid`.
* Section 2, Claim 2.1 and inductive proof via approximate trichotomy
  (`InterpolatingIVT-dec2017b.tex`, lines 117–120, 139–161):
  `Papers.arxiv_1701_02227.interpMid_trichotomy`, `Papers.arxiv_1701_02227.interpBisection_claim`.
* Section 2, Proof of Theorem 1.1 from Claim 2.1 (`InterpolatingIVT-dec2017b.tex`, lines 122–136):
  `Papers.arxiv_1701_02227.approx_intermediate_value_from_claim` and
  `Papers.arxiv_1701_02227.approx_intermediate_value_strict`.
-/

public section

namespace Papers.arxiv_1701_02227

open Set Filter

section Algorithm

variable (f : ℝ → ℝ) (a b ε : ℝ)

/-- Continuous interpolation weight `d(u, v) = max 0 (min (1/2 + f ((u + v) / 2) / ε) 1)`
sliding the next subinterval of half length between the right half (`d = 0`) and the left half
(`d = 1`). -/
noncomputable def interpWeightOf (u v : ℝ) : ℝ :=
  max 0 (min (1 / 2 + f ((u + v) / 2) / ε) 1)

/-- Unfolding equation for `interpWeightOf`. -/
theorem interpWeightOf_def (u v : ℝ) :
    interpWeightOf f ε u v = max 0 (min (1 / 2 + f ((u + v) / 2) / ε) 1) := by
  rw [interpWeightOf]

/-- One step of the interpolating bisection recurrence at `0`-based step index `k`: given an
endpoint pair `p = (u, v)`, returns `(c - d * (b - a) / 2^(k + 1), v - d * (b - a) / 2^(k + 1))`
where `c = (u + v) / 2` and `d = interpWeightOf f ε u v`. -/
noncomputable def interpStep (k : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let c := (p.1 + p.2) / 2
  let d := interpWeightOf f ε p.1 p.2
  let shift := d * (b - a) / (2 : ℝ) ^ (k + 1)
  (c - shift, p.2 - shift)

/-- Unfolding equation for `interpStep`. -/
theorem interpStep_def (k : ℕ) (p : ℝ × ℝ) :
    interpStep f a b ε k p =
      ((p.1 + p.2) / 2 - interpWeightOf f ε p.1 p.2 * (b - a) / (2 : ℝ) ^ (k + 1),
        p.2 - interpWeightOf f ε p.1 p.2 * (b - a) / (2 : ℝ) ^ (k + 1)) := by
  rw [interpStep]

/-- When `f` is continuous on `[a, b]`, the single-step interpolation weight `(u, v) ↦ d(u, v)` is
continuous on `[a, b] × [a, b]`. -/
theorem continuousOn_interpWeightOf (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ interpWeightOf f ε p.1 p.2) (Icc a b ×ˢ Icc a b) := by
  have hclamp : Continuous (fun y : ℝ ↦ max (0 : ℝ) (min (1 / 2 + y / ε) 1)) :=
    continuous_const.max ((continuous_const.add (continuous_id.div_const ε)).min continuous_const)
  have hmid : Continuous (fun p : ℝ × ℝ ↦ (p.1 + p.2) / 2) :=
    (continuous_fst.add continuous_snd).div_const 2
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (p.1 + p.2) / 2) (Icc a b ×ˢ Icc a b) (Icc a b) := by
    intro p hp
    exact ⟨by linarith [hp.1.1, hp.2.1], by linarith [hp.1.2, hp.2.2]⟩
  exact hclamp.comp_continuousOn (hf.comp hmid.continuousOn hmaps)

/-- When `f` is continuous on `[a, b]`, the single-step interval transition map `interpStep` is
continuous on `[a, b] × [a, b]`. -/
theorem continuousOn_interpStep (hf : ContinuousOn f (Icc a b)) (k : ℕ) :
    ContinuousOn (interpStep f a b ε k) (Icc a b ×ˢ Icc a b) := by
  have hw := continuousOn_interpWeightOf f a b ε hf
  have hshift : ContinuousOn
      (fun p : ℝ × ℝ ↦ interpWeightOf f ε p.1 p.2 * (b - a) / (2 : ℝ) ^ (k + 1))
      (Icc a b ×ˢ Icc a b) :=
    (hw.mul continuousOn_const).div_const ((2 : ℝ) ^ (k + 1))
  have hmid : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 + p.2) / 2) (Icc a b ×ˢ Icc a b) :=
    ((continuous_fst.add continuous_snd).div_const 2).continuousOn
  exact (hmid.sub hshift).prodMk (continuous_snd.continuousOn.sub hshift)

/-- `0`-indexed sequence of interval endpoint pairs `(a_{k+1}, b_{k+1})` generated by the
interpolating bisection recurrence starting from `(a, b)`. -/
noncomputable def interpIntervalZero : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | k + 1 => interpStep f a b ε k (interpIntervalZero k)

/-- `1`-indexed interval endpoint pair `(a_n, b_n)` with `a_1 = a` and `b_1 = b` (and `n = 0`
returning `(a, b)`). -/
noncomputable def interpInterval (n : ℕ) : ℝ × ℝ :=
  interpIntervalZero f a b ε (n - 1)

/-- Left endpoint `a_n` of the `n`-th interpolating bisection interval (`a_1 = a`). -/
noncomputable def interpLeft (n : ℕ) : ℝ :=
  (interpInterval f a b ε n).1

/-- Right endpoint `b_n` of the `n`-th interpolating bisection interval (`b_1 = b`). -/
noncomputable def interpRight (n : ℕ) : ℝ :=
  (interpInterval f a b ε n).2

/-- Midpoint `c_n = (a_n + b_n) / 2` of the `n`-th interpolating bisection interval. -/
noncomputable def interpMid (n : ℕ) : ℝ :=
  (interpLeft f a b ε n + interpRight f a b ε n) / 2

/-- Interpolation weight `d_n = max 0 (min (1/2 + f(c_n) / ε) 1)` at step `n`. -/
noncomputable def interpWeight (n : ℕ) : ℝ :=
  interpWeightOf f ε (interpLeft f a b ε n) (interpRight f a b ε n)

/-- Unfolding equation for `interpInterval`. -/
theorem interpInterval_def (n : ℕ) :
    interpInterval f a b ε n = interpIntervalZero f a b ε (n - 1) := by
  rw [interpInterval]

/-- Unfolding equation for `interpLeft`. -/
theorem interpLeft_def (n : ℕ) :
    interpLeft f a b ε n = (interpInterval f a b ε n).1 := by
  rw [interpLeft]

/-- Unfolding equation for `interpRight`. -/
theorem interpRight_def (n : ℕ) :
    interpRight f a b ε n = (interpInterval f a b ε n).2 := by
  rw [interpRight]

/-- Unfolding equation for `interpMid`. -/
theorem interpMid_def (n : ℕ) :
    interpMid f a b ε n = (interpLeft f a b ε n + interpRight f a b ε n) / 2 := by
  rw [interpMid]

/-- Unfolding equation for `interpWeight`. -/
theorem interpWeight_def (n : ℕ) :
    interpWeight f a b ε n = max 0 (min (1 / 2 + f (interpMid f a b ε n) / ε) 1) := by
  rw [interpWeight, interpWeightOf, interpMid]

@[simp, grind =]
theorem interpIntervalZero_zero : interpIntervalZero f a b ε 0 = (a, b) := by
  rw [interpIntervalZero]

@[simp, grind =]
theorem interpIntervalZero_succ (k : ℕ) :
    interpIntervalZero f a b ε (k + 1) =
      interpStep f a b ε k (interpIntervalZero f a b ε k) := by
  rw [interpIntervalZero]

@[simp, grind =]
theorem interpInterval_one : interpInterval f a b ε 1 = (a, b) := by
  rw [interpInterval, Nat.sub_self, interpIntervalZero_zero]

@[simp, grind =]
theorem interpLeft_one : interpLeft f a b ε 1 = a := by
  rw [interpLeft, interpInterval_one]

@[simp, grind =]
theorem interpRight_one : interpRight f a b ε 1 = b := by
  rw [interpRight, interpInterval_one]

@[simp, grind =]
theorem interpMid_one : interpMid f a b ε 1 = (a + b) / 2 := by
  rw [interpMid, interpLeft_one, interpRight_one]

/-- Recurrence for `interpLeft` at `n + 1` for `n ≥ 1`:
`a_{n+1} = c_n - d_n * (b - a) / 2^n`. -/
theorem interpLeft_succ {n : ℕ} (hn : 1 ≤ n) :
    interpLeft f a b ε (n + 1) =
      interpMid f a b ε n - interpWeight f a b ε n * (b - a) / (2 : ℝ) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [interpLeft, interpMid, interpWeight, interpRight, interpInterval,
    Nat.add_sub_cancel, interpIntervalZero_succ, interpStep]

/-- Recurrence for `interpRight` at `n + 1` for `n ≥ 1`:
`b_{n+1} = b_n - d_n * (b - a) / 2^n`. -/
theorem interpRight_succ {n : ℕ} (hn : 1 ≤ n) :
    interpRight f a b ε (n + 1) =
      interpRight f a b ε n - interpWeight f a b ε n * (b - a) / (2 : ℝ) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [interpRight, interpWeight, interpLeft, interpInterval,
    Nat.add_sub_cancel, interpIntervalZero_succ, interpStep]

/-- Every interpolation weight `d_n` lies in `[0, 1]`. -/
theorem interpWeight_mem_Icc (n : ℕ) : interpWeight f a b ε n ∈ Icc (0 : ℝ) 1 := by
  rw [interpWeight_def]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- Nonnegativity of the interpolation weight `0 ≤ d_n`. -/
theorem interpWeight_nonneg (n : ℕ) : 0 ≤ interpWeight f a b ε n :=
  (interpWeight_mem_Icc f a b ε n).1

/-- Upper bound on the interpolation weight `d_n ≤ 1`. -/
theorem interpWeight_le_one (n : ℕ) : interpWeight f a b ε n ≤ 1 :=
  (interpWeight_mem_Icc f a b ε n).2

/-- When `f(c_n) ≥ ε / 2` (with `ε > 0`), the weight saturates at `d_n = 1`. -/
theorem interpWeight_eq_one_of_ge {n : ℕ} (hε : 0 < ε)
    (h : ε / 2 ≤ f (interpMid f a b ε n)) :
    interpWeight f a b ε n = 1 := by
  rw [interpWeight_def]
  have h1 : (1 : ℝ) ≤ 1 / 2 + f (interpMid f a b ε n) / ε := by
    have hdiv : (1 : ℝ) / 2 ≤ f (interpMid f a b ε n) / ε := by
      rw [div_le_div_iff₀ two_pos hε]
      linarith
    linarith
  rw [min_eq_right h1, max_eq_right zero_le_one]

/-- When `f(c_n) > ε / 2` (with `ε > 0`), the weight saturates at `d_n = 1`. -/
theorem interpWeight_eq_one_of_gt {n : ℕ} (hε : 0 < ε)
    (h : ε / 2 < f (interpMid f a b ε n)) :
    interpWeight f a b ε n = 1 :=
  interpWeight_eq_one_of_ge f a b ε hε h.le

/-- When `f(c_n) ≤ -ε / 2` (with `ε > 0`), the weight saturates at `d_n = 0`. -/
theorem interpWeight_eq_zero_of_le {n : ℕ} (hε : 0 < ε)
    (h : f (interpMid f a b ε n) ≤ -(ε / 2)) :
    interpWeight f a b ε n = 0 := by
  rw [interpWeight_def]
  have h0 : 1 / 2 + f (interpMid f a b ε n) / ε ≤ 0 := by
    have hdiv : f (interpMid f a b ε n) / ε ≤ -(1 / 2 : ℝ) := by
      rw [div_le_iff₀ hε]
      linarith
    linarith
  rw [min_eq_left (h0.trans zero_le_one), max_eq_left h0]

/-- When `f(c_n) < -ε / 2` (with `ε > 0`), the weight saturates at `d_n = 0`. -/
theorem interpWeight_eq_zero_of_lt {n : ℕ} (hε : 0 < ε)
    (h : f (interpMid f a b ε n) < -(ε / 2)) :
    interpWeight f a b ε n = 0 :=
  interpWeight_eq_zero_of_le f a b ε hε h.le

/-- When `|f(c_n)| ≤ ε / 2` (with `ε > 0`), the interpolation weight equals
`1 / 2 + f(c_n) / ε`. -/
theorem interpWeight_eq_of_abs_le {n : ℕ} (hε : 0 < ε)
    (h : |f (interpMid f a b ε n)| ≤ ε / 2) :
    interpWeight f a b ε n = 1 / 2 + f (interpMid f a b ε n) / ε := by
  rw [abs_le] at h
  have h0 : 0 ≤ 1 / 2 + f (interpMid f a b ε n) / ε := by
    have hdiv : -(1 / 2 : ℝ) ≤ f (interpMid f a b ε n) / ε := by
      rw [le_div_iff₀ hε]
      linarith
    linarith
  have h1 : 1 / 2 + f (interpMid f a b ε n) / ε ≤ 1 := by
    have hdiv : f (interpMid f a b ε n) / ε ≤ 1 / 2 := by
      rw [div_le_iff₀ hε]
      linarith
    linarith
  rw [interpWeight_def, min_eq_left h1, max_eq_right h0]

/-- When `|f(c_n)| < ε / 2` (with `ε > 0`), the weight lies strictly inside `(0, 1)`. -/
theorem interpWeight_mem_Ioo_of_abs_lt {n : ℕ} (hε : 0 < ε)
    (h : |f (interpMid f a b ε n)| < ε / 2) :
    interpWeight f a b ε n ∈ Ioo (0 : ℝ) 1 := by
  rw [interpWeight_eq_of_abs_le f a b ε hε h.le]
  rw [abs_lt] at h
  constructor
  · have hdiv : -(1 / 2 : ℝ) < f (interpMid f a b ε n) / ε := by
      rw [lt_div_iff₀ hε]
      linarith
    linarith
  · have hdiv : f (interpMid f a b ε n) / ε < 1 / 2 := by
      rw [div_lt_iff₀ hε]
      linarith
    linarith

/-- Exact interval length formula: for all `n ≥ 1`, `b_n - a_n = (b - a) / 2^(n - 1)`. -/
theorem interpRight_sub_interpLeft {n : ℕ} (hn : 1 ≤ n) :
    interpRight f a b ε n - interpLeft f a b ε n = (b - a) / (2 : ℝ) ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [interpRight_one, interpLeft_one]
  | succ k hk ih =>
    rw [interpRight_succ f a b ε hk, interpLeft_succ f a b ε hk, interpMid_def]
    have hsub :
        interpRight f a b ε k - (interpLeft f a b ε k + interpRight f a b ε k) / 2 =
          (interpRight f a b ε k - interpLeft f a b ε k) / 2 := by ring
    have hexp : (2 : ℝ) ^ (k - 1) * 2 = (2 : ℝ) ^ k := by
      conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    calc
      interpRight f a b ε k - interpWeight f a b ε k * (b - a) / 2 ^ k -
          ((interpLeft f a b ε k + interpRight f a b ε k) / 2 -
            interpWeight f a b ε k * (b - a) / 2 ^ k)
          = interpRight f a b ε k - (interpLeft f a b ε k + interpRight f a b ε k) / 2 := by ring
      _ = (interpRight f a b ε k - interpLeft f a b ε k) / 2 := hsub
      _ = ((b - a) / (2 : ℝ) ^ (k - 1)) / 2 := by rw [ih]
      _ = (b - a) / ((2 : ℝ) ^ (k - 1) * 2) := by rw [div_div]
      _ = (b - a) / (2 : ℝ) ^ k := by rw [hexp]
      _ = (b - a) / (2 : ℝ) ^ (k + 1 - 1) := by simp

/-- Half-width identity: `c_n - a_n = (b - a) / 2^n` for `n ≥ 1`. -/
theorem interpMid_sub_interpLeft {n : ℕ} (hn : 1 ≤ n) :
    interpMid f a b ε n - interpLeft f a b ε n = (b - a) / (2 : ℝ) ^ n := by
  rw [interpMid_def]
  have h1 :
      (interpLeft f a b ε n + interpRight f a b ε n) / 2 - interpLeft f a b ε n =
        (interpRight f a b ε n - interpLeft f a b ε n) / 2 := by ring
  rw [h1, interpRight_sub_interpLeft f a b ε hn, div_div]
  have hexp : (2 : ℝ) ^ (n - 1) * 2 = (2 : ℝ) ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  rw [hexp]

/-- Half-width identity: `b_n - c_n = (b - a) / 2^n` for `n ≥ 1`. -/
theorem interpRight_sub_interpMid {n : ℕ} (hn : 1 ≤ n) :
    interpRight f a b ε n - interpMid f a b ε n = (b - a) / (2 : ℝ) ^ n := by
  rw [interpMid_def]
  have h1 :
      interpRight f a b ε n - (interpLeft f a b ε n + interpRight f a b ε n) / 2 =
        (interpRight f a b ε n - interpLeft f a b ε n) / 2 := by ring
  rw [h1, interpRight_sub_interpLeft f a b ε hn, div_div]
  have hexp : (2 : ℝ) ^ (n - 1) * 2 = (2 : ℝ) ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  rw [hexp]

/-- Convex interpolation formula for `a_{n+1}` (`n ≥ 1`):
`a_{n+1} = (1 - d_n) * c_n + d_n * a_n`. -/
theorem interpLeft_succ_eq_convex {n : ℕ} (hn : 1 ≤ n) :
    interpLeft f a b ε (n + 1) =
      (1 - interpWeight f a b ε n) * interpMid f a b ε n +
        interpWeight f a b ε n * interpLeft f a b ε n := by
  rw [interpLeft_succ f a b ε hn, mul_div_assoc, ← interpMid_sub_interpLeft f a b ε hn]
  ring

/-- Convex interpolation formula for `b_{n+1}` (`n ≥ 1`):
`b_{n+1} = (1 - d_n) * b_n + d_n * c_n`. -/
theorem interpRight_succ_eq_convex {n : ℕ} (hn : 1 ≤ n) :
    interpRight f a b ε (n + 1) =
      (1 - interpWeight f a b ε n) * interpRight f a b ε n +
        interpWeight f a b ε n * interpMid f a b ε n := by
  rw [interpRight_succ f a b ε hn, mul_div_assoc, ← interpRight_sub_interpMid f a b ε hn]
  ring

/-- When `d_n = 1` (e.g., `f(c_n) > ε / 2`), the next interval is the left half `[a_n, c_n]`. -/
theorem interpLeft_succ_of_weight_eq_one {n : ℕ} (hn : 1 ≤ n)
    (hd : interpWeight f a b ε n = 1) :
    interpLeft f a b ε (n + 1) = interpLeft f a b ε n := by
  rw [interpLeft_succ f a b ε hn, hd, one_mul, ← interpMid_sub_interpLeft f a b ε hn]
  ring

/-- When `d_n = 1` (e.g., `f(c_n) > ε / 2`), the next right endpoint is `c_n`. -/
theorem interpRight_succ_of_weight_eq_one {n : ℕ} (hn : 1 ≤ n)
    (hd : interpWeight f a b ε n = 1) :
    interpRight f a b ε (n + 1) = interpMid f a b ε n := by
  rw [interpRight_succ f a b ε hn, hd, one_mul, ← interpRight_sub_interpMid f a b ε hn]
  ring

/-- When `d_n = 0` (e.g., `f(c_n) < -ε / 2`), the next left endpoint is `c_n`. -/
theorem interpLeft_succ_of_weight_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (hd : interpWeight f a b ε n = 0) :
    interpLeft f a b ε (n + 1) = interpMid f a b ε n := by
  rw [interpLeft_succ f a b ε hn, hd, zero_mul, zero_div, sub_zero]

/-- When `d_n = 0` (e.g., `f(c_n) < -ε / 2`), the next right endpoint stays `b_n`. -/
theorem interpRight_succ_of_weight_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (hd : interpWeight f a b ε n = 0) :
    interpRight f a b ε (n + 1) = interpRight f a b ε n := by
  rw [interpRight_succ f a b ε hn, hd, zero_mul, zero_div, sub_zero]

/-- Monotonicity of left endpoints: `a_n ≤ a_{n+1}` when `a ≤ b` and `n ≥ 1`. -/
theorem interpLeft_le_succ (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    interpLeft f a b ε n ≤ interpLeft f a b ε (n + 1) := by
  rw [interpLeft_succ f a b ε hn]
  have hmid := interpMid_sub_interpLeft f a b ε hn
  have hle1 : interpWeight f a b ε n ≤ 1 := interpWeight_le_one f a b ε n
  have hba : 0 ≤ (b - a) / (2 : ℝ) ^ n := by
    apply div_nonneg (sub_nonneg.mpr hab)
    positivity
  have hmul : interpWeight f a b ε n * (b - a) / (2 : ℝ) ^ n ≤ (b - a) / (2 : ℝ) ^ n := by
    rw [mul_div_assoc]
    exact mul_le_of_le_one_left hba hle1
  linarith

/-- Antitonicity of right endpoints: `b_{n+1} ≤ b_n` when `a ≤ b` and `n ≥ 1`. -/
theorem interpRight_succ_le (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    interpRight f a b ε (n + 1) ≤ interpRight f a b ε n := by
  rw [interpRight_succ f a b ε hn]
  have hd0 : 0 ≤ interpWeight f a b ε n := interpWeight_nonneg f a b ε n
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hshift : 0 ≤ interpWeight f a b ε n * (b - a) / (2 : ℝ) ^ n := by positivity
  linarith

/-- Endpoint ordering: `a_n ≤ b_n` whenever `a ≤ b` and `n ≥ 1`. -/
theorem interpLeft_le_interpRight (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    interpLeft f a b ε n ≤ interpRight f a b ε n := by
  have h := interpRight_sub_interpLeft f a b ε hn
  have hba : 0 ≤ (b - a) / (2 : ℝ) ^ (n - 1) := by
    apply div_nonneg (sub_nonneg.mpr hab)
    positivity
  linarith

/-- Monotonicity of left endpoints across arbitrary `1 ≤ m ≤ n`: `a_m ≤ a_n`. -/
theorem interpLeft_le_of_le (hab : a ≤ b) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    interpLeft f a b ε m ≤ interpLeft f a b ε n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact ih.trans (interpLeft_le_succ f a b ε hab (hm.trans hk))

/-- Antitonicity of right endpoints across arbitrary `1 ≤ m ≤ n`: `b_n ≤ b_m`. -/
theorem interpRight_le_of_le (hab : a ≤ b) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    interpRight f a b ε n ≤ interpRight f a b ε m := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact (interpRight_succ_le f a b ε hab (hm.trans hk)).trans ih

/-- Interval nesting: `[a_{n+1}, b_{n+1}] ⊆ [a_n, b_n]` for `a ≤ b` and `n ≥ 1`. -/
theorem interpInterval_subset_succ (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    Icc (interpLeft f a b ε (n + 1)) (interpRight f a b ε (n + 1)) ⊆
      Icc (interpLeft f a b ε n) (interpRight f a b ε n) :=
  Icc_subset_Icc (interpLeft_le_succ f a b ε hab hn) (interpRight_succ_le f a b ε hab hn)

/-- Interval nesting across arbitrary `1 ≤ m ≤ n`: `[a_n, b_n] ⊆ [a_m, b_m]` when `a ≤ b`. -/
theorem interpInterval_subset_of_le (hab : a ≤ b) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Icc (interpLeft f a b ε n) (interpRight f a b ε n) ⊆
      Icc (interpLeft f a b ε m) (interpRight f a b ε m) :=
  Icc_subset_Icc (interpLeft_le_of_le f a b ε hab hm hmn)
    (interpRight_le_of_le f a b ε hab hm hmn)

/-- Every midpoint `c_n` lies in `[a_n, b_n]` when `a ≤ b` and `n ≥ 1`. -/
theorem interpMid_mem_interpInterval (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    interpMid f a b ε n ∈ Icc (interpLeft f a b ε n) (interpRight f a b ε n) := by
  have hle := interpLeft_le_interpRight f a b ε hab hn
  rw [interpMid_def]
  exact ⟨by linarith, by linarith⟩

/-- Every interval `[a_n, b_n]` is contained in `[a, b]` when `a ≤ b` and `n ≥ 1`. -/
theorem interpInterval_subset_initial (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    Icc (interpLeft f a b ε n) (interpRight f a b ε n) ⊆ Icc a b := by
  simpa [interpLeft_one, interpRight_one] using
    interpInterval_subset_of_le f a b ε hab le_rfl hn

/-- Every midpoint `c_n` lies in `[a, b]` when `a ≤ b` and `n ≥ 1`. -/
theorem interpMid_mem_Icc (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    interpMid f a b ε n ∈ Icc a b :=
  interpInterval_subset_initial f a b ε hab hn (interpMid_mem_interpInterval f a b ε hab hn)

/-- Every left endpoint `a_n` lies in `[a, b]` when `a ≤ b` and `n ≥ 1`. -/
theorem interpLeft_mem_Icc (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    interpLeft f a b ε n ∈ Icc a b :=
  interpInterval_subset_initial f a b ε hab hn
    ⟨le_rfl, interpLeft_le_interpRight f a b ε hab hn⟩

/-- Every right endpoint `b_n` lies in `[a, b]` when `a ≤ b` and `n ≥ 1`. -/
theorem interpRight_mem_Icc (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    interpRight f a b ε n ∈ Icc a b :=
  interpInterval_subset_initial f a b ε hab hn
    ⟨interpLeft_le_interpRight f a b ε hab hn, le_rfl⟩

/-- Explicit Cauchy modulus for the midpoints: when `a ≤ b` and `1 ≤ m ≤ n`,
`|c_m - c_n| ≤ (b - a) / 2^(m - 1)`. -/
theorem abs_interpMid_sub_le (hab : a ≤ b) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    |interpMid f a b ε m - interpMid f a b ε n| ≤ (b - a) / (2 : ℝ) ^ (m - 1) := by
  have hcm : interpMid f a b ε m ∈ Icc (interpLeft f a b ε m) (interpRight f a b ε m) :=
    interpMid_mem_interpInterval f a b ε hab hm
  have hcn : interpMid f a b ε n ∈ Icc (interpLeft f a b ε m) (interpRight f a b ε m) :=
    interpInterval_subset_of_le f a b ε hab hm hmn
      (interpMid_mem_interpInterval f a b ε hab (hm.trans hmn))
  rw [← interpRight_sub_interpLeft f a b ε hm, abs_le]
  exact ⟨by linarith [hcm.1, hcn.2], by linarith [hcm.2, hcn.1]⟩

private lemma tendsto_width_div_two_pow :
    Tendsto (fun k : ℕ ↦ (b - a) / (2 : ℝ) ^ (k + 1)) atTop (nhds 0) := by
  have h0 : Tendsto (fun k : ℕ ↦ (b - a) * (1 / 2 : ℝ) ^ (k + 1)) atTop (nhds 0) := by
    have hpow :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using (hpow.comp (tendsto_add_atTop_nat 1)).const_mul (b - a)
  refine h0.congr fun k ↦ ?_
  rw [one_div, inv_pow, ← div_eq_mul_inv]

/-- When `a ≤ b`, the `0`-shifted midpoint sequence `k ↦ c_{k+1}` is Cauchy. -/
theorem cauchySeq_interpMid (hab : a ≤ b) :
    CauchySeq (fun k : ℕ ↦ interpMid f a b ε (k + 1)) := by
  rw [Metric.cauchySeq_iff]
  intro η hη
  have hlim : Tendsto (fun k : ℕ ↦ (b - a) * ((1 / 2 : ℝ) ^ k)) atTop (nhds 0) := by
    have hpow :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using hpow.const_mul (b - a)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) η hη
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hbound : (b - a) / (2 : ℝ) ^ N < η := by
    have hN' := hN N le_rfl
    rw [Real.dist_eq, sub_zero] at hN'
    have hnonneg : 0 ≤ (b - a) * (1 / 2 : ℝ) ^ N := by
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      positivity
    rw [abs_of_nonneg hnonneg, one_div, inv_pow, ← div_eq_mul_inv] at hN'
    exact hN'
  rcases le_total m n with hmn | hnm
  · have h1 :
        |interpMid f a b ε (m + 1) - interpMid f a b ε (n + 1)| ≤
          (b - a) / (2 : ℝ) ^ m :=
      abs_interpMid_sub_le f a b ε hab (Nat.succ_pos m) (Nat.succ_le_succ hmn)
    have hpow : (b - a) / (2 : ℝ) ^ m ≤ (b - a) / (2 : ℝ) ^ N := by
      apply div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by positivity)
      exact pow_le_pow_right₀ (by norm_num) hm
    exact (h1.trans hpow).trans_lt hbound
  · rw [abs_sub_comm]
    have h1 :
        |interpMid f a b ε (n + 1) - interpMid f a b ε (m + 1)| ≤
          (b - a) / (2 : ℝ) ^ n :=
      abs_interpMid_sub_le f a b ε hab (Nat.succ_pos n) (Nat.succ_le_succ hnm)
    have hpow : (b - a) / (2 : ℝ) ^ n ≤ (b - a) / (2 : ℝ) ^ N := by
      apply div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by positivity)
      exact pow_le_pow_right₀ (by norm_num) hn
    exact (h1.trans hpow).trans_lt hbound

/-- When `a ≤ b`, the shifted midpoint sequence `k ↦ c_{k+1}` converges to a real limit `c`. -/
theorem exists_tendsto_interpMid (hab : a ≤ b) :
    ∃ c : ℝ, Tendsto (fun k : ℕ ↦ interpMid f a b ε (k + 1)) atTop (nhds c) :=
  cauchySeq_tendsto_of_complete (cauchySeq_interpMid f a b ε hab)

/-- Topological limit (`limUnder atTop`) of the shifted midpoint sequence `k ↦ c_{k+1}`. When
`a ≤ b`, `c_{k+1}` is Cauchy and converges to this value. -/
noncomputable def interpLimit : ℝ :=
  limUnder atTop (fun k : ℕ ↦ interpMid f a b ε (k + 1))

/-- Unfolding equation for `interpLimit`. -/
theorem interpLimit_def :
    interpLimit f a b ε = limUnder atTop (fun k : ℕ ↦ interpMid f a b ε (k + 1)) := by
  rw [interpLimit]

/-- When `a ≤ b`, the shifted midpoint sequence `k ↦ c_{k+1}` converges to
`interpLimit f a b ε`. -/
theorem tendsto_interpMid (hab : a ≤ b) :
    Tendsto (fun k : ℕ ↦ interpMid f a b ε (k + 1)) atTop
      (nhds (interpLimit f a b ε)) := by
  obtain ⟨c, hc⟩ := exists_tendsto_interpMid f a b ε hab
  simpa [interpLimit, hc.limUnder_eq] using hc

/-- When `a ≤ b`, the limit `c` lies inside every interval `[a_m, b_m]` for `m ≥ 1`. -/
theorem interpLimit_mem_interpInterval (hab : a ≤ b) {m : ℕ} (hm : 1 ≤ m) :
    interpLimit f a b ε ∈ Icc (interpLeft f a b ε m) (interpRight f a b ε m) := by
  have hlim := tendsto_interpMid f a b ε hab
  have hev : ∀ᶠ k in atTop,
      interpMid f a b ε (k + 1) ∈ Icc (interpLeft f a b ε m) (interpRight f a b ε m) := by
    refine eventually_atTop.mpr ⟨m, fun k hk ↦ ?_⟩
    exact interpInterval_subset_of_le f a b ε hab hm (hk.trans (Nat.le_succ k))
      (interpMid_mem_interpInterval f a b ε hab (Nat.succ_pos k))
  exact isClosed_Icc.mem_of_tendsto hlim hev

/-- When `a ≤ b`, the limit `c` lies in the initial interval `[a, b]`. -/
theorem interpLimit_mem_Icc (hab : a ≤ b) :
    interpLimit f a b ε ∈ Icc a b :=
  interpInterval_subset_initial f a b ε hab le_rfl
    (interpLimit_mem_interpInterval f a b ε hab le_rfl)

/-- When `a ≤ b`, the left endpoints `k ↦ a_{k+1}` also converge to `interpLimit f a b ε`. -/
theorem tendsto_interpLeft (hab : a ≤ b) :
    Tendsto (fun k : ℕ ↦ interpLeft f a b ε (k + 1)) atTop
      (nhds (interpLimit f a b ε)) := by
  have hlim := tendsto_interpMid f a b ε hab
  have hhalf := tendsto_width_div_two_pow a b
  have hsub := hlim.sub hhalf
  rw [sub_zero] at hsub
  refine hsub.congr fun k ↦ ?_
  have h1 :
      interpMid f a b ε (k + 1) - interpLeft f a b ε (k + 1) =
        (b - a) / (2 : ℝ) ^ (k + 1) :=
    interpMid_sub_interpLeft f a b ε (Nat.succ_pos k)
  linarith

/-- When `a ≤ b`, the right endpoints `k ↦ b_{k+1}` also converge to `interpLimit f a b ε`. -/
theorem tendsto_interpRight (hab : a ≤ b) :
    Tendsto (fun k : ℕ ↦ interpRight f a b ε (k + 1)) atTop
      (nhds (interpLimit f a b ε)) := by
  have hlim := tendsto_interpMid f a b ε hab
  have hhalf := tendsto_width_div_two_pow a b
  have hadd := hlim.add hhalf
  rw [add_zero] at hadd
  refine hadd.congr fun k ↦ ?_
  have h1 :
      interpRight f a b ε (k + 1) - interpMid f a b ε (k + 1) =
        (b - a) / (2 : ℝ) ^ (k + 1) :=
    interpRight_sub_interpMid f a b ε (Nat.succ_pos k)
  linarith

/-- Approximate trichotomy at the `n`-th midpoint: for `ε > 0`, either `f(c_n) < -ε / 2`,
`|f(c_n)| < ε`, or `ε / 2 < f(c_n)`. -/
theorem interpMid_trichotomy (hε : 0 < ε) (n : ℕ) :
    f (interpMid f a b ε n) < -(ε / 2) ∨
      |f (interpMid f a b ε n)| < ε ∨
      ε / 2 < f (interpMid f a b ε n) := by
  by_cases hlo : f (interpMid f a b ε n) < -(ε / 2)
  · exact Or.inl hlo
  · by_cases hhi : ε / 2 < f (interpMid f a b ε n)
    · exact Or.inr (Or.inr hhi)
    · exact Or.inr (Or.inl (abs_lt.mpr ⟨by linarith, by linarith⟩))

/-- **Claim 2.1**: Disjunctive invariant of interpolating bisection (strict endpoint signs): if
`f a < 0`, `0 < f b`, and `0 < ε`, then for every `m ≥ 1`, either there exists `1 ≤ j ≤ m` with
`|f (c_j)| < ε`, or `f (a_m) < 0` and `0 < f (b_m)`. -/
theorem interpBisection_claim (hfa : f a < 0) (hfb : 0 < f b) (hε : 0 < ε)
    {m : ℕ} (hm : 1 ≤ m) :
    (∃ j, 1 ≤ j ∧ j ≤ m ∧ |f (interpMid f a b ε j)| < ε) ∨
      (f (interpLeft f a b ε m) < 0 ∧ 0 < f (interpRight f a b ε m)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    right
    simpa [interpLeft_one, interpRight_one] using And.intro hfa hfb
  | succ k hk ih =>
    rcases ih with ⟨j, hj1, hjk, hj⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨j, hj1, hjk.trans (Nat.le_succ k), hj⟩
    · rcases interpMid_trichotomy f a b ε hε k with hlo | hmid | hhi
      · right
        have hd : interpWeight f a b ε k = 0 :=
          interpWeight_eq_zero_of_lt f a b ε hε hlo
        rw [interpLeft_succ_of_weight_eq_zero f a b ε hk hd,
            interpRight_succ_of_weight_eq_zero f a b ε hk hd]
        exact ⟨by linarith, hb⟩
      · exact Or.inl ⟨k, hk, Nat.le_succ k, hmid⟩
      · right
        have hd : interpWeight f a b ε k = 1 :=
          interpWeight_eq_one_of_gt f a b ε hε hhi
        rw [interpLeft_succ_of_weight_eq_one f a b ε hk hd,
            interpRight_succ_of_weight_eq_one f a b ε hk hd]
        exact ⟨ha, by linarith⟩

private lemma exists_step_within_delta (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, 1 ≤ m ∧
      |interpLimit f a b ε - interpMid f a b ε m| < δ / 2 ∧
      (b - a) / (2 : ℝ) ^ m < δ / 2 ∧
      |interpLimit f a b ε - interpLeft f a b ε m| < δ ∧
      |interpLimit f a b ε - interpRight f a b ε m| < δ := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hlim := tendsto_interpMid f a b ε hab
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim) (δ / 2) hδ2
  have hhalf := tendsto_width_div_two_pow a b
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hhalf) (δ / 2) hδ2
  let k := max N₁ N₂
  let m := k + 1
  have hm : 1 ≤ m := Nat.succ_pos k
  have hcm : |interpLimit f a b ε - interpMid f a b ε m| < δ / 2 := by
    have h1 := hN₁ k (le_max_left N₁ N₂)
    rw [Real.dist_eq, abs_sub_comm] at h1
    exact h1
  have hlen : (b - a) / (2 : ℝ) ^ m < δ / 2 := by
    have h2 := hN₂ k (le_max_right N₁ N₂)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      apply div_nonneg (sub_nonneg.mpr hab)
      positivity)] at h2
    exact h2
  have hca : |interpLimit f a b ε - interpLeft f a b ε m| < δ := by
    have hstep : |interpMid f a b ε m - interpLeft f a b ε m| = (b - a) / (2 : ℝ) ^ m := by
      rw [interpMid_sub_interpLeft f a b ε hm, abs_of_nonneg (by
        apply div_nonneg (sub_nonneg.mpr hab)
        positivity)]
    have htri : |interpLimit f a b ε - interpLeft f a b ε m| ≤
        |interpLimit f a b ε - interpMid f a b ε m| +
          |interpMid f a b ε m - interpLeft f a b ε m| := by
      simpa [sub_add_sub_cancel] using
        abs_add_le (interpLimit f a b ε - interpMid f a b ε m)
          (interpMid f a b ε m - interpLeft f a b ε m)
    linarith
  have hcb : |interpLimit f a b ε - interpRight f a b ε m| < δ := by
    have hstep : |interpMid f a b ε m - interpRight f a b ε m| = (b - a) / (2 : ℝ) ^ m := by
      rw [abs_sub_comm, interpRight_sub_interpMid f a b ε hm, abs_of_nonneg (by
        apply div_nonneg (sub_nonneg.mpr hab)
        positivity)]
    have htri : |interpLimit f a b ε - interpRight f a b ε m| ≤
        |interpLimit f a b ε - interpMid f a b ε m| +
          |interpMid f a b ε m - interpRight f a b ε m| := by
      simpa [sub_add_sub_cancel] using
        abs_add_le (interpLimit f a b ε - interpMid f a b ε m)
          (interpMid f a b ε m - interpRight f a b ε m)
    linarith
  exact ⟨m, hm, hcm, hlen, hca, hcb⟩

private lemma abs_val_interpLimit_lt_of_endpoint_signs (hab : a ≤ b) {δ : ℝ} {m : ℕ}
    (hm : 1 ≤ m)
    (hcont : ∀ ⦃x : ℝ⦄, x ∈ Icc a b → dist x (interpLimit f a b ε) < δ →
      dist (f x) (f (interpLimit f a b ε)) < ε)
    (hca : |interpLimit f a b ε - interpLeft f a b ε m| < δ)
    (hcb : |interpLimit f a b ε - interpRight f a b ε m| < δ)
    (ham : f (interpLeft f a b ε m) ≤ 0)
    (hbm : 0 ≤ f (interpRight f a b ε m)) :
    |f (interpLimit f a b ε)| < ε := by
  have hfa_diff : |f (interpLeft f a b ε m) - f (interpLimit f a b ε)| < ε := by
    have h := hcont (interpLeft_mem_Icc f a b ε hab hm) (by
      rw [Real.dist_eq, abs_sub_comm]; exact hca)
    rwa [Real.dist_eq] at h
  have hfb_diff : |f (interpRight f a b ε m) - f (interpLimit f a b ε)| < ε := by
    have h := hcont (interpRight_mem_Icc f a b ε hab hm) (by
      rw [Real.dist_eq, abs_sub_comm]; exact hcb)
    rwa [Real.dist_eq] at h
  rw [abs_lt] at hfa_diff hfb_diff ⊢
  exact ⟨by linarith, by linarith⟩

/-- Proof of **Theorem 1.1** from **Claim 2.1**: given `a ≤ b`, pointwise continuity of `f` on
`[a, b]` at `c = interpLimit f a b ε`, `f a < 0`, `0 < f b`, and `0 < ε`, there exists `m ≥ 1`
such that either `|f (c_j)| < ε` for some `1 ≤ j ≤ m` or `|f c| < ε`. -/
theorem approx_intermediate_value_from_claim (hab : a ≤ b)
    (hfc : ContinuousWithinAt f (Icc a b) (interpLimit f a b ε))
    (hfa : f a < 0) (hfb : 0 < f b) (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧
      ((∃ j, 1 ≤ j ∧ j ≤ m ∧ |f (interpMid f a b ε j)| < ε) ∨
        |f (interpLimit f a b ε)| < ε) := by
  rw [Metric.continuousWithinAt_iff] at hfc
  obtain ⟨δ, hδ, hcont⟩ := hfc ε hε
  obtain ⟨m, hm, _, _, hca, hcb⟩ := exists_step_within_delta f a b ε hab hδ
  refine ⟨m, hm, ?_⟩
  rcases interpBisection_claim f a b ε hfa hfb hε hm with hsmall | ⟨ham, hbm⟩
  · exact Or.inl hsmall
  · exact Or.inr
      (abs_val_interpLimit_lt_of_endpoint_signs f a b ε hab hm hcont hca hcb ham.le hbm.le)

/-- **Theorem 1.1** (**Approximate Intermediate Value Theorem**, strict endpoint signs): if `a ≤ b`
and `f : ℝ → ℝ` is pointwise continuous on `[a, b]` with `f a < 0 < f b`, then for every `ε > 0`
there exists `x ∈ [a, b]` such that `|f x| < ε`. -/
theorem approx_intermediate_value_strict (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hfa : f a < 0) (hfb : 0 < f b) (hε : 0 < ε) :
    ∃ x ∈ Icc a b, |f x| < ε := by
  have hfc : ContinuousWithinAt f (Icc a b) (interpLimit f a b ε) :=
    hf (interpLimit f a b ε) (interpLimit_mem_Icc f a b ε hab)
  obtain ⟨_, _, hres⟩ := approx_intermediate_value_from_claim f a b ε hab hfc hfa hfb hε
  rcases hres with ⟨j, hj1, _, hj⟩ | hc
  · exact ⟨interpMid f a b ε j, interpMid_mem_Icc f a b ε hab hj1, hj⟩
  · exact ⟨interpLimit f a b ε, interpLimit_mem_Icc f a b ε hab, hc⟩

/-- Disjunctive invariant of interpolating bisection (non-strict endpoint signs): if `f a ≤ 0`,
`0 ≤ f b`, and `0 < ε`, then for every `m ≥ 1`, either there exists `1 ≤ j ≤ m` with
`|f (c_j)| < ε`, or `f (a_m) ≤ 0` and `0 ≤ f (b_m)`. -/
theorem interpBisection_claim_nonStrict (hfa : f a ≤ 0) (hfb : 0 ≤ f b) (hε : 0 < ε)
    {m : ℕ} (hm : 1 ≤ m) :
    (∃ j, 1 ≤ j ∧ j ≤ m ∧ |f (interpMid f a b ε j)| < ε) ∨
      (f (interpLeft f a b ε m) ≤ 0 ∧ 0 ≤ f (interpRight f a b ε m)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    right
    simpa [interpLeft_one, interpRight_one] using And.intro hfa hfb
  | succ k hk ih =>
    rcases ih with ⟨j, hj1, hjk, hj⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨j, hj1, hjk.trans (Nat.le_succ k), hj⟩
    · rcases interpMid_trichotomy f a b ε hε k with hlo | hmid | hhi
      · right
        have hd : interpWeight f a b ε k = 0 :=
          interpWeight_eq_zero_of_lt f a b ε hε hlo
        rw [interpLeft_succ_of_weight_eq_zero f a b ε hk hd,
            interpRight_succ_of_weight_eq_zero f a b ε hk hd]
        exact ⟨by linarith, hb⟩
      · exact Or.inl ⟨k, hk, Nat.le_succ k, hmid⟩
      · right
        have hd : interpWeight f a b ε k = 1 :=
          interpWeight_eq_one_of_gt f a b ε hε hhi
        rw [interpLeft_succ_of_weight_eq_one f a b ε hk hd,
            interpRight_succ_of_weight_eq_one f a b ε hk hd]
        exact ⟨ha, by linarith⟩

/-- Given `a ≤ b`, pointwise continuity of `f` on `[a, b]` at `c = interpLimit f a b ε`,
`f a ≤ 0`, `0 ≤ f b`, and `0 < ε`, there exists `m ≥ 1` such that either `|f (c_j)| < ε` for some
`1 ≤ j ≤ m` or `|f c| < ε`. -/
theorem approx_intermediate_value_from_claim_nonStrict (hab : a ≤ b)
    (hfc : ContinuousWithinAt f (Icc a b) (interpLimit f a b ε))
    (hfa : f a ≤ 0) (hfb : 0 ≤ f b) (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧
      ((∃ j, 1 ≤ j ∧ j ≤ m ∧ |f (interpMid f a b ε j)| < ε) ∨
        |f (interpLimit f a b ε)| < ε) := by
  rw [Metric.continuousWithinAt_iff] at hfc
  obtain ⟨δ, hδ, hcont⟩ := hfc ε hε
  obtain ⟨m, hm, _, _, hca, hcb⟩ := exists_step_within_delta f a b ε hab hδ
  refine ⟨m, hm, ?_⟩
  rcases interpBisection_claim_nonStrict f a b ε hfa hfb hε hm with hsmall | ⟨ham, hbm⟩
  · exact Or.inl hsmall
  · exact Or.inr
      (abs_val_interpLimit_lt_of_endpoint_signs f a b ε hab hm hcont hca hcb ham hbm)

/-- **Approximate Intermediate Value Theorem** (non-strict endpoint signs): if `a ≤ b` and
`f : ℝ → ℝ` is pointwise continuous on `[a, b]` with `f a ≤ 0 ≤ f b`, then for every `ε > 0`
there exists `x ∈ [a, b]` such that `|f x| < ε`. -/
theorem approx_intermediate_value_nonStrict (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hfa : f a ≤ 0) (hfb : 0 ≤ f b) (hε : 0 < ε) :
    ∃ x ∈ Icc a b, |f x| < ε := by
  have hfc : ContinuousWithinAt f (Icc a b) (interpLimit f a b ε) :=
    hf (interpLimit f a b ε) (interpLimit_mem_Icc f a b ε hab)
  obtain ⟨_, _, hres⟩ := approx_intermediate_value_from_claim_nonStrict f a b ε hab hfc hfa hfb hε
  rcases hres with ⟨j, hj1, _, hj⟩ | hc
  · exact ⟨interpMid f a b ε j, interpMid_mem_Icc f a b ε hab hj1, hj⟩
  · exact ⟨interpLimit f a b ε, interpLimit_mem_Icc f a b ε hab, hc⟩

end Algorithm

section ClassicalBisection

variable (f : ℝ → ℝ) (a b : ℝ)

/-- Classical bisection step obtained by replacing the continuous interpolation weight `d_n` with
the discontinuous step weight `d_n = 0` if `f (c_n) < 0` and `d_n = 1` otherwise. -/
noncomputable def classicalBisectionStep (k : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let c := (p.1 + p.2) / 2
  let d : ℝ := if f c < 0 then 0 else 1
  let shift := d * (b - a) / (2 : ℝ) ^ (k + 1)
  (c - shift, p.2 - shift)

/-- Unfolding equation for `classicalBisectionStep`. -/
theorem classicalBisectionStep_def (k : ℕ) (p : ℝ × ℝ) :
    classicalBisectionStep f a b k p =
      ((p.1 + p.2) / 2 - (if f ((p.1 + p.2) / 2) < 0 then (0 : ℝ) else 1) *
          (b - a) / (2 : ℝ) ^ (k + 1),
        p.2 - (if f ((p.1 + p.2) / 2) < 0 then (0 : ℝ) else 1) *
          (b - a) / (2 : ℝ) ^ (k + 1)) := by
  rw [classicalBisectionStep]

/-- `0`-indexed classical bisection interval sequence starting from `(a, b)`. -/
noncomputable def classicalBisectionZero : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | k + 1 => classicalBisectionStep f a b k (classicalBisectionZero k)

@[simp, grind =]
theorem classicalBisectionZero_zero : classicalBisectionZero f a b 0 = (a, b) := by
  rw [classicalBisectionZero]

@[simp, grind =]
theorem classicalBisectionZero_succ (k : ℕ) :
    classicalBisectionZero f a b (k + 1) =
      classicalBisectionStep f a b k (classicalBisectionZero f a b k) := by
  rw [classicalBisectionZero]

/-- `1`-indexed classical bisection interval `(a_n, b_n)` (`a_1 = a`, `b_1 = b`). -/
noncomputable def classicalBisectionInterval (n : ℕ) : ℝ × ℝ :=
  classicalBisectionZero f a b (n - 1)

/-- Unfolding equation for `classicalBisectionInterval`. -/
theorem classicalBisectionInterval_def (n : ℕ) :
    classicalBisectionInterval f a b n = classicalBisectionZero f a b (n - 1) := by
  rw [classicalBisectionInterval]

/-- At `n = 1`, `classicalBisectionInterval` starts at `(a, b)`. -/
@[simp, grind =]
theorem classicalBisectionInterval_one : classicalBisectionInterval f a b 1 = (a, b) := by
  rw [classicalBisectionInterval, Nat.sub_self, classicalBisectionZero_zero]

/-- Exact length formula for classical bisection: for `n ≥ 1`, `b_n - a_n = (b - a) / 2^(n - 1)`. -/
theorem classicalBisectionInterval_length {n : ℕ} (hn : 1 ≤ n) :
    (classicalBisectionInterval f a b n).2 - (classicalBisectionInterval f a b n).1 =
      (b - a) / (2 : ℝ) ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp [classicalBisectionInterval_one]
  | succ k hk ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [classicalBisectionInterval, Nat.add_sub_cancel, classicalBisectionZero_succ,
      classicalBisectionStep] at ih ⊢
    let u := (classicalBisectionZero f a b m).1
    let v := (classicalBisectionZero f a b m).2
    let d : ℝ := if f ((u + v) / 2) < 0 then 0 else 1
    calc
      v - d * (b - a) / 2 ^ (m + 1) - ((u + v) / 2 - d * (b - a) / 2 ^ (m + 1))
          = (v - u) / 2 := by ring
      _ = ((b - a) / (2 : ℝ) ^ m) / 2 := by rw [ih]
      _ = (b - a) / (2 : ℝ) ^ (m + 1) := by rw [div_div, pow_succ]

/-- Classical bisection selects either the right half `[c_n, b_n]` (when `f(c_n) < 0`) or the left
half `[a_n, c_n]` (when `0 ≤ f(c_n)`). -/
theorem classicalBisectionInterval_succ_eq {n : ℕ} (hn : 1 ≤ n) :
    let p := classicalBisectionInterval f a b n
    let c := (p.1 + p.2) / 2
    classicalBisectionInterval f a b (n + 1) =
      if f c < 0 then (c, p.2) else (p.1, c) := by
  have hlen := classicalBisectionInterval_length f a b hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [classicalBisectionInterval, Nat.add_sub_cancel, classicalBisectionZero_succ,
    classicalBisectionStep] at hlen ⊢
  split_ifs with hfc
  · simp
  · ext
    · have hexp : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := pow_succ _ _
      rw [one_mul, hexp, ← div_div, ← hlen]
      ring
    · have hexp : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := pow_succ _ _
      rw [one_mul, hexp, ← div_div, ← hlen]
      ring

end ClassicalBisection

end Papers.arxiv_1701_02227
