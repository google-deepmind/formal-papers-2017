module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. W. Koczkodaj, J. -P. Magnot, J. Mazurek,
   J. F. Peters, H. Rakhshani, M. Soltys, D. Strzałka, J. Szybowski, A. Tozzi, "On normalization
   of inconsistency indicators in pairwise comparisons", arXiv:1702.07205,
   https://arxiv.org/abs/1702.07205. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Topology.Bornology.Basic
public import Papers.arxiv_1702_07205.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.IsLUB

/-!
# `[0, 1]` Normalization, Multiplicative Maximality, Compactness, and `Kii`

This module formalizes the mathematical results in Sections 2 and 4 of *On normalization of
inconsistency indicators in pairwise comparisons* (`arXiv:1702.07205`):

- **Section 2 (`main.tex:143-149`, eq. (1))**: Lévy's upward zero-one law for conditional
  expectations of event indicators along an increasing filtration (`levy_zero_one_law`).
- **Section 4 boundedness, bornology, and compactness (`main.tex:312-320`)**: upper bounds for
  `[0, 1)` and `log` on `(0, 2]`, the power-set bornology `2^X` (`powerSetBornology`),
  Heine–Borel compactness in `ℝⁿ`, non-compactness of `ℝ`, non-compactness of `[0, 1]` with the
  discrete topology `2^{[0,1]}`, and the formal disproof (`isCompact_Icc_real`) of the literal
  remark in `main.tex:319` asserting that no interval of `ℝ` is compact.
- **Section 4 multiplicative stability & unique maximality of `[0, 1]` (`main.tex:321-335`,
  eq. (6))**: closure of `[0, 1]` under multiplication, `(1 + α)² = 1 + 2α + α² > 1 + α`,
  unique maximality of `[0, 1]` among bounded multiplicatively closed subsets/intervals of
  `[0, ∞)` (`Icc_zero_one_unique_maximal_mul_closed`), plus the disproof
  (`not_all_nontrivial_subintervals_Icc_zero_one_mul_closed`) and exact `sInf I = 0`
  characterization (`nontrivial_subinterval_Icc_zero_one_mul_closed_iff`) repairing the remark
  in `main.tex:334`.
- **Section 4 Koczkodaj indicator `Kii` (`main.tex:291, 341-342, 349, 362-373`, eqs. (7)–(8))**:
  range `[0, 1)` (never attaining `1`, with supremum `1`), consistency characterization, the
  equivalence `1 - min(y/(xz), xz/y) = 1 - exp(-|log(y/(xz))|)`, subadditivity of `1 - exp(-u)`,
  and the `0-1` indicator.
- **Section 4 halving of `[0, ∞)` and normalizing maps (`main.tex:346, 359`)**:
  `(· / 2) '' [0, ∞) = [0, ∞)` and smooth surjections onto `(0, 1)` (logistic, Gompertz,
  `x / (1 + x)`, `1 - exp(-x)`).
-/

public section

namespace Papers.arxiv_1702_07205

open Filter MeasureTheory Set
open scoped Topology

/-! ### Section 2: Lévy's zero-one law (`main.tex:143-149`, eq. (1)) -/

/-- Lévy's upward zero-one law (`main.tex:143-149`, eq. (1)): on a probability space
`(Ω, μ)` with filtration `ℱ`, for any event `s` measurable with respect to `⨆ n, ℱ n`, the
conditional probabilities `E[1_s | ℱ n]` converge almost surely to `1_s`, which takes values in
`{0, 1}`. -/
theorem levy_zero_one_law {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀) {s : Set Ω}
    (hs : MeasurableSet[⨆ n, ℱ n] s) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ (μ[s.indicator (fun _ ↦ (1 : ℝ)) | ℱ n]) ω) atTop
        (𝓝 (s.indicator (fun _ ↦ (1 : ℝ)) ω)) ∧
      (s.indicator (fun _ ↦ (1 : ℝ)) ω = 0 ∨ s.indicator (fun _ ↦ (1 : ℝ)) ω = 1) := by
  have hm_le : (⨆ n, ℱ n) ≤ m₀ := iSup_le fun n ↦ ℱ.le n
  have hs₀ : MeasurableSet[m₀] s := hm_le s hs
  have hint : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hs₀
  have hsm : StronglyMeasurable[⨆ n, ℱ n] (s.indicator (fun _ ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator hs
  filter_upwards [hint.tendsto_ae_condExp hsm] with ω hω
  refine ⟨hω, ?_⟩
  by_cases hmem : ω ∈ s
  · right
    simp [Set.indicator_of_mem hmem]
  · left
    simp [Set.indicator_of_notMem hmem]

/-! ### Section 4: Boundedness, bornology, and compactness (`main.tex:312-320`) -/

/-- The half-open interval `[0, 1)` is bounded above by `1` (`main.tex:313`). -/
theorem Ico_zero_one_bddAbove :
    (∀ x ∈ Set.Ico (0 : ℝ) 1, x < 1) ∧ BddAbove (Set.Ico (0 : ℝ) 1) :=
  ⟨fun _ hx ↦ hx.2, ⟨1, fun _ hx ↦ hx.2.le⟩⟩

/-- On `(0, 2]`, the natural logarithm `log x` is strictly bounded above by `1`
(`main.tex:313`, restricted to the proper domain `(0, 2]` where `log` is defined). -/
theorem log_lt_one_on_Ioc_zero_two {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 2) : Real.log x < 1 := by
  have h2lt : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  calc
    Real.log x ≤ Real.log 2 := Real.log_le_log hx.1 hx.2
    _ < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2lt
    _ = 1 := Real.log_exp 1

/-- The power set `2^X` of any type `X` forms a bornology on `X` covering `X` and stable under
inclusions and finite unions (`main.tex:315-316`). -/
@[instance_reducible]
def powerSetBornology (X : Type*) : Bornology X :=
  Bornology.ofBounded' (Set.univ : Set (Set X))
    (Set.mem_univ ∅)
    (fun _ _ _ _ ↦ Set.mem_univ _)
    (fun _ _ _ _ ↦ Set.mem_univ _)
    (by
      ext x
      simp only [Set.mem_sUnion, Set.mem_univ, true_and, iff_true]
      exact ⟨Set.univ, trivial⟩)

/-- Every subset `s ⊆ X` is bounded in the power-set bornology `2^X` (`main.tex:315-316`). -/
theorem powerSetBornology_isBounded {X : Type*} (s : Set X) :
    @Bornology.IsBounded X (powerSetBornology X) s := by
  rw [Bornology.isBounded_def, powerSetBornology, Bornology.ofBounded'_cobounded]
  exact Set.mem_univ sᶜᶜ

/-- Heine–Borel theorem in `ℝⁿ`: a subset of `EuclideanSpace ℝ (Fin n)` is compact if and only
if it is closed and bounded (`main.tex:319`). -/
theorem isCompact_iff_isClosed_bounded_euclidean (n : ℕ)
    (s : Set (EuclideanSpace ℝ (Fin n))) :
    IsCompact s ↔ IsClosed s ∧ Bornology.IsBounded s :=
  Metric.isCompact_iff_isClosed_bounded

/-- The real line `ℝ` is not compact (`main.tex:319`). -/
theorem not_compactSpace_real : ¬ CompactSpace ℝ := by
  intro h
  have hbdd : Bornology.IsBounded (Set.univ : Set ℝ) :=
    (Metric.isCompact_iff_isClosed_bounded.mp isCompact_univ).2
  rcases hbdd.subset_closedBall (0 : ℝ) with ⟨R, hR⟩
  have hmem : R + 1 ∈ Metric.closedBall (0 : ℝ) R := hR (Set.mem_univ (R + 1))
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
  have habs : R + 1 ≤ |R + 1| := le_abs_self (R + 1)
  linarith

/-- Formal disproof of the literal claim in `main.tex:319` ("any interval of `ℝ¹` is not
compact"): every closed bounded interval `[a, b]` in `ℝ` (and in particular `[0, 1]`) IS
compact in the standard topology on `ℝ`. -/
theorem isCompact_Icc_real (a b : ℝ) : IsCompact (Set.Icc a b) :=
  isCompact_Icc

/-- In particular, the unit interval `[0, 1] ⊆ ℝ` is compact (`main.tex:319`). -/
theorem isCompact_Icc_zero_one : IsCompact (Set.Icc (0 : ℝ) 1) :=
  isCompact_Icc

/-- Non-empty open intervals `(a, b)` in `ℝ` are not compact (`main.tex:319`). -/
theorem not_isCompact_Ioo_real {a b : ℝ} (hab : a < b) : ¬ IsCompact (Set.Ioo a b) := by
  intro hc
  have hcl : IsClosed (Set.Ioo a b) := hc.isClosed
  have hmem : a ∈ closure (Set.Ioo a b) := by
    rw [closure_Ioo hab.ne]
    exact ⟨le_rfl, hab.le⟩
  rw [hcl.closure_eq] at hmem
  exact lt_irrefl a hmem.1

/-- Unbounded half-lines `[a, ∞)` in `ℝ` are not compact (`main.tex:319`). -/
theorem not_isCompact_Ici_real (a : ℝ) : ¬ IsCompact (Set.Ici a) := by
  intro hc
  have hbdd : Bornology.IsBounded (Set.Ici a) := hc.isBounded
  rcases hbdd.subset_closedBall a with ⟨R, hR⟩
  have hmem : a + max R 0 + 1 ∈ Metric.closedBall a R :=
    hR (show a ≤ a + max R 0 + 1 by linarith [le_max_right R 0])
  simp only [Metric.mem_closedBall, Real.dist_eq] at hmem
  have h1 : max R 0 + 1 ≤ |a + max R 0 + 1 - a| := by
    have : a + max R 0 + 1 - a = max R 0 + 1 := by ring
    rw [this]
    exact le_abs_self _
  linarith [le_max_left R 0]

/-- When `X = [0, 1]` is equipped with the discrete topology (whose open sets form the entire
power set `2^X`, represented by `⊥ : TopologicalSpace`), it is not compact because `[0, 1]` is
infinite (`main.tex:319`). -/
theorem not_compactSpace_discrete_Icc_zero_one :
    ¬ @CompactSpace (Set.Icc (0 : ℝ) 1) ⊥ := by
  intro hcompact
  have hdisc : @DiscreteTopology (Set.Icc (0 : ℝ) 1) ⊥ :=
    @DiscreteTopology.mk _ ⊥ rfl
  have hfin : Finite (Set.Icc (0 : ℝ) 1) :=
    @finite_of_compact_of_discrete (Set.Icc (0 : ℝ) 1) ⊥ hcompact hdisc
  have hinj : Function.Injective
      (fun n : ℕ ↦ (⟨1 / ((n : ℝ) + 1), by
        constructor
        · positivity
        · rw [div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) n]⟩ : Set.Icc (0 : ℝ) 1)) := by
    intro m n h
    have hval : (1 : ℝ) / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) := congrArg Subtype.val h
    have hmn : (m : ℝ) + 1 = (n : ℝ) + 1 := by
      have hm : (m : ℝ) + 1 ≠ 0 := by positivity
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm, hn] at hval
      linarith
    exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
  have : Finite ℕ := Finite.of_injective _ hinj
  exact _root_.not_finite ℕ

/-! ### Section 4: Multiplicative stability & unique maximality of `[0, 1]`
(`main.tex:321-335`, eq. (6)) -/

/-- The unit interval `[0, 1]` is closed under multiplication (`main.tex:323`). -/
theorem Icc_zero_one_mul_closed {t u : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    t * u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ht.1 hu.1, by nlinarith [ht.1, ht.2, hu.1, hu.2]⟩

/-- Equation (6) (`main.tex:328-330`): for every `α > 0`,
`(1 + α) * (1 + α) = 1 + 2 * α + α ^ 2 > 1 + α`. -/
theorem one_add_mul_self_gt {α : ℝ} (hα : 0 < α) :
    (1 + α) * (1 + α) = 1 + 2 * α + α ^ 2 ∧ 1 + α < (1 + α) * (1 + α) := by
  refine ⟨by ring, ?_⟩
  nlinarith

/-- For every `α > 0`, the extended interval `[0, 1 + α]` is not closed under multiplication
(`main.tex:326-330`, eq. (6)). -/
theorem not_mul_closed_Icc_zero_one_add {α : ℝ} (hα : 0 < α) :
    ¬ (∀ t ∈ Set.Icc (0 : ℝ) (1 + α), ∀ u ∈ Set.Icc (0 : ℝ) (1 + α),
      t * u ∈ Set.Icc (0 : ℝ) (1 + α)) := by
  intro hclosed
  have hmem : 1 + α ∈ Set.Icc (0 : ℝ) (1 + α) := ⟨by linarith, le_rfl⟩
  have hsq := (hclosed (1 + α) hmem (1 + α) hmem).2
  linarith [(one_add_mul_self_gt hα).2]

/-- Every bounded-above subset `S ⊆ [0, ∞)` closed under multiplication is contained in
`[0, 1]` (`main.tex:326-335`). -/
theorem subset_Icc_zero_one_of_bddAbove_mul_closed {S : Set ℝ}
    (hnonneg : S ⊆ Set.Ici 0) (hbdd : BddAbove S)
    (hmul : ∀ t ∈ S, ∀ u ∈ S, t * u ∈ S) :
    S ⊆ Set.Icc 0 1 := by
  intro x hx
  refine ⟨hnonneg hx, ?_⟩
  by_contra hgt
  push Not at hgt
  have hpow : ∀ n : ℕ, x ^ (n + 1) ∈ S := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ]
      exact hmul _ ih x hx
  rcases hbdd with ⟨M, hM⟩
  have htend : Tendsto (fun n : ℕ ↦ x ^ (n + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hgt).comp (tendsto_add_atTop_nat 1)
  rcases (tendsto_atTop.mp htend (M + 1)).exists with ⟨N, hN⟩
  have hle : x ^ (N + 1) ≤ M := hM (hpow N)
  linarith

/-- Unique maximality of `[0, 1]` (`main.tex:335`): `[0, 1]` is the unique maximal bounded
subset (and unique maximal bounded interval) of `[0, ∞)` closed under multiplication. -/
theorem Icc_zero_one_unique_maximal_mul_closed {S : Set ℝ}
    (hnonneg : S ⊆ Set.Ici 0) (hbdd : BddAbove S)
    (hmul : ∀ t ∈ S, ∀ u ∈ S, t * u ∈ S)
    (hmax : Set.Icc 0 1 ⊆ S) :
    S = Set.Icc 0 1 :=
  Set.Subset.antisymm (subset_Icc_zero_one_of_bddAbove_mul_closed hnonneg hbdd hmul) hmax

/-- Length-maximality formulation of `main.tex:335`: if `[a, b] ⊆ [0, ∞)` is closed under
multiplication with `a ≤ b`, then `b - a ≤ 1`, with equality if and only if `a = 0 ∧ b = 1`. -/
theorem Icc_mul_closed_length_le_one {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hmul : ∀ t ∈ Set.Icc a b, ∀ u ∈ Set.Icc a b, t * u ∈ Set.Icc a b) :
    b - a ≤ 1 ∧ (b - a = 1 ↔ a = 0 ∧ b = 1) := by
  have hsub : Set.Icc a b ⊆ Set.Icc 0 1 :=
    subset_Icc_zero_one_of_bddAbove_mul_closed
      (fun x hx ↦ le_trans ha hx.1)
      ⟨b, fun _ hx ↦ hx.2⟩
      hmul
  have hb1 : b ≤ 1 := (hsub ⟨hab, le_rfl⟩).2
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- Formal disproof of the literal claim in `main.tex:334` ("every non generative subinterval of
`[0, 1]` is also stable under multiplication"): `[1/2, 1]` is a nontrivial closed subinterval of
`[0, 1]` that is NOT closed under multiplication, since `(1/2) * (1/2) = 1/4 ∉ [1/2, 1]`. -/
theorem not_all_nontrivial_subintervals_Icc_zero_one_mul_closed :
    ∃ I : Set ℝ, I ⊆ Set.Icc 0 1 ∧ I.OrdConnected ∧ I.Nontrivial ∧
      ¬ (∀ t ∈ I, ∀ u ∈ I, t * u ∈ I) := by
  refine ⟨Set.Icc (1 / 2 : ℝ) 1, ?_, Set.ordConnected_Icc, ?_, ?_⟩
  · intro x hx
    exact ⟨by linarith [hx.1], hx.2⟩
  · exact ⟨1 / 2, ⟨le_rfl, by norm_num⟩, 1, ⟨by norm_num, le_rfl⟩, by norm_num⟩
  · intro hmul
    have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have hsq := (hmul (1 / 2) hhalf (1 / 2) hhalf).1
    norm_num at hsq

/-- Sharp repair of `main.tex:334`: a nontrivial subinterval `I ⊆ [0, 1]` (modeled as a
nontrivial `OrdConnected` subset of `[0, 1]`) is closed under multiplication if and only if
`sInf I = 0`. -/
theorem nontrivial_subinterval_Icc_zero_one_mul_closed_iff {I : Set ℝ}
    (hsub : I ⊆ Set.Icc 0 1) (hconn : I.OrdConnected) (hnt : I.Nontrivial) :
    (∀ t ∈ I, ∀ u ∈ I, t * u ∈ I) ↔ sInf I = 0 := by
  have hne : I.Nonempty := hnt.nonempty
  have hbddBelow : BddBelow I := ⟨0, fun x hx ↦ (hsub hx).1⟩
  constructor
  · intro hmul
    have hinf_nonneg : 0 ≤ sInf I := le_csInf hne fun x hx ↦ (hsub hx).1
    by_contra hne0
    have hinf_pos : 0 < sInf I := lt_of_le_of_ne hinf_nonneg (Ne.symm hne0)
    rcases hnt with ⟨x, hx, y, hy, hxy⟩
    have hinf_lt_one : sInf I < 1 := by
      rcases lt_or_gt_of_ne hxy with hlt | hlt
      · exact lt_of_le_of_lt (csInf_le hbddBelow hx) (lt_of_lt_of_le hlt (hsub hy).2)
      · exact lt_of_le_of_lt (csInf_le hbddBelow hy) (lt_of_lt_of_le hlt (hsub hx).2)
    have hinf_lt_sqrt : sInf I < Real.sqrt (sInf I) := by
      have hsq : sInf I ^ 2 < sInf I := by nlinarith
      calc
        sInf I = Real.sqrt (sInf I ^ 2) := (Real.sqrt_sq hinf_nonneg).symm
        _ < Real.sqrt (sInf I) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rcases exists_lt_of_csInf_lt hne hinf_lt_sqrt with ⟨z, hz, hz_lt⟩
    have hzz : z * z < sInf I := by
      have hz0 : 0 ≤ z := (hsub hz).1
      calc
        z * z < Real.sqrt (sInf I) * Real.sqrt (sInf I) :=
          mul_lt_mul'' hz_lt hz_lt hz0 hz0
        _ = sInf I := Real.mul_self_sqrt hinf_nonneg
    have hmem : z * z ∈ I := hmul z hz z hz
    linarith [csInf_le hbddBelow hmem]
  · intro hinf t ht u hu
    rcases (hsub ht).1.eq_or_lt with rfl | ht_pos
    · simpa using ht
    rcases (hsub hu).1.eq_or_lt with rfl | hu_pos
    · simpa using hu
    have htu_pos : 0 < t * u := mul_pos ht_pos hu_pos
    have hinf_lt : sInf I < t * u := by linarith
    rcases exists_lt_of_csInf_lt hne hinf_lt with ⟨w, hw, hw_lt⟩
    have htu_le_t : t * u ≤ t := mul_le_of_le_one_right ht_pos.le (hsub hu).2
    exact hconn.out hw ht ⟨hw_lt.le, htu_le_t⟩

/-- Specialization of `nontrivial_subinterval_Icc_zero_one_mul_closed_iff` to closed
subintervals `[a, b] ⊆ [0, 1]` with `a < b`: `[a, b]` is closed under multiplication if and
only if `a = 0`. -/
theorem Icc_subinterval_zero_one_mul_closed_iff {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (∀ t ∈ Set.Icc a b, ∀ u ∈ Set.Icc a b, t * u ∈ Set.Icc a b) ↔ a = 0 := by
  have hsub : Set.Icc a b ⊆ Set.Icc 0 1 := fun x hx ↦ ⟨le_trans ha hx.1, le_trans hx.2 hb⟩
  have hnt : (Set.Icc a b).Nontrivial :=
    ⟨a, ⟨le_rfl, hab.le⟩, b, ⟨hab.le, le_rfl⟩, hab.ne⟩
  rw [nontrivial_subinterval_Icc_zero_one_mul_closed_iff hsub Set.ordConnected_Icc hnt,
    csInf_Icc hab.le]

/-! ### Section 4: Koczkodaj inconsistency indicator `Kii` (`main.tex:291, 341-342, 349, 362-373`)
-/

/-- `Kii(x, y, z) ≥ 0` for all positive triads (`main.tex:341, 349`). -/
theorem kii_nonneg {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 ≤ kii x y z := by
  have hxz : 0 < x * z := mul_pos hx hz
  rcases le_total (x * z) y with hle | hle
  · rw [kii_of_mul_le hx hy hz hle]
    have : x * z / y ≤ 1 := (div_le_one hy).mpr hle
    linarith
  · rw [kii_of_le_mul hx hy hz hle]
    have : y / (x * z) ≤ 1 := (div_le_one hxz).mpr hle
    linarith

/-- `Kii(x, y, z) < 1` strictly for all positive triads: `Kii` can never attain `1`
(`main.tex:342, 349`). -/
theorem kii_lt_one {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    kii x y z < 1 := by
  have hxz : 0 < x * z := mul_pos hx hz
  rcases le_total (x * z) y with hle | hle
  · rw [kii_of_mul_le hx hy hz hle]
    have : 0 < x * z / y := div_pos hxz hy
    linarith
  · rw [kii_of_le_mul hx hy hz hle]
    have : 0 < y / (x * z) := div_pos hy hxz
    linarith

/-- `Kii(x, y, z) ∈ [0, 1)` for every positive triad (`main.tex:342, 349`). -/
theorem kii_mem_Ico {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    kii x y z ∈ Set.Ico 0 1 :=
  ⟨kii_nonneg hx hy hz, kii_lt_one hx hy hz⟩

/-- `Kii(x, y, z) = 0` if and only if the positive triad is consistent (`y = x * z`)
(`main.tex:291, 342`). -/
theorem kii_eq_zero_iff {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    kii x y z = 0 ↔ y = x * z := by
  have hxz : 0 < x * z := mul_pos hx hz
  rcases le_total (x * z) y with hle | hle
  · rw [kii_of_mul_le hx hy hz hle, sub_eq_zero, eq_comm, div_eq_one_iff_eq hy.ne', eq_comm]
  · rw [kii_of_le_mul hx hy hz hle, sub_eq_zero, eq_comm, div_eq_one_iff_eq hxz.ne']

/-- Equivalence of Equations (7) and (8) (`main.tex:364-373`):
`Kii(x, y, z) = 1 - min(y/(x*z), (x*z)/y) = 1 - exp(-|log(y/(x*z))|)` for all `x, y, z > 0`
(with the typographical omission of `z` in `main.tex:371` restored). -/
theorem kii_eq_one_sub_exp_abs_log {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    kii x y z = 1 - Real.exp (-|Real.log (y / (x * z))|) := by
  have hxz : 0 < x * z := mul_pos hx hz
  have hdiv_pos : 0 < y / (x * z) := div_pos hy hxz
  rcases le_total (x * z) y with hle | hle
  · rw [kii_of_mul_le hx hy hz hle]
    have hge1 : 1 ≤ y / (x * z) := (one_le_div hxz).mpr hle
    have hlog_nonneg : 0 ≤ Real.log (y / (x * z)) := Real.log_nonneg hge1
    rw [abs_of_nonneg hlog_nonneg, Real.exp_neg, Real.exp_log hdiv_pos, inv_div]
  · rw [kii_of_le_mul hx hy hz hle]
    have hle1 : y / (x * z) ≤ 1 := (div_le_one hxz).mpr hle
    have hlog_nonpos : Real.log (y / (x * z)) ≤ 0 := Real.log_nonpos hdiv_pos.le hle1
    rw [abs_of_nonpos hlog_nonpos, neg_neg, Real.exp_log hdiv_pos]

/-- Subadditivity of `u ↦ 1 - exp(-u)` on `[0, ∞)`, enabling the triangle inequality for `Kii`. -/
theorem one_sub_exp_neg_add_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    1 - Real.exp (-(u + v)) ≤ (1 - Real.exp (-u)) + (1 - Real.exp (-v)) := by
  have hu' : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hv' : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hprod : 0 ≤ (1 - Real.exp (-u)) * (1 - Real.exp (-v)) :=
    mul_nonneg (by linarith) (by linarith)
  have hexp : Real.exp (-(u + v)) = Real.exp (-u) * Real.exp (-v) := by
    rw [neg_add, Real.exp_add]
  linarith

/-- Although `Kii` never attains `1`, it approaches `1` arbitrarily closely over positive
triads (`main.tex:342, 349`). -/
theorem kii_arbitrarily_close_to_one {ε : ℝ} (hε : 0 < ε) :
    ∃ t : PosTriad, 1 - ε < t.kii ∧ t.kii < 1 := by
  let y : ℝ := max 1 (1 / ε + 1)
  have hy_ge1 : 1 ≤ y := le_max_left _ _
  have hy_pos : 0 < y := lt_of_lt_of_le one_pos hy_ge1
  let t : PosTriad := ⟨1, y, 1, one_pos, hy_pos, one_pos⟩
  refine ⟨t, ?_, ?_⟩
  · rw [PosTriad.kii_eq, kii_of_mul_le t.hx t.hy t.hz (by simpa [t] using hy_ge1)]
    have hgt : 1 / ε < y := by
      have : 1 / ε + 1 ≤ y := le_max_right _ _
      linarith
    have hdiv : 1 / y < ε := by
      rw [div_lt_iff₀ hy_pos]
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    have ht_val : t.x * t.z / t.y = 1 / y := by simp [t]
    rw [ht_val]
    linarith
  · rw [PosTriad.kii_eq]
    exact kii_lt_one t.hx t.hy t.hz

/-- The supremum of `PosTriad.kii` over all positive triads is `1`. -/
theorem sSup_range_posTriad_kii : sSup (Set.range PosTriad.kii) = 1 := by
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    rw [PosTriad.kii_eq]
    exact (kii_lt_one t.hx t.hy t.hz).le
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases kii_arbitrarily_close_to_one hε with ⟨t, ht, _⟩
    have hbdd : BddAbove (Set.range PosTriad.kii) :=
      ⟨1, by rintro _ ⟨s, rfl⟩; rw [PosTriad.kii_eq]; exact (kii_lt_one s.hx s.hy s.hz).le⟩
    have hle : t.kii ≤ sSup (Set.range PosTriad.kii) := le_csSup hbdd ⟨t, rfl⟩
    linarith

/-- The `0-1` indicator takes values in `[0, 1]` and vanishes if and only if the triad is
consistent, attaining the upper bound `1` on inconsistent triads (`main.tex:342`). -/
theorem zeroOneIndicator_properties (t : PosTriad) :
    zeroOneIndicator t ∈ Set.Icc 0 1 ∧
      (zeroOneIndicator t = 0 ↔ t.IsConsistent) ∧
      (zeroOneIndicator t = 1 ↔ ¬ t.IsConsistent) := by
  by_cases h : t.IsConsistent
  · rw [zeroOneIndicator_of_isConsistent h]
    exact ⟨⟨le_rfl, zero_le_one⟩, ⟨fun _ ↦ h, fun _ ↦ rfl⟩,
      ⟨fun h01 ↦ by norm_num at h01, fun hn ↦ (hn h).elim⟩⟩
  · rw [zeroOneIndicator_of_not_isConsistent h]
    exact ⟨⟨zero_le_one, le_rfl⟩, ⟨fun h10 ↦ by norm_num at h10, fun hc ↦ (h hc).elim⟩,
      ⟨fun _ ↦ h, fun _ ↦ rfl⟩⟩

/-- Concrete witness that the `0-1` indicator attains `1` (`main.tex:342`). -/
theorem zeroOneIndicator_attains_one : ∃ t : PosTriad, zeroOneIndicator t = 1 := by
  let t : PosTriad := ⟨1, 2, 1, one_pos, by norm_num, one_pos⟩
  refine ⟨t, zeroOneIndicator_of_not_isConsistent ?_⟩
  rw [PosTriad.isConsistent_iff]
  norm_num [t]

/-! ### Section 4: Halving `[0, ∞)` and normalizing maps onto `(0, 1)` (`main.tex:346, 359`) -/

/-- The first half (halving image) of `[0, ∞)` is still `[0, ∞)` (`main.tex:346`). -/
theorem half_Ici_zero_eq : (fun t : ℝ ↦ t / 2) '' Set.Ici 0 = Set.Ici 0 := by
  ext y
  simp only [Set.mem_image, Set.mem_Ici]
  constructor
  · rintro ⟨t, ht, rfl⟩
    linarith
  · intro hy
    exact ⟨2 * y, by linarith, by ring⟩

/-- The standard logistic (sigmoid) function maps `ℝ` onto `(0, 1)` (`main.tex:359`). -/
theorem logistic_image_univ :
    (fun x : ℝ ↦ (1 + Real.exp (-x))⁻¹) '' Set.univ = Set.Ioo 0 1 := by
  ext y
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioo]
  constructor
  · rintro ⟨x, rfl⟩
    have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
    refine ⟨inv_pos.mpr (by linarith), ?_⟩
    exact inv_lt_one_of_one_lt₀ (by linarith)
  · rintro ⟨hy0, hy1⟩
    refine ⟨-Real.log (y⁻¹ - 1), ?_⟩
    have hpos : 0 < y⁻¹ - 1 := by
      have : 1 < y⁻¹ := one_lt_inv₀ hy0 |>.mpr hy1
      linarith
    rw [neg_neg, Real.exp_log hpos]
    have : 1 + (y⁻¹ - 1) = y⁻¹ := by ring
    rw [this, inv_inv]

/-- The standard Gompertz function `x ↦ exp(-exp(-x))` maps `ℝ` onto `(0, 1)` (`main.tex:359`). -/
theorem gompertz_image_univ :
    (fun x : ℝ ↦ Real.exp (-Real.exp (-x))) '' Set.univ = Set.Ioo 0 1 := by
  ext y
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioo]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
    linarith [Real.exp_pos (-x)]
  · rintro ⟨hy0, hy1⟩
    have hneg_log_pos : 0 < -Real.log y := by
      have := Real.log_neg hy0 hy1
      linarith
    refine ⟨-Real.log (-Real.log y), ?_⟩
    rw [neg_neg, Real.exp_log hneg_log_pos, neg_neg, Real.exp_log hy0]

/-- The rational normalizing map `x ↦ x / (1 + x)` maps `ℝ₊ = (0, ∞)` onto `(0, 1)`
(`main.tex:359`). -/
theorem rationalNormalize_image_Ioi :
    (fun x : ℝ ↦ x / (1 + x)) '' Set.Ioi 0 = Set.Ioo 0 1 := by
  ext y
  simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨div_pos hx (by linarith), ?_⟩
    rw [div_lt_one (by linarith)]
    linarith
  · rintro ⟨hy0, hy1⟩
    refine ⟨y / (1 - y), div_pos hy0 (by linarith), ?_⟩
    have h1y : 1 - y ≠ 0 := by linarith
    field_simp [h1y]
    ring

/-- The exponential normalizing map `x ↦ 1 - exp(-x)` maps `ℝ₊ = (0, ∞)` onto `(0, 1)`
(`main.tex:359`). -/
theorem expNormalize_image_Ioi :
    (fun x : ℝ ↦ 1 - Real.exp (-x)) '' Set.Ioi 0 = Set.Ioo 0 1 := by
  ext y
  simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
    have hexp_lt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hy0, hy1⟩
    have h1y : 0 < 1 - y := by linarith
    refine ⟨-Real.log (1 - y), ?_, ?_⟩
    · have : Real.log (1 - y) < 0 := Real.log_neg h1y (by linarith)
      linarith
    · rw [neg_neg, Real.exp_log h1y]
      ring

end Papers.arxiv_1702_07205
