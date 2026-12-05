module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ugo Bindini, "Marginals with finite repulsive cost", arXiv:1702.06301v5 (2017-02-21; Can. J. Math.
72 (2020), 373-391, DOI 10.4153/S0008414X18000664), https://arxiv.org/abs/1702.06301v5. Original
paper copyright (c) 2017 Ugo Bindini, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Basic

/-!
# Repulsive Multi-Marginal Optimal Transport: Basic Definitions and Symmetrization

Foundational definitions and preliminary lemmas for multi-marginal optimal transport with identical
marginals and repulsive interaction costs on Euclidean space `ℝ^d` (`EuclideanSpace ℝ (Fin d)`).

## Main declarations

* `IsRepulsiveModulus`: regularity and strict monotonicity predicate for the interaction modulus
  `ω : ℝ → ℝ` on `[0, ∞)` with `ω 0 = 0`, together with `isRepulsiveModulus_def`,
  `isRepulsiveModulus_iff`, and positivity/continuity helpers.
* `repulsiveCost`, `repulsiveCostReal`: extended non-negative and real-valued repulsive pair-sum
  costs `∑_{i < j} (ω (dist (x i) (x j)))⁻¹`, with permutation invariance and bounds away from
  the diagonal.
* `offDiagonalRegion`: the `α`-diagonal region `D_α` of configurations with two distinct points at
  distance `< α`, and finiteness of expected repulsive cost when `P D_α = 0`.
* `concentration`: maximal single-atom mass `μ(ρ) = ⨆ x, ρ {x}` of a measure `ρ`.
* `IsSymmetricMeasure`, `symmetrizeMeasure`: permutation invariance of measures on `Fin N → X`,
  symmetrization `P_sym`, and equality of all one-coordinate marginals of `P_sym` to
  `N⁻¹ • ∑ j, P.map (Function.eval j)`.
* `multiTransportCost`, `symMultiTransportCost`: multi-marginal optimal transport infima with
  identical marginals `ρ`, and equality of the two infima for symmetric measurable costs when
  `1 ≤ N`.
* `insertCoordMeasure`: single-coordinate insertion `Q ⊗_j σ` along `Fin.insertNth j`, its
  marginal formulas, null-set criterion, and symmetry of `∑ j, Q ⊗_j σ` when `Q` is symmetric.

## Source correspondence

`arXiv:1702.06301v5`:

* Section 1 (Equations (2) and (3)): `multiTransportCost`,
  `symMultiTransportCost`, `symMultiTransportCost_eq_multiTransportCost`.
* Section 1 (Definition 1): `IsRepulsiveModulus`, `repulsiveCost`,
  `repulsiveCostReal`.
* Section 1 (Definition 2): `concentration`.
* Section 1 ($D_\alpha$): `offDiagonalRegion`,
  `lintegral_repulsiveCost_lt_top_of_measure_offDiagonalRegion_eq_zero`.
* Section 2 (Lemma 2.1, Equation (5)):
  `IsSymmetricMeasure`, `symmetrizeMeasure`, `map_eval_symmetrizeMeasure`, `insertCoordMeasure`,
  `isSymmetricMeasure_sum_insertCoordMeasure`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_1702_06301

/-! ### Repulsive modulus and repulsive pair-interaction cost -/

/-- A modulus function `ω : ℝ → ℝ` for a repulsive interaction potential is continuous and strictly
increasing on `[0, ∞)`, differentiable on `(0, ∞)`, and satisfies `ω 0 = 0`. -/
def IsRepulsiveModulus (ω : ℝ → ℝ) : Prop :=
  ContinuousOn ω (Set.Ici 0) ∧ StrictMonoOn ω (Set.Ici 0) ∧
    DifferentiableOn ℝ ω (Set.Ioi 0) ∧ ω 0 = 0

theorem isRepulsiveModulus_def (ω : ℝ → ℝ) :
    IsRepulsiveModulus ω ↔
      ContinuousOn ω (Set.Ici 0) ∧ StrictMonoOn ω (Set.Ici 0) ∧
        DifferentiableOn ℝ ω (Set.Ioi 0) ∧ ω 0 = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isRepulsiveModulus_iff (ω : ℝ → ℝ) :
    IsRepulsiveModulus ω ↔
      ContinuousOn ω (Set.Ici 0) ∧ StrictMonoOn ω (Set.Ici 0) ∧
        DifferentiableOn ℝ ω (Set.Ioi 0) ∧ ω 0 = 0 :=
  Iff.rfl

namespace IsRepulsiveModulus

/-- A repulsive modulus takes strictly positive values on `(0, ∞)`. -/
theorem pos_of_pos {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω) {r : ℝ} (hr : 0 < r) :
    0 < ω r := by
  rw [← hω.2.2.2]
  exact hω.2.1 (le_refl 0) (le_of_lt hr) hr

/-- A repulsive modulus takes non-negative values on `[0, ∞)`. -/
theorem nonneg_of_nonneg {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ ω r := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · exact le_of_eq hω.2.2.2.symm
  · exact le_of_lt (hω.pos_of_pos hpos)

/-- A repulsive modulus is continuous on every closed interval `[a, b]` with `0 ≤ a`. -/
theorem continuousOn_Icc {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω) {a b : ℝ} (ha : 0 ≤ a) :
    ContinuousOn ω (Set.Icc a b) :=
  hω.1.mono fun _ hx ↦ le_trans ha hx.1

end IsRepulsiveModulus

/-- The extended non-negative repulsive pair-interaction cost
`∑_{i < j} (ENNReal.ofReal (ω (dist (x i) (x j))))⁻¹` on `Fin N → EuclideanSpace ℝ (Fin d)`. -/
def repulsiveCost {N d : ℕ} (ω : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
    (ENNReal.ofReal (ω (dist (x p.1) (x p.2))))⁻¹

theorem repulsiveCost_def {N d : ℕ} (ω : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    repulsiveCost ω x =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        (ENNReal.ofReal (ω (dist (x p.1) (x p.2))))⁻¹ :=
  rfl

/-- The real-valued repulsive pair-interaction cost
`∑_{i < j} (ω (dist (x i) (x j)))⁻¹` on `Fin N → EuclideanSpace ℝ (Fin d)`. -/
def repulsiveCostReal {N d : ℕ} (ω : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
    (ω (dist (x p.1) (x p.2)))⁻¹

theorem repulsiveCostReal_def {N d : ℕ} (ω : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    repulsiveCostReal ω x =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        (ω (dist (x p.1) (x p.2)))⁻¹ :=
  rfl

private def sortPair {N : ℕ} (σ : Equiv.Perm (Fin N)) (p : Fin N × Fin N) : Fin N × Fin N :=
  if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)

private theorem sortPair_mem_filter_lt {N : ℕ} (σ : Equiv.Perm (Fin N))
    {p : Fin N × Fin N} (hp : p.1 < p.2) :
    (sortPair σ p).1 < (sortPair σ p).2 := by
  unfold sortPair
  split_ifs with h
  · exact h
  · exact lt_of_le_of_ne (not_lt.mp h) (σ.injective.ne (ne_of_gt hp))

private theorem sortPair_injOn {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Set.InjOn (sortPair σ) {p : Fin N × Fin N | p.1 < p.2} := by
  intro p hp q hq heq
  unfold sortPair at heq
  split_ifs at heq with h1 h2 h2
  · exact Prod.ext (σ.injective (congrArg Prod.fst heq)) (σ.injective (congrArg Prod.snd heq))
  · exfalso
    have hp1 : p.1 = q.2 := σ.injective (congrArg Prod.fst heq)
    have hp2 : p.2 = q.1 := σ.injective (congrArg Prod.snd heq)
    have hlt : q.2 < q.1 := hp1 ▸ hp2 ▸ hp
    exact lt_asymm hq hlt
  · exfalso
    have hp1 : p.2 = q.1 := σ.injective (congrArg Prod.fst heq)
    have hp2 : p.1 = q.2 := σ.injective (congrArg Prod.snd heq)
    have hlt : q.2 < q.1 := hp1 ▸ hp2 ▸ hp
    exact lt_asymm hq hlt
  · exact Prod.ext (σ.injective (congrArg Prod.snd heq)) (σ.injective (congrArg Prod.fst heq))

private theorem sortPair_surjOn {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Set.SurjOn (sortPair σ) {p : Fin N × Fin N | p.1 < p.2}
      {q : Fin N × Fin N | q.1 < q.2} := by
  intro q hq
  rcases lt_or_gt_of_ne (σ.symm.injective.ne (ne_of_lt hq)) with hlt | hgt
  · refine ⟨(σ.symm q.1, σ.symm q.2), hlt, ?_⟩
    simp [sortPair, show q.1 < q.2 from hq]
  · refine ⟨(σ.symm q.2, σ.symm q.1), hgt, ?_⟩
    have hnot : ¬ (q.2 < q.1) := not_lt_of_gt hq
    simp [sortPair, hnot]

/-- The repulsive cost `repulsiveCost ω` is invariant under coordinate permutations. -/
theorem repulsiveCost_perm {N d : ℕ} (ω : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (σ : Equiv.Perm (Fin N)) :
    repulsiveCost ω (fun i ↦ x (σ i)) = repulsiveCost ω x := by
  rw [repulsiveCost_def, repulsiveCost_def]
  refine Finset.sum_bij (fun p _ ↦ sortPair σ p) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, sortPair_mem_filter_lt σ hp.2⟩
  · intro p hp q hq heq
    rw [Finset.mem_filter] at hp hq
    exact sortPair_injOn σ hp.2 hq.2 heq
  · intro q hq
    rw [Finset.mem_filter] at hq
    rcases sortPair_surjOn σ hq.2 with ⟨p, hp, rfl⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
  · intro p _
    unfold sortPair
    split_ifs
    · rfl
    · rw [dist_comm]

/-- The real-valued repulsive cost `repulsiveCostReal ω` is invariant under coordinate
permutations. -/
theorem repulsiveCostReal_perm {N d : ℕ} (ω : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (σ : Equiv.Perm (Fin N)) :
    repulsiveCostReal ω (fun i ↦ x (σ i)) = repulsiveCostReal ω x := by
  rw [repulsiveCostReal_def, repulsiveCostReal_def]
  refine Finset.sum_bij (fun p _ ↦ sortPair σ p) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, sortPair_mem_filter_lt σ hp.2⟩
  · intro p hp q hq heq
    rw [Finset.mem_filter] at hp hq
    exact sortPair_injOn σ hp.2 hq.2 heq
  · intro q hq
    rw [Finset.mem_filter] at hq
    rcases sortPair_surjOn σ hq.2 with ⟨p, hp, rfl⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
  · intro p _
    unfold sortPair
    split_ifs
    · rfl
    · rw [dist_comm]

/-- For a repulsive modulus `ω`, the extended repulsive cost `repulsiveCost ω` is measurable. -/
theorem measurable_repulsiveCost {N d : ℕ} {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω) :
    Measurable (repulsiveCost ω : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) := by
  rw [funext (repulsiveCost_def ω)]
  refine Finset.measurable_sum _ fun p _ ↦ ?_
  have hcont_sub : Continuous (fun r : Set.Ici (0 : ℝ) ↦ ENNReal.ofReal (ω r)) :=
    ENNReal.continuous_ofReal.comp hω.1.domRestrict
  have hcont_dist : Continuous (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦
      (⟨dist (x p.1) (x p.2), dist_nonneg⟩ : Set.Ici (0 : ℝ))) :=
    Continuous.subtype_mk ((continuous_apply p.1).dist (continuous_apply p.2)) _
  exact (hcont_sub.comp hcont_dist).measurable.inv

/-- If two distinct coordinates of `x` coincide and `ω` is a repulsive modulus, then
`repulsiveCost ω x = ⊤`. -/
theorem repulsiveCost_eq_top_of_eq {N d : ℕ} {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {i j : Fin N} (hij : i ≠ j) (hx : x i = x j) :
    repulsiveCost ω x = ⊤ := by
  have hmem : (if i < j then (i, j) else (j, i)) ∈
      Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · simp [hlt]
    · simp [not_lt_of_gt hgt, hgt]
  have hterm : (ENNReal.ofReal (ω (dist (x (if i < j then (i, j) else (j, i)).1)
      (x (if i < j then (i, j) else (j, i)).2))))⁻¹ = ⊤ := by
    split_ifs <;> simp [hx, hω.2.2.2]
  rw [eq_top_iff, ← hterm, repulsiveCost_def]
  exact Finset.single_le_sum
    (f := fun p : Fin N × Fin N ↦ (ENNReal.ofReal (ω (dist (x p.1) (x p.2))))⁻¹)
    (fun _ _ ↦ zero_le) hmem

private theorem card_filter_lt_fin (N : ℕ) :
    (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)).card = N.choose 2 := by
  have hbij :
      (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)).card =
        ((Finset.univ : Finset (Fin N)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin N))) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hp.2)⟩
    · intro p hp q hq heq
      rw [Finset.mem_filter] at hp hq
      have hp1 : p.1 ∈ ({q.1, q.2} : Finset (Fin N)) := heq ▸ Finset.mem_insert_self p.1 {p.2}
      have hp2 : p.2 ∈ ({q.1, q.2} : Finset (Fin N)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
      · exfalso
        exact ne_of_lt hp.2 (h1.trans h2.symm)
      · exact Prod.ext h1 h2
      · exfalso
        exact lt_asymm hp.2 (h1 ▸ h2 ▸ hq.2)
      · exfalso
        exact ne_of_lt hp.2 (h1.trans h2.symm)
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- If all distinct pairs of points in `x` are at distance at least `α > 0`, then
`repulsiveCost ω x ≤ N.choose 2 * (ENNReal.ofReal (ω α))⁻¹`. -/
theorem repulsiveCost_le_of_forall_dist_ge {N d : ℕ} {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω)
    {α : ℝ} (hα : 0 < α) {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i j : Fin N, i ≠ j → α ≤ dist (x i) (x j)) :
    repulsiveCost ω x ≤ (N.choose 2 : ℝ≥0∞) * (ENNReal.ofReal (ω α))⁻¹ := by
  rw [repulsiveCost_def]
  calc
    ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        (ENNReal.ofReal (ω (dist (x p.1) (x p.2))))⁻¹
        ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
            (ENNReal.ofReal (ω α))⁻¹ := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rw [Finset.mem_filter] at hp
          have hdist : α ≤ dist (x p.1) (x p.2) := hx p.1 p.2 (ne_of_lt hp.2)
          have hωle : ω α ≤ ω (dist (x p.1) (x p.2)) :=
            hω.2.1.monotoneOn (le_of_lt hα) (le_trans (le_of_lt hα) hdist) hdist
          exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hωle)
    _ = ((Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)).card : ℝ≥0∞) *
          (ENNReal.ofReal (ω α))⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (N.choose 2 : ℝ≥0∞) * (ENNReal.ofReal (ω α))⁻¹ := by
          rw [card_filter_lt_fin]

/-! ### Off-diagonal region `D_α` and finiteness of repulsive cost -/

/-- The `α`-diagonal region `D_α` of `N`-tuples in `ℝ^d` having two distinct coordinates at
distance strictly less than `α`. -/
def offDiagonalRegion (N d : ℕ) (α : ℝ) : Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ i j : Fin N, i ≠ j ∧ dist (x i) (x j) < α}

theorem offDiagonalRegion_def (N d : ℕ) (α : ℝ) :
    offDiagonalRegion N d α = {x | ∃ i j : Fin N, i ≠ j ∧ dist (x i) (x j) < α} :=
  rfl

@[simp, grind =]
theorem mem_offDiagonalRegion_iff {N d : ℕ} {α : ℝ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} :
    x ∈ offDiagonalRegion N d α ↔ ∃ i j : Fin N, i ≠ j ∧ dist (x i) (x j) < α :=
  Iff.rfl

/-- The region `offDiagonalRegion N d α` is open. -/
theorem isOpen_offDiagonalRegion (N d : ℕ) (α : ℝ) :
    IsOpen (offDiagonalRegion N d α) := by
  have heq : offDiagonalRegion N d α =
      ⋃ (i : Fin N) (j : Fin N) (_ : i ≠ j), {x | dist (x i) (x j) < α} := by
    ext x
    simp
  rw [heq]
  refine isOpen_iUnion fun i ↦ isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ ?_
  have hcont : Continuous (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ dist (x i) (x j)) :=
    (continuous_apply i).dist (continuous_apply j)
  exact isOpen_lt hcont continuous_const

/-- The region `offDiagonalRegion N d α` is Borel measurable. -/
theorem measurableSet_offDiagonalRegion (N d : ℕ) (α : ℝ) :
    MeasurableSet (offDiagonalRegion N d α) :=
  (isOpen_offDiagonalRegion N d α).measurableSet

/-- The region `offDiagonalRegion N d α` is invariant under coordinate permutations. -/
theorem preimage_perm_offDiagonalRegion (N d : ℕ) (α : ℝ) (σ : Equiv.Perm (Fin N)) :
    (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ fun i ↦ x (σ i)) ⁻¹'
      offDiagonalRegion N d α = offDiagonalRegion N d α := by
  ext x
  simp only [Set.mem_preimage, mem_offDiagonalRegion_iff]
  constructor
  · rintro ⟨i, j, hij, hlt⟩
    exact ⟨σ i, σ j, σ.injective.ne hij, hlt⟩
  · rintro ⟨i, j, hij, hlt⟩
    refine ⟨σ.symm i, σ.symm j, σ.symm.injective.ne hij, ?_⟩
    simpa only [Equiv.apply_symm_apply] using hlt

/-- If a finite measure `P` gives zero mass to `offDiagonalRegion N d α` for some `α > 0`, then
`repulsiveCost ω` is `P`-integrable (has finite Lebesgue integral). -/
theorem lintegral_repulsiveCost_lt_top_of_measure_offDiagonalRegion_eq_zero
    {N d : ℕ} {ω : ℝ → ℝ} {α : ℝ} {P : Measure (Fin N → EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure P] (hω : IsRepulsiveModulus ω) (hα : 0 < α)
    (hP : P (offDiagonalRegion N d α) = 0) :
    ∫⁻ x, repulsiveCost ω x ∂P < ⊤ := by
  let C : ℝ≥0∞ := (N.choose 2 : ℝ≥0∞) * (ENNReal.ofReal (ω α))⁻¹
  have hae : ∀ᵐ x ∂P, repulsiveCost ω x ≤ C := by
    have hae_not : ∀ᵐ x ∂P, x ∉ offDiagonalRegion N d α := by
      rw [ae_iff]
      convert hP using 2
      ext x
      exact not_not
    filter_upwards [hae_not] with x hx
    refine repulsiveCost_le_of_forall_dist_ge hω hα fun i j hij ↦ ?_
    by_contra hlt
    exact hx ⟨i, j, hij, lt_of_not_ge hlt⟩
  have hC_lt : C < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
      (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (hω.pos_of_pos hα)))
  calc
    ∫⁻ x, repulsiveCost ω x ∂P ≤ ∫⁻ _, C ∂P := lintegral_mono_ae hae
    _ = C * P Set.univ := lintegral_const C
    _ < ⊤ := ENNReal.mul_lt_top hC_lt (measure_lt_top P Set.univ)

/-! ### Concentration of a measure -/

/-- The concentration `μ(ρ) = ⨆ x, ρ {x}` of a measure `ρ`. -/
def concentration {X : Type*} [MeasurableSpace X] (ρ : Measure X) : ℝ≥0∞ :=
  ⨆ x : X, ρ {x}

theorem concentration_def {X : Type*} [MeasurableSpace X] (ρ : Measure X) :
    concentration ρ = ⨆ x : X, ρ {x} :=
  rfl

/-- Every singleton mass `ρ {x}` is bounded above by `concentration ρ`. -/
theorem le_concentration {X : Type*} [MeasurableSpace X] (ρ : Measure X) (x : X) :
    ρ {x} ≤ concentration ρ :=
  le_iSup (fun y : X ↦ ρ {y}) x

/-- The concentration `concentration ρ` is at most `c` if and only if every singleton has measure
at most `c`. -/
theorem concentration_le_iff {X : Type*} [MeasurableSpace X] {ρ : Measure X} {c : ℝ≥0∞} :
    concentration ρ ≤ c ↔ ∀ x : X, ρ {x} ≤ c :=
  iSup_le_iff

/-! ### Symmetric measures and symmetrization -/

/-- A measure `P` on `Fin N → X` is symmetric if it is invariant under every coordinate
permutation. -/
def IsSymmetricMeasure {N : ℕ} {X : Type*} [MeasurableSpace X] (P : Measure (Fin N → X)) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), P.map (fun x i ↦ x (σ i)) = P

theorem isSymmetricMeasure_def {N : ℕ} {X : Type*} [MeasurableSpace X] (P : Measure (Fin N → X)) :
    IsSymmetricMeasure P ↔ ∀ σ : Equiv.Perm (Fin N), P.map (fun x i ↦ x (σ i)) = P :=
  Iff.rfl

@[simp, grind =]
theorem isSymmetricMeasure_iff {N : ℕ} {X : Type*} [MeasurableSpace X] (P : Measure (Fin N → X)) :
    IsSymmetricMeasure P ↔ ∀ σ : Equiv.Perm (Fin N), P.map (fun x i ↦ x (σ i)) = P :=
  Iff.rfl

private theorem measurable_permCoords {N : ℕ} {X : Type*} [MeasurableSpace X]
    (σ : Equiv.Perm (Fin N)) :
    Measurable (fun (x : Fin N → X) (i : Fin N) ↦ x (σ i)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i)

namespace IsSymmetricMeasure

/-- All one-coordinate marginals of a symmetric measure are equal. -/
theorem map_eval_eq {N : ℕ} {X : Type*} [MeasurableSpace X] {P : Measure (Fin N → X)}
    (hP : IsSymmetricMeasure P) (i j : Fin N) :
    P.map (Function.eval i) = P.map (Function.eval j) := by
  let σ : Equiv.Perm (Fin N) := Equiv.swap i j
  calc
    P.map (Function.eval i)
        = (P.map (fun x k ↦ x (σ k))).map (Function.eval i) := by rw [hP σ]
    _ = P.map (Function.eval i ∘ fun x k ↦ x (σ k)) :=
        Measure.map_map (measurable_pi_apply i) (measurable_permCoords σ)
    _ = P.map (Function.eval (σ i)) := rfl
    _ = P.map (Function.eval j) := by simp [σ]

/-- The sum of two symmetric measures is symmetric. -/
theorem add {N : ℕ} {X : Type*} [MeasurableSpace X] {P Q : Measure (Fin N → X)}
    (hP : IsSymmetricMeasure P) (hQ : IsSymmetricMeasure Q) :
    IsSymmetricMeasure (P + Q) := by
  intro σ
  rw [Measure.map_add _ _ (measurable_permCoords σ), hP σ, hQ σ]

/-- A scalar multiple of a symmetric measure is symmetric. -/
theorem smul {N : ℕ} {X : Type*} [MeasurableSpace X] {P : Measure (Fin N → X)}
    (hP : IsSymmetricMeasure P) (c : ℝ≥0∞) :
    IsSymmetricMeasure (c • P) := by
  intro σ
  rw [Measure.map_smul, hP σ]
  exact (measurable_permCoords σ).aemeasurable

/-- A finite sum of symmetric measures is symmetric. -/
theorem finset_sum {N : ℕ} {X : Type*} [MeasurableSpace X] {ι : Type*} (s : Finset ι)
    {P : ι → Measure (Fin N → X)} (hP : ∀ i ∈ s, IsSymmetricMeasure (P i)) :
    IsSymmetricMeasure (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro σ
      simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hP a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))

end IsSymmetricMeasure

/-- The symmetrization `P_sym = (N!)⁻¹ • ∑_{σ ∈ S_N} φ^σ_# P` of a measure `P` on `Fin N → X`. -/
def symmetrizeMeasure {N : ℕ} {X : Type*} [MeasurableSpace X]
    (P : Measure (Fin N → X)) : Measure (Fin N → X) :=
  ((Nat.factorial N : ℝ≥0∞)⁻¹) • ∑ σ : Equiv.Perm (Fin N), P.map (fun x i ↦ x (σ i))

theorem symmetrizeMeasure_def {N : ℕ} {X : Type*} [MeasurableSpace X]
    (P : Measure (Fin N → X)) :
    symmetrizeMeasure P =
      ((Nat.factorial N : ℝ≥0∞)⁻¹) • ∑ σ : Equiv.Perm (Fin N), P.map (fun x i ↦ x (σ i)) :=
  rfl

private theorem finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The symmetrization `symmetrizeMeasure P` is always a symmetric measure. -/
theorem isSymmetricMeasure_symmetrizeMeasure {N : ℕ} {X : Type*} [MeasurableSpace X]
    (P : Measure (Fin N → X)) :
    IsSymmetricMeasure (symmetrizeMeasure P) := by
  intro τ
  rw [symmetrizeMeasure_def, Measure.map_smul]
  · congr 1
    have hmap_sum :
        (∑ σ : Equiv.Perm (Fin N), P.map (fun x i ↦ x (σ i))).map (fun x i ↦ x (τ i)) =
          ∑ σ : Equiv.Perm (Fin N), (P.map (fun x i ↦ x (σ i))).map (fun x i ↦ x (τ i)) := by
      refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
      rw [Finset.sum_insert ha, Measure.map_add _ _ (measurable_permCoords τ), ih,
        Finset.sum_insert ha]
    rw [hmap_sum]
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ ↦ ?_
    rw [Measure.map_map (measurable_permCoords τ) (measurable_permCoords σ)]
    rfl
  · exact (measurable_permCoords τ).aemeasurable

/-- Symmetrization preserves total mass. -/
@[simp, grind =]
theorem symmetrizeMeasure_univ {N : ℕ} {X : Type*} [MeasurableSpace X]
    (P : Measure (Fin N → X)) :
    symmetrizeMeasure P Set.univ = P Set.univ := by
  rw [symmetrizeMeasure_def, smul_apply, smul_eq_mul, finset_sum_measure_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin N), P.map (fun x i ↦ x (σ i)) Set.univ = P Set.univ := by
    intro σ
    rw [Measure.map_apply (measurable_permCoords σ) MeasurableSet.univ, Set.preimage_univ]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]
  have hne0 : (Nat.factorial N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hnetop : (Nat.factorial N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.inv_mul_cancel hne0 hnetop, one_mul]

/-- The symmetrization of a probability measure is a probability measure. -/
instance isProbabilityMeasure_symmetrizeMeasure {N : ℕ} {X : Type*} [MeasurableSpace X]
    (P : Measure (Fin N → X)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (symmetrizeMeasure P) where
  measure_univ := by simp

/-- Symmetrization preserves the measure of any permutation-invariant measurable set. -/
theorem symmetrizeMeasure_measure_of_perm_invariant {N : ℕ} {X : Type*} [MeasurableSpace X]
    (P : Measure (Fin N → X)) {s : Set (Fin N → X)} (hs : MeasurableSet s)
    (hinv : ∀ σ : Equiv.Perm (Fin N), (fun x i ↦ x (σ i)) ⁻¹' s = s) :
    symmetrizeMeasure P s = P s := by
  rw [symmetrizeMeasure_def, smul_apply, smul_eq_mul, finset_sum_measure_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin N), P.map (fun x i ↦ x (σ i)) s = P s := by
    intro σ
    rw [Measure.map_apply (measurable_permCoords σ) hs, hinv σ]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]
  have hne0 : (Nat.factorial N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hnetop : (Nat.factorial N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.inv_mul_cancel hne0 hnetop, one_mul]

/-- Symmetrization preserves the Lebesgue integral of any permutation-invariant measurable
function. -/
theorem lintegral_symmetrizeMeasure_of_perm_invariant {N : ℕ} {X : Type*} [MeasurableSpace X]
    (P : Measure (Fin N → X)) {f : (Fin N → X) → ℝ≥0∞} (hf : Measurable f)
    (hinv : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → X), f (fun i ↦ x (σ i)) = f x) :
    ∫⁻ x, f x ∂symmetrizeMeasure P = ∫⁻ x, f x ∂P := by
  rw [symmetrizeMeasure_def, lintegral_smul_measure]
  have hlint_sum :
      ∫⁻ x, f x ∂∑ σ : Equiv.Perm (Fin N), P.map (fun x i ↦ x (σ i)) =
        ∑ σ : Equiv.Perm (Fin N), ∫⁻ x, f x ∂P.map (fun x i ↦ x (σ i)) := by
    refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
    rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]
  rw [hlint_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin N),
      ∫⁻ x, f x ∂P.map (fun x i ↦ x (σ i)) = ∫⁻ x, f x ∂P := by
    intro σ
    rw [lintegral_map hf (measurable_permCoords σ)]
    exact lintegral_congr (hinv σ)
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
  have hne0 : (Nat.factorial N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hnetop : (Nat.factorial N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.inv_mul_cancel hne0 hnetop, one_mul]

private theorem card_perm_apply_eq {N : ℕ} [NeZero N] (i j : Fin N) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ σ i = j)).card =
      Nat.factorial (N - 1) := by
  have hsame : ∀ k : Fin N,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ σ i = k)).card =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ σ i = i)).card := by
    intro k
    refine Finset.card_bij (fun σ _ ↦ Equiv.swap i k * σ) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      exact ⟨Finset.mem_univ _, by simp [hσ.2]⟩
    · intro σ₁ _ σ₂ _ heq
      exact mul_left_cancel heq
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      refine ⟨Equiv.swap i k * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hσ.2]⟩, ?_⟩
      simp [← mul_assoc]
  have hsum :
      ∑ k : Fin N, (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ σ i = k)).card =
        (Finset.univ : Finset (Equiv.Perm (Fin N))).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext σ
      simp
    · intro k₁ _ k₂ _ hne
      exact Finset.disjoint_left.mpr fun σ h1 h2 ↦ by
        rw [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
  simp only [hsame, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Fintype.card_perm] at hsum
  have hfact : Nat.factorial N = N * Nat.factorial (N - 1) :=
    (Nat.mul_factorial_pred (NeZero.ne N)).symm
  rw [hsame j]
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos N) (hsum.trans hfact)

/-- Every one-coordinate marginal of `symmetrizeMeasure P` is the uniform average
`N⁻¹ • ∑ j, P.map (Function.eval j)` of the marginals of `P`. -/
theorem map_eval_symmetrizeMeasure {N : ℕ} [NeZero N] {X : Type*} [MeasurableSpace X]
    (P : Measure (Fin N → X)) (i : Fin N) :
    (symmetrizeMeasure P).map (Function.eval i) =
      (N : ℝ≥0∞)⁻¹ • ∑ j : Fin N, P.map (Function.eval j) := by
  rw [symmetrizeMeasure_def, Measure.map_smul]
  · have hmap_sum :
        (∑ σ : Equiv.Perm (Fin N), P.map (fun x k ↦ x (σ k))).map (Function.eval i) =
          ∑ σ : Equiv.Perm (Fin N), P.map (Function.eval (σ i)) := by
      have hsplit :
          (∑ σ : Equiv.Perm (Fin N), P.map (fun x k ↦ x (σ k))).map (Function.eval i) =
            ∑ σ : Equiv.Perm (Fin N), (P.map (fun x k ↦ x (σ k))).map (Function.eval i) := by
        refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
        rw [Finset.sum_insert ha, Measure.map_add _ _ (measurable_pi_apply i), ih,
          Finset.sum_insert ha]
      rw [hsplit]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Measure.map_map (measurable_pi_apply i) (measurable_permCoords σ)]
      rfl
    rw [hmap_sum]
    have hfiber :
        ∑ σ : Equiv.Perm (Fin N), P.map (Function.eval (σ i)) =
          ∑ j : Fin N, (Nat.factorial (N - 1) : ℝ≥0∞) • P.map (Function.eval j) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin N) ↦ σ i)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcongr :
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ σ i = j),
              P.map (Function.eval (σ i)) =
            ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ σ i = j),
              P.map (Function.eval j) := by
        refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        rw [Finset.mem_filter] at hσ
        rw [hσ.2]
      rw [hcongr, Finset.sum_const, card_perm_apply_eq i j]
      ext s hs
      simp [nsmul_eq_mul]
    rw [hfiber, ← Finset.smul_sum, smul_smul]
    congr 1
    have hfact : (Nat.factorial N : ℝ≥0∞) = (N : ℝ≥0∞) * (Nat.factorial (N - 1) : ℝ≥0∞) := by
      exact_mod_cast (Nat.mul_factorial_pred (NeZero.ne N)).symm
    rw [hfact, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne N)))
      (Or.inl (ENNReal.natCast_ne_top N)), mul_assoc]
    have hf_ne0 : (Nat.factorial (N - 1) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf_netop : (Nat.factorial (N - 1) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.inv_mul_cancel hf_ne0 hf_netop, mul_one]
  · exact (measurable_pi_apply i).aemeasurable

/-! ### Multi-marginal transport infima -/

/-- The multi-marginal optimal transport cost `C(ρ)` over all probability measures on `Fin N → X`
having all one-coordinate marginals equal to `ρ`. -/
def multiTransportCost {N : ℕ} {X : Type*} [MeasurableSpace X]
    (c : (Fin N → X) → ℝ≥0∞) (ρ : Measure X) : ℝ≥0∞ :=
  ⨅ (P : Measure (Fin N → X)) (_ : IsProbabilityMeasure P)
    (_ : TauCeti.Measure.IsMultiCoupling P (fun _ ↦ ρ)), ∫⁻ x, c x ∂P

theorem multiTransportCost_def {N : ℕ} {X : Type*} [MeasurableSpace X]
    (c : (Fin N → X) → ℝ≥0∞) (ρ : Measure X) :
    multiTransportCost c ρ =
      ⨅ (P : Measure (Fin N → X)) (_ : IsProbabilityMeasure P)
        (_ : TauCeti.Measure.IsMultiCoupling P (fun _ ↦ ρ)), ∫⁻ x, c x ∂P :=
  rfl

/-- The symmetric multi-marginal optimal transport cost over symmetric probability measures on
`Fin N → X` having all one-coordinate marginals equal to `ρ`. -/
def symMultiTransportCost {N : ℕ} {X : Type*} [MeasurableSpace X]
    (c : (Fin N → X) → ℝ≥0∞) (ρ : Measure X) : ℝ≥0∞ :=
  ⨅ (P : Measure (Fin N → X)) (_ : IsProbabilityMeasure P)
    (_ : TauCeti.Measure.IsMultiCoupling P (fun _ ↦ ρ)) (_ : IsSymmetricMeasure P),
    ∫⁻ x, c x ∂P

theorem symMultiTransportCost_def {N : ℕ} {X : Type*} [MeasurableSpace X]
    (c : (Fin N → X) → ℝ≥0∞) (ρ : Measure X) :
    symMultiTransportCost c ρ =
      ⨅ (P : Measure (Fin N → X)) (_ : IsProbabilityMeasure P)
        (_ : TauCeti.Measure.IsMultiCoupling P (fun _ ↦ ρ)) (_ : IsSymmetricMeasure P),
        ∫⁻ x, c x ∂P :=
  rfl

/-- Any symmetric `N`-transport plan with marginals `ρ` bounds `symMultiTransportCost c ρ`
from above. -/
theorem symMultiTransportCost_le_of_isSymmetricMeasure {N : ℕ} {X : Type*} [MeasurableSpace X]
    {c : (Fin N → X) → ℝ≥0∞} {ρ : Measure X} {P : Measure (Fin N → X)}
    [IsProbabilityMeasure P] (hP : TauCeti.Measure.IsMultiCoupling P (fun _ ↦ ρ))
    (hsym : IsSymmetricMeasure P) :
    symMultiTransportCost c ρ ≤ ∫⁻ x, c x ∂P :=
  iInf_le_of_le P <| iInf_le_of_le ‹IsProbabilityMeasure P› <|
    iInf_le_of_le hP <| iInf_le _ hsym

/-- The unconstrained multi-marginal transport cost is at most the symmetric multi-marginal
transport cost. -/
theorem multiTransportCost_le_symMultiTransportCost {N : ℕ} {X : Type*} [MeasurableSpace X]
    (c : (Fin N → X) → ℝ≥0∞) (ρ : Measure X) :
    multiTransportCost c ρ ≤ symMultiTransportCost c ρ :=
  le_iInf fun P ↦ le_iInf fun hP ↦ le_iInf fun hρ ↦ le_iInf fun _ ↦
    iInf_le_of_le P <| iInf_le_of_le hP <| iInf_le _ hρ

/-- For `1 ≤ N` and any permutation-invariant measurable cost `c`, the symmetric multi-marginal
transport cost equals the unconstrained multi-marginal transport cost. -/
theorem symMultiTransportCost_eq_multiTransportCost {N : ℕ} {X : Type*} [MeasurableSpace X]
    (hN : 1 ≤ N) {c : (Fin N → X) → ℝ≥0∞} (hc : Measurable c)
    (hcsym : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → X), c (fun i ↦ x (σ i)) = c x)
    (ρ : Measure X) :
    symMultiTransportCost c ρ = multiTransportCost c ρ := by
  have hne : NeZero N := ⟨by omega⟩
  refine le_antisymm ?_ (multiTransportCost_le_symMultiTransportCost c ρ)
  refine le_iInf fun P ↦ le_iInf fun hP ↦ le_iInf fun hρ ↦ ?_
  have hP_coup : TauCeti.Measure.IsMultiCoupling (symmetrizeMeasure P) (fun _ ↦ ρ) := by
    refine ⟨fun i ↦ ?_⟩
    rw [map_eval_symmetrizeMeasure P i]
    ext s hs
    simp only [hρ.marginal_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_apply,
      smul_eq_mul, nsmul_eq_mul, ← mul_assoc]
    have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
    rw [ENNReal.inv_mul_cancel hN0 hNtop, one_mul]
  calc
    symMultiTransportCost c ρ ≤ ∫⁻ x, c x ∂symmetrizeMeasure P :=
      symMultiTransportCost_le_of_isSymmetricMeasure hP_coup
        (isSymmetricMeasure_symmetrizeMeasure P)
    _ = ∫⁻ x, c x ∂P :=
      lintegral_symmetrizeMeasure_of_perm_invariant P hc hcsym

/-! ### Coordinate insertion `Q ⊗_j σ` -/

/-- The measure `Q ⊗_j σ` on `Fin (N + 1) → X` obtained by inserting a coordinate distributed
according to `σ` at index `j` into `Q`. -/
def insertCoordMeasure {N : ℕ} {X : Type*} [MeasurableSpace X]
    (Q : Measure (Fin N → X)) (j : Fin (N + 1)) (σ : Measure X) :
    Measure (Fin (N + 1) → X) :=
  (Q.prod σ).map (fun p : (Fin N → X) × X ↦ Fin.insertNth (α := fun _ ↦ X) j p.2 p.1)

theorem insertCoordMeasure_def {N : ℕ} {X : Type*} [MeasurableSpace X]
    (Q : Measure (Fin N → X)) (j : Fin (N + 1)) (σ : Measure X) :
    insertCoordMeasure Q j σ =
      (Q.prod σ).map (fun p : (Fin N → X) × X ↦ Fin.insertNth (α := fun _ ↦ X) j p.2 p.1) :=
  rfl

private theorem measurable_insertNth {N : ℕ} {X : Type*} [MeasurableSpace X] (j : Fin (N + 1)) :
    Measurable (fun p : (Fin N → X) × X ↦ Fin.insertNth (α := fun _ ↦ X) j p.2 p.1) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  by_cases hk : k = j
  · subst hk
    simpa using measurable_snd
  · rcases Fin.exists_succAbove_eq hk with ⟨i, rfl⟩
    simp only [Fin.insertNth_apply_succAbove]
    exact (measurable_pi_apply i).comp measurable_fst

/-- Integrating a non-negative measurable function against `insertCoordMeasure Q j σ` reduces to
iterated integration against `σ` and `Q`. -/
theorem lintegral_insertCoordMeasure {N : ℕ} {X : Type*} [MeasurableSpace X]
    (Q : Measure (Fin N → X)) (j : Fin (N + 1)) (σ : Measure X) [SFinite σ]
    {f : (Fin (N + 1) → X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂insertCoordMeasure Q j σ =
      ∫⁻ y, ∫⁻ z, f (Fin.insertNth (α := fun _ ↦ X) j z y) ∂σ ∂Q := by
  rw [insertCoordMeasure_def, lintegral_map hf (measurable_insertNth j)]
  exact lintegral_prod (fun p : (Fin N → X) × X ↦ f (Fin.insertNth (α := fun _ ↦ X) j p.2 p.1))
    (hf.comp (measurable_insertNth j)).aemeasurable

/-- The `j`-th marginal of `insertCoordMeasure Q j σ` is `Q Set.univ • σ`. -/
@[simp, grind =]
theorem map_eval_insertCoordMeasure_same {N : ℕ} {X : Type*} [MeasurableSpace X]
    (Q : Measure (Fin N → X)) (j : Fin (N + 1)) (σ : Measure X) [SFinite σ] :
    (insertCoordMeasure Q j σ).map (Function.eval j) = Q Set.univ • σ := by
  ext s hs
  rw [insertCoordMeasure_def, Measure.map_map (measurable_pi_apply j) (measurable_insertNth j),
    Measure.map_apply ((measurable_pi_apply j).comp (measurable_insertNth j)) hs,
    smul_apply, smul_eq_mul]
  have hpre : ((Function.eval j) ∘
      (fun p : (Fin N → X) × X ↦ Fin.insertNth (α := fun _ ↦ X) j p.2 p.1)) ⁻¹' s =
      Set.univ ×ˢ s := by
    ext p
    simp
  rw [hpre, Measure.prod_prod]

/-- For `i : Fin N`, the `j.succAbove i`-th marginal of `insertCoordMeasure Q j σ` is
`σ Set.univ • Q.map (Function.eval i)`. -/
theorem map_eval_insertCoordMeasure_succAbove {N : ℕ} {X : Type*} [MeasurableSpace X]
    (Q : Measure (Fin N → X)) (j : Fin (N + 1)) (σ : Measure X) [SFinite σ] (i : Fin N) :
    (insertCoordMeasure Q j σ).map (Function.eval (j.succAbove i)) =
      σ Set.univ • Q.map (Function.eval i) := by
  ext s hs
  rw [insertCoordMeasure_def,
    Measure.map_map (measurable_pi_apply (j.succAbove i)) (measurable_insertNth j),
    Measure.map_apply ((measurable_pi_apply (j.succAbove i)).comp (measurable_insertNth j)) hs,
    smul_apply, smul_eq_mul, Measure.map_apply (measurable_pi_apply i) hs, mul_comm]
  have hpre : ((Function.eval (j.succAbove i)) ∘
      (fun p : (Fin N → X) × X ↦ Fin.insertNth (α := fun _ ↦ X) j p.2 p.1)) ⁻¹' s =
      ((Function.eval i) ⁻¹' s) ×ˢ Set.univ := by
    ext p
    simp
  rw [hpre, Measure.prod_prod]

/-- The total mass of `insertCoordMeasure Q j σ` is `Q Set.univ * σ Set.univ`. -/
@[simp, grind =]
theorem insertCoordMeasure_univ {N : ℕ} {X : Type*} [MeasurableSpace X]
    (Q : Measure (Fin N → X)) (j : Fin (N + 1)) (σ : Measure X) [SFinite σ] :
    insertCoordMeasure Q j σ Set.univ = Q Set.univ * σ Set.univ := by
  rw [insertCoordMeasure_def, Measure.map_apply (measurable_insertNth j) MeasurableSet.univ,
    Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod]

/-- If `Q` is concentrated on `A`, `σ` is concentrated on `B`, and `Fin.insertNth j z y ∉ s`
whenever `y ∈ A` and `z ∈ B`, then `insertCoordMeasure Q j σ s = 0`. -/
theorem insertCoordMeasure_measure_eq_zero_of_forall {N : ℕ} {X : Type*} [MeasurableSpace X]
    (Q : Measure (Fin N → X)) (j : Fin (N + 1)) (σ : Measure X) [SFinite σ]
    {A : Set (Fin N → X)} {B : Set X} {s : Set (Fin (N + 1) → X)}
    (hQ : Q Aᶜ = 0) (hσ : σ Bᶜ = 0)
    (hs : ∀ y ∈ A, ∀ z ∈ B, Fin.insertNth (α := fun _ ↦ X) j z y ∉ s) :
    insertCoordMeasure Q j σ s = 0 := by
  have hsub : s ⊆
      ((fun x : Fin (N + 1) → X ↦ Fin.removeNth j x) ⁻¹' toMeasurable Q Aᶜ) ∪
        ((Function.eval j) ⁻¹' toMeasurable σ Bᶜ) := by
    intro x hx
    by_cases hy : Fin.removeNth j x ∈ A
    · right
      refine subset_toMeasurable σ Bᶜ fun hz ↦ ?_
      have hrec : Fin.insertNth (α := fun _ ↦ X) j (x j) (Fin.removeNth j x) = x :=
        Fin.insertNth_self_removeNth j x
      exact hs (Fin.removeNth j x) hy (x j) hz (hrec.symm ▸ hx)
    · exact Or.inl (subset_toMeasurable Q Aᶜ hy)
  have hrem_meas : Measurable (fun x : Fin (N + 1) → X ↦ Fin.removeNth j x) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (j.succAbove i)
  have h1 : insertCoordMeasure Q j σ
      ((fun x : Fin (N + 1) → X ↦ Fin.removeNth j x) ⁻¹' toMeasurable Q Aᶜ) = 0 := by
    rw [insertCoordMeasure_def,
      Measure.map_apply (measurable_insertNth j) (hrem_meas (measurableSet_toMeasurable Q Aᶜ))]
    have hpre : (fun p : (Fin N → X) × X ↦ Fin.insertNth (α := fun _ ↦ X) j p.2 p.1) ⁻¹'
        ((fun x : Fin (N + 1) → X ↦ Fin.removeNth j x) ⁻¹' toMeasurable Q Aᶜ) =
        (toMeasurable Q Aᶜ) ×ˢ Set.univ := by
      ext p
      simp
    rw [hpre, Measure.prod_prod, measure_toMeasurable, hQ, zero_mul]
  have h2 : insertCoordMeasure Q j σ ((Function.eval j) ⁻¹' toMeasurable σ Bᶜ) = 0 := by
    rw [insertCoordMeasure_def, Measure.map_apply (measurable_insertNth j)
      (measurable_pi_apply j (measurableSet_toMeasurable σ Bᶜ))]
    have hpre : (fun p : (Fin N → X) × X ↦ Fin.insertNth (α := fun _ ↦ X) j p.2 p.1) ⁻¹'
        ((Function.eval j) ⁻¹' toMeasurable σ Bᶜ) =
        Set.univ ×ˢ (toMeasurable σ Bᶜ) := by
      ext p
      simp
    rw [hpre, Measure.prod_prod, measure_toMeasurable, hσ, mul_zero]
  exact measure_mono_null hsub (measure_union_null h1 h2)

private theorem exists_succAbove_perm_apply {N : ℕ} (τ : Equiv.Perm (Fin (N + 1)))
    (j : Fin (N + 1)) (i : Fin N) :
    ∃ i' : Fin N, j.succAbove i' = τ ((τ.symm j).succAbove i) := by
  refine Fin.exists_succAbove_eq ?_
  intro h
  exact Fin.succAbove_ne (τ.symm j) i (τ.injective (h.trans (τ.apply_symm_apply j).symm))

private def permSuccAbove {N : ℕ} (τ : Equiv.Perm (Fin (N + 1)))
    (j : Fin (N + 1)) (i : Fin N) : Fin N :=
  Classical.choose (exists_succAbove_perm_apply τ j i)

private theorem succAbove_permSuccAbove {N : ℕ} (τ : Equiv.Perm (Fin (N + 1)))
    (j : Fin (N + 1)) (i : Fin N) :
    j.succAbove (permSuccAbove τ j i) = τ ((τ.symm j).succAbove i) :=
  Classical.choose_spec (exists_succAbove_perm_apply τ j i)

private def restrictPerm {N : ℕ} (τ : Equiv.Perm (Fin (N + 1))) (j : Fin (N + 1)) :
    Equiv.Perm (Fin N) where
  toFun := permSuccAbove τ j
  invFun := permSuccAbove τ.symm (τ.symm j)
  left_inv i := by
    apply Fin.succAbove_right_injective (p := τ.symm j)
    have h1 := succAbove_permSuccAbove τ.symm (τ.symm j) (permSuccAbove τ j i)
    simp only [Equiv.symm_symm, Equiv.apply_symm_apply] at h1
    rw [h1, succAbove_permSuccAbove, Equiv.symm_apply_apply]
  right_inv i' := by
    apply Fin.succAbove_right_injective (p := j)
    have h2 := succAbove_permSuccAbove τ.symm (τ.symm j) i'
    simp only [Equiv.symm_symm, Equiv.apply_symm_apply] at h2
    rw [succAbove_permSuccAbove, h2, Equiv.apply_symm_apply]

private theorem succAbove_restrictPerm {N : ℕ} (τ : Equiv.Perm (Fin (N + 1))) (j : Fin (N + 1))
    (i : Fin N) :
    j.succAbove (restrictPerm τ j i) = τ ((τ.symm j).succAbove i) :=
  succAbove_permSuccAbove τ j i

private theorem insertNth_comp_perm {N : ℕ} {X : Type*} (τ : Equiv.Perm (Fin (N + 1)))
    (j : Fin (N + 1)) (z : X) (y : Fin N → X) :
    (fun k ↦ Fin.insertNth (α := fun _ ↦ X) j z y (τ k)) =
      Fin.insertNth (α := fun _ ↦ X) (τ.symm j) z (fun i ↦ y (restrictPerm τ j i)) := by
  ext k
  by_cases hk : k = τ.symm j
  · subst hk
    simp
  · rcases Fin.exists_succAbove_eq hk with ⟨i, rfl⟩
    rw [← succAbove_restrictPerm, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

/-- If `Q` is a finite symmetric measure on `Fin N → X` and `σ` is a σ-finite measure on `X`, then
`∑ j : Fin (N + 1), insertCoordMeasure Q j σ` is a symmetric measure on `Fin (N + 1) → X`. -/
theorem isSymmetricMeasure_sum_insertCoordMeasure {N : ℕ} {X : Type*} [MeasurableSpace X]
    {Q : Measure (Fin N → X)} [IsFiniteMeasure Q] (hQ : IsSymmetricMeasure Q)
    (σ : Measure X) [SigmaFinite σ] :
    IsSymmetricMeasure (∑ j : Fin (N + 1), insertCoordMeasure Q j σ) := by
  intro τ
  have hmap_sum :
      (∑ j : Fin (N + 1), insertCoordMeasure Q j σ).map (fun x k ↦ x (τ k)) =
        ∑ j : Fin (N + 1), (insertCoordMeasure Q j σ).map (fun x k ↦ x (τ k)) := by
    refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
    rw [Finset.sum_insert ha, Measure.map_add _ _ (measurable_permCoords τ), ih,
      Finset.sum_insert ha]
  rw [hmap_sum]
  have hterm : ∀ j : Fin (N + 1),
      (insertCoordMeasure Q j σ).map (fun x k ↦ x (τ k)) =
        insertCoordMeasure Q (τ.symm j) σ := by
    intro j
    let π := restrictPerm τ j
    have hcomp :
        ((fun x : Fin (N + 1) → X ↦ fun k ↦ x (τ k)) ∘
          (fun p : (Fin N → X) × X ↦ Fin.insertNth (α := fun _ ↦ X) j p.2 p.1)) =
        (fun p : (Fin N → X) × X ↦ Fin.insertNth (α := fun _ ↦ X) (τ.symm j) p.2 p.1) ∘
          Prod.map (fun y i ↦ y (π i)) id := by
      ext ⟨y, z⟩
      exact congrFun (insertNth_comp_perm τ j z y) _
    have hprod_map :
        (Q.prod σ).map (Prod.map (fun y i ↦ y (π i)) id) =
          (Q.map (fun y i ↦ y (π i))).prod σ := by
      have hfin : IsFiniteMeasure (Q.map (fun y i ↦ y (π i))) :=
        Measure.isFiniteMeasure_map Q (fun y i ↦ y (π i))
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      have hpre : Prod.map (fun (y : Fin N → X) (i : Fin N) ↦ y (π i)) id ⁻¹' (s ×ˢ t) =
          ((fun (y : Fin N → X) (i : Fin N) ↦ y (π i)) ⁻¹' s) ×ˢ t := by
        ext ⟨y, z⟩
        simp
      rw [Measure.map_apply ((measurable_permCoords π).prodMap measurable_id) (hs.prod ht),
        hpre, Measure.prod_prod, Measure.map_apply (measurable_permCoords π) hs]
    rw [insertCoordMeasure_def, Measure.map_map (measurable_permCoords τ) (measurable_insertNth j),
      hcomp, ← Measure.map_map (measurable_insertNth (τ.symm j))
        ((measurable_permCoords π).prodMap measurable_id),
      hprod_map, hQ π, insertCoordMeasure_def]
  simp_rw [hterm]
  exact Equiv.sum_comp τ.symm fun j ↦ insertCoordMeasure Q j σ

end Papers.arxiv_1702_06301
