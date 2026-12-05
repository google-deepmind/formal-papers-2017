module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Pedregosa, Rémi Leblond, Simon
   Lacoste-Julien, "Breaking the Nonsmooth Barrier: A Scalable Parallel Method for Composite
   Optimization", arXiv:1707.06468v3, https://arxiv.org/abs/1707.06468v3. Original paper copyright
   (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_1707_06468.SparseProxSAGA
public import TauCeti.MeasureTheory.MeasurableSpace.Option
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Probability.Independence.Basic

/-!
# Asynchronous Sparse Proximal SAGA Schedule and Sparsity Measure

Formalization of §3.1–3.3 (Algorithm 1, "after read" labeling, and Definition 1 sparsity `Δ`)
of *Breaking the Nonsmooth Barrier: A Scalable Parallel Method for Composite Optimization*
(`arXiv:1707.06468v3`):

* Sparsity constant `sparsityDelta` (`Δ`, §3.3 Definition 1) with `n⁻¹ ≤ Δ ≤ 1` and expected
  restricted-norm bound `avg_normResSq_extSupport_le`, plus coordinate masks `coordMask` and
  Young/Cauchy–Schwarz inner-product bounds (`inner_coordMask_le_young`).
* Timestamped asynchronous execution framework `AsyncSchedule` ("after read" filtration `ℱ`,
  independent uniform index stream `idx`, write-completion mask `xWritten`, memory-source
  timestamps `alphaSrc`, bounded overlap `τ`), together with its probability and conditional
  independence lemmas (`indepFun_idx_of_filtration`).

## Source correspondence

Read against `arXiv:1707.06468v3`:

* §3.3 Definition 1 (`Δ`): `sparsityDelta`, `inv_le_sparsityDelta`, `sparsityDelta_le_one`.
* §3.1–3.2 Algorithm 1: `AsyncSchedule`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_1707_06468

/-! ### Sparsity constant `Δ` and coordinate masks -/

section SparsityAndMasks

/-- Normalized maximum number of times a block appears in the extended supports `T_i`:
`Δ = max_{B ∈ P.parts} |{i : B ∈ T_i}| / n` (and `0` when `P.parts` is empty). -/
def sparsityDelta {n p : ℕ} (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) : ℝ :=
  if h : P.parts.Nonempty then ((P.parts.sup' h fun B ↦ blockCount P g B : ℕ) : ℝ) / n else 0

/-- Defining formula for `sparsityDelta`. -/
theorem sparsityDelta_def {n p : ℕ} (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :
    sparsityDelta P g =
      if h : P.parts.Nonempty then ((P.parts.sup' h fun B ↦ blockCount P g B : ℕ) : ℝ) / n
      else 0 := (rfl)

/-- Formula for `sparsityDelta` when `P.parts` is nonempty. -/
theorem sparsityDelta_of_nonempty {n p : ℕ} {P : Finpartition (Finset.univ : Finset (Fin p))}
    (hP : P.parts.Nonempty) (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :
    sparsityDelta P g = ((P.parts.sup' hP fun B ↦ blockCount P g B : ℕ) : ℝ) / n := by
  rw [sparsityDelta_def, dite_eq_left hP]

/-- Nonnegativity of `sparsityDelta`. -/
theorem sparsityDelta_nonneg {n p : ℕ} (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :
    0 ≤ sparsityDelta P g := by
  rw [sparsityDelta_def]; split_ifs
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Lower bound `n⁻¹ ≤ Δ` when `0 < n`, `0 < p`, and every block appears in some `T_i`. -/
theorem inv_le_sparsityDelta {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hcnt : ∀ B ∈ P.parts, 0 < blockCount P g B) :
    (n : ℝ)⁻¹ ≤ sparsityDelta P g := by
  obtain ⟨B, hB⟩ := P.parts_nonempty (by
    rw [Finset.bot_eq_empty, ← Finset.nonempty_iff_ne_empty]; exact ⟨⟨0, hp⟩, Finset.mem_univ _⟩)
  have hP : P.parts.Nonempty := ⟨B, hB⟩
  rw [sparsityDelta_of_nonempty hP, inv_eq_one_div]
  have h1 : (1 : ℝ) ≤ ((P.parts.sup' hP fun C ↦ blockCount P g C : ℕ) : ℝ) := by
    exact_mod_cast (hcnt B hB).trans_le (Finset.le_sup' (fun C ↦ blockCount P g C) hB)
  exact div_le_div_of_nonneg_right h1 (Nat.cast_pos.2 hn).le

/-- Upper bound `Δ ≤ 1` when `0 < n`. -/
theorem sparsityDelta_le_one {n p : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :
    sparsityDelta P g ≤ 1 := by
  rw [sparsityDelta_def]; split_ifs with hP
  · rw [div_le_one (Nat.cast_pos.2 hn)]
    exact_mod_cast (Finset.sup'_le hP _ fun B _ ↦ blockCount_le P g B)
  · exact zero_le_one

/-- Each block count is bounded by `n * Δ`. -/
theorem blockCount_le_mul_sparsityDelta {n p : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    {B : Finset (Fin p)} (hB : B ∈ P.parts) :
    (blockCount P g B : ℝ) ≤ (n : ℝ) * sparsityDelta P g := by
  have hP : P.parts.Nonempty := ⟨B, hB⟩
  rw [sparsityDelta_of_nonempty hP, mul_div_cancel₀ _ (Nat.cast_pos.2 hn).ne']
  exact_mod_cast Finset.le_sup' (fun C ↦ blockCount P g C) hB

/-- Average restricted squared norm over `T_i` is bounded by `Δ * ‖x‖ ^ 2`. -/
theorem avg_normResSq_extSupport_le {n p : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin p)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, normResSq (extSupport P g i) x ≤
      sparsityDelta P g * ‖x‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hfilt (i : Fin n) : P.parts.filter (· ∈ extSupport P g i) = extSupport P g i := by
    ext B; simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h ↦ extSupport_subset P g i h
  have hpt (i : Fin n) : normResSq (extSupport P g i) x =
      ∑ B ∈ P.parts, if B ∈ extSupport P g i then ‖blockRestrict B x‖ ^ 2 else 0 := by
    rw [normResSq_def, innerRes_def, ← Finset.sum_filter, hfilt i]
    exact Finset.sum_congr rfl fun B _ ↦ real_inner_self_eq_norm_sq _
  have hrewrite : ∑ i : Fin n, normResSq (extSupport P g i) x =
      ∑ B ∈ P.parts, (blockCount P g B : ℝ) * ‖blockRestrict B x‖ ^ 2 := by
    simp_rw [hpt]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [blockCount_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  rw [hrewrite, ← normResSq_parts P x, normResSq_def, innerRes_def]
  have hsum : ∑ B ∈ P.parts, (blockCount P g B : ℝ) * ‖blockRestrict B x‖ ^ 2 ≤
      ∑ B ∈ P.parts, ((n : ℝ) * sparsityDelta P g) * ‖blockRestrict B x‖ ^ 2 :=
    Finset.sum_le_sum fun B hB ↦
      mul_le_mul_of_nonneg_right (blockCount_le_mul_sparsityDelta hn P g hB) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)).trans_eq ?_
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  congr 1; exact Finset.sum_congr rfl fun B _ ↦ (real_inner_self_eq_norm_sq _).symm

/-- Average squared norm of `blockProj (extSupport P g i) x` is bounded by `Δ * ‖x‖ ^ 2`. -/
theorem avg_norm_blockProj_extSupport_sq_le {n p : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin p)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖blockProj (extSupport P g i) x‖ ^ 2 ≤
      sparsityDelta P g * ‖x‖ ^ 2 := by
  simp_rw [← normResSq_eq_norm_blockProj_sq (extSupport_subset P g _)]
  exact avg_normResSq_extSupport_le hn P g x

/-- Coordinate mask `b ↦ if mask b then x b else 0` on `EuclideanSpace ℝ (Fin p)`. -/
def coordMask {p : ℕ} (mask : Fin p → Bool) (x : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun b ↦ if mask b then x b else 0

/-- Defining formula for `coordMask`. -/
theorem coordMask_def {p : ℕ} (mask : Fin p → Bool) (x : EuclideanSpace ℝ (Fin p)) :
    coordMask mask x = WithLp.toLp 2 fun b ↦ if mask b then x b else 0 := (rfl)

/-- Coordinate evaluation of `coordMask`. -/
@[simp] theorem coordMask_apply {p : ℕ} (mask : Fin p → Bool) (x : EuclideanSpace ℝ (Fin p))
    (b : Fin p) : coordMask mask x b = if mask b then x b else 0 := (rfl)

/-- Masking zero gives zero. -/
@[simp] theorem coordMask_zero {p : ℕ} (mask : Fin p → Bool) : coordMask mask 0 = 0 := by
  ext b; simp

/-- Masking distributes over addition. -/
@[simp] theorem coordMask_add {p : ℕ} (mask : Fin p → Bool) (x y : EuclideanSpace ℝ (Fin p)) :
    coordMask mask (x + y) = coordMask mask x + coordMask mask y := by
  ext b; by_cases h : mask b <;> simp [h]

/-- Masking distributes over subtraction. -/
@[simp] theorem coordMask_sub {p : ℕ} (mask : Fin p → Bool) (x y : EuclideanSpace ℝ (Fin p)) :
    coordMask mask (x - y) = coordMask mask x - coordMask mask y := by
  ext b; by_cases h : mask b <;> simp [h]

/-- Masking commutes with scalar multiplication. -/
@[simp] theorem coordMask_smul {p : ℕ} (mask : Fin p → Bool) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : coordMask mask (c • x) = c • coordMask mask x := by
  ext b; by_cases h : mask b <;> simp [h]

/-- Squared Euclidean norm is non-increasing under `coordMask`. -/
theorem norm_coordMask_sq_le {p : ℕ} (mask : Fin p → Bool) (x : EuclideanSpace ℝ (Fin p)) :
    ‖coordMask mask x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum fun b _ ↦ by by_cases h : mask b <;> simp [h, sq_nonneg]

/-- Euclidean norm is non-increasing under `coordMask`. -/
theorem norm_coordMask_le {p : ℕ} (mask : Fin p → Bool) (x : EuclideanSpace ℝ (Fin p)) :
    ‖coordMask mask x‖ ≤ ‖x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (norm_coordMask_sq_le mask x)

/-- `coordMask` preserves block support `blockProj S x = x`. -/
theorem blockProj_coordMask {p : ℕ} {S : Finset (Finset (Fin p))} (mask : Fin p → Bool)
    {x : EuclideanSpace ℝ (Fin p)} (hx : blockProj S x = x) :
    blockProj S (coordMask mask x) = coordMask mask x := by
  rw [blockProj_eq_self_iff] at hx ⊢; intro b hb
  by_cases hm : mask b
  · simp only [coordMask_apply, hm, ↓reduceIte] at hb; exact hx b hb
  · simp [hm] at hb

/-- Coordinatewise Cauchy–Schwarz dominance for two masked vectors when `y` is `S`-supported. -/
theorem inner_coordMask_le_norm_blockProj_mul_norm {p : ℕ}
    {S : Finset (Finset (Fin p))} (m₁ m₂ : Fin p → Bool)
    {x y : EuclideanSpace ℝ (Fin p)} (hy : blockProj S y = y) :
    ⟪coordMask m₁ x, coordMask m₂ y⟫_ℝ ≤ ‖blockProj S x‖ * ‖y‖ := by
  classical
  let u : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun b ↦ if ∃ B ∈ S, b ∈ B then |x b| else 0
  let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun b ↦ |y b|
  have hu_norm : ‖u‖ = ‖blockProj S x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun b _ ↦ by by_cases hb : ∃ B ∈ S, b ∈ B <;> simp [u, hb]
  have hv_norm : ‖v‖ = ‖y‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun b _ ↦ by simp [v]
  have hinner_le : ⟪coordMask m₁ x, coordMask m₂ y⟫_ℝ ≤ ⟪u, v⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct]
    refine Finset.sum_le_sum fun b _ ↦ ?_; simp only [star_trivial]
    by_cases hb : ∃ B ∈ S, b ∈ B
    · have h2 : |coordMask m₁ x b| ≤ |x b| := by by_cases h : m₁ b <;> simp [h]
      have h3 : |coordMask m₂ y b| ≤ |y b| := by by_cases h : m₂ b <;> simp [h]
      calc coordMask m₂ y b * coordMask m₁ x b
          ≤ |coordMask m₂ y b * coordMask m₁ x b| := le_abs_self _
        _ = |coordMask m₂ y b| * |coordMask m₁ x b| := abs_mul _ _
        _ ≤ |y b| * |x b| := mul_le_mul h3 h2 (abs_nonneg _) (abs_nonneg _)
        _ = v b * u b := by simp [u, v, hb]
    · have hy0 : y b = 0 := by_contradiction fun hne ↦ hb (blockProj_eq_self_iff.1 hy b hne)
      have hmy : coordMask m₂ y b = 0 := by by_cases h : m₂ b <;> simp [h, hy0]
      rw [hmy, zero_mul]; exact mul_nonneg (abs_nonneg _) (by simp [u, hb])
  exact hinner_le.trans ((real_inner_le_norm u v).trans_eq (by rw [hu_norm, hv_norm]))

/-- Young-inequality version of `inner_coordMask_le_norm_blockProj_mul_norm` for `0 < c`. -/
theorem inner_coordMask_le_young {p : ℕ} {S : Finset (Finset (Fin p))}
    (m₁ m₂ : Fin p → Bool) {x y : EuclideanSpace ℝ (Fin p)} (hy : blockProj S y = y)
    {c : ℝ} (hc : 0 < c) :
    ⟪coordMask m₁ x, coordMask m₂ y⟫_ℝ ≤
      c / 2 * ‖y‖ ^ 2 + (2 * c)⁻¹ * ‖blockProj S x‖ ^ 2 := by
  have h1 := inner_coordMask_le_norm_blockProj_mul_norm m₁ m₂ (x := x) hy
  have h3 : 2 * c * (‖blockProj S x‖ * ‖y‖) ≤ c ^ 2 * ‖y‖ ^ 2 + ‖blockProj S x‖ ^ 2 := by
    nlinarith [sq_nonneg (c * ‖y‖ - ‖blockProj S x‖)]
  refine h1.trans (le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * c))
  calc 2 * c * (‖blockProj S x‖ * ‖y‖) ≤ c ^ 2 * ‖y‖ ^ 2 + ‖blockProj S x‖ ^ 2 := h3
    _ = 2 * c * (c / 2 * ‖y‖ ^ 2 + (2 * c)⁻¹ * ‖blockProj S x‖ ^ 2) := by field_simp [hc.ne']

end SparsityAndMasks

/-! ### Timestamped asynchronous execution schedule -/

section AsyncScheduleDef

/-- Kinematic timestamped asynchronous execution schedule (Algorithm 1, "after read" labeling)
with maximum overlap delay `τ`. -/
structure AsyncSchedule (Ω : Type*) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (n p τ : ℕ) where
  /-- Filtration indexed by the global "after read" counter `t : ℕ`. -/
  ℱ : MeasureTheory.Filtration ℕ mΩ
  /-- Index sampled uniformly at read counter `t`. -/
  idx : ℕ → Ω → Fin n
  /-- Boolean indicator recording whether step `u`'s write to coordinate `b` completed before read
  `t` started. -/
  xWritten : Ω → ℕ → ℕ → Fin p → Bool
  /-- Timestamp of the iterate `x̂_u` read as the memory gradient source for `(i, b)` at read
  `t`, or `none` if the initial table `α₀ i b` was read. -/
  alphaSrc : Ω → ℕ → Fin n → Fin p → Option ℕ
  /-- Each sampled index is measurable with respect to the ambient σ-algebra. -/
  idx_measurable : ∀ t, Measurable (idx t)
  /-- `idx t` is revealed after step `t` is read, hence is `ℱ (t + 1)`-measurable. -/
  idx_adapted_succ : ∀ t, Measurable[ℱ (t + 1)] (idx t)
  /-- Sampled indices are jointly independent. -/
  idx_iIndepFun : ProbabilityTheory.iIndepFun idx μ
  /-- Each sampled index is uniformly distributed on `Fin n`. -/
  idx_law : ∀ t, μ.map (idx t) = ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))
  /-- Future sampled indices `{k | t ≤ k}` are independent of `ℱ t`. -/
  idx_tail_indep : ∀ t,
    ProbabilityTheory.Indep (TauCeti.Probability.blockSigma idx {k : ℕ | t ≤ k}) (ℱ t) μ
  /-- Coordinate write indicators at time `t` are `ℱ t`-measurable. -/
  xWritten_measurable : ∀ t u b, Measurable[ℱ t] (fun ω ↦ xWritten ω t u b)
  /-- Memory gradient source timestamps at time `t` are `ℱ t`-measurable. -/
  alphaSrc_measurable : ∀ t i b, Measurable[ℱ t] (fun ω ↦ alphaSrc ω t i b)
  /-- Bounded overlap for parameter writes: updates from step `u` are visible by `u + τ + 1`. -/
  xWritten_of_le : ∀ ω t u b, u + τ + 1 ≤ t → xWritten ω t u b = true
  /-- Memory source timestamps strictly precede the current read counter. -/
  alphaSrc_lt : ∀ ω t i b u, alphaSrc ω t i b = some u → u < t
  /-- When `alphaSrc` points to `u`, step `u` updated `i` and no completed write in
  `[u + τ + 1, t - τ - 1]` overwrote `i`. -/
  alphaSrc_eq_some_spec : ∀ ω t i b u, alphaSrc ω t i b = some u →
    idx u ω = i ∧ ∀ v, u + τ + 1 ≤ v → v + τ + 1 ≤ t → idx v ω ≠ i
  /-- When `alphaSrc` is `none`, no completed write in `[0, t - τ - 1]` updated `i`. -/
  alphaSrc_eq_none_spec : ∀ ω t i b, alphaSrc ω t i b = none →
    ∀ v, v + τ + 1 ≤ t → idx v ω ≠ i

namespace AsyncSchedule

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {n p τ : ℕ}

/-- Whenever `0 < n`, `idx_law` forces `μ` to be a probability measure. -/
theorem isProbabilityMeasure_of_pos (sched : AsyncSchedule Ω μ n p τ) (hn : 0 < n) :
    IsProbabilityMeasure μ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨?_⟩
  have h1 := congrArg (fun ν : Measure (Fin n) ↦ ν Set.univ) (sched.idx_law 0)
  rw [Measure.map_apply (sched.idx_measurable 0) MeasurableSet.univ, Set.preimage_univ] at h1
  exact h1.trans measure_univ

/-- Any `AsyncSchedule` measure is finite. -/
theorem isFiniteMeasure (sched : AsyncSchedule Ω μ n p τ) : IsFiniteMeasure μ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty Ω := ⟨fun ω ↦ Fin.elim0 (sched.idx 0 ω)⟩
    rw [Measure.eq_zero_of_isEmpty μ]; infer_instance
  · have := sched.isProbabilityMeasure_of_pos hn; infer_instance

/-- Every past sampled index `idx u` (`u < t`) is `ℱ t`-measurable. -/
theorem idx_measurable_filtration (sched : AsyncSchedule Ω μ n p τ) {u t : ℕ} (hu : u < t) :
    Measurable[sched.ℱ t] (sched.idx u) :=
  (sched.idx_adapted_succ u).mono (sched.ℱ.mono (Nat.succ_le_of_lt hu)) le_rfl

/-- Any `ℱ t`-measurable random variable is independent of any `{k | t ≤ k}`-measurable one. -/
theorem indepFun_of_measurable_filtration (sched : AsyncSchedule Ω μ n p τ) (t : ℕ)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {Z : Ω → α} {W : Ω → β}
    (hZ : Measurable[sched.ℱ t] Z)
    (hW : Measurable[TauCeti.Probability.blockSigma sched.idx {k : ℕ | t ≤ k}] W) :
    ProbabilityTheory.IndepFun Z W μ := by
  rw [ProbabilityTheory.IndepFun_iff_Indep]
  exact ProbabilityTheory.indep_of_indep_of_le (sched.idx_tail_indep t).symm
    hZ.comap_le hW.comap_le

/-- Any `ℱ t`-measurable random variable is independent of `sched.idx t`. -/
theorem indepFun_idx_of_filtration (sched : AsyncSchedule Ω μ n p τ) (t : ℕ)
    {α : Type*} [MeasurableSpace α] {Z : Ω → α} (hZ : Measurable[sched.ℱ t] Z) :
    ProbabilityTheory.IndepFun Z (sched.idx t) μ :=
  sched.indepFun_of_measurable_filtration t hZ
    (TauCeti.Probability.measurable_blockSigma_of_mem (Z := sched.idx) (le_refl t))

end AsyncSchedule

end AsyncScheduleDef

end Papers.arxiv_1707_06468
