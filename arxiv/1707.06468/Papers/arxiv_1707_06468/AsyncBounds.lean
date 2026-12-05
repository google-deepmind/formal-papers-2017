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

public import Papers.arxiv_1707_06468.AsyncIterates

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Asynchronous Sparse Proximal SAGA Delay and Memory Bounds

First-principles proofs of the three asynchronous delay and stale-memory expectation bounds in
Appendix C.2 of *Breaking the Nonsmooth Barrier: A Scalable Parallel Method for Composite
Optimization* (`arXiv:1707.06468v3`):

* Eq. (54) (`eq_1074_bound`):
  `𝔼 ‖x̂_t - x_t‖ ^ 2 ≤ γ ^ 2 * (1 + √Δ * τ) ∑_{u ∈ [t-τ, t)} 𝔼 ‖g_u‖ ^ 2`.
* Eq. (55) (`eq_1075_bound`):
  `𝔼 ⟪g_t, x̂_t - x_t⟫ ≤ (γ √Δ / 2) ∑_{u ∈ [t-τ, t)} 𝔼 ‖g_u‖ ^ 2 + (γ √Δ τ / 2) 𝔼 ‖g_t‖ ^ 2`.
* Eq. (56) (`eq_1080_bound`, repaired to sum over `u ∈ Finset.range t`):
  `𝔼 ‖α̂^t_{i_t} - g_{i_t}(x*)‖ ^ 2` bounded by
  `(2L/n) ∑_{u < t} (1 - 1/n)^{t - 2τ - u - 1} 𝔼 B_f(x̂_u, x*) +`
  `(1 - 1/n)^{t - τ} (1/n) ∑_i ‖α₀ i - g_i(x*)‖ ^ 2`.

## Source correspondence

Read against `arXiv:1707.06468v3`:

* Appendix C.2 Eq. (54): `eq_1074_bound`.
* Appendix C.2 Eq. (55): `eq_1075_bound`.
* Appendix C.2 Eq. (56): `eq_1080_bound`.

## Formalization notes

* Appendix C.2 Eq. (56) starts its sum at `u = 1` instead of `u = 0`; `eq_1080_bound`
  repairs the lower index to `u = 0` (`Finset.range t`), since `x̂_0` can already be written into
  memory during step `0`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_1707_06468

section DelayAndMemoryBounds

private lemma measurable_pi_m {Ω α β : Type*} (m : MeasurableSpace Ω) [MeasurableSpace β]
    {f : Ω → α → β} (hf : ∀ a, Measurable[m] (fun ω ↦ f ω a)) : Measurable[m] f := by
  let _ : MeasurableSpace Ω := m
  exact measurable_pi_iff.2 hf

private lemma measurable_prodMk_m {Ω α β : Type*} (m : MeasurableSpace Ω) [MeasurableSpace α]
    [MeasurableSpace β] {f : Ω → α} {g : Ω → β} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] (fun ω ↦ (f ω, g ω)) :=
  Measurable.prodMk (m := m) hf hg

private lemma integrable_of_finite_factor {Ω D : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [Finite D] [MeasurableSpace D] [MeasurableSingletonClass D]
    {Z : Ω → D} (hZ : Measurable Z) (F : D → ℝ) :
    Integrable (fun ω ↦ F (Z ω)) μ := by
  have : Fintype D := Fintype.ofFinite D
  refine (integrable_const (∑ d : D, ‖F d‖)).mono'
    ((measurable_of_finite F).comp hZ).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  exact Finset.single_le_sum (f := fun d : D ↦ ‖F d‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_univ (Z ω))

private lemma sum_lt_symm (S : Finset ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ u v, f u v = f v u) :
    2 * ∑ u ∈ S, ∑ v ∈ S with u < v, f u v = ∑ u ∈ S, ∑ v ∈ S.erase u, f u v := by
  have hA : ∑ u ∈ S, ∑ v ∈ S.erase u, f u v = ∑ u ∈ S, ∑ v ∈ S, if u ≠ v then f u v else 0 :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [← Finset.sum_filter]; congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
  have hB : ∑ u ∈ S, ∑ v ∈ S, (if v < u then f u v else 0) =
      ∑ u ∈ S, ∑ v ∈ S, (if u < v then f u v else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      split_ifs <;> simp [hf u v]
  rw [hA, Finset.sum_congr rfl fun u _ ↦ Finset.sum_filter _ _, two_mul]
  nth_rw 2 [← hB]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rcases lt_trichotomy u v with h | h | h
  · simp [h, h.ne, not_lt.2 h.le]
  · subst h; simp
  · simp [h, h.ne', not_lt.2 h.le]

section DelayHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {n p τ : ℕ}
  (sched : AsyncSchedule Ω μ n p τ)
  (P : Finpartition (Finset.univ : Finset (Fin p)))
  (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
  (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal)
  (γ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin p)) (α₀ : Fin n → EuclideanSpace ℝ (Fin p))

private lemma expectation_blockProj_asyncGradMapping_sq_le
    (hn : 0 < n) {u v : ℕ} (huv : u < v) :
    ∫ ω, ‖blockProj (extSupport P g (sched.idx v ω))
        (asyncGradMapping sched P g hBlock γ x₀ α₀ ω u)‖ ^ 2 ∂μ ≤
      sparsityDelta P g *
        ∫ ω, ‖asyncGradMapping sched P g hBlock γ x₀ α₀ ω u‖ ^ 2 ∂μ := by
  have := sched.isFiniteMeasure
  let Z : Ω → AsyncHistoryCode n p u × Fin n :=
    fun ω ↦ (asyncHistoryCode sched u ω, sched.idx u ω)
  have hZ : Measurable[sched.ℱ v] Z :=
    (measurable_prodMk_m (sched.ℱ (u + 1))
      ((asyncHistoryCode_measurable sched u).mono (sched.ℱ.mono (Nat.le_succ u)) le_rfl)
      (sched.idx_adapted_succ u)).mono (sched.ℱ.mono (Nat.succ_le_of_lt huv)) le_rfl
  let Φ : AsyncHistoryCode n p u × Fin n → Fin n → ℝ := fun q j ↦
    let pre := evalAsyncHistory hn P g hBlock γ x₀ α₀ u q.1
    let gm := sparseGradMapping P g hBlock γ q.2 pre.1
      (sparseGradEst P g q.2 pre.1 pre.2.1)
    ‖blockProj (extSupport P g j) gm‖ ^ 2
  have h_lhs : (fun ω ↦ ‖blockProj (extSupport P g (sched.idx v ω))
      (asyncGradMapping sched P g hBlock γ x₀ α₀ ω u)‖ ^ 2) =
      fun ω ↦ Φ (Z ω) (sched.idx v ω) := by
    ext ω
    simp [Φ, Z, asyncGradMapping_apply, asyncGradEst_apply, evalAsyncHistory_asyncHistoryCode]
  rw [h_lhs, (integral_comp_idx_of_finite sched v hZ Φ).2]
  have h_int_avg : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Φ (Z ω) i) μ :=
    integrable_of_finite_factor (hZ.mono (sched.ℱ.le v) le_rfl)
      (fun q ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Φ q i)
  have h_int_gm : Integrable (fun ω ↦
      sparsityDelta P g * ‖asyncGradMapping sched P g hBlock γ x₀ α₀ ω u‖ ^ 2) μ :=
    (integrable_comp_asyncPost sched P g hBlock γ x₀ α₀
      (fun _ _ _ gm _ ↦ ‖gm‖ ^ 2) u).const_mul (sparsityDelta P g)
  refine (integral_mono h_int_avg h_int_gm fun ω ↦ ?_).trans_eq (integral_const_mul _ _)
  have h_gm : (let pre := evalAsyncHistory hn P g hBlock γ x₀ α₀ u (Z ω).1
      sparseGradMapping P g hBlock γ (Z ω).2 pre.1
        (sparseGradEst P g (Z ω).2 pre.1 pre.2.1)) =
      asyncGradMapping sched P g hBlock γ x₀ α₀ ω u := by
    simp [Z, asyncGradMapping_apply, asyncGradEst_apply, evalAsyncHistory_asyncHistoryCode]
  dsimp only [Φ]; rw [h_gm]
  exact avg_norm_blockProj_extSupport_sq_le hn P g _

private lemma asyncGradMapping_zero_of_delta_zero (hn : 0 < n)
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    (hα₀ : ∀ i : Fin n, blockProj (extSupport P g i) (α₀ i) = α₀ i)
    (hΔ : sparsityDelta P g = 0) (ω : Ω) (u : ℕ) :
    asyncGradMapping sched P g hBlock γ x₀ α₀ ω u = 0 := by
  by_cases hP : P.parts.Nonempty
  · rw [sparsityDelta_of_nonempty hP, div_eq_zero_iff] at hΔ
    have hsup0 : P.parts.sup' hP (fun B ↦ blockCount P g B) = 0 :=
      Nat.cast_eq_zero.1 (hΔ.resolve_right (Nat.cast_pos.2 hn).ne')
    have hT_empty : extSupport P g (sched.idx u ω) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro B hBT
      have hcnt_pos := (blockCount_pos_iff P g B).2 ⟨sched.idx u ω, hBT⟩
      have hle := Finset.le_sup' (fun C ↦ blockCount P g C) (extSupport_subset P g _ hBT)
      omega
    have hproj := blockProj_asyncGradMapping sched P g hBlock γ x₀ α₀ hprop hlsc hconv hα₀ ω u
    rw [hT_empty] at hproj; rw [← hproj]; ext b; simp
  · have hp0 : p = 0 := by_contradiction fun hp_ne ↦ hP <| P.parts_nonempty <| by
      rw [Finset.bot_eq_empty, ← Finset.nonempty_iff_ne_empty]
      exact ⟨⟨0, Nat.pos_of_ne_zero hp_ne⟩, Finset.mem_univ _⟩
    subst hp0; ext b; exact Fin.elim0 b

private lemma measurable_coordMask_xWritten (t u : ℕ) :
    Measurable (fun ω ↦ coordMask (fun b ↦ !sched.xWritten ω t u b)
      (asyncGradMapping sched P g hBlock γ x₀ α₀ ω u)) := by
  have h_xw : Measurable (fun ω b ↦ !sched.xWritten ω t u b) :=
    measurable_pi_iff.2 fun b ↦ Measurable.of_discrete.comp
      ((sched.xWritten_measurable t u b).mono (sched.ℱ.le t) le_rfl)
  have h_gm : Measurable (fun ω ↦ asyncGradMapping sched P g hBlock γ x₀ α₀ ω u) :=
    (asyncGradMapping_measurable sched P g hBlock γ x₀ α₀ u).mono (sched.ℱ.le (u + 1)) le_rfl
  have heq : (fun ω ↦ coordMask (fun b ↦ !sched.xWritten ω t u b)
      (asyncGradMapping sched P g hBlock γ x₀ α₀ ω u)) =
      WithLp.toLp 2 ∘ fun ω b ↦ if !sched.xWritten ω t u b then
        asyncGradMapping sched P g hBlock γ x₀ α₀ ω u b else 0 := by
    ext ω b; simp
  rw [heq]; refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun b ↦ ?_)
  exact Measurable.ite ((measurable_pi_apply b).comp h_xw (measurableSet_singleton true))
    ((measurable_pi_apply b).comp ((WithLp.measurable_ofLp 2 _).comp h_gm)) measurable_const

private lemma integrable_inner_coordMask_gm {u v : ℕ} {m₁ m₂ : Ω → Fin p → Bool}
    (hm₁ : Measurable (fun ω ↦ coordMask (m₁ ω) (asyncGradMapping sched P g hBlock γ x₀ α₀ ω u)))
    (hm₂ : Measurable (fun ω ↦ coordMask (m₂ ω) (asyncGradMapping sched P g hBlock γ x₀ α₀ ω v))) :
    Integrable (fun ω ↦ ⟪coordMask (m₁ ω) (asyncGradMapping sched P g hBlock γ x₀ α₀ ω u),
      coordMask (m₂ ω) (asyncGradMapping sched P g hBlock γ x₀ α₀ ω v)⟫_ℝ) μ := by
  have h_dom : Integrable (fun ω ↦
      ‖asyncGradMapping sched P g hBlock γ x₀ α₀ ω u‖ ^ 2 +
      ‖asyncGradMapping sched P g hBlock γ x₀ α₀ ω v‖ ^ 2) μ :=
    (integrable_comp_asyncPost sched P g hBlock γ x₀ α₀ (fun _ _ _ gm _ ↦ ‖gm‖ ^ 2) u).add
      (integrable_comp_asyncPost sched P g hBlock γ x₀ α₀ (fun _ _ _ gm _ ↦ ‖gm‖ ^ 2) v)
  refine h_dom.mono' (continuous_inner.measurable.comp (hm₁.prodMk hm₂)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |⟪coordMask (m₁ ω) _, coordMask (m₂ ω) _⟫_ℝ|
      ≤ ‖coordMask (m₁ ω) _‖ * ‖coordMask (m₂ ω) _‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖asyncGradMapping sched P g hBlock γ x₀ α₀ ω u‖ *
          ‖asyncGradMapping sched P g hBlock γ x₀ α₀ ω v‖ :=
      mul_le_mul (norm_coordMask_le _ _) (norm_coordMask_le _ _) (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖asyncGradMapping sched P g hBlock γ x₀ α₀ ω u‖ ^ 2 +
          ‖asyncGradMapping sched P g hBlock γ x₀ α₀ ω v‖ ^ 2 := by
      nlinarith [sq_nonneg (‖asyncGradMapping sched P g hBlock γ x₀ α₀ ω u‖ -
        ‖asyncGradMapping sched P g hBlock γ x₀ α₀ ω v‖)]

private lemma expectation_inner_coordMask_le (hn : 0 < n)
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    (hα₀ : ∀ i : Fin n, blockProj (extSupport P g i) (α₀ i) = α₀ i)
    (hΔ_pos : 0 < sparsityDelta P g) {u v : ℕ} (huv : u < v) {m₁ m₂ : Ω → Fin p → Bool}
    (hint : Integrable (fun ω ↦ ⟪coordMask (m₁ ω) (asyncGradMapping sched P g hBlock γ x₀ α₀ ω u),
      coordMask (m₂ ω) (asyncGradMapping sched P g hBlock γ x₀ α₀ ω v)⟫_ℝ) μ) :
    ∫ ω, ⟪coordMask (m₁ ω) (asyncGradMapping sched P g hBlock γ x₀ α₀ ω u),
        coordMask (m₂ ω) (asyncGradMapping sched P g hBlock γ x₀ α₀ ω v)⟫_ℝ ∂μ ≤
      Real.sqrt (sparsityDelta P g) / 2 *
          ∫ ω, ‖asyncGradMapping sched P g hBlock γ x₀ α₀ ω v‖ ^ 2 ∂μ +
        Real.sqrt (sparsityDelta P g) / 2 *
          ∫ ω, ‖asyncGradMapping sched P g hBlock γ x₀ α₀ ω u‖ ^ 2 ∂μ := by
  have := sched.isFiniteMeasure
  have hsqrt_pos : 0 < Real.sqrt (sparsityDelta P g) := Real.sqrt_pos.2 hΔ_pos
  have hpt (ω : Ω) : ⟪coordMask (m₁ ω) (asyncGradMapping sched P g hBlock γ x₀ α₀ ω u),
      coordMask (m₂ ω) (asyncGradMapping sched P g hBlock γ x₀ α₀ ω v)⟫_ℝ ≤
      Real.sqrt (sparsityDelta P g) / 2 * ‖asyncGradMapping sched P g hBlock γ x₀ α₀ ω v‖ ^ 2 +
        (2 * Real.sqrt (sparsityDelta P g))⁻¹ *
          ‖blockProj (extSupport P g (sched.idx v ω))
            (asyncGradMapping sched P g hBlock γ x₀ α₀ ω u)‖ ^ 2 :=
    inner_coordMask_le_young _ _
      (blockProj_asyncGradMapping sched P g hBlock γ x₀ α₀ hprop hlsc hconv hα₀ ω v) hsqrt_pos
  have hint_g : Integrable (fun ω ↦ ‖asyncGradMapping sched P g hBlock γ x₀ α₀ ω v‖ ^ 2) μ :=
    integrable_comp_asyncPost sched P g hBlock γ x₀ α₀ (fun _ _ _ gm _ ↦ ‖gm‖ ^ 2) v
  have hint_proj : Integrable (fun ω ↦
      ‖blockProj (extSupport P g (sched.idx v ω))
        (asyncGradMapping sched P g hBlock γ x₀ α₀ ω u)‖ ^ 2) μ := by
    let Φ : (AsyncHistoryCode n p u × Fin n) × Fin n → ℝ := fun q ↦
      let pre := evalAsyncHistory hn P g hBlock γ x₀ α₀ u q.1.1
      let gm := sparseGradMapping P g hBlock γ q.1.2 pre.1
        (sparseGradEst P g q.1.2 pre.1 pre.2.1)
      ‖blockProj (extSupport P g q.2) gm‖ ^ 2
    have hZ : Measurable (fun ω ↦ ((asyncHistoryCode sched u ω, sched.idx u ω), sched.idx v ω)) :=
      (((asyncHistoryCode_measurable sched u).mono (sched.ℱ.le u) le_rfl).prodMk
        (sched.idx_measurable u)).prodMk (sched.idx_measurable v)
    simpa [Φ, asyncGradMapping_apply, asyncGradEst_apply, evalAsyncHistory_asyncHistoryCode] using
      integrable_of_finite_factor hZ Φ
  have h_int := (integral_mono hint ((hint_g.const_mul _).add (hint_proj.const_mul _)) hpt).trans_eq
    (integral_add (hint_g.const_mul _) (hint_proj.const_mul _))
  rw [integral_const_mul, integral_const_mul] at h_int
  have hproj_exp := expectation_blockProj_asyncGradMapping_sq_le sched P g hBlock γ x₀ α₀ hn huv
  have hcoeff : (2 * Real.sqrt (sparsityDelta P g))⁻¹ * sparsityDelta P g =
      Real.sqrt (sparsityDelta P g) / 2 := by
    have hsq : Real.sqrt (sparsityDelta P g) * Real.sqrt (sparsityDelta P g) = sparsityDelta P g :=
      Real.mul_self_sqrt (sparsityDelta_nonneg P g)
    field_simp [hsqrt_pos.ne']; linarith
  have hmul := mul_le_mul_of_nonneg_left hproj_exp
    (by positivity : 0 ≤ (2 * Real.sqrt (sparsityDelta P g))⁻¹)
  rw [← mul_assoc, hcoeff] at hmul
  exact h_int.trans (add_le_add_right hmul _)

end DelayHelpers

/-- **Appendix C.2 Eq. (54).** Second moment of discrepancy `x̂_t - x_t` bounded in terms of past
gradient mappings over the delay window `Finset.Ico (t - τ) t`. -/
theorem eq_1074_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {n p τ : ℕ}
    (sched : AsyncSchedule Ω μ n p τ)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin p)) (α₀ : Fin n → EuclideanSpace ℝ (Fin p))
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    (hα₀ : ∀ i : Fin n, blockProj (extSupport P g i) (α₀ i) = α₀ i)
    (t : ℕ) :
    ∫ ω, ‖asyncReadIterate sched P g hBlock γ x₀ α₀ ω t -
        asyncVirtualIterate sched P g hBlock γ x₀ α₀ ω t‖ ^ 2 ∂μ ≤
      (γ : ℝ) ^ 2 * (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ)) *
        ∑ u ∈ Finset.Ico (t - τ) t,
          ∫ ω, ‖asyncGradMapping sched P g hBlock γ x₀ α₀ ω u‖ ^ 2 ∂μ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty Ω := ⟨fun ω ↦ Fin.elim0 (sched.idx 0 ω)⟩; simp [Measure.eq_zero_of_isEmpty μ]
  · let S := Finset.Ico (t - τ) t
    let gm := asyncGradMapping sched P g hBlock γ x₀ α₀
    let w_u := fun u ω ↦ coordMask (fun b ↦ !sched.xWritten ω t u b) (gm ω u)
    have hdiff (ω : Ω) :
        ‖asyncReadIterate sched P g hBlock γ x₀ α₀ ω t -
            asyncVirtualIterate sched P g hBlock γ x₀ α₀ ω t‖ ^ 2 =
          (γ : ℝ) ^ 2 * ‖∑ u ∈ S, w_u u ω‖ ^ 2 := by
      rw [asyncReadIterate_sub_virtualIterate, norm_smul, Real.norm_of_nonneg γ.coe_nonneg, mul_pow]
    simp_rw [hdiff]; rw [integral_const_mul]
    rcases (sparsityDelta_nonneg P g).eq_or_lt with hΔ0 | hΔ_pos
    · have hzero := asyncGradMapping_zero_of_delta_zero sched P g hBlock γ x₀ α₀ hn
        hprop hlsc hconv hα₀ hΔ0.symm
      simp [w_u, gm, hzero]
    · have hsqrt_nn : 0 ≤ Real.sqrt (sparsityDelta P g) := Real.sqrt_nonneg _
      have hint_w (u : ℕ) : Integrable (fun ω ↦ ‖w_u u ω‖ ^ 2) μ := by
        have h_cm := measurable_coordMask_xWritten sched P g hBlock γ x₀ α₀ t u
        refine (integrable_comp_asyncPost sched P g hBlock γ x₀ α₀
          (fun _ _ _ g_m _ ↦ ‖g_m‖ ^ 2) u).mono' (h_cm.norm.pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact norm_coordMask_sq_le _ _
      have hint_pair (u v : ℕ) : Integrable (fun ω ↦ ⟪w_u u ω, w_u v ω⟫_ℝ) μ :=
        integrable_inner_coordMask_gm sched P g hBlock γ x₀ α₀
          (measurable_coordMask_xWritten sched P g hBlock γ x₀ α₀ t u)
          (measurable_coordMask_xWritten sched P g hBlock γ x₀ α₀ t v)
      have hint_g (u : ℕ) : Integrable (fun ω ↦ ‖gm ω u‖ ^ 2) μ :=
        integrable_comp_asyncPost sched P g hBlock γ x₀ α₀ (fun _ _ _ g_m _ ↦ ‖g_m‖ ^ 2) u
      have hexpand (ω : Ω) : ‖∑ u ∈ S, w_u u ω‖ ^ 2 =
          ∑ u ∈ S, ‖w_u u ω‖ ^ 2 + 2 * ∑ u ∈ S, ∑ v ∈ S with u < v, ⟪w_u u ω, w_u v ω⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]; simp_rw [inner_sum]
        have h_er : ∑ u ∈ S, ∑ v ∈ S, ⟪w_u u ω, w_u v ω⟫_ℝ =
            ∑ u ∈ S, ‖w_u u ω‖ ^ 2 + ∑ u ∈ S, ∑ v ∈ S.erase u, ⟪w_u u ω, w_u v ω⟫_ℝ := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u hu ↦ by
            rw [← Finset.add_sum_erase _ _ hu, real_inner_self_eq_norm_sq]
        rw [h_er, sum_lt_symm S (fun u v ↦ ⟪w_u u ω, w_u v ω⟫_ℝ) fun u v ↦ real_inner_comm _ _]
      have h_int_sum : ∫ ω, ‖∑ u ∈ S, w_u u ω‖ ^ 2 ∂μ =
          (∑ u ∈ S, ∫ ω, ‖w_u u ω‖ ^ 2 ∂μ) +
            2 * ∑ u ∈ S, ∑ v ∈ S with u < v, ∫ ω, ⟪w_u u ω, w_u v ω⟫_ℝ ∂μ := by
        simp_rw [hexpand]
        rw [integral_add (integrable_finsetSum S fun u _ ↦ hint_w u)
          ((integrable_finsetSum S fun u _ ↦
            integrable_finsetSum _ fun v _ ↦ hint_pair u v).const_mul 2),
          integral_finsetSum S fun u _ ↦ hint_w u, integral_const_mul,
          integral_finsetSum S fun u _ ↦ integrable_finsetSum _ fun v _ ↦ hint_pair u v]
        congr 2; exact Finset.sum_congr rfl fun u _ ↦ integral_finsetSum _ fun v _ ↦ hint_pair u v
      have h_diag_le : ∑ u ∈ S, ∫ ω, ‖w_u u ω‖ ^ 2 ∂μ ≤ ∑ u ∈ S, ∫ ω, ‖gm ω u‖ ^ 2 ∂μ :=
        Finset.sum_le_sum fun u _ ↦
          integral_mono (hint_w u) (hint_g u) fun ω ↦ norm_coordMask_sq_le _ _
      have h_off_le : 2 * ∑ u ∈ S, ∑ v ∈ S with u < v, ∫ ω, ⟪w_u u ω, w_u v ω⟫_ℝ ∂μ ≤
          Real.sqrt (sparsityDelta P g) * (τ : ℝ) * ∑ u ∈ S, ∫ ω, ‖gm ω u‖ ^ 2 ∂μ := by
        let a (u : ℕ) : ℝ := Real.sqrt (sparsityDelta P g) / 2 * ∫ ω, ‖gm ω u‖ ^ 2 ∂μ
        have h1 : ∑ u ∈ S, ∑ v ∈ S with u < v, ∫ ω, ⟪w_u u ω, w_u v ω⟫_ℝ ∂μ ≤
            ∑ u ∈ S, ∑ v ∈ S with u < v, (a v + a u) :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦
            expectation_inner_coordMask_le sched P g hBlock γ x₀ α₀ hn hprop hlsc hconv hα₀
              hΔ_pos (Finset.mem_filter.1 hv).2 (hint_pair u v)
        have h2 : 2 * ∑ u ∈ S, ∑ v ∈ S with u < v, (a v + a u) =
            ∑ u ∈ S, 2 * ((S.erase u).card : ℝ) * a u := by
          rw [sum_lt_symm S (fun u v ↦ a v + a u) fun u v ↦ add_comm _ _]
          have hcnt_sum : ∑ u ∈ S, ∑ v ∈ S.erase u, a v =
              ∑ v ∈ S, ((S.erase v).card : ℝ) * a v := by
            have heq : ∑ u ∈ S, ∑ v ∈ S.erase u, a v =
                ∑ u ∈ S, ∑ v ∈ S, if u ≠ v then a v else 0 :=
              Finset.sum_congr rfl fun u _ ↦ by
                rw [← Finset.sum_filter]; congr 1; ext v
                simp only [Finset.mem_filter, Finset.mem_erase]; tauto
            rw [heq, Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
            have hf : ∑ u ∈ S, (if u ≠ v then a v else 0) = ∑ _ ∈ S.erase v, a v := by
              rw [← Finset.sum_filter]; congr 1; ext u
              simp only [Finset.mem_filter, Finset.mem_erase]; tauto
            rw [hf, Finset.sum_const, nsmul_eq_mul]
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          rw [hcnt_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ ↦ by ring
        have h3 : ∑ u ∈ S, 2 * ((S.erase u).card : ℝ) * a u ≤
            Real.sqrt (sparsityDelta P g) * (τ : ℝ) * ∑ u ∈ S, ∫ ω, ‖gm ω u‖ ^ 2 ∂μ := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u hu ↦ ?_
          have hcard : ((S.erase u).card : ℝ) ≤ (τ : ℝ) := by
            exact_mod_cast (Finset.card_erase_lt_of_mem hu).le.trans
              (by simp [S, Nat.card_Ico]; omega)
          calc 2 * ((S.erase u).card : ℝ) * a u
              = ((S.erase u).card : ℝ) *
                  (Real.sqrt (sparsityDelta P g) * ∫ ω, ‖gm ω u‖ ^ 2 ∂μ) := by dsimp [a]; ring
            _ ≤ (τ : ℝ) * (Real.sqrt (sparsityDelta P g) * ∫ ω, ‖gm ω u‖ ^ 2 ∂μ) :=
              mul_le_mul_of_nonneg_right hcard
                (mul_nonneg hsqrt_nn (integral_nonneg fun ω ↦ sq_nonneg _))
            _ = Real.sqrt (sparsityDelta P g) * (τ : ℝ) * ∫ ω, ‖gm ω u‖ ^ 2 ∂μ := by ring
        exact (mul_le_mul_of_nonneg_left h1 zero_le_two).trans (h2 ▸ h3)
      have h_inner_le : ∫ ω, ‖∑ u ∈ S, w_u u ω‖ ^ 2 ∂μ ≤
          (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ)) * ∑ u ∈ S, ∫ ω, ‖gm ω u‖ ^ 2 ∂μ := by
        rw [h_int_sum]; linarith [h_diag_le, h_off_le]
      calc (γ : ℝ) ^ 2 * ∫ ω, ‖∑ u ∈ S, w_u u ω‖ ^ 2 ∂μ
          ≤ (γ : ℝ) ^ 2 * ((1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ)) *
              ∑ u ∈ S, ∫ ω, ‖gm ω u‖ ^ 2 ∂μ) := mul_le_mul_of_nonneg_left h_inner_le (sq_nonneg _)
        _ = (γ : ℝ) ^ 2 * (1 + Real.sqrt (sparsityDelta P g) * (τ : ℝ)) *
              ∑ u ∈ S, ∫ ω, ‖gm ω u‖ ^ 2 ∂μ := by ring

/-- **Appendix C.2 Eq. (55).** Cross inner-product expectation `𝔼 ⟪g_t, x̂_t - x_t⟫_ℝ` bounded in
terms of `∑_{u ∈ Ico (t - τ) t} 𝔼 ‖g_u‖ ^ 2` and `𝔼 ‖g_t‖ ^ 2`. -/
theorem eq_1075_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {n p τ : ℕ}
    (sched : AsyncSchedule Ω μ n p τ)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin p)) (α₀ : Fin n → EuclideanSpace ℝ (Fin p))
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    (hα₀ : ∀ i : Fin n, blockProj (extSupport P g i) (α₀ i) = α₀ i)
    (t : ℕ) :
    ∫ ω, ⟪asyncGradMapping sched P g hBlock γ x₀ α₀ ω t,
        asyncReadIterate sched P g hBlock γ x₀ α₀ ω t -
          asyncVirtualIterate sched P g hBlock γ x₀ α₀ ω t⟫_ℝ ∂μ ≤
      (γ : ℝ) * Real.sqrt (sparsityDelta P g) / 2 *
          ∑ u ∈ Finset.Ico (t - τ) t,
            ∫ ω, ‖asyncGradMapping sched P g hBlock γ x₀ α₀ ω u‖ ^ 2 ∂μ +
        (γ : ℝ) * Real.sqrt (sparsityDelta P g) * (τ : ℝ) / 2 *
          ∫ ω, ‖asyncGradMapping sched P g hBlock γ x₀ α₀ ω t‖ ^ 2 ∂μ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty Ω := ⟨fun ω ↦ Fin.elim0 (sched.idx 0 ω)⟩; simp [Measure.eq_zero_of_isEmpty μ]
  · let S := Finset.Ico (t - τ) t
    let gm := asyncGradMapping sched P g hBlock γ x₀ α₀
    let w_u := fun u ω ↦ coordMask (fun b ↦ !sched.xWritten ω t u b) (gm ω u)
    have hsplit (ω : Ω) :
        ⟪asyncGradMapping sched P g hBlock γ x₀ α₀ ω t,
            asyncReadIterate sched P g hBlock γ x₀ α₀ ω t -
              asyncVirtualIterate sched P g hBlock γ x₀ α₀ ω t⟫_ℝ =
          (γ : ℝ) * ∑ u ∈ S, ⟪w_u u ω, gm ω t⟫_ℝ := by
      rw [asyncReadIterate_sub_virtualIterate, real_inner_smul_right, inner_sum]
      congr 1; exact Finset.sum_congr rfl fun u _ ↦ real_inner_comm _ _
    have hsplit_fun :
        (fun ω ↦ ⟪asyncGradMapping sched P g hBlock γ x₀ α₀ ω t,
            asyncReadIterate sched P g hBlock γ x₀ α₀ ω t -
              asyncVirtualIterate sched P g hBlock γ x₀ α₀ ω t⟫_ℝ) =
          fun ω ↦ (γ : ℝ) * ∑ u ∈ S, ⟪w_u u ω, gm ω t⟫_ℝ :=
      funext hsplit
    rw [hsplit_fun, integral_const_mul]
    rcases (sparsityDelta_nonneg P g).eq_or_lt with hΔ0 | hΔ_pos
    · have hzero := asyncGradMapping_zero_of_delta_zero sched P g hBlock γ x₀ α₀ hn
        hprop hlsc hconv hα₀ hΔ0.symm
      simp [w_u, gm, hzero]
    · have h_all (ω : Ω) : gm ω t = coordMask (fun _ ↦ true) (gm ω t) := by ext b; simp
      have hm_t : Measurable (fun ω ↦ coordMask (fun _ ↦ true) (gm ω t)) := by
        simp_rw [← h_all]
        exact (asyncGradMapping_measurable sched P g hBlock γ x₀ α₀ t).mono
          (sched.ℱ.le (t + 1)) le_rfl
      have hint_term (u : ℕ) : Integrable (fun ω ↦ ⟪w_u u ω, gm ω t⟫_ℝ) μ := by
        have h := integrable_inner_coordMask_gm sched P g hBlock γ x₀ α₀
          (measurable_coordMask_xWritten sched P g hBlock γ x₀ α₀ t u) hm_t
        change Integrable (fun ω ↦ ⟪w_u u ω, coordMask (fun _ ↦ true) (gm ω t)⟫_ℝ) μ at h
        simpa only [← h_all] using h
      have h_term_le {u : ℕ} (hu : u ∈ S) :
          ∫ ω, ⟪w_u u ω, gm ω t⟫_ℝ ∂μ ≤
            Real.sqrt (sparsityDelta P g) / 2 * ∫ ω, ‖gm ω t‖ ^ 2 ∂μ +
              Real.sqrt (sparsityDelta P g) / 2 * ∫ ω, ‖gm ω u‖ ^ 2 ∂μ := by
        have hint' : Integrable (fun ω ↦ ⟪w_u u ω, coordMask (fun _ ↦ true) (gm ω t)⟫_ℝ) μ := by
          have h := hint_term u; simp_rw [← h_all]; exact h
        have h := expectation_inner_coordMask_le sched P g hBlock γ x₀ α₀ hn
          hprop hlsc hconv hα₀ hΔ_pos (Finset.mem_Ico.1 hu).2 hint'
        change ∫ ω, ⟪w_u u ω, coordMask (fun _ ↦ true) (gm ω t)⟫_ℝ ∂μ ≤ _ at h
        simpa only [← h_all] using h
      rw [integral_finsetSum S fun u _ ↦ hint_term u]
      have h_sum_le : ∑ u ∈ S, ∫ ω, ⟪w_u u ω, gm ω t⟫_ℝ ∂μ ≤
          Real.sqrt (sparsityDelta P g) / 2 * ∑ u ∈ S, ∫ ω, ‖gm ω u‖ ^ 2 ∂μ +
            Real.sqrt (sparsityDelta P g) * (τ : ℝ) / 2 * ∫ ω, ‖gm ω t‖ ^ 2 ∂μ := by
        have h1 := Finset.sum_le_sum fun u hu ↦ h_term_le hu
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h1
        have hcard : (S.card : ℝ) ≤ (τ : ℝ) := by
          exact_mod_cast show S.card ≤ τ by simp [S, Nat.card_Ico]; omega
        have hmul := mul_le_mul_of_nonneg_right hcard
          (mul_nonneg (by positivity : 0 ≤ Real.sqrt (sparsityDelta P g) / 2)
            (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖gm ω t‖))
        linarith
      calc (γ : ℝ) * ∑ u ∈ S, ∫ ω, ⟪w_u u ω, gm ω t⟫_ℝ ∂μ
          ≤ (γ : ℝ) * (Real.sqrt (sparsityDelta P g) / 2 * ∑ u ∈ S, ∫ ω, ‖gm ω u‖ ^ 2 ∂μ +
              Real.sqrt (sparsityDelta P g) * (τ : ℝ) / 2 * ∫ ω, ‖gm ω t‖ ^ 2 ∂μ) :=
            mul_le_mul_of_nonneg_left h_sum_le γ.coe_nonneg
        _ = (γ : ℝ) * Real.sqrt (sparsityDelta P g) / 2 * ∑ u ∈ S, ∫ ω, ‖gm ω u‖ ^ 2 ∂μ +
              (γ : ℝ) * Real.sqrt (sparsityDelta P g) * (τ : ℝ) / 2 *
                ∫ ω, ‖gm ω t‖ ^ 2 ∂μ := by ring

private lemma real_prob_ne_idx_uniform {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))).real {i}ᶜ = 1 - (n : ℝ)⁻¹ := by
  have hset : ({i}ᶜ : Set (Fin n)) = ((Finset.univ.erase i : Finset (Fin n)) : Set (Fin n)) := by
    ext j; simp
  rw [hset, Finset.uniformOn_univ_real_finset, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, Nat.cast_sub hn]
  push_cast; field_simp [(Nat.cast_pos.2 hn).ne']

private lemma real_prob_eq_idx_uniform {n : ℕ} (i : Fin n) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))).real {i} = (n : ℝ)⁻¹ := by
  have hset : ({i} : Set (Fin n)) = (({i} : Finset (Fin n)) : Set (Fin n)) := by ext j; simp
  rw [hset, Finset.uniformOn_univ_real_finset, Finset.card_singleton, Fintype.card_fin,
    Nat.cast_one, one_div]

private lemma prob_idx_ne {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {n p τ : ℕ}
    (hn : 0 < n) (sched : AsyncSchedule Ω μ n p τ) (t : ℕ) (i : Fin n) :
    (μ {ω | sched.idx t ω ≠ i}).toReal = 1 - (n : ℝ)⁻¹ := by
  rw [show {ω | sched.idx t ω ≠ i} = (sched.idx t) ⁻¹' {i}ᶜ from rfl,
    ← Measure.map_apply (sched.idx_measurable t) (measurableSet_singleton i).compl, sched.idx_law t]
  exact real_prob_ne_idx_uniform hn i

private lemma prob_idx_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {n p τ : ℕ}
    (sched : AsyncSchedule Ω μ n p τ) (t : ℕ) (i : Fin n) :
    (μ {ω | sched.idx t ω = i}).toReal = (n : ℝ)⁻¹ := by
  rw [show {ω | sched.idx t ω = i} = (sched.idx t) ⁻¹' {i} from rfl,
    ← Measure.map_apply (sched.idx_measurable t) (measurableSet_singleton i), sched.idx_law t]
  exact real_prob_eq_idx_uniform i

private lemma eq_1080_none_expectation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {n p τ : ℕ}
    (hn : 0 < n) (sched : AsyncSchedule Ω μ n p τ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (α₀ : Fin n → EuclideanSpace ℝ (Fin p)) (xStar : EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    ∫ ω, (if ∀ v ∈ Finset.range (t - τ), sched.idx v ω ≠ sched.idx t ω
        then ‖α₀ (sched.idx t ω) - g (sched.idx t ω) xStar‖ ^ 2 else 0) ∂μ =
      (1 - (n : ℝ)⁻¹) ^ (t - τ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2) := by
  classical
  have := sched.isProbabilityMeasure_of_pos hn
  let m := t - τ
  let Z : Ω → (Fin m → Fin n) := fun ω v ↦ sched.idx v.1 ω
  have hZ : Measurable[sched.ℱ t] Z := measurable_pi_m _ fun v ↦
    sched.idx_measurable_filtration (v.2.trans_le (Nat.sub_le t τ))
  let Φ : (Fin m → Fin n) → Fin n → ℝ := fun z i ↦
    if ∀ v : Fin m, z v ≠ i then ‖α₀ i - g i xStar‖ ^ 2 else 0
  have h_lhs : (fun ω ↦ if ∀ v ∈ Finset.range m, sched.idx v ω ≠ sched.idx t ω
      then ‖α₀ (sched.idx t ω) - g (sched.idx t ω) xStar‖ ^ 2 else 0) =
      fun ω ↦ Φ (Z ω) (sched.idx t ω) := by
    ext ω; simp only [Φ, Z, Finset.mem_range]; congr 1
    exact propext ⟨fun h v ↦ h v.1 v.2, fun h v hv ↦ h ⟨v, hv⟩⟩
  rw [h_lhs, (integral_comp_idx_of_finite sched t hZ Φ).2]
  have hint (i : Fin n) : Integrable (fun ω ↦ Φ (Z ω) i) μ :=
    integrable_of_finite_factor (hZ.mono (sched.ℱ.le t) le_rfl) (fun z ↦ Φ z i)
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  have h_each (i : Fin n) : ∫ ω, Φ (Z ω) i ∂μ = (1 - (n : ℝ)⁻¹) ^ m * ‖α₀ i - g i xStar‖ ^ 2 := by
    let A : Set Ω := ⋂ v : Fin m, {ω | sched.idx v.1 ω ≠ i}
    have hA_meas : MeasurableSet A :=
      MeasurableSet.iInter fun v ↦ (sched.idx_measurable v.1) (measurableSet_singleton i).compl
    have h_ind : (fun ω ↦ Φ (Z ω) i) = A.indicator (fun _ ↦ ‖α₀ i - g i xStar‖ ^ 2) := by
      ext ω; rw [Set.indicator_apply]; simp [Φ, Z, A]
    rw [h_ind, integral_indicator hA_meas, setIntegral_const, smul_eq_mul]; congr 1
    have h_prob : μ A = ∏ v : Fin m, μ {ω | sched.idx v.1 ω ≠ i} :=
      (sched.idx_iIndepFun.precomp Fin.val_injective).meas_iInter fun v ↦
        ⟨{i}ᶜ, (measurableSet_singleton i).compl, rfl⟩
    rw [Measure.real_def, h_prob, ENNReal.toReal_prod]
    simp_rw [prob_idx_ne hn sched _ i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [h_each, ← Finset.mul_sum]; ring

private lemma eq_1080_some_expectation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {n p τ : ℕ}
    (hn : 0 < n) (sched : AsyncSchedule Ω μ n p τ)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin p)) (α₀ : Fin n → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin p)) (t : ℕ) {u : ℕ} (hut : u < t) :
    ∫ ω, (if sched.idx u ω = sched.idx t ω ∧
          ∀ v ∈ Finset.Ico (u + τ + 1) (t - τ), sched.idx v ω ≠ sched.idx t ω
        then ‖g (sched.idx t ω) (asyncReadIterate sched P g hBlock γ x₀ α₀ ω u) -
          g (sched.idx t ω) xStar‖ ^ 2 else 0) ∂μ =
      (1 - (n : ℝ)⁻¹) ^ (t - 2 * τ - u - 1) *
        ((n : ℝ)⁻¹ * ∫ ω, ‖g (sched.idx u ω) (asyncReadIterate sched P g hBlock γ x₀ α₀ ω u) -
          g (sched.idx u ω) xStar‖ ^ 2 ∂μ) := by
  classical
  have := sched.isProbabilityMeasure_of_pos hn
  let J : Finset ℕ := Finset.Ico (u + τ + 1) (t - τ)
  let X : Ω → AsyncHistoryCode n p u × Fin n :=
    fun ω ↦ (asyncHistoryCode sched u ω, sched.idx u ω)
  have hX : Measurable[sched.ℱ (u + 1)] X :=
    measurable_prodMk_m (sched.ℱ (u + 1))
      ((asyncHistoryCode_measurable sched u).mono (sched.ℱ.mono (Nat.le_succ u)) le_rfl)
      (sched.idx_adapted_succ u)
  let Y : Ω → Fin n × (J → Fin n) := fun ω ↦ (sched.idx t ω, fun v : J ↦ sched.idx v.1 ω)
  have hY1 : Measurable[TauCeti.Probability.blockSigma sched.idx {k : ℕ | u + 1 ≤ k}]
      (sched.idx t) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := sched.idx) (Nat.succ_le_of_lt hut)
  have hY2 : Measurable[TauCeti.Probability.blockSigma sched.idx {k : ℕ | u + 1 ≤ k}]
      (fun ω (v : J) ↦ sched.idx v.1 ω) :=
    measurable_pi_m _ fun v ↦ TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := sched.idx) (i := v.1) (S := {k : ℕ | u + 1 ≤ k})
      (show u + 1 ≤ v.1 by have := (Finset.mem_Ico.1 v.2).1; omega)
  have hY := measurable_prodMk_m _ hY1 hY2
  have hind := sched.indepFun_of_measurable_filtration (u + 1) hX hY
  have hX_amb : Measurable X := hX.mono (sched.ℱ.le (u + 1)) le_rfl
  have hY_amb : Measurable Y :=
    (sched.idx_measurable t).prodMk (measurable_pi_iff.2 fun v ↦ sched.idx_measurable v.1)
  let F : (AsyncHistoryCode n p u × Fin n) → (Fin n × (J → Fin n)) → ℝ := fun x y ↦
    if x.2 = y.1 ∧ ∀ v : J, y.2 v ≠ y.1 then
      ‖g x.2 (evalAsyncHistory hn P g hBlock γ x₀ α₀ u x.1).1 - g x.2 xStar‖ ^ 2
    else 0
  have h_eq : (fun ω ↦ if sched.idx u ω = sched.idx t ω ∧
        ∀ v ∈ Finset.Ico (u + τ + 1) (t - τ), sched.idx v ω ≠ sched.idx t ω
      then ‖g (sched.idx t ω) (asyncReadIterate sched P g hBlock γ x₀ α₀ ω u) -
        g (sched.idx t ω) xStar‖ ^ 2 else 0) = fun ω ↦ F (X ω) (Y ω) := by
    ext ω; dsimp [F, X, Y]; simp only [evalAsyncHistory_asyncHistoryCode]
    split_ifs with h1 h2 h2
    · rw [h1.1]
    · exfalso; exact h2 ⟨h1.1, fun v ↦ h1.2 v.1 v.2⟩
    · exfalso; exact h1 ⟨h2.1, fun v hv ↦ h2.2 ⟨v, hv⟩⟩
    · rfl
  rw [h_eq]
  have hmap : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod (μ.map Y) :=
    hind.map_prod_eq_prod_map_map hX_amb.aemeasurable hY_amb.aemeasurable
  have hint_prod : Integrable (fun q : (AsyncHistoryCode n p u × Fin n) × (Fin n × (J → Fin n)) ↦
      F q.1 q.2) ((μ.map X).prod (μ.map Y)) :=
    integrable_of_finite_factor measurable_id
      (fun q : (AsyncHistoryCode n p u × Fin n) × (Fin n × (J → Fin n)) ↦ F q.1 q.2)
  have h_inner_y (x : AsyncHistoryCode n p u × Fin n) :
      ∫ y, F x y ∂(μ.map Y) =
        ((n : ℝ)⁻¹ * (1 - (n : ℝ)⁻¹) ^ (t - 2 * τ - u - 1)) *
          ‖g x.2 (evalAsyncHistory hn P g hBlock γ x₀ α₀ u x.1).1 - g x.2 xStar‖ ^ 2 := by
    let e : Option J → ℕ | none => t | some v => v.1
    have he_inj : Function.Injective e := by
      intro a b hab; cases a <;> cases b
      · rfl
      · rename_i v; exact absurd hab.symm ((Finset.mem_Ico.1 v.2).2.trans_le (Nat.sub_le t τ)).ne
      · rename_i v; exact absurd hab ((Finset.mem_Ico.1 v.2).2.trans_le (Nat.sub_le t τ)).ne
      · congr 1; exact Subtype.ext hab
    let S_ev : Option J → Set Ω
      | none => {ω | sched.idx t ω = x.2}
      | some v => {ω | sched.idx v.1 ω ≠ x.2}
    let A : Set Ω := ⋂ k : Option J, S_ev k
    have hA_meas : MeasurableSet A := MeasurableSet.iInter fun k ↦ by
      cases k with
      | none => exact (sched.idx_measurable t) (measurableSet_singleton x.2)
      | some v => exact (sched.idx_measurable v.1) (measurableSet_singleton x.2).compl
    have h_prob : μ A = ∏ k : Option J, μ (S_ev k) :=
      (sched.idx_iIndepFun.precomp he_inj).meas_iInter fun k ↦ by
        cases k with
        | none => exact ⟨{x.2}, measurableSet_singleton x.2, rfl⟩
        | some v => exact ⟨{x.2}ᶜ, (measurableSet_singleton x.2).compl, rfl⟩
    have h_toReal : μ.real A = (n : ℝ)⁻¹ * (1 - (n : ℝ)⁻¹) ^ (t - 2 * τ - u - 1) := by
      rw [Measure.real_def, h_prob, ENNReal.toReal_prod, Fintype.prod_option,
        prob_idx_eq sched t x.2]
      dsimp only [S_ev]
      simp_rw [prob_idx_ne hn sched _ x.2, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      congr 2; simp only [J, Nat.card_Ico]; omega
    have h_ind_eq : (fun ω ↦ F x (Y ω)) =
        A.indicator (fun _ ↦ ‖g x.2 (evalAsyncHistory hn P g hBlock γ x₀ α₀ u x.1).1 -
          g x.2 xStar‖ ^ 2) := by
      ext ω; rw [Set.indicator_apply]; simp only [F, Y, A, Set.mem_iInter, S_ev]
      have hiff : (x.2 = sched.idx t ω ∧ ∀ v : J, sched.idx v.1 ω ≠ sched.idx t ω) ↔
          ∀ k : Option J, ω ∈ match k with
            | none => {ω | sched.idx t ω = x.2}
            | some v => {ω | sched.idx v.1 ω ≠ x.2} := by
        refine ⟨fun ⟨h1, h2⟩ k ↦ ?_, fun h ↦ ?_⟩
        · cases k with
          | none => simp only [Set.mem_ofPred_eq]; exact h1.symm
          | some v => simp only [Set.mem_ofPred_eq]; rw [h1]; exact h2 v
        · have h1 : sched.idx t ω = x.2 := h none
          exact ⟨h1.symm, fun v ↦ by have hv := h (some v); dsimp only at hv; rw [h1]; exact hv⟩
      split_ifs with hL hR hR
      · rfl
      · exact absurd (hiff.1 hL) hR
      · exact absurd (hiff.2 hR) hL
      · rfl
    rw [integral_map hY_amb.aemeasurable (measurable_of_finite _).aestronglyMeasurable,
      h_ind_eq, integral_indicator hA_meas, setIntegral_const, smul_eq_mul, h_toReal]
  calc ∫ ω, F (X ω) (Y ω) ∂μ
      = ∫ q, F q.1 q.2 ∂(μ.map (fun ω ↦ (X ω, Y ω))) :=
        (integral_map (hX_amb.prodMk hY_amb).aemeasurable
          (measurable_of_finite
            (fun q : (AsyncHistoryCode n p u × Fin n) × (Fin n × (J → Fin n)) ↦ F q.1 q.2)
          ).aestronglyMeasurable).symm
    _ = ∫ q, F q.1 q.2 ∂((μ.map X).prod (μ.map Y)) := by rw [hmap]
    _ = ∫ x, (∫ y, F x y ∂(μ.map Y)) ∂(μ.map X) := integral_prod _ hint_prod
    _ = ∫ x, ((n : ℝ)⁻¹ * (1 - (n : ℝ)⁻¹) ^ (t - 2 * τ - u - 1)) *
          ‖g x.2 (evalAsyncHistory hn P g hBlock γ x₀ α₀ u x.1).1 - g x.2 xStar‖ ^ 2 ∂(μ.map X) :=
        integral_congr_ae (ae_of_all _ h_inner_y)
    _ = ∫ ω, ((n : ℝ)⁻¹ * (1 - (n : ℝ)⁻¹) ^ (t - 2 * τ - u - 1)) *
          ‖g (X ω).2 (evalAsyncHistory hn P g hBlock γ x₀ α₀ u (X ω).1).1 -
            g (X ω).2 xStar‖ ^ 2 ∂μ :=
        integral_map hX_amb.aemeasurable (measurable_of_finite _).aestronglyMeasurable
    _ = (1 - (n : ℝ)⁻¹) ^ (t - 2 * τ - u - 1) *
          ((n : ℝ)⁻¹ * ∫ ω, ‖g (sched.idx u ω)
            (asyncReadIterate sched P g hBlock γ x₀ α₀ ω u) -
              g (sched.idx u ω) xStar‖ ^ 2 ∂μ) := by
        rw [integral_const_mul]
        have heq' : (fun ω ↦ ‖g (X ω).2 (evalAsyncHistory hn P g hBlock γ x₀ α₀ u (X ω).1).1 -
              g (X ω).2 xStar‖ ^ 2) =
            fun ω ↦ ‖g (sched.idx u ω) (asyncReadIterate sched P g hBlock γ x₀ α₀ ω u) -
              g (sched.idx u ω) xStar‖ ^ 2 := by
          ext ω; simp [X, evalAsyncHistory_asyncHistoryCode]
        rw [heq']; ring

/-- **Appendix C.2 Eq. (56) (repaired from `u = 0`).** Second moment of stale gradient memory error
`‖α̂^t_{i_t} - g_{i_t}(x*)‖ ^ 2` bounded by past Bregman divergences over `u ∈ Finset.range t`
and the decaying initial table error. -/
theorem eq_1080_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {n p τ : ℕ}
    (sched : AsyncSchedule Ω μ n p τ)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    {L : ℝ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin p)) {α₀ : Fin n → EuclideanSpace ℝ (Fin p)}
    (hα₀_supp : ∀ i : Fin n, ∀ b : Fin p, b ∉ gradSupport g i → α₀ i b = 0)
    (xStar : EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    ∫ ω, ‖asyncAlphaRead sched P g hBlock γ x₀ α₀ ω t (sched.idx t ω) -
        g (sched.idx t ω) xStar‖ ^ 2 ∂μ ≤
      (2 * L / (n : ℝ)) * ∑ u ∈ Finset.range t,
          (1 - (n : ℝ)⁻¹) ^ (t - 2 * τ - u - 1) *
            ∫ ω, bregmanDivergence (TauCeti.finiteSumObj f)
              (asyncReadIterate sched P g hBlock γ x₀ α₀ ω u) xStar ∂μ +
        (1 - (n : ℝ)⁻¹) ^ (t - τ) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty Ω := ⟨fun ω ↦ Fin.elim0 (sched.idx 0 ω)⟩; simp [Measure.eq_zero_of_isEmpty μ]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have := sched.isProbabilityMeasure_of_pos hn
    let xHat := asyncReadIterate sched P g hBlock γ x₀ α₀
    let aRead := asyncAlphaRead sched P g hBlock γ x₀ α₀
    have hpt (ω : Ω) : ‖aRead ω t (sched.idx t ω) - g (sched.idx t ω) xStar‖ ^ 2 ≤
        (if ∀ v ∈ Finset.range (t - τ), sched.idx v ω ≠ sched.idx t ω then
          ‖α₀ (sched.idx t ω) - g (sched.idx t ω) xStar‖ ^ 2 else 0) +
        ∑ u ∈ Finset.range t, if sched.idx u ω = sched.idx t ω ∧
            ∀ v ∈ Finset.Ico (u + τ + 1) (t - τ), sched.idx v ω ≠ sched.idx t ω then
          ‖g (sched.idx t ω) (xHat ω u) - g (sched.idx t ω) xStar‖ ^ 2 else 0 := by
      rw [EuclideanSpace.norm_sq_eq]
      let P_none := ∀ v ∈ Finset.range (t - τ), sched.idx v ω ≠ sched.idx t ω
      let P_some (u : ℕ) := sched.idx u ω = sched.idx t ω ∧
        ∀ v ∈ Finset.Ico (u + τ + 1) (t - τ), sched.idx v ω ≠ sched.idx t ω
      have hcoord (b : Fin p) : ‖aRead ω t (sched.idx t ω) b - g (sched.idx t ω) xStar b‖ ^ 2 ≤
          (if P_none then (α₀ (sched.idx t ω) b - g (sched.idx t ω) xStar b) ^ 2 else 0) +
          ∑ u ∈ Finset.range t, if P_some u then
            (g (sched.idx t ω) (xHat ω u) b - g (sched.idx t ω) xStar b) ^ 2 else 0 := by
        rw [Real.norm_eq_abs, sq_abs]; dsimp [aRead]; rw [asyncAlphaRead_apply]
        by_cases hb : b ∈ gradSupport g (sched.idx t ω)
        · simp only [hb, ↓reduceIte]
          cases hsrc : sched.alphaSrc ω t (sched.idx t ω) b with
          | none =>
            have hP : P_none := fun v hv ↦ sched.alphaSrc_eq_none_spec ω t (sched.idx t ω) b hsrc v
              (by have := Finset.mem_range.1 hv; omega)
            rw [ite_eq_left hP]
            exact le_add_of_nonneg_right (Finset.sum_nonneg fun u _ ↦ by split_ifs <;> positivity)
          | some u =>
            have hu_lt := sched.alphaSrc_lt ω t (sched.idx t ω) b u hsrc
            have hspec := sched.alphaSrc_eq_some_spec ω t (sched.idx t ω) b u hsrc
            have hPu : P_some u := ⟨hspec.1, fun v hv ↦
              hspec.2 v (Finset.mem_Ico.1 hv).1 (by have := (Finset.mem_Ico.1 hv).2; omega)⟩
            have hterm := Finset.single_le_sum (f := fun k ↦ if P_some k then
                (g (sched.idx t ω) (xHat ω k) b - g (sched.idx t ω) xStar b) ^ 2 else 0)
              (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_range.2 hu_lt)
            rw [ite_eq_left hPu] at hterm
            exact le_add_of_nonneg_of_le (by split_ifs <;> positivity) hterm
        · have hg0 : g (sched.idx t ω) xStar b = 0 :=
            by_contradiction fun hne ↦ hb ((mem_gradSupport_iff g (sched.idx t ω) b).2 ⟨xStar, hne⟩)
          rw [ite_eq_right hb, hα₀_supp (sched.idx t ω) b hb, hg0, sub_zero, zero_pow two_ne_zero]
          exact add_nonneg (by split_ifs <;> positivity)
            (Finset.sum_nonneg fun u _ ↦ by split_ifs <;> positivity)
      refine (Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hcoord b).trans_eq ?_
      rw [Finset.sum_add_distrib]; congr 1
      · by_cases hP : P_none
        · rw [ite_eq_left hP, EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun b _ ↦ by
            rw [ite_eq_left hP, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        · rw [ite_eq_right hP]; exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right hP
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hP : P_some u
        · rw [ite_eq_left hP, EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun b _ ↦ by
            rw [ite_eq_left hP, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        · rw [ite_eq_right hP]; exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right hP
    have hint_lhs : Integrable (fun ω ↦
        ‖aRead ω t (sched.idx t ω) - g (sched.idx t ω) xStar‖ ^ 2) μ :=
      integrable_comp_asyncPost sched P g hBlock γ x₀ α₀ (fun _ a _ _ i ↦ ‖a i - g i xStar‖ ^ 2) t
    have hint_none : Integrable (fun ω ↦
        if ∀ v ∈ Finset.range (t - τ), sched.idx v ω ≠ sched.idx t ω
        then ‖α₀ (sched.idx t ω) - g (sched.idx t ω) xStar‖ ^ 2 else 0) μ := by
      let Z : Ω → (Fin (t - τ) → Fin n) := fun ω v ↦ sched.idx v.1 ω
      have hZ : Measurable[sched.ℱ t] Z := measurable_pi_m _ fun v ↦
        sched.idx_measurable_filtration (v.2.trans_le (Nat.sub_le t τ))
      let Φ : (Fin (t - τ) → Fin n) → Fin n → ℝ := fun z i ↦
        if ∀ v : Fin (t - τ), z v ≠ i then ‖α₀ i - g i xStar‖ ^ 2 else 0
      have heq : (fun ω ↦ if ∀ v ∈ Finset.range (t - τ), sched.idx v ω ≠ sched.idx t ω
          then ‖α₀ (sched.idx t ω) - g (sched.idx t ω) xStar‖ ^ 2 else 0) =
          fun ω ↦ Φ (Z ω) (sched.idx t ω) := by
        ext ω; simp only [Φ, Z, Finset.mem_range]; congr 1
        exact propext ⟨fun h v ↦ h v.1 v.2, fun h v hv ↦ h ⟨v, hv⟩⟩
      rw [heq]; exact (integral_comp_idx_of_finite sched t hZ Φ).1
    have hint_some (u : ℕ) (hu : u ∈ Finset.range t) : Integrable (fun ω ↦
        if sched.idx u ω = sched.idx t ω ∧
            ∀ v ∈ Finset.Ico (u + τ + 1) (t - τ), sched.idx v ω ≠ sched.idx t ω
        then ‖g (sched.idx t ω) (xHat ω u) - g (sched.idx t ω) xStar‖ ^ 2 else 0) μ := by
      let D := AsyncHistoryCode n p u × (Fin (t + 1) → Fin n)
      let W : Ω → D := fun ω ↦ (asyncHistoryCode sched u ω, fun k ↦ sched.idx k.1 ω)
      have hut := Finset.mem_range.1 hu
      have hW : Measurable W :=
        ((asyncHistoryCode_measurable sched u).mono (sched.ℱ.le u) le_rfl).prodMk
          (measurable_pi_iff.2 fun k ↦ sched.idx_measurable k.1)
      let G : D → ℝ := fun d ↦
        let r := (evalAsyncHistory hn P g hBlock γ x₀ α₀ u d.1).1
        let it := d.2 (Fin.last t)
        if d.2 ⟨u, Nat.lt_succ_of_lt hut⟩ = it ∧ ∀ v : Fin (t - τ), u + τ + 1 ≤ v.1 →
            d.2 ⟨v.1, Nat.lt_succ_of_lt (v.2.trans_le (Nat.sub_le t τ))⟩ ≠ it
        then ‖g it r - g it xStar‖ ^ 2 else 0
      have heq : (fun ω ↦ if sched.idx u ω = sched.idx t ω ∧
            ∀ v ∈ Finset.Ico (u + τ + 1) (t - τ), sched.idx v ω ≠ sched.idx t ω
          then ‖g (sched.idx t ω) (xHat ω u) - g (sched.idx t ω) xStar‖ ^ 2 else 0) =
          fun ω ↦ G (W ω) := by
        ext ω; dsimp [G, W, xHat]; simp only [evalAsyncHistory_asyncHistoryCode]; congr 1
        exact propext ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun v hv ↦ h2 v.1 (Finset.mem_Ico.2 ⟨hv, v.2⟩)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, fun v hv ↦ h2 ⟨v, (Finset.mem_Ico.1 hv).2⟩ (Finset.mem_Ico.1 hv).1⟩⟩
      rw [heq]; exact integrable_of_finite_factor hW G
    have h_mono :=
      (integral_mono hint_lhs
        (hint_none.add (integrable_finsetSum (Finset.range t) fun u hu ↦ hint_some u hu))
        hpt).trans_eq
        (integral_add hint_none (integrable_finsetSum _ fun u hu ↦ hint_some u hu))
    rw [eq_1080_none_expectation hn sched g α₀ xStar t,
      integral_finsetSum _ fun u hu ↦ hint_some u hu] at h_mono
    have h_sum_some :
        ∑ u ∈ Finset.range t, ∫ ω, (if sched.idx u ω = sched.idx t ω ∧
              ∀ v ∈ Finset.Ico (u + τ + 1) (t - τ), sched.idx v ω ≠ sched.idx t ω
            then ‖g (sched.idx t ω) (xHat ω u) - g (sched.idx t ω) xStar‖ ^ 2 else 0) ∂μ ≤
          (2 * L / (n : ℝ)) * ∑ u ∈ Finset.range t, (1 - (n : ℝ)⁻¹) ^ (t - 2 * τ - u - 1) *
            ∫ ω, bregmanDivergence (TauCeti.finiteSumObj f) (xHat ω u) xStar ∂μ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u hu ↦ ?_
      rw [eq_1080_some_expectation hn sched P g hBlock γ x₀ α₀ xStar t (Finset.mem_range.1 hu)]
      have h_avg_u := integral_comp_asyncPre_idx_eq sched P g hBlock γ x₀ α₀
        (fun x _ _ i ↦ ‖g i x - g i xStar‖ ^ 2) u
      have h_breg_u : ∫ ω, ‖g (sched.idx u ω) (xHat ω u) - g (sched.idx u ω) xStar‖ ^ 2 ∂μ ≤
          2 * L * ∫ ω, bregmanDivergence (TauCeti.finiteSumObj f) (xHat ω u) xStar ∂μ := by
        dsimp [xHat]; rw [h_avg_u]
        exact (integral_mono
          (integrable_comp_asyncPre sched P g hBlock γ x₀ α₀
            (fun x _ _ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i xStar‖ ^ 2) u)
          ((integrable_comp_asyncPre sched P g hBlock γ x₀ α₀
            (fun x _ _ ↦ bregmanDivergence (TauCeti.finiteSumObj f) x xStar) u).const_mul _)
          fun ω ↦ lemma_l_smooth_ineq hn hf_conv hsmooth _ xStar).trans_eq
          (integral_const_mul _ _)
      have h_pow_nn : 0 ≤ (1 - (n : ℝ)⁻¹) ^ (t - 2 * τ - u - 1) :=
        pow_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ (by exact_mod_cast hn))) _
      calc (1 - (n : ℝ)⁻¹) ^ (t - 2 * τ - u - 1) *
            ((n : ℝ)⁻¹ * ∫ ω, ‖g (sched.idx u ω) (xHat ω u) - g (sched.idx u ω) xStar‖ ^ 2 ∂μ)
          ≤ (1 - (n : ℝ)⁻¹) ^ (t - 2 * τ - u - 1) *
              ((n : ℝ)⁻¹ * (2 * L * ∫ ω,
                bregmanDivergence (TauCeti.finiteSumObj f) (xHat ω u) xStar ∂μ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_breg_u (inv_nonneg.2 hn_pos.le))
              h_pow_nn
        _ = 2 * L / (n : ℝ) * ((1 - (n : ℝ)⁻¹) ^ (t - 2 * τ - u - 1) *
              ∫ ω, bregmanDivergence (TauCeti.finiteSumObj f) (xHat ω u) xStar ∂μ) := by
            rw [div_eq_mul_inv]; ring
    linarith

end DelayAndMemoryBounds

end Papers.arxiv_1707_06468
