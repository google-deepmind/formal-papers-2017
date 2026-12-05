module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Can Zhang, "Quantitative unique
   continuation for the heat equation with Coulomb potentials", arXiv:1707.07744v1,
   https://arxiv.org/abs/1707.07744. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1707_07744.BoundaryInterpolation

import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Interior Ball-Chain and Compact Interior Interpolation (Theorem 2, `Eq. (3.21)`)

Formalizes the interior ball-chaining argument of Theorem 2 (`Eq. (3.21)`,
`main.tex:1180–1223`) in Can Zhang's *Quantitative unique continuation for the heat equation
with Coulomb potentials* (`arXiv:1707.07744v1`) on `EuclideanSpace ℝ (Fin n)` (`3 ≤ n`)
under standard Lean axioms:

* **Finite-cover integral and exponent tools** (`setIntegral_sq_le_sum_finset_of_subset`,
  `interpolation_mono_exponent`, `interpolation_chain_step`, `interpolation_absorb_const`,
  `interpolation_combine_finset`): subadditivity of squared `L²` set integrals over finite
  measurable covers, forward-energy monotonicity in the interpolation exponent, multiplicative
  chaining across balls, constant absorption into `(N, exp(N/T))`, and finite-cover uniformization.
* **Interior ball-chain interpolation (`interior_ball_chain_interpolation`)**: propagation of
  Lemma 6 (`interpolation_upto_boundary`) along a uniform ball chain on a curve joining two
  interior balls in a connected bounded open set `Ω ⊂ ℝⁿ`.
* **Compact interior interpolation (`compact_interior_interpolation`)**: estimate `Eq. (3.21)`
  controlling `∫_{K₁} (u T)²` by `∫_Ω (u 0)²` and `∫_{K₂} (u T)²` for compact `K₁ ⊂ Ω` and
  any subset `K₂ ⊆ Ω` with nonempty interior.
-/

public section

noncomputable section

namespace Papers.arxiv_1707_07744

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology

/-! ### `L²` Set-Integral Subadditivity and Exponent/Constant Helpers -/

section Helpers

private lemma integrableOn_sq_of_lp {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    IntegrableOn (fun x ↦ (g x) ^ 2) (Ω : Set (EuclideanSpace ℝ (Fin n))) volume := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  exact h.congr (.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])

private lemma norm_sq_eq_setIntegral_sq_of_lp {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ‖g‖ ^ 2 = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (g x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [sq]

private lemma setIntegral_sq_biUnion_le_sum {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {ι : Type*} (s : Finset ι)
    (A : ι → Set (EuclideanSpace ℝ (Fin n)))
    (hA : ∀ i ∈ s, A i ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧ MeasurableSet (A i))
    (u_T : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∫ x in ⋃ i ∈ s, A i, (u_T x) ^ 2 ≤ ∑ i ∈ s, ∫ x in A i, (u_T x) ^ 2 := by
  have hint_Ω := integrableOn_sq_of_lp Ω u_T
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    have hAa : A a ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧ MeasurableSet (A a) :=
      hA a (Finset.mem_insert_self a s')
    have hAs' : ∀ i ∈ s', A i ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧ MeasurableSet (A i) :=
      fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    have hU'_sub : ⋃ i ∈ s', A i ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      iUnion₂_subset fun i hi ↦ (hAs' i hi).1
    have hU'_meas : MeasurableSet (⋃ i ∈ s', A i) :=
      Finset.measurableSet_biUnion s' fun i hi ↦ (hAs' i hi).2
    have hU_eq : (⋃ i ∈ insert a s', A i) = A a ∪ ((⋃ i ∈ s', A i) \ A a) := by
      ext x
      simp only [mem_iUnion, Finset.mem_insert, exists_prop, mem_union, Set.mem_sdiff]
      constructor
      · rintro ⟨i, rfl | hi, hx⟩
        · exact Or.inl hx
        · by_cases hxa : x ∈ A a
          · exact Or.inl hxa
          · exact Or.inr ⟨⟨i, hi, hx⟩, hxa⟩
      · rintro (hx | ⟨⟨i, hi, hx⟩, _⟩)
        · exact ⟨a, Or.inl rfl, hx⟩
        · exact ⟨i, Or.inr hi, hx⟩
    have hint_a : IntegrableOn (fun x ↦ (u_T x) ^ 2) (A a) volume :=
      hint_Ω.mono_set hAa.1
    have hint_U' : IntegrableOn (fun x ↦ (u_T x) ^ 2) (⋃ i ∈ s', A i) volume :=
      hint_Ω.mono_set hU'_sub
    have hdisj : Disjoint (A a) ((⋃ i ∈ s', A i) \ A a) := disjoint_sdiff_self_right
    have heq : ∫ x in ⋃ i ∈ insert a s', A i, (u_T x) ^ 2 =
        (∫ x in A a, (u_T x) ^ 2) + ∫ x in (⋃ i ∈ s', A i) \ A a, (u_T x) ^ 2 := by
      rw [hU_eq]
      exact setIntegral_union hdisj (hU'_meas.diff hAa.2) hint_a (hint_U'.mono_set sdiff_subset)
    have hdiff : ∫ x in (⋃ i ∈ s', A i) \ A a, (u_T x) ^ 2 ≤
        ∫ x in ⋃ i ∈ s', A i, (u_T x) ^ 2 :=
      setIntegral_mono_set hint_U' (.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall sdiff_subset)
    rw [heq, Finset.sum_insert ha]
    exact add_le_add le_rfl (hdiff.trans (ih hAs'))

/-- For any finite family of measurable subsets `A i ⊆ Ω` covering `K`, the `L²` integral of
`u_T` over `K` is bounded by the sum of its `L²` integrals over the `A i`. -/
theorem setIntegral_sq_le_sum_finset_of_subset {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {ι : Type*} (s : Finset ι)
    (A : ι → Set (EuclideanSpace ℝ (Fin n))) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hcov : K ⊆ ⋃ i ∈ s, A i)
    (hA : ∀ i ∈ s, A i ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧ MeasurableSet (A i))
    (u_T : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∫ x in K, (u_T x) ^ 2 ≤ ∑ i ∈ s, ∫ x in A i, (u_T x) ^ 2 := by
  have hint_U : IntegrableOn (fun x ↦ (u_T x) ^ 2) (⋃ i ∈ s, A i) volume :=
    (integrableOn_sq_of_lp Ω u_T).mono_set (iUnion₂_subset fun i hi ↦ (hA i hi).1)
  have hmono : ∫ x in K, (u_T x) ^ 2 ≤ ∫ x in ⋃ i ∈ s, A i, (u_T x) ^ 2 :=
    setIntegral_mono_set hint_U (.of_forall fun _ ↦ sq_nonneg _) hcov.eventuallySubset
  exact hmono.trans (setIntegral_sq_biUnion_le_sum s A hA u_T)

/-- Monotonicity of the interpolation bound in the exponent: decreasing `α₁` to `α₂` increases
the right-hand side whenever `N ≥ max 1 (exp (4 * k ^ 2))`, `0 < T ≤ 1`, and
`0 ≤ I_tgt ≤ ∫_Ω (u T)^2`. -/
theorem interpolation_mono_exponent {n : ℕ} {hn : 3 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {k T N I_tgt α₁ α₂ : ℝ}
    (hN : max 1 (Real.exp (4 * k ^ 2)) ≤ N)
    (hT0 : 0 < T) (hT1 : T ≤ 1)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolutionOn hn Ω k T u)
    (hI_nn : 0 ≤ I_tgt)
    (hI_le : I_tgt ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (u T x) ^ 2)
    (hα₂0 : 0 < α₂) (hα₂₁ : α₂ ≤ α₁) (hα₁1 : α₁ < 1) :
    (N * Real.exp (N / T) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (u 0 x) ^ 2) ^ (1 - α₁) *
        I_tgt ^ α₁ ≤
      (N * Real.exp (N / T) *
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (u 0 x) ^ 2) ^ (1 - α₂) *
        I_tgt ^ α₂ := by
  rcases eq_or_lt_of_le hI_nn with rfl | hI_pos
  · rw [Real.zero_rpow (by linarith), Real.zero_rpow hα₂0.ne', mul_zero, mul_zero]
  have hμ : 0 < hardyMuStar n := hardyMuStar_pos hn
  have hmu4 : (1 / 4 : ℝ) ≤ hardyMuStar n := by
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hardyMuStar_apply]; nlinarith
  have hk_le : k ^ 2 / hardyMuStar n ≤ 4 * k ^ 2 := by
    rw [div_le_iff₀ hμ]
    calc k ^ 2 = 4 * k ^ 2 * (1 / 4 : ℝ) := by ring
      _ ≤ 4 * k ^ 2 * hardyMuStar n := mul_le_mul_of_nonneg_left hmu4 (by positivity)
  have hks : k ^ 2 / hardyMuStar n * (T - 0) ≤ 4 * k ^ 2 := by
    calc k ^ 2 / hardyMuStar n * (T - 0)
        ≤ (4 * k ^ 2) * 1 := mul_le_mul hk_le (by linarith) (by linarith) (by positivity)
      _ = 4 * k ^ 2 := mul_one _
  have hfwd : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (u T x) ^ 2 ≤
      Real.exp (4 * k ^ 2) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (u 0 x) ^ 2 := by
    rw [← norm_sq_eq_setIntegral_sq_of_lp Ω (u T), ← norm_sq_eq_setIntegral_sq_of_lp Ω (u 0)]
    refine (norm_sq_le_exp_mul_of_isCoulombHeatSolutionOn hu le_rfl hT0.le le_rfl).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hks) (sq_nonneg _)
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNexp : Real.exp (4 * k ^ 2) ≤ N := (le_max_right _ _).trans hN
  have hexp_ge1 : 1 ≤ Real.exp (N / T) := Real.one_le_exp (by positivity)
  set E₀ : ℝ := ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (u 0 x) ^ 2
  set E : ℝ := N * Real.exp (N / T) * E₀
  have hE₀_nn : 0 ≤ E₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hI_le_E : I_tgt ≤ E := by
    calc I_tgt ≤ ∫ x in (Ω : Set _), (u T x) ^ 2 := hI_le
      _ ≤ Real.exp (4 * k ^ 2) * E₀ := hfwd
      _ ≤ N * Real.exp (N / T) * E₀ := by
          have h1 : Real.exp (4 * k ^ 2) ≤ N * Real.exp (N / T) :=
            hNexp.trans (le_mul_of_one_le_right (by linarith) hexp_ge1)
          exact mul_le_mul_of_nonneg_right h1 hE₀_nn
  have hE_pos : 0 < E := lt_of_lt_of_le hI_pos hI_le_E
  have hd_nn : 0 ≤ α₁ - α₂ := sub_nonneg.mpr hα₂₁
  have hpow_le : I_tgt ^ (α₁ - α₂) ≤ E ^ (α₁ - α₂) :=
    Real.rpow_le_rpow hI_pos.le hI_le_E hd_nn
  have hI_split : I_tgt ^ α₁ = I_tgt ^ (α₁ - α₂) * I_tgt ^ α₂ := by
    rw [← Real.rpow_add hI_pos, sub_add_cancel]
  have hE_split : E ^ (1 - α₁) * E ^ (α₁ - α₂) = E ^ (1 - α₂) := by
    rw [← Real.rpow_add hE_pos, show (1 - α₁) + (α₁ - α₂) = 1 - α₂ by ring]
  calc E ^ (1 - α₁) * I_tgt ^ α₁
      = E ^ (1 - α₁) * (I_tgt ^ (α₁ - α₂) * I_tgt ^ α₂) := by rw [hI_split]
    _ ≤ E ^ (1 - α₁) * (E ^ (α₁ - α₂) * I_tgt ^ α₂) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow_le (Real.rpow_pos_of_pos hI_pos α₂).le)
          (Real.rpow_pos_of_pos hE_pos (1 - α₁)).le
    _ = (E ^ (1 - α₁) * E ^ (α₁ - α₂)) * I_tgt ^ α₂ := by ring
    _ = E ^ (1 - α₂) * I_tgt ^ α₂ := by rw [hE_split]

/-- Chaining two Hölder interpolation inequalities with shared first factor `E`: if
`A ≤ E ^ (1 - β) * B ^ β` and `B ≤ E ^ (1 - α) * C ^ α`, then
`A ≤ E ^ (1 - β * α) * C ^ (β * α)`. -/
theorem interpolation_chain_step {A B C E α β : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hAB : A ≤ E ^ (1 - β) * B ^ β)
    (hBC : B ≤ E ^ (1 - α) * C ^ α) :
    A ≤ E ^ (1 - β * α) * C ^ (β * α) := by
  rcases eq_or_lt_of_le hE with rfl | hE_pos
  · have h1β : (1 - β) ≠ 0 := by linarith [hβ.2]
    have h1βα : (1 - β * α) ≠ 0 := by nlinarith [hα.1, hα.2, hβ.1, hβ.2]
    rw [Real.zero_rpow h1β, zero_mul] at hAB
    rwa [Real.zero_rpow h1βα, zero_mul]
  have hB_pow : B ^ β ≤ (E ^ (1 - α) * C ^ α) ^ β :=
    Real.rpow_le_rpow hB hBC hβ.1.le
  have h1 : A ≤ E ^ (1 - β) * (E ^ (1 - α) * C ^ α) ^ β :=
    hAB.trans (mul_le_mul_of_nonneg_left hB_pow (Real.rpow_nonneg hE (1 - β)))
  have hpow_eq : (E ^ (1 - α) * C ^ α) ^ β = E ^ ((1 - α) * β) * C ^ (α * β) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hE _) (Real.rpow_nonneg hC _),
      ← Real.rpow_mul hE, ← Real.rpow_mul hC]
  have hE_eq : E ^ (1 - β) * E ^ ((1 - α) * β) = E ^ (1 - β * α) := by
    rw [← Real.rpow_add hE_pos]
    congr 1
    ring
  calc A ≤ E ^ (1 - β) * (E ^ ((1 - α) * β) * C ^ (α * β)) := by rwa [hpow_eq] at h1
    _ = (E ^ (1 - β) * E ^ ((1 - α) * β)) * C ^ (β * α) := by rw [mul_comm α β]; ring
    _ = E ^ (1 - β * α) * C ^ (β * α) := by rw [hE_eq]

/-- Absorbing a multiplicative constant `m ≥ 1` into `N' := max 1 (m ^ (1 / (1 - α)) * N)` in
an interpolation inequality. -/
theorem interpolation_absorb_const {C m N T E₀ I_tgt α : ℝ}
    (hm : 1 ≤ m) (hN : 0 ≤ N) (hT : 0 < T) (hE₀ : 0 ≤ E₀) (hI : 0 ≤ I_tgt)
    (hα : α ∈ Ioo (0 : ℝ) 1)
    (hC : C ≤ m * (N * Real.exp (N / T) * E₀) ^ (1 - α) * I_tgt ^ α) :
    C ≤ (max 1 (m ^ (1 / (1 - α)) * N) *
        Real.exp (max 1 (m ^ (1 / (1 - α)) * N) / T) * E₀) ^ (1 - α) * I_tgt ^ α := by
  let N' : ℝ := max 1 (m ^ (1 / (1 - α)) * N)
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have hm_pos : 0 < m := by linarith
  have hm_rpow_ge1 : 1 ≤ m ^ (1 / (1 - α)) :=
    Real.one_le_rpow hm (one_div_nonneg.mpr h1α_pos.le)
  have hm_rpow_nn : 0 ≤ m ^ (1 / (1 - α)) := by linarith
  have hN_le : N ≤ N' := by
    calc N = 1 * N := (one_mul N).symm
      _ ≤ m ^ (1 / (1 - α)) * N := mul_le_mul_of_nonneg_right hm_rpow_ge1 hN
      _ ≤ N' := le_max_right _ _
  have hm_eq : m = (m ^ (1 / (1 - α))) ^ (1 - α) := by
    rw [← Real.rpow_mul hm_pos.le, one_div_mul_cancel h1α_pos.ne', Real.rpow_one]
  have hfac : m * (N * Real.exp (N / T) * E₀) ^ (1 - α) =
      ((m ^ (1 / (1 - α)) * N) * Real.exp (N / T) * E₀) ^ (1 - α) := by
    conv_lhs => rw [hm_eq]
    rw [← Real.mul_rpow hm_rpow_nn (by positivity)]
    congr 1
    ring
  have hexp_le : Real.exp (N / T) ≤ Real.exp (N' / T) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hN_le hT.le)
  have hbase_le : (m ^ (1 / (1 - α)) * N) * Real.exp (N / T) * E₀ ≤
      N' * Real.exp (N' / T) * E₀ := by
    have h1 : m ^ (1 / (1 - α)) * N ≤ N' := le_max_right _ _
    gcongr
  have hrpow_le : ((m ^ (1 / (1 - α)) * N) * Real.exp (N / T) * E₀) ^ (1 - α) ≤
      (N' * Real.exp (N' / T) * E₀) ^ (1 - α) :=
    Real.rpow_le_rpow (by positivity) hbase_le h1α_pos.le
  calc C ≤ m * (N * Real.exp (N / T) * E₀) ^ (1 - α) * I_tgt ^ α := hC
    _ = ((m ^ (1 / (1 - α)) * N) * Real.exp (N / T) * E₀) ^ (1 - α) * I_tgt ^ α := by
        rw [hfac]
    _ ≤ (N' * Real.exp (N' / T) * E₀) ^ (1 - α) * I_tgt ^ α :=
        mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg hI α)

/-- Combining finitely many interpolation inequalities over a nonempty `Finset ι` into a uniform
`(N, α)` independent of `T ∈ (0, 1]` and the solution `u`. -/
theorem interpolation_combine_finset {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (k : ℝ)
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (N_i α_i : ι → ℝ)
    (hN_i : ∀ i ∈ s, 0 ≤ N_i i) (hα_i : ∀ i ∈ s, α_i i ∈ Ioo (0 : ℝ) 1)
    (lhs : ℝ → (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) → ℝ)
    (rhs : ι → ℝ → (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) → ℝ)
    (I_tgt : ℝ → (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) → ℝ)
    (hlhs : ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))},
        IsCoulombHeatSolutionOn hn Ω k T u → lhs T u ≤ ∑ i ∈ s, rhs i T u)
    (hI_nn : ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))},
        IsCoulombHeatSolutionOn hn Ω k T u → 0 ≤ I_tgt T u)
    (hI_le : ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))},
        IsCoulombHeatSolutionOn hn Ω k T u →
        I_tgt T u ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (u T x) ^ 2)
    (hrhs : ∀ i ∈ s, ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))},
        IsCoulombHeatSolutionOn hn Ω k T u →
        rhs i T u ≤ (N_i i * Real.exp (N_i i / T) *
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (u 0 x) ^ 2) ^ (1 - α_i i) *
          (I_tgt T u) ^ (α_i i)) :
    ∃ N : ℝ, 1 ≤ N ∧ ∃ α : ℝ, α ∈ Ioo (0 : ℝ) 1 ∧
      ∀ {T : ℝ}, 0 < T → T ≤ 1 →
        ∀ {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))},
          IsCoulombHeatSolutionOn hn Ω k T u →
          lhs T u ≤ (N * Real.exp (N / T) *
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (u 0 x) ^ 2) ^ (1 - α) *
            (I_tgt T u) ^ α := by
  let α : ℝ := s.inf' hs α_i
  obtain ⟨i₀, hi₀, hα_eq⟩ := Finset.exists_mem_eq_inf' hs α_i
  have hα_pos : 0 < α := by dsimp only [α]; rw [hα_eq]; exact (hα_i i₀ hi₀).1
  have hα_lt1 : α < 1 := by dsimp only [α]; rw [hα_eq]; exact (hα_i i₀ hi₀).2
  let N₀ : ℝ := max (max 1 (Real.exp (4 * k ^ 2))) (s.sup' hs N_i)
  have hN₀_ge : max 1 (Real.exp (4 * k ^ 2)) ≤ N₀ := le_max_left _ _
  have hN₀_nn : 0 ≤ N₀ := le_trans zero_le_one ((le_max_left _ _).trans hN₀_ge)
  let m : ℝ := (s.card : ℝ)
  have hm : 1 ≤ m := by
    have : 1 ≤ s.card := hs.card_pos
    dsimp only [m]
    exact_mod_cast this
  let N : ℝ := max 1 (m ^ (1 / (1 - α)) * N₀)
  refine ⟨N, le_max_left _ _, α, ⟨hα_pos, hα_lt1⟩, fun {T} hT0 hT1 {u} hu ↦ ?_⟩
  set E₀ : ℝ := ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (u 0 x) ^ 2
  have hE₀_nn : 0 ≤ E₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hI0 := hI_nn hT0 hT1 hu
  have hIΩ := hI_le hT0 hT1 hu
  have hterm : ∀ i ∈ s, rhs i T u ≤ (N₀ * Real.exp (N₀ / T) * E₀) ^ (1 - α) * (I_tgt T u) ^ α :=
    fun i hi ↦ by
      have hNi_le : N_i i ≤ N₀ := (Finset.le_sup' N_i hi).trans (le_max_right _ _)
      have hαi := hα_i i hi
      have h1αi : 0 ≤ 1 - α_i i := sub_nonneg.mpr hαi.2.le
      have hexp_le : Real.exp (N_i i / T) ≤ Real.exp (N₀ / T) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hNi_le hT0.le)
      have hbase_le : N_i i * Real.exp (N_i i / T) * E₀ ≤ N₀ * Real.exp (N₀ / T) * E₀ := by
        have hNi0 := hN_i i hi
        gcongr
      have hbase_nn : 0 ≤ N_i i * Real.exp (N_i i / T) * E₀ :=
        mul_nonneg (mul_nonneg (hN_i i hi) (Real.exp_pos _).le) hE₀_nn
      have h1 : rhs i T u ≤ (N₀ * Real.exp (N₀ / T) * E₀) ^ (1 - α_i i) * (I_tgt T u) ^ (α_i i) :=
        (hrhs i hi hT0 hT1 hu).trans
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hbase_nn hbase_le h1αi)
            (Real.rpow_nonneg hI0 _))
      have hmono := interpolation_mono_exponent hN₀_ge hT0 hT1 hu hI0 hIΩ hα_pos
        (Finset.inf'_le α_i hi) hαi.2
      exact h1.trans hmono
  have hsum : lhs T u ≤ m * (N₀ * Real.exp (N₀ / T) * E₀) ^ (1 - α) * (I_tgt T u) ^ α := by
    calc lhs T u ≤ ∑ i ∈ s, rhs i T u := hlhs hT0 hT1 hu
      _ ≤ ∑ _i ∈ s, ((N₀ * Real.exp (N₀ / T) * E₀) ^ (1 - α) * (I_tgt T u) ^ α) :=
          Finset.sum_le_sum hterm
      _ = m * (N₀ * Real.exp (N₀ / T) * E₀) ^ (1 - α) * (I_tgt T u) ^ α := by
          rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [m]; ring
  exact interpolation_absorb_const hm hN₀_nn hT0 hE₀_nn hI0 ⟨hα_pos, hα_lt1⟩ hsum

end Helpers

/-! ### Compact Safety Radius and Interior Ball-Chain Interpolation -/

section BallChain

private lemma exists_pos_ball_subset_of_isCompact {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hK_sub : K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y ∈ K, ball y ρ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  by_cases hKne : K.Nonempty
  · have h_rad : ∀ y : EuclideanSpace ℝ (Fin n),
        ∃ δ : ℝ, 0 < δ ∧ (y ∈ K → ball y δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
      intro y
      by_cases hy : y ∈ K
      · obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp Ω.isOpen y (hK_sub hy)
        exact ⟨δ, hδ_pos, fun _ ↦ hδ_ball⟩
      · exact ⟨1, zero_lt_one, fun h ↦ (hy h).elim⟩
    choose δ hδ_pos hδ_ball using h_rad
    have hcov : K ⊆ ⋃ y ∈ K, ball y (δ y / 2) := fun y hy ↦
      mem_iUnion₂.mpr ⟨y, hy, mem_ball_self (half_pos (hδ_pos y))⟩
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hK.elim_finite_subcover_image
      (fun y _ ↦ isOpen_ball) hcov
    let s : Finset (EuclideanSpace ℝ (Fin n)) := ht_fin.toFinset
    have hs_sub : ∀ y ∈ s, y ∈ K := fun y hy ↦ ht_sub (ht_fin.mem_toFinset.mp hy)
    have hs_cov : K ⊆ ⋃ y ∈ s, ball y (δ y / 2) := by
      intro y hy
      obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.mp (ht_cov hy)
      exact mem_iUnion₂.mpr ⟨c, ht_fin.mem_toFinset.mpr hc, hyc⟩
    have hs_ne : s.Nonempty := by
      obtain ⟨y₀, hy₀⟩ := hKne
      obtain ⟨c, hc, _⟩ := mem_iUnion₂.mp (hs_cov hy₀)
      exact ⟨c, hc⟩
    let ρ : ℝ := s.inf' hs_ne fun c ↦ δ c / 2
    obtain ⟨c₀, hc₀, hρ_eq⟩ := Finset.exists_mem_eq_inf' hs_ne fun c ↦ δ c / 2
    have hρ_pos : 0 < ρ := by
      dsimp only [ρ]; rw [hρ_eq]; exact half_pos (hδ_pos c₀)
    refine ⟨ρ, hρ_pos, fun y hy z hz ↦ ?_⟩
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.mp (hs_cov hy)
    have hρ_le : ρ ≤ δ c / 2 := Finset.inf'_le (fun c ↦ δ c / 2) hc
    have hzc : dist z c < δ c := by
      calc dist z c ≤ dist z y + dist y c := dist_triangle z y c
        _ < ρ + δ c / 2 := add_lt_add (mem_ball.mp hz) (mem_ball.mp hyc)
        _ ≤ δ c / 2 + δ c / 2 := add_le_add hρ_le le_rfl
        _ = δ c := add_halves _
    exact hδ_ball c (hs_sub c hc) hzc
  · refine ⟨1, zero_lt_one, fun y hy ↦ (hKne ⟨y, hy⟩).elim⟩

private noncomputable def chainParam (m j : ℕ) : unitInterval :=
  ⟨min ((j : ℝ) / (m : ℝ)) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩

private lemma chainParam_zero (m : ℕ) : chainParam m 0 = 0 := by
  ext; simp [chainParam]

private lemma chainParam_self {m : ℕ} (hm : 0 < m) : chainParam m m = 1 := by
  ext
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  simp [chainParam, hm0]

private lemma dist_chainParam_succ {m j : ℕ} (hm : 0 < m) (hj : j < m) :
    dist (chainParam m j) (chainParam m (j + 1)) = 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hj1 : (j : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hj.le)
  have hj2 : ((j + 1 : ℕ) : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hj)
  rw [Subtype.dist_eq]
  change |min ((j : ℝ) / m) 1 - min (((j + 1 : ℕ) : ℝ) / m) 1| = 1 / m
  rw [min_eq_left hj1, min_eq_left hj2, Nat.cast_succ]
  have heq : (j : ℝ) / m - ((j : ℝ) + 1) / m = -(1 / m) := by ring
  rw [heq, abs_neg, abs_of_pos (one_div_pos.mpr hm_pos)]

/-- **Interior ball-chain interpolation**: in a bounded connected open set `Ω ⊂ ℝⁿ` (`3 ≤ n`),
any interior ball `ball x₁ r₁` with `0 < r₁ ≤ 1` and `ball x₁ (2 * r₁) ⊆ Ω` is controlled by
any target interior ball `ball x₀ r₀ ⊆ Ω` (`r₀ > 0`) via constants `N ≥ 1` and `α ∈ (0, 1)`
independent of `T ∈ (0, 1]` and the solution `u`. -/
theorem interior_ball_chain_interpolation {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (k : ℝ) {x₀ x₁ : EuclideanSpace ℝ (Fin n)} {r₀ r₁ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₁1 : r₁ ≤ 1)
    (hball₀ : ball x₀ r₀ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hball₁ : ball x₁ (2 * r₁) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ N : ℝ, 1 ≤ N ∧ ∃ α : ℝ, α ∈ Ioo (0 : ℝ) 1 ∧
      ∀ {T : ℝ}, 0 < T → T ≤ 1 →
        ∀ {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))},
          IsCoulombHeatSolutionOn hn Ω k T u →
          ∫ x in ball x₁ r₁, (u T x) ^ 2 ≤
            (N * Real.exp (N / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2) ^ (1 - α) *
              (∫ x in ball x₀ r₀, (u T x) ^ 2) ^ α := by
  have hx₁ : x₁ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    hball₁ (mem_ball_self (by positivity))
  have hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    hball₀ (mem_ball_self hr₀)
  have hpc : IsPathConnected (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    Ω.isOpen.isConnected_iff_isPathConnected.mp hconn
  have hjoined : JoinedIn (Ω : Set (EuclideanSpace ℝ (Fin n))) x₁ x₀ :=
    hpc.joinedIn x₁ hx₁ x₀ hx₀
  let γ : Path x₁ x₀ := hjoined.somePath
  have hγ_sub : range γ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    rintro y ⟨t, rfl⟩
    exact hjoined.somePath_mem t
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ :=
    exists_pos_ball_subset_of_isCompact (isCompact_range γ.continuous) hγ_sub
  let r : ℝ := min (min (r₁ / 2) (r₀ / 2)) (min (1 / 6) (ρ / 3))
  have hr_pos : 0 < r := lt_min (lt_min (half_pos hr₁) (half_pos hr₀))
    (lt_min (by norm_num) (by positivity))
  have hr_lt_r₁ : r < r₁ := by
    have h1 : r ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hr_le_r₀ : r ≤ r₀ := by
    have h1 : r ≤ r₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have h2r_le1 : 2 * r ≤ 1 := by
    have h1 : r ≤ 1 / 6 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have h3r_le_ρ : 3 * r ≤ ρ := by
    have h1 : r ≤ ρ / 3 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have huc : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous γ.continuous
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp huc r hr_pos
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hη_pos
  let m : ℕ := m₀ + 1
  have hm_pos : 0 < m := Nat.succ_pos m₀
  have hm_lt : 1 / (m : ℝ) < η := by simpa [m, Nat.cast_succ] using hm₀
  let y : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ γ (chainParam m j)
  have hy0 : y 0 = x₁ := by simp [y, chainParam_zero]
  have hym : y m = x₀ := by simp [y, chainParam_self hm_pos]
  have hy_3r_sub : ∀ j : ℕ, ball (y j) (3 * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    fun j ↦ (ball_subset_ball h3r_le_ρ).trans (hρ_ball (y j) (mem_range_self _))
  have hy_2r_sub : ∀ j : ℕ, ball (y j) (2 * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    fun j ↦ (ball_subset_ball (by linarith)).trans (hy_3r_sub j)
  have hy_r_sub : ∀ j : ℕ, ball (y j) r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    fun j ↦ (ball_subset_ball (by linarith)).trans (hy_2r_sub j)
  have hstep_sub : ∀ j < m, ball (y j) r ⊆ ball (y (j + 1)) (2 * r) := by
    intro j hj z hz
    have hdist_param : dist (chainParam m j) (chainParam m (j + 1)) < η := by
      rw [dist_chainParam_succ hm_pos hj]; exact hm_lt
    have hdist_y : dist (y j) (y (j + 1)) < r := hη hdist_param
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z (y j) (y (j + 1))]
  obtain ⟨N₀, hN₀, hstep0_all⟩ := interpolation_upto_boundary hn hΩ k
    (R := r₁) (δ := 1 / 4) hr₁ hr₁1 (by norm_num) (by norm_num)
  obtain ⟨θ₀, hθ₀, hstep0⟩ := hstep0_all hr_pos hr_lt_r₁
  let α₀ : ℝ := 1 - θ₀
  have hα₀ : α₀ ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hθ₀.2, sub_lt_self _ hθ₀.1⟩
  have hθ₀_eq : 1 - α₀ = θ₀ := by dsimp [α₀]; ring
  have hball_x₁_sub : ball x₁ ((1 + 2 * (1 / 4 : ℝ)) * r₁) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (ball_subset_ball (by nlinarith)).trans hball₁
  have hball_x₁_r₁ : ball x₁ r₁ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (ball_subset_ball (by linarith)).trans hball₁
  have hstar₀ : StarConvex ℝ x₁ ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩
      ball x₁ ((1 + 2 * (1 / 4 : ℝ)) * r₁)) := by
    rw [inter_eq_right.mpr hball_x₁_sub]
    exact (convex_ball _ _).starConvex (mem_ball_self (by positivity))
  have hball_x₁_r : ball x₁ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (ball_subset_ball hr_lt_r₁.le).trans hball_x₁_r₁
  obtain ⟨Nc, hNc, hchain_all⟩ := interpolation_upto_boundary hn hΩ k
    (R := 2 * r) (δ := 1 / 4) (by positivity) h2r_le1 (by norm_num) (by norm_num)
  obtain ⟨θc, hθc, hchain⟩ := hchain_all hr_pos (by linarith)
  let αc : ℝ := 1 - θc
  have hαc : αc ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hθc.2, sub_lt_self _ hθc.1⟩
  have hθc_eq : 1 - αc = θc := by dsimp [αc]; ring
  let N : ℝ := max N₀ Nc
  have hN_ge1 : 1 ≤ N := hN₀.trans (le_max_left _ _)
  have hN₀_le : N₀ ≤ N := le_max_left _ _
  have hNc_le : Nc ≤ N := le_max_right _ _
  have h0_est : ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))},
        IsCoulombHeatSolutionOn hn Ω k T u →
        ∫ x in ball x₁ r₁, (u T x) ^ 2 ≤
          (N * Real.exp (N / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2) ^ (1 - α₀) *
            (∫ x in ball (y 0) r, (u T x) ^ 2) ^ α₀ := by
    intro T hT0 hT1 u hu
    have hraw := hstep0 hx₁ hball_x₁_r hstar₀ hT0 hT1 hu
    have h1θ₀ : 1 - θ₀ = α₀ := rfl
    rw [inter_eq_right.mpr hball_x₁_r₁, h1θ₀, ← hθ₀_eq] at hraw
    have hrhs_eq : ∫ x in ball x₁ r, (u T x) ^ 2 = ∫ x in ball (y 0) r, (u T x) ^ 2 := by rw [hy0]
    rw [hrhs_eq] at hraw
    have hE₀_nn : 0 ≤ ∫ x in (Ω : Set _), (u 0 x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp_le : Real.exp (N₀ / T) ≤ Real.exp (N / T) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hN₀_le hT0.le)
    have hE_le : N₀ * Real.exp (N₀ / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2 ≤
        N * Real.exp (N / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2 := by
      have hN₀_nn : 0 ≤ N₀ := by linarith
      gcongr
    have hfac_nn : 0 ≤ N₀ * Real.exp (N₀ / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2 := by
      have hN₀_nn : 0 ≤ N₀ := by linarith
      positivity
    have hfac_le : (N₀ * Real.exp (N₀ / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2) ^ (1 - α₀) ≤
        (N * Real.exp (N / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2) ^ (1 - α₀) :=
      Real.rpow_le_rpow hfac_nn hE_le (sub_nonneg.mpr hα₀.2.le)
    exact hraw.trans (mul_le_mul_of_nonneg_right hfac_le
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) α₀))
  have hc_est : ∀ (j : ℕ), j < m → ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))},
        IsCoulombHeatSolutionOn hn Ω k T u →
        ∫ x in ball (y j) r, (u T x) ^ 2 ≤
          (N * Real.exp (N / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2) ^ (1 - αc) *
            (∫ x in ball (y (j + 1)) r, (u T x) ^ 2) ^ αc := by
    intro j hj T hT0 hT1 u hu
    have hy_mem : y (j + 1) ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      hy_r_sub (j + 1) (mem_ball_self hr_pos)
    have h3r_eq : (1 + 2 * (1 / 4 : ℝ)) * (2 * r) = 3 * r := by ring
    have hstar_j : StarConvex ℝ (y (j + 1)) ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩
        ball (y (j + 1)) ((1 + 2 * (1 / 4 : ℝ)) * (2 * r))) := by
      rw [h3r_eq, inter_eq_right.mpr (hy_3r_sub (j + 1))]
      exact (convex_ball _ _).starConvex (mem_ball_self (by positivity))
    have hraw := hchain hy_mem (hy_r_sub (j + 1)) hstar_j hT0 hT1 hu
    have h1θc : 1 - θc = αc := rfl
    rw [inter_eq_right.mpr (hy_2r_sub (j + 1)), h1θc, ← hθc_eq] at hraw
    have hmono : ∫ x in ball (y j) r, (u T x) ^ 2 ≤
        ∫ x in ball (y (j + 1)) (2 * r), (u T x) ^ 2 :=
      setIntegral_mono_set ((integrableOn_sq_of_lp Ω (u T)).mono_set (hy_2r_sub (j + 1)))
        (.of_forall fun _ ↦ sq_nonneg _) (hstep_sub j hj).eventuallySubset
    have hE₀_nn : 0 ≤ ∫ x in (Ω : Set _), (u 0 x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp_le : Real.exp (Nc / T) ≤ Real.exp (N / T) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hNc_le hT0.le)
    have hE_le : Nc * Real.exp (Nc / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2 ≤
        N * Real.exp (N / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2 := by
      have hNc_nn : 0 ≤ Nc := by linarith
      gcongr
    have hfac_nn : 0 ≤ Nc * Real.exp (Nc / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2 := by
      have hNc_nn : 0 ≤ Nc := by linarith
      positivity
    have hfac_le : (Nc * Real.exp (Nc / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2) ^ (1 - αc) ≤
        (N * Real.exp (N / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2) ^ (1 - αc) :=
      Real.rpow_le_rpow hfac_nn hE_le (sub_nonneg.mpr hαc.2.le)
    exact (hmono.trans hraw).trans (mul_le_mul_of_nonneg_right hfac_le
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) αc))
  have hchain_ind : ∀ j ≤ m, ∃ β : ℝ, β ∈ Ioo (0 : ℝ) 1 ∧
      ∀ {T : ℝ}, 0 < T → T ≤ 1 →
        ∀ {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))},
          IsCoulombHeatSolutionOn hn Ω k T u →
          ∫ x in ball x₁ r₁, (u T x) ^ 2 ≤
            (N * Real.exp (N / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2) ^ (1 - β) *
              (∫ x in ball (y j) r, (u T x) ^ 2) ^ β := by
    intro j hj
    induction j with
    | zero => exact ⟨α₀, hα₀, h0_est⟩
    | succ j ih =>
      obtain ⟨β, hβ, hβ_est⟩ := ih (Nat.le_of_succ_le hj)
      have hβα : β * αc ∈ Ioo (0 : ℝ) 1 :=
        ⟨mul_pos hβ.1 hαc.1, by nlinarith [hβ.1, hβ.2, hαc.1, hαc.2]⟩
      refine ⟨β * αc, hβα, fun {T} hT0 hT1 {u} hu ↦ ?_⟩
      have hE0 : 0 ≤ N * Real.exp (N / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2 := by
        have hE₀_nn : 0 ≤ ∫ x in (Ω : Set _), (u 0 x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
        positivity
      exact interpolation_chain_step (integral_nonneg fun _ ↦ sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _) hE0 hαc hβ
        (hβ_est hT0 hT1 hu) (hc_est j hj hT0 hT1 hu)
  obtain ⟨α, hα, hm_est⟩ := hchain_ind m le_rfl
  refine ⟨N, hN_ge1, α, hα, fun {T} hT0 hT1 {u} hu ↦ ?_⟩
  have h_end := hm_est hT0 hT1 hu
  rw [hym] at h_end
  have hmono_end : ∫ x in ball x₀ r, (u T x) ^ 2 ≤ ∫ x in ball x₀ r₀, (u T x) ^ 2 :=
    setIntegral_mono_set ((integrableOn_sq_of_lp Ω (u T)).mono_set hball₀)
      (.of_forall fun _ ↦ sq_nonneg _) (ball_subset_ball hr_le_r₀).eventuallySubset
  have hrpow_end : (∫ x in ball x₀ r, (u T x) ^ 2) ^ α ≤
      (∫ x in ball x₀ r₀, (u T x) ^ 2) ^ α :=
    Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hmono_end hα.1.le
  have hE_rpow : 0 ≤ (N * Real.exp (N / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2) ^ (1 - α) := by
    have hE₀_nn : 0 ≤ ∫ x in (Ω : Set _), (u 0 x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    exact Real.rpow_nonneg (by positivity) _
  exact h_end.trans (mul_le_mul_of_nonneg_left hrpow_end hE_rpow)

end BallChain

/-! ### Compact Interior Interpolation (`Eq. (3.21)` in `Theorem 2`) -/

section CompactInterior

/-- **Compact interior interpolation (`Eq. (3.21)`)**: for a bounded connected open set
`Ω ⊂ ℝⁿ` (`3 ≤ n`), compact `K₁ ⊆ Ω`, and `K₂ ⊆ Ω` with `(interior K₂).Nonempty`, there exist
`N₁ ≥ 1` and `α₁ ∈ (0, 1)` independent of `T ∈ (0, 1]` and the solution `u` such that
`∫_{K₁} (u T)² ≤ (N₁ exp(N₁ / T) ∫_Ω (u 0)²) ^ (1 - α₁) * (∫_{K₂} (u T)²) ^ α₁`. -/
theorem compact_interior_interpolation {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (k : ℝ) {K₁ K₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hK₁ : IsCompact K₁)
    (hK₁_sub : K₁ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hK₂_sub : K₂ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hK₂_int : (interior K₂).Nonempty) :
    ∃ N₁ : ℝ, 1 ≤ N₁ ∧ ∃ α₁ : ℝ, α₁ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ {T : ℝ}, 0 < T → T ≤ 1 →
        ∀ {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))},
          IsCoulombHeatSolutionOn hn Ω k T u →
          ∫ x in K₁, (u T x) ^ 2 ≤
            (N₁ * Real.exp (N₁ / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2) ^ (1 - α₁) *
              (∫ x in K₂, (u T x) ^ 2) ^ α₁ := by
  by_cases hK₁_ne : K₁.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hK₂_int
    obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    have hball₀_K₂ : ball x₀ r₀ ⊆ K₂ := hr₀_ball.trans interior_subset
    have hball₀_Ω : ball x₀ r₀ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      hball₀_K₂.trans hK₂_sub
    obtain ⟨ρ, hρ_pos, hρ_ball⟩ := exists_pos_ball_subset_of_isCompact hK₁ hK₁_sub
    let r : ℝ := min (1 / 2 : ℝ) (ρ / 3)
    have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
    have hr1 : r ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have h2r_le : 2 * r ≤ ρ := by
      have h1 : r ≤ ρ / 3 := min_le_right _ _
      linarith
    have hcov : K₁ ⊆ ⋃ y ∈ K₁, ball y r := fun y hy ↦ mem_iUnion₂.mpr ⟨y, hy, mem_ball_self hr_pos⟩
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hK₁.elim_finite_subcover_image
      (fun y _ ↦ isOpen_ball) hcov
    let s : Finset (EuclideanSpace ℝ (Fin n)) := ht_fin.toFinset
    have hs_sub : ∀ y ∈ s, y ∈ K₁ := fun y hy ↦ ht_sub (ht_fin.mem_toFinset.mp hy)
    have hs_cov : K₁ ⊆ ⋃ y ∈ s, ball y r := by
      intro y hy
      obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.mp (ht_cov hy)
      exact mem_iUnion₂.mpr ⟨c, ht_fin.mem_toFinset.mpr hc, hyc⟩
    have hs_ne : s.Nonempty := by
      obtain ⟨y₀, hy₀⟩ := hK₁_ne
      obtain ⟨c, hc, _⟩ := mem_iUnion₂.mp (hs_cov hy₀)
      exact ⟨c, hc⟩
    have h_each : ∀ y : EuclideanSpace ℝ (Fin n),
        ∃ N_y : ℝ, 1 ≤ N_y ∧ ∃ α_y : ℝ, α_y ∈ Ioo (0 : ℝ) 1 ∧
          (y ∈ K₁ → ∀ {T : ℝ}, 0 < T → T ≤ 1 →
            ∀ {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))},
              IsCoulombHeatSolutionOn hn Ω k T u →
              ∫ x in ball y r, (u T x) ^ 2 ≤
                (N_y * Real.exp (N_y / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2) ^ (1 - α_y) *
                  (∫ x in ball x₀ r₀, (u T x) ^ 2) ^ α_y) := by
      intro y
      by_cases hy : y ∈ K₁
      · obtain ⟨Ny, hNy, αy, hαy, hby⟩ := interior_ball_chain_interpolation hn hΩ hconn k
          hr₀_pos hr_pos hr1 hball₀_Ω ((ball_subset_ball h2r_le).trans (hρ_ball y hy))
        exact ⟨Ny, hNy, αy, hαy, fun _ ↦ hby⟩
      · exact ⟨1, le_rfl, 1 / 2, ⟨by norm_num, by norm_num⟩, fun h ↦ (hy h).elim⟩
    choose N_i hN_i α_i hα_i h_ball using h_each
    refine interpolation_combine_finset hn k s hs_ne N_i α_i
      (fun y hy ↦ le_trans zero_le_one (hN_i y)) (fun y _ ↦ hα_i y)
      (fun T u ↦ ∫ x in K₁, (u T x) ^ 2)
      (fun y T u ↦ ∫ x in ball y r, (u T x) ^ 2)
      (fun T u ↦ ∫ x in K₂, (u T x) ^ 2)
      (fun {T} _ _ {u} _ ↦ setIntegral_sq_le_sum_finset_of_subset s (fun y ↦ ball y r) hs_cov
        (fun y hy ↦ ⟨(ball_subset_ball (by linarith)).trans (hρ_ball y (hs_sub y hy)),
          measurableSet_ball⟩) (u T))
      (fun {_} _ _ {_} _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun {T} _ _ {u} _ ↦ setIntegral_mono_set (integrableOn_sq_of_lp Ω (u T))
        (.of_forall fun _ ↦ sq_nonneg _) hK₂_sub.eventuallySubset)
      (fun y hy {T} hT0 hT1 {u} hu ↦ ?_)
    have hball_est := h_ball y (hs_sub y hy) hT0 hT1 hu
    have hK₂_mono : ∫ x in ball x₀ r₀, (u T x) ^ 2 ≤ ∫ x in K₂, (u T x) ^ 2 :=
      setIntegral_mono_set ((integrableOn_sq_of_lp Ω (u T)).mono_set hK₂_sub)
        (.of_forall fun _ ↦ sq_nonneg _) hball₀_K₂.eventuallySubset
    have hrpow : (∫ x in ball x₀ r₀, (u T x) ^ 2) ^ (α_i y) ≤
        (∫ x in K₂, (u T x) ^ 2) ^ (α_i y) :=
      Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hK₂_mono (hα_i y).1.le
    have hE_rpow : 0 ≤ (N_i y * Real.exp (N_i y / T) *
        ∫ x in (Ω : Set _), (u 0 x) ^ 2) ^ (1 - α_i y) := by
      have hN0 : 0 ≤ N_i y := le_trans zero_le_one (hN_i y)
      have hE₀_nn : 0 ≤ ∫ x in (Ω : Set _), (u 0 x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      exact Real.rpow_nonneg (by positivity) _
    exact hball_est.trans (mul_le_mul_of_nonneg_left hrpow hE_rpow)
  · rw [not_nonempty_iff_eq_empty] at hK₁_ne
    refine ⟨1, le_rfl, 1 / 2, ⟨by norm_num, by norm_num⟩, fun {T} _ _ {u} _ ↦ ?_⟩
    rw [hK₁_ne, setIntegral_empty]
    have h1 : 0 ≤ (1 * Real.exp (1 / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2) ^ (1 - (1 / 2 : ℝ)) :=
      Real.rpow_nonneg (mul_nonneg (mul_nonneg zero_le_one (Real.exp_pos _).le)
        (integral_nonneg fun _ ↦ sq_nonneg _)) _
    have h2 : 0 ≤ (∫ x in K₂, (u T x) ^ 2) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _
    exact mul_nonneg h1 h2

end CompactInterior

end Papers.arxiv_1707_07744

end
