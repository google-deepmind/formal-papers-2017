module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel R. Figueiredo, Giulio Iacobelli,
   Roberto I. Oliveira, Bruce Reed, Rodrigo Ribeiro, "Building your path to escape from home",
   arXiv:1709.10506, https://arxiv.org/abs/1709.10506. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1709_10506.RayForgetfulness

import PaperLib.Probability.Martingale.Azuma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Martingale.Basic
import Papers.arxiv_1709_10506.SpeedMartingale
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Empirical-Measure Concentration for Finite Starts (`Lemma 6.5`)

Formalizes (under standard Lean axioms) Lemma 6.5 (`\label{lemma:ME}`) of `arXiv:1709.10506`:
exponential-plus-polynomial concentration of empirical averages `P̂_n ψ` of bounded `r`-local
functions around the finite-horizon semi-infinite ray expectation `𝔼_{Q*, v_0, p}[P̂_q ψ]`
uniformly over `p ∈ [p₀, 1]` and all finite initial states `(T₀, x₀)`.

## Main declarations

- `meErrBound`: quantitative local-memory and degree-threshold error term `err(q, r)` appearing in
  Lemma 6.5.
- `exists_empiricalMeasure_concentration_uniform`: **Lemma 6.5 (`\label{lemma:ME}`)** — uniform
  Azuma + Markov + degree-tail concentration estimate for `|P̂_n ψ - 𝔼_{Q*, v_0, p}[P̂_q ψ]|`.

## Source correspondence

- `finiteinfinite.tex` (`arXiv:1709.10506`, §6.6,
  lines 469–641): `meErrBound`, `exists_empiricalMeasure_concentration_uniform`.

## Formalization notes

None (the proof in `finiteinfinite.tex` lines 507/610/637 writes `F_{jq-1}` and intersects over
`0 ≤ t ≤ q`, whereas partitioning over `[j * q, j * q + q)` with `Filtration.piLE (j * q)` and
bounding the block-average tail directly via Markov's inequality and Lemma 5.3 yields the verbatim
stated inequality).
-/

public section

namespace Papers.arxiv_1709_10506

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Error Functional and Trajectory Helpers -/

/-- Quantitative comparison error `err(q, r)` appearing in Lemma 6.5 (`\label{lemma:ME}`). -/
noncomputable def meErrBound (C α p : ℝ) (s₀ : BGRWState) (r q : ℕ) : ℝ :=
  4 * rayHitProb p r q +
    ((r : ℝ) * (2 : ℝ) ^ (2 * r) / ((q : ℝ) * p ^ (2 * r))) *
      (⌈(Real.log (2 * (q : ℝ) + (s₀.verts.ncard : ℝ)) + 17 * Real.log (q : ℝ) +
        α * (s₀.maxDeg : ℝ) * Real.log C) / α⌉₊ : ℝ) +
    1 / (q : ℝ)

/-- Definitional expansion of `meErrBound`. -/
theorem meErrBound_def (C α p : ℝ) (s₀ : BGRWState) (r q : ℕ) :
    meErrBound C α p s₀ r q =
      4 * rayHitProb p r q +
        ((r : ℝ) * (2 : ℝ) ^ (2 * r) / ((q : ℝ) * p ^ (2 * r))) *
          (⌈(Real.log (2 * (q : ℝ) + (s₀.verts.ncard : ℝ)) + 17 * Real.log (q : ℝ) +
            α * (s₀.maxDeg : ℝ) * Real.log C) / α⌉₊ : ℝ) +
        1 / (q : ℝ) := by rfl

private lemma ae_treeBGRWLaw_isFiniteTree (s₀ : BGRWState) (hs₀ : IsFiniteBGRW s₀) (p : ℝ) :
    ∀ᵐ ω ∂(treeBGRWLaw (Measure.dirac s₀.toTreeClass) p), ∀ t : ℕ, IsFiniteTree (ω t) := by
  have hae_valid :
      ∀ᵐ η ∂(bgrwStateLaw s₀ p), ∀ t : ℕ, IsValidBGRWStep (η t) (η (t + 1)) := by
    simpa only [bgrwStateLaw_def] using ae_bgrwLaw_isValidBGRWStep p (Measure.dirac s₀)
  have hae_fin : ∀ᵐ η ∂(bgrwStateLaw s₀ p), ∀ t : ℕ, IsFiniteBGRW (η t) := by
    filter_upwards [bgrwStateLaw_ae_zero s₀ p, hae_valid] with η h0 hv t
    induction t with
    | zero => exact h0 ▸ hs₀
    | succ t ih =>
      rcases (isValidBGRWStep_iff _ _).mp (hv t) with ⟨_, _, hEq⟩ | ⟨_, hEq⟩ | ⟨_, _, hEq⟩
      · change (η (t + 1)).verts.Finite
        rw [hEq, BGRWState.verts_jumpTo]
        exact ih
      · change (η (t + 1)).verts.Finite
        rw [hEq]
        exact ih
      · change (η (t + 1)).verts.Finite
        rw [hEq, BGRWState.verts_jumpTo, BGRWState.verts_addLeafAtPos]
        exact ih.insert _
  have hm_proj : Measurable (fun (η : ℕ → BGRWState) (t : ℕ) ↦ (η t).toTreeClass) :=
    measurable_pi_iff.mpr fun t ↦ measurable_toTreeClass.comp (measurable_pi_apply t)
  have hm_set : MeasurableSet {ω : ℕ → RootedTreeClass | ∀ t : ℕ, IsFiniteTree (ω t)} := by
    have heq : {ω : ℕ → RootedTreeClass | ∀ t : ℕ, IsFiniteTree (ω t)} =
        ⋂ t : ℕ, (fun ω : ℕ → RootedTreeClass ↦ ω t) ⁻¹' {x | IsInfiniteTree x}ᶜ := by
      ext ω
      simp [not_isInfiniteTree_iff]
    rw [heq]
    exact MeasurableSet.iInter fun t ↦
      measurableSet_setOf_isInfiniteTree.compl.preimage (measurable_pi_apply t)
  rw [← bgrwStateLaw_map_toTreeClass s₀ p, ae_map_iff hm_proj.aemeasurable hm_set]
  filter_upwards [hae_fin] with η hη t
  exact (isFiniteTree_toTreeClass_iff (η t)).mpr (hη t)

private lemma deterministic_tail_avg_lt {ψ : RootedTreeClass → ℝ} (hB : ∀ x, |ψ x| ≤ 1)
    {q n : ℕ} (hq : 1 ≤ q) (hqn : q < n) (ω : ℕ → RootedTreeClass) :
    let k := n / q
    |∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass) -
        ∫ x, ψ x ∂(empiricalMeasure (k * q - 1) ω : Measure RootedTreeClass)| <
      2 * (q : ℝ) / (n : ℝ) := by
  intro k
  have hk : 1 ≤ k := Nat.div_pos hqn.le hq
  have hkq_pos : 1 ≤ k * q := Nat.mul_pos hk hq
  have hkq_le : k * q ≤ n := Nat.div_mul_le_self n q
  let s := n % q
  have hs_lt : s < q := Nat.mod_lt n hq
  have hn_eq : n = k * q + s := by
    dsimp only [k, s]
    rw [mul_comm]
    exact (Nat.div_add_mod n q).symm
  have hsub_add : k * q - 1 + 1 = k * q := Nat.sub_add_cancel hkq_pos
  have hemp_n :
      ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass) =
        ((n : ℝ) + 1)⁻¹ * (∑ t ∈ Finset.range (k * q), ψ (ω t) +
          ∑ i ∈ Finset.range (s + 1), ψ (ω (k * q + i))) := by
    rw [empiricalMeasure_integral, show n + 1 = k * q + (s + 1) by omega, Finset.sum_range_add]
  have hkq_cast : ((k * q - 1 : ℕ) : ℝ) + 1 = ((k * q : ℕ) : ℝ) := by
    exact_mod_cast hsub_add
  have hemp_kq :
      ∫ x, ψ x ∂(empiricalMeasure (k * q - 1) ω : Measure RootedTreeClass) =
        ((k * q : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (k * q), ψ (ω t) := by
    rw [empiricalMeasure_integral, hkq_cast, hsub_add]
  have hkq_r : (0 : ℝ) < ((k * q : ℕ) : ℝ) := by exact_mod_cast hkq_pos
  have hn1_r : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdiff :
      ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass) -
          ∫ x, ψ x ∂(empiricalMeasure (k * q - 1) ω : Measure RootedTreeClass) =
        (-(((s : ℝ) + 1) / ((n : ℝ) + 1))) *
            (((k * q : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (k * q), ψ (ω t)) +
          ((n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (s + 1), ψ (ω (k * q + i)) := by
    rw [hemp_n, hemp_kq]
    have hnr : (n : ℝ) = ((k * q : ℕ) : ℝ) + (s : ℝ) := by exact_mod_cast hn_eq
    field_simp [hkq_r.ne', hn1_r.ne']
    rw [hnr]
    ring
  have hbd1 : |((k * q : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (k * q), ψ (ω t)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hkq_r)]
    calc ((k * q : ℕ) : ℝ)⁻¹ * |∑ t ∈ Finset.range (k * q), ψ (ω t)|
        ≤ ((k * q : ℕ) : ℝ)⁻¹ * ∑ _ ∈ Finset.range (k * q), (1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ hB (ω t)))
            (by positivity)
      _ = ((k * q : ℕ) : ℝ)⁻¹ * ((k * q : ℕ) : ℝ) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ = 1 := inv_mul_cancel₀ hkq_r.ne'
  have hbd2 : |∑ i ∈ Finset.range (s + 1), ψ (ω (k * q + i))| ≤ (s : ℝ) + 1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hB _).trans_eq ?_)
    simp [Nat.cast_add, Nat.cast_one]
  have hle :
      |∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass) -
          ∫ x, ψ x ∂(empiricalMeasure (k * q - 1) ω : Measure RootedTreeClass)| ≤
        2 * (((s : ℝ) + 1) / ((n : ℝ) + 1)) := by
    rw [hdiff]
    have h1 : |(-(((s : ℝ) + 1) / ((n : ℝ) + 1))) *
        (((k * q : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (k * q), ψ (ω t))| ≤
        ((s : ℝ) + 1) / ((n : ℝ) + 1) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ ((s : ℝ) + 1) / ((n : ℝ) + 1))]
      exact mul_le_of_le_one_right (by positivity) hbd1
    have h2 : |((n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (s + 1), ψ (ω (k * q + i))| ≤
        ((s : ℝ) + 1) / ((n : ℝ) + 1) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn1_r), ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right hbd2 hn1_r.le
    exact (abs_add_le _ _).trans (by linarith)
  have hs1_le : (s : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hs_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hstrict : 2 * (((s : ℝ) + 1) / ((n : ℝ) + 1)) < 2 * (q : ℝ) / (n : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    calc 2 * (((s : ℝ) + 1) / ((n : ℝ) + 1))
        ≤ 2 * ((q : ℝ) / ((n : ℝ) + 1)) := by gcongr
      _ = 2 * (q : ℝ) / ((n : ℝ) + 1) := by ring
      _ < 2 * (q : ℝ) / (n : ℝ) :=
          div_lt_div_of_pos_left (by positivity) hn_pos (by linarith)
  exact hle.trans_lt hstrict

private lemma sum_range_block_eq {α : Type*} [AddCommMonoid α] (f : ℕ → α) (k q : ℕ) :
    ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range q, f (j * q + i) =
      ∑ t ∈ Finset.range (k * q), f t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]

private lemma sum_shift_succ_mul_le (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) (k : ℕ) {q : ℕ}
    (hq : 1 ≤ q) :
    ∑ j ∈ Finset.range k, f (j * q + q) ≤ ∑ t ∈ Finset.range (k * q + 1), f t := by
  have hrewrite : ∑ j ∈ Finset.range k, f (j * q + q) = ∑ j ∈ Finset.range k, f ((j + 1) * q) :=
    Finset.sum_congr rfl fun j _ ↦ by ring_nf
  rw [hrewrite]
  have hinj : ∀ j₁ ∈ Finset.range k, ∀ j₂ ∈ Finset.range k,
      (j₁ + 1) * q = (j₂ + 1) * q → j₁ = j₂ := fun j₁ _ j₂ _ heq ↦ by
    have := Nat.eq_of_mul_eq_mul_right hq heq
    omega
  refine (Finset.sum_image (f := f) hinj).symm.trans_le ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ?_) (fun t _ _ ↦ hf t)
  rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
  rw [Finset.mem_range] at hj ⊢
  nlinarith

private lemma abs_ray_empirical_succ_diff {ψ : RootedTreeClass → ℝ} (hψm : Measurable ψ)
    (hB : ∀ x, |ψ x| ≤ 1) {q : ℕ} (hq : 1 ≤ q) (p : ℝ) :
    |∫ η, (∫ x, ψ x ∂(empiricalMeasure (q - 1) η : Measure RootedTreeClass))
          ∂(treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p) -
        ∫ η, (∫ x, ψ x ∂(empiricalMeasure q η : Measure RootedTreeClass))
          ∂(treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p)| ≤ 2 / ((q : ℝ) + 1) := by
  let Q := treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p
  let f₁ : (ℕ → RootedTreeClass) → ℝ :=
    fun η ↦ ∫ x, ψ x ∂(empiricalMeasure (q - 1) η : Measure RootedTreeClass)
  let f₂ : (ℕ → RootedTreeClass) → ℝ :=
    fun η ↦ ∫ x, ψ x ∂(empiricalMeasure q η : Measure RootedTreeClass)
  have hf_bdd : ∀ (m : ℕ) (η : ℕ → RootedTreeClass),
      |∫ x, ψ x ∂(empiricalMeasure m η : Measure RootedTreeClass)| ≤ 1 := fun m η ↦ by
    rw [empiricalMeasure_integral, abs_mul,
      abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1))]
    calc ((m : ℝ) + 1)⁻¹ * |∑ t ∈ Finset.range (m + 1), ψ (η t)|
        ≤ ((m : ℝ) + 1)⁻¹ * ∑ _ ∈ Finset.range (m + 1), (1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ hB (η t)))
            (by positivity)
      _ = ((m : ℝ) + 1)⁻¹ * ((m : ℝ) + 1) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
            Nat.cast_add, Nat.cast_one]
      _ = 1 := inv_mul_cancel₀ (by positivity : (m : ℝ) + 1 ≠ 0)
  have hint1 : Integrable f₁ Q := Integrable.of_bound
    (measurable_integral_empiricalMeasure (q - 1) hψm).aestronglyMeasurable 1
    (ae_of_all _ fun η ↦ by simpa [Real.norm_eq_abs] using hf_bdd (q - 1) η)
  have hint2 : Integrable f₂ Q := Integrable.of_bound
    (measurable_integral_empiricalMeasure q hψm).aestronglyMeasurable 1
    (ae_of_all _ fun η ↦ by simpa [Real.norm_eq_abs] using hf_bdd q η)
  have hsub_add : q - 1 + 1 = q := Nat.sub_add_cancel hq
  have hq_cast : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast hsub_add
  have hpt : ∀ η : ℕ → RootedTreeClass, |f₁ η - f₂ η| ≤ 2 / ((q : ℝ) + 1) := fun η ↦ by
    have h1 : f₁ η = (q : ℝ)⁻¹ * ∑ t ∈ Finset.range q, ψ (η t) := by
      dsimp only [f₁]
      rw [empiricalMeasure_integral, hq_cast, hsub_add]
    have h2 : f₂ η =
        ((q : ℝ) + 1)⁻¹ * (∑ t ∈ Finset.range q, ψ (η t) + ψ (η q)) := by
      dsimp only [f₂]
      rw [empiricalMeasure_integral, Finset.sum_range_succ]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have hdiff : f₁ η - f₂ η =
        (1 / ((q : ℝ) * ((q : ℝ) + 1))) * ∑ t ∈ Finset.range q, ψ (η t) -
          ((q : ℝ) + 1)⁻¹ * ψ (η q) := by
      rw [h1, h2]
      field_simp [hq_pos.ne', hq1_pos.ne']
      ring
    rw [hdiff]
    have hs1 : |∑ t ∈ Finset.range q, ψ (η t)| ≤ (q : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ ↦ hB (η t)).trans_eq
        (by simp))
    have ht1 : |(1 / ((q : ℝ) * ((q : ℝ) + 1))) * ∑ t ∈ Finset.range q, ψ (η t)| ≤
        1 / ((q : ℝ) + 1) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / ((q : ℝ) * ((q : ℝ) + 1)))]
      calc (1 / ((q : ℝ) * ((q : ℝ) + 1))) * |∑ t ∈ Finset.range q, ψ (η t)|
          ≤ (1 / ((q : ℝ) * ((q : ℝ) + 1))) * (q : ℝ) :=
              mul_le_mul_of_nonneg_left hs1 (by positivity)
        _ = 1 / ((q : ℝ) + 1) := by field_simp [hq_pos.ne', hq1_pos.ne']
    have ht2 : |((q : ℝ) + 1)⁻¹ * ψ (η q)| ≤ 1 / ((q : ℝ) + 1) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hq1_pos), ← one_div]
      exact mul_le_of_le_one_right (by positivity) (hB (η q))
    calc |(1 / ((q : ℝ) * ((q : ℝ) + 1))) * ∑ t ∈ Finset.range q, ψ (η t) -
            ((q : ℝ) + 1)⁻¹ * ψ (η q)|
        ≤ |(1 / ((q : ℝ) * ((q : ℝ) + 1))) * ∑ t ∈ Finset.range q, ψ (η t)| +
            |((q : ℝ) + 1)⁻¹ * ψ (η q)| := abs_sub _ _
      _ ≤ 1 / ((q : ℝ) + 1) + 1 / ((q : ℝ) + 1) := add_le_add ht1 ht2
      _ = 2 / ((q : ℝ) + 1) := by ring
  rw [← integral_sub hint1 hint2]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ η, |f₁ η - f₂ η| ∂Q
      ≤ ∫ _ : ℕ → RootedTreeClass, (2 / ((q : ℝ) + 1)) ∂Q :=
          integral_mono (hint1.sub hint2).abs (integrable_const _) hpt
    _ = 2 / ((q : ℝ) + 1) := by rw [integral_const, probReal_univ, one_smul]

private lemma rayHitProb_mono_n (p : ℝ) (r : ℕ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    rayHitProb p r n₁ ≤ rayHitProb p r n₂ := by
  rw [rayHitProb_def, rayHitProb_def]
  exact measureReal_mono (fun ω ⟨m, hm, hpos⟩ ↦ ⟨m, hm.trans hn, hpos⟩) (measure_ne_top _ _)

/-! ### 2. Block Martingale Azuma Bound and Markov Degree-Tail Bound -/

private lemma abs_empirical_block_martingale_le (s₀ : BGRWState) (p : ℝ) {ψ : RootedTreeClass → ℝ}
    (hψm : Measurable ψ) (hB : ∀ x, |ψ x| ≤ 1) {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) {ε : ℝ}
    (hε : 0 < ε) :
    let P := treeBGRWLaw (Measure.dirac s₀.toTreeClass) p
    let gFun : RootedTreeClass → ℝ := fun x ↦
      ∫ η, (∫ y, ψ y ∂(empiricalMeasure (q - 1) η : Measure RootedTreeClass))
        ∂(treeBGRWLaw (Measure.dirac x) p)
    P.real {ω | ε ≤ |∫ y, ψ y ∂(empiricalMeasure (k * q - 1) ω : Measure RootedTreeClass) -
        (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, gFun (ω (j * q))|} ≤
      2 * Real.exp (-ε ^ 2 * (k : ℝ) / 32) := by
  intro P gFun
  let empQ : (ℕ → RootedTreeClass) → ℝ :=
    fun η ↦ ∫ y, ψ y ∂(empiricalMeasure (q - 1) η : Measure RootedTreeClass)
  have hm_empQ : Measurable empQ := measurable_integral_empiricalMeasure (q - 1) hψm
  have hsub_add : q - 1 + 1 = q := Nat.sub_add_cancel hq
  have hq_cast : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast hsub_add
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hbd_empQ : ∀ η, |empQ η| ≤ 1 := fun η ↦ by
    dsimp only [empQ]
    rw [empiricalMeasure_integral, hq_cast, hsub_add, abs_mul,
      abs_of_pos (inv_pos.mpr hq_pos)]
    calc (q : ℝ)⁻¹ * |∑ t ∈ Finset.range q, ψ (η t)|
        ≤ (q : ℝ)⁻¹ * ∑ _ ∈ Finset.range q, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ hB (η t)))
            (by positivity)
      _ = (q : ℝ)⁻¹ * (q : ℝ) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ = 1 := inv_mul_cancel₀ hq_pos.ne'
  have hsm_gFun : StronglyMeasurable gFun := by
    let d : RootedTreeClass → (ℕ → RootedTreeClass) → ℝ := fun _ η ↦ empQ η
    have hm_d : Measurable (Function.uncurry d) := hm_empQ.comp measurable_snd
    have hfun : gFun = fun x : RootedTreeClass ↦
        ∫ η, d x η ∂((treeBGRWKernel p).markovChainKernel x) := by
      ext x
      change ∫ η, empQ η ∂(treeBGRWLaw (Measure.dirac x) p) = _
      rw [treeBGRWLaw_def, Kernel.markovChainKernel_apply]
    rw [hfun]
    exact hm_d.stronglyMeasurable.integral_kernel_prod_right
  have hbd_gFun : ∀ x, |gFun x| ≤ 1 := fun x ↦ by
    have h := norm_integral_le_of_norm_le_const (f := empQ)
      (μ := treeBGRWLaw (Measure.dirac x) p) (C := (1 : ℝ))
      (ae_of_all _ fun η ↦ by simpa [Real.norm_eq_abs] using hbd_empQ η)
    simpa [Real.norm_eq_abs, probReal_univ] using h
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → RootedTreeClass)) :=
    { seq := fun m ↦ Filtration.piLE (m * q)
      mono' := fun _ _ h ↦ Filtration.piLE.mono (Nat.mul_le_mul_right q h)
      le' := fun m ↦ Filtration.piLE.le (m * q) }
  let S : ℕ → (ℕ → RootedTreeClass) → ℝ :=
    fun j ω ↦ (q : ℝ)⁻¹ * ∑ i ∈ Finset.range q, ψ (ω (j * q + i))
  have hS_eq : ∀ j ω, S j ω = empQ ((shift RootedTreeClass)^[j * q] ω) := fun j ω ↦ by
    dsimp only [S, empQ]
    rw [empiricalMeasure_integral, hq_cast, hsub_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [shift_iterate_apply, Nat.add_comm]
  have hm_S : ∀ j : ℕ, Measurable[𝒢 (j + 1)] (S j) := fun j ↦ by
    refine Measurable.const_mul (Finset.measurable_sum (Finset.range q) fun i hi ↦ ?_) _
    have hi_lt : i < q := Finset.mem_range.mp hi
    have hle : j * q + i ≤ (j + 1) * q := by nlinarith
    exact (hψm.comp (Filtration.adapted_piLE (j * q + i))).mono (Filtration.piLE.mono hle) le_rfl
  have hm_g : ∀ j : ℕ, Measurable[𝒢 j] (fun ω : ℕ → RootedTreeClass ↦ gFun (ω (j * q))) :=
    fun j ↦ hsm_gFun.measurable.comp (Filtration.adapted_piLE (j * q))
  have hbd_S : ∀ j ω, |S j ω| ≤ 1 := fun j ω ↦ by
    rw [hS_eq]; exact hbd_empQ _
  let M : ℕ → (ℕ → RootedTreeClass) → ℝ :=
    fun m ω ↦ ∑ j ∈ Finset.range m, (S j ω - gFun (ω (j * q)))
  have hM_adp : StronglyAdapted 𝒢 M := fun m ↦ by
    have hfun : M m = ∑ j ∈ Finset.range m, (fun ω ↦ S j ω - gFun (ω (j * q))) := by
      ext ω; simp [M]
    rw [hfun]
    refine Finset.stronglyMeasurable_sum _ fun j hj ↦ ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    have h1 := ((hm_S j).mono (𝒢.mono hj_lt) le_rfl).stronglyMeasurable
    have h2 := ((hm_g j).mono (𝒢.mono hj_lt.le) le_rfl).stronglyMeasurable
    exact h1.sub h2
  have hM_int : ∀ m : ℕ, Integrable (M m) P := fun m ↦ by
    have hfun : M m = ∑ j ∈ Finset.range m, (fun ω ↦ S j ω - gFun (ω (j * q))) := by
      ext ω; simp [M]
    rw [hfun]
    refine integrable_finsetSum' _ fun j _ ↦ Integrable.of_bound ?_ 2 (ae_of_all _ fun ω ↦ ?_)
    · exact (((hm_S j).mono (𝒢.le (j + 1)) le_rfl).sub
        ((hm_g j).mono (𝒢.le j) le_rfl)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith [hbd_S j ω, hbd_gFun (ω (j * q))])
  have hM_ce : ∀ j : ℕ, P[M (j + 1) - M j | 𝒢 j] =ᵐ[P] 0 := fun j ↦ by
    have hstep : M (j + 1) - M j = fun ω ↦ S j ω - gFun (ω (j * q)) := by
      ext ω; simp only [Pi.sub_apply, M, Finset.sum_range_succ]; ring
    rw [hstep]
    have hint_emp : Integrable empQ (markovChainLaw
        ((treeBGRWKernel p ^ (j * q) : Kernel _ _) ∘ₘ Measure.dirac s₀.toTreeClass)
        (treeBGRWKernel p)) :=
      Integrable.of_bound hm_empQ.aestronglyMeasurable 1
        (ae_of_all _ fun η ↦ by simpa [Real.norm_eq_abs] using hbd_empQ η)
    have hmc := Measure.condExp_shift_iterate_markovChainLaw (Measure.dirac s₀.toTreeClass)
      (treeBGRWKernel p) (j * q) hint_emp
    have hce_S : P[S j | 𝒢 j] =ᵐ[P] fun ω ↦ gFun (ω (j * q)) := by
      have heqS : (fun ω ↦ empQ ((shift RootedTreeClass)^[j * q] ω)) = S j :=
        funext fun ω ↦ (hS_eq j ω).symm
      simpa only [← treeBGRWLaw_def, heqS] using hmc
    have hIntS : Integrable (S j) P := Integrable.of_bound
      ((hm_S j).mono (𝒢.le (j + 1)) le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hbd_S j ω)
    have hIntg : Integrable (fun ω : ℕ → RootedTreeClass ↦ gFun (ω (j * q))) P :=
      Integrable.of_bound ((hm_g j).mono (𝒢.le j) le_rfl).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hbd_gFun (ω (j * q)))
    have hce_g : P[fun ω ↦ gFun (ω (j * q)) | 𝒢 j] =ᵐ[P] fun ω ↦ gFun (ω (j * q)) :=
      ae_of_all _ fun ω ↦ by
        rw [condExp_of_stronglyMeasurable (𝒢.le j) (hm_g j).stronglyMeasurable hIntg]
    have hsub_ae := condExp_sub hIntS hIntg (𝒢 j)
    filter_upwards [hsub_ae, hce_S, hce_g] with ω hsub h1 h2
    change P[fun ω ↦ S j ω - gFun (ω (j * q)) | 𝒢 j] ω = 0
    have hsub' : P[fun ω ↦ S j ω - gFun (ω (j * q)) | 𝒢 j] ω =
        P[S j | 𝒢 j] ω - P[fun ω ↦ gFun (ω (j * q)) | 𝒢 j] ω := hsub
    change P[S j | 𝒢 j] ω = gFun (ω (j * q)) at h1
    change P[fun ω ↦ gFun (ω (j * q)) | 𝒢 j] ω = gFun (ω (j * q)) at h2
    linarith
  have hM : Martingale M 𝒢 P := martingale_of_condExp_sub_eq_zero_nat hM_adp hM_int hM_ce
  have hM_bd : ∀ j : ℕ, ∀ᵐ ω ∂P, |M (j + 1) ω - M j ω| ≤ (2 : ℝ) := fun j ↦
    ae_of_all _ fun ω ↦ by
      have hst : M (j + 1) ω - M j ω = S j ω - gFun (ω (j * q)) := by
        simp only [M, Finset.sum_range_succ]; ring
      rw [hst]
      exact (abs_sub _ _).trans (by linarith [hbd_S j ω, hbd_gFun (ω (j * q))])
  have hMk_eq : ∀ ω, M k ω = (k : ℝ) *
      (∫ y, ψ y ∂(empiricalMeasure (k * q - 1) ω : Measure RootedTreeClass) -
        (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, gFun (ω (j * q))) := fun ω ↦ by
    have hkq_pos : 1 ≤ k * q := Nat.mul_pos hk hq
    have hkq_add : k * q - 1 + 1 = k * q := Nat.sub_add_cancel hkq_pos
    have hemp : ∫ y, ψ y ∂(empiricalMeasure (k * q - 1) ω : Measure RootedTreeClass) =
        ((k : ℝ) * (q : ℝ))⁻¹ * ∑ t ∈ Finset.range (k * q), ψ (ω t) := by
      rw [empiricalMeasure_integral, hkq_add]
      have hkq_r : ((k * q - 1 : ℕ) : ℝ) + 1 = (k : ℝ) * (q : ℝ) := by
        calc ((k * q - 1 : ℕ) : ℝ) + 1
            = ((k * q - 1 + 1 : ℕ) : ℝ) := by push_cast; rfl
          _ = ((k * q : ℕ) : ℝ) := by rw [hkq_add]
          _ = (k : ℝ) * (q : ℝ) := by push_cast; rfl
      rw [hkq_r, mul_inv]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    rw [hemp, ← sum_range_block_eq (fun t ↦ ψ (ω t)) k q]
    have hMsum : M k ω = ∑ j ∈ Finset.range k, S j ω - ∑ j ∈ Finset.range k, gFun (ω (j * q)) := by
      dsimp only [M]
      rw [Finset.sum_sub_distrib]
    rw [hMsum]
    have hsumS : ∑ j ∈ Finset.range k, S j ω =
        (q : ℝ)⁻¹ * ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range q, ψ (ω (j * q + i)) := by
      rw [Finset.mul_sum]
    rw [hsumS]
    field_simp [hk_pos.ne', hq_pos.ne']
  have hsub :
      {ω | ε ≤ |∫ y, ψ y ∂(empiricalMeasure (k * q - 1) ω : Measure RootedTreeClass) -
          (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, gFun (ω (j * q))|} ⊆
        {ω | M k ω - M 0 ω ≤ -((k : ℝ) * ε)} ∪ {ω | (k : ℝ) * ε ≤ M k ω - M 0 ω} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    have hM0 : M 0 ω = 0 := by simp [M]
    rw [hM0, sub_zero, hMk_eq ω]
    have hke : (k : ℝ) * ε ≤ |M k ω| := by
      have hk_pos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [hMk_eq ω, abs_mul, abs_of_nonneg hk_pos]
      exact mul_le_mul_of_nonneg_left hω hk_pos
    rw [← hMk_eq ω]
    rcases lt_or_ge (M k ω) 0 with hneg | hnn
    · exact Or.inl (by linarith [abs_of_neg hneg])
    · exact Or.inr (by linarith [abs_of_nonneg hnn])
  have hke_nn : 0 ≤ (k : ℝ) * ε := by positivity
  have hlower := hM.submartingale.measureReal_sub_le_neg_le_exp_const (by norm_num) k
    (fun j _ ↦ hM_bd j) hke_nn
  have hupper := hM.supermartingale.measureReal_sub_ge_le_exp_const (by norm_num) k
    (fun j _ ↦ hM_bd j) hke_nn
  have hexp_le : Real.exp (-((k : ℝ) * ε) ^ 2 / (2 * (k : ℝ) * (2 : ℝ) ^ 2)) ≤
      Real.exp (-ε ^ 2 * (k : ℝ) / 32) := by
    refine Real.exp_le_exp.mpr ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have h1 : -((k : ℝ) * ε) ^ 2 / (2 * (k : ℝ) * (2 : ℝ) ^ 2) = -ε ^ 2 * (k : ℝ) / 8 := by
      field_simp [hk_pos.ne']
      ring
    rw [h1]
    have hnn : 0 ≤ ε ^ 2 * (k : ℝ) := by positivity
    linarith
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_union_le _ _).trans (by linarith))

private lemma treeBGRWLaw_real_shift_eq_integral (μ : Measure RootedTreeClass)
    [IsProbabilityMeasure μ] (p : ℝ) (t : ℕ) {B : Set (ℕ → RootedTreeClass)}
    (hB : MeasurableSet B) :
    ∫ ω, (treeBGRWLaw (Measure.dirac (ω t)) p).real B ∂(treeBGRWLaw μ p) =
      (treeBGRWLaw μ p).real ((shift RootedTreeClass)^[t] ⁻¹' B) := by
  let P := treeBGRWLaw μ p
  let f : RootedTreeClass → ℝ := fun x ↦ ((treeBGRWKernel p).markovChainKernel x B).toReal
  have hm_f : Measurable f := ENNReal.measurable_toReal.comp (Kernel.measurable_coe _ hB)
  have h_eq : ∀ x : RootedTreeClass, (treeBGRWLaw (Measure.dirac x) p).real B = f x := fun x ↦ by
    dsimp only [f]
    rw [Measure.real, treeBGRWLaw_def, Kernel.markovChainKernel_apply]
  simp_rw [h_eq]
  rw [← integral_map (measurable_pi_apply t).aemeasurable hm_f.aestronglyMeasurable,
    treeBGRWLaw_map_eval]
  let ν := (treeBGRWKernel p ^ t : Kernel _ _) ∘ₘ μ
  have hint_toReal :
      ∫ x, ((treeBGRWKernel p).markovChainKernel x B).toReal ∂ν =
        (∫⁻ x, (treeBGRWKernel p).markovChainKernel x B ∂ν).toReal :=
    integral_toReal (Kernel.measurable_coe _ hB).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)
  change ∫ x, f x ∂ν = P.real ((shift RootedTreeClass)^[t] ⁻¹' B)
  dsimp only [f]
  rw [hint_toReal, ← Measure.bind_apply hB (Kernel.aemeasurable _),
    ← Measure.markovChainLaw_eq_comp,
    ← Measure.markovChainLaw_map_shift_iterate μ (treeBGRWKernel p) t, ← treeBGRWLaw_def,
    Measure.real, Measure.map_apply (measurable_shift_iterate t) hB]

private lemma markov_etaDeg_block_tail_le {C₀ α₀ p : ℝ} (hC₀ : 0 < C₀) (hα₀ : 0 < α₀)
    (hdeg : ∀ (s₀ : BGRWState), IsFiniteBGRW s₀ → ∀ {n k : ℕ},
      1 ≤ n → 1 ≤ k →
      ∑ t ∈ Finset.range (n + 1),
          (treeBGRWLaw (Measure.dirac s₀.toTreeClass) p).real {ω | k ≤ rootDeg (ω t)} ≤
        C₀ * ((n : ℝ) + (s₀.verts.ncard : ℝ)) * Real.exp (α₀ * ((s₀.maxDeg : ℝ) - (k : ℝ))))
    (s₀ : BGRWState) (hs₀ : IsFiniteBGRW s₀) {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    let X := Real.log (2 * (q : ℝ) + (s₀.verts.ncard : ℝ)) + 17 * Real.log (q : ℝ)
    let K₀ := max (4 * C₀) 1
    let Δ := ⌈(X + α₀ * (s₀.maxDeg : ℝ) + Real.log K₀) / α₀⌉₊
    let P := treeBGRWLaw (Measure.dirac s₀.toTreeClass) p
    let Y : (ℕ → RootedTreeClass) → ℝ := fun ω ↦
      (2 / (k : ℝ)) * ∑ j ∈ Finset.range k,
        (treeBGRWLaw (Measure.dirac (ω (j * q))) p).real {η | etaDeg Δ η ≤ (q : WithTop ℕ)}
    P.real {ω | 1 / (q : ℝ) < Y ω} ≤ 1 / (q : ℝ) ^ 16 := by
  intro X K₀ Δ P Y
  have hq1 : 1 ≤ q := by omega
  have hcard_pos : 1 ≤ s₀.verts.ncard := (Set.ncard_pos hs₀).mpr s₀.verts_nonempty
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hK₀_ge1 : 1 ≤ K₀ := le_max_right _ _
  have hlogK₀_nn : 0 ≤ Real.log K₀ := Real.log_nonneg hK₀_ge1
  have hX_pos : 0 < X := by
    dsimp only [X]
    have h1 : 1 < 2 * (q : ℝ) + (s₀.verts.ncard : ℝ) := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have : (1 : ℝ) ≤ (s₀.verts.ncard : ℝ) := by exact_mod_cast hcard_pos
      linarith
    have h2 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    linarith [Real.log_pos h1, Real.log_nonneg h2]
  have hΔ_pos : 1 ≤ Δ := Nat.ceil_pos.mpr <| div_pos
    (by linarith [mul_nonneg hα₀.le (Nat.cast_nonneg (s₀.maxDeg) : (0 : ℝ) ≤ _)]) hα₀
  let B : Set (ℕ → RootedTreeClass) := {η | etaDeg Δ η ≤ (q : WithTop ℕ)}
  have hBm : MeasurableSet B := measurableSet_etaDeg_le Δ q
  have hm_term : ∀ j : ℕ, Measurable
      (fun ω : ℕ → RootedTreeClass ↦ (treeBGRWLaw (Measure.dirac (ω (j * q))) p).real B) :=
    fun j ↦ by
      have hfun : (fun ω : ℕ → RootedTreeClass ↦
          (treeBGRWLaw (Measure.dirac (ω (j * q))) p).real B) =
          fun ω ↦ ((treeBGRWKernel p).markovChainKernel (ω (j * q)) B).toReal :=
        funext fun ω ↦ by rw [Measure.real, treeBGRWLaw_def, Kernel.markovChainKernel_apply]
      rw [hfun]
      exact ENNReal.measurable_toReal.comp
        ((Kernel.measurable_coe _ hBm).comp (measurable_pi_apply (j * q)))
  have hm_Y : Measurable Y :=
    Measurable.const_mul (Finset.measurable_sum (Finset.range k) fun j _ ↦ hm_term j) _
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
  have hY_int : Integrable Y P := Integrable.of_bound hm_Y.aestronglyMeasurable 2
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hY_nn ω)]
      calc Y ω ≤ (2 / (k : ℝ)) * ∑ _ ∈ Finset.range k, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ measureReal_le_one)
              (by positivity)
        _ = 2 := by
            have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
            field_simp [hk_ne])
  have hmarkov : (1 / (q : ℝ)) * P.real {ω | 1 / (q : ℝ) ≤ Y ω} ≤ ∫ ω, Y ω ∂P :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hY_nn) hY_int (1 / (q : ℝ))
  have hsub_union : ∀ t : ℕ, ((shift RootedTreeClass)^[t] ⁻¹' B) ⊆
      ⋃ i ∈ Finset.range (q + 1), {ω : ℕ → RootedTreeClass | Δ ≤ rootDeg (ω (t + i))} := by
    intro t ω hω
    obtain ⟨i, hiq, hi_deg⟩ := etaDeg_le_iff.mp hω
    rw [mem_iUnion₂]
    refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
    simpa [shift_iterate_apply, Nat.add_comm t i] using hi_deg
  have hterm_le : ∀ j : ℕ,
      ∫ ω, (treeBGRWLaw (Measure.dirac (ω (j * q))) p).real B ∂P ≤
        ∑ i ∈ Finset.range (q + 1), P.real {ω | Δ ≤ rootDeg (ω (j * q + i))} := fun j ↦ by
    rw [treeBGRWLaw_real_shift_eq_integral _ p (j * q) hBm]
    refine (measureReal_mono (hsub_union (j * q)) (measure_ne_top P _)).trans ?_
    exact measureReal_biUnion_finset_le _ _
  have hint_Y : ∫ ω, Y ω ∂P ≤
      (2 / (k : ℝ)) * (2 * ∑ t ∈ Finset.range (k * q + 1), P.real {ω | Δ ≤ rootDeg (ω t)}) := by
    have hint_term : ∀ j ∈ Finset.range k,
        Integrable (fun ω : ℕ → RootedTreeClass ↦
          (treeBGRWLaw (Measure.dirac (ω (j * q))) p).real B) P := fun j _ ↦
      Integrable.of_bound (hm_term j).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hsum_int : ∫ ω, Y ω ∂P = (2 / (k : ℝ)) *
        ∑ j ∈ Finset.range k, ∫ ω, (treeBGRWLaw (Measure.dirac (ω (j * q))) p).real B ∂P := by
      dsimp only [Y]
      rw [integral_const_mul, integral_finsetSum (Finset.range k) hint_term]
    rw [hsum_int]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range k) ↦ hterm_le j
    simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib] at h1
    have hA : ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range q,
        P.real {ω | Δ ≤ rootDeg (ω (j * q + i))} ≤
        ∑ t ∈ Finset.range (k * q + 1), P.real {ω | Δ ≤ rootDeg (ω t)} := by
      rw [sum_range_block_eq (fun t ↦ P.real {ω | Δ ≤ rootDeg (ω t)}) k q]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_succ (k * q))) (fun _ _ _ ↦ measureReal_nonneg)
    have hB2 : ∑ j ∈ Finset.range k, P.real {ω | Δ ≤ rootDeg (ω (j * q + q))} ≤
        ∑ t ∈ Finset.range (k * q + 1), P.real {ω | Δ ≤ rootDeg (ω t)} :=
      sum_shift_succ_mul_le (fun t ↦ P.real {ω | Δ ≤ rootDeg (ω t)})
        (fun _ ↦ measureReal_nonneg) k hq1
    linarith
  have hkq1 : 1 ≤ k * q := Nat.mul_pos hk hq1
  have hdeg_kq := hdeg s₀ hs₀ hkq1 hΔ_pos
  have hΔ_ge : X + α₀ * (s₀.maxDeg : ℝ) + Real.log K₀ ≤ α₀ * (Δ : ℝ) := by
    have hc : (X + α₀ * (s₀.maxDeg : ℝ) + Real.log K₀) / α₀ ≤ (Δ : ℝ) := Nat.le_ceil _
    rwa [div_le_iff₀' hα₀] at hc
  have hexp_le : Real.exp (α₀ * ((s₀.maxDeg : ℝ) - (Δ : ℝ))) ≤
      (K₀ * (2 * (q : ℝ) + (s₀.verts.ncard : ℝ)) * (q : ℝ) ^ 17)⁻¹ := by
    have hexp_eq : Real.exp (X + Real.log K₀) =
        K₀ * (2 * (q : ℝ) + (s₀.verts.ncard : ℝ)) * (q : ℝ) ^ 17 := by
      have h17 : Real.exp (17 * Real.log (q : ℝ)) = (q : ℝ) ^ 17 := by
        rw [show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hq_pos]
      dsimp only [X]
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), h17,
        Real.exp_log (by positivity)]
      ring
    rw [← hexp_eq, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hrat_le : (((k * q : ℕ) : ℝ) + (s₀.verts.ncard : ℝ)) / (k : ℝ) ≤
      2 * (q : ℝ) + (s₀.verts.ncard : ℝ) := by
    rw [div_le_iff₀ hk_pos]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : ((k * q : ℕ) : ℝ) = (k : ℝ) * (q : ℝ) := by push_cast; rfl
    nlinarith [hq_pos, show (0 : ℝ) ≤ (s₀.verts.ncard : ℝ) from Nat.cast_nonneg _]
  have hY_le_q17 : ∫ ω, Y ω ∂P ≤ 1 / (q : ℝ) ^ 17 := by
    have h4C₀ : 4 * C₀ ≤ K₀ := le_max_left _ _
    calc ∫ ω, Y ω ∂P
        ≤ (4 / (k : ℝ)) * (C₀ * (((k * q : ℕ) : ℝ) + (s₀.verts.ncard : ℝ)) *
            Real.exp (α₀ * ((s₀.maxDeg : ℝ) - (Δ : ℝ)))) := by
          refine hint_Y.trans ?_
          rw [show (2 / (k : ℝ)) * (2 * ∑ t ∈ Finset.range (k * q + 1),
              P.real {ω | Δ ≤ rootDeg (ω t)}) =
              (4 / (k : ℝ)) * ∑ t ∈ Finset.range (k * q + 1),
                P.real {ω | Δ ≤ rootDeg (ω t)} by ring]
          exact mul_le_mul_of_nonneg_left hdeg_kq (by positivity)
      _ = (4 * C₀) * ((((k * q : ℕ) : ℝ) + (s₀.verts.ncard : ℝ)) / (k : ℝ)) *
            Real.exp (α₀ * ((s₀.maxDeg : ℝ) - (Δ : ℝ))) := by ring
      _ ≤ K₀ * (2 * (q : ℝ) + (s₀.verts.ncard : ℝ)) *
            (K₀ * (2 * (q : ℝ) + (s₀.verts.ncard : ℝ)) * (q : ℝ) ^ 17)⁻¹ := by
          refine mul_le_mul (mul_le_mul h4C₀ hrat_le (by positivity) (by positivity))
            hexp_le (Real.exp_pos _).le (by positivity)
      _ = 1 / (q : ℝ) ^ 17 := by
          have hKne : K₀ ≠ 0 := by positivity
          have h2q : 2 * (q : ℝ) + (s₀.verts.ncard : ℝ) ≠ 0 := by positivity
          field_simp [hKne, h2q, hq_pos.ne']
  have hP_le : P.real {ω | 1 / (q : ℝ) < Y ω} ≤ P.real {ω | 1 / (q : ℝ) ≤ Y ω} :=
    measureReal_mono (fun ω (h : 1 / (q : ℝ) < Y ω) ↦ show 1 / (q : ℝ) ≤ Y ω from le_of_lt h)
      (measure_ne_top P _)
  have hq_mul := mul_le_mul_of_nonneg_left (hmarkov.trans hY_le_q17) hq_pos.le
  calc P.real {ω | 1 / (q : ℝ) < Y ω}
      ≤ P.real {ω | 1 / (q : ℝ) ≤ Y ω} := hP_le
    _ = (q : ℝ) * ((1 / (q : ℝ)) * P.real {ω | 1 / (q : ℝ) ≤ Y ω}) := by
        field_simp [hq_pos.ne']
    _ ≤ (q : ℝ) * (1 / (q : ℝ) ^ 17) := hq_mul
    _ = 1 / (q : ℝ) ^ 16 := by field_simp [hq_pos.ne']

/-! ### 3. Main Concentration Theorem (`Lemma 6.5`) -/

/-- **Lemma 6.5 (`arXiv:1709.10506`, `\label{lemma:ME}`)**: given `0 < p₀`, there exist constants
`C, α > 0` depending only on `p₀` such that for every `p ∈ [p₀, 1]`, finite `s₀`, `r`-local `ψ`
bounded by `1`, `ε > 0`, and `1 ≤ q < n`, the empirical average `P̂_n ψ` concentrates around
`𝔼_{Q*, v_0, p}[P̂_q ψ]` up to error `ε + 2 q / n + meErrBound C α p s₀ r q` with failure
probability at most `2 exp(- ε^2 ⌊n / q⌋ / 32) + q^{-16}`. -/
theorem exists_empiricalMeasure_concentration_uniform {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 →
      ∀ (s₀ : BGRWState), IsFiniteBGRW s₀ → ∀ (r : ℕ) {ψ : RootedTreeClass → ℝ},
        IsRLocal r ψ → (∀ x, |ψ x| ≤ 1) → ∀ {ε : ℝ}, 0 < ε → ∀ {q n : ℕ},
          1 ≤ q → q < n →
          (treeBGRWLaw (Measure.dirac s₀.toTreeClass) p).real
              {ω | ε + 2 * (q : ℝ) / (n : ℝ) + meErrBound C α p s₀ r q ≤
                |∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass) -
                  ∫ η, (∫ x, ψ x ∂(empiricalMeasure q η : Measure RootedTreeClass))
                    ∂(treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p)|} ≤
            2 * Real.exp (-ε ^ 2 * ((n / q : ℕ) : ℝ) / 32) + 1 / (q : ℝ) ^ 16 := by
  by_cases hp₁ : p₀ ≤ 1
  · obtain ⟨C₀, α₀, hC₀, hα₀, hdeg⟩ := exists_sum_rootDeg_ge_le_uniform hp₀
    let K₀ : ℝ := max (4 * C₀) 1
    have hK₀_ge1 : 1 ≤ K₀ := le_max_right _ _
    have hlogK₀_nn : 0 ≤ Real.log K₀ := Real.log_nonneg hK₀_ge1
    let M : ℝ := 3 + (2 * Real.log K₀ + 3 * α₀) / 10
    have hM_pos : 0 < M := by positivity
    let α : ℝ := α₀ / M
    let C : ℝ := Real.exp 2
    have hα_pos : 0 < α := div_pos hα₀ hM_pos
    have hC_pos : 0 < C := Real.exp_pos 2
    refine ⟨C, α, hC_pos, hα_pos, fun {p} hp_ge hp1 s₀ hs₀ r {ψ} hψ hB {ε} hε {q n} hq hqn ↦ ?_⟩
    have hp0 : 0 < p := hp₀.trans_le hp_ge
    let P := treeBGRWLaw (Measure.dirac s₀.toTreeClass) p
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hconst : ∀ x, ψ x = ψ rootTreeClass := fun x ↦ by
        rw [← hψ x, ← hψ rootTreeClass, treeBall_zero, treeBall_zero]
      have hemp_const : ∀ (m : ℕ) (ω : ℕ → RootedTreeClass),
          ∫ x, ψ x ∂(empiricalMeasure m ω : Measure RootedTreeClass) = ψ rootTreeClass :=
        fun m ω ↦ by
        simp_rw [hconst, integral_const, probReal_univ, one_smul]
      have hzero_set :
          {ω | ε + 2 * (q : ℝ) / (n : ℝ) + meErrBound C α p s₀ 0 q ≤
            |∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass) -
              ∫ η, (∫ x, ψ x ∂(empiricalMeasure q η : Measure RootedTreeClass))
                ∂(treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p)|} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        simp_rw [hemp_const]
        rw [integral_const, probReal_univ, one_smul, sub_self, abs_zero]
        have herr_nn : 0 ≤ meErrBound C α p s₀ 0 q := by
          rw [meErrBound_def]
          have := rayHitProb_nonneg p 0 q
          positivity
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have : 0 < 2 * (q : ℝ) / (n : ℝ) := by positivity
        linarith
      rw [hzero_set, measureReal_empty]
      positivity
    · rcases Nat.eq_or_lt_of_le (show 1 ≤ q from hq) with rfl | hq2
      · calc P.real _ ≤ 1 := measureReal_le_one
          _ = 0 + 1 / (1 : ℝ) ^ 16 := by norm_num
          _ ≤ 2 * Real.exp (-ε ^ 2 * ((n / 1 : ℕ) : ℝ) / 32) + 1 / ((1 : ℕ) : ℝ) ^ 16 := by
              simp only [Nat.div_one, Nat.cast_one, one_pow, div_one, zero_add]
              linarith [Real.exp_pos (-ε ^ 2 * (n : ℝ) / 32)]
      · have hk : 1 ≤ n / q := Nat.div_pos hqn.le hq
        let k := n / q
        have hψm : Measurable ψ := hψ.continuous.measurable
        let empQ : (ℕ → RootedTreeClass) → ℝ :=
          fun η ↦ ∫ x, ψ x ∂(empiricalMeasure (q - 1) η : Measure RootedTreeClass)
        let gFun : RootedTreeClass → ℝ :=
          fun x ↦ ∫ η, empQ η ∂(treeBGRWLaw (Measure.dirac x) p)
        let rayAvgQ : ℝ := ∫ η, (∫ x, ψ x ∂(empiricalMeasure q η : Measure RootedTreeClass))
          ∂(treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p)
        let rayAvgQm1 : ℝ := ∫ η, empQ η
          ∂(treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p)
        let X : ℝ := Real.log (2 * (q : ℝ) + (s₀.verts.ncard : ℝ)) + 17 * Real.log (q : ℝ)
        let Δ := ⌈(X + α₀ * (s₀.maxDeg : ℝ) + Real.log K₀) / α₀⌉₊
        have hcard_pos : 1 ≤ s₀.verts.ncard := (Set.ncard_pos hs₀).mpr s₀.verts_nonempty
        have hX_ge12 : 12 ≤ X := by
          have h2q : (5 : ℝ) ≤ 2 * (q : ℝ) + (s₀.verts.ncard : ℝ) := by
            have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
            have : (1 : ℝ) ≤ (s₀.verts.ncard : ℝ) := by exact_mod_cast hcard_pos
            linarith
          have hq17 : (131072 : ℝ) ≤ (q : ℝ) ^ 17 := by
            have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
            calc (131072 : ℝ) = (2 : ℝ) ^ 17 := by norm_num
              _ ≤ (q : ℝ) ^ 17 := pow_le_pow_left₀ (by positivity) hq_r 17
          have hexp12 : Real.exp 12 < (2 * (q : ℝ) + (s₀.verts.ncard : ℝ)) * (q : ℝ) ^ 17 := by
            have he : Real.exp 12 = (Real.exp 1) ^ 12 := by
              rw [← Real.exp_nat_mul]; simp
            have hlt3 : (Real.exp 1) ^ 12 < (3 : ℝ) ^ 12 :=
              pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num)
            have h3_12 : (3 : ℝ) ^ 12 < (5 : ℝ) * 131072 := by norm_num
            nlinarith
          have hlog : 12 < Real.log ((2 * (q : ℝ) + (s₀.verts.ncard : ℝ)) * (q : ℝ) ^ 17) := by
            rw [← Real.log_exp 12]
            exact Real.log_lt_log (Real.exp_pos 12) hexp12
          have hX_eq : X = Real.log ((2 * (q : ℝ) + (s₀.verts.ncard : ℝ)) * (q : ℝ) ^ 17) := by
            have hpos1 : (0 : ℝ) < 2 * (q : ℝ) + (s₀.verts.ncard : ℝ) := by positivity
            have hpos2 : (0 : ℝ) < (q : ℝ) := by positivity
            dsimp only [X]
            rw [Real.log_mul hpos1.ne' (pow_ne_zero 17 hpos2.ne'), Real.log_pow]
            norm_num
          linarith
        have hΔ_pos : 1 ≤ Δ := Nat.ceil_pos.mpr <| div_pos
          (by linarith [mul_nonneg hα₀.le (Nat.cast_nonneg (s₀.maxDeg) : (0 : ℝ) ≤ _)]) hα₀
        have hΔ_me : 2 * (Δ : ℝ) + 1 ≤
            (⌈(X + α * (s₀.maxDeg : ℝ) * Real.log C) / α⌉₊ : ℝ) := by
          have hΔ_ub : (Δ : ℝ) ≤ (X + α₀ * (s₀.maxDeg : ℝ) + Real.log K₀) / α₀ + 1 :=
            (Nat.ceil_lt_add_one (div_nonneg (by
              linarith [mul_nonneg hα₀.le (Nat.cast_nonneg (s₀.maxDeg) : (0 : ℝ) ≤ _)])
              hα₀.le)).le
          have hM_mul : (X + α * (s₀.maxDeg : ℝ) * Real.log C) / α =
              M * (X / α₀) + 2 * (s₀.maxDeg : ℝ) := by
            dsimp only [α, C]
            rw [Real.log_exp]
            field_simp [hα₀.ne', hM_pos.ne']
          have hslack : (2 * Real.log K₀ + 3 * α₀) ≤ (M - 2) * X := by
            have hM_sub : M - 2 = 1 + (2 * Real.log K₀ + 3 * α₀) / 10 := by dsimp only [M]; ring
            have h10 : 2 * Real.log K₀ + 3 * α₀ ≤ ((2 * Real.log K₀ + 3 * α₀) / 10) * X := by
              have hn : 0 ≤ 2 * Real.log K₀ + 3 * α₀ := by linarith
              nlinarith
            have : 0 ≤ 1 * X := by linarith
            rw [hM_sub]
            nlinarith
          have hle_real : 2 * (Δ : ℝ) + 1 ≤ (X + α * (s₀.maxDeg : ℝ) * Real.log C) / α := by
            have hmul : 2 * (Δ : ℝ) + 1 ≤
                (2 * X + 2 * Real.log K₀ + 3 * α₀) / α₀ + 2 * (s₀.maxDeg : ℝ) := by
              have h2 := mul_le_mul_of_nonneg_left hΔ_ub (by norm_num : (0 : ℝ) ≤ 2)
              calc 2 * (Δ : ℝ) + 1
                  ≤ 2 * ((X + α₀ * (s₀.maxDeg : ℝ) + Real.log K₀) / α₀ + 1) + 1 := by linarith
                _ = (2 * X + 2 * Real.log K₀ + 3 * α₀) / α₀ + 2 * (s₀.maxDeg : ℝ) := by
                    field_simp [hα₀.ne']
                    ring
            have hdiv : (2 * X + 2 * Real.log K₀ + 3 * α₀) / α₀ ≤ M * (X / α₀) := by
              have h1 : 2 * X + 2 * Real.log K₀ + 3 * α₀ ≤ M * X := by linarith
              have h2 := div_le_div_of_nonneg_right h1 hα₀.le
              simpa only [mul_div_assoc] using h2
            linarith [hM_mul]
          exact hle_real.trans (Nat.le_ceil _)
        let Y : (ℕ → RootedTreeClass) → ℝ := fun ω ↦
          (2 / (k : ℝ)) * ∑ j ∈ Finset.range k,
            (treeBGRWLaw (Measure.dirac (ω (j * q))) p).real {η | etaDeg Δ η ≤ (q : WithTop ℕ)}
        let B_mart : Set (ℕ → RootedTreeClass) := {ω | ε ≤
          |∫ x, ψ x ∂(empiricalMeasure (k * q - 1) ω : Measure RootedTreeClass) -
            (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, gFun (ω (j * q))|}
        let B_fin : Set (ℕ → RootedTreeClass) :=
          {ω | ∃ j ∈ Finset.range k, ¬ IsFiniteTree (ω (j * q))}
        let B_tail : Set (ℕ → RootedTreeClass) := {ω | 1 / (q : ℝ) < Y ω}
        have hP_fin : P.real B_fin = 0 := by
          rw [Measure.real, ENNReal.toReal_eq_zero_iff]
          left
          have hnull : P {ω | ¬ ∀ t, IsFiniteTree (ω t)} = 0 :=
            ae_iff.mp (ae_treeBGRWLaw_isFiniteTree s₀ hs₀ p)
          have hsub : B_fin ⊆ {ω | ¬ ∀ t, IsFiniteTree (ω t)} :=
            fun ω ⟨j, _, hj⟩ hfin ↦ hj (hfin (j * q))
          exact measure_mono_null hsub hnull
        have hP_mart : P.real B_mart ≤ 2 * Real.exp (-ε ^ 2 * (k : ℝ) / 32) :=
          abs_empirical_block_martingale_le s₀ p hψm hB hq hk hε
        have hP_tail : P.real B_tail ≤ 1 / (q : ℝ) ^ 16 :=
          markov_etaDeg_block_tail_le hC₀ hα₀
            (fun s' hs' {_ _} hn' hk' ↦ hdeg hp_ge hp1 s' hs' hn' hk') s₀ hs₀ hq2 hk
        have h_good_sub :
            {ω | ε + 2 * (q : ℝ) / (n : ℝ) + meErrBound C α p s₀ r q ≤
                |∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass) - rayAvgQ|} ⊆
              B_mart ∪ (B_fin ∪ B_tail) := by
          intro ω hω
          by_contra hnot
          simp only [mem_union, not_or, B_mart, B_fin, B_tail, mem_ofPred_eq, not_le, not_lt]
            at hnot
          rcases hnot with ⟨h_mart, h_fin, h_tail⟩
          have h_det := deterministic_tail_avg_lt hB hq hqn ω
          have h_term : ∀ j ∈ Finset.range k,
              |gFun (ω (j * q)) - rayAvgQm1| ≤
                2 * rayHitProb p r q +
                  2 * (((r : ℝ) * (2 : ℝ) ^ (2 * r) / ((q : ℝ) * p ^ (2 * r))) * (Δ : ℝ) +
                    (treeBGRWLaw (Measure.dirac (ω (j * q))) p).real
                      {η | etaDeg Δ η ≤ (q : WithTop ℕ)}) := fun j hj ↦ by
            have hfin_j : IsFiniteTree (ω (j * q)) := by_contra fun hnf ↦ h_fin ⟨j, hj, hnf⟩
            have hesc_j : IsPEscapable p (Measure.dirac (ω (j * q))) :=
              isPEscapable_dirac_of_isFiniteTree hp0 hp1 hfin_j
            have h_ray_j := abs_integral_empiricalMeasure_sub_ray_le (Measure.dirac (ω (j * q))) p
              hesc_j r (q - 1) hψ (B := 1) hB
            have hsub_add : q - 1 + 1 = q := Nat.sub_add_cancel hq
            have hq_cast : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by
              have : (q - 1 : ℕ) + 1 = q := hsub_add
              exact_mod_cast this
            have hhit_mono : rayHitProb p r (q - 1) ≤ rayHitProb p r q :=
              rayHitProb_mono_n p r (Nat.sub_le q 1)
            have htau_thresh := integral_tauPathMin_le_of_threshold (Measure.dirac (ω (j * q)))
              hp0 hp1 (ℓ := 2 * r) (Δ := Δ) (by omega) hΔ_pos q
            have hpow2 : ((2 * r : ℕ) : ℝ) * (2 : ℝ) ^ (2 * r - 1) / p ^ (2 * r) =
                (r : ℝ) * (2 : ℝ) ^ (2 * r) / p ^ (2 * r) := by
              obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
              rw [hr', show 2 * (r' + 1) - 1 = 2 * r' + 1 by omega, pow_succ]
              push_cast
              ring
            rw [hpow2] at htau_thresh
            rw [hq_cast, hsub_add] at h_ray_j
            have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
            have htau_div : (∫ η, (tauPathMin (2 * r) q η : ℝ)
                ∂(treeBGRWLaw (Measure.dirac (ω (j * q))) p)) / (q : ℝ) ≤
                ((r : ℝ) * (2 : ℝ) ^ (2 * r) / ((q : ℝ) * p ^ (2 * r))) * (Δ : ℝ) +
                  (treeBGRWLaw (Measure.dirac (ω (j * q))) p).real
                    {η | etaDeg Δ η ≤ (q : WithTop ℕ)} := by
              rw [div_le_iff₀ hq_pos]
              calc ∫ η, (tauPathMin (2 * r) q η : ℝ) ∂(treeBGRWLaw (Measure.dirac (ω (j * q))) p)
                  ≤ ((r : ℝ) * (2 : ℝ) ^ (2 * r) / p ^ (2 * r)) * (Δ : ℝ) +
                      (q : ℝ) * (treeBGRWLaw (Measure.dirac (ω (j * q))) p).real
                        {η | etaDeg Δ η ≤ (q : WithTop ℕ)} := htau_thresh
                _ = (((r : ℝ) * (2 : ℝ) ^ (2 * r) / ((q : ℝ) * p ^ (2 * r))) * (Δ : ℝ) +
                      (treeBGRWLaw (Measure.dirac (ω (j * q))) p).real
                        {η | etaDeg Δ η ≤ (q : WithTop ℕ)}) * (q : ℝ) := by
                    field_simp [hq_pos.ne']
            change |gFun (ω (j * q)) - rayAvgQm1| ≤ _
            calc |gFun (ω (j * q)) - rayAvgQm1|
                ≤ 2 * 1 * rayHitProb p r (q - 1) +
                    2 * 1 * (∫ η, (tauPathMin (2 * r) q η : ℝ)
                      ∂(treeBGRWLaw (Measure.dirac (ω (j * q))) p)) / (q : ℝ) := h_ray_j
              _ ≤ 2 * rayHitProb p r q +
                    2 * (((r : ℝ) * (2 : ℝ) ^ (2 * r) / ((q : ℝ) * p ^ (2 * r))) * (Δ : ℝ) +
                      (treeBGRWLaw (Measure.dirac (ω (j * q))) p).real
                        {η | etaDeg Δ η ≤ (q : WithTop ℕ)}) := by
                  have hmul_div : 2 * 1 * (∫ η, (tauPathMin (2 * r) q η : ℝ)
                      ∂(treeBGRWLaw (Measure.dirac (ω (j * q))) p)) / (q : ℝ) =
                      2 * ((∫ η, (tauPathMin (2 * r) q η : ℝ)
                        ∂(treeBGRWLaw (Measure.dirac (ω (j * q))) p)) / (q : ℝ)) := by ring
                  linarith
          have h_c1 : |(k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, gFun (ω (j * q)) - rayAvgQm1| ≤
              2 * rayHitProb p r q +
                2 * ((r : ℝ) * (2 : ℝ) ^ (2 * r) / ((q : ℝ) * p ^ (2 * r))) * (Δ : ℝ) + Y ω := by
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
            have heq_sub : (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, gFun (ω (j * q)) - rayAvgQm1 =
                (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, (gFun (ω (j * q)) - rayAvgQm1) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                mul_sub]
              field_simp [hk_pos.ne']
            rw [heq_sub, abs_mul, abs_of_pos (inv_pos.mpr hk_pos)]
            have hsum_abs : |∑ j ∈ Finset.range k, (gFun (ω (j * q)) - rayAvgQm1)| ≤
                ∑ j ∈ Finset.range k,
                  (2 * rayHitProb p r q +
                    2 * (((r : ℝ) * (2 : ℝ) ^ (2 * r) / ((q : ℝ) * p ^ (2 * r))) * (Δ : ℝ) +
                      (treeBGRWLaw (Measure.dirac (ω (j * q))) p).real
                        {η | etaDeg Δ η ≤ (q : WithTop ℕ)})) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h_term)
            refine (mul_le_mul_of_nonneg_left hsum_abs (by positivity)).trans_eq ?_
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← Finset.mul_sum]
            dsimp only [Y]
            field_simp [hk_pos.ne']
            ring
          have h_c2 : |rayAvgQm1 - rayAvgQ| ≤ 2 / ((q : ℝ) + 1) :=
            abs_ray_empirical_succ_diff hψm hB hq p
          have hcoeff_ge :
              4 / (q : ℝ) ≤ (r : ℝ) * (2 : ℝ) ^ (2 * r) / ((q : ℝ) * p ^ (2 * r)) := by
            have hr_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            have h2_r : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * r) := by
              have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * r) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              linarith [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num]
            have hp2_r : p ^ (2 * r) ≤ 1 := pow_le_one₀ hp0.le hp1
            have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
            have hp2_pos : 0 < p ^ (2 * r) := pow_pos hp0 _
            have h1 : (4 : ℝ) ≤ (r : ℝ) * (2 : ℝ) ^ (2 * r) := by nlinarith
            have h2 : (q : ℝ) * p ^ (2 * r) ≤ (q : ℝ) := by
              simpa using mul_le_mul_of_nonneg_left hp2_r hq_pos.le
            calc 4 / (q : ℝ)
                ≤ ((r : ℝ) * (2 : ℝ) ^ (2 * r)) / (q : ℝ) :=
                  div_le_div_of_nonneg_right h1 hq_pos.le
              _ ≤ ((r : ℝ) * (2 : ℝ) ^ (2 * r)) / ((q : ℝ) * p ^ (2 * r)) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) h2
          have hq_two_lt :
              2 / ((q : ℝ) + 1) ≤ (r : ℝ) * (2 : ℝ) ^ (2 * r) / ((q : ℝ) * p ^ (2 * r)) := by
            have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
            have : 2 / ((q : ℝ) + 1) ≤ 4 / (q : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hq_pos]; linarith
            exact this.trans hcoeff_ge
          have h_err :
              |(k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, gFun (ω (j * q)) - rayAvgQ| ≤
                meErrBound C α p s₀ r q := by
            have htri := abs_sub_le ((k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, gFun (ω (j * q)))
              rayAvgQm1 rayAvgQ
            have hhit_nn : 0 ≤ rayHitProb p r q := rayHitProb_nonneg p r q
            have hme_eq : meErrBound C α p s₀ r q =
                4 * rayHitProb p r q +
                  ((r : ℝ) * (2 : ℝ) ^ (2 * r) / ((q : ℝ) * p ^ (2 * r))) *
                    (⌈(X + α * (s₀.maxDeg : ℝ) * Real.log C) / α⌉₊ : ℝ) +
                  1 / (q : ℝ) := rfl
            have hmult_le :
                ((r : ℝ) * (2 : ℝ) ^ (2 * r) / ((q : ℝ) * p ^ (2 * r))) * (2 * (Δ : ℝ) + 1) ≤
                  ((r : ℝ) * (2 : ℝ) ^ (2 * r) / ((q : ℝ) * p ^ (2 * r))) *
                    (⌈(X + α * (s₀.maxDeg : ℝ) * Real.log C) / α⌉₊ : ℝ) :=
              mul_le_mul_of_nonneg_left hΔ_me (by positivity)
            rw [hme_eq]
            calc |(k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, gFun (ω (j * q)) - rayAvgQ|
                ≤ |(k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, gFun (ω (j * q)) - rayAvgQm1| +
                    |rayAvgQm1 - rayAvgQ| := htri
              _ ≤ (2 * rayHitProb p r q +
                    2 * ((r : ℝ) * (2 : ℝ) ^ (2 * r) / ((q : ℝ) * p ^ (2 * r))) * (Δ : ℝ) +
                      Y ω) +
                    2 / ((q : ℝ) + 1) := add_le_add h_c1 h_c2
              _ ≤ 4 * rayHitProb p r q +
                    ((r : ℝ) * (2 : ℝ) ^ (2 * r) / ((q : ℝ) * p ^ (2 * r))) * (2 * (Δ : ℝ) + 1) +
                    1 / (q : ℝ) := by
                  have h2q :
                      2 * ((r : ℝ) * (2 : ℝ) ^ (2 * r) / ((q : ℝ) * p ^ (2 * r))) * (Δ : ℝ) +
                        2 / ((q : ℝ) + 1) ≤
                        ((r : ℝ) * (2 : ℝ) ^ (2 * r) / ((q : ℝ) * p ^ (2 * r))) *
                          (2 * (Δ : ℝ) + 1) := by
                    linarith [hq_two_lt]
                  linarith
              _ ≤ _ := by linarith
          have h_all :
              |∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass) - rayAvgQ| <
                ε + 2 * (q : ℝ) / (n : ℝ) + meErrBound C α p s₀ r q := by
            have htri1 := abs_sub_le
              (∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass))
              (∫ x, ψ x ∂(empiricalMeasure (k * q - 1) ω : Measure RootedTreeClass))
              rayAvgQ
            have htri2 := abs_sub_le
              (∫ x, ψ x ∂(empiricalMeasure (k * q - 1) ω : Measure RootedTreeClass))
              ((k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, gFun (ω (j * q)))
              rayAvgQ
            linarith
          exact not_lt.mpr hω h_all
        calc P.real {ω | ε + 2 * (q : ℝ) / (n : ℝ) + meErrBound C α p s₀ r q ≤
                |∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass) - rayAvgQ|}
            ≤ P.real (B_mart ∪ (B_fin ∪ B_tail)) := measureReal_mono h_good_sub (measure_ne_top P _)
          _ ≤ P.real B_mart + (P.real B_fin + P.real B_tail) :=
              (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
          _ ≤ 2 * Real.exp (-ε ^ 2 * (k : ℝ) / 32) + 1 / (q : ℝ) ^ 16 := by linarith
  · exact ⟨1, 1, one_pos, one_pos, fun hp_ge hp1 ↦ absurd (hp_ge.trans hp1) hp₁⟩

end Papers.arxiv_1709_10506
