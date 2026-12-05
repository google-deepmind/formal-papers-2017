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

public import Papers.arxiv_1709_10506.DegreeTails
public import Papers.arxiv_1709_10506.RayCouplingCore

/-!
# Semi-Infinite Ray Hitting Tails and Empirical-Measure Forgetfulness

Formalizes (under standard Lean axioms) the remaining Section 6.5 and Section 6.2 forgetfulness
results in `arXiv:1709.10506`:

- `rayHitProb_le_exp_uniform`, `rayHitProb_le_exp`: uniform-in-`p ∈ [p₀, 1]` and fixed-`p`
  exponential decay of the finite-horizon ray hitting probability `π(r, n) ≤ C e^{-β r}`.
- `exists_ray_coupling_eps`: **Lemma 6.4(a) (`\label{lemma:samelimit}`)** — for any `p`-escapable
  initial measure `μ`, bounded `r`-local observable `ψ`, and `0 < ε`, there exists a coupling `Q`
  of `treeBGRWLaw μ p` and `treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p` such that
  `|P̂_n(ω₁) ψ - P̂_n(ω₂) ψ| → 0` holds with probability at least `1 - ε`.
- `treeBGRWLaw_real_tendsto_empiricalMeasure_iff_ray`, `ae_empiricalMeasure_tendsto_of_escapable`:
  **Lemma 6.1 (`\label{lem:forget}`)** — forgetfulness of empirical averages of bounded `r`-local
  functions across all `p`-escapable initial measures.

## Source correspondence

- `finiteinfinite.tex` (`arXiv:1709.10506`, §6.2 & §6.5,
  lines 98–99, 245–250, 260–284, 344–354):
  `exists_ray_coupling_eps` (`\label{lemma:samelimit}`(a)),
  `ae_empiricalMeasure_tendsto_of_escapable` (`\label{lem:forget}`).
-/

public section

namespace Papers.arxiv_1709_10506

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Uniform Exponential Tail for `π(r, n)` -/

/-- Uniform exponential decay of the semi-infinite ray hitting probability `π(r, n)` for
`p ∈ [p₀, 1]` (`0 < p₀ ≤ 1`). -/
theorem rayHitProb_le_exp_uniform {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 → ∀ r n : ℕ,
      rayHitProb p r n ≤ C * Real.exp (-β * (r : ℝ)) := by
  obtain ⟨C, β, hC, hβ, h⟩ := exists_rayBGRWState_visit_even_le_uniform hp₀ hp₁
  refine ⟨C, β, hC, hβ, fun {p} hp_ge hp1 r n ↦ ?_⟩
  rw [rayHitProb_def]
  have hsub : {ω : ℕ → BGRWState | ∃ m ≤ n, (ω m).posNat = 2 * r} ⊆
      {ω : ℕ → BGRWState | ∃ t : ℕ, (ω t).posNat = 2 * r} := fun _ ⟨m, _, hm⟩ ↦ ⟨m, hm⟩
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (h hp_ge hp1 r)

/-- Fixed-`p` exponential decay of the semi-infinite ray hitting probability `π(r, n)`. -/
theorem rayHitProb_le_exp {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ r n : ℕ,
      rayHitProb p r n ≤ C * Real.exp (-β * (r : ℝ)) := by
  obtain ⟨C, β, hC, hβ, h⟩ := rayHitProb_le_exp_uniform hp0 hp1
  exact ⟨C, β, hC, hβ, fun r n ↦ h le_rfl hp1 r n⟩

/-! ### 2. Asymptotic Ray Coupling (`Lemma 6.4(a)`) and Forgetfulness (`Lemma 6.1`) -/

private lemma measurableSet_tendsto_empirical (n_m : ℕ) {ψ : RootedTreeClass → ℝ}
    (hψm : Measurable ψ) (c : ℝ) :
    MeasurableSet {ω : ℕ → RootedTreeClass |
      Tendsto (fun n ↦ ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass))
        atTop (𝓝 c)} := by
  let _ := n_m
  exact measurableSet_tendsto_fun (fun n ↦ measurable_integral_empiricalMeasure n hψm)
    measurable_const

private lemma measurableSet_tendsto_empirical_diff {ψ : RootedTreeClass → ℝ}
    (hψm : Measurable ψ) :
    MeasurableSet {q : (ℕ → RootedTreeClass) × (ℕ → RootedTreeClass) |
      Tendsto (fun n ↦
        |∫ x, ψ x ∂(empiricalMeasure n q.1 : Measure RootedTreeClass) -
          ∫ x, ψ x ∂(empiricalMeasure n q.2 : Measure RootedTreeClass)|) atTop (𝓝 0)} :=
  measurableSet_tendsto_fun
    (fun n ↦ continuous_abs.measurable.comp
      (((measurable_integral_empiricalMeasure n hψm).comp measurable_fst).sub
        ((measurable_integral_empiricalMeasure n hψm).comp measurable_snd)))
    measurable_const

/-- **Lemma 6.4(a) (`arXiv:1709.10506`, `\label{lemma:samelimit}`)**: for any `0 < p ≤ 1`,
`p`-escapable probability measure `μ`, bounded `r`-local observable `ψ`, and `ε > 0`, there exists
a probability coupling `Q` of `treeBGRWLaw μ p` and
`treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p` on which `|P̂_n(ω₁) ψ - P̂_n(ω₂) ψ| → 0`
with probability at least `1 - ε`. -/
theorem exists_ray_coupling_eps (μ : Measure RootedTreeClass) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hμ : IsPEscapable p μ) (r : ℕ)
    {ψ : RootedTreeClass → ℝ} (hψ : IsRLocal r ψ) {B : ℝ} (hB : ∀ x, |ψ x| ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Measure ((ℕ → RootedTreeClass) × (ℕ → RootedTreeClass)),
      IsProbabilityMeasure Q ∧
      Q.map Prod.fst = treeBGRWLaw μ p ∧
      Q.map Prod.snd = treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p ∧
      1 - ε ≤ Q.real {q | Tendsto (fun n ↦
        |∫ x, ψ x ∂(empiricalMeasure n q.1 : Measure RootedTreeClass) -
          ∫ x, ψ x ∂(empiricalMeasure n q.2 : Measure RootedTreeClass)|) atTop (𝓝 0)} := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · let Q := (treeBGRWLaw μ p).prod (treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p)
    refine ⟨Q, inferInstance, Measure.fst_prod, Measure.snd_prod, ?_⟩
    have hconst : ∀ x, ψ x = ψ rootTreeClass := fun x ↦ by
      rw [← hψ x, ← hψ rootTreeClass, treeBall_zero, treeBall_zero]
    have hzero : ∀ (q : (ℕ → RootedTreeClass) × (ℕ → RootedTreeClass)) (n : ℕ),
        |∫ x, ψ x ∂(empiricalMeasure n q.1 : Measure RootedTreeClass) -
          ∫ x, ψ x ∂(empiricalMeasure n q.2 : Measure RootedTreeClass)| = 0 := fun q n ↦ by
      rw [empiricalMeasure_integral, empiricalMeasure_integral]
      simp only [hconst, sub_self, abs_zero]
    have huniv : {q : (ℕ → RootedTreeClass) × (ℕ → RootedTreeClass) | Tendsto (fun n ↦
        |∫ x, ψ x ∂(empiricalMeasure n q.1 : Measure RootedTreeClass) -
          ∫ x, ψ x ∂(empiricalMeasure n q.2 : Measure RootedTreeClass)|) atTop (𝓝 0)} =
        Set.univ := by
      ext q; simp only [mem_ofPred_eq, mem_univ, iff_true, hzero]
      exact tendsto_const_nhds
    rw [huniv, probReal_univ]; linarith
  · obtain ⟨C, β, hC, hβ, hray⟩ := exists_rayBGRWState_visit_even_le_uniform hp0 hp1
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (C / (ε * β))
    let m := max m₀ 1
    have hm1 : 1 ≤ m := le_max_right m₀ 1
    let ℓ := r + m
    have hrℓ : r < ℓ := by omega
    have hsub : ℓ - r = m := by omega
    have hCε : C * Real.exp (-β * (m : ℝ)) ≤ ε := by
      have hlin : β * (m : ℝ) ≤ Real.exp (β * (m : ℝ)) := by
        linarith [Real.add_one_le_exp (β * (m : ℝ))]
      have hm_gt : C / (ε * β) < (m : ℝ) := hm₀.trans_le (by exact_mod_cast le_max_left m₀ 1)
      have hCm : C / ε < β * (m : ℝ) := by
        have h1 := (div_lt_iff₀ (by positivity : 0 < ε * β)).mp hm_gt
        rw [div_lt_iff₀ hε]; linarith
      have hexp : C / ε ≤ Real.exp (β * (m : ℝ)) := hCm.le.trans hlin
      rw [show -β * (m : ℝ) = -(β * (m : ℝ)) by ring, Real.exp_neg,
        mul_inv_le_iff₀ (Real.exp_pos _)]
      exact (div_le_iff₀' hε).mp hexp
    obtain ⟨Q, hQprob, hfst, hsnd, hQbound⟩ :=
      exists_ray_coupling_of_le_hit μ p hμ hr hrℓ hψ hB
    refine ⟨Q, hQprob, hfst, hsnd, ?_⟩
    have hhit_le : (bgrwStateLaw rayBGRWState p).real {ω | rayHitTime (ℓ - r) ω < ⊤} ≤ ε := by
      have heq : {ω : ℕ → BGRWState | rayHitTime (ℓ - r) ω < ⊤} =
          {ω | ∃ t : ℕ, (ω t).posNat = 2 * m} := by
        ext ω; simp [hsub]
      rw [heq]
      exact (hray le_rfl hp1 m).trans hCε
    linarith

/-- Equivalence between `ℙ_{μ, p}`-almost-sure convergence of `P̂_n ψ` to `c` and
`ℙ_{Q*, v_0, p}`-almost-sure convergence to `c` for any `p`-escapable probability measure `μ`. -/
theorem treeBGRWLaw_real_tendsto_empiricalMeasure_iff_ray (μ : Measure RootedTreeClass)
    [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hμ : IsPEscapable p μ)
    (r : ℕ) {ψ : RootedTreeClass → ℝ} (hψ : IsRLocal r ψ) {B : ℝ} (hB : ∀ x, |ψ x| ≤ B)
    (c : ℝ) :
    (treeBGRWLaw μ p).real {ω |
        Tendsto (fun n ↦ ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass))
          atTop (𝓝 c)} = 1 ↔
      (treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p).real {ω |
        Tendsto (fun n ↦ ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass))
          atTop (𝓝 c)} = 1 := by
  let S : Set (ℕ → RootedTreeClass) := {ω |
    Tendsto (fun n ↦ ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass)) atTop (𝓝 c)}
  have hψm : Measurable ψ := hψ.continuous.measurable
  have hSm : MeasurableSet S := measurableSet_tendsto_empirical 0 hψm c
  let D : Set ((ℕ → RootedTreeClass) × (ℕ → RootedTreeClass)) := {q |
    Tendsto (fun n ↦
      |∫ x, ψ x ∂(empiricalMeasure n q.1 : Measure RootedTreeClass) -
        ∫ x, ψ x ∂(empiricalMeasure n q.2 : Measure RootedTreeClass)|) atTop (𝓝 0)}
  have hDm : MeasurableSet D := measurableSet_tendsto_empirical_diff hψm
  have hlim_add : ∀ {f g : ℕ → ℝ}, Tendsto f atTop (𝓝 c) →
      Tendsto (fun n ↦ |f n - g n|) atTop (𝓝 0) → Tendsto g atTop (𝓝 c) := fun {f g} hf hdiff ↦ by
    have hd0 : Tendsto (fun n ↦ g n - f n) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs, abs_sub_comm] using hdiff)
    simpa using hd0.add hf
  have hlim_sub : ∀ {f g : ℕ → ℝ}, Tendsto g atTop (𝓝 c) →
      Tendsto (fun n ↦ |f n - g n|) atTop (𝓝 0) → Tendsto f atTop (𝓝 c) := fun {f g} hg hdiff ↦ by
    have hd0 : Tendsto (fun n ↦ f n - g n) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hdiff)
    simpa using hd0.add hg
  constructor
  · intro hμ1
    refine le_antisymm measureReal_le_one (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨Q, _, hfst, hsnd, hQD⟩ := exists_ray_coupling_eps μ hp0 hp1 hμ r hψ hB hε
    have hQ1 : Q.real (Prod.fst ⁻¹' S) = 1 := by
      rw [Measure.real_def, ← Measure.map_apply measurable_fst hSm, hfst, ← Measure.real_def]
      exact hμ1
    have hQ2 : (treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p).real S =
        Q.real (Prod.snd ⁻¹' S) := by
      rw [Measure.real_def, ← hsnd, Measure.map_apply measurable_snd hSm, ← Measure.real_def]
    have hsub : (Prod.fst ⁻¹' S) ∩ D ⊆ Prod.snd ⁻¹' S := fun q ⟨hq1, hqD⟩ ↦ hlim_add hq1 hqD
    have hcompl1 : Q.real (Prod.fst ⁻¹' S)ᶜ = 0 := by
      rw [probReal_compl_eq_one_sub (hSm.preimage measurable_fst), hQ1, sub_self]
    have hinter : 1 - ε ≤ Q.real ((Prod.fst ⁻¹' S) ∩ D) := by
      have hDu : D ⊆ ((Prod.fst ⁻¹' S) ∩ D) ∪ (Prod.fst ⁻¹' S)ᶜ := fun q hq ↦ by
        by_cases h : q ∈ Prod.fst ⁻¹' S
        · exact Or.inl ⟨h, hq⟩
        · exact Or.inr h
      have hle := (measureReal_mono hDu (measure_ne_top Q _)).trans (measureReal_union_le _ _)
      rw [hcompl1, add_zero] at hle
      exact hQD.trans hle
    have hfin := hinter.trans (measureReal_mono hsub (measure_ne_top Q _))
    rw [← hQ2] at hfin
    linarith
  · intro hray1
    refine le_antisymm measureReal_le_one (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨Q, _, hfst, hsnd, hQD⟩ := exists_ray_coupling_eps μ hp0 hp1 hμ r hψ hB hε
    have hQ2 : Q.real (Prod.snd ⁻¹' S) = 1 := by
      rw [Measure.real_def, ← Measure.map_apply measurable_snd hSm, hsnd, ← Measure.real_def]
      exact hray1
    have hQ1 : (treeBGRWLaw μ p).real S = Q.real (Prod.fst ⁻¹' S) := by
      rw [Measure.real_def, ← hfst, Measure.map_apply measurable_fst hSm, ← Measure.real_def]
    have hsub : (Prod.snd ⁻¹' S) ∩ D ⊆ Prod.fst ⁻¹' S := fun q ⟨hq2, hqD⟩ ↦ hlim_sub hq2 hqD
    have hcompl2 : Q.real (Prod.snd ⁻¹' S)ᶜ = 0 := by
      rw [probReal_compl_eq_one_sub (hSm.preimage measurable_snd), hQ2, sub_self]
    have hinter : 1 - ε ≤ Q.real ((Prod.snd ⁻¹' S) ∩ D) := by
      have hDu : D ⊆ ((Prod.snd ⁻¹' S) ∩ D) ∪ (Prod.snd ⁻¹' S)ᶜ := fun q hq ↦ by
        by_cases h : q ∈ Prod.snd ⁻¹' S
        · exact Or.inl ⟨h, hq⟩
        · exact Or.inr h
      have hle := (measureReal_mono hDu (measure_ne_top Q _)).trans (measureReal_union_le _ _)
      rw [hcompl2, add_zero] at hle
      exact hQD.trans hle
    have hfin := hinter.trans (measureReal_mono hsub (measure_ne_top Q _))
    rw [← hQ1] at hfin
    linarith

/-- **Lemma 6.1 (`arXiv:1709.10506`, `\label{lem:forget}`)**: for any `0 < p ≤ 1`, any two
`p`-escapable probability measures `μ, ν` on `RootedTreeClass`, any bounded `r`-local function `ψ`,
and any constant `c : ℝ`, if `P̂_n ψ → c` `ℙ_{ν, p}`-a.s., then `P̂_n ψ → c` `ℙ_{μ, p}`-a.s. -/
theorem ae_empiricalMeasure_tendsto_of_escapable {μ ν : Measure RootedTreeClass}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hμ : IsPEscapable p μ) (hν : IsPEscapable p ν) (r : ℕ) {ψ : RootedTreeClass → ℝ}
    (hψ : IsRLocal r ψ) {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) {c : ℝ}
    (hconv : ∀ᵐ ω ∂(treeBGRWLaw ν p),
      Tendsto (fun n ↦ ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass))
        atTop (𝓝 c)) :
    ∀ᵐ ω ∂(treeBGRWLaw μ p),
      Tendsto (fun n ↦ ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass))
        atTop (𝓝 c) := by
  let S : Set (ℕ → RootedTreeClass) := {ω |
    Tendsto (fun n ↦ ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass)) atTop (𝓝 c)}
  have hSm : MeasurableSet S := measurableSet_tendsto_empirical 0 hψ.continuous.measurable c
  have hprob_eq_one : ∀ (ρ : Measure RootedTreeClass) [IsProbabilityMeasure ρ],
      (∀ᵐ ω ∂(treeBGRWLaw ρ p), ω ∈ S) ↔ (treeBGRWLaw ρ p).real S = 1 := fun ρ _ ↦ by
    constructor
    · intro hae
      have h0 : treeBGRWLaw ρ p Sᶜ = 0 := ae_iff.mp hae
      have hr : (treeBGRWLaw ρ p).real Sᶜ = 0 := by simp [Measure.real, h0]
      rw [probReal_compl_eq_one_sub hSm] at hr
      linarith
    · intro h1
      rw [ae_iff]
      have hcompl : (treeBGRWLaw ρ p).real Sᶜ = 0 := by
        rw [probReal_compl_eq_one_sub hSm, h1, sub_self]
      rw [Measure.real_def] at hcompl
      exact (ENNReal.toReal_eq_zero_iff _).mp hcompl |>.resolve_right (measure_ne_top _ _)
  have hν1 : (treeBGRWLaw ν p).real S = 1 := (hprob_eq_one ν).mp hconv
  have hray1 : (treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p).real S = 1 :=
    (treeBGRWLaw_real_tendsto_empiricalMeasure_iff_ray ν hp0 hp1 hν r hψ hB c).mp hν1
  have hμ1 : (treeBGRWLaw μ p).real S = 1 :=
    (treeBGRWLaw_real_tendsto_empiricalMeasure_iff_ray μ hp0 hp1 hμ r hψ hB c).mpr hray1
  exact (hprob_eq_one μ).mpr hμ1

end Papers.arxiv_1709_10506
