module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Babenko, Svitlana Konareva,
   "Inequalities of Jackson–Stechkin type for approximation of elements of Hilbert space
   (in Russian)", arXiv:1703.04655v1, https://arxiv.org/abs/1703.04655. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1703_04655.LinearMethodEstimates
public import Papers.arxiv_1703_04655.SpectralRealizations
public import Papers.arxiv_1703_04655.VasilievPhiWeights
public import Papers.arxiv_1703_04655.VasilievPsiWeights

/-!
# Jackson–Stechkin Inequalities with Vasil'ev Weights and Concrete Realizations

Formalization of Theorems 4, 5, and 6 (Section 6) and the three concrete Hilbert-space
applications (Section 7: periodic functions `L²(𝕋)`, real-line functions `L²(ℝ)`, and Besicovitch
almost periodic functions `Π̃`) of Babenko and Konareva,
*Inequalities of Jackson–Stechkin type for approximation of elements of Hilbert space
(in Russian)*, `arXiv:1703.04655v1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Abstract Jackson–Stechkin inequalities (Section 6):
  - `theorem_4`, `theorem_4_sup`: Theorem 4 for `ψ ∈ Φ` using Vasil'ev's polynomial weight `Ṽ`.
  - `theorem_5_lp`, `theorem_5_sup`: Theorem 5 for `ψ ∈ Ψ` and `γ ≥ 7π / 5` using Vasil'ev's
    spline weight `V*`.
  - `theorem_6_lp`, `theorem_6_sup`: Theorem 6 for `ψ ∈ Ψ` and `γ = π` using Vasil'ev's step
    weight `V̂`.
- Concrete Hilbert-space realizations (Section 7):
  - Periodic functions `L²(𝕋)`: `periodic_theorem_3_bestApprox`, `periodic_corollary_2_lp`,
    `periodic_corollary_2_sup`, `periodic_theorem_4`, `periodic_theorem_5_lp`,
    `periodic_theorem_5_sup`, `periodic_theorem_6_lp`, `periodic_theorem_6_sup`.
  - Real-line functions `L²(ℝ)` and entire functions of exponential type `σ`:
    `bestSpectralApprox_realLinePVM_eq_infDist_bandLimited`, `realLine_theorem_3_bestApprox`,
    `realLine_theorem_3_bestApprox_sharp`, `realLine_corollary_2_lp`, `realLine_corollary_2_sup`,
    `realLine_theorem_4`, `realLine_theorem_5_lp`, `realLine_theorem_5_sup`,
    `realLine_theorem_6_lp`, `realLine_theorem_6_sup`.
  - Besicovitch almost periodic space `Π̃`: `besicovitchApproxError`,
    `besicovitchApproxError_eq_bestSpectralApprox`, `besicovitchApproxError_sq_eq_tsum`,
    `besicovitch_theorem_3_bestApprox`, `besicovitch_theorem_3_bestApprox_sharp`,
    `besicovitch_corollary_2_lp`, `besicovitch_corollary_2_sup`, `besicovitch_theorem_4`,
    `besicovitch_theorem_5_lp`, `besicovitch_theorem_5_sup`, `besicovitch_theorem_6_lp`,
    `besicovitch_theorem_6_sup`.
- Joint intended-domain non-vacuity verification: `inPsiClass_associatedPsi_firstDiffPhi`,
  `joint_hypotheses_inhabited_realLine`.
-/

public section

namespace Papers.arxiv_1703_04655

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal

/-! ### 1. Abstract Jackson–Stechkin Theorems 4, 5, and 6 (Section 6) -/

section AbstractJacksonStechkin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem inv_sqrt_GFunc_le_inv_sqrt_psiMean
    {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ)
    {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ)
    (hmean : psiMean ψ ≤ GFunc ψ V 1 γ) :
    1 / Real.sqrt (GFunc ψ V (γ / σ) σ) ≤ 1 / Real.sqrt (psiMean ψ) := by
  rw [GFunc_scaling ψ V hγ hσ]
  have hpos : 0 < psiMean ψ := hψ.psiMean_pos
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt hmean)

/-- **Theorem 4** (`Теорема 4`, `arXiv:1703.04655v1`, Section 6, `main.tex:521-523`,
Eqs. (18)–(19)): for every continuous `φ : ℂ → ℂ` with `ψ = AssociatedPsi φ ∈ Φ`, there exist a
normalized weight `V` on `[0, 1]` and `γ > 0` such that for every `x ∈ H`, `σ > 0`, and `2 ≤ p < ∞`,
`E_σ(x) ≤ (1 / √(ℐ(ψ))) * ω_φ(x; L_{p,V}([0, γ / σ]))`, and likewise for `p = ∞` with
`ω_φ(x; γ / σ)`. -/
theorem theorem_4 (P : TauCeti.ProjValMeasure ℝ H)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ)) :
    ∃ (V : ℝ → ℝ) (γ : ℝ), IsNormalizedWeight V ∧ 0 < γ ∧
      (∀ (x : H) {σ p : ℝ}, 0 < σ → 2 ≤ p →
        bestSpectralApprox P σ x ≤
          (1 / Real.sqrt (psiMean (AssociatedPsi φ))) *
            weightedGenModulus P φ hφ p V x (γ / σ)) ∧
      (∀ (x : H) {σ : ℝ}, 0 < σ →
        bestSpectralApprox P σ x ≤
          (1 / Real.sqrt (psiMean (AssociatedPsi φ))) * genModulus P φ hφ x (γ / σ)) := by
  obtain ⟨V, γ, hV, hγ, hmean⟩ := exists_normalizedWeight_and_gamma_ge_psiMean hψ
  refine ⟨V, γ, hV, hγ, fun x {σ p} hσ hp ↦ ?_, fun x {σ} hσ ↦ ?_⟩
  · have hδ : 0 < γ / σ := div_pos hγ hσ
    have hconst := inv_sqrt_GFunc_le_inv_sqrt_psiMean hψ hγ hσ hmean
    exact (corollary_2_lp P hφ hψ hV hδ hσ hp x).trans
      (mul_le_mul_of_nonneg_right hconst
        (weightedGenModulus_nonneg P φ hφ p hV.isWeight x hδ.le))
  · have hδ : 0 < γ / σ := div_pos hγ hσ
    have hconst := inv_sqrt_GFunc_le_inv_sqrt_psiMean hψ hγ hσ hmean
    exact (corollary_2_sup P hφ hψ hV hδ hσ x).trans
      (mul_le_mul_of_nonneg_right hconst (genModulus_nonneg P φ hφ x hδ.le))

/-- Uniform-modulus (`p = ∞`) form of **Theorem 4** (`Теорема 4`, `arXiv:1703.04655v1`,
Section 6, `main.tex:521-523`, Eq. (19)). -/
theorem theorem_4_sup (P : TauCeti.ProjValMeasure ℝ H)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (x : H) {σ : ℝ}, 0 < σ →
      bestSpectralApprox P σ x ≤
        (1 / Real.sqrt (psiMean (AssociatedPsi φ))) * genModulus P φ hφ x (γ / σ) := by
  obtain ⟨_, γ, _, hγ, _, hsup⟩ := theorem_4 P hφ hψ
  exact ⟨γ, hγ, hsup⟩

/-- **Theorem 5** (`Теорема 5`, `2 ≤ p < ∞`, `arXiv:1703.04655v1`, Section 6, `main.tex:543-545`,
Eq. (18)): for every continuous `φ : ℂ → ℂ` with `ψ = AssociatedPsi φ ∈ Ψ`, every `γ ≥ 7π / 5`,
`σ > 0`, `2 ≤ p`, and `x ∈ H`, `E_σ(x) ≤ (1 / √(ℐ(ψ))) * ω_φ(x; L_{p,V*}([0, γ / σ]))`. -/
theorem theorem_5_lp (P : TauCeti.ProjValMeasure ℝ H)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPsiClass (AssociatedPsi φ))
    {γ σ p : ℝ} (hγ : 7 * Real.pi / 5 ≤ γ) (hσ : 0 < σ) (hp : 2 ≤ p) (x : H) :
    bestSpectralApprox P σ x ≤
      (1 / Real.sqrt (psiMean (AssociatedPsi φ))) *
        weightedGenModulus P φ hφ p vasilievVStar x (γ / σ) := by
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  have hδ : 0 < γ / σ := div_pos hγ_pos hσ
  have hV := isNormalizedWeight_vasilievVStar
  have hconst := inv_sqrt_GFunc_le_inv_sqrt_psiMean hψ.inPhiClass hγ_pos hσ
    (psiMean_le_GFunc_vasilievVStar hψ hγ)
  exact (corollary_2_lp P hφ hψ.inPhiClass hV hδ hσ hp x).trans
    (mul_le_mul_of_nonneg_right hconst
      (weightedGenModulus_nonneg P φ hφ p hV.isWeight x hδ.le))

/-- **Theorem 5** (`Теорема 5`, `p = ∞`, `arXiv:1703.04655v1`, Section 6, `main.tex:543-545`,
Eq. (19)): for every continuous `φ : ℂ → ℂ` with `ψ = AssociatedPsi φ ∈ Ψ`, every `γ ≥ 7π / 5`,
`σ > 0`, and `x ∈ H`, `E_σ(x) ≤ (1 / √(ℐ(ψ))) * ω_φ(x; γ / σ)`. -/
theorem theorem_5_sup (P : TauCeti.ProjValMeasure ℝ H)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPsiClass (AssociatedPsi φ))
    {γ σ : ℝ} (hγ : 7 * Real.pi / 5 ≤ γ) (hσ : 0 < σ) (x : H) :
    bestSpectralApprox P σ x ≤
      (1 / Real.sqrt (psiMean (AssociatedPsi φ))) * genModulus P φ hφ x (γ / σ) := by
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  have hδ : 0 < γ / σ := div_pos hγ_pos hσ
  have hV := isNormalizedWeight_vasilievVStar
  have hconst := inv_sqrt_GFunc_le_inv_sqrt_psiMean hψ.inPhiClass hγ_pos hσ
    (psiMean_le_GFunc_vasilievVStar hψ hγ)
  exact (corollary_2_sup P hφ hψ.inPhiClass hV hδ hσ x).trans
    (mul_le_mul_of_nonneg_right hconst (genModulus_nonneg P φ hφ x hδ.le))

private theorem inv_sqrt_GFunc_vasilievVHat_le
    {ψ : ℝ → ℝ} (hψ : InPsiClass ψ) {σ : ℝ} (hσ : 0 < σ) :
    1 / Real.sqrt (GFunc ψ vasilievVHat (Real.pi / σ) σ) ≤
      Real.sqrt (4 / 3) * (1 / Real.sqrt (psiMean ψ)) := by
  rw [GFunc_scaling ψ vasilievVHat Real.pi_pos hσ]
  have hpos : 0 < psiMean ψ := hψ.inPhiClass.psiMean_pos
  have h1 : 1 / Real.sqrt (GFunc ψ vasilievVHat 1 Real.pi) ≤
      1 / Real.sqrt ((3 / 4 : ℝ) * psiMean ψ) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (three_fourths_psiMean_le_GFunc_vasilievVHat hψ))
  have h2 : 1 / Real.sqrt ((3 / 4 : ℝ) * psiMean ψ) =
      Real.sqrt (4 / 3) * (1 / Real.sqrt (psiMean ψ)) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num),
      Real.sqrt_div (by norm_num)]
    have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h4 : Real.sqrt 4 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hp : Real.sqrt (psiMean ψ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [h3, h4, hp]
  exact h1.trans_eq h2

/-- **Theorem 6** (`Теорема 6`, `2 ≤ p < ∞`, `arXiv:1703.04655v1`, Section 6, `main.tex:560-566`,
Eq. (20)): for every continuous `φ : ℂ → ℂ` with `ψ = AssociatedPsi φ ∈ Ψ`, every `σ > 0`, `2 ≤ p`,
and `x ∈ H`, `E_σ(x) ≤ (4 / 3)^{1/2} (1 / √(ℐ(ψ))) * ω_φ(x; L_{p,V̂}([0, π / σ]))`. -/
theorem theorem_6_lp (P : TauCeti.ProjValMeasure ℝ H)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPsiClass (AssociatedPsi φ))
    {σ p : ℝ} (hσ : 0 < σ) (hp : 2 ≤ p) (x : H) :
    bestSpectralApprox P σ x ≤
      Real.sqrt (4 / 3) * (1 / Real.sqrt (psiMean (AssociatedPsi φ))) *
        weightedGenModulus P φ hφ p vasilievVHat x (Real.pi / σ) := by
  have hδ : 0 < Real.pi / σ := div_pos Real.pi_pos hσ
  have hV := isNormalizedWeight_vasilievVHat
  exact (corollary_2_lp P hφ hψ.inPhiClass hV hδ hσ hp x).trans
    (mul_le_mul_of_nonneg_right (inv_sqrt_GFunc_vasilievVHat_le hψ hσ)
      (weightedGenModulus_nonneg P φ hφ p hV.isWeight x hδ.le))

/-- **Theorem 6** (`Теорема 6`, `p = ∞`, `arXiv:1703.04655v1`, Section 6, `main.tex:560-566`,
Eq. (20)): for every continuous `φ : ℂ → ℂ` with `ψ = AssociatedPsi φ ∈ Ψ`, every `σ > 0`, and
`x ∈ H`, `E_σ(x) ≤ (4 / 3)^{1/2} (1 / √(ℐ(ψ))) * ω_φ(x; π / σ)`. -/
theorem theorem_6_sup (P : TauCeti.ProjValMeasure ℝ H)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPsiClass (AssociatedPsi φ))
    {σ : ℝ} (hσ : 0 < σ) (x : H) :
    bestSpectralApprox P σ x ≤
      Real.sqrt (4 / 3) * (1 / Real.sqrt (psiMean (AssociatedPsi φ))) *
        genModulus P φ hφ x (Real.pi / σ) := by
  have hδ : 0 < Real.pi / σ := div_pos Real.pi_pos hσ
  have hV := isNormalizedWeight_vasilievVHat
  exact (corollary_2_sup P hφ hψ.inPhiClass hV hδ hσ x).trans
    (mul_le_mul_of_nonneg_right (inv_sqrt_GFunc_vasilievVHat_le hψ hσ)
      (genModulus_nonneg P φ hφ x hδ.le))

end AbstractJacksonStechkin

/-! ### 2. Application 1: Periodic Functions `L²(𝕋)` (Section 7) -/

section PeriodicApplications

/-- Theorem 3 (best approximation) specialized to `L²(𝕋)` (`T = 2π`). -/
theorem periodic_theorem_3_bestApprox
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (x : MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) :
    bestSpectralApprox periodicPVM σ x ^ 2 ≤
      (1 / GFunc (AssociatedPsi φ) V δ σ) *
        weightedGenModulus periodicPVM φ hφ 2 V x δ ^ 2 :=
  theorem_3_bestApprox periodicPVM hφ hψ hV hδ hσ x

/-- Corollary 2 (`2 ≤ p < ∞`) specialized to `L²(𝕋)` (`T = 2π`). -/
theorem periodic_corollary_2_lp
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsNormalizedWeight V) {δ σ p : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hp : 2 ≤ p)
    (x : MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) :
    bestSpectralApprox periodicPVM σ x ≤
      (1 / Real.sqrt (GFunc (AssociatedPsi φ) V δ σ)) *
        weightedGenModulus periodicPVM φ hφ p V x δ :=
  corollary_2_lp periodicPVM hφ hψ hV hδ hσ hp x

/-- Corollary 2 (`p = ∞`) specialized to `L²(𝕋)` (`T = 2π`). -/
theorem periodic_corollary_2_sup
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsNormalizedWeight V) {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (x : MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) :
    bestSpectralApprox periodicPVM σ x ≤
      (1 / Real.sqrt (GFunc (AssociatedPsi φ) V δ σ)) * genModulus periodicPVM φ hφ x δ :=
  corollary_2_sup periodicPVM hφ hψ hV hδ hσ x

/-- Theorem 4 specialized to `L²(𝕋)` (`T = 2π`). -/
theorem periodic_theorem_4
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ)) :
    ∃ (V : ℝ → ℝ) (γ : ℝ), IsNormalizedWeight V ∧ 0 < γ ∧
      (∀ (x : MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩))
          {σ p : ℝ}, 0 < σ → 2 ≤ p →
        bestSpectralApprox periodicPVM σ x ≤
          (1 / Real.sqrt (psiMean (AssociatedPsi φ))) *
            weightedGenModulus periodicPVM φ hφ p V x (γ / σ)) ∧
      (∀ (x : MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩))
          {σ : ℝ}, 0 < σ →
        bestSpectralApprox periodicPVM σ x ≤
          (1 / Real.sqrt (psiMean (AssociatedPsi φ))) *
            genModulus periodicPVM φ hφ x (γ / σ)) :=
  theorem_4 periodicPVM hφ hψ

/-- Theorem 5 (`2 ≤ p < ∞`) specialized to `L²(𝕋)` (`T = 2π`). -/
theorem periodic_theorem_5_lp
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPsiClass (AssociatedPsi φ))
    {γ σ p : ℝ} (hγ : 7 * Real.pi / 5 ≤ γ) (hσ : 0 < σ) (hp : 2 ≤ p)
    (x : MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) :
    bestSpectralApprox periodicPVM σ x ≤
      (1 / Real.sqrt (psiMean (AssociatedPsi φ))) *
        weightedGenModulus periodicPVM φ hφ p vasilievVStar x (γ / σ) :=
  theorem_5_lp periodicPVM hφ hψ hγ hσ hp x

/-- Theorem 5 (`p = ∞`) specialized to `L²(𝕋)` (`T = 2π`). -/
theorem periodic_theorem_5_sup
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPsiClass (AssociatedPsi φ))
    {γ σ : ℝ} (hγ : 7 * Real.pi / 5 ≤ γ) (hσ : 0 < σ)
    (x : MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) :
    bestSpectralApprox periodicPVM σ x ≤
      (1 / Real.sqrt (psiMean (AssociatedPsi φ))) *
        genModulus periodicPVM φ hφ x (γ / σ) :=
  theorem_5_sup periodicPVM hφ hψ hγ hσ x

/-- Theorem 6 (`2 ≤ p < ∞`) specialized to `L²(𝕋)` (`T = 2π`). -/
theorem periodic_theorem_6_lp
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPsiClass (AssociatedPsi φ))
    {σ p : ℝ} (hσ : 0 < σ) (hp : 2 ≤ p)
    (x : MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) :
    bestSpectralApprox periodicPVM σ x ≤
      Real.sqrt (4 / 3) * (1 / Real.sqrt (psiMean (AssociatedPsi φ))) *
        weightedGenModulus periodicPVM φ hφ p vasilievVHat x (Real.pi / σ) :=
  theorem_6_lp periodicPVM hφ hψ hσ hp x

/-- Theorem 6 (`p = ∞`) specialized to `L²(𝕋)` (`T = 2π`). -/
theorem periodic_theorem_6_sup
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPsiClass (AssociatedPsi φ))
    {σ : ℝ} (hσ : 0 < σ)
    (x : MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) :
    bestSpectralApprox periodicPVM σ x ≤
      Real.sqrt (4 / 3) * (1 / Real.sqrt (psiMean (AssociatedPsi φ))) *
        genModulus periodicPVM φ hφ x (Real.pi / σ) :=
  theorem_6_sup periodicPVM hφ hψ hσ x

end PeriodicApplications

/-! ### 3. Application 2: Real-Line Functions `L²(ℝ)` and Exponential Type `σ` (Section 7) -/

section RealLineApplications

/-- On `L²(ℝ)`, `bestSpectralApprox realLinePVM σ x` coincides with the `L²`-distance from `x`
to the subspace `MeasureTheory.Lp.bandLimitedSubspace ℝ ℂ σ` of functions of exponential type
`σ`. -/
theorem bestSpectralApprox_realLinePVM_eq_infDist_bandLimited (σ : ℝ)
    (x : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    bestSpectralApprox realLinePVM σ x =
      Metric.infDist x
        (MeasureTheory.Lp.bandLimitedSubspace ℝ ℂ σ :
          Set (MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))) := by
  rw [bestSpectralApprox_def, spectralSubspace_def,
    range_realLinePVM_proj_Ioo_eq_bandLimitedSubspace]

/-- Theorem 3 (best approximation by functions of exponential type `σ`) on `L²(ℝ)`. -/
theorem realLine_theorem_3_bestApprox
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (x : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    Metric.infDist x
        (MeasureTheory.Lp.bandLimitedSubspace ℝ ℂ σ :
          Set (MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))) ^ 2 ≤
      (1 / GFunc (AssociatedPsi φ) V δ σ) *
        weightedGenModulus realLinePVM φ hφ 2 V x δ ^ 2 := by
  rw [← bestSpectralApprox_realLinePVM_eq_infDist_bandLimited]
  exact theorem_3_bestApprox realLinePVM hφ hψ hV hδ hσ x

/-- Sharpness of Theorem 3 on `L²(ℝ)`: the constant `1 / 𝒢(V, δ, σ)` is best possible on `L²(ℝ)`
because `realLinePVM` has full support on all nondegenerate closed intervals. -/
theorem realLine_theorem_3_bestApprox_sharp
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / GFunc (AssociatedPsi φ) V δ σ) :
    ∃ x : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ),
      (∃ t : ℝ, x ≠ TauCeti.ProjValMeasure.pvmUnitaryGroup realLinePVM t x) ∧
      c * weightedGenModulus realLinePVM φ hφ 2 V x δ ^ 2 <
        Metric.infDist x
          (MeasureTheory.Lp.bandLimitedSubspace ℝ ℂ σ :
            Set (MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))) ^ 2 := by
  obtain ⟨x, horb, hx⟩ := theorem_3_bestApprox_sharp realLinePVM hφ hψ hV hδ hσ
    realLinePVM_proj_Icc_ne_zero hc0 hc
  rw [bestSpectralApprox_realLinePVM_eq_infDist_bandLimited] at hx
  exact ⟨x, horb, hx⟩

/-- Corollary 2 (`2 ≤ p < ∞`) on `L²(ℝ)`. -/
theorem realLine_corollary_2_lp
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsNormalizedWeight V) {δ σ p : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hp : 2 ≤ p)
    (x : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    Metric.infDist x
        (MeasureTheory.Lp.bandLimitedSubspace ℝ ℂ σ :
          Set (MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))) ≤
      (1 / Real.sqrt (GFunc (AssociatedPsi φ) V δ σ)) *
        weightedGenModulus realLinePVM φ hφ p V x δ := by
  rw [← bestSpectralApprox_realLinePVM_eq_infDist_bandLimited]
  exact corollary_2_lp realLinePVM hφ hψ hV hδ hσ hp x

/-- Corollary 2 (`p = ∞`) on `L²(ℝ)`. -/
theorem realLine_corollary_2_sup
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsNormalizedWeight V) {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (x : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    Metric.infDist x
        (MeasureTheory.Lp.bandLimitedSubspace ℝ ℂ σ :
          Set (MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))) ≤
      (1 / Real.sqrt (GFunc (AssociatedPsi φ) V δ σ)) * genModulus realLinePVM φ hφ x δ := by
  rw [← bestSpectralApprox_realLinePVM_eq_infDist_bandLimited]
  exact corollary_2_sup realLinePVM hφ hψ hV hδ hσ x

/-- Theorem 4 on `L²(ℝ)`. -/
theorem realLine_theorem_4
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ)) :
    ∃ (V : ℝ → ℝ) (γ : ℝ), IsNormalizedWeight V ∧ 0 < γ ∧
      (∀ (x : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))
          {σ p : ℝ}, 0 < σ → 2 ≤ p →
        Metric.infDist x
            (MeasureTheory.Lp.bandLimitedSubspace ℝ ℂ σ :
              Set (MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))) ≤
          (1 / Real.sqrt (psiMean (AssociatedPsi φ))) *
            weightedGenModulus realLinePVM φ hφ p V x (γ / σ)) ∧
      (∀ (x : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))
          {σ : ℝ}, 0 < σ →
        Metric.infDist x
            (MeasureTheory.Lp.bandLimitedSubspace ℝ ℂ σ :
              Set (MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))) ≤
          (1 / Real.sqrt (psiMean (AssociatedPsi φ))) *
            genModulus realLinePVM φ hφ x (γ / σ)) := by
  obtain ⟨V, γ, hV, hγ, hlp, hsup⟩ := theorem_4 realLinePVM hφ hψ
  refine ⟨V, γ, hV, hγ, fun x {σ p} hσ hp ↦ ?_, fun x {σ} hσ ↦ ?_⟩
  · rw [← bestSpectralApprox_realLinePVM_eq_infDist_bandLimited]; exact hlp x hσ hp
  · rw [← bestSpectralApprox_realLinePVM_eq_infDist_bandLimited]; exact hsup x hσ

/-- Theorem 5 (`2 ≤ p < ∞`) on `L²(ℝ)`. -/
theorem realLine_theorem_5_lp
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPsiClass (AssociatedPsi φ))
    {γ σ p : ℝ} (hγ : 7 * Real.pi / 5 ≤ γ) (hσ : 0 < σ) (hp : 2 ≤ p)
    (x : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    Metric.infDist x
        (MeasureTheory.Lp.bandLimitedSubspace ℝ ℂ σ :
          Set (MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))) ≤
      (1 / Real.sqrt (psiMean (AssociatedPsi φ))) *
        weightedGenModulus realLinePVM φ hφ p vasilievVStar x (γ / σ) := by
  rw [← bestSpectralApprox_realLinePVM_eq_infDist_bandLimited]
  exact theorem_5_lp realLinePVM hφ hψ hγ hσ hp x

/-- Theorem 5 (`p = ∞`) on `L²(ℝ)`. -/
theorem realLine_theorem_5_sup
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPsiClass (AssociatedPsi φ))
    {γ σ : ℝ} (hγ : 7 * Real.pi / 5 ≤ γ) (hσ : 0 < σ)
    (x : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    Metric.infDist x
        (MeasureTheory.Lp.bandLimitedSubspace ℝ ℂ σ :
          Set (MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))) ≤
      (1 / Real.sqrt (psiMean (AssociatedPsi φ))) *
        genModulus realLinePVM φ hφ x (γ / σ) := by
  rw [← bestSpectralApprox_realLinePVM_eq_infDist_bandLimited]
  exact theorem_5_sup realLinePVM hφ hψ hγ hσ x

/-- Theorem 6 (`2 ≤ p < ∞`) on `L²(ℝ)`. -/
theorem realLine_theorem_6_lp
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPsiClass (AssociatedPsi φ))
    {σ p : ℝ} (hσ : 0 < σ) (hp : 2 ≤ p)
    (x : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    Metric.infDist x
        (MeasureTheory.Lp.bandLimitedSubspace ℝ ℂ σ :
          Set (MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))) ≤
      Real.sqrt (4 / 3) * (1 / Real.sqrt (psiMean (AssociatedPsi φ))) *
        weightedGenModulus realLinePVM φ hφ p vasilievVHat x (Real.pi / σ) := by
  rw [← bestSpectralApprox_realLinePVM_eq_infDist_bandLimited]
  exact theorem_6_lp realLinePVM hφ hψ hσ hp x

/-- Theorem 6 (`p = ∞`) on `L²(ℝ)`. -/
theorem realLine_theorem_6_sup
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPsiClass (AssociatedPsi φ))
    {σ : ℝ} (hσ : 0 < σ)
    (x : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    Metric.infDist x
        (MeasureTheory.Lp.bandLimitedSubspace ℝ ℂ σ :
          Set (MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))) ≤
      Real.sqrt (4 / 3) * (1 / Real.sqrt (psiMean (AssociatedPsi φ))) *
        genModulus realLinePVM φ hφ x (Real.pi / σ) := by
  rw [← bestSpectralApprox_realLinePVM_eq_infDist_bandLimited]
  exact theorem_6_sup realLinePVM hφ hψ hσ x

end RealLineApplications

/-! ### 4. Application 3: Besicovitch Almost Periodic Space `Π̃` (Section 7) -/

section BesicovitchApplications

/-- Best approximation error `ℰ_σ(x) = inf {‖x - y‖ : y ∈ Π̃, Sp(y) ⊆ (-σ, σ)}` on
`BesicovitchSpace` (`arXiv:1703.04655v1`, Section 7). -/
noncomputable def besicovitchApproxError (σ : ℝ) (x : BesicovitchSpace) : ℝ :=
  Metric.infDist x {y : BesicovitchSpace | bohrSpectrum y ⊆ Set.Ioo (-σ) σ}

/-- Definitional unfolding of `besicovitchApproxError`. -/
theorem besicovitchApproxError_def (σ : ℝ) (x : BesicovitchSpace) :
    besicovitchApproxError σ x =
      Metric.infDist x {y : BesicovitchSpace | bohrSpectrum y ⊆ Set.Ioo (-σ) σ} := by rfl

/-- `besicovitchApproxError σ x` coincides with `bestSpectralApprox besicovitchPVM σ x`. -/
theorem besicovitchApproxError_eq_bestSpectralApprox (σ : ℝ) (x : BesicovitchSpace) :
    besicovitchApproxError σ x = bestSpectralApprox besicovitchPVM σ x := by
  rw [besicovitchApproxError_def, bestSpectralApprox_def, spectralSubspace_def]
  congr 1; ext y
  exact (mem_range_besicovitchPVM_proj_iff (Set.Ioo (-σ) σ) measurableSet_Ioo y).symm

/-- Parseval formula `ℰ_σ(x)² = ∑'_{λ ∈ ℝ, |λ| ≥ σ} |a(x, λ)|²`
(`arXiv:1703.04655v1`, Section 7). -/
theorem besicovitchApproxError_sq_eq_tsum (σ : ℝ) (x : BesicovitchSpace) :
    besicovitchApproxError σ x ^ 2 =
      ∑' lam : ℝ, if σ ≤ |lam| then ‖bohrCoeff x lam‖ ^ 2 else 0 := by
  rw [besicovitchApproxError_eq_bestSpectralApprox, bestSpectralApprox_eq_norm_proj_compl,
    besicovitchPVM_proj_compl_norm_sq]

/-- Theorem 3 (best approximation) on `BesicovitchSpace`. -/
theorem besicovitch_theorem_3_bestApprox
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (x : BesicovitchSpace) :
    besicovitchApproxError σ x ^ 2 ≤
      (1 / GFunc (AssociatedPsi φ) V δ σ) *
        weightedGenModulus besicovitchPVM φ hφ 2 V x δ ^ 2 := by
  rw [besicovitchApproxError_eq_bestSpectralApprox]
  exact theorem_3_bestApprox besicovitchPVM hφ hψ hV hδ hσ x

/-- Sharpness of Theorem 3 on `BesicovitchSpace`: the constant `1 / 𝒢(V, δ, σ)` is best possible
because `besicovitchPVM` assigns nonzero projections to all nondegenerate closed intervals. -/
theorem besicovitch_theorem_3_bestApprox_sharp
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / GFunc (AssociatedPsi φ) V δ σ) :
    ∃ x : BesicovitchSpace,
      (∃ t : ℝ, x ≠ TauCeti.ProjValMeasure.pvmUnitaryGroup besicovitchPVM t x) ∧
      c * weightedGenModulus besicovitchPVM φ hφ 2 V x δ ^ 2 <
        besicovitchApproxError σ x ^ 2 := by
  obtain ⟨x, horb, hx⟩ := theorem_3_bestApprox_sharp besicovitchPVM hφ hψ hV hδ hσ
    besicovitchPVM_proj_Icc_ne_zero hc0 hc
  rw [← besicovitchApproxError_eq_bestSpectralApprox] at hx
  exact ⟨x, horb, hx⟩

/-- Corollary 2 (`2 ≤ p < ∞`) on `BesicovitchSpace`. -/
theorem besicovitch_corollary_2_lp
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsNormalizedWeight V) {δ σ p : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hp : 2 ≤ p) (x : BesicovitchSpace) :
    besicovitchApproxError σ x ≤
      (1 / Real.sqrt (GFunc (AssociatedPsi φ) V δ σ)) *
        weightedGenModulus besicovitchPVM φ hφ p V x δ := by
  rw [besicovitchApproxError_eq_bestSpectralApprox]
  exact corollary_2_lp besicovitchPVM hφ hψ hV hδ hσ hp x

/-- Corollary 2 (`p = ∞`) on `BesicovitchSpace`. -/
theorem besicovitch_corollary_2_sup
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsNormalizedWeight V) {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (x : BesicovitchSpace) :
    besicovitchApproxError σ x ≤
      (1 / Real.sqrt (GFunc (AssociatedPsi φ) V δ σ)) *
        genModulus besicovitchPVM φ hφ x δ := by
  rw [besicovitchApproxError_eq_bestSpectralApprox]
  exact corollary_2_sup besicovitchPVM hφ hψ hV hδ hσ x

/-- Theorem 4 on `BesicovitchSpace`. -/
theorem besicovitch_theorem_4
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ)) :
    ∃ (V : ℝ → ℝ) (γ : ℝ), IsNormalizedWeight V ∧ 0 < γ ∧
      (∀ (x : BesicovitchSpace) {σ p : ℝ}, 0 < σ → 2 ≤ p →
        besicovitchApproxError σ x ≤
          (1 / Real.sqrt (psiMean (AssociatedPsi φ))) *
            weightedGenModulus besicovitchPVM φ hφ p V x (γ / σ)) ∧
      (∀ (x : BesicovitchSpace) {σ : ℝ}, 0 < σ →
        besicovitchApproxError σ x ≤
          (1 / Real.sqrt (psiMean (AssociatedPsi φ))) *
            genModulus besicovitchPVM φ hφ x (γ / σ)) := by
  obtain ⟨V, γ, hV, hγ, hlp, hsup⟩ := theorem_4 besicovitchPVM hφ hψ
  refine ⟨V, γ, hV, hγ, fun x {σ p} hσ hp ↦ ?_, fun x {σ} hσ ↦ ?_⟩
  · rw [besicovitchApproxError_eq_bestSpectralApprox]; exact hlp x hσ hp
  · rw [besicovitchApproxError_eq_bestSpectralApprox]; exact hsup x hσ

/-- Theorem 5 (`2 ≤ p < ∞`) on `BesicovitchSpace`. -/
theorem besicovitch_theorem_5_lp
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPsiClass (AssociatedPsi φ))
    {γ σ p : ℝ} (hγ : 7 * Real.pi / 5 ≤ γ) (hσ : 0 < σ) (hp : 2 ≤ p)
    (x : BesicovitchSpace) :
    besicovitchApproxError σ x ≤
      (1 / Real.sqrt (psiMean (AssociatedPsi φ))) *
        weightedGenModulus besicovitchPVM φ hφ p vasilievVStar x (γ / σ) := by
  rw [besicovitchApproxError_eq_bestSpectralApprox]
  exact theorem_5_lp besicovitchPVM hφ hψ hγ hσ hp x

/-- Theorem 5 (`p = ∞`) on `BesicovitchSpace`. -/
theorem besicovitch_theorem_5_sup
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPsiClass (AssociatedPsi φ))
    {γ σ : ℝ} (hγ : 7 * Real.pi / 5 ≤ γ) (hσ : 0 < σ)
    (x : BesicovitchSpace) :
    besicovitchApproxError σ x ≤
      (1 / Real.sqrt (psiMean (AssociatedPsi φ))) *
        genModulus besicovitchPVM φ hφ x (γ / σ) := by
  rw [besicovitchApproxError_eq_bestSpectralApprox]
  exact theorem_5_sup besicovitchPVM hφ hψ hγ hσ x

/-- Theorem 6 (`2 ≤ p < ∞`) on `BesicovitchSpace`. -/
theorem besicovitch_theorem_6_lp
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPsiClass (AssociatedPsi φ))
    {σ p : ℝ} (hσ : 0 < σ) (hp : 2 ≤ p)
    (x : BesicovitchSpace) :
    besicovitchApproxError σ x ≤
      Real.sqrt (4 / 3) * (1 / Real.sqrt (psiMean (AssociatedPsi φ))) *
        weightedGenModulus besicovitchPVM φ hφ p vasilievVHat x (Real.pi / σ) := by
  rw [besicovitchApproxError_eq_bestSpectralApprox]
  exact theorem_6_lp besicovitchPVM hφ hψ hσ hp x

/-- Theorem 6 (`p = ∞`) on `BesicovitchSpace`. -/
theorem besicovitch_theorem_6_sup
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPsiClass (AssociatedPsi φ))
    {σ : ℝ} (hσ : 0 < σ)
    (x : BesicovitchSpace) :
    besicovitchApproxError σ x ≤
      Real.sqrt (4 / 3) * (1 / Real.sqrt (psiMean (AssociatedPsi φ))) *
        genModulus besicovitchPVM φ hφ x (Real.pi / σ) := by
  rw [besicovitchApproxError_eq_bestSpectralApprox]
  exact theorem_6_sup besicovitchPVM hφ hψ hσ x

end BesicovitchApplications

/-! ### 5. Joint Intended-Domain Non-Vacuity Verification -/

section NonVacuity

/-- The first-difference symbol `firstDiffPhi z = z - 1` produces a spectral symbol
`AssociatedPsi firstDiffPhi t = 2 - 2 cos t` belonging to `InPsiClass`. -/
theorem inPsiClass_associatedPsi_firstDiffPhi :
    InPsiClass (AssociatedPsi firstDiffPhi) := by
  rw [inPsiClass_iff]
  refine ⟨inPhiClass_associatedPsi_firstDiffPhi, fun t ↦ ?_, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rw [associatedPsi_firstDiffPhi_eq, associatedPsi_firstDiffPhi_eq, Real.cos_neg]
  · rw [associatedPsi_firstDiffPhi_eq, associatedPsi_firstDiffPhi_eq,
      Real.cos_pi_sub, add_comm Real.pi t, Real.cos_add_pi]
  · have hInt : ∀ u : ℝ,
        ∫ s in (0 : ℝ)..u, AssociatedPsi firstDiffPhi s = 2 * u - 2 * Real.sin u := by
      intro u
      simp_rw [associatedPsi_firstDiffPhi_eq]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 u)
          (Real.continuous_cos.intervalIntegrable 0 u),
        intervalIntegral.integral_const, integral_cos]
      simp; ring
    rw [hInt t, hInt Real.pi, Real.sin_pi]
    have ht_pos : 0 < t := ht.1
    have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    have hlhs : t⁻¹ * (2 * t - 2 * Real.sin t) = 2 - 2 * Real.sin t / t := by
      field_simp [ht_pos.ne']
    have hrhs : Real.pi⁻¹ * (2 * Real.pi - 2 * 0) = 2 := by
      field_simp [Real.pi_ne_zero]; ring
    rw [hlhs, hrhs]
    have hdiv_pos : 0 < 2 * Real.sin t / t := by positivity
    linarith

/-- Joint non-vacuity sanity check: on `L²(ℝ)` with `realLinePVM` and `firstDiffPhi`, all
hypotheses of Theorems 3–6 (continuity of `φ`, `InPsiClass (AssociatedPsi φ)`, normalized
Vasil'ev weights `vasilievVStar` and `vasilievVHat`, and the full-support condition on closed
intervals) hold simultaneously. -/
theorem joint_hypotheses_inhabited_realLine :
    Continuous firstDiffPhi ∧
      InPsiClass (AssociatedPsi firstDiffPhi) ∧
      IsNormalizedWeight vasilievVStar ∧
      IsNormalizedWeight vasilievVHat ∧
      (∀ (t ε : ℝ), 0 < ε → realLinePVM.proj (Set.Icc t (t + ε)) measurableSet_Icc ≠ 0) :=
  ⟨continuous_firstDiffPhi, inPsiClass_associatedPsi_firstDiffPhi,
    isNormalizedWeight_vasilievVStar, isNormalizedWeight_vasilievVHat,
    realLinePVM_proj_Icc_ne_zero⟩

end NonVacuity

end Papers.arxiv_1703_04655

end
