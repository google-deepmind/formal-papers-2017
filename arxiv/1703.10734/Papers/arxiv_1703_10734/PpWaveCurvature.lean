module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Haradhan Kundu, Musavvir
   Ali, Zafar Ahsan, "Curvature properties of a special type of pure radiation metrics",
   arXiv:1703.10734 (v1), https://arxiv.org/abs/1703.10734. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1703_10734.PpWaveComponents

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 4: Venzi Spaces and Semisymmetry of the pp-Wave Metric (`ppWaveMetric`)

Establishes the Venzi space, curvature 2-form recurrency, semisymmetry, and Tachibana algebraic
identities satisfied by the pp-wave metric `\eqref{ppwm}` (`ppWaveMetric`), covering Section 4
Similarities 2–4 and 9 (`main.tex` lines 563–588):
* Venzi `R`-, `C`-, and `P`-space structures and recurrency of `Ω_{(R)l}^m`;
* semisymmetric conditions `R · R = R · S = R · C = R · P = C · R = C · S = C · C = C · P =
  P · S = P · R = P · C = 0`, `Q(S, R) = Q(S, C) = 0`, `P · 𝒮 = 0`, and `P · ℛ ≠ 0 ↔ S ≠ 0`.

## Main declarations

* `Papers.«arxiv-1703.10734».isVenziOneForm_ppWaveMetric_riemann`,
  `Papers.«arxiv-1703.10734».isVenziOneForm_ppWaveMetric_conformal`,
  `Papers.«arxiv-1703.10734».isVenziOneForm_ppWaveMetric_projective`,
  `Papers.«arxiv-1703.10734».isVenziSpace_ppWaveMetric_riemann`,
  `Papers.«arxiv-1703.10734».isVenziSpace_ppWaveMetric_conformal`,
  `Papers.«arxiv-1703.10734».isVenziSpace_ppWaveMetric_projective`,
  `Papers.«arxiv-1703.10734».areCurvatureTwoFormsRecurrentWith_ppWaveMetric_riemann`
* `Papers.«arxiv-1703.10734».isSemisymmetricManifold_ppWaveMetric`,
  `Papers.«arxiv-1703.10734».isSemisymmetric02_ppWave_riemann_ricci`,
  `Papers.«arxiv-1703.10734».isSemisymmetric04_ppWave_riemann_conformal`,
  `Papers.«arxiv-1703.10734».isSemisymmetric04_ppWave_riemann_projective`,
  `Papers.«arxiv-1703.10734».isSemisymmetric04_ppWave_conformal_riemann`,
  `Papers.«arxiv-1703.10734».isSemisymmetric02_ppWave_conformal_ricci`,
  `Papers.«arxiv-1703.10734».isSemisymmetric04_ppWave_conformal_conformal`,
  `Papers.«arxiv-1703.10734».isSemisymmetric04_ppWave_conformal_projective`,
  `Papers.«arxiv-1703.10734».isSemisymmetric02_ppWave_projective_ricci`,
  `Papers.«arxiv-1703.10734».tachibanaQ04_ricci_riemann_ppWaveMetric_eq_zero`,
  `Papers.«arxiv-1703.10734».tachibanaQ04_ricci_conformal_ppWaveMetric_eq_zero`,
  `Papers.«arxiv-1703.10734».isSemisymmetric04_ppWave_projective_riemann`,
  `Papers.«arxiv-1703.10734».isSemisymmetric04_ppWave_projective_conformal`,
  `Papers.«arxiv-1703.10734».deszcz11_ppWave_projective_ricciEndo_eq_zero`,
  `Papers.«arxiv-1703.10734».deszcz13_ppWave_projective_riemannOp_ne_zero_iff`

## Source correspondence

`main.tex` (`arXiv:1703.10734v1`), Section 4 (lines 563–588).
All declarations hold under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti.Manifold
open TopologicalSpace (Opens)
open TopologicalSpace.Opens
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1703_10734

section PpWaveCurvature

variable (h : Coord4 → ℝ) (hh_smooth : ContDiffOn ℝ ∞ h halfSpace4)
  (hh_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → h z₁ = h z₂)

/-! ### 2. Venzi Spaces and Curvature-2-Form Recurrency -/

private theorem isVenziOneForm_ppWave_du_of
    (D : (z : halfSpace4) → Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z))
    (hskew : ∀ z a b c d, D z a b c d = -D z b a c d)
    (hzero : ∀ z i j l m, i ≠ 0 → j ≠ 0 →
      D z (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) = 0)
    (c : halfSpace4 → ℝ) :
    IsVenziOneForm (ppWaveMetric h hh_smooth hh_indep_r) D (fun z ↦ c z • coordOneForm4 0 z) := by
  rw [isVenziOneForm_iff]
  intro z v₁ v₂ v₃ v₄ v₅
  have hker : ∀ u₁ u₂ : TangentSpace 𝓘(ℝ, Coord4) z,
      coordOneForm4 0 z u₁ = 0 → coordOneForm4 0 z u₂ = 0 → D z u₁ u₂ v₄ v₅ = 0 := by
    intro u₁ u₂ hu₁ hu₂
    rw [tangent_eq_sum_coordField4 z u₁]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = 0
    · subst hi; rw [hu₁, zero_mul]
    · rw [tangent_eq_sum_coordField4 z u₂]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j = 0
      · subst hj; simp [hu₂]
      · rw [tangent_eq_sum_coordField4 z v₄]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [tangent_eq_sum_coordField4 z v₅]
        simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_eq_zero fun m _ ↦ by simp only [hzero z i j l m hi hj, mul_zero]
  let α₁ := coordOneForm4 0 z v₁
  let α₂ := coordOneForm4 0 z v₂
  let α₃ := coordOneForm4 0 z v₃
  let w₁ := v₁ - α₁ • coordField4 0 z
  let w₂ := v₂ - α₂ • coordField4 0 z
  let w₃ := v₃ - α₃ • coordField4 0 z
  have hw₁ : coordOneForm4 0 z w₁ = 0 := by simp [w₁, α₁, map_sub, map_smul]
  have hw₂ : coordOneForm4 0 z w₂ = 0 := by simp [w₂, α₂, map_sub, map_smul]
  have hw₃ : coordOneForm4 0 z w₃ = 0 := by simp [w₃, α₃, map_sub, map_smul]
  have hv₁ : v₁ = w₁ + α₁ • coordField4 0 z := (sub_add_cancel v₁ _).symm
  have hv₂ : v₂ = w₂ + α₂ • coordField4 0 z := (sub_add_cancel v₂ _).symm
  have hv₃ : v₃ = w₃ + α₃ • coordField4 0 z := (sub_add_cancel v₃ _).symm
  have h00 : D z (coordField4 0 z) (coordField4 0 z) v₄ v₅ = 0 := by
    have h1 := hskew z (coordField4 0 z) (coordField4 0 z) v₄ v₅; linarith
  have hk12 := hker w₁ w₂ hw₁ hw₂
  have hk23 := hker w₂ w₃ hw₂ hw₃
  have hk31 := hker w₃ w₁ hw₃ hw₁
  have hs1 := hskew z w₁ (coordField4 0 z) v₄ v₅
  have hs2 := hskew z w₂ (coordField4 0 z) v₄ v₅
  have hs3 := hskew z w₃ (coordField4 0 z) v₄ v₅
  conv_lhs => rw [hv₁, hv₂, hv₃]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hw₁, hw₂, hw₃, coordOneForm4_basis, hk12, hk23, hk31, h00, hs1, hs2, hs3]
  ring

private theorem isVenziSpace_ppWave_of
    (D : (z : halfSpace4) → Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z))
    (hV : IsVenziOneForm (ppWaveMetric h hh_smooth hh_indep_r) D (fun _ ↦ coordOneForm4 0 _)) :
    IsVenziSpace (ppWaveMetric h hh_smooth hh_indep_r) D := by
  rw [isVenziSpace_iff_exists_ne_zero]
  let z₀ : halfSpace4 := ⟨coordVec 2, by simp [mem_halfSpace4_iff, coordVec_apply]⟩
  exact ⟨coordOneForm4 0, fun heq ↦ coordOneForm4_ne_zero 0 z₀ (congrFun heq z₀), hV⟩

/-- `c • du` is a Venzi 1-form for `R` on `ppWaveMetric` (`main.tex` line 569). -/
theorem isVenziOneForm_ppWaveMetric_riemann (c : halfSpace4 → ℝ) :
    IsVenziOneForm (ppWaveMetric h hh_smooth hh_indep_r)
      (riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r)) (fun z ↦ c z • coordOneForm4 0 z) :=
  isVenziOneForm_ppWave_du_of h hh_smooth hh_indep_r _
    (fun z ↦ riemannTensor04_antisymm_first _ z)
    (fun z i j l m hi hj ↦ by
      rw [riemannTensor04_ppWaveMetric_eq]
      exact ppWaveRiemannEntry_zero_of h z.1 (Or.inl ⟨hi, hj⟩)) c

/-- `c • du` is a Venzi 1-form for `C` on `ppWaveMetric` (`main.tex` line 569). -/
theorem isVenziOneForm_ppWaveMetric_conformal (c : halfSpace4 → ℝ) :
    IsVenziOneForm (ppWaveMetric h hh_smooth hh_indep_r)
      (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r))
      (fun z ↦ c z • coordOneForm4 0 z) :=
  isVenziOneForm_ppWave_du_of h hh_smooth hh_indep_r _
    (fun z ↦ conformalCurvature04_antisymm_first _ z)
    (fun z i j l m hi hj ↦ by
      rw [conformalCurvature04_ppWaveMetric_eq]
      exact ppWaveWeylEntry_zero_of h z.1 (Or.inl ⟨hi, hj⟩)) c

/-- `c • du` is a Venzi 1-form for `P` on `ppWaveMetric`. -/
theorem isVenziOneForm_ppWaveMetric_projective (c : halfSpace4 → ℝ) :
    IsVenziOneForm (ppWaveMetric h hh_smooth hh_indep_r)
      (projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r))
      (fun z ↦ c z • coordOneForm4 0 z) :=
  isVenziOneForm_ppWave_du_of h hh_smooth hh_indep_r _
    (fun z ↦ projectiveCurvature04_antisymm_first _ z)
    (fun z i j l m hi hj ↦ by
      rw [projectiveCurvature04_ppWaveMetric_eq]
      exact ppWaveProjectiveEntry_zero_of h z.1 (Or.inl ⟨hi, hj⟩)) c

theorem isVenziSpace_ppWaveMetric_riemann :
    IsVenziSpace (ppWaveMetric h hh_smooth hh_indep_r)
      (riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r)) :=
  isVenziSpace_ppWave_of h hh_smooth hh_indep_r _ (by
    have hV := isVenziOneForm_ppWaveMetric_riemann h hh_smooth hh_indep_r 1
    simpa only [Pi.one_apply, one_smul] using hV)

theorem isVenziSpace_ppWaveMetric_conformal :
    IsVenziSpace (ppWaveMetric h hh_smooth hh_indep_r)
      (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r)) :=
  isVenziSpace_ppWave_of h hh_smooth hh_indep_r _ (by
    have hV := isVenziOneForm_ppWaveMetric_conformal h hh_smooth hh_indep_r 1
    simpa only [Pi.one_apply, one_smul] using hV)

theorem isVenziSpace_ppWaveMetric_projective :
    IsVenziSpace (ppWaveMetric h hh_smooth hh_indep_r)
      (projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r)) :=
  isVenziSpace_ppWave_of h hh_smooth hh_indep_r _ (by
    have hV := isVenziOneForm_ppWaveMetric_projective h hh_smooth hh_indep_r 1
    simpa only [Pi.one_apply, one_smul] using hV)

theorem areCurvatureTwoFormsRecurrentWith_ppWaveMetric_riemann (c : halfSpace4 → ℝ) :
    AreCurvatureTwoFormsRecurrentWith (ppWaveMetric h hh_smooth hh_indep_r)
      (riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r))
      (fun z ↦ c z • coordOneForm4 0 z) :=
  (areCurvatureTwoFormsRecurrentWith_riemann_iff_isVenziOneForm _ _).mpr
    (isVenziOneForm_ppWaveMetric_riemann h hh_smooth hh_indep_r c)

/-! ### 3. Coordinate Endomorphism, Semisymmetry, and Tachibana Identities -/

private theorem coordOneForm4_zero_curvatureEndo04_ppWave (z : halfSpace4)
    (D : Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z))
    (hD1 : ∀ u v q : Fin 4,
      D (coordField4 u z) (coordField4 v z) (coordField4 q z) (coordField4 1 z) = 0)
    (x₁ x₂ x₃ : TangentSpace 𝓘(ℝ, Coord4) z) :
    coordOneForm4 0 z
        (curvatureEndo04 (ppWaveMetric h hh_smooth hh_indep_r) z D x₁ x₂ x₃) = 0 := by
  rw [tangent_eq_sum_coordField4 z x₁, tangent_eq_sum_coordField4 z x₂,
    tangent_eq_sum_coordField4 z x₃]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦
    mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _ ?_))
  rw [ppWaveMetric_def, curvatureEndo04_gprm_coordField4, map_sum]
  simp only [map_smul, smul_eq_mul, coordOneForm4_basis, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    gprmInv_ppWave_eq h hh_smooth hh_indep_r z.2]
  have hrow : ∀ m : Fin 4, ppWaveInvEntry h z.1 0 m = if m = 1 then (1 : ℝ) else 0 := fun m ↦ by
    fin_cases m <;> simp [ppWaveInvEntry_def]
  simp_rw [hrow]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact hD1 _ _ _

private theorem curvatureEndo04_ppWave_coordField4_ne_zero (z : halfSpace4)
    (D : Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z))
    (hD_lm : ∀ u v q m : Fin 4, q ≠ 0 → m ≠ 0 →
      D (coordField4 u z) (coordField4 v z) (coordField4 q z) (coordField4 m z) = 0)
    (u v : Fin 4) {q : Fin 4} (hq : q ≠ 0) :
    curvatureEndo04 (ppWaveMetric h hh_smooth hh_indep_r) z D
        (coordField4 u z) (coordField4 v z) (coordField4 q z) =
      D (coordField4 u z) (coordField4 v z) (coordField4 q z) (coordField4 0 z) •
        coordField4 1 z := by
  rw [ppWaveMetric_def, curvatureEndo04_gprm_coordField4, Fin.sum_univ_four]
  have hm : ∀ k : Fin 4,
      ∑ m : Fin 4, gprmInv (ppWaveBaseFun h hh_smooth hh_indep_r) 0 0 z.1 k m *
          D (coordField4 u z) (coordField4 v z) (coordField4 q z) (coordField4 m z) =
        ppWaveInvEntry h z.1 k 0 *
          D (coordField4 u z) (coordField4 v z) (coordField4 q z) (coordField4 0 z) := fun k ↦ by
    rw [Fin.sum_univ_four]
    simp_rw [gprmInv_ppWave_eq h hh_smooth hh_indep_r z.2,
      hD_lm u v q 1 hq (by decide), hD_lm u v q 2 hq (by decide), hD_lm u v q 3 hq (by decide)]
    ring
  simp_rw [hm, ppWaveInvEntry_def]
  simp

private theorem deszcz02_ppWave_ricci_eq_zero_of (z : halfSpace4)
    (D : Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z))
    (hD1 : ∀ u v q : Fin 4,
      D (coordField4 u z) (coordField4 v z) (coordField4 q z) (coordField4 1 z) = 0) :
    deszcz02 (ppWaveMetric h hh_smooth hh_indep_r) z D
      (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z) = 0 := by
  have hS : ∀ a b : TangentSpace 𝓘(ℝ, Coord4) z,
      ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z a b =
        ppWaveRicciEntry h z.1 0 0 * (coordOneForm4 0 z a * coordOneForm4 0 z b) := by
    intro a b
    rw [tangent_eq_sum_coordField4 z a, tangent_eq_sum_coordField4 z b]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      ricciTensor02_ppWaveMetric_eq, coordOneForm4_basis]
    simp [Fin.sum_univ_four, ppWaveRicciEntry_def]; ring
  ext x₁ x₂ u v
  simp only [deszcz02_apply, LinearMap.zero_apply, hS,
    coordOneForm4_zero_curvatureEndo04_ppWave h hh_smooth hh_indep_r z D hD1]
  ring

private theorem deszcz04_ppWave_eq_zero_of (z : halfSpace4)
    (D H : Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z))
    (hD_lm : ∀ u v q m : Fin 4, q ≠ 0 → m ≠ 0 →
      D (coordField4 u z) (coordField4 v z) (coordField4 q z) (coordField4 m z) = 0)
    (hD_one : ∀ u v q : Fin 4,
      D (coordField4 u z) (coordField4 v z) (coordField4 q z) (coordField4 1 z) = 0 ∧
      D (coordField4 u z) (coordField4 v z) (coordField4 1 z) (coordField4 q z) = 0)
    (hH_anti1 : ∀ a b c d, H a b c d = -H b a c d)
    (hH_swap : ∀ a b c d, H a b c d = H c d a b)
    (hH_zero : ∀ i j l m : Fin 4, ((i ≠ 0 ∧ j ≠ 0) ∨ (l ≠ 0 ∧ m ≠ 0)) →
      H (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) = 0)
    (hH_one : ∀ i j l m : Fin 4, (i = 1 ∨ j = 1 ∨ l = 1 ∨ m = 1) →
      H (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) = 0) :
    deszcz04 (ppWaveMetric h hh_smooth hh_indep_r) z D H = 0 := by
  have hD1 : ∀ u v q : Fin 4,
      D (coordField4 u z) (coordField4 v z) (coordField4 q z) (coordField4 1 z) = 0 :=
    fun u v q ↦ (hD_one u v q).1
  have hpair : ∀ u v a b c d : Fin 4,
      let L := curvatureEndo04 (ppWaveMetric h hh_smooth hh_indep_r) z D
        (coordField4 u z) (coordField4 v z)
      H (L (coordField4 a z)) (coordField4 b z) (coordField4 c z) (coordField4 d z) +
        H (coordField4 a z) (L (coordField4 b z)) (coordField4 c z) (coordField4 d z) = 0 := by
    intro u v a b c d L
    have hker0 : ∀ x : Fin 4, x ≠ 0 →
        H (L (coordField4 0 z)) (coordField4 x z) (coordField4 c z) (coordField4 d z) = 0 := by
      intro x hx
      rw [tangent_eq_sum_coordField4 z (L (coordField4 0 z))]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk0 : k = 0
      · subst hk0
        rw [coordOneForm4_zero_curvatureEndo04_ppWave h hh_smooth hh_indep_r z D hD1, zero_mul]
      · rw [hH_zero k x c d (Or.inl ⟨hk0, hx⟩), mul_zero]
    have hL_ne : ∀ x : Fin 4, x ≠ 0 → ∃ α : ℝ, L (coordField4 x z) = α • coordField4 1 z :=
      fun x hx ↦ ⟨_, curvatureEndo04_ppWave_coordField4_ne_zero h hh_smooth hh_indep_r z D
        hD_lm u v hx⟩
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha; subst hb
      rw [hH_anti1 (L (coordField4 0 z)) (coordField4 0 z)]; ring
    · subst ha
      obtain ⟨α, hα⟩ := hL_ne b hb
      rw [hker0 b hb, hα]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
        hH_one 0 1 c d (Or.inr (Or.inl rfl)), mul_zero, add_zero]
    · subst hb
      obtain ⟨α, hα⟩ := hL_ne a ha
      rw [hα]
      have h1 := hH_one 1 0 c d (Or.inl rfl)
      have h2 := hker0 a ha
      rw [hH_anti1 (L (coordField4 0 z)) (coordField4 a z)] at h2
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, h1, mul_zero, zero_add]
      linarith
    · obtain ⟨α, hα⟩ := hL_ne a ha
      obtain ⟨β, hβ⟩ := hL_ne b hb
      rw [hα, hβ]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
        hH_one 1 b c d (Or.inl rfl), hH_one a 1 c d (Or.inr (Or.inl rfl)), mul_zero, add_zero]
  apply tensor06_eq_of_coordField4
  intro x₁ x₂ x₃ x₄ u v
  simp only [deszcz04_apply, LinearMap.zero_apply]
  have hp12 := hpair u v x₁ x₂ x₃ x₄
  have hp34 := hpair u v x₃ x₄ x₁ x₂
  dsimp only at hp12 hp34
  rw [hH_swap (curvatureEndo04 _ z D _ _ (coordField4 x₃ z)) _ _ _,
    hH_swap (coordField4 x₃ z) (curvatureEndo04 _ z D _ _ (coordField4 x₄ z)) _ _] at hp34
  linarith

private theorem deszcz04_ppWave_right_riemann_eq_zero_of (z : halfSpace4)
    (D : Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z))
    (hD_lm : ∀ u v q m : Fin 4, q ≠ 0 → m ≠ 0 →
      D (coordField4 u z) (coordField4 v z) (coordField4 q z) (coordField4 m z) = 0)
    (hD_one : ∀ u v q : Fin 4,
      D (coordField4 u z) (coordField4 v z) (coordField4 q z) (coordField4 1 z) = 0 ∧
      D (coordField4 u z) (coordField4 v z) (coordField4 1 z) (coordField4 q z) = 0) :
    deszcz04 (ppWaveMetric h hh_smooth hh_indep_r) z D
      (riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r) z) = 0 :=
  deszcz04_ppWave_eq_zero_of h hh_smooth hh_indep_r z D _ hD_lm hD_one
    (fun a b c d ↦ riemannTensor04_antisymm_first _ z a b c d)
    (fun a b c d ↦ riemannTensor04_swap_pairs _ z a b c d)
    (fun i j l m h0 ↦ by
      rw [riemannTensor04_ppWaveMetric_eq]; exact ppWaveRiemannEntry_zero_of h z.1 h0)
    (fun i j l m h1 ↦ by
      rw [riemannTensor04_ppWaveMetric_eq]; exact ppWaveRiemannEntry_zero_of_one h z.1 h1)

private theorem deszcz04_ppWave_right_conformal_eq_zero_of (z : halfSpace4)
    (D : Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z))
    (hD_lm : ∀ u v q m : Fin 4, q ≠ 0 → m ≠ 0 →
      D (coordField4 u z) (coordField4 v z) (coordField4 q z) (coordField4 m z) = 0)
    (hD_one : ∀ u v q : Fin 4,
      D (coordField4 u z) (coordField4 v z) (coordField4 q z) (coordField4 1 z) = 0 ∧
      D (coordField4 u z) (coordField4 v z) (coordField4 1 z) (coordField4 q z) = 0) :
    deszcz04 (ppWaveMetric h hh_smooth hh_indep_r) z D
      (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) z) = 0 :=
  deszcz04_ppWave_eq_zero_of h hh_smooth hh_indep_r z D _ hD_lm hD_one
    (fun a b c d ↦ conformalCurvature04_antisymm_first _ z a b c d)
    (fun a b c d ↦ conformalCurvature04_swap_pairs _ z a b c d)
    (fun i j l m h0 ↦ by
      rw [conformalCurvature04_ppWaveMetric_eq]; exact ppWaveWeylEntry_zero_of h z.1 h0)
    (fun i j l m h1 ↦ by
      rw [conformalCurvature04_ppWaveMetric_eq]; exact ppWaveWeylEntry_zero_of_one h z.1 h1)

private theorem deszcz04_ppWave_projective_eq_zero_of (z : halfSpace4)
    (D : Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z))
    (hD_skew : ∀ u v a b, D u v a b = -D u v b a)
    (hDR : deszcz04 (ppWaveMetric h hh_smooth hh_indep_r) z D
      (riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r) z) = 0)
    (hDS : deszcz02 (ppWaveMetric h hh_smooth hh_indep_r) z D
      (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z) = 0) :
    deszcz04 (ppWaveMetric h hh_smooth hh_indep_r) z D
      (projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) z) = 0 := by
  let g := ppWaveMetric h hh_smooth hh_indep_r
  have hdim : (Module.finrank ℝ Coord4 : ℝ) = 4 := by exact_mod_cast finrank_coord4
  have hDg : ∀ u v a b, g z (curvatureEndo04 g z D u v a) b +
      g z a (curvatureEndo04 g z D u v b) = 0 := fun u v a b ↦ by
    rw [g.apply_comm z a, apply_curvatureEndo04_apply, apply_curvatureEndo04_apply, hD_skew u v a b]
    ring
  ext x₁ x₂ x₃ x₄ u v
  have hR : deszcz04 g z D (riemannTensor04 g z) x₁ x₂ x₃ x₄ u v = 0 := by rw [hDR]; simp
  have hS1 : deszcz02 g z D (ricciTensor02 g z) x₂ x₃ u v = 0 := by rw [hDS]; simp
  have hS2 : deszcz02 g z D (ricciTensor02 g z) x₁ x₃ u v = 0 := by rw [hDS]; simp
  simp only [deszcz04_apply, deszcz02_apply, LinearMap.zero_apply] at hR hS1 hS2 ⊢
  simp only [projectiveCurvature04_apply, hdim]
  linear_combination hR - (1 / 3 : ℝ) * (g z x₁ x₄ * hS1 - g z x₂ x₄ * hS2 -
    hDg u v x₁ x₄ * ricciTensor02 g z x₂ x₃ + hDg u v x₂ x₄ * ricciTensor02 g z x₁ x₃)

/-- `ppWaveMetric` is semisymmetric (`R · R = 0`, Similarity 3). -/
theorem isSemisymmetricManifold_ppWaveMetric :
    IsSemisymmetricManifold (ppWaveMetric h hh_smooth hh_indep_r) := by
  rw [isSemisymmetricManifold_iff]; intro z
  refine deszcz04_ppWave_right_riemann_eq_zero_of h hh_smooth hh_indep_r z _
    (fun u v q m hq hm ↦ by
      rw [riemannTensor04_ppWaveMetric_eq]
      exact ppWaveRiemannEntry_zero_of h z.1 (Or.inr ⟨hq, hm⟩))
    (fun u v q ↦ by
      rw [riemannTensor04_ppWaveMetric_eq, riemannTensor04_ppWaveMetric_eq]
      exact ⟨ppWaveRiemannEntry_zero_of_one h z.1 (Or.inr (Or.inr (Or.inr rfl))),
        ppWaveRiemannEntry_zero_of_one h z.1 (Or.inr (Or.inr (Or.inl rfl)))⟩)

theorem isSemisymmetric02_ppWave_riemann_ricci :
    IsSemisymmetric02 (ppWaveMetric h hh_smooth hh_indep_r)
      (riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r))
      (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r)) := by
  rw [isSemisymmetric02_iff]; intro z
  exact deszcz02_ppWave_ricci_eq_zero_of h hh_smooth hh_indep_r z _ fun u v q ↦ by
    rw [riemannTensor04_ppWaveMetric_eq]
    exact ppWaveRiemannEntry_zero_of_one h z.1 (Or.inr (Or.inr (Or.inr rfl)))

theorem isSemisymmetric04_ppWave_riemann_conformal :
    IsSemisymmetric04 (ppWaveMetric h hh_smooth hh_indep_r)
      (riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r))
      (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r)) := by
  rw [isSemisymmetric04_iff]; intro z
  exact deszcz04_ppWave_right_conformal_eq_zero_of h hh_smooth hh_indep_r z _
    (fun u v q m hq hm ↦ by
      rw [riemannTensor04_ppWaveMetric_eq]
      exact ppWaveRiemannEntry_zero_of h z.1 (Or.inr ⟨hq, hm⟩))
    (fun u v q ↦ by
      rw [riemannTensor04_ppWaveMetric_eq, riemannTensor04_ppWaveMetric_eq]
      exact ⟨ppWaveRiemannEntry_zero_of_one h z.1 (Or.inr (Or.inr (Or.inr rfl))),
        ppWaveRiemannEntry_zero_of_one h z.1 (Or.inr (Or.inr (Or.inl rfl)))⟩)

theorem isSemisymmetric04_ppWave_riemann_projective :
    IsSemisymmetric04 (ppWaveMetric h hh_smooth hh_indep_r)
      (riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r))
      (projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r)) := by
  rw [isSemisymmetric04_iff]; intro z
  exact deszcz04_ppWave_projective_eq_zero_of h hh_smooth hh_indep_r z _
    (fun u v a b ↦ riemannTensor04_antisymm_last _ z u v a b)
    ((isSemisymmetricManifold_iff _).mp
      (isSemisymmetricManifold_ppWaveMetric h hh_smooth hh_indep_r) z)
    ((isSemisymmetric02_iff _ _ _).mp
      (isSemisymmetric02_ppWave_riemann_ricci h hh_smooth hh_indep_r) z)

theorem isSemisymmetric04_ppWave_conformal_riemann :
    IsSemisymmetric04 (ppWaveMetric h hh_smooth hh_indep_r)
      (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r))
      (riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r)) := by
  rw [isSemisymmetric04_iff]; intro z
  exact deszcz04_ppWave_right_riemann_eq_zero_of h hh_smooth hh_indep_r z _
    (fun u v q m hq hm ↦ by
      rw [conformalCurvature04_ppWaveMetric_eq]
      exact ppWaveWeylEntry_zero_of h z.1 (Or.inr ⟨hq, hm⟩))
    (fun u v q ↦ by
      rw [conformalCurvature04_ppWaveMetric_eq, conformalCurvature04_ppWaveMetric_eq]
      exact ⟨ppWaveWeylEntry_zero_of_one h z.1 (Or.inr (Or.inr (Or.inr rfl))),
        ppWaveWeylEntry_zero_of_one h z.1 (Or.inr (Or.inr (Or.inl rfl)))⟩)

theorem isSemisymmetric02_ppWave_conformal_ricci :
    IsSemisymmetric02 (ppWaveMetric h hh_smooth hh_indep_r)
      (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r))
      (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r)) := by
  rw [isSemisymmetric02_iff]; intro z
  exact deszcz02_ppWave_ricci_eq_zero_of h hh_smooth hh_indep_r z _ fun u v q ↦ by
    rw [conformalCurvature04_ppWaveMetric_eq]
    exact ppWaveWeylEntry_zero_of_one h z.1 (Or.inr (Or.inr (Or.inr rfl)))

/-- `ppWaveMetric` is conformally semisymmetric (`C · C = 0`, Similarity 3). -/
theorem isSemisymmetric04_ppWave_conformal_conformal :
    IsSemisymmetric04 (ppWaveMetric h hh_smooth hh_indep_r)
      (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r))
      (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r)) := by
  rw [isSemisymmetric04_iff]; intro z
  exact deszcz04_ppWave_right_conformal_eq_zero_of h hh_smooth hh_indep_r z _
    (fun u v q m hq hm ↦ by
      rw [conformalCurvature04_ppWaveMetric_eq]
      exact ppWaveWeylEntry_zero_of h z.1 (Or.inr ⟨hq, hm⟩))
    (fun u v q ↦ by
      rw [conformalCurvature04_ppWaveMetric_eq, conformalCurvature04_ppWaveMetric_eq]
      exact ⟨ppWaveWeylEntry_zero_of_one h z.1 (Or.inr (Or.inr (Or.inr rfl))),
        ppWaveWeylEntry_zero_of_one h z.1 (Or.inr (Or.inr (Or.inl rfl)))⟩)

theorem isSemisymmetric04_ppWave_conformal_projective :
    IsSemisymmetric04 (ppWaveMetric h hh_smooth hh_indep_r)
      (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r))
      (projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r)) := by
  rw [isSemisymmetric04_iff]; intro z
  exact deszcz04_ppWave_projective_eq_zero_of h hh_smooth hh_indep_r z _
    (fun u v a b ↦ conformalCurvature04_antisymm_last _ z u v a b)
    ((isSemisymmetric04_iff _ _ _).mp
      (isSemisymmetric04_ppWave_conformal_riemann h hh_smooth hh_indep_r) z)
    ((isSemisymmetric02_iff _ _ _).mp
      (isSemisymmetric02_ppWave_conformal_ricci h hh_smooth hh_indep_r) z)

theorem isSemisymmetric02_ppWave_projective_ricci :
    IsSemisymmetric02 (ppWaveMetric h hh_smooth hh_indep_r)
      (projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r))
      (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r)) := by
  rw [isSemisymmetric02_iff]; intro z
  exact deszcz02_ppWave_ricci_eq_zero_of h hh_smooth hh_indep_r z _ fun u v q ↦ by
    rw [projectiveCurvature04_ppWaveMetric_eq]
    exact ppWaveProjectiveEntry_zero_last_one h z.1 (Or.inr rfl)

private theorem tachibanaQ04_ppWave_ricci_eq_zero_of (z : halfSpace4)
    (H : Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z))
    (hH_anti1 : ∀ a b c d, H a b c d = -H b a c d)
    (hH_anti2 : ∀ a b c d, H a b c d = -H a b d c)
    (hH_zero : ∀ i j l m : Fin 4, ((i ≠ 0 ∧ j ≠ 0) ∨ (l ≠ 0 ∧ m ≠ 0)) →
      H (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) = 0) :
    tachibanaQ04 (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z) H = 0 := by
  let S := ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z
  have hS0 : ∀ a b : Fin 4, ¬(a = 0 ∧ b = 0) →
      S (coordField4 a z) (coordField4 b z) = 0 := fun a b hab ↦ by
    dsimp only [S]; rw [ricciTensor02_ppWaveMetric_eq]; simp [ppWaveRicciEntry_def, hab]
  have hmain : ∀ v₀ : Fin 4, v₀ ≠ 0 → ∀ i₁ i₂ i₃ i₄ : Fin 4,
      tachibanaQ04 S H (coordField4 i₁ z) (coordField4 i₂ z) (coordField4 i₃ z) (coordField4 i₄ z)
        (coordField4 0 z) (coordField4 v₀ z) = 0 := by
    intro v₀ hv₀ i₁ i₂ i₃ i₄
    simp only [tachibanaQ04_apply]
    have hS : ∀ k : Fin 4, S (coordField4 v₀ z) (coordField4 k z) = 0 := fun k ↦
      hS0 v₀ k fun ⟨h0, _⟩ ↦ hv₀ h0
    rw [hS i₁, hS i₂, hS i₃, hS i₄]
    have h12 : S (coordField4 0 z) (coordField4 i₁ z) *
          H (coordField4 v₀ z) (coordField4 i₂ z) (coordField4 i₃ z) (coordField4 i₄ z) +
        S (coordField4 0 z) (coordField4 i₂ z) *
          H (coordField4 i₁ z) (coordField4 v₀ z) (coordField4 i₃ z) (coordField4 i₄ z) = 0 := by
      by_cases h1 : i₁ = 0 <;> by_cases h2 : i₂ = 0
      · subst h1; subst h2; rw [hH_anti1 (coordField4 v₀ z) (coordField4 0 z)]; ring
      · subst h1; rw [hH_zero v₀ i₂ i₃ i₄ (Or.inl ⟨hv₀, h2⟩), hS0 0 i₂ (fun ⟨_, h'⟩ ↦ h2 h')]; ring
      · subst h2; rw [hH_zero i₁ v₀ i₃ i₄ (Or.inl ⟨h1, hv₀⟩), hS0 0 i₁ (fun ⟨_, h'⟩ ↦ h1 h')]; ring
      · rw [hS0 0 i₁ (fun ⟨_, h'⟩ ↦ h1 h'), hS0 0 i₂ (fun ⟨_, h'⟩ ↦ h2 h')]; ring
    have h34 : S (coordField4 0 z) (coordField4 i₃ z) *
          H (coordField4 i₁ z) (coordField4 i₂ z) (coordField4 v₀ z) (coordField4 i₄ z) +
        S (coordField4 0 z) (coordField4 i₄ z) *
          H (coordField4 i₁ z) (coordField4 i₂ z) (coordField4 i₃ z) (coordField4 v₀ z) = 0 := by
      by_cases h3 : i₃ = 0 <;> by_cases h4 : i₄ = 0
      · subst h3; subst h4; rw [hH_anti2 (coordField4 i₁ z) (coordField4 i₂ z) (coordField4 v₀ z)
          (coordField4 0 z)]; ring
      · subst h3; rw [hH_zero i₁ i₂ v₀ i₄ (Or.inr ⟨hv₀, h4⟩), hS0 0 i₄ (fun ⟨_, h'⟩ ↦ h4 h')]; ring
      · subst h4; rw [hH_zero i₁ i₂ i₃ v₀ (Or.inr ⟨h3, hv₀⟩), hS0 0 i₃ (fun ⟨_, h'⟩ ↦ h3 h')]; ring
      · rw [hS0 0 i₃ (fun ⟨_, h'⟩ ↦ h3 h'), hS0 0 i₄ (fun ⟨_, h'⟩ ↦ h4 h')]; ring
    linarith
  apply tensor06_eq_of_coordField4
  intro i₁ i₂ i₃ i₄ u v
  simp only [LinearMap.zero_apply]
  by_cases hu : u = 0 <;> by_cases hv : v = 0
  · subst hu; subst hv; simp only [tachibanaQ04_apply]; ring
  · subst hu; exact hmain v hv i₁ i₂ i₃ i₄
  · subst hv
    have hsym : tachibanaQ04 S H (coordField4 i₁ z) (coordField4 i₂ z) (coordField4 i₃ z)
        (coordField4 i₄ z) (coordField4 u z) (coordField4 0 z) =
        -tachibanaQ04 S H (coordField4 i₁ z) (coordField4 i₂ z) (coordField4 i₃ z)
          (coordField4 i₄ z) (coordField4 0 z) (coordField4 u z) := by
      simp only [tachibanaQ04_apply]; ring
    rw [hsym, hmain u hu i₁ i₂ i₃ i₄, neg_zero]
  · simp only [tachibanaQ04_apply, ricciTensor02_ppWaveMetric_eq,
      ppWaveRicciEntry_def, hu, hv, false_and, ↓reduceIte, zero_mul, sub_zero, add_zero]

/-- `Q(S, R) = 0` identically on `ppWaveMetric` (Similarity 4). -/
theorem tachibanaQ04_ricci_riemann_ppWaveMetric_eq_zero (z : halfSpace4) :
    tachibanaQ04 (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z)
      (riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r) z) = 0 :=
  tachibanaQ04_ppWave_ricci_eq_zero_of h hh_smooth hh_indep_r z _
    (fun a b c d ↦ riemannTensor04_antisymm_first _ z a b c d)
    (fun a b c d ↦ riemannTensor04_antisymm_last _ z a b c d)
    (fun i j l m h0 ↦ by
      rw [riemannTensor04_ppWaveMetric_eq]; exact ppWaveRiemannEntry_zero_of h z.1 h0)

/-- `Q(S, C) = 0` identically on `ppWaveMetric` (Similarity 4). -/
theorem tachibanaQ04_ricci_conformal_ppWaveMetric_eq_zero (z : halfSpace4) :
    tachibanaQ04 (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z)
      (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) z) = 0 :=
  tachibanaQ04_ppWave_ricci_eq_zero_of h hh_smooth hh_indep_r z _
    (fun a b c d ↦ conformalCurvature04_antisymm_first _ z a b c d)
    (fun a b c d ↦ conformalCurvature04_antisymm_last _ z a b c d)
    (fun i j l m h0 ↦ by
      rw [conformalCurvature04_ppWaveMetric_eq]; exact ppWaveWeylEntry_zero_of h z.1 h0)

/-- `P · R = 0` on `ppWaveMetric` (Similarity 9). -/
theorem isSemisymmetric04_ppWave_projective_riemann :
    IsSemisymmetric04 (ppWaveMetric h hh_smooth hh_indep_r)
      (projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r))
      (riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r)) := by
  rw [isSemisymmetric04_iff]; intro z
  exact deszcz04_ppWave_right_riemann_eq_zero_of h hh_smooth hh_indep_r z _
    (fun u v q m hq hm ↦ by
      rw [projectiveCurvature04_ppWaveMetric_eq]
      exact ppWaveProjectiveEntry_zero_of h z.1 (Or.inr ⟨hq, hm⟩))
    (fun u v q ↦ by
      rw [projectiveCurvature04_ppWaveMetric_eq, projectiveCurvature04_ppWaveMetric_eq]
      exact ⟨ppWaveProjectiveEntry_zero_last_one h z.1 (Or.inr rfl),
        ppWaveProjectiveEntry_zero_last_one h z.1 (Or.inl rfl)⟩)

/-- `P · C = 0` on `ppWaveMetric`. -/
theorem isSemisymmetric04_ppWave_projective_conformal :
    IsSemisymmetric04 (ppWaveMetric h hh_smooth hh_indep_r)
      (projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r))
      (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r)) := by
  rw [isSemisymmetric04_iff]; intro z
  exact deszcz04_ppWave_right_conformal_eq_zero_of h hh_smooth hh_indep_r z _
    (fun u v q m hq hm ↦ by
      rw [projectiveCurvature04_ppWaveMetric_eq]
      exact ppWaveProjectiveEntry_zero_of h z.1 (Or.inr ⟨hq, hm⟩))
    (fun u v q ↦ by
      rw [projectiveCurvature04_ppWaveMetric_eq, projectiveCurvature04_ppWaveMetric_eq]
      exact ⟨ppWaveProjectiveEntry_zero_last_one h z.1 (Or.inr rfl),
        ppWaveProjectiveEntry_zero_last_one h z.1 (Or.inl rfl)⟩)

/-- `P · 𝒮 = 0` on `ppWaveMetric`. -/
theorem deszcz11_ppWave_projective_ricciEndo_eq_zero (z : halfSpace4) :
    deszcz11 (ppWaveMetric h hh_smooth hh_indep_r) z
      (projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) z)
      (ricciEndo (ppWaveMetric h hh_smooth hh_indep_r) z) = 0 := by
  have hbasis : ∀ x : Fin 4, metricEndo (ppWaveMetric h hh_smooth hh_indep_r) z
      (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z) (coordField4 x z) =
      (if x = 0 then ppWaveRicciEntry h z.1 0 0 else 0) • coordField4 1 z := fun x ↦ by
    rw [ppWaveMetric_def, metricEndo_gprm_coordField4]
    simp_rw [← ppWaveMetric_def, ricciTensor02_ppWaveMetric_eq,
      gprmInv_ppWave_eq h hh_smooth hh_indep_r z.2]
    fin_cases x <;> simp [Fin.sum_univ_four, ppWaveInvEntry_def, ppWaveRicciEntry_def]
  have hS_endo : ∀ v : TangentSpace 𝓘(ℝ, Coord4) z,
      ricciEndo (ppWaveMetric h hh_smooth hh_indep_r) z v =
        (ppWaveRicciEntry h z.1 0 0 * coordOneForm4 0 z v) • coordField4 1 z := by
    intro v
    rw [← metricEndo_ricciTensor02]
    conv_lhs => rw [tangent_eq_sum_coordField4 z v, map_sum]
    simp only [map_smul, hbasis]
    simp only [Fin.sum_univ_four, Fin.reduceEq, ↓reduceIte, mul_zero, zero_smul, add_zero,
      smul_smul]
    rw [mul_comm]
  have hP1 : ∀ u v : TangentSpace 𝓘(ℝ, Coord4) z,
      curvatureEndo04 (ppWaveMetric h hh_smooth hh_indep_r) z
          (projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) z) u v
          (coordField4 1 z) = 0 := by
    intro u v
    rw [tangent_eq_sum_coordField4 z u, tangent_eq_sum_coordField4 z v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_eq_zero fun _ _ ↦ smul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun _ _ ↦
      smul_eq_zero.mpr (Or.inr ?_)))
    rw [curvatureEndo04_ppWave_coordField4_ne_zero h hh_smooth hh_indep_r z _
      (fun u' v' q m hq hm ↦ by
        rw [projectiveCurvature04_ppWaveMetric_eq]
        exact ppWaveProjectiveEntry_zero_of h z.1 (Or.inr ⟨hq, hm⟩)) _ _ (by decide),
      projectiveCurvature04_ppWaveMetric_eq,
      ppWaveProjectiveEntry_zero_last_one h z.1 (Or.inl rfl), zero_smul]
  funext x₁ u v
  rw [deszcz11_apply, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, hS_endo x₁, map_smul, hP1 u v,
    smul_zero, zero_sub, neg_eq_zero, hS_endo _,
    coordOneForm4_zero_curvatureEndo04_ppWave h hh_smooth hh_indep_r z _ (fun a b q ↦ by
      rw [projectiveCurvature04_ppWaveMetric_eq]
      exact ppWaveProjectiveEntry_zero_last_one h z.1 (Or.inr rfl)), mul_zero, zero_smul]

private theorem deszcz13_ppWave_riemann_eq_zero_of_semisymm
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Coord4)) (M := halfSpace4)) (z : halfSpace4)
    (hRR : deszcz04 g z (riemannTensor04 g z) (riemannTensor04 g z) = 0) :
    deszcz13 g z (riemannTensor04 g z) (riemannOp g z) = 0 := by
  funext x₁ x₂ x₃ u v
  refine (g.nondegenerate z).1 _ fun x₄ ↦ ?_
  change g z (deszcz13 g z (riemannTensor04 g z) (riemannOp g z) x₁ x₂ x₃ u v) x₄ = 0
  rw [deszcz13_apply, map_sub, map_sub, map_sub, sub_apply, sub_apply, sub_apply,
    apply_curvatureEndo04_apply, ← riemannTensor04_apply, ← riemannTensor04_apply,
    ← riemannTensor04_apply]
  have h4 : riemannTensor04 g z u v (riemannOp g z x₁ x₂ x₃) x₄ =
      -riemannTensor04 g z x₁ x₂ x₃ (curvatureEndo04 g z (riemannTensor04 g z) u v x₄) := by
    rw [riemannTensor04_antisymm_last, curvatureEndo04_riemannTensor04,
      riemannTensor04_apply, riemannTensor04_apply, g.apply_comm]
  have he : deszcz04 g z (riemannTensor04 g z) (riemannTensor04 g z) x₁ x₂ x₃ x₄ u v = 0 := by
    rw [hRR, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply,
      LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply]
  simp only [deszcz04_apply] at he
  linarith

/-- Similarity 9 (`main.tex` line 576): on `ppWaveMetric`, `P · ℛ ≠ 0` at `z` if and only if
`S z ≠ 0`. -/
theorem deszcz13_ppWave_projective_riemannOp_ne_zero_iff (z : halfSpace4) :
    deszcz13 (ppWaveMetric h hh_smooth hh_indep_r) z
        (projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) z)
        (riemannOp (ppWaveMetric h hh_smooth hh_indep_r) z) ≠ 0 ↔
      ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z ≠ 0 := by
  let g := ppWaveMetric h hh_smooth hh_indep_r
  have hzero_of_S : ricciTensor02 g z = 0 →
      deszcz13 g z (projectiveCurvature04 g z) (riemannOp g z) = 0 := by
    intro hSz
    have hPR : projectiveCurvature04 g z = riemannTensor04 g z := by
      ext a b c d; simp [projectiveCurvature04_apply, hSz]
    have hRR := (isSemisymmetricManifold_iff _).mp
      (isSemisymmetricManifold_ppWaveMetric h hh_smooth hh_indep_r) z
    rw [hPR]
    exact deszcz13_ppWave_riemann_eq_zero_of_semisymm g z hRR
  have hcomp : ∀ k : Fin 4, k = 2 ∨ k = 3 →
      g z (deszcz13 g z (projectiveCurvature04 g z) (riemannOp g z)
          (coordField4 0 z) (coordField4 k z) (coordField4 0 z)
          (coordField4 0 z) (coordField4 k z)) (coordField4 0 z) =
        -(pd [k, k] h z.1 * (pd [2, 2] h z.1 + pd [3, 3] h z.1) / 12) := by
    intro k hk
    have hk0 : k ≠ 0 := by rcases hk with rfl | rfl <;> decide
    rw [deszcz13_apply, map_sub, map_sub, map_sub, sub_apply, sub_apply, sub_apply,
      apply_curvatureEndo04_apply, ← riemannTensor04_apply, ← riemannTensor04_apply,
      ← riemannTensor04_apply]
    have hR0k0 : riemannOp g z (coordField4 0 z) (coordField4 k z) (coordField4 0 z) =
        ∑ m : Fin 4, (∑ s : Fin 4, ppWaveInvEntry h z.1 m s *
          ppWaveRiemannEntry h z.1 0 k 0 s) • coordField4 m z := by
      rw [← curvatureEndo04_riemannTensor04]
      dsimp only [g]
      rw [ppWaveMetric_def, curvatureEndo04_gprm_coordField4]
      simp_rw [← ppWaveMetric_def, riemannTensor04_ppWaveMetric_eq,
        gprmInv_ppWave_eq h hh_smooth hh_indep_r z.2]
    have hPk0 : curvatureEndo04 g z (projectiveCurvature04 g z) (coordField4 0 z)
        (coordField4 k z) (coordField4 0 z) =
        ∑ m : Fin 4, (∑ s : Fin 4, ppWaveInvEntry h z.1 m s *
          ppWaveProjectiveEntry h z.1 0 k 0 s) • coordField4 m z := by
      dsimp only [g]
      rw [ppWaveMetric_def, curvatureEndo04_gprm_coordField4]
      simp_rw [← ppWaveMetric_def, projectiveCurvature04_ppWaveMetric_eq,
        gprmInv_ppWave_eq h hh_smooth hh_indep_r z.2]
    have hPkk : curvatureEndo04 g z (projectiveCurvature04 g z) (coordField4 0 z)
        (coordField4 k z) (coordField4 k z) =
        ppWaveProjectiveEntry h z.1 0 k k 0 • coordField4 1 z := by
      dsimp only [g]
      rw [curvatureEndo04_ppWave_coordField4_ne_zero h hh_smooth hh_indep_r z _
        (fun u' v' q m hq hm ↦ by
          rw [projectiveCurvature04_ppWaveMetric_eq]
          exact ppWaveProjectiveEntry_zero_of h z.1 (Or.inr ⟨hq, hm⟩)) 0 k hk0,
        projectiveCurvature04_ppWaveMetric_eq]
    rw [hR0k0, hPk0, hPkk]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    dsimp only [g]
    simp_rw [projectiveCurvature04_ppWaveMetric_eq, riemannTensor04_ppWaveMetric_eq]
    rcases hk with rfl | rfl <;>
      (simp [Fin.sum_univ_four, ppWaveInvEntry_def, ppWaveRiemannEntry_def,
        ppWaveRiemannBasic_def, ppWaveProjectiveEntry_def, ppWaveProjectiveBasic_def]; ring)
  refine ⟨fun hne hSz ↦ hne (hzero_of_S hSz), fun hSz hzero ↦ hSz ?_⟩
  have h2 := hcomp 2 (Or.inl rfl)
  have h3 := hcomp 3 (Or.inr rfl)
  rw [hzero] at h2 h3
  change (g z 0) (coordField4 0 z) = _ at h2 h3
  simp only [map_zero, zero_apply] at h2 h3
  have hsq : (pd [2, 2] h z.1 + pd [3, 3] h z.1) ^ 2 = 0 := by linarith
  exact (ricciTensor02_ppWaveMetric_eq_zero_iff h hh_smooth hh_indep_r z).mpr
    (sq_eq_zero_iff.mp hsq)

end PpWaveCurvature

end Papers.arxiv_1703_10734
