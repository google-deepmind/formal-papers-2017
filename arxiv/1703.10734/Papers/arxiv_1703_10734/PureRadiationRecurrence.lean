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

public import Papers.arxiv_1703_10734.PureRadiationCurvature

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 2): Tachibana, Ricci-Simple, `P · P`, and Form Recurrencies (Theorem 3.1(v)–(ix))

Formalizes parts (v) through (ix) of Theorem 3.1 (`\label{mainthm}`, `main.tex` lines 317–330)
for the pure radiation metric `\eqref{prm}` (`prmMetric`), including Tachibana `Q(S, R) = 0`,
`Q(S, C) = 0`, `P · R = P · C = P · 𝒮 = 0`, `P · ℛ ≠ 0 ↔ S ≠ 0`, Ricci simplicity
(`S = β (du ⊗ du)`, `S² = 0`, `∇ du ≠ 0`), `P · P = -(1 / 3) Q(S, P)`, non-recurrency of `R`,
`S`, and `C`, Ricci 1-form recurrency, and conformal curvature 2-form recurrency.

## Main declarations

* **Theorem 3.1(v)–(vii)**:
  `Papers.«arxiv-1703.10734».kulkarniNomizu_ricci_prmMetric_eq_zero`,
  `Papers.«arxiv-1703.10734».riemannTensor04_prmMetric_ne_smul_kn_ricci`,
  `Papers.«arxiv-1703.10734».conformalCurvature04_prmMetric_ne_smul_kn_ricci`,
  `Papers.«arxiv-1703.10734».tachibanaQ04_ricci_riemann_prmMetric_eq_zero`,
  `Papers.«arxiv-1703.10734».tachibanaQ04_ricci_conformal_prmMetric_eq_zero`,
  `Papers.«arxiv-1703.10734».isSemisymmetric04_prm_projective_riemann`,
  `Papers.«arxiv-1703.10734».isSemisymmetric04_prm_projective_conformal`,
  `Papers.«arxiv-1703.10734».deszcz11_prm_projective_ricciEndo_eq_zero`,
  `Papers.«arxiv-1703.10734».deszcz13_prm_projective_riemannOp_ne_zero_iff`,
  `Papers.«arxiv-1703.10734».ricciTensor02_prmMetric_eq_smul_du`,
  `Papers.«arxiv-1703.10734».ricciTensor02_prmMetric_eq_zero_iff`,
  `Papers.«arxiv-1703.10734».oneForm_coord_expand`,
  `Papers.«arxiv-1703.10734».bilin_coord_expand`,
  `Papers.«arxiv-1703.10734».tensor04_coord_expand`,
  `Papers.«arxiv-1703.10734».isRicciSimple_prmMetric`,
  `Papers.«arxiv-1703.10734».isEinstein_prmMetric_iff`,
  `Papers.«arxiv-1703.10734».not_isEinstein_prmMetric`,
  `Papers.«arxiv-1703.10734».tensorLevel_two_ricci_prmMetric_eq_zero`,
  `Papers.«arxiv-1703.10734».isNullOneForm_prm_du`,
  `Papers.«arxiv-1703.10734».covDeriv01_prm_du_ne_zero`,
  `Papers.«arxiv-1703.10734».deszcz04_prm_projective_projective_eq`,
  `Papers.«arxiv-1703.10734».deszcz04_prm_projective_projective_ne_zero_iff`
* **Theorem 3.1(viii)–(ix)**:
  `Papers.«arxiv-1703.10734».not_isRicciRecurrent_prmMetric`,
  `Papers.«arxiv-1703.10734».not_isRecurrentManifold_prmMetric`,
  `Papers.«arxiv-1703.10734».prmRicciOneForm`,
  `Papers.«arxiv-1703.10734».areOneFormsRecurrentWith_prmMetric_ricci`,
  `Papers.«arxiv-1703.10734».areOneFormsRecurrent_prmMetric_ricci`,
  `Papers.«arxiv-1703.10734».not_isDRecurrent_prmMetric_conformal`,
  `Papers.«arxiv-1703.10734».prmConformalTwoForm`,
  `Papers.«arxiv-1703.10734».areCurvatureTwoFormsRecurrentWith_prmMetric_conformal`,
  `Papers.«arxiv-1703.10734».areCurvatureTwoFormsRecurrent_prmMetric_conformal`

## Source correspondence

`main.tex` (`arXiv:1703.10734v1`), Section 3 (`\label{com}`,
lines 317–330). All declarations hold under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti.Manifold
open TopologicalSpace (Opens)
open TopologicalSpace.Opens
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1703_10734

section PrmCurvaturePart2

variable (w : Coord4 → ℝ) (hw_smooth : ContDiffOn ℝ ∞ w halfSpace4)
  (hw_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂)
  (p : ℝ) (hp : p ≠ 0)

/-! ### 1. Theorem 3.1(v)–(vii): Tachibana `Q(S, ·)`, Ricci Simplicity, `P · ℛ ≠ 0`, and `P · P` -/

/-- Theorem 3.1(v) & (vi): `S ∧ S = 0` identically on `prmMetric`. -/
theorem kulkarniNomizu_ricci_prmMetric_eq_zero (z : halfSpace4) :
    LinearMap.BilinForm.kulkarniNomizu
      (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z)
      (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z) = 0 := by
  apply tensor04_eq_of_coordField4; intro i j l m
  simp only [LinearMap.BilinForm.kulkarniNomizu_apply, ricciTensor02_prmMetric_eq,
    LinearMap.zero_apply]
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;> simp [prmRicciEntry_def]

theorem riemannTensor04_prmMetric_ne_smul_kn_ricci (z : halfSpace4)
    (hR : riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z ≠ 0) (α : ℝ) :
    riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z ≠
      α • LinearMap.BilinForm.kulkarniNomizu
        (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z)
        (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z) := by
  rw [kulkarniNomizu_ricci_prmMetric_eq_zero, smul_zero]; exact hR

theorem conformalCurvature04_prmMetric_ne_smul_kn_ricci (z : halfSpace4)
    (hC : conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z ≠ 0) (α : ℝ) :
    conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z ≠
      α • LinearMap.BilinForm.kulkarniNomizu
        (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z)
        (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z) := by
  rw [kulkarniNomizu_ricci_prmMetric_eq_zero, smul_zero]; exact hC

private theorem tachibanaQ04_prm_ricci_eq_zero_of (z : halfSpace4)
    (H : Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z))
    (hH_anti1 : ∀ a b c d, H a b c d = -H b a c d)
    (hH_anti2 : ∀ a b c d, H a b c d = -H a b d c)
    (hH_zero : ∀ i j l m : Fin 4, ((i ≠ 0 ∧ j ≠ 0) ∨ (l ≠ 0 ∧ m ≠ 0)) →
      H (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) = 0) :
    tachibanaQ04 (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z) H = 0 := by
  let S := ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z
  have hS0 : ∀ a b : Fin 4, ¬(a = 0 ∧ b = 0) →
      S (coordField4 a z) (coordField4 b z) = 0 := fun a b h ↦ by
    dsimp only [S]; rw [ricciTensor02_prmMetric_eq]; simp [prmRicciEntry_def, h]
  have hmain : ∀ v₀ : Fin 4, v₀ ≠ 0 → ∀ i₁ i₂ i₃ i₄ : Fin 4,
      tachibanaQ04 S H (coordField4 i₁ z) (coordField4 i₂ z) (coordField4 i₃ z) (coordField4 i₄ z)
        (coordField4 0 z) (coordField4 v₀ z) = 0 := by
    intro v₀ hv₀ i₁ i₂ i₃ i₄
    simp only [tachibanaQ04_apply]
    have hS : ∀ k : Fin 4, S (coordField4 v₀ z) (coordField4 k z) = 0 := fun k ↦
      hS0 v₀ k fun ⟨h, _⟩ ↦ hv₀ h
    rw [hS i₁, hS i₂, hS i₃, hS i₄]
    have h12 : S (coordField4 0 z) (coordField4 i₁ z) *
          H (coordField4 v₀ z) (coordField4 i₂ z) (coordField4 i₃ z) (coordField4 i₄ z) +
        S (coordField4 0 z) (coordField4 i₂ z) *
          H (coordField4 i₁ z) (coordField4 v₀ z) (coordField4 i₃ z) (coordField4 i₄ z) = 0 := by
      by_cases h1 : i₁ = 0 <;> by_cases h2 : i₂ = 0
      · subst h1; subst h2; rw [hH_anti1 (coordField4 v₀ z) (coordField4 0 z)]; ring
      · subst h1; rw [hH_zero v₀ i₂ i₃ i₄ (Or.inl ⟨hv₀, h2⟩), hS0 0 i₂ (fun ⟨_, h⟩ ↦ h2 h)]; ring
      · subst h2; rw [hH_zero i₁ v₀ i₃ i₄ (Or.inl ⟨h1, hv₀⟩), hS0 0 i₁ (fun ⟨_, h⟩ ↦ h1 h)]; ring
      · rw [hS0 0 i₁ (fun ⟨_, h⟩ ↦ h1 h), hS0 0 i₂ (fun ⟨_, h⟩ ↦ h2 h)]; ring
    have h34 : S (coordField4 0 z) (coordField4 i₃ z) *
          H (coordField4 i₁ z) (coordField4 i₂ z) (coordField4 v₀ z) (coordField4 i₄ z) +
        S (coordField4 0 z) (coordField4 i₄ z) *
          H (coordField4 i₁ z) (coordField4 i₂ z) (coordField4 i₃ z) (coordField4 v₀ z) = 0 := by
      by_cases h3 : i₃ = 0 <;> by_cases h4 : i₄ = 0
      · subst h3; subst h4; rw [hH_anti2 (coordField4 i₁ z) (coordField4 i₂ z) (coordField4 v₀ z)
          (coordField4 0 z)]; ring
      · subst h3; rw [hH_zero i₁ i₂ v₀ i₄ (Or.inr ⟨hv₀, h4⟩), hS0 0 i₄ (fun ⟨_, h⟩ ↦ h4 h)]; ring
      · subst h4; rw [hH_zero i₁ i₂ i₃ v₀ (Or.inr ⟨h3, hv₀⟩), hS0 0 i₃ (fun ⟨_, h⟩ ↦ h3 h)]; ring
      · rw [hS0 0 i₃ (fun ⟨_, h⟩ ↦ h3 h), hS0 0 i₄ (fun ⟨_, h⟩ ↦ h4 h)]; ring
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
  · simp only [tachibanaQ04_apply, ricciTensor02_prmMetric_eq,
      prmRicciEntry_def, hu, hv, false_and, ↓reduceIte, zero_mul, sub_zero, add_zero]

/-- Theorem 3.1(v) (`main.tex` line 317): `Q(S, R) = 0` for `prmMetric`. -/
theorem tachibanaQ04_ricci_riemann_prmMetric_eq_zero (z : halfSpace4) :
    tachibanaQ04 (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z)
      (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z) = 0 :=
  tachibanaQ04_prm_ricci_eq_zero_of w hw_smooth hw_indep_r p hp z _
    (fun a b c d ↦ riemannTensor04_antisymm_first _ z a b c d)
    (fun a b c d ↦ riemannTensor04_antisymm_last _ z a b c d)
    (fun i j l m h ↦ by rw [riemannTensor04_prmMetric_eq]; exact prmRiemannEntry_zero_of w z.1 h)

/-- Theorem 3.1(v): `Q(S, C) = 0` for `prmMetric`. -/
theorem tachibanaQ04_ricci_conformal_prmMetric_eq_zero (z : halfSpace4) :
    tachibanaQ04 (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z)
      (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z) = 0 :=
  tachibanaQ04_prm_ricci_eq_zero_of w hw_smooth hw_indep_r p hp z _
    (fun a b c d ↦ conformalCurvature04_antisymm_first _ z a b c d)
    (fun a b c d ↦ conformalCurvature04_antisymm_last _ z a b c d)
    (fun i j l m h ↦ by rw [conformalCurvature04_prmMetric_eq]; exact prmWeylEntry_zero_of w z.1 h)

/-- Theorem 3.1(v): `P · R = 0` for `prmMetric`. -/
theorem isSemisymmetric04_prm_projective_riemann :
    IsSemisymmetric04 (prmMetric w hw_smooth hw_indep_r p hp)
      (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp))
      (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) := by
  rw [isSemisymmetric04_iff]; intro z
  exact deszcz04_prm_right_riemann_eq_zero_of w hw_smooth hw_indep_r p hp z _
    (fun u v q m hq hm ↦ by
      rw [projectiveCurvature04_prmMetric_eq]
      exact prmProjectiveEntry_zero_of w p z.1 (Or.inr ⟨hq, hm⟩))
    (fun u v q ↦ by
      rw [projectiveCurvature04_prmMetric_eq, projectiveCurvature04_prmMetric_eq]
      exact ⟨prmProjectiveEntry_zero_last_one w p z.1 (Or.inr rfl),
        prmProjectiveEntry_zero_last_one w p z.1 (Or.inl rfl)⟩)

/-- Theorem 3.1(v): `P · C = 0` for `prmMetric`. -/
theorem isSemisymmetric04_prm_projective_conformal :
    IsSemisymmetric04 (prmMetric w hw_smooth hw_indep_r p hp)
      (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp))
      (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) := by
  rw [isSemisymmetric04_iff]; intro z
  exact deszcz04_prm_right_conformal_eq_zero_of w hw_smooth hw_indep_r p hp z _
    (fun u v q m hq hm ↦ by
      rw [projectiveCurvature04_prmMetric_eq]
      exact prmProjectiveEntry_zero_of w p z.1 (Or.inr ⟨hq, hm⟩))
    (fun u v q ↦ by
      rw [projectiveCurvature04_prmMetric_eq, projectiveCurvature04_prmMetric_eq]
      exact ⟨prmProjectiveEntry_zero_last_one w p z.1 (Or.inr rfl),
        prmProjectiveEntry_zero_last_one w p z.1 (Or.inl rfl)⟩)

/-- Theorem 3.1(v): `P · 𝒮 = 0` for `prmMetric`. -/
theorem deszcz11_prm_projective_ricciEndo_eq_zero (z : halfSpace4) :
    deszcz11 (prmMetric w hw_smooth hw_indep_r p hp) z
      (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z)
      (ricciEndo (prmMetric w hw_smooth hw_indep_r p hp) z) = 0 := by
  have hbasis : ∀ x : Fin 4, metricEndo (prmMetric w hw_smooth hw_indep_r p hp) z
      (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z) (coordField4 x z) =
      (if x = 0 then prmRicciEntry w p z.1 0 0 else 0) • coordField4 1 z := fun x ↦ by
    rw [prmMetric_def, metricEndo_gprm_coordField4]
    simp_rw [← prmMetric_def, ricciTensor02_prmMetric_eq,
      gprmInv_prm_eq w hw_smooth hw_indep_r p hp z.2]
    fin_cases x <;> simp [Fin.sum_univ_four, prmInvEntry_def, prmRicciEntry_def]
  have hS_endo : ∀ v : TangentSpace 𝓘(ℝ, Coord4) z,
      ricciEndo (prmMetric w hw_smooth hw_indep_r p hp) z v =
        (prmRicciEntry w p z.1 0 0 * coordOneForm4 0 z v) • coordField4 1 z := by
    intro v
    rw [← metricEndo_ricciTensor02]
    conv_lhs => rw [tangent_eq_sum_coordField4 z v, map_sum]
    simp only [map_smul, hbasis]
    simp only [Fin.sum_univ_four, Fin.reduceEq, ↓reduceIte, mul_zero, zero_smul, add_zero,
      smul_smul]
    rw [mul_comm]
  have hP1 : ∀ u v : TangentSpace 𝓘(ℝ, Coord4) z,
      curvatureEndo04 (prmMetric w hw_smooth hw_indep_r p hp) z
          (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z) u v
          (coordField4 1 z) = 0 := by
    intro u v
    rw [tangent_eq_sum_coordField4 z u, tangent_eq_sum_coordField4 z v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_eq_zero fun _ _ ↦ smul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun _ _ ↦
      smul_eq_zero.mpr (Or.inr ?_)))
    rw [curvatureEndo04_prm_coordField4_ne_zero w hw_smooth hw_indep_r p hp z _
      (fun u' v' q m hq hm ↦ by
        rw [projectiveCurvature04_prmMetric_eq]
        exact prmProjectiveEntry_zero_of w p z.1 (Or.inr ⟨hq, hm⟩)) _ _ (by decide),
      projectiveCurvature04_prmMetric_eq,
      prmProjectiveEntry_zero_last_one w p z.1 (Or.inl rfl), zero_smul]
  funext x₁ u v
  rw [deszcz11_apply, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, hS_endo x₁, map_smul, hP1 u v,
    smul_zero, zero_sub, neg_eq_zero, hS_endo _,
    coordOneForm4_zero_curvatureEndo04_prm w hw_smooth hw_indep_r p hp z _ (fun a b q ↦ by
      rw [projectiveCurvature04_prmMetric_eq]
      exact prmProjectiveEntry_zero_last_one w p z.1 (Or.inr rfl)), mul_zero, zero_smul]

include hp in
/-- Vanishing of the Ricci tensor of `prmMetric` at `z` in terms of `w₃₃ + w₄₄ = 0`. -/
theorem ricciTensor02_prmMetric_eq_zero_iff (z : halfSpace4) :
    ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z = 0 ↔
      pd [2, 2] w z.1 + pd [3, 3] w z.1 = 0 := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  constructor
  · intro hS
    have h00 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hS)
      (coordField4 0 z))) (coordField4 0 z)
    rw [ricciTensor02_prmMetric_eq] at h00
    simp only [prmRicciEntry_def, and_self, ↓reduceIte, LinearMap.zero_apply] at h00
    have hmul : p ^ 2 * z.1 2 * (pd [2, 2] w z.1 + pd [3, 3] w z.1) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (pow_ne_zero 2 hp) hx0)
  · intro h0
    apply bilinForm_eq_of_coordField4; intro i j
    rw [ricciTensor02_prmMetric_eq]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, prmRicciEntry_def, Fin.reduceEq,
        and_self, and_false, false_and, ↓reduceIte, LinearMap.zero_apply]
    rw [h0]; ring

private theorem deszcz13_riemann_eq_zero_of_semisymm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (z : M)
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

private theorem g_deszcz13_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (z : M)
    (D : Tensor04 (TangentSpace I z)) (x₁ x₂ x₃ u v x₄ : TangentSpace I z) :
    g z (deszcz13 g z D (riemannOp g z) x₁ x₂ x₃ u v) x₄ =
      D u v (riemannOp g z x₁ x₂ x₃) x₄ -
        riemannTensor04 g z (curvatureEndo04 g z D u v x₁) x₂ x₃ x₄ -
        riemannTensor04 g z x₁ (curvatureEndo04 g z D u v x₂) x₃ x₄ -
        riemannTensor04 g z x₁ x₂ (curvatureEndo04 g z D u v x₃) x₄ := by
  rw [deszcz13_apply, map_sub, map_sub, map_sub, sub_apply, sub_apply, sub_apply,
    apply_curvatureEndo04_apply, ← riemannTensor04_apply, ← riemannTensor04_apply,
    ← riemannTensor04_apply]

include hp in
/-- Theorem 3.1(v) (`main.tex` line 317): `P · ℛ ≠ 0` at `z` if and only if `S z ≠ 0`. -/
theorem deszcz13_prm_projective_riemannOp_ne_zero_iff (z : halfSpace4) :
    deszcz13 (prmMetric w hw_smooth hw_indep_r p hp) z
        (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z)
        (riemannOp (prmMetric w hw_smooth hw_indep_r p hp) z) ≠ 0 ↔
      ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z ≠ 0 := by
  let g := prmMetric w hw_smooth hw_indep_r p hp
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  have hzero_of_S : ricciTensor02 g z = 0 →
      deszcz13 g z (projectiveCurvature04 g z) (riemannOp g z) = 0 := by
    intro hSz
    have hPR : projectiveCurvature04 g z = riemannTensor04 g z := by
      ext a b c d; simp [projectiveCurvature04_apply, hSz]
    have hRR := (isSemisymmetricManifold_iff _).mp
      (isSemisymmetricManifold_prmMetric w hw_smooth hw_indep_r p hp) z
    rw [hPR]
    exact deszcz13_riemann_eq_zero_of_semisymm g z hRR
  have hcomp : ∀ k : Fin 4, k = 2 ∨ k = 3 →
      g z (deszcz13 g z (projectiveCurvature04 g z) (riemannOp g z)
          (coordField4 0 z) (coordField4 k z) (coordField4 0 z)
          (coordField4 0 z) (coordField4 k z)) (coordField4 0 z) =
        p ^ 2 * z.1 2 ^ 2 * pd [k, k] w z.1 * (pd [2, 2] w z.1 + pd [3, 3] w z.1) / 12 := by
    intro k hk
    have hk0 : k ≠ 0 := by rcases hk with rfl | rfl <;> decide
    rw [g_deszcz13_apply]
    have hR0k0 : riemannOp g z (coordField4 0 z) (coordField4 k z) (coordField4 0 z) =
        ∑ m : Fin 4, (∑ s : Fin 4, prmInvEntry w p z.1 m s *
          prmRiemannEntry w z.1 0 k 0 s) • coordField4 m z := by
      rw [← curvatureEndo04_riemannTensor04]
      dsimp only [g]
      rw [prmMetric_def, curvatureEndo04_gprm_coordField4]
      simp_rw [← prmMetric_def, riemannTensor04_prmMetric_eq,
        gprmInv_prm_eq w hw_smooth hw_indep_r p hp z.2]
    have hPk0 : curvatureEndo04 g z (projectiveCurvature04 g z) (coordField4 0 z)
        (coordField4 k z) (coordField4 0 z) =
        ∑ m : Fin 4, (∑ s : Fin 4, prmInvEntry w p z.1 m s *
          prmProjectiveEntry w p z.1 0 k 0 s) • coordField4 m z := by
      dsimp only [g]
      rw [prmMetric_def, curvatureEndo04_gprm_coordField4]
      simp_rw [← prmMetric_def, projectiveCurvature04_prmMetric_eq,
        gprmInv_prm_eq w hw_smooth hw_indep_r p hp z.2]
    have hPkk : curvatureEndo04 g z (projectiveCurvature04 g z) (coordField4 0 z)
        (coordField4 k z) (coordField4 k z) =
        prmProjectiveEntry w p z.1 0 k k 0 • coordField4 1 z := by
      dsimp only [g]
      rw [curvatureEndo04_prm_coordField4_ne_zero w hw_smooth hw_indep_r p hp z _
        (fun u' v' q m hq hm ↦ by
          rw [projectiveCurvature04_prmMetric_eq]
          exact prmProjectiveEntry_zero_of w p z.1 (Or.inr ⟨hq, hm⟩)) 0 k hk0,
        projectiveCurvature04_prmMetric_eq]
    rw [hR0k0, hPk0, hPkk]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    dsimp only [g]
    simp_rw [projectiveCurvature04_prmMetric_eq, riemannTensor04_prmMetric_eq]
    rcases hk with rfl | rfl <;>
      (simp [Fin.sum_univ_four, prmInvEntry_def, prmRiemannEntry_def, prmRiemannBasic_def,
        prmProjectiveEntry_def, prmProjectiveBasic_def]; field_simp [hx0]; ring)
  refine ⟨fun hne hSz ↦ hne (hzero_of_S hSz), fun hSz hzero ↦ hSz ?_⟩
  have h2 := hcomp 2 (Or.inl rfl)
  have h3 := hcomp 3 (Or.inr rfl)
  rw [hzero] at h2 h3
  change (g z 0) (coordField4 0 z) = _ at h2 h3
  simp only [map_zero, zero_apply] at h2 h3
  have hsq : p ^ 2 * z.1 2 ^ 2 * (pd [2, 2] w z.1 + pd [3, 3] w z.1) ^ 2 = 0 := by linarith
  have hsum0 : pd [2, 2] w z.1 + pd [3, 3] w z.1 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left
      (mul_ne_zero (pow_ne_zero 2 hp) (pow_ne_zero 2 hx0)))
  exact (ricciTensor02_prmMetric_eq_zero_iff w hw_smooth hw_indep_r p hp z).mpr hsum0

/-- Theorem 3.1(vi) (`main.tex` line 319): `S = β (du ⊗ du)` with
`β = -(p² x (w₃₃ + w₄₄)) / 2`. -/
theorem ricciTensor02_prmMetric_eq_smul_du (z : halfSpace4) :
    ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z =
      (-(p ^ 2 * z.1 2 * (pd [2, 2] w z.1 + pd [3, 3] w z.1) / 2)) •
        oneFormTensorProduct (coordOneForm4 0 z) (coordOneForm4 0 z) := by
  apply bilinForm_eq_of_coordField4; intro i j
  rw [ricciTensor02_prmMetric_eq]
  simp only [LinearMap.smul_apply, smul_eq_mul, oneFormTensorProduct_apply, coordOneForm4_basis]
  fin_cases i <;> fin_cases j <;> simp [prmRicciEntry_def]; ring

/-- Theorem 3.1(vi) (`main.tex` line 319): `prmMetric` is Ricci simple. -/
theorem isRicciSimple_prmMetric :
    IsRicciSimple (prmMetric w hw_smooth hw_indep_r p hp) := by
  rw [isRicciSimple_iff]; intro z
  let S₀ : Submodule ℝ (TangentSpace 𝓘(ℝ, Coord4) z →ₗ[ℝ] ℝ) :=
    Submodule.span ℝ {coordOneForm4 0 z}
  have hle : LinearMap.range (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z) ≤ S₀ := by
    rintro _ ⟨u, rfl⟩
    have hline : ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z u =
        (-(p ^ 2 * z.1 2 * (pd [2, 2] w z.1 + pd [3, 3] w z.1) / 2) * coordOneForm4 0 z u) •
          coordOneForm4 0 z := by
      ext v
      rw [ricciTensor02_prmMetric_eq_smul_du w hw_smooth hw_indep_r p hp z]
      simp only [LinearMap.smul_apply, smul_eq_mul, oneFormTensorProduct_apply]; ring
    rw [hline]
    exact Submodule.smul_mem S₀ _ (Submodule.subset_span rfl)
  exact (bilinRank_le_of_range_le hle).trans (finrank_span_singleton (coordOneForm4_ne_zero 0 z)).le

/-- Theorem 3.1(vi): `prmMetric` is Einstein if and only if `S = 0` everywhere. -/
theorem isEinstein_prmMetric_iff :
    IsEinstein (prmMetric w hw_smooth hw_indep_r p hp) ↔
      ∀ z : halfSpace4, ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z = 0 := by
  rw [isEinstein_iff]
  constructor
  · rintro ⟨α, hα⟩ z
    have h01 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe (hα z))
      (coordField4 0 z))) (coordField4 1 z)
    simp only [ricciTensor02_prmMetric_eq, LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply, prmMetric_coordField4, prmRicciEntry_def,
      prmMetricEntry_def, mul_one] at h01
    have hα0 : α z = 0 := by simpa using h01.symm
    rw [hα z, hα0, zero_smul]
  · intro h; exact ⟨0, fun z ↦ by simp [h z]⟩

theorem not_isEinstein_prmMetric
    (h : ∃ z : halfSpace4, ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z ≠ 0) :
    ¬ IsEinstein (prmMetric w hw_smooth hw_indep_r p hp) := by
  rw [isEinstein_prmMetric_iff]; push Not; exact h

/-- Theorem 3.1(vi): `S² = 0` identically on `prmMetric`. -/
theorem tensorLevel_two_ricci_prmMetric_eq_zero (z : halfSpace4) :
    tensorLevel (prmMetric w hw_smooth hw_indep_r p hp) z
      (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z) 2 = 0 := by
  apply bilinForm_eq_of_coordField4; intro i j
  rw [tensorLevel_two_apply]
  have hS : ∀ x : Fin 4, metricEndo (prmMetric w hw_smooth hw_indep_r p hp) z
      (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z) (coordField4 x z) =
      (prmRicciEntry w p z.1 0 0 * (if x = 0 then (1 : ℝ) else 0)) • coordField4 1 z := fun x ↦ by
    rw [prmMetric_def, metricEndo_gprm_coordField4]
    simp_rw [← prmMetric_def, ricciTensor02_prmMetric_eq,
      gprmInv_prm_eq w hw_smooth hw_indep_r p hp z.2]
    fin_cases x <;> simp [Fin.sum_univ_four, prmInvEntry_def, prmRicciEntry_def]
  rw [hS i]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ricciTensor02_prmMetric_eq,
    LinearMap.zero_apply]
  simp [prmRicciEntry_def]

theorem isNullOneForm_prm_du (z : halfSpace4) :
    IsNullOneForm (prmMetric w hw_smooth hw_indep_r p hp) z (coordOneForm4 0 z) := by
  rw [prmMetric_def]
  exact gprm_du_isNullOneForm (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2)) (-2) z

/-- Theorem 3.1(vi) (`main.tex` line 319): the null 1-form `η = du` is never covariantly constant
on `prmMetric` (`(∇_0 du)(e_2) = -1 / x ≠ 0`). -/
theorem covDeriv01_prm_du_ne_zero (z : halfSpace4) :
    covDeriv01 (prmMetric w hw_smooth hw_indep_r p hp) (coordOneForm4 0) z ≠ 0 := by
  intro h
  have h02 := congrFun (congrFun h (coordField4 0 z)) (coordField4 2 z)
  rw [prmMetric_def, covDeriv01_gprm_du] at h02
  simp only [Pi.zero_apply] at h02
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  have hnum : (-1 : ℝ) / z.1 2 = 0 := by field_simp [hx0] at h02 ⊢; linarith
  exact absurd (div_eq_zero_iff.mp hnum) (not_or.mpr ⟨by norm_num, hx0⟩)

private theorem deszcz04_proj_proj_algebra {V : Type*} [AddCommGroup V] [Module ℝ V]
    (gB : LinearMap.BilinForm ℝ V) (R : Tensor04 V) (S : LinearMap.BilinForm ℝ V)
    (P : Tensor04 V) (endoP : V → V → V → V)
    (hg_symm : ∀ a b, gB a b = gB b a)
    (hS_symm : ∀ a b, S a b = S b a)
    (hS_rk1 : ∀ a b c d, S a b * S c d = S a c * S b d)
    (hR_skew : ∀ u v a b, R u v a b = -R u v b a)
    (hP_eq : ∀ a b c d,
      P a b c d = R a b c d - (1 / 3 : ℝ) * (gB a d * S b c - gB b d * S a c))
    (hPg : ∀ u v a b,
      gB (endoP u v a) b + gB a (endoP u v b) =
        -(1 / 3 : ℝ) * (gB u b * S v a - gB v b * S u a + gB u a * S v b - gB v a * S u b))
    (x₁ x₂ x₃ x₄ u v : V)
    (ePR : -R (endoP u v x₁) x₂ x₃ x₄ - R x₁ (endoP u v x₂) x₃ x₄ -
      R x₁ x₂ (endoP u v x₃) x₄ - R x₁ x₂ x₃ (endoP u v x₄) = 0)
    (eQR : S u x₁ * R v x₂ x₃ x₄ + S u x₂ * R x₁ v x₃ x₄ + S u x₃ * R x₁ x₂ v x₄ +
      S u x₄ * R x₁ x₂ x₃ v - S v x₁ * R u x₂ x₃ x₄ - S v x₂ * R x₁ u x₃ x₄ -
      S v x₃ * R x₁ x₂ u x₄ - S v x₄ * R x₁ x₂ x₃ u = 0)
    (ePS1 : -S (endoP u v x₂) x₃ - S x₂ (endoP u v x₃) = 0)
    (ePS2 : -S (endoP u v x₁) x₃ - S x₁ (endoP u v x₃) = 0) :
    -P (endoP u v x₁) x₂ x₃ x₄ - P x₁ (endoP u v x₂) x₃ x₄ -
      P x₁ x₂ (endoP u v x₃) x₄ - P x₁ x₂ x₃ (endoP u v x₄) =
      -(1 / 3 : ℝ) *
        (S u x₁ * P v x₂ x₃ x₄ + S u x₂ * P x₁ v x₃ x₄ + S u x₃ * P x₁ x₂ v x₄ +
          S u x₄ * P x₁ x₂ x₃ v - S v x₁ * P u x₂ x₃ x₄ - S v x₂ * P x₁ u x₃ x₄ -
          S v x₃ * P x₁ x₂ u x₄ - S v x₄ * P x₁ x₂ x₃ u) := by
  have _ := hR_skew
  rw [hP_eq (endoP u v x₁) x₂ x₃ x₄, hP_eq x₁ (endoP u v x₂) x₃ x₄,
    hP_eq x₁ x₂ (endoP u v x₃) x₄, hP_eq x₁ x₂ x₃ (endoP u v x₄),
    hP_eq u x₂ x₃ x₄, hP_eq x₁ u x₃ x₄, hP_eq x₁ x₂ u x₄, hP_eq x₁ x₂ x₃ u,
    hP_eq v x₂ x₃ x₄, hP_eq x₁ v x₃ x₄, hP_eq x₁ x₂ v x₄, hP_eq x₁ x₂ x₃ v]
  have hs_14 : (gB (endoP u v x₁) x₄ + gB x₁ (endoP u v x₄)) * S x₂ x₃ =
      -(1 / 3 : ℝ) * (gB x₄ u * S x₁ v - gB x₄ v * S x₁ u +
        gB x₁ u * S x₄ v - gB x₁ v * S x₄ u) * S x₂ x₃ := by
    rw [hPg, hg_symm u x₄, hg_symm v x₄, hg_symm u x₁, hg_symm v x₁,
      hS_symm v x₁, hS_symm u x₁, hS_symm v x₄, hS_symm u x₄]
  have hs_24 : (gB (endoP u v x₂) x₄ + gB x₂ (endoP u v x₄)) * S x₁ x₃ =
      -(1 / 3 : ℝ) * (gB x₄ u * S x₂ v - gB x₄ v * S x₂ u +
        gB x₂ u * S x₄ v - gB x₂ v * S x₄ u) * S x₁ x₃ := by
    rw [hPg, hg_symm u x₄, hg_symm v x₄, hg_symm u x₂, hg_symm v x₂,
      hS_symm v x₂, hS_symm u x₂, hS_symm v x₄, hS_symm u x₄]
  have h14_sym1 : S x₃ u * S x₂ v - S x₃ v * S x₂ u = 0 := by
    rw [hS_symm x₃ u, hS_symm x₃ v, hS_symm x₂ v, hS_symm x₂ u,
      hS_rk1 u x₃ v x₂, hS_rk1 v x₃ u x₂, hS_symm u v]; ring
  have h14_sym2 : S x₂ u * S x₃ v - S x₂ v * S x₃ u = 0 := by
    rw [hS_symm x₂ u, hS_symm x₂ v, hS_symm x₃ v, hS_symm x₃ u,
      hS_rk1 u x₂ v x₃, hS_rk1 v x₂ u x₃, hS_symm u v]; ring
  have h24_sym1 : S x₃ u * S x₁ v - S x₃ v * S x₁ u = 0 := by
    rw [hS_symm x₃ u, hS_symm x₃ v, hS_symm x₁ v, hS_symm x₁ u,
      hS_rk1 u x₃ v x₁, hS_rk1 v x₃ u x₁, hS_symm u v]; ring
  have h24_sym2 : S x₁ u * S x₃ v - S x₁ v * S x₃ u = 0 := by
    rw [hS_symm x₁ u, hS_symm x₁ v, hS_symm x₃ v, hS_symm x₃ u,
      hS_rk1 u x₁ v x₃, hS_rk1 v x₁ u x₃, hS_symm u v]; ring
  rw [hg_symm u x₄, hg_symm v x₄]
  rw [hS_symm u x₁, hS_symm v x₁, hS_symm u x₂, hS_symm v x₂,
    hS_symm u x₃, hS_symm v x₃, hS_symm u x₄, hS_symm v x₄] at eQR ⊢
  linear_combination ePR + (1 / 3 : ℝ) * eQR + (1 / 3 : ℝ) * hs_14 - (1 / 3 : ℝ) * hs_24 -
    (1 / 3 : ℝ) * gB x₁ x₄ * ePS1 + (1 / 3 : ℝ) * gB x₂ x₄ * ePS2 -
    (1 / 9 : ℝ) * gB x₁ x₄ * h14_sym1 - (1 / 9 : ℝ) * gB x₁ x₄ * h14_sym2 +
    (1 / 9 : ℝ) * gB x₂ x₄ * h24_sym1 + (1 / 9 : ℝ) * gB x₂ x₄ * h24_sym2

/-- Theorem 3.1(vii) (`main.tex` line 321): `P · P = -(1 / 3) Q(S, P)` identically on
`prmMetric`. -/
theorem deszcz04_prm_projective_projective_eq (z : halfSpace4) :
    deszcz04 (prmMetric w hw_smooth hw_indep_r p hp) z
      (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z)
      (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z) =
    -(1 / 3 : ℝ) • tachibanaQ04
      (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z)
      (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z) := by
  let g := prmMetric w hw_smooth hw_indep_r p hp
  have hdim : (Module.finrank ℝ Coord4 : ℝ) = 4 := by exact_mod_cast finrank_coord4
  have hP_eq : ∀ a b c d, projectiveCurvature04 g z a b c d =
      riemannTensor04 g z a b c d -
        (1 / 3 : ℝ) * (g z a d * ricciTensor02 g z b c - g z b d * ricciTensor02 g z a c) :=
    fun a b c d ↦ by simp only [projectiveCurvature04_apply, hdim]; ring
  have hPg : ∀ u v a b,
      g z (curvatureEndo04 g z (projectiveCurvature04 g z) u v a) b +
        g z a (curvatureEndo04 g z (projectiveCurvature04 g z) u v b) =
        -(1 / 3 : ℝ) * (g z u b * ricciTensor02 g z v a - g z v b * ricciTensor02 g z u a +
          g z u a * ricciTensor02 g z v b - g z v a * ricciTensor02 g z u b) := by
    intro u v a b
    rw [g.apply_comm z a, apply_curvatureEndo04_apply, apply_curvatureEndo04_apply,
      hP_eq u v a b, hP_eq u v b a, riemannTensor04_antisymm_last g z u v a b]
    ring
  have hPR := (isSemisymmetric04_iff _ _ _).mp
    (isSemisymmetric04_prm_projective_riemann w hw_smooth hw_indep_r p hp) z
  have hPS := (isSemisymmetric02_iff _ _ _).mp
    (isSemisymmetric02_prm_projective_ricci w hw_smooth hw_indep_r p hp) z
  have hQR := tachibanaQ04_ricci_riemann_prmMetric_eq_zero w hw_smooth hw_indep_r p hp z
  have hS_rk1 : ∀ a b c d,
      ricciTensor02 g z a b * ricciTensor02 g z c d =
        ricciTensor02 g z a c * ricciTensor02 g z b d := fun a b c d ↦ by
    have hS0 : ∀ x y, ricciTensor02 g z x y = prmRicciEntry w p z.1 0 0 *
        (coordOneForm4 0 z x * coordOneForm4 0 z y) := fun x y ↦ by
      dsimp only [g]
      rw [ricciTensor02_prmMetric_eq_smul_du w hw_smooth hw_indep_r p hp z]
      simp only [LinearMap.smul_apply, smul_eq_mul, oneFormTensorProduct_apply, prmRicciEntry_def,
        and_self, ↓reduceIte]
      ring
    rw [hS0 a b, hS0 c d, hS0 a c, hS0 b d]; ring
  ext x₁ x₂ x₃ x₄ u v
  have ePR : deszcz04 g z (projectiveCurvature04 g z) (riemannTensor04 g z)
      x₁ x₂ x₃ x₄ u v = 0 := by rw [hPR]; simp
  have eQR : tachibanaQ04 (ricciTensor02 g z) (riemannTensor04 g z)
      x₁ x₂ x₃ x₄ u v = 0 := by rw [hQR]; simp
  have ePS1 : deszcz02 g z (projectiveCurvature04 g z) (ricciTensor02 g z)
      x₂ x₃ u v = 0 := by rw [hPS]; simp
  have ePS2 : deszcz02 g z (projectiveCurvature04 g z) (ricciTensor02 g z)
      x₁ x₃ u v = 0 := by rw [hPS]; simp
  simp only [deszcz04_apply, deszcz02_apply, tachibanaQ04_apply, LinearMap.smul_apply,
    smul_eq_mul] at ePR eQR ePS1 ePS2 ⊢
  exact deszcz04_proj_proj_algebra (g z).toBilinForm (riemannTensor04 g z) (ricciTensor02 g z)
    (projectiveCurvature04 g z)
    (fun u' v' a ↦ curvatureEndo04 g z (projectiveCurvature04 g z) u' v' a)
    (fun a b ↦ g.apply_comm z a b) (fun a b ↦ (ricciTensor02_isSymm g z).eq a b)
    hS_rk1 (fun u' v' a b ↦ riemannTensor04_antisymm_last g z u' v' a b) hP_eq hPg
    x₁ x₂ x₃ x₄ u v ePR eQR ePS1 ePS2

include hp in
/-- Theorem 3.1(vii) (`main.tex` line 321): `P · P ≠ 0` at `z` if and only if `S z ≠ 0`. -/
theorem deszcz04_prm_projective_projective_ne_zero_iff (z : halfSpace4) :
    deszcz04 (prmMetric w hw_smooth hw_indep_r p hp) z
        (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z)
        (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z) ≠ 0 ↔
      ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z ≠ 0 := by
  let g := prmMetric w hw_smooth hw_indep_r p hp
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  refine ⟨fun hne hS ↦ hne ?_, fun hS hzero ↦ hS ?_⟩
  · rw [deszcz04_prm_projective_projective_eq w hw_smooth hw_indep_r p hp z, hS]
    ext x₁ x₂ x₃ x₄ u v; simp [tachibanaQ04_apply]
  · have he : (-(1 / 3 : ℝ) • tachibanaQ04 (ricciTensor02 g z) (projectiveCurvature04 g z))
        (coordField4 2 z) (coordField4 0 z) (coordField4 0 z) (coordField4 0 z)
        (coordField4 0 z) (coordField4 2 z) = 0 := by
      rw [← deszcz04_prm_projective_projective_eq w hw_smooth hw_indep_r p hp z, hzero]; simp
    simp only [LinearMap.smul_apply, smul_eq_mul, tachibanaQ04_apply] at he
    dsimp only [g] at he
    simp only [ricciTensor02_prmMetric_eq, projectiveCurvature04_prmMetric_eq,
      prmRicciEntry_def, prmProjectiveEntry_def, prmProjectiveBasic_def,
      Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte] at he
    have hsq : p ^ 2 * z.1 2 ^ 2 * (pd [2, 2] w z.1 + pd [3, 3] w z.1) ^ 2 = 0 := by linarith
    have hsum0 : pd [2, 2] w z.1 + pd [3, 3] w z.1 = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left
        (mul_ne_zero (pow_ne_zero 2 hp) (pow_ne_zero 2 hx0)))
    exact (ricciTensor02_prmMetric_eq_zero_iff w hw_smooth hw_indep_r p hp z).mpr hsum0

/-! ### 2. Theorem 3.1(viii)–(ix): Recurrency Negations and Form Recurrencies -/

include hp in
/-- Theorem 3.1(viii) (part 1, `main.tex` line 323): whenever the Ricci tensor is somewhere nonzero,
`prmMetric` is not Ricci recurrent (`∇S = π ⊗ S`). -/
theorem not_isRicciRecurrent_prmMetric
    (h : ∃ z : halfSpace4, ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z ≠ 0) :
    ¬ IsRicciRecurrent (prmMetric w hw_smooth hw_indep_r p hp) := by
  rw [isRicciRecurrent_iff]
  rintro ⟨π₀, hπ⟩
  obtain ⟨z, hz⟩ := h
  have hsum_ne : pd [2, 2] w z.1 + pd [3, 3] w z.1 ≠ 0 := mt
    (ricciTensor02_prmMetric_eq_zero_iff w hw_smooth hw_indep_r p hp z).mpr hz
  have he := hπ z hz (coordField4 0 z) (coordField4 0 z) (coordField4 2 z)
  rw [covDeriv02_prm_ricci_eq, ricciTensor02_prmMetric_eq] at he
  simp only [prmNablaSEntry_def, prmRicciEntry_def, Fin.reduceEq, and_false, ↓reduceIte,
    mul_zero] at he
  have h0' : p ^ 2 * (pd [2, 2] w z.1 + pd [3, 3] w z.1) = 0 := by linarith
  exact hsum_ne ((mul_eq_zero.mp h0').resolve_left (pow_ne_zero 2 hp))

include hp in
/-- Theorem 3.1(viii) (part 2): whenever `R ≠ 0` somewhere, `prmMetric` is not recurrent
(`∇R = π ⊗ R`). -/
theorem not_isRecurrentManifold_prmMetric
    (h : ∃ z : halfSpace4, riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z ≠ 0) :
    ¬ IsRecurrentManifold (prmMetric w hw_smooth hw_indep_r p hp) := by
  rw [isRecurrentManifold_iff]
  rintro ⟨π₀, hπ⟩
  obtain ⟨z, hz⟩ := h
  have hne : pd [2, 2] w z.1 ≠ 0 ∨ pd [2, 3] w z.1 ≠ 0 ∨ pd [3, 3] w z.1 ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hz
    apply tensor04_eq_of_coordField4; intro i j l m
    rw [riemannTensor04_prmMetric_eq]
    fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;>
      simp [prmRiemannEntry_def, prmRiemannBasic_def, h0.1, h0.2.1, h0.2.2]
  rcases hne with h22 | h23 | h33
  · have he : covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
        (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) z (coordField4 0 z)
        (coordField4 0 z) (coordField4 1 z) (coordField4 0 z) (coordField4 2 z) =
        π₀ z (coordField4 0 z) * riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z
          (coordField4 0 z) (coordField4 1 z) (coordField4 0 z) (coordField4 2 z) := by
      rw [hπ z hz (coordField4 0 z)]; rfl
    rw [covDeriv04_prm_riemann_eq, prmNablaREntry_of_ord _ _ _ _ (by decide) (by decide)
        (by decide), prmNablaROrdered_def, riemannTensor04_prmMetric_eq] at he
    simp only [prmRiemannEntry_def, prmRiemannBasic_def, Fin.reduceEq, and_self, and_false,
      false_and, ↓reduceIte] at he
    have h' : p ^ 2 * pd [2, 2] w z.1 = 0 := by linarith
    exact h22 ((mul_eq_zero.mp h').resolve_left (pow_ne_zero 2 hp))
  · have he : covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
        (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) z (coordField4 0 z)
        (coordField4 0 z) (coordField4 1 z) (coordField4 0 z) (coordField4 3 z) =
        π₀ z (coordField4 0 z) * riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z
          (coordField4 0 z) (coordField4 1 z) (coordField4 0 z) (coordField4 3 z) := by
      rw [hπ z hz (coordField4 0 z)]; rfl
    rw [covDeriv04_prm_riemann_eq, prmNablaREntry_of_ord _ _ _ _ (by decide) (by decide)
        (by decide), prmNablaROrdered_def, riemannTensor04_prmMetric_eq] at he
    simp only [prmRiemannEntry_def, prmRiemannBasic_def, Fin.reduceEq, and_self, and_false,
      false_and, ↓reduceIte] at he
    have h' : p ^ 2 * pd [2, 3] w z.1 = 0 := by linarith
    exact h23 ((mul_eq_zero.mp h').resolve_left (pow_ne_zero 2 hp))
  · have he : covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
        (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) z (coordField4 0 z)
        (coordField4 0 z) (coordField4 3 z) (coordField4 2 z) (coordField4 3 z) =
        π₀ z (coordField4 0 z) * riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z
          (coordField4 0 z) (coordField4 3 z) (coordField4 2 z) (coordField4 3 z) := by
      rw [hπ z hz (coordField4 0 z)]; rfl
    rw [covDeriv04_prm_riemann_eq, prmNablaREntry_of_ord _ _ _ _ (by decide) (by decide)
        (by decide), prmNablaROrdered_def, riemannTensor04_prmMetric_eq] at he
    simp only [prmRiemannEntry_def, prmRiemannBasic_def, Fin.reduceEq, and_self, and_false,
      ↓reduceIte] at he
    exact h33 (by linarith)

/-- Associated 1-form `{1, 0, (w₃₃₃ + w₃₄₄)/(w₃₃ + w₄₄), (w₃₃₄ + w₄₄₄)/(w₃₃ + w₄₄)}` for
Ricci 1-form recurrency on `prmMetric` (`main.tex`, line 324). -/
def prmRicciOneForm (z : halfSpace4) : TangentSpace 𝓘(ℝ, Coord4) z →ₗ[ℝ] ℝ :=
  let den := pd [2, 2] w z.1 + pd [3, 3] w z.1
  coordOneForm4 0 z +
    ((pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1) / den) • coordOneForm4 2 z +
    ((pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1) / den) • coordOneForm4 3 z

theorem prmRicciOneForm_def (z : halfSpace4) :
    prmRicciOneForm w z =
      let den := pd [2, 2] w z.1 + pd [3, 3] w z.1
      coordOneForm4 0 z +
        ((pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1) / den) • coordOneForm4 2 z +
        ((pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1) / den) • coordOneForm4 3 z := by rfl

/-- Expand a 1-form `φ` at `z : halfSpace4` in the coordinate basis `coordField4`. -/
theorem oneForm_coord_expand (z : halfSpace4)
    (φ : TangentSpace 𝓘(ℝ, Coord4) z →ₗ[ℝ] ℝ) (x : TangentSpace 𝓘(ℝ, Coord4) z) :
    φ x = ∑ a : Fin 4, coordOneForm4 a z x * φ (coordField4 a z) := by
  conv_lhs => rw [tangent_eq_sum_coordField4 z x]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- Expand a bilinear form `B` at `z : halfSpace4` in the coordinate basis `coordField4`. -/
theorem bilin_coord_expand (z : halfSpace4)
    (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z))
    (x y : TangentSpace 𝓘(ℝ, Coord4) z) :
    B x y = ∑ a : Fin 4, ∑ b : Fin 4,
      (coordOneForm4 a z x * coordOneForm4 b z y) * B (coordField4 a z) (coordField4 b z) := by
  conv_lhs => rw [tangent_eq_sum_coordField4 z x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  conv_lhs => arg 2; rw [tangent_eq_sum_coordField4 z y]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- Expand a `(0, 4)`-tensor `D` at `z : halfSpace4` in the coordinate basis `coordField4`. -/
theorem tensor04_coord_expand (z : halfSpace4) (D : Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z))
    (x₁ x₂ u v : TangentSpace 𝓘(ℝ, Coord4) z) :
    D x₁ x₂ u v = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (coordOneForm4 a z x₁ * coordOneForm4 b z x₂ * coordOneForm4 c z u *
        coordOneForm4 d z v) *
        D (coordField4 a z) (coordField4 b z) (coordField4 c z) (coordField4 d z) := by
  conv_lhs => rw [tangent_eq_sum_coordField4 z x₁]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  conv_lhs => arg 2; rw [tangent_eq_sum_coordField4 z x₂]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  conv_lhs => arg 2; rw [tangent_eq_sum_coordField4 z u]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  conv_lhs => arg 2; rw [tangent_eq_sum_coordField4 z v]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ by ring

include hp in
/-- Theorem 3.1(viii) (part 3, `main.tex` lines 323–324): when `w₃₃ + w₄₄` is nowhere zero, the
Ricci 1-forms `Λ_{(S)l}` of `prmMetric` are recurrent with `prmRicciOneForm`. -/
theorem areOneFormsRecurrentWith_prmMetric_ricci
    (hw_nz : ∀ z : halfSpace4, pd [2, 2] w z.1 + pd [3, 3] w z.1 ≠ 0) :
    AreOneFormsRecurrentWith (prmMetric w hw_smooth hw_indep_r p hp)
      (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) (prmRicciOneForm w) := by
  rw [areOneFormsRecurrentWith_iff]
  intro z x₁ x₂ u
  have hbasis : ∀ a b c : Fin 4,
      covDeriv02 (prmMetric w hw_smooth hw_indep_r p hp)
          (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) z
          (coordField4 a z) (coordField4 b z) (coordField4 c z) -
        covDeriv02 (prmMetric w hw_smooth hw_indep_r p hp)
          (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) z
          (coordField4 b z) (coordField4 a z) (coordField4 c z) =
      prmRicciOneForm w z (coordField4 a z) *
          ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z
            (coordField4 b z) (coordField4 c z) -
        prmRicciOneForm w z (coordField4 b z) *
          ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z
            (coordField4 a z) (coordField4 c z) := fun a b c ↦ by
    have hd := hw_nz z
    rw [covDeriv02_prm_ricci_eq, covDeriv02_prm_ricci_eq,
      ricciTensor02_prmMetric_eq, ricciTensor02_prmMetric_eq]
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, prmRicciOneForm_def,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, coordOneForm4_basis,
        prmNablaSEntry_def, prmRicciEntry_def, Fin.reduceEq, and_self, and_false, false_and,
        ↓reduceIte] <;>
      (field_simp [hd]; ring)
  have sum_mul_sum2 : ∀ (f : Fin 4 → ℝ) (g : Fin 4 → Fin 4 → ℝ),
      (∑ a : Fin 4, f a) * (∑ b : Fin 4, ∑ c : Fin 4, g b c) =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, f a * g b c := fun f g ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Finset.mul_sum]
  conv_lhs => rw [covDeriv02_coord_expand, covDeriv02_coord_expand]
  conv_rhs =>
    rw [oneForm_coord_expand z _ x₁, bilin_coord_expand z _ x₂ u,
      oneForm_coord_expand z _ x₂, bilin_coord_expand z _ x₁ u]
    rw [sum_mul_sum2, sum_mul_sum2]
  calc
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
      coordOneForm4 a z x₁ * coordOneForm4 b z x₂ * coordOneForm4 c z u *
        covDeriv02 (prmMetric w hw_smooth hw_indep_r p hp)
          (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) z
          (coordField4 a z) (coordField4 b z) (coordField4 c z)) -
    (∑ b : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4,
      coordOneForm4 b z x₂ * coordOneForm4 a z x₁ * coordOneForm4 c z u *
        covDeriv02 (prmMetric w hw_smooth hw_indep_r p hp)
          (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) z
          (coordField4 b z) (coordField4 a z) (coordField4 c z))
      = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          (coordOneForm4 a z x₁ * coordOneForm4 b z x₂ * coordOneForm4 c z u) *
            (covDeriv02 (prmMetric w hw_smooth hw_indep_r p hp)
              (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) z
              (coordField4 a z) (coordField4 b z) (coordField4 c z) -
            covDeriv02 (prmMetric w hw_smooth hw_indep_r p hp)
              (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) z
              (coordField4 b z) (coordField4 a z) (coordField4 c z)) := by
          conv_lhs => arg 2; rw [Finset.sum_comm]
          simp_rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun c _ ↦ by ring
    _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          (coordOneForm4 a z x₁ * coordOneForm4 b z x₂ * coordOneForm4 c z u) *
            (prmRicciOneForm w z (coordField4 a z) *
              ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z
                (coordField4 b z) (coordField4 c z) -
            prmRicciOneForm w z (coordField4 b z) *
              ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z
                (coordField4 a z) (coordField4 c z)) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun c _ ↦ congrArg _ (hbasis a b c)
    _ = _ := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
              Finset.sum_congr rfl fun c _ ↦ by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦
              Finset.sum_congr rfl fun c _ ↦ by ring

include hp in
theorem areOneFormsRecurrent_prmMetric_ricci
    (hw_nz : ∀ z : halfSpace4, pd [2, 2] w z.1 + pd [3, 3] w z.1 ≠ 0) :
    AreOneFormsRecurrent (prmMetric w hw_smooth hw_indep_r p hp)
      (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) := by
  rw [areOneFormsRecurrent_def]
  exact ⟨prmRicciOneForm w,
    areOneFormsRecurrentWith_prmMetric_ricci w hw_smooth hw_indep_r p hp hw_nz⟩

include hp in
/-- Theorem 3.1(ix) (part 1, `main.tex` line 326): whenever `C ≠ 0` somewhere, `prmMetric` is
not conformally recurrent (`∇C = π ⊗ C`). -/
theorem not_isDRecurrent_prmMetric_conformal
    (h : ∃ z : halfSpace4, conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z ≠ 0) :
    ¬ IsDRecurrent (prmMetric w hw_smooth hw_indep_r p hp)
      (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) := by
  rw [isDRecurrent_iff]
  rintro ⟨π₀, hπ⟩
  obtain ⟨z, hz⟩ := h
  have hne : pd [2, 2] w z.1 - pd [3, 3] w z.1 ≠ 0 ∨ pd [2, 3] w z.1 ≠ 0 := by
    by_contra h0
    push Not at h0
    have h2233 : pd [2, 2] w z.1 = pd [3, 3] w z.1 := sub_eq_zero.mp h0.1
    have hbasic : ∀ a b c d : Fin 4, prmWeylBasic w z.1 a b c d = 0 := fun a b c d ↦ by
      simp only [prmWeylBasic_def]
      split_ifs with ha
      · fin_cases b <;> fin_cases d <;> simp [h2233, h0.2]
      · rfl
    apply hz
    apply tensor04_eq_of_coordField4; intro i j l m
    rw [conformalCurvature04_prmMetric_eq, prmWeylEntry_def, hbasic, hbasic, hbasic, hbasic]
    simp
  rcases hne with hsub | h23
  · have he : covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
        (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) z (coordField4 0 z)
        (coordField4 0 z) (coordField4 1 z) (coordField4 0 z) (coordField4 2 z) =
        π₀ z (coordField4 0 z) * conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z
          (coordField4 0 z) (coordField4 1 z) (coordField4 0 z) (coordField4 2 z) := by
      rw [hπ z hz (coordField4 0 z)]; rfl
    rw [covDeriv04_prm_conformal_eq, prmNablaCEntry_of_ord _ _ _ _ (by decide) (by decide)
        (by decide), prmNablaCOrdered_def, conformalCurvature04_prmMetric_eq] at he
    simp only [prmWeylEntry_def, prmWeylBasic_def, Fin.reduceEq, and_self, and_false,
      false_and, ↓reduceIte] at he
    have h' : p ^ 2 * (pd [2, 2] w z.1 - pd [3, 3] w z.1) = 0 := by linarith
    exact hsub ((mul_eq_zero.mp h').resolve_left (pow_ne_zero 2 hp))
  · have he : covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
        (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) z (coordField4 0 z)
        (coordField4 0 z) (coordField4 1 z) (coordField4 0 z) (coordField4 3 z) =
        π₀ z (coordField4 0 z) * conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z
          (coordField4 0 z) (coordField4 1 z) (coordField4 0 z) (coordField4 3 z) := by
      rw [hπ z hz (coordField4 0 z)]; rfl
    rw [covDeriv04_prm_conformal_eq, prmNablaCEntry_of_ord _ _ _ _ (by decide) (by decide)
        (by decide), prmNablaCOrdered_def, conformalCurvature04_prmMetric_eq] at he
    simp only [prmWeylEntry_def, prmWeylBasic_def, Fin.reduceEq, and_self, and_false,
      false_and, ↓reduceIte] at he
    have h' : p ^ 2 * pd [2, 3] w z.1 = 0 := by linarith
    exact h23 ((mul_eq_zero.mp h').resolve_left (pow_ne_zero 2 hp))

/-- Associated 1-form `Π` for conformal 2-form recurrency on `prmMetric` (`main.tex`
lines 327–329). -/
def prmConformalTwoForm (z : halfSpace4) : TangentSpace 𝓘(ℝ, Coord4) z →ₗ[ℝ] ℝ :=
  let a1 := pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1
  let b1 := pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1
  let w23 := pd [2, 3] w z.1
  let d1 := pd [3, 3] w z.1 - pd [2, 2] w z.1
  let den := 4 * w23 ^ 2 + d1 ^ 2
  coordOneForm4 0 z +
    ((2 * w23 * b1 - d1 * a1) / den) • coordOneForm4 2 z +
    ((2 * w23 * a1 + d1 * b1) / den) • coordOneForm4 3 z

theorem prmConformalTwoForm_def (z : halfSpace4) :
    prmConformalTwoForm w z =
      let a1 := pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1
      let b1 := pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1
      let w23 := pd [2, 3] w z.1
      let d1 := pd [3, 3] w z.1 - pd [2, 2] w z.1
      let den := 4 * w23 ^ 2 + d1 ^ 2
      coordOneForm4 0 z +
        ((2 * w23 * b1 - d1 * a1) / den) • coordOneForm4 2 z +
        ((2 * w23 * a1 + d1 * b1) / den) • coordOneForm4 3 z := by rfl

private theorem alt3_eq_zero_of_lt {F : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hcyc : ∀ a b c, F a b c = F b c a) (hsw : ∀ a b c, F a b c = -F b a c)
    (hlt : ∀ a b c, a < b → b < c → F a b c = 0) (a b c : Fin 4) : F a b c = 0 := by
  have h12 : ∀ x y z, F x y z = 0 → F y x z = 0 := fun x y z h ↦ by rw [hsw y x z, h, neg_zero]
  have hlt2 : ∀ x y z, x < y → y < z → F x z y = 0 := fun x y z h1 h2 ↦ by
    rw [hcyc x z y, hsw z y x, hcyc y z x, hcyc z x y, hlt x y z h1 h2, neg_zero]
  by_cases hab : a = b
  · subst hab; linarith [hsw a a c]
  by_cases hbc : b = c
  · subst hbc; rw [hcyc a b b]; linarith [hsw b b a]
  by_cases hac : a = c
  · subst hac; rw [hcyc a b a, hcyc b a a]; linarith [hsw a a b]
  rcases lt_or_gt_of_ne hab with hab' | hba'
  · rcases lt_trichotomy b c with hbc' | rfl | hcb'
    · exact hlt a b c hab' hbc'
    · exact absurd rfl hbc
    · rcases lt_trichotomy a c with hac' | rfl | hca'
      · exact hlt2 a c b hac' hcb'
      · exact absurd rfl hac
      · rw [hcyc a b c, hcyc b c a]; exact hlt c a b hca' hab'
  · rcases lt_trichotomy a c with hac' | rfl | hca'
    · exact h12 b a c (hlt b a c hba' hac')
    · exact absurd rfl hac
    · rcases lt_trichotomy b c with hbc' | rfl | hcb'
      · exact h12 b a c (hlt2 b c a hbc' hca')
      · exact absurd rfl hbc
      · rw [hcyc a b c, hcyc b c a]; exact hlt2 c b a hcb' hba'

private theorem prmWeylEntry_antisymm_first (z : Coord4) (i j l m : Fin 4) :
    prmWeylEntry w z i j l m = -prmWeylEntry w z j i l m := by
  simp only [prmWeylEntry_def]; ring

private theorem prmWeylEntry_antisymm_last (z : Coord4) (i j l m : Fin 4) :
    prmWeylEntry w z i j l m = -prmWeylEntry w z i j m l := by
  simp only [prmWeylEntry_def]; ring

private theorem prmNablaCEntry_of_lt (v₀ : Fin 4) (z : Coord4) {b c s t : Fin 4}
    (hbc : b < c) (hst : s < t) :
    prmNablaCEntry w p v₀ z b c s t =
      if s < b ∨ (s = b ∧ t < c) then prmNablaCOrdered w p v₀ z s t b c
      else prmNablaCOrdered w p v₀ z b c s t := by
  rw [prmNablaCEntry_def]
  have hnot : ¬(b = c ∨ s = t) := not_or.mpr ⟨hbc.ne, hst.ne⟩
  simp only [hnot, ↓reduceIte, min_eq_left hbc.le, max_eq_right hbc.le,
    min_eq_left hst.le, max_eq_right hst.le, hbc, hst, mul_one, one_mul]

private theorem sum5_add {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] (f g : α → β → γ → δ → ε → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ s, ∑ t, f a b c s t) + (∑ a, ∑ b, ∑ c, ∑ s, ∑ t, g a b c s t) =
      ∑ a, ∑ b, ∑ c, ∑ s, ∑ t, (f a b c s t + g a b c s t) := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← Finset.sum_add_distrib]

private theorem sum5_cyc_recurr_eq {ι : Type*} [Fintype ι]
    (u₁ u₂ u₃ u₄ u₅ P : ι → ℝ) (N : ι → ι → ι → ι → ι → ℝ) (D : ι → ι → ι → ι → ℝ)
    (hpt : ∀ a b c s t,
      N a b c s t + N b c a s t + N c a b s t =
        P a * D b c s t + P b * D c a s t + P c * D a b s t) :
    (∑ a, ∑ b, ∑ c, ∑ s, ∑ t, (u₁ a * u₂ b * u₃ c * u₄ s * u₅ t) * N a b c s t) +
    (∑ b, ∑ c, ∑ a, ∑ s, ∑ t, (u₂ b * u₃ c * u₁ a * u₄ s * u₅ t) * N b c a s t) +
    (∑ c, ∑ a, ∑ b, ∑ s, ∑ t, (u₃ c * u₁ a * u₂ b * u₄ s * u₅ t) * N c a b s t) =
    (∑ a, u₁ a * P a) * (∑ b, ∑ c, ∑ s, ∑ t, (u₂ b * u₃ c * u₄ s * u₅ t) * D b c s t) +
    (∑ b, u₂ b * P b) * (∑ c, ∑ a, ∑ s, ∑ t, (u₃ c * u₁ a * u₄ s * u₅ t) * D c a s t) +
    (∑ c, u₃ c * P c) * (∑ a, ∑ b, ∑ s, ∑ t, (u₁ a * u₂ b * u₄ s * u₅ t) * D a b s t) := by
  have smul4 : ∀ (f : ι → ℝ) (g : ι → ι → ι → ι → ℝ),
      (∑ a, f a) * (∑ b, ∑ c, ∑ s, ∑ t, g b c s t) =
        ∑ a, ∑ b, ∑ c, ∑ s, ∑ t, f a * g b c s t := fun f g ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ by simp only [Finset.mul_sum]
  have perm_bca : ∀ G : ι → ι → ι → ι → ι → ℝ,
      (∑ b, ∑ c, ∑ a, ∑ s, ∑ t, G b c a s t) = ∑ a, ∑ b, ∑ c, ∑ s, ∑ t, G b c a s t := fun G ↦ by
    calc (∑ b, ∑ c, ∑ a, ∑ s, ∑ t, G b c a s t)
        = ∑ b, ∑ a, ∑ c, ∑ s, ∑ t, G b c a s t :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ c, ∑ s, ∑ t, G b c a s t := Finset.sum_comm
  have perm_cab : ∀ G : ι → ι → ι → ι → ι → ℝ,
      (∑ c, ∑ a, ∑ b, ∑ s, ∑ t, G c a b s t) = ∑ a, ∑ b, ∑ c, ∑ s, ∑ t, G c a b s t := fun G ↦ by
    calc (∑ c, ∑ a, ∑ b, ∑ s, ∑ t, G c a b s t)
        = ∑ a, ∑ c, ∑ b, ∑ s, ∑ t, G c a b s t := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ c, ∑ s, ∑ t, G c a b s t :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [smul4, smul4, smul4]
  rw [perm_bca (fun b c a s t ↦ (u₂ b * u₃ c * u₁ a * u₄ s * u₅ t) * N b c a s t),
      perm_cab (fun c a b s t ↦ (u₃ c * u₁ a * u₂ b * u₄ s * u₅ t) * N c a b s t),
      perm_bca (fun b c a s t ↦ (u₂ b * P b) * ((u₃ c * u₁ a * u₄ s * u₅ t) * D c a s t)),
      perm_cab (fun c a b s t ↦ (u₃ c * P c) * ((u₁ a * u₂ b * u₄ s * u₅ t) * D a b s t)),
      sum5_add, sum5_add, sum5_add, sum5_add]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun s _ ↦
    Finset.sum_congr rfl fun t _ ↦ ?_
  have h := hpt a b c s t
  linear_combination (u₁ a * u₂ b * u₃ c * u₄ s * u₅ t) * h

include hp in
/-- Theorem 3.1(ix) (part 2, `main.tex` lines 326–329): when `4 w₃₄² + (w₄₄ - w₃₃)²` is nowhere
zero, the conformal curvature 2-forms `Ω_{(C)l}^m` of `prmMetric` are recurrent with
`prmConformalTwoForm`. -/
theorem areCurvatureTwoFormsRecurrentWith_prmMetric_conformal
    (hden : ∀ z : halfSpace4,
      4 * pd [2, 3] w z.1 ^ 2 + (pd [3, 3] w z.1 - pd [2, 2] w z.1) ^ 2 ≠ 0) :
    AreCurvatureTwoFormsRecurrentWith (prmMetric w hw_smooth hw_indep_r p hp)
      (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp))
      (prmConformalTwoForm w) := by
  rw [areCurvatureTwoFormsRecurrentWith_iff]
  intro z x₁ x₂ x₃ u v
  let F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c s t ↦
    prmNablaCEntry w p a z.1 b c s t + prmNablaCEntry w p b z.1 c a s t +
      prmNablaCEntry w p c z.1 a b s t -
      (prmConformalTwoForm w z (coordField4 a z) * prmWeylEntry w z.1 b c s t +
        prmConformalTwoForm w z (coordField4 b z) * prmWeylEntry w z.1 c a s t +
        prmConformalTwoForm w z (coordField4 c z) * prmWeylEntry w z.1 a b s t)
  have hF_cyc : ∀ a b c s t, F a b c s t = F b c a s t := fun a b c s t ↦ by
    dsimp only [F]; ring
  have hF_sw : ∀ a b c s t, F a b c s t = -F b a c s t := fun a b c s t ↦ by
    dsimp only [F]
    rw [prmNablaCEntry_antisymm_first w p a z.1 b c s t,
      prmNablaCEntry_antisymm_first w p b z.1 c a s t,
      prmNablaCEntry_antisymm_first w p c z.1 a b s t,
      prmWeylEntry_antisymm_first w z.1 b c s t,
      prmWeylEntry_antisymm_first w z.1 c a s t,
      prmWeylEntry_antisymm_first w z.1 a b s t]
    ring
  have hF_uv_sw : ∀ a b c s t, F a b c s t = -F a b c t s := fun a b c s t ↦ by
    dsimp only [F]
    rw [prmNablaCEntry_antisymm_last w p a z.1 b c s t,
      prmNablaCEntry_antisymm_last w p b z.1 c a s t,
      prmNablaCEntry_antisymm_last w p c z.1 a b s t,
      prmWeylEntry_antisymm_last w z.1 b c s t,
      prmWeylEntry_antisymm_last w z.1 c a s t,
      prmWeylEntry_antisymm_last w z.1 a b s t]
    ring
  have hF_lt_uv : ∀ a b c s t : Fin 4, a < b → b < c → s < t → F a b c s t = 0 := by
    intro a b c s t hab hbc hst
    have hd := hden z
    have hx0 := halfSpace4_x_ne_zero z
    dsimp only [F]
    rw [prmNablaCEntry_of_lt w p a z.1 hbc hst, prmNablaCEntry_of_lt w p c z.1 hab hst,
      prmNablaCEntry_antisymm_first w p b z.1 c a s t,
      prmNablaCEntry_of_lt w p b z.1 (hab.trans hbc) hst]
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      try exact absurd hab (by decide)
    all_goals try exact absurd hbc (by decide)
    all_goals fin_cases s <;> fin_cases t <;> try exact absurd hst (by decide)
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, prmConformalTwoForm_def,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, coordOneForm4_basis,
        prmNablaCOrdered_def, prmWeylEntry_def, prmWeylBasic_def,
        Fin.reduceEq, Fin.reduceLT, and_self, and_false, false_and, or_false, or_true, ↓reduceIte]
    all_goals first
      | ring1
      | (generalize hdeq :
          (4 * pd [2, 3] w z.1 ^ 2 + (pd [3, 3] w z.1 - pd [2, 2] w z.1) ^ 2) = D
         have hD : D ≠ 0 := hdeq ▸ hd
         field_simp [hx0, hD]
         clear hD
         subst D
         ring1)
  have hF_eval : ∀ a b c s t : Fin 4, F a b c s t = 0 := fun a b c s t ↦ by
    have hst : ∀ s' t' : Fin 4, s' < t' → F a b c s' t' = 0 := fun s' t' hst' ↦
      alt3_eq_zero_of_lt (fun x y z' ↦ hF_cyc x y z' s' t') (fun x y z' ↦ hF_sw x y z' s' t')
        (fun x y z' h1 h2 ↦ hF_lt_uv x y z' s' t' h1 h2 hst') a b c
    rcases lt_trichotomy s t with h1 | rfl | h2
    · exact hst s t h1
    · linarith [hF_uv_sw a b c s s]
    · rw [hF_uv_sw a b c s t, hst t s h2, neg_zero]
  conv_lhs => rw [covDeriv04_coord_expand, covDeriv04_coord_expand, covDeriv04_coord_expand]
  conv_rhs =>
    rw [oneForm_coord_expand z _ x₁, tensor04_coord_expand z _ x₂ x₃ u v,
      oneForm_coord_expand z _ x₂, tensor04_coord_expand z _ x₃ x₁ u v,
      oneForm_coord_expand z _ x₃, tensor04_coord_expand z _ x₁ x₂ u v]
  simp only [covDeriv04_prm_conformal_eq, conformalCurvature04_prmMetric_eq]
  exact sum5_cyc_recurr_eq
    (fun a ↦ coordOneForm4 a z x₁) (fun a ↦ coordOneForm4 a z x₂)
    (fun a ↦ coordOneForm4 a z x₃) (fun a ↦ coordOneForm4 a z u) (fun a ↦ coordOneForm4 a z v)
    (fun a ↦ prmConformalTwoForm w z (coordField4 a z))
    (fun a b c s t ↦ prmNablaCEntry w p a z.1 b c s t) (prmWeylEntry w z.1)
    (fun a b c s t ↦ sub_eq_zero.mp (hF_eval a b c s t))

include hp in
theorem areCurvatureTwoFormsRecurrent_prmMetric_conformal
    (hden : ∀ z : halfSpace4,
      4 * pd [2, 3] w z.1 ^ 2 + (pd [3, 3] w z.1 - pd [2, 2] w z.1) ^ 2 ≠ 0) :
    AreCurvatureTwoFormsRecurrent (prmMetric w hw_smooth hw_indep_r p hp)
      (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) := by
  rw [areCurvatureTwoFormsRecurrent_def]
  exact ⟨prmConformalTwoForm w,
    areCurvatureTwoFormsRecurrentWith_prmMetric_conformal w hw_smooth hw_indep_r p hp hden⟩

end PrmCurvaturePart2

end Papers.arxiv_1703_10734
