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

public import Papers.arxiv_1703_10734.PureRadiationRecurrence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 3): Compatibility Matrices and Weak Ricci Symmetries (Theorem 3.1(x)–(xiii))

Formalizes parts (x) through (xiii) of Theorem 3.1 (`\label{mainthm}`, `main.tex` lines 331–375)
for the pure radiation metric `\eqref{prm}` (`prmMetric`):
* **(x)** General `(0, 2)`-tensor compatibility matrices for `R`, `C`, and `P` (both sufficiency and
  iff characterizations for general and symmetric `(0, 2)`-tensors, plus the failure of first-slot
  `IsCompatibleLiteral04` for `P`).
* **(xi)** `S` is not Codazzi (in general) yet is unconditionally compatible for `R`, `C`, and `P`
  (while failing `IsCompatibleLiteral04` for `P` wherever `S ≠ 0`).
* **(xii)** Infinitely many weak Ricci symmetry solutions `(Π, Ω, Θ)` when `w₃₃ + w₄₄ ≠ 0`.
* **(xiii)** Infinitely many weak cyclic Ricci symmetry solutions when `w₃₃ + w₄₄ ≠ 0`.

## Main declarations

* **Theorem 3.1(x)**:
  `Papers.«arxiv-1703.10734».isCompatible04_prmMetric_riemann_of_matrix`,
  `Papers.«arxiv-1703.10734».isCompatible04_prmMetric_riemann_iff`,
  `Papers.«arxiv-1703.10734».isCompatible04_prmMetric_riemann_iff_of_isSymm`,
  `Papers.«arxiv-1703.10734».isCompatible04_prmMetric_conformal_iff`,
  `Papers.«arxiv-1703.10734».isCompatible04_prmMetric_projective_of_matrix`,
  `Papers.«arxiv-1703.10734».isCompatible04_prmMetric_projective_iff`,
  `Papers.«arxiv-1703.10734».isCompatible04_prmMetric_projective_iff_of_isSymm`
* **Theorem 3.1(xi)**:
  `Papers.«arxiv-1703.10734».isCompatible04_prmMetric_ricci_riemann`,
  `Papers.«arxiv-1703.10734».isCompatible04_prmMetric_ricci_conformal`,
  `Papers.«arxiv-1703.10734».isCompatible04_prmMetric_ricci_projective`,
  `Papers.«arxiv-1703.10734».not_isCompatibleLiteral04_prmMetric_ricci_projective`
* **Theorem 3.1(xii)–(xiii)**:
  `Papers.«arxiv-1703.10734».prmWeakRicciPi`, `Papers.«arxiv-1703.10734».prmWeakRicciOmega`,
  `Papers.«arxiv-1703.10734».prmWeakRicciTheta`,
  `Papers.«arxiv-1703.10734».isWeaklyZSymmetricWith_prmMetric_ricci`,
  `Papers.«arxiv-1703.10734».isWeaklyZSymmetric_prmMetric_ricci`,
  `Papers.«arxiv-1703.10734».prmWeakCyclicRicciPi`,
  `Papers.«arxiv-1703.10734».prmWeakCyclicRicciTheta`,
  `Papers.«arxiv-1703.10734».isWeaklyCyclicRicciSymmetricWith_prmMetric`,
  `Papers.«arxiv-1703.10734».isWeaklyCyclicRicciSymmetric_prmMetric`

## Source correspondence

`main.tex` (`arXiv:1703.10734v1`), Section 3 (`\label{com}`,
lines 331–375).

## Formalization Notes

* **Theorem 3.1(x) (`main.tex` L333–358)**: for general (not necessarily symmetric) `(0, 2)`-tensors
  `B`, deriving the zero block `B_{1,2} = B_{1,3} = B_{2,1} = B_{3,1} = 0` for `R` requires
  `w₃₃ w₄₄ - w₃₄² ≠ 0` alongside `w₃₄ ≠ 0`, and for `P` additionally requires
  `(2 w₃₃ - w₄₄)(w₃₃ - 2 w₄₄) + 9 w₃₄² ≠ 0` (under `B.IsSymm`, `w₃₄ ≠ 0` alone suffices for
  both). Moreover, `P` compatibility uses Mantica–Molinari fourth-slot `IsCompatible04` rather
  than the printed first-slot `IsCompatibleLiteral04`.
* **Theorem 3.1(xii) (`main.tex` L365)**: the printed numerator `x² w₁₄₄ x² w₁₃₃ - 2 p² r w₃₃ - ...`
  omits `+` between `x² w₁₄₄` and `x² w₁₃₃`; `prmWeakRicciTheta` uses the repaired sum
  `x² (w₁₄₄ + w₁₃₃) - 2 p² r (w₃₃ + w₄₄)`, matching line 372 in Theorem 3.1(xiii).

All declarations hold under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti.Manifold
open TopologicalSpace (Opens)
open TopologicalSpace.Opens
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1703_10734

section PrmCompatibilityAndWeakSymm

variable (w : Coord4 → ℝ) (hw_smooth : ContDiffOn ℝ ∞ w halfSpace4)
  (hw_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂)
  (p : ℝ) (hp : p ≠ 0)

/-! ### 1. Coordinate Compatibility Reduction Helpers -/

private theorem alt3_compat_eq_zero_of_lt {F : Fin 4 → Fin 4 → Fin 4 → ℝ}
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

private def prmCompatCoordSum (z : halfSpace4) (D : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z)) (a b c u : Fin 4) : ℝ :=
  ∑ k : Fin 4, ∑ m : Fin 4,
    (prmInvEntry w p z.1 k m *
      (B (coordField4 a z) (coordField4 m z) * D b c u k +
       B (coordField4 b z) (coordField4 m z) * D c a u k +
       B (coordField4 c z) (coordField4 m z) * D a b u k))

private theorem prmCompatCoordSum_cyc (z : halfSpace4) (D : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z)) (a b c u : Fin 4) :
    prmCompatCoordSum w p z D B a b c u = prmCompatCoordSum w p z D B b c a u := by
  simp only [prmCompatCoordSum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

private theorem prmCompatCoordSum_sw (z : halfSpace4) (D : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hD : ∀ i j l m, D i j l m = -D j i l m)
    (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z)) (a b c u : Fin 4) :
    prmCompatCoordSum w p z D B a b c u = -prmCompatCoordSum w p z D B b a c u := by
  simp only [prmCompatCoordSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hD a c u k, hD b c u k, hD b a u k]; ring

private theorem compat4_prm_iff_coord_lt (z : halfSpace4)
    (D : Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z)) (Dc : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hD_eq : ∀ i j l m : Fin 4,
      D (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) = Dc i j l m)
    (hDc_skew : ∀ i j l m, Dc i j l m = -Dc j i l m)
    (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z)) :
    (∀ x₁ u x₂ x₃,
      D x₂ x₃ u (metricEndo (prmMetric w hw_smooth hw_indep_r p hp) z B x₁) +
      D x₃ x₁ u (metricEndo (prmMetric w hw_smooth hw_indep_r p hp) z B x₂) +
      D x₁ x₂ u (metricEndo (prmMetric w hw_smooth hw_indep_r p hp) z B x₃) = 0) ↔
    (∀ a b c u : Fin 4, a < b → b < c →
      prmCompatCoordSum w p z Dc B a b c u = 0) := by
  have hbasis : ∀ (a b c : Fin 4) (u : TangentSpace 𝓘(ℝ, Coord4) z),
      D (coordField4 b z) (coordField4 c z) u
        (metricEndo (prmMetric w hw_smooth hw_indep_r p hp) z B (coordField4 a z)) +
      D (coordField4 c z) (coordField4 a z) u
        (metricEndo (prmMetric w hw_smooth hw_indep_r p hp) z B (coordField4 b z)) +
      D (coordField4 a z) (coordField4 b z) u
        (metricEndo (prmMetric w hw_smooth hw_indep_r p hp) z B (coordField4 c z)) =
      ∑ u₀ : Fin 4, coordOneForm4 u₀ z u *
        prmCompatCoordSum w p z Dc B a b c u₀ := by
    intro a b c u
    have hterm : ∀ p₁ p₂ p₃ : Fin 4,
        D (coordField4 p₁ z) (coordField4 p₂ z) u
          (metricEndo (prmMetric w hw_smooth hw_indep_r p hp) z B (coordField4 p₃ z)) =
        ∑ u₀ : Fin 4, coordOneForm4 u₀ z u *
          (∑ k : Fin 4, ∑ m : Fin 4,
            prmInvEntry w p z.1 k m * B (coordField4 p₃ z) (coordField4 m z) *
              Dc p₁ p₂ u₀ k) := by
      intro p₁ p₂ p₃
      conv_lhs => arg 1; arg 2; rw [tangent_eq_sum_coordField4 z u]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
      rw [prmMetric_def, metricEndo_gprm_coordField4]
      simp_rw [gprmInv_prm_eq w hw_smooth hw_indep_r p hp z.2]
      simp only [map_sum, map_smul, smul_eq_mul, hD_eq, Finset.sum_mul, Finset.mul_sum]
    rw [hterm b c a, hterm c a b, hterm a b c, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
    rw [← mul_add, ← mul_add]; congr 1
    simp only [prmCompatCoordSum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  constructor
  · intro h a b c u _ _
    have hu := h (coordField4 a z) (coordField4 u z) (coordField4 b z) (coordField4 c z)
    rw [hbasis a b c (coordField4 u z)] at hu
    simp only [coordOneForm4_basis, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte] at hu
    exact hu
  · intro h x₁ u x₂ x₃
    have hall : ∀ a b c u₀ : Fin 4, prmCompatCoordSum w p z Dc B a b c u₀ = 0 :=
      fun a b c u₀ ↦ alt3_compat_eq_zero_of_lt
        (fun x y w' ↦ prmCompatCoordSum_cyc w p z Dc B x y w' u₀)
        (fun x y w' ↦ prmCompatCoordSum_sw w p z Dc hDc_skew B x y w' u₀)
        (fun x y w' h1 h2 ↦ h x y w' u₀ h1 h2) a b c
    rw [tangent_eq_sum_coordField4 z x₁]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [← mul_add, ← mul_add]; refine mul_eq_zero_of_right _ ?_
    rw [tangent_eq_sum_coordField4 z x₂]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [← mul_add, ← mul_add]; refine mul_eq_zero_of_right _ ?_
    rw [tangent_eq_sum_coordField4 z x₃]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [← mul_add, ← mul_add]; refine mul_eq_zero_of_right _ ?_
    rw [hbasis a b c u]
    exact Finset.sum_eq_zero fun u₀ _ ↦ by rw [hall a b c u₀, mul_zero]

/-! ### 2. Theorem 3.1(x): Compatible `(0, 2)`-Tensor Matrices for `R`, `C`, and `P` -/

private theorem forall_fin4_lt3 (P : Fin 4 → Fin 4 → Fin 4 → Prop)
    (h012 : P 0 1 2) (h013 : P 0 1 3) (h023 : P 0 2 3) (h123 : P 1 2 3) :
    ∀ a b c : Fin 4, a < b → b < c → P a b c := by
  intro a b c hab hbc
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact absurd hab (by decide) | exact absurd hbc (by decide) | assumption

private theorem prmCompatCoordSum_riemann_cases (z : halfSpace4)
    (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z)) (u : Fin 4) :
    (prmCompatCoordSum w p z (prmRiemannEntry w z.1) B 0 1 2 u =
      let b := fun i j ↦ B (coordField4 i z) (coordField4 j z)
      let w33 := pd [2, 2] w z.1; let w34 := pd [2, 3] w z.1; let x := z.1 2
      match u with
      | 0 => -(x / 2) * (w33 * (b 1 2 * p ^ 2 + (2 * z.1 1 / x) * p ^ 2 * b 1 1) +
          w34 * (b 1 3 * p ^ 2))
      | 1 => 0
      | 2 => -(x / 2) * (w33 * b 1 1)
      | 3 => -(x / 2) * (w34 * b 1 1)) ∧
    (prmCompatCoordSum w p z (prmRiemannEntry w z.1) B 0 1 3 u =
      let b := fun i j ↦ B (coordField4 i z) (coordField4 j z)
      let w34 := pd [2, 3] w z.1; let w44 := pd [3, 3] w z.1; let x := z.1 2
      match u with
      | 0 => -(x / 2) * (w34 * (b 1 2 * p ^ 2 + (2 * z.1 1 / x) * p ^ 2 * b 1 1) +
          w44 * (b 1 3 * p ^ 2))
      | 1 => 0
      | 2 => -(x / 2) * (w34 * b 1 1)
      | 3 => -(x / 2) * (w44 * b 1 1)) ∧
    (prmCompatCoordSum w p z (prmRiemannEntry w z.1) B 0 2 3 u =
      let b := fun i j ↦ B (coordField4 i z) (coordField4 j z)
      let w33 := pd [2, 2] w z.1; let w34 := pd [2, 3] w z.1; let w44 := pd [3, 3] w z.1
      let x := z.1 2
      match u with
      | 0 => (x / 2) * (p ^ 2 * (-w34 * b 2 2 - w44 * b 2 3 + w33 * b 3 2 + w34 * b 3 3) -
          (2 * p ^ 2 * z.1 1 / x) * (w34 * b 2 1 - w33 * b 3 1))
      | 1 => 0
      | 2 => -(x / 2) * (w34 * b 2 1 - w33 * b 3 1)
      | 3 => -(x / 2) * (w44 * b 2 1 - w34 * b 3 1)) := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  refine ⟨?_, ?_, ?_⟩ <;> fin_cases u <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, prmCompatCoordSum, Fin.sum_univ_four,
      prmInvEntry_def, prmRiemannEntry_def, prmRiemannBasic_def, Fin.reduceEq, and_self,
      and_false, false_and, ↓reduceIte]
     field_simp [hx0]; ring)

private theorem compat4_lt_unfold (P : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Prop)
    (h : ∀ a b c u : Fin 4, a < b → b < c → P a b c u) :
    P 0 1 2 0 ∧ P 0 1 2 2 ∧ P 0 1 2 3 ∧ P 0 1 3 0 ∧ P 0 1 3 3 ∧
      P 0 2 3 0 ∧ P 0 2 3 2 ∧ P 0 2 3 3 :=
  ⟨h 0 1 2 0 (by decide) (by decide), h 0 1 2 2 (by decide) (by decide),
   h 0 1 2 3 (by decide) (by decide), h 0 1 3 0 (by decide) (by decide),
   h 0 1 3 3 (by decide) (by decide), h 0 2 3 0 (by decide) (by decide),
   h 0 2 3 2 (by decide) (by decide), h 0 2 3 3 (by decide) (by decide)⟩

private theorem prmCompatCoordSum_riemann_123 (z : halfSpace4)
    (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z)) (u : Fin 4) :
    prmCompatCoordSum w p z (prmRiemannEntry w z.1) B 1 2 3 u = 0 := by
  simp only [prmCompatCoordSum]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
  have h1 := prmRiemannEntry_zero_of w z.1 (i := 2) (j := 3) (l := u) (m := k)
    (Or.inl ⟨by decide, by decide⟩)
  have h2 := prmRiemannEntry_zero_of w z.1 (i := 3) (j := 1) (l := u) (m := k)
    (Or.inl ⟨by decide, by decide⟩)
  have h3 := prmRiemannEntry_zero_of w z.1 (i := 1) (j := 2) (l := u) (m := k)
    (Or.inl ⟨by decide, by decide⟩)
  rw [h1, h2, h3]; ring

private theorem compat4_riemann_coord_iff (z : halfSpace4)
    (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z)) :
    (∀ a b c u : Fin 4, a < b → b < c →
      prmCompatCoordSum w p z (prmRiemannEntry w z.1) B a b c u = 0) ↔
    let e := fun i ↦ coordField4 i z
    let b := fun i j ↦ B (e i) (e j)
    let w33 := pd [2, 2] w z.1
    let w34 := pd [2, 3] w z.1
    let w44 := pd [3, 3] w z.1
    (w33 * b 1 1 = 0 ∧ w34 * b 1 1 = 0 ∧ w44 * b 1 1 = 0) ∧
    (w33 * (b 1 2 * p ^ 2 + (2 * z.1 1 / z.1 2) * p ^ 2 * b 1 1) +
      w34 * (b 1 3 * p ^ 2) = 0) ∧
    (w34 * (b 1 2 * p ^ 2 + (2 * z.1 1 / z.1 2) * p ^ 2 * b 1 1) +
      w44 * (b 1 3 * p ^ 2) = 0) ∧
    (w34 * b 2 1 - w33 * b 3 1 = 0) ∧
    (w44 * b 2 1 - w34 * b 3 1 = 0) ∧
    (p ^ 2 * (-w34 * b 2 2 - w44 * b 2 3 + w33 * b 3 2 + w34 * b 3 3) -
      (2 * p ^ 2 * z.1 1 / z.1 2) * (w34 * b 2 1 - w33 * b 3 1) = 0) := by
  have hx2 : z.1 2 / 2 ≠ 0 := div_ne_zero (halfSpace4_x_ne_zero z) two_ne_zero
  have hnx2 : -(z.1 2 / 2) ≠ 0 := neg_ne_zero.mpr hx2
  constructor
  · intro hab_lt
    obtain ⟨h012_0, h012_2, h012_3, h013_0, h013_3, h023_0, h023_2, h023_3⟩ :=
      compat4_lt_unfold _ hab_lt
    rw [(prmCompatCoordSum_riemann_cases w p z B 2).1] at h012_2
    rw [(prmCompatCoordSum_riemann_cases w p z B 3).1] at h012_3
    rw [(prmCompatCoordSum_riemann_cases w p z B 3).2.1] at h013_3
    rw [(prmCompatCoordSum_riemann_cases w p z B 0).1] at h012_0
    rw [(prmCompatCoordSum_riemann_cases w p z B 0).2.1] at h013_0
    rw [(prmCompatCoordSum_riemann_cases w p z B 2).2.2] at h023_2
    rw [(prmCompatCoordSum_riemann_cases w p z B 3).2.2] at h023_3
    rw [(prmCompatCoordSum_riemann_cases w p z B 0).2.2] at h023_0
    exact ⟨⟨(mul_eq_zero.mp h012_2).resolve_left hnx2,
        (mul_eq_zero.mp h012_3).resolve_left hnx2,
        (mul_eq_zero.mp h013_3).resolve_left hnx2⟩,
      (mul_eq_zero.mp h012_0).resolve_left hnx2,
      (mul_eq_zero.mp h013_0).resolve_left hnx2,
      (mul_eq_zero.mp h023_2).resolve_left hnx2,
      (mul_eq_zero.mp h023_3).resolve_left hnx2,
      (mul_eq_zero.mp h023_0).resolve_left hx2⟩
  · rintro ⟨⟨he0, he0b, he0c⟩, he1, he2, he3, he4, he5⟩ a b c u hab hbc
    dsimp only at he0 he0b he0c he1 he2 he3 he4 he5
    revert u
    refine forall_fin4_lt3 (fun a b c ↦ ∀ u,
      prmCompatCoordSum w p z (prmRiemannEntry w z.1) B a b c u = 0) ?_ ?_ ?_ ?_ a b c hab hbc
    · intro u; obtain ⟨h012, _, _⟩ := prmCompatCoordSum_riemann_cases w p z B u
      rw [h012]; fin_cases u
      · dsimp only; rw [he1, mul_zero]
      · rfl
      · dsimp only; rw [he0, mul_zero]
      · dsimp only; rw [he0b, mul_zero]
    · intro u; obtain ⟨_, h013, _⟩ := prmCompatCoordSum_riemann_cases w p z B u
      rw [h013]; fin_cases u
      · dsimp only; rw [he2, mul_zero]
      · rfl
      · dsimp only; rw [he0b, mul_zero]
      · dsimp only; rw [he0c, mul_zero]
    · intro u; obtain ⟨_, _, h023⟩ := prmCompatCoordSum_riemann_cases w p z B u
      rw [h023]; fin_cases u
      · dsimp only; rw [he5, mul_zero]
      · rfl
      · dsimp only; rw [he3, mul_zero]
      · dsimp only; rw [he4, mul_zero]
    · intro u; exact prmCompatCoordSum_riemann_123 w p z B u

include hp in
/-- Theorem 3.1(x) (`main.tex` lines 331–338, sufficiency for `R`): any `(0, 2)`-tensor field `B`
having the matrix form on lines 333–338 is `R`-compatible wherever `w₃₄ ≠ 0`. -/
theorem isCompatible04_prmMetric_riemann_of_matrix
    (B : (z : halfSpace4) → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z))
    (hw34 : ∀ z : halfSpace4, pd [2, 3] w z.1 ≠ 0)
    (hmat : ∀ z : halfSpace4,
      let b := fun i j ↦ B z (coordField4 i z) (coordField4 j z)
      b 1 1 = 0 ∧ b 1 2 = 0 ∧ b 1 3 = 0 ∧ b 2 1 = 0 ∧ b 3 1 = 0 ∧
      b 3 3 = b 2 2 + pd [3, 3] w z.1 * b 2 3 / pd [2, 3] w z.1 -
        pd [2, 2] w z.1 * b 3 2 / pd [2, 3] w z.1) :
    IsCompatible04 (prmMetric w hw_smooth hw_indep_r p hp)
      (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) B := by
  rw [isCompatible04_iff]; intro z
  refine (compat4_prm_iff_coord_lt w hw_smooth hw_indep_r p hp z _ (prmRiemannEntry w z.1)
    (fun i j l m ↦ riemannTensor04_prmMetric_eq w hw_smooth hw_indep_r p hp z i j l m)
    (fun i j l m ↦ by simp only [prmRiemannEntry_def]; ring) (B z)).mpr ?_
  rw [compat4_riemann_coord_iff]
  have hw := hw34 z
  obtain ⟨h11, h12, h13, h21, h31, h33⟩ := hmat z
  dsimp only at h11 h12 h13 h21 h31 h33 ⊢
  refine ⟨⟨by rw [h11, mul_zero], by rw [h11, mul_zero], by rw [h11, mul_zero]⟩, ?_, ?_,
    by rw [h21, h31]; ring, by rw [h21, h31]; ring, ?_⟩
  · rw [h11, h12, h13]; ring
  · rw [h11, h12, h13]; ring
  · rw [h21, h31, h33]; field_simp [hw]; ring

include hp in
/-- Theorem 3.1(x) (`main.tex` lines 331–338, characterization for `R`): when `w₃₄ ≠ 0` and
`w₃₃ w₄₄ - w₃₄² ≠ 0`, a `(0, 2)`-tensor field `B` is `R`-compatible iff it has the matrix form on
lines 333–338. -/
theorem isCompatible04_prmMetric_riemann_iff
    (B : (z : halfSpace4) → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z))
    (hw34 : ∀ z : halfSpace4, pd [2, 3] w z.1 ≠ 0)
    (hdet : ∀ z : halfSpace4, pd [2, 2] w z.1 * pd [3, 3] w z.1 - pd [2, 3] w z.1 ^ 2 ≠ 0) :
    IsCompatible04 (prmMetric w hw_smooth hw_indep_r p hp)
        (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) B ↔
      ∀ z : halfSpace4,
        let b := fun i j ↦ B z (coordField4 i z) (coordField4 j z)
        b 1 1 = 0 ∧ b 1 2 = 0 ∧ b 1 3 = 0 ∧ b 2 1 = 0 ∧ b 3 1 = 0 ∧
        b 3 3 = b 2 2 + pd [3, 3] w z.1 * b 2 3 / pd [2, 3] w z.1 -
          pd [2, 2] w z.1 * b 3 2 / pd [2, 3] w z.1 := by
  refine ⟨fun h z ↦ ?_,
    fun h ↦ isCompatible04_prmMetric_riemann_of_matrix w hw_smooth hw_indep_r p hp B hw34 h⟩
  have hz := (compat4_prm_iff_coord_lt w hw_smooth hw_indep_r p hp z _ (prmRiemannEntry w z.1)
    (fun i j l m ↦ riemannTensor04_prmMetric_eq w hw_smooth hw_indep_r p hp z i j l m)
    (fun i j l m ↦ by simp only [prmRiemannEntry_def]; ring) (B z)).mp
    (fun x₁ u x₂ x₃ ↦ (isCompatible04_iff _ _ _).mp h z x₁ u x₂ x₃)
  obtain ⟨⟨_, h34b11, _⟩, he1, he2, he3, he4, he5⟩ :=
    (compat4_riemann_coord_iff w p z (B z)).mp hz
  dsimp only at h34b11 he1 he2 he3 he4 he5
  have hb11 : B z (coordField4 1 z) (coordField4 1 z) = 0 :=
    (mul_eq_zero.mp h34b11).resolve_left (hw34 z)
  rw [hb11] at he1 he2
  have hd := hdet z
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp
  have hb12 : B z (coordField4 1 z) (coordField4 2 z) = 0 := by
    have hmul : (pd [2, 2] w z.1 * pd [3, 3] w z.1 - pd [2, 3] w z.1 ^ 2) *
        (B z (coordField4 1 z) (coordField4 2 z) * p ^ 2) = 0 := by
      linear_combination pd [3, 3] w z.1 * he1 - pd [2, 3] w z.1 * he2
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hd)).resolve_right hp2
  have hb13 : B z (coordField4 1 z) (coordField4 3 z) = 0 := by
    have hmul : (pd [2, 2] w z.1 * pd [3, 3] w z.1 - pd [2, 3] w z.1 ^ 2) *
        (B z (coordField4 1 z) (coordField4 3 z) * p ^ 2) = 0 := by
      linear_combination -pd [2, 3] w z.1 * he1 + pd [2, 2] w z.1 * he2
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hd)).resolve_right hp2
  have hb21 : B z (coordField4 2 z) (coordField4 1 z) = 0 := by
    have hmul : (pd [2, 2] w z.1 * pd [3, 3] w z.1 - pd [2, 3] w z.1 ^ 2) *
        B z (coordField4 2 z) (coordField4 1 z) = 0 := by
      linear_combination -pd [2, 3] w z.1 * he3 + pd [2, 2] w z.1 * he4
    exact (mul_eq_zero.mp hmul).resolve_left hd
  have hb31 : B z (coordField4 3 z) (coordField4 1 z) = 0 := by
    have hmul : (pd [2, 2] w z.1 * pd [3, 3] w z.1 - pd [2, 3] w z.1 ^ 2) *
        B z (coordField4 3 z) (coordField4 1 z) = 0 := by
      linear_combination -pd [3, 3] w z.1 * he3 + pd [2, 3] w z.1 * he4
    exact (mul_eq_zero.mp hmul).resolve_left hd
  have hb33 : B z (coordField4 3 z) (coordField4 3 z) =
      B z (coordField4 2 z) (coordField4 2 z) +
        pd [3, 3] w z.1 * B z (coordField4 2 z) (coordField4 3 z) / pd [2, 3] w z.1 -
        pd [2, 2] w z.1 * B z (coordField4 3 z) (coordField4 2 z) / pd [2, 3] w z.1 := by
    rw [he3] at he5
    have hmul : p ^ 2 * (-pd [2, 3] w z.1 * B z (coordField4 2 z) (coordField4 2 z) -
        pd [3, 3] w z.1 * B z (coordField4 2 z) (coordField4 3 z) +
        pd [2, 2] w z.1 * B z (coordField4 3 z) (coordField4 2 z) +
        pd [2, 3] w z.1 * B z (coordField4 3 z) (coordField4 3 z)) = 0 := by
      linear_combination he5
    have hlin := (mul_eq_zero.mp hmul).resolve_left hp2
    have hw := hw34 z
    calc B z (coordField4 3 z) (coordField4 3 z)
        = (pd [2, 3] w z.1 * B z (coordField4 3 z) (coordField4 3 z)) / pd [2, 3] w z.1 :=
            (mul_div_cancel_left₀ _ hw).symm
      _ = (pd [2, 3] w z.1 * B z (coordField4 2 z) (coordField4 2 z) +
            pd [3, 3] w z.1 * B z (coordField4 2 z) (coordField4 3 z) -
            pd [2, 2] w z.1 * B z (coordField4 3 z) (coordField4 2 z)) / pd [2, 3] w z.1 := by
            congr 1; linarith
      _ = _ := by
            rw [sub_div, add_div, mul_div_cancel_left₀ _ hw, mul_div_assoc, mul_div_assoc]
  exact ⟨hb11, hb12, hb13, hb21, hb31, hb33⟩

include hp in
/-- Theorem 3.1(x) (`main.tex` lines 331–338, symmetric case for `R`): for symmetric `(0, 2)`-tensor
fields `B`, `w₃₄ ≠ 0` alone is necessary and sufficient for `R`-compatibility. -/
theorem isCompatible04_prmMetric_riemann_iff_of_isSymm
    (B : (z : halfSpace4) → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z))
    (hB_symm : ∀ z : halfSpace4, (B z).IsSymm)
    (hw34 : ∀ z : halfSpace4, pd [2, 3] w z.1 ≠ 0) :
    IsCompatible04 (prmMetric w hw_smooth hw_indep_r p hp)
        (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) B ↔
      ∀ z : halfSpace4,
        let b := fun i j ↦ B z (coordField4 i z) (coordField4 j z)
        b 1 1 = 0 ∧ b 1 2 = 0 ∧ b 1 3 = 0 ∧ b 2 1 = 0 ∧ b 3 1 = 0 ∧
        b 3 3 = b 2 2 + pd [3, 3] w z.1 * b 2 3 / pd [2, 3] w z.1 -
          pd [2, 2] w z.1 * b 3 2 / pd [2, 3] w z.1 := by
  refine ⟨fun h z ↦ ?_,
    fun h ↦ isCompatible04_prmMetric_riemann_of_matrix w hw_smooth hw_indep_r p hp B hw34 h⟩
  have hz := (compat4_prm_iff_coord_lt w hw_smooth hw_indep_r p hp z _ (prmRiemannEntry w z.1)
    (fun i j l m ↦ riemannTensor04_prmMetric_eq w hw_smooth hw_indep_r p hp z i j l m)
    (fun i j l m ↦ by simp only [prmRiemannEntry_def]; ring) (B z)).mp
    (fun x₁ u x₂ x₃ ↦ (isCompatible04_iff _ _ _).mp h z x₁ u x₂ x₃)
  obtain ⟨⟨_, h34b11, _⟩, he1, _, he3, _, he5⟩ :=
    (compat4_riemann_coord_iff w p z (B z)).mp hz
  dsimp only at h34b11 he1 he3 he5
  have hb11 : B z (coordField4 1 z) (coordField4 1 z) = 0 :=
    (mul_eq_zero.mp h34b11).resolve_left (hw34 z)
  rw [hb11] at he1
  have h21_eq : B z (coordField4 2 z) (coordField4 1 z) =
      B z (coordField4 1 z) (coordField4 2 z) := (hB_symm z).eq _ _
  have h31_eq : B z (coordField4 3 z) (coordField4 1 z) =
      B z (coordField4 1 z) (coordField4 3 z) := (hB_symm z).eq _ _
  rw [h21_eq, h31_eq] at he3
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp
  have hsum_pos : pd [2, 2] w z.1 ^ 2 + pd [2, 3] w z.1 ^ 2 ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (hw34 z)))
  have he1' : pd [2, 2] w z.1 * B z (coordField4 1 z) (coordField4 2 z) +
      pd [2, 3] w z.1 * B z (coordField4 1 z) (coordField4 3 z) = 0 := by
    have hmul : p ^ 2 * (pd [2, 2] w z.1 * B z (coordField4 1 z) (coordField4 2 z) +
        pd [2, 3] w z.1 * B z (coordField4 1 z) (coordField4 3 z)) = 0 := by
      linear_combination he1
    exact (mul_eq_zero.mp hmul).resolve_left hp2
  have hb12 : B z (coordField4 1 z) (coordField4 2 z) = 0 := by
    have hmul : (pd [2, 2] w z.1 ^ 2 + pd [2, 3] w z.1 ^ 2) *
        B z (coordField4 1 z) (coordField4 2 z) = 0 := by
      linear_combination pd [2, 2] w z.1 * he1' + pd [2, 3] w z.1 * he3
    exact (mul_eq_zero.mp hmul).resolve_left hsum_pos
  have hb13 : B z (coordField4 1 z) (coordField4 3 z) = 0 := by
    have hmul : (pd [2, 2] w z.1 ^ 2 + pd [2, 3] w z.1 ^ 2) *
        B z (coordField4 1 z) (coordField4 3 z) = 0 := by
      linear_combination pd [2, 3] w z.1 * he1' - pd [2, 2] w z.1 * he3
    exact (mul_eq_zero.mp hmul).resolve_left hsum_pos
  have hb21 : B z (coordField4 2 z) (coordField4 1 z) = 0 := h21_eq.trans hb12
  have hb31 : B z (coordField4 3 z) (coordField4 1 z) = 0 := h31_eq.trans hb13
  have hb33 : B z (coordField4 3 z) (coordField4 3 z) =
      B z (coordField4 2 z) (coordField4 2 z) +
        pd [3, 3] w z.1 * B z (coordField4 2 z) (coordField4 3 z) / pd [2, 3] w z.1 -
        pd [2, 2] w z.1 * B z (coordField4 3 z) (coordField4 2 z) / pd [2, 3] w z.1 := by
    rw [hb21, hb31] at he5
    have hmul : p ^ 2 * (-pd [2, 3] w z.1 * B z (coordField4 2 z) (coordField4 2 z) -
        pd [3, 3] w z.1 * B z (coordField4 2 z) (coordField4 3 z) +
        pd [2, 2] w z.1 * B z (coordField4 3 z) (coordField4 2 z) +
        pd [2, 3] w z.1 * B z (coordField4 3 z) (coordField4 3 z)) = 0 := by
      linear_combination he5
    have hlin := (mul_eq_zero.mp hmul).resolve_left hp2
    have hw := hw34 z
    calc B z (coordField4 3 z) (coordField4 3 z)
        = (pd [2, 3] w z.1 * B z (coordField4 3 z) (coordField4 3 z)) / pd [2, 3] w z.1 :=
            (mul_div_cancel_left₀ _ hw).symm
      _ = (pd [2, 3] w z.1 * B z (coordField4 2 z) (coordField4 2 z) +
            pd [3, 3] w z.1 * B z (coordField4 2 z) (coordField4 3 z) -
            pd [2, 2] w z.1 * B z (coordField4 3 z) (coordField4 2 z)) / pd [2, 3] w z.1 := by
            congr 1; linarith
      _ = _ := by
            rw [sub_div, add_div, mul_div_cancel_left₀ _ hw, mul_div_assoc, mul_div_assoc]
  exact ⟨hb11, hb12, hb13, hb21, hb31, hb33⟩

private theorem prmCompatCoordSum_weyl_cases (z : halfSpace4)
    (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z)) (u : Fin 4) :
    (prmCompatCoordSum w p z (prmWeylEntry w z.1) B 0 1 2 u =
      let b := fun i j ↦ B (coordField4 i z) (coordField4 j z)
      let w33 := pd [2, 2] w z.1; let w34 := pd [2, 3] w z.1; let w44 := pd [3, 3] w z.1
      let x := z.1 2
      match u with
      | 0 => -(x / 4) * ((w33 - w44) * (b 1 2 * p ^ 2 + (2 * z.1 1 / x) * p ^ 2 * b 1 1) +
          2 * w34 * (b 1 3 * p ^ 2))
      | 1 => 0
      | 2 => -(x / 4) * ((w33 - w44) * b 1 1)
      | 3 => -(x / 2) * (w34 * b 1 1)) ∧
    (prmCompatCoordSum w p z (prmWeylEntry w z.1) B 0 1 3 u =
      let b := fun i j ↦ B (coordField4 i z) (coordField4 j z)
      let w33 := pd [2, 2] w z.1; let w34 := pd [2, 3] w z.1; let w44 := pd [3, 3] w z.1
      let x := z.1 2
      match u with
      | 0 => -(x / 4) * (2 * w34 * (b 1 2 * p ^ 2 + (2 * z.1 1 / x) * p ^ 2 * b 1 1) -
          (w33 - w44) * (b 1 3 * p ^ 2))
      | 1 => 0
      | 2 => -(x / 2) * (w34 * b 1 1)
      | 3 => (x / 4) * ((w33 - w44) * b 1 1)) ∧
    (prmCompatCoordSum w p z (prmWeylEntry w z.1) B 0 2 3 u =
      let b := fun i j ↦ B (coordField4 i z) (coordField4 j z)
      let w33 := pd [2, 2] w z.1; let w34 := pd [2, 3] w z.1; let w44 := pd [3, 3] w z.1
      let x := z.1 2
      match u with
      | 0 => (x / 4) * (p ^ 2 * (-2 * w34 * b 2 2 + (w33 - w44) * b 2 3 +
          (w33 - w44) * b 3 2 + 2 * w34 * b 3 3) -
          (2 * p ^ 2 * z.1 1 / x) * (2 * w34 * b 2 1 - (w33 - w44) * b 3 1))
      | 1 => 0
      | 2 => -(x / 4) * (2 * w34 * b 2 1 - (w33 - w44) * b 3 1)
      | 3 => -(x / 4) * (-(w33 - w44) * b 2 1 - 2 * w34 * b 3 1)) := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  refine ⟨?_, ?_, ?_⟩ <;> fin_cases u <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, prmCompatCoordSum, Fin.sum_univ_four,
      prmInvEntry_def, prmWeylEntry_def, prmWeylBasic_def, Fin.reduceEq, and_self, and_false,
      false_and, ↓reduceIte]
     field_simp [hx0]; ring)

private theorem prmCompatCoordSum_weyl_123 (z : halfSpace4)
    (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z)) (u : Fin 4) :
    prmCompatCoordSum w p z (prmWeylEntry w z.1) B 1 2 3 u = 0 := by
  simp only [prmCompatCoordSum]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
  have h1 := prmWeylEntry_zero_of w z.1 (i := 2) (j := 3) (l := u) (m := k)
    (Or.inl ⟨by decide, by decide⟩)
  have h2 := prmWeylEntry_zero_of w z.1 (i := 3) (j := 1) (l := u) (m := k)
    (Or.inl ⟨by decide, by decide⟩)
  have h3 := prmWeylEntry_zero_of w z.1 (i := 1) (j := 2) (l := u) (m := k)
    (Or.inl ⟨by decide, by decide⟩)
  rw [h1, h2, h3]; ring

private theorem compat4_weyl_coord_iff (z : halfSpace4)
    (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z)) :
    (∀ a b c u : Fin 4, a < b → b < c →
      prmCompatCoordSum w p z (prmWeylEntry w z.1) B a b c u = 0) ↔
    let e := fun i ↦ coordField4 i z
    let b := fun i j ↦ B (e i) (e j)
    let w33 := pd [2, 2] w z.1; let w34 := pd [2, 3] w z.1; let w44 := pd [3, 3] w z.1
    ((w33 - w44) * b 1 1 = 0 ∧ w34 * b 1 1 = 0) ∧
    ((w33 - w44) * (b 1 2 * p ^ 2 + (2 * z.1 1 / z.1 2) * p ^ 2 * b 1 1) +
      2 * w34 * (b 1 3 * p ^ 2) = 0) ∧
    (2 * w34 * (b 1 2 * p ^ 2 + (2 * z.1 1 / z.1 2) * p ^ 2 * b 1 1) -
      (w33 - w44) * (b 1 3 * p ^ 2) = 0) ∧
    (2 * w34 * b 2 1 - (w33 - w44) * b 3 1 = 0) ∧
    (-(w33 - w44) * b 2 1 - 2 * w34 * b 3 1 = 0) ∧
    (p ^ 2 * (-2 * w34 * b 2 2 + (w33 - w44) * b 2 3 +
        (w33 - w44) * b 3 2 + 2 * w34 * b 3 3) -
      (2 * p ^ 2 * z.1 1 / z.1 2) * (2 * w34 * b 2 1 - (w33 - w44) * b 3 1) = 0) := by
  have hx0 := halfSpace4_x_ne_zero z
  have hx2 : z.1 2 / 2 ≠ 0 := div_ne_zero hx0 two_ne_zero
  have hx4 : z.1 2 / 4 ≠ 0 := div_ne_zero hx0 (by norm_num)
  have hnx2 : -(z.1 2 / 2) ≠ 0 := neg_ne_zero.mpr hx2
  have hnx4 : -(z.1 2 / 4) ≠ 0 := neg_ne_zero.mpr hx4
  constructor
  · intro hab_lt
    obtain ⟨h012_0, h012_2, h012_3, h013_0, _, h023_0, h023_2, h023_3⟩ :=
      compat4_lt_unfold _ hab_lt
    rw [(prmCompatCoordSum_weyl_cases w p z B 2).1] at h012_2
    rw [(prmCompatCoordSum_weyl_cases w p z B 3).1] at h012_3
    rw [(prmCompatCoordSum_weyl_cases w p z B 0).1] at h012_0
    rw [(prmCompatCoordSum_weyl_cases w p z B 0).2.1] at h013_0
    rw [(prmCompatCoordSum_weyl_cases w p z B 2).2.2] at h023_2
    rw [(prmCompatCoordSum_weyl_cases w p z B 3).2.2] at h023_3
    rw [(prmCompatCoordSum_weyl_cases w p z B 0).2.2] at h023_0
    exact ⟨⟨(mul_eq_zero.mp h012_2).resolve_left hnx4,
        (mul_eq_zero.mp h012_3).resolve_left hnx2⟩,
      (mul_eq_zero.mp h012_0).resolve_left hnx4,
      (mul_eq_zero.mp h013_0).resolve_left hnx4,
      (mul_eq_zero.mp h023_2).resolve_left hnx4,
      (mul_eq_zero.mp h023_3).resolve_left hnx4,
      (mul_eq_zero.mp h023_0).resolve_left hx4⟩
  · rintro ⟨⟨he0, he0b⟩, he1, he2, he3, he4, he5⟩ a b c u hab hbc
    dsimp only at he0 he0b he1 he2 he3 he4 he5
    revert u
    refine forall_fin4_lt3 (fun a b c ↦ ∀ u,
      prmCompatCoordSum w p z (prmWeylEntry w z.1) B a b c u = 0) ?_ ?_ ?_ ?_ a b c hab hbc
    · intro u; obtain ⟨h012, _, _⟩ := prmCompatCoordSum_weyl_cases w p z B u
      rw [h012]; fin_cases u
      · dsimp only; rw [he1, mul_zero]
      · rfl
      · dsimp only; rw [he0, mul_zero]
      · dsimp only; rw [he0b, mul_zero]
    · intro u; obtain ⟨_, h013, _⟩ := prmCompatCoordSum_weyl_cases w p z B u
      rw [h013]; fin_cases u
      · dsimp only; rw [he2, mul_zero]
      · rfl
      · dsimp only; rw [he0b, mul_zero]
      · dsimp only; rw [he0, mul_zero]
    · intro u; obtain ⟨_, _, h023⟩ := prmCompatCoordSum_weyl_cases w p z B u
      rw [h023]; fin_cases u
      · dsimp only; rw [he5, mul_zero]
      · rfl
      · dsimp only; rw [he3, mul_zero]
      · dsimp only; rw [he4, mul_zero]
    · intro u; exact prmCompatCoordSum_weyl_123 w p z B u

include hp in
/-- Theorem 3.1(x) (`main.tex` lines 340–347, `C`-compatibility): whenever `w₄₄ - w₃₃ ≠ 0`
everywhere, a `(0, 2)`-tensor field `B` is `C`-compatible iff it has the matrix form on lines
341–347. -/
theorem isCompatible04_prmMetric_conformal_iff
    (B : (z : halfSpace4) → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z))
    (hdiff : ∀ z : halfSpace4, pd [3, 3] w z.1 - pd [2, 2] w z.1 ≠ 0) :
    IsCompatible04 (prmMetric w hw_smooth hw_indep_r p hp)
        (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) B ↔
      ∀ z : halfSpace4,
        let b := fun i j ↦ B z (coordField4 i z) (coordField4 j z)
        let d := pd [3, 3] w z.1 - pd [2, 2] w z.1
        b 1 1 = 0 ∧ b 1 2 = 0 ∧ b 1 3 = 0 ∧ b 2 1 = 0 ∧ b 3 1 = 0 ∧
        b 3 2 = -(2 * pd [2, 3] w z.1 * b 2 2 / d) - b 2 3 +
          2 * pd [2, 3] w z.1 * b 3 3 / d := by
  constructor
  · intro h z
    have hz := (compat4_prm_iff_coord_lt w hw_smooth hw_indep_r p hp z _ (prmWeylEntry w z.1)
      (fun i j l m ↦ conformalCurvature04_prmMetric_eq w hw_smooth hw_indep_r p hp z i j l m)
      (fun i j l m ↦ by simp only [prmWeylEntry_def]; ring) (B z)).mp
      (fun x₁ u x₂ x₃ ↦ (isCompatible04_iff _ _ _).mp h z x₁ u x₂ x₃)
    obtain ⟨⟨hdb11, _⟩, he1, he2, he3, he4, he5⟩ := (compat4_weyl_coord_iff w p z (B z)).mp hz
    dsimp only at hdb11 he1 he2 he3 he4 he5
    have hd : pd [3, 3] w z.1 - pd [2, 2] w z.1 ≠ 0 := hdiff z
    have hd' : pd [2, 2] w z.1 - pd [3, 3] w z.1 ≠ 0 := fun h0 ↦ hd (by linarith)
    have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp
    have hb11 : B z (coordField4 1 z) (coordField4 1 z) = 0 :=
      (mul_eq_zero.mp hdb11).resolve_left hd'
    rw [hb11] at he1 he2
    have hpos : (pd [3, 3] w z.1 - pd [2, 2] w z.1) ^ 2 + 4 * pd [2, 3] w z.1 ^ 2 ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hd) (by positivity))
    have he1' : -(pd [3, 3] w z.1 - pd [2, 2] w z.1) * B z (coordField4 1 z) (coordField4 2 z) +
        2 * pd [2, 3] w z.1 * B z (coordField4 1 z) (coordField4 3 z) = 0 := by
      have hmul : p ^ 2 * (-(pd [3, 3] w z.1 - pd [2, 2] w z.1) *
          B z (coordField4 1 z) (coordField4 2 z) +
          2 * pd [2, 3] w z.1 * B z (coordField4 1 z) (coordField4 3 z)) = 0 := by
        linear_combination he1
      exact (mul_eq_zero.mp hmul).resolve_left hp2
    have he2' : 2 * pd [2, 3] w z.1 * B z (coordField4 1 z) (coordField4 2 z) +
        (pd [3, 3] w z.1 - pd [2, 2] w z.1) * B z (coordField4 1 z) (coordField4 3 z) = 0 := by
      have hmul : p ^ 2 * (2 * pd [2, 3] w z.1 * B z (coordField4 1 z) (coordField4 2 z) +
          (pd [3, 3] w z.1 - pd [2, 2] w z.1) *
            B z (coordField4 1 z) (coordField4 3 z)) = 0 := by
        linear_combination he2
      exact (mul_eq_zero.mp hmul).resolve_left hp2
    have hb12 : B z (coordField4 1 z) (coordField4 2 z) = 0 := by
      have hmul : ((pd [3, 3] w z.1 - pd [2, 2] w z.1) ^ 2 + 4 * pd [2, 3] w z.1 ^ 2) *
          B z (coordField4 1 z) (coordField4 2 z) = 0 := by
        linear_combination -(pd [3, 3] w z.1 - pd [2, 2] w z.1) * he1' + 2 * pd [2, 3] w z.1 * he2'
      exact (mul_eq_zero.mp hmul).resolve_left hpos
    have hb13 : B z (coordField4 1 z) (coordField4 3 z) = 0 := by
      have hmul : ((pd [3, 3] w z.1 - pd [2, 2] w z.1) ^ 2 + 4 * pd [2, 3] w z.1 ^ 2) *
          B z (coordField4 1 z) (coordField4 3 z) = 0 := by
        linear_combination 2 * pd [2, 3] w z.1 * he1' + (pd [3, 3] w z.1 - pd [2, 2] w z.1) * he2'
      exact (mul_eq_zero.mp hmul).resolve_left hpos
    have hb21 : B z (coordField4 2 z) (coordField4 1 z) = 0 := by
      have hmul : ((pd [3, 3] w z.1 - pd [2, 2] w z.1) ^ 2 + 4 * pd [2, 3] w z.1 ^ 2) *
          B z (coordField4 2 z) (coordField4 1 z) = 0 := by
        linear_combination 2 * pd [2, 3] w z.1 * he3 + (pd [3, 3] w z.1 - pd [2, 2] w z.1) * he4
      exact (mul_eq_zero.mp hmul).resolve_left hpos
    have hb31 : B z (coordField4 3 z) (coordField4 1 z) = 0 := by
      have hmul : ((pd [3, 3] w z.1 - pd [2, 2] w z.1) ^ 2 + 4 * pd [2, 3] w z.1 ^ 2) *
          B z (coordField4 3 z) (coordField4 1 z) = 0 := by
        linear_combination (pd [3, 3] w z.1 - pd [2, 2] w z.1) * he3 - 2 * pd [2, 3] w z.1 * he4
      exact (mul_eq_zero.mp hmul).resolve_left hpos
    have hb32 : B z (coordField4 3 z) (coordField4 2 z) =
        -(2 * pd [2, 3] w z.1 * B z (coordField4 2 z) (coordField4 2 z) /
          (pd [3, 3] w z.1 - pd [2, 2] w z.1)) -
        B z (coordField4 2 z) (coordField4 3 z) +
        2 * pd [2, 3] w z.1 * B z (coordField4 3 z) (coordField4 3 z) /
          (pd [3, 3] w z.1 - pd [2, 2] w z.1) := by
      rw [he3] at he5
      have hmul : p ^ 2 * (-2 * pd [2, 3] w z.1 * B z (coordField4 2 z) (coordField4 2 z) -
          (pd [3, 3] w z.1 - pd [2, 2] w z.1) * B z (coordField4 2 z) (coordField4 3 z) -
          (pd [3, 3] w z.1 - pd [2, 2] w z.1) * B z (coordField4 3 z) (coordField4 2 z) +
          2 * pd [2, 3] w z.1 * B z (coordField4 3 z) (coordField4 3 z)) = 0 := by
        linear_combination he5
      have hlin := (mul_eq_zero.mp hmul).resolve_left hp2
      let d := pd [3, 3] w z.1 - pd [2, 2] w z.1
      calc B z (coordField4 3 z) (coordField4 2 z)
          = (d * B z (coordField4 3 z) (coordField4 2 z)) / d :=
              (mul_div_cancel_left₀ _ hd).symm
        _ = (-(2 * pd [2, 3] w z.1 * B z (coordField4 2 z) (coordField4 2 z)) -
              d * B z (coordField4 2 z) (coordField4 3 z) +
              2 * pd [2, 3] w z.1 * B z (coordField4 3 z) (coordField4 3 z)) / d := by
              congr 1; dsimp [d]; linarith
        _ = _ := by
              rw [add_div, sub_div, neg_div, mul_div_cancel_left₀ _ hd]
    exact ⟨hb11, hb12, hb13, hb21, hb31, hb32⟩
  · intro h
    rw [isCompatible04_iff]; intro z
    refine (compat4_prm_iff_coord_lt w hw_smooth hw_indep_r p hp z _ (prmWeylEntry w z.1)
      (fun i j l m ↦ conformalCurvature04_prmMetric_eq w hw_smooth hw_indep_r p hp z i j l m)
      (fun i j l m ↦ by simp only [prmWeylEntry_def]; ring) (B z)).mpr ?_
    rw [compat4_weyl_coord_iff]
    have hd : pd [3, 3] w z.1 - pd [2, 2] w z.1 ≠ 0 := hdiff z
    obtain ⟨h11, h12, h13, h21, h31, h32⟩ := h z
    dsimp only at h11 h12 h13 h21 h31 h32 ⊢
    refine ⟨⟨by rw [h11, mul_zero], by rw [h11, mul_zero]⟩, ?_, ?_,
      by rw [h21, h31]; ring, by rw [h21, h31]; ring, ?_⟩
    · rw [h11, h12, h13]; ring
    · rw [h11, h12, h13]; ring
    · rw [h21, h31, h32]; field_simp [hd]; ring

private theorem prmCompatCoordSum_projective_cases (z : halfSpace4)
    (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z)) (u : Fin 4) :
    (prmCompatCoordSum w p z (prmProjectiveEntry w p z.1) B 0 1 2 u =
      let b := fun i j ↦ B (coordField4 i z) (coordField4 j z)
      let w33 := pd [2, 2] w z.1; let w34 := pd [2, 3] w z.1; let w44 := pd [3, 3] w z.1
      let x := z.1 2; let r := z.1 1
      match u with
      | 0 => -(x * p ^ 2 / 6) * ((w33 + w44) * b 2 1 + (2 * w33 - w44) * b 1 2 +
          3 * w34 * b 1 3 + (6 * r / x) * w33 * b 1 1)
      | 1 => 0
      | 2 => -(x / 2) * (w33 * b 1 1)
      | 3 => -(x / 2) * (w34 * b 1 1)) ∧
    (prmCompatCoordSum w p z (prmProjectiveEntry w p z.1) B 0 1 3 u =
      let b := fun i j ↦ B (coordField4 i z) (coordField4 j z)
      let w33 := pd [2, 2] w z.1; let w34 := pd [2, 3] w z.1; let w44 := pd [3, 3] w z.1
      let x := z.1 2; let r := z.1 1
      match u with
      | 0 => -(x * p ^ 2 / 6) * ((w33 + w44) * b 3 1 + 3 * w34 * b 1 2 -
          (w33 - 2 * w44) * b 1 3 + (6 * r / x) * w34 * b 1 1)
      | 1 => 0
      | 2 => -(x / 2) * (w34 * b 1 1)
      | 3 => -(x / 2) * (w44 * b 1 1)) ∧
    (prmCompatCoordSum w p z (prmProjectiveEntry w p z.1) B 0 2 3 u =
      let b := fun i j ↦ B (coordField4 i z) (coordField4 j z)
      let w33 := pd [2, 2] w z.1; let w34 := pd [2, 3] w z.1; let w44 := pd [3, 3] w z.1
      let x := z.1 2; let r := z.1 1
      match u with
      | 0 => (x * p ^ 2 / 6) * (-3 * w34 * b 2 2 + (w33 - 2 * w44) * b 2 3 +
          (2 * w33 - w44) * b 3 2 + 3 * w34 * b 3 3) -
          p ^ 2 * r * (w34 * b 2 1 - w33 * b 3 1)
      | 1 => 0
      | 2 => -(x / 2) * (w34 * b 2 1 - w33 * b 3 1)
      | 3 => -(x / 2) * (w44 * b 2 1 - w34 * b 3 1)) := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  refine ⟨?_, ?_, ?_⟩ <;> fin_cases u <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, prmCompatCoordSum, Fin.sum_univ_four,
      prmInvEntry_def, prmProjectiveEntry_def, prmProjectiveBasic_def, Fin.reduceEq, ↓reduceIte]
     field_simp [hx0]; ring)

private theorem prmCompatCoordSum_projective_123 (z : halfSpace4)
    (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z)) (u : Fin 4) :
    prmCompatCoordSum w p z (prmProjectiveEntry w p z.1) B 1 2 3 u = 0 := by
  have hP0 : ∀ a b c d : Fin 4, a ≠ 0 → b ≠ 0 → prmProjectiveEntry w p z.1 a b c d = 0 :=
    fun a b c d ha hb ↦ by simp [prmProjectiveEntry_def, prmProjectiveBasic_def, ha, hb]
  simp only [prmCompatCoordSum]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
  rw [hP0 2 3 u k (by decide) (by decide), hP0 3 1 u k (by decide) (by decide),
    hP0 1 2 u k (by decide) (by decide)]
  ring

include hp in
private theorem compat4_projective_coord_iff (z : halfSpace4)
    (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z)) :
    (∀ a b c u : Fin 4, a < b → b < c →
      prmCompatCoordSum w p z (prmProjectiveEntry w p z.1) B a b c u = 0) ↔
    let e := fun i ↦ coordField4 i z
    let b := fun i j ↦ B (e i) (e j)
    let w33 := pd [2, 2] w z.1; let w34 := pd [2, 3] w z.1; let w44 := pd [3, 3] w z.1
    (w33 * b 1 1 = 0 ∧ w34 * b 1 1 = 0 ∧ w44 * b 1 1 = 0) ∧
    (w34 * b 2 1 - w33 * b 3 1 = 0) ∧
    (w44 * b 2 1 - w34 * b 3 1 = 0) ∧
    ((w33 + w44) * b 2 1 + (2 * w33 - w44) * b 1 2 + 3 * w34 * b 1 3 +
      (6 * z.1 1 / z.1 2) * w33 * b 1 1 = 0) ∧
    ((w33 + w44) * b 3 1 + 3 * w34 * b 1 2 - (w33 - 2 * w44) * b 1 3 +
      (6 * z.1 1 / z.1 2) * w34 * b 1 1 = 0) ∧
    (-3 * w34 * b 2 2 + (w33 - 2 * w44) * b 2 3 +
      (2 * w33 - w44) * b 3 2 + 3 * w34 * b 3 3 = 0) := by
  have hx0 := halfSpace4_x_ne_zero z
  have hx2 : z.1 2 / 2 ≠ 0 := div_ne_zero hx0 two_ne_zero
  have hnx2 : -(z.1 2 / 2) ≠ 0 := neg_ne_zero.mpr hx2
  have hxp : z.1 2 * p ^ 2 / 6 ≠ 0 :=
    div_ne_zero (mul_ne_zero hx0 (pow_ne_zero 2 hp)) (by norm_num)
  have hnxp : -(z.1 2 * p ^ 2 / 6) ≠ 0 := neg_ne_zero.mpr hxp
  constructor
  · intro hab_lt
    obtain ⟨h012_0, h012_2, h012_3, h013_0, h013_3, h023_0, h023_2, h023_3⟩ :=
      compat4_lt_unfold _ hab_lt
    rw [(prmCompatCoordSum_projective_cases w p z B 2).1] at h012_2
    rw [(prmCompatCoordSum_projective_cases w p z B 3).1] at h012_3
    rw [(prmCompatCoordSum_projective_cases w p z B 3).2.1] at h013_3
    rw [(prmCompatCoordSum_projective_cases w p z B 0).1] at h012_0
    rw [(prmCompatCoordSum_projective_cases w p z B 0).2.1] at h013_0
    rw [(prmCompatCoordSum_projective_cases w p z B 2).2.2] at h023_2
    rw [(prmCompatCoordSum_projective_cases w p z B 3).2.2] at h023_3
    rw [(prmCompatCoordSum_projective_cases w p z B 0).2.2] at h023_0
    have he3 : pd [2, 3] w z.1 * B (coordField4 2 z) (coordField4 1 z) -
        pd [2, 2] w z.1 * B (coordField4 3 z) (coordField4 1 z) = 0 :=
      (mul_eq_zero.mp h023_2).resolve_left hnx2
    have he5_mul : (z.1 2 * p ^ 2 / 6) *
        (-3 * pd [2, 3] w z.1 * B (coordField4 2 z) (coordField4 2 z) +
          (pd [2, 2] w z.1 - 2 * pd [3, 3] w z.1) * B (coordField4 2 z) (coordField4 3 z) +
          (2 * pd [2, 2] w z.1 - pd [3, 3] w z.1) * B (coordField4 3 z) (coordField4 2 z) +
          3 * pd [2, 3] w z.1 * B (coordField4 3 z) (coordField4 3 z)) = 0 := by
      dsimp only at he3 h023_0
      rw [he3, mul_zero, sub_zero] at h023_0
      exact h023_0
    exact ⟨⟨(mul_eq_zero.mp h012_2).resolve_left hnx2,
        (mul_eq_zero.mp h012_3).resolve_left hnx2,
        (mul_eq_zero.mp h013_3).resolve_left hnx2⟩,
      he3,
      (mul_eq_zero.mp h023_3).resolve_left hnx2,
      (mul_eq_zero.mp h012_0).resolve_left hnxp,
      (mul_eq_zero.mp h013_0).resolve_left hnxp,
      (mul_eq_zero.mp he5_mul).resolve_left hxp⟩
  · rintro ⟨⟨he0, he0b, he0c⟩, he3, he4, he1, he2, he5⟩ a b c u hab hbc
    dsimp only at he0 he0b he0c he3 he4 he1 he2 he5
    revert u
    refine forall_fin4_lt3 (fun a b c ↦ ∀ u,
      prmCompatCoordSum w p z (prmProjectiveEntry w p z.1) B a b c u = 0) ?_ ?_ ?_ ?_ a b c hab hbc
    · intro u; obtain ⟨h012, _, _⟩ := prmCompatCoordSum_projective_cases w p z B u
      rw [h012]; fin_cases u
      · dsimp only; rw [he1, mul_zero]
      · rfl
      · dsimp only; rw [he0, mul_zero]
      · dsimp only; rw [he0b, mul_zero]
    · intro u; obtain ⟨_, h013, _⟩ := prmCompatCoordSum_projective_cases w p z B u
      rw [h013]; fin_cases u
      · dsimp only; rw [he2, mul_zero]
      · rfl
      · dsimp only; rw [he0b, mul_zero]
      · dsimp only; rw [he0c, mul_zero]
    · intro u; obtain ⟨_, _, h023⟩ := prmCompatCoordSum_projective_cases w p z B u
      rw [h023]; fin_cases u
      · dsimp only; rw [he5, he3]; ring
      · rfl
      · dsimp only; rw [he3, mul_zero]
      · dsimp only; rw [he4, mul_zero]
    · intro u; exact prmCompatCoordSum_projective_123 w p z B u

include hp in
/-- Theorem 3.1(x) (`main.tex` lines 349–356, sufficiency for `P`): any `(0, 2)`-tensor field `B`
having the matrix form on lines 350–356 is `P`-compatible (`IsCompatible04`) wherever `w₃₄ ≠ 0`. -/
theorem isCompatible04_prmMetric_projective_of_matrix
    (B : (z : halfSpace4) → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z))
    (hw34 : ∀ z : halfSpace4, pd [2, 3] w z.1 ≠ 0)
    (hmat : ∀ z : halfSpace4,
      let b := fun i j ↦ B z (coordField4 i z) (coordField4 j z)
      b 1 1 = 0 ∧ b 1 2 = 0 ∧ b 1 3 = 0 ∧ b 2 1 = 0 ∧ b 3 1 = 0 ∧
      b 2 2 = -((2 * pd [3, 3] w z.1 - pd [2, 2] w z.1) * b 2 3 / (3 * pd [2, 3] w z.1)) -
        (pd [3, 3] w z.1 - 2 * pd [2, 2] w z.1) * b 3 2 / (3 * pd [2, 3] w z.1) + b 3 3) :
    IsCompatible04 (prmMetric w hw_smooth hw_indep_r p hp)
      (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) B := by
  rw [isCompatible04_iff]; intro z
  refine (compat4_prm_iff_coord_lt w hw_smooth hw_indep_r p hp z _ (prmProjectiveEntry w p z.1)
    (fun i j l m ↦ projectiveCurvature04_prmMetric_eq w hw_smooth hw_indep_r p hp z i j l m)
    (fun i j l m ↦ by simp only [prmProjectiveEntry_def]; ring) (B z)).mpr ?_
  rw [compat4_projective_coord_iff w p hp z (B z)]
  have hw := hw34 z
  obtain ⟨h11, h12, h13, h21, h31, h22⟩ := hmat z
  dsimp only at h11 h12 h13 h21 h31 h22 ⊢
  refine ⟨⟨by rw [h11, mul_zero], by rw [h11, mul_zero], by rw [h11, mul_zero]⟩,
    by rw [h21, h31]; ring, by rw [h21, h31]; ring, ?_, ?_, ?_⟩
  · rw [h11, h12, h13, h21]; ring
  · rw [h11, h12, h13, h31]; ring
  · rw [h22]; field_simp [hw]; ring

include hp in
/-- Theorem 3.1(x) (`main.tex` lines 349–356, characterization for `P`): under `w₃₄ ≠ 0`,
`w₃₃ w₄₄ - w₃₄² ≠ 0`, and `(2 w₃₃ - w₄₄)(w₃₃ - 2 w₄₄) + 9 w₃₄² ≠ 0`, a `(0, 2)`-tensor field `B`
is `P`-compatible (`IsCompatible04`) iff it has the matrix form on lines 350–356. -/
theorem isCompatible04_prmMetric_projective_iff
    (B : (z : halfSpace4) → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z))
    (hw34 : ∀ z : halfSpace4, pd [2, 3] w z.1 ≠ 0)
    (hdet1 : ∀ z : halfSpace4, pd [2, 2] w z.1 * pd [3, 3] w z.1 - pd [2, 3] w z.1 ^ 2 ≠ 0)
    (hdet2 : ∀ z : halfSpace4,
      (2 * pd [2, 2] w z.1 - pd [3, 3] w z.1) * (pd [2, 2] w z.1 - 2 * pd [3, 3] w z.1) +
        9 * pd [2, 3] w z.1 ^ 2 ≠ 0) :
    IsCompatible04 (prmMetric w hw_smooth hw_indep_r p hp)
        (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) B ↔
      ∀ z : halfSpace4,
        let b := fun i j ↦ B z (coordField4 i z) (coordField4 j z)
        b 1 1 = 0 ∧ b 1 2 = 0 ∧ b 1 3 = 0 ∧ b 2 1 = 0 ∧ b 3 1 = 0 ∧
        b 2 2 = -((2 * pd [3, 3] w z.1 - pd [2, 2] w z.1) * b 2 3 / (3 * pd [2, 3] w z.1)) -
          (pd [3, 3] w z.1 - 2 * pd [2, 2] w z.1) * b 3 2 / (3 * pd [2, 3] w z.1) + b 3 3 := by
  refine ⟨fun h z ↦ ?_,
    fun h ↦ isCompatible04_prmMetric_projective_of_matrix w hw_smooth hw_indep_r p hp B hw34 h⟩
  have hz := (compat4_prm_iff_coord_lt w hw_smooth hw_indep_r p hp z _ (prmProjectiveEntry w p z.1)
    (fun i j l m ↦ projectiveCurvature04_prmMetric_eq w hw_smooth hw_indep_r p hp z i j l m)
    (fun i j l m ↦ by simp only [prmProjectiveEntry_def]; ring) (B z)).mp
    (fun x₁ u x₂ x₃ ↦ (isCompatible04_iff _ _ _).mp h z x₁ u x₂ x₃)
  obtain ⟨⟨_, h34b11, _⟩, he3, he4, he1, he2, he5⟩ :=
    (compat4_projective_coord_iff w p hp z (B z)).mp hz
  dsimp only at h34b11 he3 he4 he1 he2 he5
  have hb11 : B z (coordField4 1 z) (coordField4 1 z) = 0 :=
    (mul_eq_zero.mp h34b11).resolve_left (hw34 z)
  have hd1 := hdet1 z
  have hd2 := hdet2 z
  have hb21 : B z (coordField4 2 z) (coordField4 1 z) = 0 := by
    have hmul : (pd [2, 2] w z.1 * pd [3, 3] w z.1 - pd [2, 3] w z.1 ^ 2) *
        B z (coordField4 2 z) (coordField4 1 z) = 0 := by
      linear_combination -pd [2, 3] w z.1 * he3 + pd [2, 2] w z.1 * he4
    exact (mul_eq_zero.mp hmul).resolve_left hd1
  have hb31 : B z (coordField4 3 z) (coordField4 1 z) = 0 := by
    have hmul : (pd [2, 2] w z.1 * pd [3, 3] w z.1 - pd [2, 3] w z.1 ^ 2) *
        B z (coordField4 3 z) (coordField4 1 z) = 0 := by
      linear_combination -pd [3, 3] w z.1 * he3 + pd [2, 3] w z.1 * he4
    exact (mul_eq_zero.mp hmul).resolve_left hd1
  rw [hb11, hb21] at he1
  rw [hb11, hb31] at he2
  have hb12 : B z (coordField4 1 z) (coordField4 2 z) = 0 := by
    have hmul : ((2 * pd [2, 2] w z.1 - pd [3, 3] w z.1) *
          (pd [2, 2] w z.1 - 2 * pd [3, 3] w z.1) + 9 * pd [2, 3] w z.1 ^ 2) *
        B z (coordField4 1 z) (coordField4 2 z) = 0 := by
      linear_combination (pd [2, 2] w z.1 - 2 * pd [3, 3] w z.1) * he1 + 3 * pd [2, 3] w z.1 * he2
    exact (mul_eq_zero.mp hmul).resolve_left hd2
  have hb13 : B z (coordField4 1 z) (coordField4 3 z) = 0 := by
    have hmul : ((2 * pd [2, 2] w z.1 - pd [3, 3] w z.1) *
          (pd [2, 2] w z.1 - 2 * pd [3, 3] w z.1) + 9 * pd [2, 3] w z.1 ^ 2) *
        B z (coordField4 1 z) (coordField4 3 z) = 0 := by
      linear_combination 3 * pd [2, 3] w z.1 * he1 - (2 * pd [2, 2] w z.1 - pd [3, 3] w z.1) * he2
    exact (mul_eq_zero.mp hmul).resolve_left hd2
  have hb22 : B z (coordField4 2 z) (coordField4 2 z) =
      -((2 * pd [3, 3] w z.1 - pd [2, 2] w z.1) * B z (coordField4 2 z) (coordField4 3 z) /
        (3 * pd [2, 3] w z.1)) -
      (pd [3, 3] w z.1 - 2 * pd [2, 2] w z.1) * B z (coordField4 3 z) (coordField4 2 z) /
        (3 * pd [2, 3] w z.1) +
      B z (coordField4 3 z) (coordField4 3 z) := by
    have hw3 : 3 * pd [2, 3] w z.1 ≠ 0 := mul_ne_zero (by norm_num) (hw34 z)
    calc B z (coordField4 2 z) (coordField4 2 z)
        = (3 * pd [2, 3] w z.1 * B z (coordField4 2 z) (coordField4 2 z)) /
            (3 * pd [2, 3] w z.1) := (mul_div_cancel_left₀ _ hw3).symm
      _ = (-((2 * pd [3, 3] w z.1 - pd [2, 2] w z.1) * B z (coordField4 2 z) (coordField4 3 z)) -
            (pd [3, 3] w z.1 - 2 * pd [2, 2] w z.1) * B z (coordField4 3 z) (coordField4 2 z) +
            3 * pd [2, 3] w z.1 * B z (coordField4 3 z) (coordField4 3 z)) /
            (3 * pd [2, 3] w z.1) := by
            congr 1; linarith
      _ = _ := by
            rw [add_div, sub_div, neg_div, mul_div_cancel_left₀ _ hw3]
  exact ⟨hb11, hb12, hb13, hb21, hb31, hb22⟩

include hp in
/-- Theorem 3.1(x) (`main.tex` lines 349–356, symmetric case for `P`): for symmetric `(0, 2)`-tensor
fields `B`, `w₃₄ ≠ 0` alone is necessary and sufficient for `P`-compatibility (`IsCompatible04`). -/
theorem isCompatible04_prmMetric_projective_iff_of_isSymm
    (B : (z : halfSpace4) → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z))
    (hB_symm : ∀ z : halfSpace4, (B z).IsSymm)
    (hw34 : ∀ z : halfSpace4, pd [2, 3] w z.1 ≠ 0) :
    IsCompatible04 (prmMetric w hw_smooth hw_indep_r p hp)
        (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) B ↔
      ∀ z : halfSpace4,
        let b := fun i j ↦ B z (coordField4 i z) (coordField4 j z)
        b 1 1 = 0 ∧ b 1 2 = 0 ∧ b 1 3 = 0 ∧ b 2 1 = 0 ∧ b 3 1 = 0 ∧
        b 2 2 = -((2 * pd [3, 3] w z.1 - pd [2, 2] w z.1) * b 2 3 / (3 * pd [2, 3] w z.1)) -
          (pd [3, 3] w z.1 - 2 * pd [2, 2] w z.1) * b 3 2 / (3 * pd [2, 3] w z.1) + b 3 3 := by
  refine ⟨fun h z ↦ ?_,
    fun h ↦ isCompatible04_prmMetric_projective_of_matrix w hw_smooth hw_indep_r p hp B hw34 h⟩
  have hz := (compat4_prm_iff_coord_lt w hw_smooth hw_indep_r p hp z _ (prmProjectiveEntry w p z.1)
    (fun i j l m ↦ projectiveCurvature04_prmMetric_eq w hw_smooth hw_indep_r p hp z i j l m)
    (fun i j l m ↦ by simp only [prmProjectiveEntry_def]; ring) (B z)).mp
    (fun x₁ u x₂ x₃ ↦ (isCompatible04_iff _ _ _).mp h z x₁ u x₂ x₃)
  obtain ⟨⟨_, h34b11, _⟩, he3, _, he1, _, he5⟩ :=
    (compat4_projective_coord_iff w p hp z (B z)).mp hz
  dsimp only at h34b11 he3 he1 he5
  have hb11 : B z (coordField4 1 z) (coordField4 1 z) = 0 :=
    (mul_eq_zero.mp h34b11).resolve_left (hw34 z)
  have h21_eq : B z (coordField4 2 z) (coordField4 1 z) =
      B z (coordField4 1 z) (coordField4 2 z) := (hB_symm z).eq _ _
  have h31_eq : B z (coordField4 3 z) (coordField4 1 z) =
      B z (coordField4 1 z) (coordField4 3 z) := (hB_symm z).eq _ _
  rw [h21_eq, h31_eq] at he3
  rw [hb11, h21_eq] at he1
  have he1' : pd [2, 2] w z.1 * B z (coordField4 1 z) (coordField4 2 z) +
      pd [2, 3] w z.1 * B z (coordField4 1 z) (coordField4 3 z) = 0 := by
    have hmul : 3 * (pd [2, 2] w z.1 * B z (coordField4 1 z) (coordField4 2 z) +
        pd [2, 3] w z.1 * B z (coordField4 1 z) (coordField4 3 z)) = 0 := by
      linear_combination he1
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have hsum_pos : pd [2, 2] w z.1 ^ 2 + pd [2, 3] w z.1 ^ 2 ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (hw34 z)))
  have hb12 : B z (coordField4 1 z) (coordField4 2 z) = 0 := by
    have hmul : (pd [2, 2] w z.1 ^ 2 + pd [2, 3] w z.1 ^ 2) *
        B z (coordField4 1 z) (coordField4 2 z) = 0 := by
      linear_combination pd [2, 2] w z.1 * he1' + pd [2, 3] w z.1 * he3
    exact (mul_eq_zero.mp hmul).resolve_left hsum_pos
  have hb13 : B z (coordField4 1 z) (coordField4 3 z) = 0 := by
    have hmul : (pd [2, 2] w z.1 ^ 2 + pd [2, 3] w z.1 ^ 2) *
        B z (coordField4 1 z) (coordField4 3 z) = 0 := by
      linear_combination pd [2, 3] w z.1 * he1' - pd [2, 2] w z.1 * he3
    exact (mul_eq_zero.mp hmul).resolve_left hsum_pos
  have hb21 : B z (coordField4 2 z) (coordField4 1 z) = 0 := h21_eq.trans hb12
  have hb31 : B z (coordField4 3 z) (coordField4 1 z) = 0 := h31_eq.trans hb13
  have hb22 : B z (coordField4 2 z) (coordField4 2 z) =
      -((2 * pd [3, 3] w z.1 - pd [2, 2] w z.1) * B z (coordField4 2 z) (coordField4 3 z) /
        (3 * pd [2, 3] w z.1)) -
      (pd [3, 3] w z.1 - 2 * pd [2, 2] w z.1) * B z (coordField4 3 z) (coordField4 2 z) /
        (3 * pd [2, 3] w z.1) +
      B z (coordField4 3 z) (coordField4 3 z) := by
    have hw3 : 3 * pd [2, 3] w z.1 ≠ 0 := mul_ne_zero (by norm_num) (hw34 z)
    calc B z (coordField4 2 z) (coordField4 2 z)
        = (3 * pd [2, 3] w z.1 * B z (coordField4 2 z) (coordField4 2 z)) /
            (3 * pd [2, 3] w z.1) := (mul_div_cancel_left₀ _ hw3).symm
      _ = (-((2 * pd [3, 3] w z.1 - pd [2, 2] w z.1) * B z (coordField4 2 z) (coordField4 3 z)) -
            (pd [3, 3] w z.1 - 2 * pd [2, 2] w z.1) * B z (coordField4 3 z) (coordField4 2 z) +
            3 * pd [2, 3] w z.1 * B z (coordField4 3 z) (coordField4 3 z)) /
            (3 * pd [2, 3] w z.1) := by
            congr 1; linarith
      _ = _ := by
            rw [add_div, sub_div, neg_div, mul_div_cancel_left₀ _ hw3]
  exact ⟨hb11, hb12, hb13, hb21, hb31, hb22⟩

/-! ### 3. Theorem 3.1(xi): Compatibility of the Ricci Tensor `S` for `R`, `C`, and `P` -/

private theorem isCompatible04_prm_ricci_of
    (D : (z : halfSpace4) → Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z))
    (hD1 : ∀ (z : halfSpace4) (a b c : TangentSpace 𝓘(ℝ, Coord4) z),
      D z a b c (coordField4 1 z) = 0) :
    IsCompatible04 (prmMetric w hw_smooth hw_indep_r p hp) D
      (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) := by
  rw [isCompatible04_iff]; intro z x₁ u x₂ x₃
  have hS : ∀ v : TangentSpace 𝓘(ℝ, Coord4) z,
      metricEndo (prmMetric w hw_smooth hw_indep_r p hp) z
          (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z) v =
        (prmRicciEntry w p z.1 0 0 * coordOneForm4 0 z v) • coordField4 1 z := by
    intro v
    conv_lhs => rw [tangent_eq_sum_coordField4 z v, map_sum]
    simp only [map_smul, prmMetric_def, metricEndo_gprm_coordField4]
    simp_rw [← prmMetric_def, ricciTensor02_prmMetric_eq,
      gprmInv_prm_eq w hw_smooth hw_indep_r p hp z.2]
    simp only [Fin.sum_univ_four, prmInvEntry_def, prmRicciEntry_def, Fin.reduceEq, and_self,
      and_false, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, zero_smul,
      smul_smul, one_mul]
    rw [mul_comm]
  rw [hS x₁, hS x₂, hS x₃, map_smul, map_smul, map_smul, hD1, hD1, hD1]; ring

/-- Theorem 3.1(xi) (`main.tex` line 360): the Ricci tensor of `prmMetric` is `R`-compatible
unconditionally. -/
theorem isCompatible04_prmMetric_ricci_riemann :
    IsCompatible04 (prmMetric w hw_smooth hw_indep_r p hp)
      (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp))
      (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) :=
  isCompatible04_prm_ricci_of w hw_smooth hw_indep_r p hp _ fun z a b c ↦ by
    rw [tangent_eq_sum_coordField4 z a, tangent_eq_sum_coordField4 z b,
      tangent_eq_sum_coordField4 z c]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      riemannTensor04_prmMetric_eq]
    refine Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦
      mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _
        (prmRiemannEntry_zero_of_one w z.1 (Or.inr (Or.inr (Or.inr rfl))))))

/-- Theorem 3.1(xi) (`main.tex` line 360): the Ricci tensor of `prmMetric` is `C`-compatible
unconditionally. -/
theorem isCompatible04_prmMetric_ricci_conformal :
    IsCompatible04 (prmMetric w hw_smooth hw_indep_r p hp)
      (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp))
      (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) :=
  isCompatible04_prm_ricci_of w hw_smooth hw_indep_r p hp _ fun z a b c ↦ by
    rw [tangent_eq_sum_coordField4 z a, tangent_eq_sum_coordField4 z b,
      tangent_eq_sum_coordField4 z c]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      conformalCurvature04_prmMetric_eq]
    refine Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦
      mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _
        (prmWeylEntry_zero_of_one w z.1 (Or.inr (Or.inr (Or.inr rfl))))))

/-- Theorem 3.1(xi) (`main.tex` line 360): the Ricci tensor of `prmMetric` is `P`-compatible
(`IsCompatible04`) unconditionally. -/
theorem isCompatible04_prmMetric_ricci_projective :
    IsCompatible04 (prmMetric w hw_smooth hw_indep_r p hp)
      (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp))
      (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) :=
  isCompatible04_prm_ricci_of w hw_smooth hw_indep_r p hp _ fun z a b c ↦ by
    rw [tangent_eq_sum_coordField4 z a, tangent_eq_sum_coordField4 z b,
      tangent_eq_sum_coordField4 z c]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      projectiveCurvature04_prmMetric_eq]
    refine Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦
      mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _
        (prmProjectiveEntry_zero_last_one w p z.1 (Or.inr rfl))))

include hp in
/-- Source discrepancy note for Definition 2.6 & Theorem 3.1(xi): the literal first-slot
cyclic condition `IsCompatibleLiteral04` fails for `P` on `S` whenever `w₃₃ + w₄₄ ≠ 0`
somewhere. -/
theorem not_isCompatibleLiteral04_prmMetric_ricci_projective
    (hw_nz : ∃ z : halfSpace4, pd [2, 2] w z.1 + pd [3, 3] w z.1 ≠ 0) :
    ¬ IsCompatibleLiteral04 (prmMetric w hw_smooth hw_indep_r p hp)
      (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp))
      (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) := by
  obtain ⟨z, hz⟩ := hw_nz
  intro h
  have he := (isCompatibleLiteral04_iff _ _ _).mp h z (coordField4 0 z) (coordField4 0 z)
    (coordField4 0 z) (coordField4 0 z)
  have hS0 : metricEndo (prmMetric w hw_smooth hw_indep_r p hp) z
      (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z) (coordField4 0 z) =
      prmRicciEntry w p z.1 0 0 • coordField4 1 z := by
    rw [prmMetric_def, metricEndo_gprm_coordField4]
    simp_rw [← prmMetric_def, ricciTensor02_prmMetric_eq,
      gprmInv_prm_eq w hw_smooth hw_indep_r p hp z.2]
    simp [Fin.sum_univ_four, prmInvEntry_def, prmRicciEntry_def]
  rw [hS0, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    projectiveCurvature04_prmMetric_eq] at he
  simp only [prmRicciEntry_def, prmProjectiveEntry_def, prmProjectiveBasic_def,
    Fin.reduceEq, and_self, ↓reduceIte, zero_sub, smul_eq_mul] at he
  have hsq : p ^ 4 * z.1 2 ^ 2 * (pd [2, 2] w z.1 + pd [3, 3] w z.1) ^ 2 = 0 := by linarith
  have h0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left
    (mul_ne_zero (pow_ne_zero 4 hp) (pow_ne_zero 2 (halfSpace4_x_ne_zero z))))
  exact hz h0

/-! ### 4. Theorem 3.1(xii)–(xiii): Weak Ricci and Weak Cyclic Ricci Symmetry -/

/-- Associated 1-form `Π` for weak Ricci symmetry of `prmMetric` (`main.tex` line 363). -/
def prmWeakRicciPi (π₁ : halfSpace4 → ℝ) (z : halfSpace4) :
    TangentSpace 𝓘(ℝ, Coord4) z →ₗ[ℝ] ℝ :=
  let den := pd [2, 2] w z.1 + pd [3, 3] w z.1
  π₁ z • coordOneForm4 0 z +
    (((pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1) * z.1 2 - den) / (den * z.1 2)) •
      coordOneForm4 2 z +
    ((pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1) / den) • coordOneForm4 3 z

theorem prmWeakRicciPi_def (π₁ : halfSpace4 → ℝ) (z : halfSpace4) :
    prmWeakRicciPi w π₁ z =
      let den := pd [2, 2] w z.1 + pd [3, 3] w z.1
      π₁ z • coordOneForm4 0 z +
        (((pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1) * z.1 2 - den) / (den * z.1 2)) •
          coordOneForm4 2 z +
        ((pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1) / den) • coordOneForm4 3 z := by rfl

/-- Associated 1-form `Ω` for weak Ricci symmetry of `prmMetric` (`main.tex` line 364). -/
def prmWeakRicciOmega (ω₁ : halfSpace4 → ℝ) (z : halfSpace4) :
    TangentSpace 𝓘(ℝ, Coord4) z →ₗ[ℝ] ℝ :=
  ω₁ z • coordOneForm4 0 z + (-(1 / z.1 2)) • coordOneForm4 2 z

theorem prmWeakRicciOmega_def (ω₁ : halfSpace4 → ℝ) (z : halfSpace4) :
    prmWeakRicciOmega ω₁ z =
      ω₁ z • coordOneForm4 0 z + (-(1 / z.1 2)) • coordOneForm4 2 z := by rfl

/-- Associated 1-form `Θ` for weak Ricci symmetry of `prmMetric` (repaired numerator from
`main.tex` line 365). -/
def prmWeakRicciTheta (π₁ ω₁ : halfSpace4 → ℝ) (z : halfSpace4) :
    TangentSpace 𝓘(ℝ, Coord4) z →ₗ[ℝ] ℝ :=
  let den := pd [2, 2] w z.1 + pd [3, 3] w z.1
  let num := z.1 2 ^ 2 * (pd [0, 3, 3] w z.1 + pd [0, 2, 2] w z.1) - 2 * p ^ 2 * z.1 1 * den
  (num / (den * z.1 2 ^ 2) - π₁ z - ω₁ z) • coordOneForm4 0 z +
    (-(1 / z.1 2)) • coordOneForm4 2 z

theorem prmWeakRicciTheta_def (π₁ ω₁ : halfSpace4 → ℝ) (z : halfSpace4) :
    prmWeakRicciTheta w p π₁ ω₁ z =
      let den := pd [2, 2] w z.1 + pd [3, 3] w z.1
      let num := z.1 2 ^ 2 * (pd [0, 3, 3] w z.1 + pd [0, 2, 2] w z.1) - 2 * p ^ 2 * z.1 1 * den
      (num / (den * z.1 2 ^ 2) - π₁ z - ω₁ z) • coordOneForm4 0 z +
        (-(1 / z.1 2)) • coordOneForm4 2 z := by rfl

private theorem sum3_weakZSymm_eq {ι : Type*} [Fintype ι]
    (u₀ u₁ u₂ P Q R : ι → ℝ) (N : ι → ι → ι → ℝ) (S : ι → ι → ℝ)
    (hpt : ∀ v₀ i j, N v₀ i j = P v₀ * S i j + Q i * S v₀ j + R j * S i v₀) :
    (∑ v₀, ∑ i, ∑ j, (u₀ v₀ * u₁ i * u₂ j) * N v₀ i j) =
      (∑ v₀, u₀ v₀ * P v₀) * (∑ i, ∑ j, (u₁ i * u₂ j) * S i j) +
      (∑ i, u₁ i * Q i) * (∑ v₀, ∑ j, (u₀ v₀ * u₂ j) * S v₀ j) +
      (∑ j, u₂ j * R j) * (∑ i, ∑ v₀, (u₁ i * u₀ v₀) * S i v₀) := by
  have smul2 : ∀ (f : ι → ℝ) (g : ι → ι → ℝ),
      (∑ a, f a) * (∑ b, ∑ c, g b c) = ∑ a, ∑ b, ∑ c, f a * g b c := fun f g ↦ by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by simp only [Finset.mul_sum]
  rw [smul2, smul2, smul2]
  have t2 : (∑ i, ∑ v₀, ∑ j, (u₁ i * Q i) * ((u₀ v₀ * u₂ j) * S v₀ j)) =
      ∑ v₀, ∑ i, ∑ j, (u₀ v₀ * u₁ i * u₂ j) * (Q i * S v₀ j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₀ _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
  have t3 : (∑ j, ∑ i, ∑ v₀, (u₂ j * R j) * ((u₁ i * u₀ v₀) * S i v₀)) =
      ∑ v₀, ∑ i, ∑ j, (u₀ v₀ * u₁ i * u₂ j) * (R j * S i v₀) := by
    rw [Finset.sum_comm]
    calc (∑ i, ∑ j, ∑ v₀, (u₂ j * R j) * ((u₁ i * u₀ v₀) * S i v₀))
        = ∑ i, ∑ v₀, ∑ j, (u₂ j * R j) * ((u₁ i * u₀ v₀) * S i v₀) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ v₀, ∑ i, ∑ j, (u₂ j * R j) * ((u₁ i * u₀ v₀) * S i v₀) := Finset.sum_comm
      _ = ∑ v₀, ∑ i, ∑ j, (u₀ v₀ * u₁ i * u₂ j) * (R j * S i v₀) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [t2, t3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hpt v₀ i j]; ring

private theorem sum3_weakCycSymm_eq {ι : Type*} [Fintype ι]
    (u₀ u₁ u₂ P Q R : ι → ℝ) (N : ι → ι → ι → ℝ) (S : ι → ι → ℝ)
    (hpt : ∀ v₀ i j, N v₀ i j + N i v₀ j + N j i v₀ =
      P v₀ * S i j + Q i * S v₀ j + R j * S i v₀) :
    (∑ v₀, ∑ i, ∑ j, (u₀ v₀ * u₁ i * u₂ j) * N v₀ i j) +
    (∑ i, ∑ v₀, ∑ j, (u₁ i * u₀ v₀ * u₂ j) * N i v₀ j) +
    (∑ j, ∑ i, ∑ v₀, (u₂ j * u₁ i * u₀ v₀) * N j i v₀) =
      (∑ v₀, u₀ v₀ * P v₀) * (∑ i, ∑ j, (u₁ i * u₂ j) * S i j) +
      (∑ i, u₁ i * Q i) * (∑ v₀, ∑ j, (u₀ v₀ * u₂ j) * S v₀ j) +
      (∑ j, u₂ j * R j) * (∑ i, ∑ v₀, (u₁ i * u₀ v₀) * S i v₀) := by
  have l2 : (∑ i, ∑ v₀, ∑ j, (u₁ i * u₀ v₀ * u₂ j) * N i v₀ j) =
      ∑ v₀, ∑ i, ∑ j, (u₀ v₀ * u₁ i * u₂ j) * N i v₀ j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₀ _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
  have l3 : (∑ j, ∑ i, ∑ v₀, (u₂ j * u₁ i * u₀ v₀) * N j i v₀) =
      ∑ v₀, ∑ i, ∑ j, (u₀ v₀ * u₁ i * u₂ j) * N j i v₀ := by
    rw [Finset.sum_comm]
    calc (∑ i, ∑ j, ∑ v₀, (u₂ j * u₁ i * u₀ v₀) * N j i v₀)
        = ∑ i, ∑ v₀, ∑ j, (u₂ j * u₁ i * u₀ v₀) * N j i v₀ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ v₀, ∑ i, ∑ j, (u₂ j * u₁ i * u₀ v₀) * N j i v₀ := Finset.sum_comm
      _ = ∑ v₀, ∑ i, ∑ j, (u₀ v₀ * u₁ i * u₂ j) * N j i v₀ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [l2, l3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hcomb : (∑ v₀, ((∑ i, ∑ j, (u₀ v₀ * u₁ i * u₂ j) * N v₀ i j +
        ∑ i, ∑ j, (u₀ v₀ * u₁ i * u₂ j) * N i v₀ j) +
        ∑ i, ∑ j, (u₀ v₀ * u₁ i * u₂ j) * N j i v₀)) =
      ∑ v₀, ∑ i, ∑ j, (u₀ v₀ * u₁ i * u₂ j) * (N v₀ i j + N i v₀ j + N j i v₀) := by
    refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcomb]
  exact sum3_weakZSymm_eq u₀ u₁ u₂ P Q R (fun v₀ i j ↦ N v₀ i j + N i v₀ j + N j i v₀) S hpt

include hp in
/-- Theorem 3.1(xii) (`main.tex` lines 362–366): when `w₃₃ + w₄₄` is nowhere zero, `prmMetric`
admits infinitely many weak Ricci symmetry solutions `(prmWeakRicciPi, prmWeakRicciOmega,
prmWeakRicciTheta)` parameterized by arbitrary scalar functions `π₁, ω₁ : halfSpace4 → ℝ`. -/
theorem isWeaklyZSymmetricWith_prmMetric_ricci
    (hw_nz : ∀ z : halfSpace4, pd [2, 2] w z.1 + pd [3, 3] w z.1 ≠ 0)
    (π₁ ω₁ : halfSpace4 → ℝ) :
    IsWeaklyZSymmetricWith (prmMetric w hw_smooth hw_indep_r p hp)
      (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp))
      (prmWeakRicciPi w π₁) (prmWeakRicciOmega ω₁) (prmWeakRicciTheta w p π₁ ω₁) := by
  rw [isWeaklyZSymmetricWith_iff]
  intro z _ v x₁ x₂
  have hbasis : ∀ v₀ i j : Fin 4,
      prmNablaSEntry w p v₀ z.1 i j =
        prmWeakRicciPi w π₁ z (coordField4 v₀ z) * prmRicciEntry w p z.1 i j +
          prmWeakRicciOmega ω₁ z (coordField4 i z) * prmRicciEntry w p z.1 v₀ j +
          prmWeakRicciTheta w p π₁ ω₁ z (coordField4 j z) * prmRicciEntry w p z.1 i v₀ := by
    intro v₀ i j
    have hd := hw_nz z
    have hx0 := halfSpace4_x_ne_zero z
    fin_cases v₀ <;> fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, prmWeakRicciPi_def,
        prmWeakRicciOmega_def, prmWeakRicciTheta_def, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, coordOneForm4_basis, prmNablaSEntry_def, prmRicciEntry_def, Fin.reduceEq,
        and_self, and_false, false_and, ↓reduceIte] <;>
      (field_simp [hd, hx0]; ring)
  rw [covDeriv02_coord_expand, bilin_coord_expand z _ x₁ x₂, bilin_coord_expand z _ v x₂,
    bilin_coord_expand z _ x₁ v, oneForm_coord_expand z _ v, oneForm_coord_expand z _ x₁,
    oneForm_coord_expand z _ x₂]
  simp only [covDeriv02_prm_ricci_eq, ricciTensor02_prmMetric_eq]
  exact sum3_weakZSymm_eq
    (fun v₀ ↦ coordOneForm4 v₀ z v) (fun i ↦ coordOneForm4 i z x₁)
    (fun j ↦ coordOneForm4 j z x₂)
    (fun v₀ ↦ prmWeakRicciPi w π₁ z (coordField4 v₀ z))
    (fun i ↦ prmWeakRicciOmega ω₁ z (coordField4 i z))
    (fun j ↦ prmWeakRicciTheta w p π₁ ω₁ z (coordField4 j z))
    (fun v₀ i j ↦ prmNablaSEntry w p v₀ z.1 i j) (prmRicciEntry w p z.1) hbasis

include hp in
theorem isWeaklyZSymmetric_prmMetric_ricci
    (hw_nz : ∀ z : halfSpace4, pd [2, 2] w z.1 + pd [3, 3] w z.1 ≠ 0) :
    IsWeaklyZSymmetric (prmMetric w hw_smooth hw_indep_r p hp)
      (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) := by
  rw [isWeaklyZSymmetric_def]
  exact ⟨prmWeakRicciPi w 0, prmWeakRicciOmega 0, prmWeakRicciTheta w p 0 0,
    isWeaklyZSymmetricWith_prmMetric_ricci w hw_smooth hw_indep_r p hp hw_nz 0 0⟩

/-- Associated 1-form `Π` for weak cyclic Ricci symmetry of `prmMetric` (`main.tex` L369). -/
def prmWeakCyclicRicciPi (π₁ : halfSpace4 → ℝ) (z : halfSpace4) :
    TangentSpace 𝓘(ℝ, Coord4) z →ₗ[ℝ] ℝ :=
  let den := pd [2, 2] w z.1 + pd [3, 3] w z.1
  π₁ z • coordOneForm4 0 z +
    (((pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1) * z.1 2 - 3 * den) / (den * z.1 2)) •
      coordOneForm4 2 z +
    ((pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1) / den) • coordOneForm4 3 z

theorem prmWeakCyclicRicciPi_def (π₁ : halfSpace4 → ℝ) (z : halfSpace4) :
    prmWeakCyclicRicciPi w π₁ z =
      let den := pd [2, 2] w z.1 + pd [3, 3] w z.1
      π₁ z • coordOneForm4 0 z +
        (((pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1) * z.1 2 - 3 * den) / (den * z.1 2)) •
          coordOneForm4 2 z +
        ((pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1) / den) • coordOneForm4 3 z := by rfl

/-- Associated 1-form `Θ` for weak cyclic Ricci symmetry of `prmMetric` (`main.tex` L372–374). -/
def prmWeakCyclicRicciTheta (π₁ ω₁ : halfSpace4 → ℝ) (z : halfSpace4) :
    TangentSpace 𝓘(ℝ, Coord4) z →ₗ[ℝ] ℝ :=
  let den := pd [2, 2] w z.1 + pd [3, 3] w z.1
  let num := 3 * (z.1 2 ^ 2 * (pd [0, 3, 3] w z.1 + pd [0, 2, 2] w z.1) -
    2 * p ^ 2 * z.1 1 * den)
  (num / (den * z.1 2 ^ 2) - π₁ z - ω₁ z) • coordOneForm4 0 z +
    (((pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1) * z.1 2 - 3 * den) / (den * z.1 2)) •
      coordOneForm4 2 z +
    ((pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1) / den) • coordOneForm4 3 z

theorem prmWeakCyclicRicciTheta_def (π₁ ω₁ : halfSpace4 → ℝ) (z : halfSpace4) :
    prmWeakCyclicRicciTheta w p π₁ ω₁ z =
      let den := pd [2, 2] w z.1 + pd [3, 3] w z.1
      let num := 3 * (z.1 2 ^ 2 * (pd [0, 3, 3] w z.1 + pd [0, 2, 2] w z.1) -
        2 * p ^ 2 * z.1 1 * den)
      (num / (den * z.1 2 ^ 2) - π₁ z - ω₁ z) • coordOneForm4 0 z +
        (((pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1) * z.1 2 - 3 * den) / (den * z.1 2)) •
          coordOneForm4 2 z +
        ((pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1) / den) • coordOneForm4 3 z := by rfl

include hp in
/-- Theorem 3.1(xiii) (`main.tex` lines 368–375): when `w₃₃ + w₄₄` is nowhere zero, `prmMetric`
admits infinitely many weak cyclic Ricci symmetry solutions `(prmWeakCyclicRicciPi w π₁,
prmWeakCyclicRicciPi w ω₁, prmWeakCyclicRicciTheta w p π₁ ω₁)`. -/
theorem isWeaklyCyclicRicciSymmetricWith_prmMetric
    (hw_nz : ∀ z : halfSpace4, pd [2, 2] w z.1 + pd [3, 3] w z.1 ≠ 0)
    (π₁ ω₁ : halfSpace4 → ℝ) :
    IsWeaklyCyclicRicciSymmetricWith (prmMetric w hw_smooth hw_indep_r p hp)
      (prmWeakCyclicRicciPi w π₁) (prmWeakCyclicRicciPi w ω₁)
      (prmWeakCyclicRicciTheta w p π₁ ω₁) := by
  rw [isWeaklyCyclicRicciSymmetricWith_iff]
  intro z v x₁ x₂
  have hbasis : ∀ v₀ i j : Fin 4,
      prmNablaSEntry w p v₀ z.1 i j + prmNablaSEntry w p i z.1 v₀ j +
          prmNablaSEntry w p j z.1 i v₀ =
        prmWeakCyclicRicciPi w π₁ z (coordField4 v₀ z) * prmRicciEntry w p z.1 i j +
          prmWeakCyclicRicciPi w ω₁ z (coordField4 i z) * prmRicciEntry w p z.1 v₀ j +
          prmWeakCyclicRicciTheta w p π₁ ω₁ z (coordField4 j z) * prmRicciEntry w p z.1 i v₀ := by
    intro v₀ i j
    have hd := hw_nz z
    have hx0 := halfSpace4_x_ne_zero z
    fin_cases v₀ <;> fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, prmWeakCyclicRicciPi_def,
        prmWeakCyclicRicciTheta_def, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        coordOneForm4_basis, prmNablaSEntry_def, prmRicciEntry_def, Fin.reduceEq, and_self,
        and_false, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add] <;>
      first | (field_simp [hd, hx0]; done) | (field_simp [hd, hx0]; ring1)
  rw [covDeriv02_coord_expand, covDeriv02_coord_expand, covDeriv02_coord_expand,
    bilin_coord_expand z _ x₁ x₂, bilin_coord_expand z _ v x₂, bilin_coord_expand z _ x₁ v,
    oneForm_coord_expand z _ v, oneForm_coord_expand z _ x₁, oneForm_coord_expand z _ x₂]
  simp only [covDeriv02_prm_ricci_eq, ricciTensor02_prmMetric_eq]
  exact sum3_weakCycSymm_eq
    (fun v₀ ↦ coordOneForm4 v₀ z v) (fun i ↦ coordOneForm4 i z x₁)
    (fun j ↦ coordOneForm4 j z x₂)
    (fun v₀ ↦ prmWeakCyclicRicciPi w π₁ z (coordField4 v₀ z))
    (fun i ↦ prmWeakCyclicRicciPi w ω₁ z (coordField4 i z))
    (fun j ↦ prmWeakCyclicRicciTheta w p π₁ ω₁ z (coordField4 j z))
    (fun v₀ i j ↦ prmNablaSEntry w p v₀ z.1 i j) (prmRicciEntry w p z.1) hbasis

include hp in
/-- Weak cyclic Ricci symmetry deduced directly from weak Ricci symmetry via
`IsWeaklyZSymmetricWith.isWeaklyCyclicRicciSymmetricWith`. -/
theorem isWeaklyCyclicRicciSymmetric_prmMetric
    (hw_nz : ∀ z : halfSpace4, pd [2, 2] w z.1 + pd [3, 3] w z.1 ≠ 0) :
    IsWeaklyCyclicRicciSymmetric (prmMetric w hw_smooth hw_indep_r p hp) := by
  rw [isWeaklyCyclicRicciSymmetric_def]
  have hS : ∀ z : halfSpace4,
      ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z ≠ 0 := fun z ↦
    (ricciTensor02_prmMetric_eq_zero_iff w hw_smooth hw_indep_r p hp z).not.mpr (hw_nz z)
  exact ⟨_, _, _,
    (isWeaklyZSymmetricWith_prmMetric_ricci w hw_smooth hw_indep_r p hp hw_nz 0
      0).isWeaklyCyclicRicciSymmetricWith _ hS⟩

end PrmCompatibilityAndWeakSymm

end Papers.arxiv_1703_10734

