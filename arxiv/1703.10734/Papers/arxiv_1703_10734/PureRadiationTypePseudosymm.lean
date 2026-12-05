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

public import Papers.arxiv_1703_10734.PureRadiationTypeEnergyMomentum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 4: Pseudosymmetry, Venzi Space, Vanishing `κ`, and Semisymmetry (Theorem 4.6)

Formalizes Theorem 4.6(i), (ii), and (iii) of `arXiv:1703.10734v1` (`main.tex` lines 555–562)
for the pure radiation type metric `gprmMetric P a b`.

## Main declarations

* **Theorem 4.6(i)**:
  `Papers.«arxiv-1703.10734».isRicciGeneralizedPseudosymmetric_gprmMetric_of_const_f`,
  `Papers.«arxiv-1703.10734».isVenziOneForm_gprmMetric_of_const_f`,
  `Papers.«arxiv-1703.10734».theorem4_6_i`,
  `Papers.«arxiv-1703.10734».theorem4_9_i` (legacy alias)
* **Theorem 4.6(ii)**:
  `Papers.«arxiv-1703.10734».scalarCurv_gprmMetric_eq_zero_of_const`
* **Theorem 4.6(iii)**:
  `Papers.«arxiv-1703.10734».isSemisymmetricManifold_gprmMetric_of_inv`

## Source correspondence

`main.tex` (`arXiv:1703.10734v1`), Section 4 (lines 555–562).

All declarations hold under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti.Manifold
open TopologicalSpace (Opens)
open TopologicalSpace.Opens
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1703_10734

/-! ### 1. Constant-`f`, `b = -2` Curvature Vanishing & Deszcz Helpers -/

section Theorem4_6

private theorem gprmRiemannCoord_of_bneg2_const (P : PrmBaseFun) (a c₀ : ℝ)
    (hf : ∀ z ∈ halfSpace4, P.f z = c₀) {z : Coord4} (hz : z ∈ halfSpace4)
    {i j l m : Fin 4} (h : (i ≠ 0 ∧ j ≠ 0) ∨ (l ≠ 0 ∧ m ≠ 0)) :
    gprmRiemannCoord P a (-2) z i j l m = 0 := by
  have h0 : ∀ p q r s : Fin 4, p < q → r < s → ((p ≠ 0 ∧ q ≠ 0) ∨ (r ≠ 0 ∧ s ≠ 0)) →
      gprmRiemannOrdered P a (-2) z p q r s = 0 := by
    intro p q r s hpq hrs hnz
    fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hpq hrs hnz ⊢
    all_goals try exact absurd hpq (by decide)
    all_goals try exact absurd hrs (by decide)
    all_goals try exact absurd hnz (by decide)
    all_goals simp [gprmRiemannOrdered_def, gprmR0212_def, gprmR0213_def, gprmR0223_def,
      gprmR0313_def, gprmR0323_def, gprmR2323_def,
      partialDeriv_f_eq_zero_of_const P c₀ hf _ hz,
      partialDeriv_ddf_eq_zero_of_const P c₀ hf _ _ hz]
  have hmin_lt : ∀ p q : Fin 4, p ≠ q → min p q < max p q := fun p q hpq ↦
    lt_of_le_of_ne min_le_max fun he ↦ hpq (le_antisymm
      (le_trans (le_max_left p q) (he ▸ min_le_right p q))
      (le_trans (le_max_right p q) (he ▸ min_le_left p q)))
  have hmin_ne : ∀ p q : Fin 4, p ≠ 0 → q ≠ 0 → min p q ≠ 0 ∧ max p q ≠ 0 :=
    fun p q hp hq ↦ by cases le_total p q <;> simp [*]
  have hboth : ¬(i = j ∨ l = m) →
      gprmRiemannOrdered P a (-2) z (min i j) (max i j) (min l m) (max l m) = 0 ∧
      gprmRiemannOrdered P a (-2) z (min l m) (max l m) (min i j) (max i j) = 0 := fun heq ↦ by
    push Not at heq
    refine ⟨h0 _ _ _ _ (hmin_lt i j heq.1) (hmin_lt l m heq.2) ?_,
            h0 _ _ _ _ (hmin_lt l m heq.2) (hmin_lt i j heq.1) ?_⟩
    · exact h.elim (fun ⟨h1, h2⟩ ↦ Or.inl (hmin_ne i j h1 h2))
        (fun ⟨h1, h2⟩ ↦ Or.inr (hmin_ne l m h1 h2))
    · exact h.symm.elim (fun ⟨h1, h2⟩ ↦ Or.inl (hmin_ne l m h1 h2))
        (fun ⟨h1, h2⟩ ↦ Or.inr (hmin_ne i j h1 h2))
  rw [gprmRiemannCoord_def]
  by_cases heq : i = j ∨ l = m
  · simp [heq]
  · obtain ⟨hA, hB⟩ := hboth heq; dsimp only
    simp only [heq, ↓reduceIte, hA, hB, ite_self, mul_zero]

private theorem gprm_S_eq_R01_of_bneg2_const (P : PrmBaseFun) (a c₀ : ℝ)
    (_hf : ∀ z ∈ halfSpace4, P.f z = c₀) {z : Coord4} (hz : z ∈ halfSpace4) (v : Fin 4)
    (hv : v ≠ 0) :
    gprmRicciCoord P a (-2) z 0 v = gprmRiemannCoord P a (-2) z 0 v 0 1 := by
  have hx0 : z 2 ≠ 0 := ne_of_gt (mem_halfSpace4_iff.mp hz)
  have hf0 : P.f z ≠ 0 := P.hf_ne_zero z hz
  fin_cases v
  · exact absurd rfl hv
  · simp [gprmRicciCoord_def, gprmS01_def, gprmRiemannCoord_def, gprmRiemannOrdered_def,
      gprmR0101_def]
    field_simp [hx0, hf0]; ring
  · simp [gprmRicciCoord_def, gprmS02_def, gprmRiemannCoord_def, gprmRiemannOrdered_def,
      gprmR0102_def]
    field_simp [hx0, hf0]; ring
  · simp [gprmRicciCoord_def, gprmRiemannCoord_def, gprmRiemannOrdered_def]

private theorem gprm_S_zero_off0_of_bneg2_const (P : PrmBaseFun) (a c₀ : ℝ)
    (hf : ∀ z ∈ halfSpace4, P.f z = c₀) {z : Coord4} (hz : z ∈ halfSpace4) {u v : Fin 4}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    gprmRicciCoord P a (-2) z u v = 0 := by
  fin_cases u <;> fin_cases v <;>
    first
    | exact absurd rfl hu
    | exact absurd rfl hv
    | (simp only [Fin.mk_one, Fin.reduceFinMk, gprmRicciCoord_def,
        gprmS22_def, gprmS23_def, gprmS33_def, partialDeriv_f_eq_zero_of_const P c₀ hf _ hz,
        partialDeriv_ddf_eq_zero_of_const P c₀ hf _ _ hz];
       first | done | ring)

private theorem gprm_deszcz_term_of_bneg2_const (P : PrmBaseFun) (a c₀ : ℝ)
    (hf : ∀ z ∈ halfSpace4, P.f z = c₀) (z : halfSpace4) (u v : Fin 4) :
    (u ≠ 0 ∧ v ≠ 0 →
      curvatureEndo04 (gprmMetric P a (-2)) z (riemannTensor04 (gprmMetric P a (-2)) z)
        (coordField4 u z) (coordField4 v z) = 0) ∧
    (∀ w : Fin 4, u = 0 → v ≠ 0 → w ≠ 0 →
      curvatureEndo04 (gprmMetric P a (-2)) z (riemannTensor04 (gprmMetric P a (-2)) z)
        (coordField4 0 z) (coordField4 v z) (coordField4 w z) =
      (-gprmRiemannCoord P a (-2) z.1 0 v 0 w) • coordField4 1 z) := by
  constructor
  · intro huv; ext x; rw [tangent_eq_sum_coordField4 z x, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [map_smul, curvatureEndo04_gprm_coordField4]
    simp_rw [riemannTensor04_gprmMetric_eq]
    have hzero : ∀ m : Fin 4, gprmRiemannCoord P a (-2) z.1 u v w m = 0 := fun _ ↦
      gprmRiemannCoord_of_bneg2_const P a c₀ hf z.2 (Or.inl huv)
    simp only [hzero, mul_zero, Finset.sum_const_zero, zero_smul, smul_zero]
  · intro w _ hv hw
    rw [curvatureEndo04_gprm_coordField4, Fin.sum_univ_four]
    have hm : ∀ k : Fin 4, ∑ m : Fin 4, gprmInv P a (-2) z.1 k m *
        riemannTensor04 (gprmMetric P a (-2)) z
          (coordField4 0 z) (coordField4 v z) (coordField4 w z) (coordField4 m z) =
        gprmInv P a (-2) z.1 k 0 * (-gprmRiemannCoord P a (-2) z.1 0 v 0 w) := by
      intro k
      simp_rw [riemannTensor04_gprmMetric_eq]
      rw [Fin.sum_univ_four]
      have h1 := gprmRiemannCoord_of_bneg2_const P a c₀ hf z.2 (i := 0) (j := v) (l := w) (m := 1)
        (Or.inr ⟨hw, by decide⟩)
      have h2 := gprmRiemannCoord_of_bneg2_const P a c₀ hf z.2 (i := 0) (j := v) (l := w) (m := 2)
        (Or.inr ⟨hw, by decide⟩)
      have h3 := gprmRiemannCoord_of_bneg2_const P a c₀ hf z.2 (i := 0) (j := v) (l := w) (m := 3)
        (Or.inr ⟨hw, by decide⟩)
      rw [h1, h2, h3, gprmRiemannCoord_antisymm_last P a (-2) z.1 0 v w 0]; ring
    simp_rw [hm, gprmInv_eq P a (-2) z.2]; simp

/-! ### 2. Theorem 4.6(i)–(iii) -/

private theorem deszcz_bneg2_const_algebra {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Fin 4 → V)
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (S : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (C : Fin 4 → V → V)
    (q : Fin 4) (hq : q ≠ 0)
    (hR0 : ∀ i j l m : Fin 4, ((i ≠ 0 ∧ j ≠ 0) ∨ (l ≠ 0 ∧ m ≠ 0)) →
      R (e i) (e j) (e l) (e m) = 0)
    (hS0 : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → S (e i) (e j) = 0)
    (hR_endo_0 : ∀ a1 a2 a3 : Fin 4, a1 ≠ 0 →
      R (C q (e 0)) (e a1) (e a2) (e a3) = S (e 0) (e q) * R (e 0) (e a1) (e a2) (e a3))
    (hR1 : ∀ w : Fin 4, w ≠ 0 → C q (e w) = (-R (e 0) (e q) (e 0) (e w)) • e 1)
    (hR01 : ∀ w : Fin 4, w ≠ 0 → R (e 0) (e 1) (e 0) (e w) = S (e 0) (e w))
    (hsymS : ∀ a1 a2 : Fin 4, S (e a1) (e a2) = S (e a2) (e a1))
    (hR_anti1 : ∀ x y u v : V, R x y u v = -R y x u v)
    (hR_anti2 : ∀ x y u v : V, R x y u v = -R x y v u)
    (hR_swap : ∀ x y u v : V, R x y u v = R u v x y)
    (i₁ i₂ i₃ i₄ : Fin 4) :
    -R (C q (e i₁)) (e i₂) (e i₃) (e i₄) - R (e i₁) (C q (e i₂)) (e i₃) (e i₄) -
      R (e i₁) (e i₂) (C q (e i₃)) (e i₄) - R (e i₁) (e i₂) (e i₃) (C q (e i₄)) =
    S (e 0) (e i₁) * R (e q) (e i₂) (e i₃) (e i₄) +
      S (e 0) (e i₂) * R (e i₁) (e q) (e i₃) (e i₄) +
      S (e 0) (e i₃) * R (e i₁) (e i₂) (e q) (e i₄) +
      S (e 0) (e i₄) * R (e i₁) (e i₂) (e i₃) (e q) -
    S (e q) (e i₁) * R (e 0) (e i₂) (e i₃) (e i₄) -
      S (e q) (e i₂) * R (e i₁) (e 0) (e i₃) (e i₄) -
      S (e q) (e i₃) * R (e i₁) (e i₂) (e 0) (e i₄) -
      S (e q) (e i₄) * R (e i₁) (e i₂) (e i₃) (e 0) := by
  have hRself : ∀ x y z : V, R x x y z = 0 := fun x y z ↦ by
    linarith [hR_anti1 x x y z]
  have hRself2 : ∀ x y z : V, R x y z z = 0 := fun x y z ↦ by
    linarith [hR_anti2 x y z z]
  have hC1 : ∀ a1 a2 a3 : Fin 4, a1 ≠ 0 →
      R (C q (e 0)) (e a1) (e a2) (e a3) = S (e 0) (e q) * R (e 0) (e a1) (e a2) (e a3) :=
    hR_endo_0
  have hC2 : ∀ a1 a2 a3 : Fin 4, a1 ≠ 0 →
      R (e a1) (C q (e 0)) (e a2) (e a3) = S (e 0) (e q) * R (e a1) (e 0) (e a2) (e a3) := by
    intro a1 a2 a3 ha1
    rw [hR_anti1 (e a1), hR_endo_0 a1 a2 a3 ha1, hR_anti1 (e 0) (e a1)]; ring
  have hC3 : ∀ a1 a2 a3 : Fin 4, a3 ≠ 0 →
      R (e a1) (e a2) (C q (e 0)) (e a3) = S (e 0) (e q) * R (e a1) (e a2) (e 0) (e a3) := by
    intro a1 a2 a3 ha3
    rw [hR_swap (e a1) (e a2), hR_endo_0 a3 a1 a2 ha3, hR_swap (e 0) (e a3)]
  have hC4 : ∀ a1 a2 a3 : Fin 4, a3 ≠ 0 →
      R (e a1) (e a2) (e a3) (C q (e 0)) = S (e 0) (e q) * R (e a1) (e a2) (e a3) (e 0) := by
    intro a1 a2 a3 ha3
    rw [hR_anti2 (e a1) (e a2), hC3 a1 a2 a3 ha3, hR_anti2 (e a1) (e a2) (e a3) (e 0)]; ring
  by_cases h1 : i₁ = 0 <;> by_cases h2 : i₂ = 0 <;> by_cases h3 : i₃ = 0 <;> by_cases h4 : i₄ = 0
  · subst h1; subst h2; subst h3; subst h4
    rw [hR_anti1 _ (e 0) (e 0) (e 0), hR_anti2 (e 0) (e 0) _ (e 0), hRself (e 0) (e 0) (e 0),
      hR_anti1 (e q) (e 0) (e 0) (e 0), hR_anti2 (e 0) (e 0) (e q) (e 0)]
    ring
  · subst h1; subst h2; subst h3
    rw [hR_anti1 _ (e 0) (e 0) (e i₄), hRself (e 0) (C q (e 0)) (e i₄), hR1 i₄ h4]
    simp only [map_smul, smul_eq_mul, hRself (e 0) (e 0) (e 1)]
    rw [hR_anti1 (e q) (e 0) (e 0) (e i₄), hR0 0 0 q i₄ (Or.inr ⟨hq, h4⟩),
      hRself (e 0) (e 0) (e q), hRself (e 0) (e 0) (e i₄), hRself (e 0) (e 0) (e 0)]
    ring
  · subst h1; subst h2; subst h4
    rw [hR_anti1 _ (e 0) (e i₃) (e 0), hRself (e 0) (e i₃) (C q (e 0)), hR1 i₃ h3]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hRself (e 0) (e 1) (e 0)]
    rw [hR_anti1 (e q) (e 0) (e i₃) (e 0), hR0 0 0 i₃ q (Or.inr ⟨h3, hq⟩),
      hRself (e 0) (e q) (e 0), hRself (e 0) (e i₃) (e 0), hRself (e 0) (e 0) (e 0)]
    ring
  · subst h1; subst h2
    rw [hR_anti1 _ (e 0) (e i₃) (e i₄), hR1 i₃ h3, hR1 i₄ h4]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hR0 0 0 1 i₄ (Or.inr ⟨by decide, h4⟩),
      hR0 0 0 i₃ 1 (Or.inr ⟨h3, by decide⟩), hR0 q 0 i₃ i₄ (Or.inr ⟨h3, h4⟩),
      hR0 0 q i₃ i₄ (Or.inr ⟨h3, h4⟩), hR0 0 0 q i₄ (Or.inr ⟨hq, h4⟩),
      hR0 0 0 i₃ q (Or.inr ⟨h3, hq⟩), hS0 q i₃ hq h3, hS0 q i₄ hq h4,
      hRself (e 0) (e i₃) (e i₄)]
    ring
  · subst h1; subst h3; subst h4
    rw [hRself2 (C q (e 0)) (e i₂) (e 0), hR1 i₂ h2]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hRself2 (e 0) (e 1) (e 0)]
    rw [hR_anti2 (e 0) (e i₂) _ (e 0), hR_anti2 (e 0) (e i₂) (e q) (e 0),
      hRself2 (e q) (e i₂) (e 0), hRself2 (e 0) (e i₂) (e 0),
      hRself2 (e 0) (e q) (e 0), hRself2 (e 0) (e 0) (e 0)]
    ring
  · subst h1; subst h3
    rw [hC1 i₂ 0 i₄ h2, hC3 0 i₂ i₄ h4, hR1 i₂ h2, hR1 i₄ h4]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
      hR0 q i₂ 0 i₄ (Or.inl ⟨hq, h2⟩), hR0 0 i₂ q i₄ (Or.inr ⟨hq, h4⟩),
      hS0 q i₂ hq h2, hS0 q i₄ hq h4, hRself (e 0) (e 0) (e i₄),
      hRself2 (e 0) (e i₂) (e 0), hsymS q 0, hR01 i₄ h4]
    rw [hR_swap (e 0) (e i₂) (e 0) (e 1), hR01 i₂ h2,
      hR_swap (e 0) (e i₂) (e 0) (e q)]
    ring
  · subst h1; subst h4
    rw [hC1 i₂ i₃ 0 h2, hC4 0 i₂ i₃ h3, hR1 i₂ h2, hR1 i₃ h3]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
      hR0 q i₂ i₃ 0 (Or.inl ⟨hq, h2⟩), hR0 0 i₂ i₃ q (Or.inr ⟨h3, hq⟩),
      hS0 q i₂ hq h2, hS0 q i₃ hq h3, hRself (e 0) (e i₃) (e 0),
      hRself2 (e 0) (e i₂) (e 0), hsymS q 0]
    rw [hR_anti2 (e 0) (e 1) (e i₃) (e 0), hR01 i₃ h3, hR_anti2 (e 0) (e i₂) (e 1) (e 0),
      hR_swap (e 0) (e i₂) (e 0) (e 1), hR01 i₂ h2, hR_anti2 (e 0) (e i₂) (e q) (e 0),
      hR_swap (e 0) (e i₂) (e 0) (e q), hR_anti2 (e 0) (e i₂) (e i₃) (e 0),
      hR_anti2 (e 0) (e q) (e i₃) (e 0)]
    ring
  · subst h1
    rw [hC1 i₂ i₃ i₄ h2, hR1 i₂ h2, hR1 i₃ h3, hR1 i₄ h4]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
      hR0 0 1 i₃ i₄ (Or.inr ⟨h3, h4⟩), hR0 0 i₂ 1 i₄ (Or.inr ⟨by decide, h4⟩),
      hR0 0 i₂ i₃ 1 (Or.inr ⟨h3, by decide⟩), hR0 q i₂ i₃ i₄ (Or.inl ⟨hq, h2⟩),
      hR0 0 q i₃ i₄ (Or.inr ⟨h3, h4⟩), hR0 0 i₂ q i₄ (Or.inr ⟨hq, h4⟩),
      hR0 0 i₂ i₃ q (Or.inr ⟨h3, hq⟩), hS0 q i₃ hq h3, hS0 q i₄ hq h4, hsymS q 0,
      hR0 0 0 i₃ i₄ (Or.inr ⟨h3, h4⟩)]
    ring
  · subst h2; subst h3; subst h4
    rw [hRself2 (e i₁) (C q (e 0)) (e 0), hR1 i₁ h1]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hRself2 (e 1) (e 0) (e 0)]
    rw [hR_anti2 (e i₁) (e 0) _ (e 0), hR_anti2 (e i₁) (e 0) (e q) (e 0),
      hRself2 (e i₁) (e q) (e 0), hRself2 (e i₁) (e 0) (e 0),
      hRself2 (e q) (e 0) (e 0), hRself2 (e 0) (e 0) (e 0)]
    ring
  · subst h2; subst h3
    rw [hC2 i₁ 0 i₄ h1, hC3 i₁ 0 i₄ h4, hR1 i₁ h1, hR1 i₄ h4]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
      hR0 i₁ q 0 i₄ (Or.inl ⟨h1, hq⟩), hR0 i₁ 0 q i₄ (Or.inr ⟨hq, h4⟩),
      hS0 q i₁ hq h1, hS0 q i₄ hq h4, hRself (e 0) (e 0) (e i₄),
      hRself2 (e i₁) (e 0) (e 0), hsymS q 0]
    rw [hR_anti1 (e 1) (e 0) (e 0) (e i₄), hR01 i₄ h4,
      hR_anti1 (e i₁) (e 0) (e 0) (e 1), hR_swap (e 0) (e i₁) (e 0) (e 1), hR01 i₁ h1,
      hR_anti1 (e i₁) (e 0) (e 0) (e q), hR_swap (e 0) (e i₁) (e 0) (e q),
      hR_anti1 (e q) (e 0) (e 0) (e i₄), hR_anti1 (e i₁) (e 0) (e 0) (e i₄)]
    ring
  · subst h2; subst h4
    rw [hC2 i₁ i₃ 0 h1, hC4 i₁ 0 i₃ h3, hR1 i₁ h1, hR1 i₃ h3]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
      hR0 i₁ q i₃ 0 (Or.inl ⟨h1, hq⟩), hR0 i₁ 0 i₃ q (Or.inr ⟨h3, hq⟩),
      hS0 q i₁ hq h1, hS0 q i₃ hq h3, hRself (e 0) (e i₃) (e 0),
      hRself2 (e i₁) (e 0) (e 0), hsymS q 0]
    rw [hR_anti1 (e 1) (e 0) (e i₃) (e 0), hR_anti2 (e 0) (e 1) (e i₃) (e 0), hR01 i₃ h3,
      hR_anti1 (e i₁) (e 0) (e 1) (e 0), hR_anti2 (e 0) (e i₁) (e 1) (e 0),
      hR_swap (e 0) (e i₁) (e 0) (e 1), hR01 i₁ h1,
      hR_anti1 (e q) (e 0) (e i₃) (e 0), hR_anti2 (e 0) (e q) (e i₃) (e 0),
      hR_anti1 (e i₁) (e 0) (e q) (e 0), hR_anti2 (e 0) (e i₁) (e q) (e 0),
      hR_swap (e 0) (e i₁) (e 0) (e q), hR_anti1 (e i₁) (e 0) (e i₃) (e 0)]
    ring
  · subst h2
    rw [hC2 i₁ i₃ i₄ h1, hR1 i₁ h1, hR1 i₃ h3, hR1 i₄ h4]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
      hR0 1 0 i₃ i₄ (Or.inr ⟨h3, h4⟩), hR0 i₁ 0 1 i₄ (Or.inr ⟨by decide, h4⟩),
      hR0 i₁ 0 i₃ 1 (Or.inr ⟨h3, by decide⟩), hR0 q 0 i₃ i₄ (Or.inr ⟨h3, h4⟩),
      hR0 i₁ q i₃ i₄ (Or.inl ⟨h1, hq⟩), hR0 i₁ 0 q i₄ (Or.inr ⟨hq, h4⟩),
      hR0 i₁ 0 i₃ q (Or.inr ⟨h3, hq⟩), hS0 q i₃ hq h3, hS0 q i₄ hq h4, hsymS q 0,
      hR0 0 0 i₃ i₄ (Or.inr ⟨h3, h4⟩)]
    ring
  · subst h3; subst h4
    rw [hR1 i₁ h1, hR1 i₂ h2]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
      hRself2 (e 1) (e i₂) (e 0), hRself2 (e i₁) (e 1) (e 0),
      hRself2 (e i₁) (e i₂) (e 0),
      hR0 q i₂ 0 0 (Or.inl ⟨hq, h2⟩), hR0 i₁ q 0 0 (Or.inl ⟨h1, hq⟩),
      hR0 i₁ i₂ q 0 (Or.inl ⟨h1, h2⟩), hR0 i₁ i₂ 0 q (Or.inl ⟨h1, h2⟩),
      hS0 q i₁ hq h1, hS0 q i₂ hq h2]
    rw [hR_anti2 (e i₁) (e i₂) (C q (e 0)) (e 0)]
    ring
  · subst h3
    rw [hC3 i₁ i₂ i₄ h4, hR1 i₁ h1, hR1 i₂ h2, hR1 i₄ h4]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
      hR0 1 i₂ 0 i₄ (Or.inl ⟨by decide, h2⟩), hR0 i₁ 1 0 i₄ (Or.inl ⟨h1, by decide⟩),
      hR0 i₁ i₂ 0 1 (Or.inl ⟨h1, h2⟩), hR0 q i₂ 0 i₄ (Or.inl ⟨hq, h2⟩),
      hR0 i₁ q 0 i₄ (Or.inl ⟨h1, hq⟩), hR0 i₁ i₂ q i₄ (Or.inl ⟨h1, h2⟩),
      hR0 i₁ i₂ 0 q (Or.inl ⟨h1, h2⟩), hR0 i₁ i₂ 0 0 (Or.inl ⟨h1, h2⟩),
      hS0 q i₁ hq h1, hS0 q i₂ hq h2, hsymS q 0]
    ring
  · subst h4
    rw [hC4 i₁ i₂ i₃ h3, hR1 i₁ h1, hR1 i₂ h2, hR1 i₃ h3]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
      hR0 1 i₂ i₃ 0 (Or.inl ⟨by decide, h2⟩), hR0 i₁ 1 i₃ 0 (Or.inl ⟨h1, by decide⟩),
      hR0 i₁ i₂ 1 0 (Or.inl ⟨h1, h2⟩), hR0 q i₂ i₃ 0 (Or.inl ⟨hq, h2⟩),
      hR0 i₁ q i₃ 0 (Or.inl ⟨h1, hq⟩), hR0 i₁ i₂ q 0 (Or.inl ⟨h1, h2⟩),
      hR0 i₁ i₂ i₃ q (Or.inl ⟨h1, h2⟩), hR0 i₁ i₂ 0 0 (Or.inl ⟨h1, h2⟩),
      hS0 q i₁ hq h1, hS0 q i₂ hq h2, hsymS q 0]
    ring
  · rw [hR1 i₁ h1, hR1 i₂ h2, hR1 i₃ h3, hR1 i₄ h4]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
      hR0 1 i₂ i₃ i₄ (Or.inl ⟨by decide, h2⟩), hR0 i₁ 1 i₃ i₄ (Or.inl ⟨h1, by decide⟩),
      hR0 i₁ i₂ 1 i₄ (Or.inl ⟨h1, h2⟩), hR0 i₁ i₂ i₃ 1 (Or.inl ⟨h1, h2⟩),
      hR0 q i₂ i₃ i₄ (Or.inl ⟨hq, h2⟩), hR0 i₁ q i₃ i₄ (Or.inl ⟨h1, hq⟩),
      hR0 i₁ i₂ q i₄ (Or.inl ⟨h1, h2⟩), hR0 i₁ i₂ i₃ q (Or.inl ⟨h1, h2⟩),
      hR0 0 i₂ i₃ i₄ (Or.inr ⟨h3, h4⟩), hR0 i₁ 0 i₃ i₄ (Or.inr ⟨h3, h4⟩),
      hR0 i₁ i₂ 0 i₄ (Or.inl ⟨h1, h2⟩), hR0 i₁ i₂ i₃ 0 (Or.inl ⟨h1, h2⟩)]
    ring

/-- Theorem 4.6(i) (part 1, `main.tex` line 558): when `b = -2` and `f` is constant, `gprmMetric`
is Ricci-generalized pseudosymmetric (`R · R = Q(S, R)`). -/
theorem isRicciGeneralizedPseudosymmetric_gprmMetric_of_const_f (P : PrmBaseFun) (a c₀ : ℝ)
    (hf : ∀ z ∈ halfSpace4, P.f z = c₀) :
    IsRicciGeneralizedPseudosymmetric (gprmMetric P a (-2)) := by
  rw [isRicciGeneralizedPseudosymmetric_iff]
  intro z
  apply tensor06_eq_of_coordField4
  intro x₁ x₂ x₃ x₄ u v
  set g := gprmMetric P a (-2)
  set R := riemannTensor04 g z
  set S := ricciTensor02 g z
  have hR0 : ∀ i j l m : Fin 4, ((i ≠ 0 ∧ j ≠ 0) ∨ (l ≠ 0 ∧ m ≠ 0)) →
      R (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) = 0 := by
    intro i j l m h
    rw [riemannTensor04_gprmMetric_eq]
    exact gprmRiemannCoord_of_bneg2_const P a c₀ hf z.2 h
  have hS0 : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → S (coordField4 i z) (coordField4 j z) = 0 := by
    intro i j hi hj
    rw [ricciTensor02_gprmMetric_eq]
    exact gprm_S_zero_off0_of_bneg2_const P a c₀ hf z.2 hi hj
  have hR_endo_0 : ∀ (q : Fin 4), q ≠ 0 → ∀ a1 a2 a3 : Fin 4, a1 ≠ 0 →
      R (curvatureEndo04 g z R (coordField4 0 z) (coordField4 q z) (coordField4 0 z))
        (coordField4 a1 z) (coordField4 a2 z) (coordField4 a3 z) =
      S (coordField4 0 z) (coordField4 q z) *
        R (coordField4 0 z) (coordField4 a1 z) (coordField4 a2 z) (coordField4 a3 z) := by
    intro q hq a1 a2 a3 ha1
    dsimp only [R, g, S]
    rw [curvatureEndo04_gprm_coordField4, map_sum, LinearMap.sum_apply, LinearMap.sum_apply,
      LinearMap.sum_apply, Finset.sum_eq_single (0 : Fin 4)]
    · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      congr 1
      simp_rw [riemannTensor04_gprmMetric_eq]
      rw [Fin.sum_univ_four]
      simp only [gprmInv_eq P a (-2) z.2, zero_mul, one_mul, add_zero, zero_add]
      rw [ricciTensor02_gprmMetric_eq, gprm_S_eq_R01_of_bneg2_const P a c₀ hf z.2 q hq]
    · intro k _ hk
      have hk0 : riemannTensor04 (gprmMetric P a (-2)) z (coordField4 k z) (coordField4 a1 z)
          (coordField4 a2 z) (coordField4 a3 z) = 0 := hR0 k a1 a2 a3 (Or.inl ⟨hk, ha1⟩)
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hk0, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ 0) hmem
  have hmain : ∀ (q : Fin 4), q ≠ 0 → ∀ i₁ i₂ i₃ i₄ : Fin 4,
      deszcz04 g z R R (coordField4 i₁ z) (coordField4 i₂ z) (coordField4 i₃ z)
        (coordField4 i₄ z) (coordField4 0 z) (coordField4 q z) =
      tachibanaQ04 S R (coordField4 i₁ z) (coordField4 i₂ z) (coordField4 i₃ z)
        (coordField4 i₄ z) (coordField4 0 z) (coordField4 q z) := by
    intro q hq i₁ i₂ i₃ i₄
    have hR1 : ∀ w : Fin 4, w ≠ 0 →
        curvatureEndo04 g z R (coordField4 0 z) (coordField4 q z) (coordField4 w z) =
          (-R (coordField4 0 z) (coordField4 q z) (coordField4 0 z) (coordField4 w z)) •
            coordField4 1 z := fun w hw ↦ by
      dsimp only [R, g]
      rw [riemannTensor04_gprmMetric_eq]
      exact (gprm_deszcz_term_of_bneg2_const P a c₀ hf z 0 q).2 w rfl hq hw
    have hR01 : ∀ w : Fin 4, w ≠ 0 →
        R (coordField4 0 z) (coordField4 1 z) (coordField4 0 z) (coordField4 w z) =
          S (coordField4 0 z) (coordField4 w z) := fun w hw ↦ by
      dsimp only [R, S, g]
      rw [riemannTensor04_gprmMetric_eq, ricciTensor02_gprmMetric_eq,
        gprm_S_eq_R01_of_bneg2_const P a c₀ hf z.2 w hw, gprmRiemannCoord_swap_pairs]
    have hsymS : ∀ a1 a2 : Fin 4, S (coordField4 a1 z) (coordField4 a2 z) =
        S (coordField4 a2 z) (coordField4 a1 z) := fun a1 a2 ↦
      (ricciTensor02_isSymm g z).eq _ _
    simp only [deszcz04_apply, tachibanaQ04_apply]
    exact deszcz_bneg2_const_algebra (fun i ↦ coordField4 i z) R S
      (fun r v ↦ curvatureEndo04 g z R (coordField4 0 z) (coordField4 r z) v)
      q hq hR0 hS0 (hR_endo_0 q hq) hR1 hR01 hsymS
      (fun x y u' v' ↦ riemannTensor04_antisymm_first g z x y u' v')
      (fun x y u' v' ↦ riemannTensor04_antisymm_last g z x y u' v')
      (fun x y u' v' ↦ riemannTensor04_swap_pairs g z x y u' v')
      i₁ i₂ i₃ i₄
  by_cases hu : u = 0 <;> by_cases hv : v = 0
  · subst hu; subst hv
    simp only [deszcz04_apply, tachibanaQ04_apply]
    have h00 : curvatureEndo04 g z R (coordField4 0 z) (coordField4 0 z) = 0 := by
      ext w
      refine sub_eq_zero.mp ((g.nondegenerate z).1 (_ - _) fun y ↦ ?_)
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      simp only [ContinuousLinearMap.toBilinForm_apply, apply_curvatureEndo04_apply,
        LinearMap.zero_apply, map_zero]
      linarith [riemannTensor04_antisymm_first g z (coordField4 0 z) (coordField4 0 z) w y]
    simp only [h00, LinearMap.zero_apply, map_zero, sub_zero, neg_zero]
    ring
  · subst hu; exact hmain v hv x₁ x₂ x₃ x₄
  · subst hv
    have hantiL : deszcz04 g z R R (coordField4 x₁ z) (coordField4 x₂ z) (coordField4 x₃ z)
        (coordField4 x₄ z) (coordField4 u z) (coordField4 0 z) =
        -deszcz04 g z R R (coordField4 x₁ z) (coordField4 x₂ z) (coordField4 x₃ z)
          (coordField4 x₄ z) (coordField4 0 z) (coordField4 u z) := by
      have hskew : curvatureEndo04 g z R (coordField4 u z) (coordField4 0 z) =
          -curvatureEndo04 g z R (coordField4 0 z) (coordField4 u z) := by
        ext w
        refine sub_eq_zero.mp ((g.nondegenerate z).1 (_ - _) fun y ↦ ?_)
        rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
        simp only [ContinuousLinearMap.toBilinForm_apply, apply_curvatureEndo04_apply,
          LinearMap.neg_apply, map_neg]
        exact riemannTensor04_antisymm_first g z _ _ w y
      simp only [deszcz04_apply, hskew, LinearMap.neg_apply, map_neg]; ring
    have hantiR : tachibanaQ04 S R (coordField4 x₁ z) (coordField4 x₂ z) (coordField4 x₃ z)
        (coordField4 x₄ z) (coordField4 u z) (coordField4 0 z) =
        -tachibanaQ04 S R (coordField4 x₁ z) (coordField4 x₂ z) (coordField4 x₃ z)
          (coordField4 x₄ z) (coordField4 0 z) (coordField4 u z) := by
      simp only [tachibanaQ04_apply]; ring
    have hm := hmain u hu x₁ x₂ x₃ x₄
    linarith [hantiL, hantiR, hm]
  · have hzero : curvatureEndo04 (gprmMetric P a (-2)) z
        (riemannTensor04 (gprmMetric P a (-2)) z) (coordField4 u z) (coordField4 v z) = 0 :=
      (gprm_deszcz_term_of_bneg2_const P a c₀ hf z u v).1 ⟨hu, hv⟩
    dsimp only [g, R, S]
    simp only [deszcz04_apply, tachibanaQ04_apply, hzero, LinearMap.zero_apply, map_zero,
      neg_zero, sub_zero]
    have hq0 : ∀ w w' : Fin 4, w ≠ 0 → w' ≠ 0 →
        S (coordField4 w z) (coordField4 x₁ z) *
          R (coordField4 w' z) (coordField4 x₂ z) (coordField4 x₃ z) (coordField4 x₄ z) +
        S (coordField4 w z) (coordField4 x₂ z) *
          R (coordField4 x₁ z) (coordField4 w' z) (coordField4 x₃ z) (coordField4 x₄ z) +
        S (coordField4 w z) (coordField4 x₃ z) *
          R (coordField4 x₁ z) (coordField4 x₂ z) (coordField4 w' z) (coordField4 x₄ z) +
        S (coordField4 w z) (coordField4 x₄ z) *
          R (coordField4 x₁ z) (coordField4 x₂ z) (coordField4 x₃ z) (coordField4 w' z) =
          0 := by
      intro w w' hw hw'
      have hp : ∀ a1 a2 a3 a4 : Fin 4,
          S (coordField4 w z) (coordField4 a1 z) *
            R (coordField4 w' z) (coordField4 a2 z) (coordField4 a3 z) (coordField4 a4 z) +
          S (coordField4 w z) (coordField4 a2 z) *
            R (coordField4 a1 z) (coordField4 w' z) (coordField4 a3 z) (coordField4 a4 z) =
            0 := by
        intro a1 a2 a3 a4
        by_cases h1 : a1 = 0 <;> by_cases h2 : a2 = 0
        · subst h1; subst h2
          rw [riemannTensor04_antisymm_first g z (coordField4 0 z) (coordField4 w' z)]; ring
        · subst h1; rw [hS0 w a2 hw h2, hR0 w' a2 a3 a4 (Or.inl ⟨hw', h2⟩)]; ring
        · subst h2; rw [hS0 w a1 hw h1, hR0 a1 w' a3 a4 (Or.inl ⟨h1, hw'⟩)]; ring
        · rw [hS0 w a1 hw h1, hS0 w a2 hw h2]; ring
      have hp12 := hp x₁ x₂ x₃ x₄
      have hp34 := hp x₃ x₄ x₁ x₂
      rw [riemannTensor04_swap_pairs g z (coordField4 w' z) (coordField4 x₄ z),
        riemannTensor04_swap_pairs g z (coordField4 x₃ z) (coordField4 w' z)] at hp34
      linarith
    have hu1 := hq0 u v hu hv
    have hv1 := hq0 v u hv hu
    dsimp only [S, R, g] at hu1 hv1
    linarith

/-- Theorem 4.6(i) (part 2, `main.tex` line 558): when `b = -2` and `f` is constant, `du` is a
Venzi 1-form for `R` (so `(halfSpace4, gprmMetric)` is an `R`-space by Venzi). -/
theorem isVenziOneForm_gprmMetric_of_const_f (P : PrmBaseFun) (a c₀ : ℝ)
    (hf : ∀ z ∈ halfSpace4, P.f z = c₀) :
    IsVenziOneForm (gprmMetric P a (-2)) (riemannTensor04 (gprmMetric P a (-2)))
      (coordOneForm4 0) := by
  rw [isVenziOneForm_iff]
  intro z v₁ v₂ v₃ v₄ v₅
  have hskew : ∀ a₁ a₂ c d,
      riemannTensor04 (gprmMetric P a (-2)) z a₁ a₂ c d =
        -riemannTensor04 (gprmMetric P a (-2)) z a₂ a₁ c d := fun a₁ a₂ c d ↦
    riemannTensor04_antisymm_first (gprmMetric P a (-2)) z a₁ a₂ c d
  have hR0 : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      riemannTensor04 (gprmMetric P a (-2)) z (coordField4 i z) (coordField4 j z) v₄ v₅ = 0 := by
    intro i j hi hj
    rw [tangent_eq_sum_coordField4 z v₄, tangent_eq_sum_coordField4 z v₅]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun l _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ ↦ ?_)
    rw [riemannTensor04_gprmMetric_eq,
      gprmRiemannCoord_of_bneg2_const P a c₀ hf z.2 (Or.inl ⟨hi, hj⟩), mul_zero]
  have hker : ∀ x₁ x₂ : TangentSpace 𝓘(ℝ, Coord4) z,
      coordOneForm4 0 z x₁ = 0 → coordOneForm4 0 z x₂ = 0 →
      riemannTensor04 (gprmMetric P a (-2)) z x₁ x₂ v₄ v₅ = 0 := by
    intro x₁ x₂ hx₁ hx₂
    rw [tangent_eq_sum_coordField4 z x₁]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = 0
    · subst hi; rw [hx₁, zero_mul]
    · refine mul_eq_zero_of_right _ ?_
      rw [tangent_eq_sum_coordField4 z x₂]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j = 0
      · subst hj; rw [hx₂, zero_mul]
      · rw [hR0 i j hi hj, mul_zero]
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
  have h00 : riemannTensor04 (gprmMetric P a (-2)) z
      (coordField4 0 z) (coordField4 0 z) v₄ v₅ = 0 := by
    have h := hskew (coordField4 0 z) (coordField4 0 z) v₄ v₅; linarith
  have hk12 := hker w₁ w₂ hw₁ hw₂
  have hk23 := hker w₂ w₃ hw₂ hw₃
  have hk31 := hker w₃ w₁ hw₃ hw₁
  have hs1 := hskew w₁ (coordField4 0 z) v₄ v₅
  have hs2 := hskew w₂ (coordField4 0 z) v₄ v₅
  have hs3 := hskew w₃ (coordField4 0 z) v₄ v₅
  conv_lhs => rw [hv₁, hv₂, hv₃]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hw₁, hw₂, hw₃, coordOneForm4_basis, hk12, hk23, hk31, h00, hs1, hs2, hs3]
  ring

/-- Theorem 4.6(i) (`main.tex` line 558): when `b = -2` and `f` is constant, `gprmMetric` is
Ricci-generalized pseudosymmetric and is an `R`-space by Venzi with associated 1-form `du`. -/
theorem theorem4_6_i (P : PrmBaseFun) (a c₀ : ℝ) (hf : ∀ z ∈ halfSpace4, P.f z = c₀) :
    IsRicciGeneralizedPseudosymmetric (gprmMetric P a (-2)) ∧
      IsVenziOneForm (gprmMetric P a (-2)) (riemannTensor04 (gprmMetric P a (-2)))
        (coordOneForm4 0) ∧
      IsVenziSpace (gprmMetric P a (-2)) (riemannTensor04 (gprmMetric P a (-2))) := by
  have hvenzi := isVenziOneForm_gprmMetric_of_const_f P a c₀ hf
  refine ⟨isRicciGeneralizedPseudosymmetric_gprmMetric_of_const_f P a c₀ hf, hvenzi, ?_⟩
  rw [isVenziSpace_iff_exists_ne_zero]
  let z₀ : halfSpace4 := ⟨coordVec 2, by simp [mem_halfSpace4_iff, coordVec_apply]⟩
  refine ⟨coordOneForm4 0, ?_, hvenzi⟩
  intro h
  exact coordOneForm4_ne_zero 0 z₀ (congrFun h z₀)

/-- Alias for `theorem4_6_i` (Theorem 4.6(i), `main.tex` line 558). -/
theorem theorem4_9_i (P : PrmBaseFun) (a c₀ : ℝ) (hf : ∀ z ∈ halfSpace4, P.f z = c₀) :
    IsRicciGeneralizedPseudosymmetric (gprmMetric P a (-2)) ∧
      IsVenziOneForm (gprmMetric P a (-2)) (riemannTensor04 (gprmMetric P a (-2)))
        (coordOneForm4 0) ∧
      IsVenziSpace (gprmMetric P a (-2)) (riemannTensor04 (gprmMetric P a (-2))) :=
  theorem4_6_i P a c₀ hf

/-- Theorem 4.6(ii) (`main.tex` line 559): for `a ≠ 0` and `f ≡ b (3 b + 4) / (4 a)`, the scalar
curvature of `gprmMetric P a b` vanishes identically. -/
theorem scalarCurv_gprmMetric_eq_zero_of_const (P : PrmBaseFun) {a b : ℝ} (ha : a ≠ 0)
    (hf : ∀ z ∈ halfSpace4, P.f z = b * (3 * b + 4) / (4 * a)) (z : halfSpace4) :
    scalarCurv (gprmMetric P a b) z = 0 := by
  have hx0 := halfSpace4_x_ne_zero z
  have hf0 : P.f z.1 ≠ 0 := P.hf_ne_zero z.1 z.2
  rw [scalarCurv_gprmMetric, gprmKappa_def]
  simp only [partialDeriv_f_eq_zero_of_const P _ hf _ z.2,
    partialDeriv_ddf_eq_zero_of_const P _ hf _ _ z.2]
  rw [hf z.1 z.2] at hf0 ⊢
  field_simp [hx0, ha, hf0]; ring

/-- Theorem 4.6(iii) (`main.tex` line 560): for `a ≠ 0`, `b = -2`, and `f ≡ 1/a`, `gprmMetric` is
semisymmetric (`R · R = 0`). -/
theorem isSemisymmetricManifold_gprmMetric_of_inv (P : PrmBaseFun) {a : ℝ} (ha : a ≠ 0)
    (hf : ∀ z ∈ halfSpace4, P.f z = 1 / a) :
    IsSemisymmetricManifold (gprmMetric P a (-2)) := by
  rw [isSemisymmetricManifold_iff]
  intro z
  have hQ := isRicciGeneralizedPseudosymmetric_gprmMetric_of_const_f P a (1 / a) hf
  rw [isRicciGeneralizedPseudosymmetric_iff] at hQ
  rw [hQ z]
  apply tensor06_eq_of_coordField4
  intro i₁ i₂ i₃ i₄ u v
  simp only [tachibanaQ04_apply, LinearMap.zero_apply, ricciTensor02_gprmMetric_eq,
    riemannTensor04_gprmMetric_eq]
  have hS : ∀ p q : Fin 4, gprmRicciCoord P a (-2) z.1 p q =
      if p = 0 ∧ q = 0 then gprmS00 P a (-2) z.1 else 0 := by
    intro p q
    have hx0 := halfSpace4_x_ne_zero z
    fin_cases p <;> fin_cases q
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, and_self, and_false,
        false_and, ↓reduceIte, gprmRicciCoord_def, gprmS01_def, gprmS02_def, gprmS22_def,
        gprmS23_def, gprmS33_def, hf z.1 z.2,
        partialDeriv_f_eq_zero_of_const P (1 / a) hf _ z.2,
        partialDeriv_ddf_eq_zero_of_const P (1 / a) hf _ _ z.2]
    all_goals field_simp [hx0, ha]
    all_goals ring
  have hR0 : ∀ p q r s : Fin 4, ((p ≠ 0 ∧ q ≠ 0) ∨ (r ≠ 0 ∧ s ≠ 0)) →
      gprmRiemannCoord P a (-2) z.1 p q r s = 0 :=
    fun _ _ _ _ h ↦ gprmRiemannCoord_of_bneg2_const P a (1 / a) hf z.2 h
  simp_rw [hS]
  have hsum0 : ∀ w : Fin 4, w ≠ 0 →
      ((if i₁ = 0 then gprmS00 P a (-2) z.1 else 0) *
          gprmRiemannCoord P a (-2) z.1 w i₂ i₃ i₄ +
        (if i₂ = 0 then gprmS00 P a (-2) z.1 else 0) *
          gprmRiemannCoord P a (-2) z.1 i₁ w i₃ i₄) +
      ((if i₃ = 0 then gprmS00 P a (-2) z.1 else 0) *
          gprmRiemannCoord P a (-2) z.1 i₁ i₂ w i₄ +
        (if i₄ = 0 then gprmS00 P a (-2) z.1 else 0) *
          gprmRiemannCoord P a (-2) z.1 i₁ i₂ i₃ w) = 0 := by
    intro w hw
    have h12 : (if i₁ = 0 then gprmS00 P a (-2) z.1 else 0) *
          gprmRiemannCoord P a (-2) z.1 w i₂ i₃ i₄ +
        (if i₂ = 0 then gprmS00 P a (-2) z.1 else 0) *
          gprmRiemannCoord P a (-2) z.1 i₁ w i₃ i₄ = 0 := by
      by_cases h1 : i₁ = 0 <;> by_cases h2 : i₂ = 0
      · subst h1; subst h2; rw [gprmRiemannCoord_antisymm_first P a (-2) z.1 0 w]; ring
      · subst h1; simp [h2, hR0 w i₂ i₃ i₄ (Or.inl ⟨hw, h2⟩)]
      · subst h2; simp [h1, hR0 i₁ w i₃ i₄ (Or.inl ⟨h1, hw⟩)]
      · simp [h1, h2]
    have h34 : (if i₃ = 0 then gprmS00 P a (-2) z.1 else 0) *
          gprmRiemannCoord P a (-2) z.1 i₁ i₂ w i₄ +
        (if i₄ = 0 then gprmS00 P a (-2) z.1 else 0) *
          gprmRiemannCoord P a (-2) z.1 i₁ i₂ i₃ w = 0 := by
      by_cases h3 : i₃ = 0 <;> by_cases h4 : i₄ = 0
      · subst h3; subst h4; rw [gprmRiemannCoord_antisymm_last P a (-2) z.1 i₁ i₂ 0 w]; ring
      · subst h3; simp [h4, hR0 i₁ i₂ w i₄ (Or.inr ⟨hw, h4⟩)]
      · subst h4; simp [h3, hR0 i₁ i₂ i₃ w (Or.inr ⟨h3, hw⟩)]
      · simp [h3, h4]
    linarith
  by_cases hu : u = 0 <;> by_cases hv : v = 0
  · subst hu; subst hv; ring
  · subst hu
    simp only [hv, true_and, false_and, ↓reduceIte]
    linear_combination hsum0 v hv
  · subst hv
    simp only [hu, true_and, false_and, ↓reduceIte]
    linear_combination -(hsum0 u hu)
  · simp only [hu, hv, false_and, ↓reduceIte]; ring

end Theorem4_6

end Papers.arxiv_1703_10734
