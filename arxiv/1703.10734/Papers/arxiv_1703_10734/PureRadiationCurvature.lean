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

public import Papers.arxiv_1703_10734.PureRadiationCovDeriv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 1): Curvature Properties of the Pure Radiation Metric (Theorem 3.1(i)–(iv))

Formalizes parts (i) through (iv) of Theorem 3.1 (`\label{mainthm}`, `main.tex` lines 305–315)
for the pure radiation metric `\eqref{prm}` (`prmMetric`), together with shared coordinate-expansion
and Deszcz endomorphism helpers used across Section 3.

## Main declarations

* **Coordinate expansion and vanishing helpers**:
  `Papers.«arxiv-1703.10734».covDeriv02_coord_expand`,
  `Papers.«arxiv-1703.10734».covDeriv04_coord_expand`,
  `Papers.«arxiv-1703.10734».covDeriv04_eq_zero_of_coord`,
  `Papers.«arxiv-1703.10734».prmRiemannEntry_zero_of`,
  `Papers.«arxiv-1703.10734».prmRiemannEntry_zero_of_one`,
  `Papers.«arxiv-1703.10734».prmWeylEntry_zero_of`,
  `Papers.«arxiv-1703.10734».prmWeylEntry_zero_of_one`,
  `Papers.«arxiv-1703.10734».prmProjectiveEntry_zero_of`,
  `Papers.«arxiv-1703.10734».prmProjectiveEntry_zero_last_one`,
  `Papers.«arxiv-1703.10734».prmNablaREntry_of_ord`,
  `Papers.«arxiv-1703.10734».prmNablaCEntry_of_ord`,
  `Papers.«arxiv-1703.10734».prmNablaCEntry_antisymm_first`,
  `Papers.«arxiv-1703.10734».prmNablaCEntry_antisymm_last`,
  `Papers.«arxiv-1703.10734».coordOneForm4_zero_curvatureEndo04_prm`,
  `Papers.«arxiv-1703.10734».curvatureEndo04_prm_coordField4_ne_zero`,
  `Papers.«arxiv-1703.10734».deszcz02_prm_ricci_eq_zero_of`,
  `Papers.«arxiv-1703.10734».deszcz04_prm_eq_zero_of`,
  `Papers.«arxiv-1703.10734».deszcz04_prm_right_riemann_eq_zero_of`,
  `Papers.«arxiv-1703.10734».deszcz04_prm_right_conformal_eq_zero_of`,
  `Papers.«arxiv-1703.10734».deszcz04_prm_projective_eq_zero_of`
* **Theorem 3.1(i)–(iv)**:
  `Papers.«arxiv-1703.10734».isCodazziBilin_prmMetric_iff`,
  `Papers.«arxiv-1703.10734».not_isCodazziBilin_prmMetric`,
  `Papers.«arxiv-1703.10734».isCyclicParallelSumBilin_prmMetric_iff`,
  `Papers.«arxiv-1703.10734».not_isCyclicParallelSumBilin_prmMetric`,
  `Papers.«arxiv-1703.10734».isVenziOneForm_prmMetric_riemann`,
  `Papers.«arxiv-1703.10734».isVenziOneForm_prmMetric_conformal`,
  `Papers.«arxiv-1703.10734».isVenziOneForm_prmMetric_projective`,
  `Papers.«arxiv-1703.10734».isVenziSpace_prmMetric_riemann`,
  `Papers.«arxiv-1703.10734».isVenziSpace_prmMetric_conformal`,
  `Papers.«arxiv-1703.10734».isVenziSpace_prmMetric_projective`,
  `Papers.«arxiv-1703.10734».areCurvatureTwoFormsRecurrentWith_prmMetric_riemann`,
  `Papers.«arxiv-1703.10734».isLocallySymmetric_prmMetric_iff`,
  `Papers.«arxiv-1703.10734».not_isLocallySymmetric_prmMetric`,
  `Papers.«arxiv-1703.10734».isConformallySymmetric_prmMetric_iff`,
  `Papers.«arxiv-1703.10734».not_isConformallySymmetric_prmMetric`,
  `Papers.«arxiv-1703.10734».isSemisymmetricManifold_prmMetric`,
  `Papers.«arxiv-1703.10734».isSemisymmetric02_prm_riemann_ricci`,
  `Papers.«arxiv-1703.10734».isSemisymmetric04_prm_riemann_conformal`,
  `Papers.«arxiv-1703.10734».isSemisymmetric04_prm_riemann_projective`,
  `Papers.«arxiv-1703.10734».isSemisymmetric04_prm_conformal_riemann`,
  `Papers.«arxiv-1703.10734».isSemisymmetric02_prm_conformal_ricci`,
  `Papers.«arxiv-1703.10734».isSemisymmetric04_prm_conformal_conformal`,
  `Papers.«arxiv-1703.10734».isSemisymmetric04_prm_conformal_projective`,
  `Papers.«arxiv-1703.10734».isSemisymmetric02_prm_projective_ricci`

## Source correspondence

`main.tex` (`arXiv:1703.10734v1`), Section 3 (`\label{com}`,
lines 305–315). All declarations hold under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti.Manifold
open TopologicalSpace (Opens)
open TopologicalSpace.Opens
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1703_10734

section PrmCurvaturePart1

variable (w : Coord4 → ℝ) (hw_smooth : ContDiffOn ℝ ∞ w halfSpace4)
  (hw_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂)
  (p : ℝ) (hp : p ≠ 0)

/-! ### 1. Coordinate Expansions, Component Vanishing, and Deszcz Helpers -/

/-- Expand `covDeriv02 g Z z v x₁ x₂` in the coordinate basis `coordField4` on `halfSpace4`. -/
theorem covDeriv02_coord_expand
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Coord4)) (M := halfSpace4))
    (Z : (x : halfSpace4) → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) x))
    (z : halfSpace4) (v x₁ x₂ : TangentSpace 𝓘(ℝ, Coord4) z) :
    covDeriv02 g Z z v x₁ x₂ =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        (coordOneForm4 a z v * coordOneForm4 b z x₁ * coordOneForm4 c z x₂) *
          covDeriv02 g Z z (coordField4 a z) (coordField4 b z) (coordField4 c z) := by
  simp only [covDeriv02_def]
  conv_lhs => rw [tangent_eq_sum_coordField4 z v]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  conv_lhs => rw [tangent_eq_sum_coordField4 z x₁]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  conv_lhs => rw [tangent_eq_sum_coordField4 z x₂]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

/-- Expand `covDeriv04 g D z v x₁ x₂ x₃ x₄` in the coordinate basis `coordField4` on
`halfSpace4`. -/
theorem covDeriv04_coord_expand
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Coord4)) (M := halfSpace4))
    (D : (x : halfSpace4) → Tensor04 (TangentSpace 𝓘(ℝ, Coord4) x))
    (z : halfSpace4) (v x₁ x₂ x₃ x₄ : TangentSpace 𝓘(ℝ, Coord4) z) :
    covDeriv04 g D z v x₁ x₂ x₃ x₄ =
      ∑ v₀ : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        (coordOneForm4 v₀ z v * coordOneForm4 a z x₁ * coordOneForm4 b z x₂ *
          coordOneForm4 c z x₃ * coordOneForm4 d z x₄) *
        covDeriv04 g D z (coordField4 v₀ z) (coordField4 a z) (coordField4 b z)
          (coordField4 c z) (coordField4 d z) := by
  conv_lhs => rw [tangent_eq_sum_coordField4 z v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
  conv_lhs => rw [tangent_eq_sum_coordField4 z x₁]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  conv_lhs => rw [tangent_eq_sum_coordField4 z x₂]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  conv_lhs => rw [tangent_eq_sum_coordField4 z x₃]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  conv_lhs => rw [tangent_eq_sum_coordField4 z x₄]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ by ring

/-- If `covDeriv04 g D z` vanishes on all coordinate basis 5-tuples, then `covDeriv04 g D z = 0`. -/
theorem covDeriv04_eq_zero_of_coord
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Coord4)) (M := halfSpace4))
    (D : (x : halfSpace4) → Tensor04 (TangentSpace 𝓘(ℝ, Coord4) x)) (z : halfSpace4)
    (h : ∀ v₀ a b c d : Fin 4,
      covDeriv04 g D z (coordField4 v₀ z) (coordField4 a z) (coordField4 b z)
        (coordField4 c z) (coordField4 d z) = 0) :
    covDeriv04 g D z = 0 := by
  ext v x₁ x₂ x₃ x₄
  rw [covDeriv04_coord_expand g D z v x₁ x₂ x₃ x₄, LinearMap.zero_apply, LinearMap.zero_apply,
    LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun v₀ _ ↦ Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
    Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
  rw [h v₀ a b c d, mul_zero]

theorem prmRiemannEntry_zero_of (z : Coord4) {i j l m : Fin 4}
    (h : (i ≠ 0 ∧ j ≠ 0) ∨ (l ≠ 0 ∧ m ≠ 0)) : prmRiemannEntry w z i j l m = 0 := by
  have hb : ∀ a b c d : Fin 4, ((a ≠ 0 ∧ b ≠ 0) ∨ (c ≠ 0 ∧ d ≠ 0)) →
      prmRiemannBasic w z a b c d = 0 := fun a b c d h' ↦ by
    have hn : ¬(a = 0 ∧ c = 0) := fun ⟨ha, hc⟩ ↦ h'.elim (fun h1 ↦ h1.1 ha) (fun h2 ↦ h2.1 hc)
    simp [prmRiemannBasic_def, hn]
  simp only [prmRiemannEntry_def, hb i j l m h,
    hb j i l m (h.elim (fun h1 ↦ Or.inl ⟨h1.2, h1.1⟩) Or.inr),
    hb i j m l (h.elim Or.inl (fun h2 ↦ Or.inr ⟨h2.2, h2.1⟩)),
    hb j i m l (h.elim (fun h1 ↦ Or.inl ⟨h1.2, h1.1⟩) (fun h2 ↦ Or.inr ⟨h2.2, h2.1⟩))]
  ring

theorem prmRiemannEntry_zero_of_one (z : Coord4) {i j l m : Fin 4}
    (h : i = 1 ∨ j = 1 ∨ l = 1 ∨ m = 1) : prmRiemannEntry w z i j l m = 0 := by
  have hb : ∀ a b c d : Fin 4, (a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1) →
      prmRiemannBasic w z a b c d = 0 := fun a b c d h' ↦ by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first | exact absurd h' (by decide) | simp [prmRiemannBasic_def]
  rcases h with rfl | rfl | rfl | rfl <;>
    (rw [prmRiemannEntry_def, hb _ _ _ _ (by simp), hb _ _ _ _ (by simp),
      hb _ _ _ _ (by simp), hb _ _ _ _ (by simp)]; ring)

theorem prmWeylEntry_zero_of (z : Coord4) {i j l m : Fin 4}
    (h : (i ≠ 0 ∧ j ≠ 0) ∨ (l ≠ 0 ∧ m ≠ 0)) : prmWeylEntry w z i j l m = 0 := by
  have hb : ∀ a b c d : Fin 4, ((a ≠ 0 ∧ b ≠ 0) ∨ (c ≠ 0 ∧ d ≠ 0)) →
      prmWeylBasic w z a b c d = 0 := fun a b c d h' ↦ by
    have hn : ¬(a = 0 ∧ c = 0) := fun ⟨ha, hc⟩ ↦ h'.elim (fun h1 ↦ h1.1 ha) (fun h2 ↦ h2.1 hc)
    simp [prmWeylBasic_def, hn]
  simp only [prmWeylEntry_def, hb i j l m h,
    hb j i l m (h.elim (fun h1 ↦ Or.inl ⟨h1.2, h1.1⟩) Or.inr),
    hb i j m l (h.elim Or.inl (fun h2 ↦ Or.inr ⟨h2.2, h2.1⟩)),
    hb j i m l (h.elim (fun h1 ↦ Or.inl ⟨h1.2, h1.1⟩) (fun h2 ↦ Or.inr ⟨h2.2, h2.1⟩))]
  ring

theorem prmWeylEntry_zero_of_one (z : Coord4) {i j l m : Fin 4}
    (h : i = 1 ∨ j = 1 ∨ l = 1 ∨ m = 1) : prmWeylEntry w z i j l m = 0 := by
  have hb : ∀ a b c d : Fin 4, (a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1) →
      prmWeylBasic w z a b c d = 0 := fun a b c d h' ↦ by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first | exact absurd h' (by decide) | simp [prmWeylBasic_def]
  rcases h with rfl | rfl | rfl | rfl <;>
    (rw [prmWeylEntry_def, hb _ _ _ _ (by simp), hb _ _ _ _ (by simp),
      hb _ _ _ _ (by simp), hb _ _ _ _ (by simp)]; ring)

theorem prmProjectiveEntry_zero_of (z : Coord4) {i j l m : Fin 4}
    (h : (i ≠ 0 ∧ j ≠ 0) ∨ (l ≠ 0 ∧ m ≠ 0)) : prmProjectiveEntry w p z i j l m = 0 := by
  have hb : ∀ a b c d : Fin 4, ((a ≠ 0 ∧ b ≠ 0) ∨ (c ≠ 0 ∧ d ≠ 0)) →
      prmProjectiveBasic w p z a b c d = 0 := fun a b c d h' ↦ by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first | exact absurd h' (by decide) | simp [prmProjectiveBasic_def]
  rcases h with ⟨hi, hj⟩ | ⟨hl, hm⟩
  · rw [prmProjectiveEntry_def, hb i j l m (Or.inl ⟨hi, hj⟩), hb j i l m (Or.inl ⟨hj, hi⟩),
      sub_self]
  · rw [prmProjectiveEntry_def, hb i j l m (Or.inr ⟨hl, hm⟩), hb j i l m (Or.inr ⟨hl, hm⟩),
      sub_self]

theorem prmProjectiveEntry_zero_last_one (z : Coord4) {i j l m : Fin 4}
    (h : l = 1 ∨ m = 1) : prmProjectiveEntry w p z i j l m = 0 := by
  have hb : ∀ a b c d : Fin 4, (c = 1 ∨ d = 1) →
      prmProjectiveBasic w p z a b c d = 0 := fun a b c d h' ↦ by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first | exact absurd h' (by decide) | simp [prmProjectiveBasic_def]
  rw [prmProjectiveEntry_def, hb i j l m h, hb j i l m h, sub_zero]

theorem prmNablaREntry_of_ord (v₀ : Fin 4) (z : Coord4) {a b c d : Fin 4}
    (hab : a < b) (hcd : c < d) (hord : a < c ∨ (a = c ∧ b ≤ d)) :
    prmNablaREntry w p v₀ z a b c d = prmNablaROrdered w p v₀ z a b c d := by
  rw [prmNablaREntry_def]
  have hnot : ¬(a = b ∨ c = d) := not_or.mpr ⟨hab.ne, hcd.ne⟩
  have hnotsw : ¬(c < a ∨ (c = a ∧ d < b)) := by
    rcases hord with h1 | ⟨rfl, h2⟩
    · exact not_or.mpr ⟨not_lt_of_gt h1, fun ⟨he, _⟩ ↦ h1.ne he.symm⟩
    · exact not_or.mpr ⟨lt_irrefl a, fun ⟨_, hl⟩ ↦ not_lt_of_ge h2 hl⟩
  simp only [hnot, ↓reduceIte, min_eq_left hab.le, max_eq_right hab.le,
    min_eq_left hcd.le, max_eq_right hcd.le, hnotsw, hab, hcd, one_mul]

theorem prmNablaCEntry_of_ord (v₀ : Fin 4) (z : Coord4) {a b c d : Fin 4}
    (hab : a < b) (hcd : c < d) (hord : a < c ∨ (a = c ∧ b ≤ d)) :
    prmNablaCEntry w p v₀ z a b c d = prmNablaCOrdered w p v₀ z a b c d := by
  rw [prmNablaCEntry_def]
  have hnot : ¬(a = b ∨ c = d) := not_or.mpr ⟨hab.ne, hcd.ne⟩
  have hnotsw : ¬(c < a ∨ (c = a ∧ d < b)) := by
    rcases hord with h1 | ⟨rfl, h2⟩
    · exact not_or.mpr ⟨not_lt_of_gt h1, fun ⟨he, _⟩ ↦ h1.ne he.symm⟩
    · exact not_or.mpr ⟨lt_irrefl a, fun ⟨_, hl⟩ ↦ not_lt_of_ge h2 hl⟩
  simp only [hnot, ↓reduceIte, min_eq_left hab.le, max_eq_right hab.le,
    min_eq_left hcd.le, max_eq_right hcd.le, hnotsw, hab, hcd, one_mul]

theorem prmNablaCEntry_antisymm_first (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) :
    prmNablaCEntry w p v₀ z i j l m = -prmNablaCEntry w p v₀ z j i l m := by
  by_cases h : i = j ∨ l = m
  · simp [prmNablaCEntry_def, h, h.imp Eq.symm id]
  · push Not at h
    simp only [prmNablaCEntry_def, h.1, h.2, h.1.symm, or_self, ↓reduceIte,
      min_comm j i, max_comm j i]
    rcases lt_or_gt_of_ne h.1 with hij | hji
    · simp only [hij, not_lt.mpr (le_of_lt hij), ↓reduceIte]; split_ifs <;> ring
    · simp only [hji, not_lt.mpr (le_of_lt hji), ↓reduceIte]; split_ifs <;> ring

theorem prmNablaCEntry_antisymm_last (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) :
    prmNablaCEntry w p v₀ z i j l m = -prmNablaCEntry w p v₀ z i j m l := by
  by_cases h : i = j ∨ l = m
  · simp [prmNablaCEntry_def, h, h.imp id Eq.symm]
  · push Not at h
    simp only [prmNablaCEntry_def, h.1, h.2, h.2.symm, or_self, ↓reduceIte,
      min_comm m l, max_comm m l]
    rcases lt_or_gt_of_ne h.2 with hlm | hml
    · simp only [hlm, not_lt.mpr (le_of_lt hlm), ↓reduceIte]; split_ifs <;> ring
    · simp only [hml, not_lt.mpr (le_of_lt hml), ↓reduceIte]; split_ifs <;> ring

private theorem prm_pd_eq_zero_of_diff {φ : Coord4 → ℝ} (hsm : ContDiffOn ℝ ∞ φ halfSpace4)
    (h0 : ∀ y : halfSpace4, φ y.1 = 0) (k : Fin 4) (y : halfSpace4) :
    partialDeriv k φ y.1 = 0 := by
  have hd : DifferentiableAt ℝ φ y.1 :=
    (hsm.contDiffAt (halfSpace4.isOpen.mem_nhds y.2)).differentiableAt (by simp)
  rw [partialDeriv_congr_on y.2 hd (fun z hz ↦ h0 ⟨z, hz⟩) k, partialDeriv_const]

include hw_smooth hw_indep_r in
private theorem prm_pd_w_comm_loc (a b : Fin 4) (is : List (Fin 4)) {z : Coord4}
    (hz : z ∈ halfSpace4) :
    partialDeriv a (partialDeriv b (pd is w)) z =
      partialDeriv b (partialDeriv a (pd is w)) z := by
  let P := prmBaseFun w hw_smooth hw_indep_r 1 one_ne_zero
  have hwP : P.w = w := prmBaseFun_w w hw_smooth hw_indep_r 1 one_ne_zero
  have h := P.pd_w_comm a b is hz
  rwa [hwP] at h

include hw_smooth hw_indep_r in
private theorem prm_differentiableAt_pd_w_loc (is : List (Fin 4)) {z : Coord4}
    (hz : z ∈ halfSpace4) : DifferentiableAt ℝ (pd is w) z := by
  let P := prmBaseFun w hw_smooth hw_indep_r 1 one_ne_zero
  have hwP : P.w = w := prmBaseFun_w w hw_smooth hw_indep_r 1 one_ne_zero
  have h := P.differentiableAt_pd_w is hz
  rwa [hwP] at h

private theorem pd_zero_loc (φ : Coord4 → ℝ) : pd [] φ = φ := funext (pd_nil φ)

private theorem pd_singleton_loc (i : Fin 4) (φ : Coord4 → ℝ) :
    pd [i] φ = partialDeriv i φ :=
  funext fun z ↦ by simp [pd_cons, pd_nil]

include hw_smooth hw_indep_r in
private theorem prm_pd_w_comm23_loc (a b c : Fin 4) {z : Coord4} (hz : z ∈ halfSpace4) :
    pd [a, b, c] w z = pd [a, c, b] w z := by
  have h := prm_pd_w_comm_loc w hw_smooth hw_indep_r c b [a] hz
  rw [pd_singleton_loc] at h
  simpa only [pd_cons, pd_nil] using h

include hw_smooth hw_indep_r in
private theorem prm_pd_w_comm12_loc (a b c : Fin 4) {z : Coord4} (hz : z ∈ halfSpace4) :
    pd [a, b, c] w z = pd [b, a, c] w z := by
  have heq : ∀ y ∈ halfSpace4, pd [a, b] w y = pd [b, a] w y := fun y hy ↦ by
    have h := prm_pd_w_comm_loc w hw_smooth hw_indep_r b a [] hy
    rw [pd_zero_loc] at h
    simpa only [pd_cons, pd_nil] using h
  have hd : DifferentiableAt ℝ (pd [a, b] w) z :=
    prm_differentiableAt_pd_w_loc w hw_smooth hw_indep_r [a, b] hz
  have hc := partialDeriv_congr_on hz hd heq c
  simpa only [partialDeriv_pd, List.cons_append, List.nil_append] using hc

theorem coordOneForm4_zero_curvatureEndo04_prm (z : halfSpace4)
    (D : Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z))
    (hD1 : ∀ u v q : Fin 4,
      D (coordField4 u z) (coordField4 v z) (coordField4 q z) (coordField4 1 z) = 0)
    (x₁ x₂ x₃ : TangentSpace 𝓘(ℝ, Coord4) z) :
    coordOneForm4 0 z (curvatureEndo04 (prmMetric w hw_smooth hw_indep_r p hp) z D x₁ x₂ x₃) =
      0 := by
  rw [tangent_eq_sum_coordField4 z x₁, tangent_eq_sum_coordField4 z x₂,
    tangent_eq_sum_coordField4 z x₃]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦
    mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _ ?_))
  rw [prmMetric_def, curvatureEndo04_gprm_coordField4, map_sum]
  simp only [map_smul, smul_eq_mul, coordOneForm4_basis, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, gprmInv_prm_eq w hw_smooth hw_indep_r p hp z.2]
  have hrow : ∀ m : Fin 4, prmInvEntry w p z.1 0 m = if m = 1 then (1 : ℝ) else 0 := fun m ↦ by
    fin_cases m <;> simp [prmInvEntry_def]
  simp_rw [hrow]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact hD1 _ _ _

theorem curvatureEndo04_prm_coordField4_ne_zero (z : halfSpace4)
    (D : Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z))
    (hD_lm : ∀ u v q m : Fin 4, q ≠ 0 → m ≠ 0 →
      D (coordField4 u z) (coordField4 v z) (coordField4 q z) (coordField4 m z) = 0)
    (u v : Fin 4) {q : Fin 4} (hq : q ≠ 0) :
    curvatureEndo04 (prmMetric w hw_smooth hw_indep_r p hp) z D
        (coordField4 u z) (coordField4 v z) (coordField4 q z) =
      D (coordField4 u z) (coordField4 v z) (coordField4 q z) (coordField4 0 z) •
        coordField4 1 z := by
  rw [prmMetric_def, curvatureEndo04_gprm_coordField4, Fin.sum_univ_four]
  have hm : ∀ k : Fin 4,
      ∑ m : Fin 4, gprmInv (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2)) (-2) z.1 k m *
          D (coordField4 u z) (coordField4 v z) (coordField4 q z) (coordField4 m z) =
        prmInvEntry w p z.1 k 0 *
          D (coordField4 u z) (coordField4 v z) (coordField4 q z) (coordField4 0 z) := fun k ↦ by
    rw [Fin.sum_univ_four]
    simp_rw [gprmInv_prm_eq w hw_smooth hw_indep_r p hp z.2,
      hD_lm u v q 1 hq (by decide), hD_lm u v q 2 hq (by decide), hD_lm u v q 3 hq (by decide)]
    ring
  simp_rw [hm, prmInvEntry_def]
  simp

theorem deszcz02_prm_ricci_eq_zero_of (z : halfSpace4)
    (D : Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z))
    (hD1 : ∀ u v q : Fin 4,
      D (coordField4 u z) (coordField4 v z) (coordField4 q z) (coordField4 1 z) = 0) :
    deszcz02 (prmMetric w hw_smooth hw_indep_r p hp) z D
      (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z) = 0 := by
  have hS : ∀ a b : TangentSpace 𝓘(ℝ, Coord4) z,
      ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z a b =
        prmRicciEntry w p z.1 0 0 * (coordOneForm4 0 z a * coordOneForm4 0 z b) := by
    intro a b
    rw [tangent_eq_sum_coordField4 z a, tangent_eq_sum_coordField4 z b]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      ricciTensor02_prmMetric_eq, coordOneForm4_basis]
    simp [Fin.sum_univ_four, prmRicciEntry_def]; ring
  ext x₁ x₂ u v
  simp only [deszcz02_apply, LinearMap.zero_apply, hS,
    coordOneForm4_zero_curvatureEndo04_prm w hw_smooth hw_indep_r p hp z D hD1]
  ring

theorem deszcz04_prm_eq_zero_of (z : halfSpace4)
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
    deszcz04 (prmMetric w hw_smooth hw_indep_r p hp) z D H = 0 := by
  have hD1 : ∀ u v q : Fin 4,
      D (coordField4 u z) (coordField4 v z) (coordField4 q z) (coordField4 1 z) = 0 :=
    fun u v q ↦ (hD_one u v q).1
  have hpair : ∀ u v a b c d : Fin 4,
      let L := curvatureEndo04 (prmMetric w hw_smooth hw_indep_r p hp) z D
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
        rw [coordOneForm4_zero_curvatureEndo04_prm w hw_smooth hw_indep_r p hp z D hD1, zero_mul]
      · rw [hH_zero k x c d (Or.inl ⟨hk0, hx⟩), mul_zero]
    have hL_ne : ∀ x : Fin 4, x ≠ 0 → ∃ α : ℝ, L (coordField4 x z) = α • coordField4 1 z :=
      fun x hx ↦ ⟨_, curvatureEndo04_prm_coordField4_ne_zero w hw_smooth hw_indep_r p hp z D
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

theorem deszcz04_prm_right_riemann_eq_zero_of (z : halfSpace4)
    (D : Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z))
    (hD_lm : ∀ u v q m : Fin 4, q ≠ 0 → m ≠ 0 →
      D (coordField4 u z) (coordField4 v z) (coordField4 q z) (coordField4 m z) = 0)
    (hD_one : ∀ u v q : Fin 4,
      D (coordField4 u z) (coordField4 v z) (coordField4 q z) (coordField4 1 z) = 0 ∧
      D (coordField4 u z) (coordField4 v z) (coordField4 1 z) (coordField4 q z) = 0) :
    deszcz04 (prmMetric w hw_smooth hw_indep_r p hp) z D
      (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z) = 0 :=
  deszcz04_prm_eq_zero_of w hw_smooth hw_indep_r p hp z D _ hD_lm hD_one
    (fun a b c d ↦ riemannTensor04_antisymm_first _ z a b c d)
    (fun a b c d ↦ riemannTensor04_swap_pairs _ z a b c d)
    (fun i j l m h ↦ by rw [riemannTensor04_prmMetric_eq]; exact prmRiemannEntry_zero_of w z.1 h)
    (fun i j l m h ↦ by
      rw [riemannTensor04_prmMetric_eq]; exact prmRiemannEntry_zero_of_one w z.1 h)

theorem deszcz04_prm_right_conformal_eq_zero_of (z : halfSpace4)
    (D : Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z))
    (hD_lm : ∀ u v q m : Fin 4, q ≠ 0 → m ≠ 0 →
      D (coordField4 u z) (coordField4 v z) (coordField4 q z) (coordField4 m z) = 0)
    (hD_one : ∀ u v q : Fin 4,
      D (coordField4 u z) (coordField4 v z) (coordField4 q z) (coordField4 1 z) = 0 ∧
      D (coordField4 u z) (coordField4 v z) (coordField4 1 z) (coordField4 q z) = 0) :
    deszcz04 (prmMetric w hw_smooth hw_indep_r p hp) z D
      (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z) = 0 :=
  deszcz04_prm_eq_zero_of w hw_smooth hw_indep_r p hp z D _ hD_lm hD_one
    (fun a b c d ↦ conformalCurvature04_antisymm_first _ z a b c d)
    (fun a b c d ↦ conformalCurvature04_swap_pairs _ z a b c d)
    (fun i j l m h ↦ by rw [conformalCurvature04_prmMetric_eq]; exact prmWeylEntry_zero_of w z.1 h)
    (fun i j l m h ↦ by
      rw [conformalCurvature04_prmMetric_eq]; exact prmWeylEntry_zero_of_one w z.1 h)

theorem deszcz04_prm_projective_eq_zero_of (z : halfSpace4)
    (D : Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z))
    (hD_skew : ∀ u v a b, D u v a b = -D u v b a)
    (hDR : deszcz04 (prmMetric w hw_smooth hw_indep_r p hp) z D
      (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z) = 0)
    (hDS : deszcz02 (prmMetric w hw_smooth hw_indep_r p hp) z D
      (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z) = 0) :
    deszcz04 (prmMetric w hw_smooth hw_indep_r p hp) z D
      (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z) = 0 := by
  let g := prmMetric w hw_smooth hw_indep_r p hp
  have hdim : (Module.finrank ℝ Coord4 : ℝ) = 4 := by exact_mod_cast finrank_coord4
  have hDg : ∀ u v a b, g z (curvatureEndo04 g z D u v a) b +
      g z a (curvatureEndo04 g z D u v b) = 0 := fun u v a b ↦ by
    rw [g.apply_comm z a, apply_curvatureEndo04_apply, apply_curvatureEndo04_apply,
      hD_skew u v a b]
    ring
  ext x₁ x₂ x₃ x₄ u v
  have hR : deszcz04 g z D (riemannTensor04 g z) x₁ x₂ x₃ x₄ u v = 0 := by rw [hDR]; simp
  have hS1 : deszcz02 g z D (ricciTensor02 g z) x₂ x₃ u v = 0 := by rw [hDS]; simp
  have hS2 : deszcz02 g z D (ricciTensor02 g z) x₁ x₃ u v = 0 := by rw [hDS]; simp
  simp only [deszcz04_apply, deszcz02_apply, LinearMap.zero_apply] at hR hS1 hS2 ⊢
  simp only [projectiveCurvature04_apply, hdim]
  linear_combination hR - (1 / 3 : ℝ) * (g z x₁ x₄ * hS1 - g z x₂ x₄ * hS2 -
    hDg u v x₁ x₄ * ricciTensor02 g z x₂ x₃ + hDg u v x₂ x₄ * ricciTensor02 g z x₁ x₃)

/-! ### 2. Theorem 3.1(i)–(iv): Codazzi/Cyclic, Venzi Spaces, and Semisymmetry -/

include hp in
/-- Theorem 3.1(i) (part 1, `main.tex` line 309): the Ricci tensor of `prmMetric` is of Codazzi
type if and only if `∂_x(w₃₃ + w₄₄) = 0` and `∂_y(w₃₃ + w₄₄) = 0` everywhere. -/
theorem isCodazziBilin_prmMetric_iff :
    IsCodazziBilin (prmMetric w hw_smooth hw_indep_r p hp)
        (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) ↔
      ∀ z : halfSpace4,
        pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1 = 0 ∧
        pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1 = 0 := by
  rw [isCodazziBilin_iff]
  constructor
  · intro h z
    have h02 := h z (coordField4 0 z) (coordField4 2 z) (coordField4 0 z)
    have h03 := h z (coordField4 0 z) (coordField4 3 z) (coordField4 0 z)
    rw [covDeriv02_prm_ricci_eq, covDeriv02_prm_ricci_eq] at h02 h03
    simp only [prmNablaSEntry_def] at h02 h03
    have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
    constructor
    · have hdiff : p ^ 2 * z.1 2 * (pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1) = 0 := by
        linarith
      exact (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (pow_ne_zero 2 hp) hx0)
    · have hdiff : p ^ 2 * z.1 2 * (pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1) = 0 := by
        linarith
      exact (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (pow_ne_zero 2 hp) hx0)
  · intro h z x₁ x₂ x₃
    have ⟨h2, h3⟩ := h z
    rw [covDeriv02_coord_expand, covDeriv02_coord_expand]
    have hmatch : ∀ a b c : Fin 4,
        prmNablaSEntry w p a z.1 b c = prmNablaSEntry w p b z.1 a c := fun a b c ↦ by
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, prmNablaSEntry_def] <;>
        first | linear_combination (-(p ^ 2 * z.1 2 / 2)) * h2 |
          linear_combination (p ^ 2 * z.1 2 / 2) * h2 |
          linear_combination (-(p ^ 2 * z.1 2 / 2)) * h3 |
          linear_combination (p ^ 2 * z.1 2 / 2) * h3
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    rw [covDeriv02_prm_ricci_eq, covDeriv02_prm_ricci_eq, hmatch a b c]; ring

include hp in
/-- Theorem 3.1(i) (negated Codazzi property): when `w₃₃ + w₄₄` depends nontrivially on `x` or
`y`, the Ricci tensor of `prmMetric` is not of Codazzi type. -/
theorem not_isCodazziBilin_prmMetric
    (h : ∃ z : halfSpace4,
      pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1 ≠ 0 ∨
      pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1 ≠ 0) :
    ¬ IsCodazziBilin (prmMetric w hw_smooth hw_indep_r p hp)
      (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) := by
  rw [isCodazziBilin_prmMetric_iff w hw_smooth hw_indep_r p hp]
  intro h0
  obtain ⟨z, hz | hz⟩ := h
  · exact hz (h0 z).1
  · exact hz (h0 z).2

include hp in
/-- Theorem 3.1(i) (part 2, `main.tex` line 309): the Ricci tensor of `prmMetric` is cyclic
parallel if and only if `w₃₃ + w₄₄ = 0` everywhere (`S = 0`). -/
theorem isCyclicParallelSumBilin_prmMetric_iff :
    IsCyclicParallelSumBilin (prmMetric w hw_smooth hw_indep_r p hp)
        (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) ↔
      ∀ z : halfSpace4, pd [2, 2] w z.1 + pd [3, 3] w z.1 = 0 := by
  rw [isCyclicParallelSumBilin_iff]
  constructor
  · intro h z
    let z' : halfSpace4 := ⟨z.1 + coordVec 1, by
      rw [mem_halfSpace4_iff]
      simp only [PiLp.add_apply, coordVec_apply, Fin.reduceEq, ↓reduceIte, add_zero]
      exact mem_halfSpace4_iff.mp z.2⟩
    have h0 := h z (coordField4 0 z) (coordField4 0 z) (coordField4 0 z)
    have h1 := h z' (coordField4 0 z') (coordField4 0 z') (coordField4 0 z')
    rw [covDeriv02_prm_ricci_eq] at h0 h1
    simp only [prmNablaSEntry_def] at h0 h1
    have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
    have hxz' : z'.1 2 = z.1 2 := by simp [z', coordVec_apply]
    have hrz' : z'.1 1 = z.1 1 + 1 := by simp [z', coordVec_apply]
    let P := prmBaseFun w hw_smooth hw_indep_r p hp
    have hwP : P.w = w := prmBaseFun_w w hw_smooth hw_indep_r p hp
    have hind : ∀ is : List (Fin 4), pd is w z'.1 = pd is w z.1 := fun is ↦ by
      rw [← hwP]
      exact P.pd_w_indep_r is z'.1 z.1 (by simp [z', coordVec_apply]) hxz'
        (by simp [z', coordVec_apply])
    rw [hxz', hrz', hind [0, 3, 3], hind [0, 2, 2], hind [2, 2], hind [3, 3]] at h1
    have hsub : 6 * p ^ 4 * (pd [2, 2] w z.1 + pd [3, 3] w z.1) = 0 := by
      have h0' : 3 * (p ^ 2 * (-(z.1 2 ^ 2 * pd [0, 3, 3] w z.1) - z.1 2 ^ 2 * pd [0, 2, 2] w z.1 +
          2 * p ^ 2 * z.1 1 * pd [2, 2] w z.1 + 2 * p ^ 2 * z.1 1 * pd [3, 3] w z.1) /
          (2 * z.1 2)) = 0 := by linarith
      have h1' : 3 * (p ^ 2 * (-(z.1 2 ^ 2 * pd [0, 3, 3] w z.1) - z.1 2 ^ 2 * pd [0, 2, 2] w z.1 +
          2 * p ^ 2 * (z.1 1 + 1) * pd [2, 2] w z.1 +
          2 * p ^ 2 * (z.1 1 + 1) * pd [3, 3] w z.1) / (2 * z.1 2)) = 0 := by linarith
      field_simp [hx0] at h0' h1'
      linarith
    exact (mul_eq_zero.mp hsub).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 4 hp))
  · intro h z x₁ x₂ x₃
    let P := prmBaseFun w hw_smooth hw_indep_r p hp
    have hwP : P.w = w := prmBaseFun_w w hw_smooth hw_indep_r p hp
    have hsm : ContDiffOn ℝ ∞ (fun y ↦ pd [2, 2] w y + pd [3, 3] w y) halfSpace4 := by
      rw [← hwP]; exact (P.contDiffOn_pd_w [2, 2]).add (P.contDiffOn_pd_w [3, 3])
    have h0 := h z
    have hpd : ∀ k : Fin 4, pd [2, 2, k] w z.1 + pd [3, 3, k] w z.1 = 0 := fun k ↦ by
      have hp0 := prm_pd_eq_zero_of_diff hsm h k z
      have hd22 := prm_differentiableAt_pd_w_loc w hw_smooth hw_indep_r [2, 2] z.2
      have hd33 := prm_differentiableAt_pd_w_loc w hw_smooth hw_indep_r [3, 3] z.2
      rw [partialDeriv_add hd22 hd33 k, partialDeriv_pd, partialDeriv_pd] at hp0
      exact hp0
    have hc0 : pd [0, 2, 2] w z.1 + pd [0, 3, 3] w z.1 = 0 := by
      have hcomm : ∀ a : Fin 4, pd [a, a, 0] w z.1 = pd [0, a, a] w z.1 := fun a ↦ by
        rw [prm_pd_w_comm23_loc w hw_smooth hw_indep_r a a 0 z.2,
          prm_pd_w_comm12_loc w hw_smooth hw_indep_r a 0 a z.2]
      rw [← hcomm 2, ← hcomm 3]; exact hpd 0
    have hc2 : pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1 = 0 := by
      rw [← prm_pd_w_comm12_loc w hw_smooth hw_indep_r 3 2 3 z.2,
        ← prm_pd_w_comm23_loc w hw_smooth hw_indep_r 3 3 2 z.2]
      exact hpd 2
    have hc3 := hpd 3
    have hx0 := halfSpace4_x_ne_zero z
    have hNS : ∀ v₀ i j : Fin 4, prmNablaSEntry w p v₀ z.1 i j = 0 := fun v₀ i j ↦ by
      fin_cases v₀ <;> fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, prmNablaSEntry_def] <;>
        first
        | (field_simp [hx0]; linear_combination -(p ^ 2 * z.1 2 ^ 2) * hc0 +
            (2 * p ^ 4 * z.1 1) * h0)
        | linear_combination -(p ^ 2 * z.1 2 / 2) * hc2 + (p ^ 2 / 2) * h0
        | linear_combination -(p ^ 2 * z.1 2 / 2) * hc3
        | linear_combination (p ^ 2 / 2) * h0
    have hcov0 : ∀ v a b, covDeriv02 (prmMetric w hw_smooth hw_indep_r p hp)
        (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) z v a b = 0 := fun v a b ↦ by
      rw [covDeriv02_coord_expand]
      refine Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦
        Finset.sum_eq_zero fun i₃ _ ↦ ?_
      rw [covDeriv02_prm_ricci_eq, hNS, mul_zero]
    rw [hcov0 x₁ x₂ x₃, hcov0 x₂ x₃ x₁, hcov0 x₃ x₁ x₂]; ring

include hp in
/-- Theorem 3.1(i) (negated cyclic parallel property): whenever `w₃₃ + w₄₄` is somewhere nonzero,
the Ricci tensor of `prmMetric` is not cyclic parallel. -/
theorem not_isCyclicParallelSumBilin_prmMetric
    (h : ∃ z : halfSpace4, pd [2, 2] w z.1 + pd [3, 3] w z.1 ≠ 0) :
    ¬ IsCyclicParallelSumBilin (prmMetric w hw_smooth hw_indep_r p hp)
      (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) := by
  rw [isCyclicParallelSumBilin_prmMetric_iff w hw_smooth hw_indep_r p hp]; push Not; exact h

private theorem isVenziOneForm_prm_du_of
    (D : (z : halfSpace4) → Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z))
    (hskew : ∀ z a b c d, D z a b c d = -D z b a c d)
    (hzero : ∀ z i j l m, i ≠ 0 → j ≠ 0 →
      D z (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) = 0)
    (c : halfSpace4 → ℝ) :
    IsVenziOneForm (prmMetric w hw_smooth hw_indep_r p hp) D (fun z ↦ c z • coordOneForm4 0 z) := by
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
    have h := hskew z (coordField4 0 z) (coordField4 0 z) v₄ v₅; linarith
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

private theorem isVenziSpace_prm_of
    (D : (z : halfSpace4) → Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z))
    (h : IsVenziOneForm (prmMetric w hw_smooth hw_indep_r p hp) D (fun _ ↦ coordOneForm4 0 _)) :
    IsVenziSpace (prmMetric w hw_smooth hw_indep_r p hp) D := by
  rw [isVenziSpace_iff_exists_ne_zero]
  let z₀ : halfSpace4 := ⟨coordVec 2, by simp [mem_halfSpace4_iff, coordVec_apply]⟩
  exact ⟨coordOneForm4 0, fun heq ↦ coordOneForm4_ne_zero 0 z₀ (congrFun heq z₀), h⟩

/-- Theorem 3.1(ii) (`main.tex` line 311): `c • du` is a Venzi 1-form for `R` on `prmMetric` for
any scalar function `c : halfSpace4 → ℝ`. -/
theorem isVenziOneForm_prmMetric_riemann (c : halfSpace4 → ℝ) :
    IsVenziOneForm (prmMetric w hw_smooth hw_indep_r p hp)
      (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) (fun z ↦ c z • coordOneForm4 0 z) :=
  isVenziOneForm_prm_du_of w hw_smooth hw_indep_r p hp _
    (fun z ↦ riemannTensor04_antisymm_first _ z)
    (fun z i j l m hi hj ↦ by
      rw [riemannTensor04_prmMetric_eq]
      exact prmRiemannEntry_zero_of w z.1 (Or.inl ⟨hi, hj⟩)) c

/-- Theorem 3.1(ii): `c • du` is a Venzi 1-form for `C` on `prmMetric`. -/
theorem isVenziOneForm_prmMetric_conformal (c : halfSpace4 → ℝ) :
    IsVenziOneForm (prmMetric w hw_smooth hw_indep_r p hp)
      (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp))
      (fun z ↦ c z • coordOneForm4 0 z) :=
  isVenziOneForm_prm_du_of w hw_smooth hw_indep_r p hp _
    (fun z ↦ conformalCurvature04_antisymm_first _ z)
    (fun z i j l m hi hj ↦ by
      rw [conformalCurvature04_prmMetric_eq]
      exact prmWeylEntry_zero_of w z.1 (Or.inl ⟨hi, hj⟩)) c

/-- Theorem 3.1(ii): `c • du` is a Venzi 1-form for `P` on `prmMetric`. -/
theorem isVenziOneForm_prmMetric_projective (c : halfSpace4 → ℝ) :
    IsVenziOneForm (prmMetric w hw_smooth hw_indep_r p hp)
      (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp))
      (fun z ↦ c z • coordOneForm4 0 z) :=
  isVenziOneForm_prm_du_of w hw_smooth hw_indep_r p hp _
    (fun z ↦ projectiveCurvature04_antisymm_first _ z)
    (fun z i j l m hi hj ↦ by
      rw [projectiveCurvature04_prmMetric_eq]
      exact prmProjectiveEntry_zero_of w p z.1 (Or.inl ⟨hi, hj⟩)) c

theorem isVenziSpace_prmMetric_riemann :
    IsVenziSpace (prmMetric w hw_smooth hw_indep_r p hp)
      (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) :=
  isVenziSpace_prm_of w hw_smooth hw_indep_r p hp _ (by
    have h := isVenziOneForm_prmMetric_riemann w hw_smooth hw_indep_r p hp 1
    simpa only [Pi.one_apply, one_smul] using h)

theorem isVenziSpace_prmMetric_conformal :
    IsVenziSpace (prmMetric w hw_smooth hw_indep_r p hp)
      (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) :=
  isVenziSpace_prm_of w hw_smooth hw_indep_r p hp _ (by
    have h := isVenziOneForm_prmMetric_conformal w hw_smooth hw_indep_r p hp 1
    simpa only [Pi.one_apply, one_smul] using h)

theorem isVenziSpace_prmMetric_projective :
    IsVenziSpace (prmMetric w hw_smooth hw_indep_r p hp)
      (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) :=
  isVenziSpace_prm_of w hw_smooth hw_indep_r p hp _ (by
    have h := isVenziOneForm_prmMetric_projective w hw_smooth hw_indep_r p hp 1
    simpa only [Pi.one_apply, one_smul] using h)

/-- Theorem 3.1(ii) (part 2): the Riemann curvature 2-forms `Ω_{(R)l}^m` of `prmMetric` are
recurrent with associated 1-form `c • du`. -/
theorem areCurvatureTwoFormsRecurrentWith_prmMetric_riemann (c : halfSpace4 → ℝ) :
    AreCurvatureTwoFormsRecurrentWith (prmMetric w hw_smooth hw_indep_r p hp)
      (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) (fun z ↦ c z • coordOneForm4 0 z) :=
  (areCurvatureTwoFormsRecurrentWith_riemann_iff_isVenziOneForm _ _).mpr
    (isVenziOneForm_prmMetric_riemann w hw_smooth hw_indep_r p hp c)

include hp in
/-- Theorem 3.1(iii) (`main.tex` line 313): `prmMetric` is locally symmetric iff `R = 0`
everywhere. -/
theorem isLocallySymmetric_prmMetric_iff :
    IsLocallySymmetric (prmMetric w hw_smooth hw_indep_r p hp) ↔
      ∀ z : halfSpace4, riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z = 0 := by
  rw [isLocallySymmetric_iff]
  constructor
  · intro h z
    have h02 : covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
        (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) z
        (coordField4 0 z) (coordField4 0 z) (coordField4 1 z)
        (coordField4 0 z) (coordField4 2 z) = 0 := by rw [h z]; simp
    have h03 : covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
        (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) z
        (coordField4 0 z) (coordField4 0 z) (coordField4 1 z)
        (coordField4 0 z) (coordField4 3 z) = 0 := by rw [h z]; simp
    have h33 : covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
        (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) z
        (coordField4 0 z) (coordField4 0 z) (coordField4 3 z)
        (coordField4 2 z) (coordField4 3 z) = 0 := by rw [h z]; simp
    rw [covDeriv04_prm_riemann_eq, prmNablaREntry_of_ord _ _ _ _ (by decide) (by decide)
      (by decide), prmNablaROrdered_def] at h02 h03 h33
    change p ^ 2 * pd [2, 2] w z.1 / 2 = 0 at h02
    change p ^ 2 * pd [2, 3] w z.1 / 2 = 0 at h03
    change pd [3, 3] w z.1 / 2 = 0 at h33
    have hw22 : pd [2, 2] w z.1 = 0 :=
      (mul_eq_zero.mp (by linarith : p ^ 2 * pd [2, 2] w z.1 = 0)).resolve_left (pow_ne_zero 2 hp)
    have hw23 : pd [2, 3] w z.1 = 0 :=
      (mul_eq_zero.mp (by linarith : p ^ 2 * pd [2, 3] w z.1 = 0)).resolve_left (pow_ne_zero 2 hp)
    have hw33 : pd [3, 3] w z.1 = 0 := by linarith
    have hrb0 : ∀ a b c d : Fin 4, prmRiemannBasic w z.1 a b c d = 0 := fun a b c d ↦ by
      by_cases h : a = 0 ∧ c = 0
      · rcases h with ⟨rfl, rfl⟩
        simp only [prmRiemannBasic_def, and_self, ↓reduceIte]
        fin_cases b <;> fin_cases d <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hw22, hw23, hw33, mul_zero,
            zero_div, neg_zero]
      · simp [prmRiemannBasic_def, h]
    apply tensor04_eq_of_coordField4; intro i j l m
    rw [riemannTensor04_prmMetric_eq, prmRiemannEntry_def, hrb0, hrb0, hrb0, hrb0]; simp
  · intro h z
    let P := prmBaseFun w hw_smooth hw_indep_r p hp
    have hwP : P.w = w := prmBaseFun_w w hw_smooth hw_indep_r p hp
    have h22_all : ∀ y : halfSpace4, pd [2, 2] w y.1 = 0 := fun y ↦ by
      have hy : riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) y
          (coordField4 0 y) (coordField4 2 y) (coordField4 0 y) (coordField4 2 y) = 0 := by
        rw [h y]; simp
      rw [riemannTensor04_prmMetric_eq] at hy
      simp only [prmRiemannEntry_def, prmRiemannBasic_def, Fin.reduceEq, and_self, and_false,
        false_and, ↓reduceIte] at hy
      exact (mul_eq_zero.mp (by linarith : y.1 2 * pd [2, 2] w y.1 = 0)).resolve_left
        (halfSpace4_x_ne_zero y)
    have h23_all : ∀ y : halfSpace4, pd [2, 3] w y.1 = 0 := fun y ↦ by
      have hy : riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) y
          (coordField4 0 y) (coordField4 2 y) (coordField4 0 y) (coordField4 3 y) = 0 := by
        rw [h y]; simp
      rw [riemannTensor04_prmMetric_eq] at hy
      simp only [prmRiemannEntry_def, prmRiemannBasic_def, Fin.reduceEq, and_self, and_false,
        false_and, ↓reduceIte] at hy
      exact (mul_eq_zero.mp (by linarith : y.1 2 * pd [2, 3] w y.1 = 0)).resolve_left
        (halfSpace4_x_ne_zero y)
    have h33_all : ∀ y : halfSpace4, pd [3, 3] w y.1 = 0 := fun y ↦ by
      have hy : riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) y
          (coordField4 0 y) (coordField4 3 y) (coordField4 0 y) (coordField4 3 y) = 0 := by
        rw [h y]; simp
      rw [riemannTensor04_prmMetric_eq] at hy
      simp only [prmRiemannEntry_def, prmRiemannBasic_def, Fin.reduceEq, and_self, and_false,
        false_and, ↓reduceIte] at hy
      exact (mul_eq_zero.mp (by linarith : y.1 2 * pd [3, 3] w y.1 = 0)).resolve_left
        (halfSpace4_x_ne_zero y)
    have hpd3 : ∀ a b : Fin 4, (∀ y : halfSpace4, pd [a, b] w y.1 = 0) →
        ∀ k : Fin 4, pd [a, b, k] w z.1 = 0 := fun a b hab k ↦ by
      have hsm : ContDiffOn ℝ ∞ (pd [a, b] w) halfSpace4 := by
        rw [← hwP]; exact P.contDiffOn_pd_w [a, b]
      have hp0 := prm_pd_eq_zero_of_diff hsm hab k z
      rwa [partialDeriv_pd] at hp0
    have h22 := h22_all z; have h23 := h23_all z; have h33 := h33_all z
    have h220 := hpd3 2 2 h22_all 0
    have h230 := hpd3 2 3 h23_all 0
    have h330 := hpd3 3 3 h33_all 0
    have h022 : pd [0, 2, 2] w z.1 = 0 := by
      rw [← prm_pd_w_comm12_loc w hw_smooth hw_indep_r 2 0 2 z.2,
        ← prm_pd_w_comm23_loc w hw_smooth hw_indep_r 2 2 0 z.2]; exact h220
    have h023 : pd [0, 2, 3] w z.1 = 0 := by
      rw [← prm_pd_w_comm12_loc w hw_smooth hw_indep_r 2 0 3 z.2,
        ← prm_pd_w_comm23_loc w hw_smooth hw_indep_r 2 3 0 z.2]; exact h230
    have h033 : pd [0, 3, 3] w z.1 = 0 := by
      rw [← prm_pd_w_comm12_loc w hw_smooth hw_indep_r 3 0 3 z.2,
        ← prm_pd_w_comm23_loc w hw_smooth hw_indep_r 3 3 0 z.2]; exact h330
    have h222 := hpd3 2 2 h22_all 2
    have h223 := hpd3 2 2 h22_all 3
    have h233 := hpd3 2 3 h23_all 3
    have h333 := hpd3 3 3 h33_all 3
    refine covDeriv04_eq_zero_of_coord _ _ z fun v₀ a b c d ↦ ?_
    rw [covDeriv04_prm_riemann_eq]
    have hord0 : ∀ u i₁ i₂ i₃ i₄ : Fin 4, prmNablaROrdered w p u z.1 i₁ i₂ i₃ i₄ = 0 := by
      intro u i₁ i₂ i₃ i₄
      by_cases hi1 : i₁ = 0
      · subst hi1; simp only [prmNablaROrdered_def, ↓reduceIte]
        split <;> try exact rfl
        · split <;> {
            try rw [h22]
            try rw [h23]
            try rw [h33]
            try rw [h022]
            try rw [h023]
            try rw [h033]
            ring
          }
        · split <;> {
            try rw [h22]
            try rw [h23]
            try rw [h33]
            try rw [h222]
            try rw [h223]
            try rw [h233]
            ring
          }
        · split <;> {
            try rw [h223]
            try rw [h233]
            try rw [h333]
            ring
          }
      · simp [prmNablaROrdered_def, hi1]
    simp [prmNablaREntry_def, hord0]

include hp in
theorem not_isLocallySymmetric_prmMetric
    (h : ∃ z : halfSpace4, riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z ≠ 0) :
    ¬ IsLocallySymmetric (prmMetric w hw_smooth hw_indep_r p hp) := by
  rw [isLocallySymmetric_prmMetric_iff w hw_smooth hw_indep_r p hp]; push Not; exact h

include hp in
/-- Theorem 3.1(iii) (`main.tex` line 313): `prmMetric` is conformally symmetric iff `C = 0`
everywhere. -/
theorem isConformallySymmetric_prmMetric_iff :
    IsConformallySymmetric (prmMetric w hw_smooth hw_indep_r p hp) ↔
      ∀ z : halfSpace4, conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z = 0 := by
  rw [isConformallySymmetric_iff]
  constructor
  · intro h z
    have h02 : covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
        (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) z
        (coordField4 0 z) (coordField4 0 z) (coordField4 1 z)
        (coordField4 0 z) (coordField4 2 z) = 0 := by rw [h z]; simp
    have h03 : covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
        (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) z
        (coordField4 0 z) (coordField4 0 z) (coordField4 1 z)
        (coordField4 0 z) (coordField4 3 z) = 0 := by rw [h z]; simp
    rw [covDeriv04_prm_conformal_eq, prmNablaCEntry_of_ord _ _ _ _ (by decide) (by decide)
      (by decide), prmNablaCOrdered_def] at h02 h03
    change p ^ 2 * (pd [2, 2] w z.1 - pd [3, 3] w z.1) / 4 = 0 at h02
    change p ^ 2 * pd [2, 3] w z.1 / 2 = 0 at h03
    have hsub : pd [2, 2] w z.1 - pd [3, 3] w z.1 = 0 :=
      (mul_eq_zero.mp (by linarith : p ^ 2 * (pd [2, 2] w z.1 - pd [3, 3] w z.1) = 0)).resolve_left
        (pow_ne_zero 2 hp)
    have hw23 : pd [2, 3] w z.1 = 0 :=
      (mul_eq_zero.mp (by linarith : p ^ 2 * pd [2, 3] w z.1 = 0)).resolve_left (pow_ne_zero 2 hp)
    have h2233 : pd [2, 2] w z.1 = pd [3, 3] w z.1 := sub_eq_zero.mp hsub
    have hwb0 : ∀ a b c d : Fin 4, prmWeylBasic w z.1 a b c d = 0 := fun a b c d ↦ by
      by_cases h : a = 0 ∧ c = 0
      · rcases h with ⟨rfl, rfl⟩
        simp only [prmWeylBasic_def, and_self, ↓reduceIte]
        fin_cases b <;> fin_cases d <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
          first | { rw [h2233]; ring } | { rw [hw23]; ring }
      · simp [prmWeylBasic_def, h]
    apply tensor04_eq_of_coordField4; intro i j l m
    rw [conformalCurvature04_prmMetric_eq, prmWeylEntry_def, hwb0, hwb0, hwb0, hwb0]; simp
  · intro h z
    let P := prmBaseFun w hw_smooth hw_indep_r p hp
    have hwP : P.w = w := prmBaseFun_w w hw_smooth hw_indep_r p hp
    have hsub_all : ∀ y : halfSpace4, pd [2, 2] w y.1 - pd [3, 3] w y.1 = 0 := fun y ↦ by
      have hy : conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) y
          (coordField4 0 y) (coordField4 2 y) (coordField4 0 y) (coordField4 2 y) = 0 := by
        rw [h y]; simp
      rw [conformalCurvature04_prmMetric_eq] at hy
      simp only [prmWeylEntry_def, prmWeylBasic_def, Fin.reduceEq, and_self, and_false,
        false_and, ↓reduceIte] at hy
      have hmul : y.1 2 * (pd [2, 2] w y.1 - pd [3, 3] w y.1) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (halfSpace4_x_ne_zero y)
    have hw23_all : ∀ y : halfSpace4, pd [2, 3] w y.1 = 0 := fun y ↦ by
      have hy : conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) y
          (coordField4 0 y) (coordField4 2 y) (coordField4 0 y) (coordField4 3 y) = 0 := by
        rw [h y]; simp
      rw [conformalCurvature04_prmMetric_eq] at hy
      simp only [prmWeylEntry_def, prmWeylBasic_def, Fin.reduceEq, and_self, and_false,
        false_and, ↓reduceIte] at hy
      exact (mul_eq_zero.mp (by linarith : y.1 2 * pd [2, 3] w y.1 = 0)).resolve_left
        (halfSpace4_x_ne_zero y)
    have hsm_sub : ContDiffOn ℝ ∞ (fun y ↦ pd [2, 2] w y - pd [3, 3] w y) halfSpace4 := by
      rw [← hwP]; exact (P.contDiffOn_pd_w [2, 2]).sub (P.contDiffOn_pd_w [3, 3])
    have hsm_23 : ContDiffOn ℝ ∞ (pd [2, 3] w) halfSpace4 := by
      rw [← hwP]; exact P.contDiffOn_pd_w [2, 3]
    have hpd_sub : ∀ k : Fin 4, pd [2, 2, k] w z.1 - pd [3, 3, k] w z.1 = 0 := fun k ↦ by
      have hp0 := prm_pd_eq_zero_of_diff hsm_sub hsub_all k z
      have hd22 := prm_differentiableAt_pd_w_loc w hw_smooth hw_indep_r [2, 2] z.2
      have hd33 := prm_differentiableAt_pd_w_loc w hw_smooth hw_indep_r [3, 3] z.2
      rwa [partialDeriv_sub hd22 hd33 k, partialDeriv_pd, partialDeriv_pd] at hp0
    have hpd_23 : ∀ k : Fin 4, pd [2, 3, k] w z.1 = 0 := fun k ↦ by
      have hp0 := prm_pd_eq_zero_of_diff hsm_23 hw23_all k z
      rwa [partialDeriv_pd] at hp0
    have hsub := sub_eq_zero.mp (hsub_all z); have h23 := hw23_all z
    have h0sub : pd [0, 2, 2] w z.1 = pd [0, 3, 3] w z.1 := by
      have hcomm : ∀ a : Fin 4, pd [a, a, 0] w z.1 = pd [0, a, a] w z.1 := fun a ↦ by
        rw [prm_pd_w_comm23_loc w hw_smooth hw_indep_r a a 0 z.2,
          prm_pd_w_comm12_loc w hw_smooth hw_indep_r a 0 a z.2]
      rw [← hcomm 2, ← hcomm 3]; exact sub_eq_zero.mp (hpd_sub 0)
    have h023 : pd [0, 2, 3] w z.1 = 0 := by
      rw [← prm_pd_w_comm12_loc w hw_smooth hw_indep_r 2 0 3 z.2,
        ← prm_pd_w_comm23_loc w hw_smooth hw_indep_r 2 3 0 z.2]
      exact hpd_23 0
    have h2sub : pd [2, 2, 2] w z.1 = pd [2, 3, 3] w z.1 := by
      rw [← prm_pd_w_comm12_loc w hw_smooth hw_indep_r 3 2 3 z.2,
        ← prm_pd_w_comm23_loc w hw_smooth hw_indep_r 3 3 2 z.2]
      exact sub_eq_zero.mp (hpd_sub 2)
    have h223 : pd [2, 2, 3] w z.1 = 0 := by
      rw [prm_pd_w_comm23_loc w hw_smooth hw_indep_r 2 2 3 z.2]
      exact hpd_23 2
    have h3sub := sub_eq_zero.mp (hpd_sub 3); have h233 := hpd_23 3
    refine covDeriv04_eq_zero_of_coord _ _ z fun v₀ a b c d ↦ ?_
    rw [covDeriv04_prm_conformal_eq]
    have hord0 : ∀ u i₁ i₂ i₃ i₄ : Fin 4, prmNablaCOrdered w p u z.1 i₁ i₂ i₃ i₄ = 0 := by
      intro u i₁ i₂ i₃ i₄
      by_cases hi1 : i₁ = 0
      · subst hi1; simp only [prmNablaCOrdered_def, ↓reduceIte]
        split <;> try exact rfl
        · split <;> {
            try rw [hsub]
            try rw [h0sub]
            try rw [h23]
            try rw [h023]
            ring
          }
        · split <;> {
            try rw [hsub]
            try rw [h2sub]
            try rw [h23]
            try rw [h223]
            ring
          }
        · split <;> {
            try rw [h3sub]
            try rw [h233]
            ring
          }
      · simp [prmNablaCOrdered_def, hi1]
    simp [prmNablaCEntry_def, hord0]

include hp in
theorem not_isConformallySymmetric_prmMetric
    (h : ∃ z : halfSpace4, conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z ≠ 0) :
    ¬ IsConformallySymmetric (prmMetric w hw_smooth hw_indep_r p hp) := by
  rw [isConformallySymmetric_prmMetric_iff w hw_smooth hw_indep_r p hp]; push Not; exact h

/-- Theorem 3.1(iii) (`main.tex` line 313): `prmMetric` is semisymmetric (`R · R = 0`). -/
theorem isSemisymmetricManifold_prmMetric :
    IsSemisymmetricManifold (prmMetric w hw_smooth hw_indep_r p hp) := by
  rw [isSemisymmetricManifold_iff]; intro z
  refine deszcz04_prm_right_riemann_eq_zero_of w hw_smooth hw_indep_r p hp z _
    (fun u v q m hq hm ↦ by
      rw [riemannTensor04_prmMetric_eq]; exact prmRiemannEntry_zero_of w z.1 (Or.inr ⟨hq, hm⟩))
    (fun u v q ↦ by
      rw [riemannTensor04_prmMetric_eq, riemannTensor04_prmMetric_eq]
      exact ⟨prmRiemannEntry_zero_of_one w z.1 (Or.inr (Or.inr (Or.inr rfl))),
        prmRiemannEntry_zero_of_one w z.1 (Or.inr (Or.inr (Or.inl rfl)))⟩)

/-- Theorem 3.1(iii): `R · S = 0` for `prmMetric`. -/
theorem isSemisymmetric02_prm_riemann_ricci :
    IsSemisymmetric02 (prmMetric w hw_smooth hw_indep_r p hp)
      (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp))
      (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) := by
  rw [isSemisymmetric02_iff]; intro z
  exact deszcz02_prm_ricci_eq_zero_of w hw_smooth hw_indep_r p hp z _ fun u v q ↦ by
    rw [riemannTensor04_prmMetric_eq]
    exact prmRiemannEntry_zero_of_one w z.1 (Or.inr (Or.inr (Or.inr rfl)))

/-- Theorem 3.1(iii): `R · C = 0` for `prmMetric`. -/
theorem isSemisymmetric04_prm_riemann_conformal :
    IsSemisymmetric04 (prmMetric w hw_smooth hw_indep_r p hp)
      (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp))
      (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) := by
  rw [isSemisymmetric04_iff]; intro z
  exact deszcz04_prm_right_conformal_eq_zero_of w hw_smooth hw_indep_r p hp z _
    (fun u v q m hq hm ↦ by
      rw [riemannTensor04_prmMetric_eq]; exact prmRiemannEntry_zero_of w z.1 (Or.inr ⟨hq, hm⟩))
    (fun u v q ↦ by
      rw [riemannTensor04_prmMetric_eq, riemannTensor04_prmMetric_eq]
      exact ⟨prmRiemannEntry_zero_of_one w z.1 (Or.inr (Or.inr (Or.inr rfl))),
        prmRiemannEntry_zero_of_one w z.1 (Or.inr (Or.inr (Or.inl rfl)))⟩)

/-- Theorem 3.1(iii): `R · P = 0` for `prmMetric`. -/
theorem isSemisymmetric04_prm_riemann_projective :
    IsSemisymmetric04 (prmMetric w hw_smooth hw_indep_r p hp)
      (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp))
      (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) := by
  rw [isSemisymmetric04_iff]; intro z
  exact deszcz04_prm_projective_eq_zero_of w hw_smooth hw_indep_r p hp z _
    (fun u v a b ↦ riemannTensor04_antisymm_last _ z u v a b)
    ((isSemisymmetricManifold_iff _).mp
      (isSemisymmetricManifold_prmMetric w hw_smooth hw_indep_r p hp) z)
    ((isSemisymmetric02_iff _ _ _).mp
      (isSemisymmetric02_prm_riemann_ricci w hw_smooth hw_indep_r p hp) z)

/-- Theorem 3.1(iv) (`main.tex` line 315): `C · R = 0` for `prmMetric`. -/
theorem isSemisymmetric04_prm_conformal_riemann :
    IsSemisymmetric04 (prmMetric w hw_smooth hw_indep_r p hp)
      (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp))
      (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) := by
  rw [isSemisymmetric04_iff]; intro z
  exact deszcz04_prm_right_riemann_eq_zero_of w hw_smooth hw_indep_r p hp z _
    (fun u v q m hq hm ↦ by
      rw [conformalCurvature04_prmMetric_eq]; exact prmWeylEntry_zero_of w z.1 (Or.inr ⟨hq, hm⟩))
    (fun u v q ↦ by
      rw [conformalCurvature04_prmMetric_eq, conformalCurvature04_prmMetric_eq]
      exact ⟨prmWeylEntry_zero_of_one w z.1 (Or.inr (Or.inr (Or.inr rfl))),
        prmWeylEntry_zero_of_one w z.1 (Or.inr (Or.inr (Or.inl rfl)))⟩)

/-- Theorem 3.1(iv): `C · S = 0` for `prmMetric`. -/
theorem isSemisymmetric02_prm_conformal_ricci :
    IsSemisymmetric02 (prmMetric w hw_smooth hw_indep_r p hp)
      (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp))
      (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) := by
  rw [isSemisymmetric02_iff]; intro z
  exact deszcz02_prm_ricci_eq_zero_of w hw_smooth hw_indep_r p hp z _ fun u v q ↦ by
    rw [conformalCurvature04_prmMetric_eq]
    exact prmWeylEntry_zero_of_one w z.1 (Or.inr (Or.inr (Or.inr rfl)))

/-- Theorem 3.1(iv): `C · C = 0` for `prmMetric`. -/
theorem isSemisymmetric04_prm_conformal_conformal :
    IsSemisymmetric04 (prmMetric w hw_smooth hw_indep_r p hp)
      (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp))
      (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) := by
  rw [isSemisymmetric04_iff]; intro z
  exact deszcz04_prm_right_conformal_eq_zero_of w hw_smooth hw_indep_r p hp z _
    (fun u v q m hq hm ↦ by
      rw [conformalCurvature04_prmMetric_eq]; exact prmWeylEntry_zero_of w z.1 (Or.inr ⟨hq, hm⟩))
    (fun u v q ↦ by
      rw [conformalCurvature04_prmMetric_eq, conformalCurvature04_prmMetric_eq]
      exact ⟨prmWeylEntry_zero_of_one w z.1 (Or.inr (Or.inr (Or.inr rfl))),
        prmWeylEntry_zero_of_one w z.1 (Or.inr (Or.inr (Or.inl rfl)))⟩)

/-- Theorem 3.1(iv): `C · P = 0` for `prmMetric`. -/
theorem isSemisymmetric04_prm_conformal_projective :
    IsSemisymmetric04 (prmMetric w hw_smooth hw_indep_r p hp)
      (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp))
      (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) := by
  rw [isSemisymmetric04_iff]; intro z
  exact deszcz04_prm_projective_eq_zero_of w hw_smooth hw_indep_r p hp z _
    (fun u v a b ↦ conformalCurvature04_antisymm_last _ z u v a b)
    ((isSemisymmetric04_iff _ _ _).mp
      (isSemisymmetric04_prm_conformal_riemann w hw_smooth hw_indep_r p hp) z)
    ((isSemisymmetric02_iff _ _ _).mp
      (isSemisymmetric02_prm_conformal_ricci w hw_smooth hw_indep_r p hp) z)

/-- Theorem 3.1(iv): `P · S = 0` for `prmMetric`. -/
theorem isSemisymmetric02_prm_projective_ricci :
    IsSemisymmetric02 (prmMetric w hw_smooth hw_indep_r p hp)
      (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp))
      (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) := by
  rw [isSemisymmetric02_iff]; intro z
  exact deszcz02_prm_ricci_eq_zero_of w hw_smooth hw_indep_r p hp z _ fun u v q ↦ by
    rw [projectiveCurvature04_prmMetric_eq]
    exact prmProjectiveEntry_zero_last_one w p z.1 (Or.inr rfl)

end PrmCurvaturePart1

end Papers.arxiv_1703_10734
