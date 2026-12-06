module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg McShane, "Geodesic intersections and
   isoxial Fuchsian groups", arXiv:1709.08958, https://arxiv.org/abs/1709.08958. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Hyperbolic.CollarInequality
public import PaperLib.LowDimTopology.MappingClassGroup.FenchelNielsenCoordinates
public import Papers.arxiv_1709_08958.Defs

import PaperLib.Analysis.Complex.Fuchsian.LimitSet
import PaperLib.Topology.SurfaceMappingClass.FenchelNielsenTwist
import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxes
import PaperLib.Topology.SurfaceMappingClass.TeichmullerSpace
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Sections 1.3, 3, and 5: Length Spectrum, Collar Lemma, Analyticity, and Cross-Ratios

This module formalizes Section 1.3, Section 3, and Section 5 of Greg McShane, *Geodesic
intersections and isoxial Fuchsian groups* (`arXiv:1709.08958v1`), together with the sign
correction and formal witness for Equation `(5)`:

1. **Section 3.1: Trace–length formula, discreteness, and finite multiplicity**:
   * `lengthFormula_pslAbsTrace` & `lengthFormula_teichmuller` (Equation `(2)`).
   * `finite_conjClasses_translationLength_le`, `finite_lengthSpectrum_inter_Iic`, and
     `finite_conjClasses_translationLength_eq`: for every discrete cocompact subgroup
     `Γ ≤ PSL(2, ℝ)`, finitely many conjugacy classes of hyperbolic elements have translation
     length `≤ B`, so `lengthSpectrum Γ` and `simpleLengthSpectrum Γ` are discrete and every
     length has finite conjugacy-class multiplicity (standard Lean axioms).
   * `fact_analyticOnNhd_lengthFn` (Fact 3.1.1).
2. **Section 1.3 & Section 3.1: Buser collar inequality and characterization of simple geodesics**:
   * `collarInequality_fuchsian`, `collarInequality_teichmuller`, and `collarInequality_thinPart`
     (Equation `(3)` and its `ε`-thin-part corollary).
   * `fact_1_3_1_range_lengthFn_iff_isSimpleElt` (Fact 1.3.1),
     `prop_characterise_simple_nonSimple_lower_bound_fuchsian` (Proposition 3.1.2, universal
     `2 * arsinh 1` lower bound for arbitrary discrete torsion-free Fuchsian groups, including all
     finite-volume closed and cusped surfaces), and `prop_characterise_simple_sInf_lengthFn`
     (Proposition 3.1.2 on closed-surface Teichmüller space `TeichmullerSpace hg`, `g ≥ 2`).
3. **Section 5.1: Trace–angle formulas, real-analyticity of angles, and cross-ratio formula**:
   * `ccwAngleFn` on `TeichmullerSpace hg`, proved equal to `ccwLineAngle` on marked
     representations and related to `unorientedAngleFn` via the basepoint orientation dichotomy.
   * `traceAngleRelation_cos` and `traceAngleRelation_sin_sq` (Equation `(4)`), plus
     real-analyticity of `ccwAngleFn`, `unorientedAngleFn`, and `angleFn` in Fenchel–Nielsen
     coordinates (`prop_analyticOnNhd_angles_fnChart`, Proposition 5.1.1).
   * Corrected cross-ratio formula `crossRatio_formula_corrected` (establishing both the signed
     identity `= -tan(θ / 2) ^ 2` and the modulus identity `= tan(θ / 2) ^ 2`), together with the
     standard-Lean-axioms sign witness `crossRatio_formula_sign_disproof` for Equation `(5)`
     (`axes_mondal.tex:1145–1152`).
-/

public section

noncomputable section

open Filter Fuchsian Fuchsian.TeichmullerSpace Metric MulAction OnePoint PaperLib.Fuchsian
  PaperLib.Fuchsian.TeichmullerSpace Real Set Subgroup TauCeti TauCeti.SurfaceGroup
  TauCeti.UpperHalfPlane Topology UpperHalfPlane
open TopologicalSpace (cayleyBallHomeomorph onePointCayleyEquiv)
open scoped commutatorElement MatrixGroups Pointwise Real Topology

namespace Papers.arxiv_1709_08958

/-! ### 1. Section 3: Trace–Length Formula & Discreteness / Finite Multiplicity -/

/-- **Equation `(2)` (Section 3.1)**: for any hyperbolic isometry
`g ∈ PSL(2, ℝ)`, `|tr(g)| = 2 cosh(ℓ(g) / 2)`. -/
theorem lengthFormula_pslAbsTrace {g : PSL(2, ℝ)}
    (hg : TauCeti.UpperHalfPlane.IsHyperbolic g) :
    pslAbsTrace g = 2 * Real.cosh (TauCeti.UpperHalfPlane.translationLength hg / 2) :=
  pslAbsTrace_eq_two_mul_cosh_half_translationLength hg

/-- **Equation `(2)` on Teichmüller space (Section 3.1)**: for every
`X ∈ TeichmullerSpace hg` and `a ∈ Orientable g 0`, `absTrace X a = 2 cosh(lengthFn X a / 2)`. -/
theorem lengthFormula_teichmuller {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (a : Orientable g 0) :
    absTrace X a = 2 * Real.cosh (lengthFn X a / 2) :=
  absTrace_eq_two_mul_cosh_half_lengthFn X a

private lemma exists_compact_fundamental_set (Γ : Subgroup PSL(2, ℝ))
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] :
    ∃ K : Set ℍ, IsCompact K ∧ ∀ z : ℍ, ∃ δ : Γ, z ∈ (δ : PSL(2, ℝ)) • K := by
  let q : ℍ → MulAction.orbitRel.Quotient Γ ℍ := Quotient.mk (MulAction.orbitRel Γ ℍ)
  let U : ℕ → Set ℍ := fun n ↦
    (Subtype.val ∘ cayleyBallHomeomorph) ⁻¹' Metric.ball (0 : ℂ) (1 - 1 / ((n : ℝ) + 2))
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦
    Metric.isOpen_ball.preimage (continuous_subtype_val.comp cayleyBallHomeomorph.continuous)
  have hqU_open : ∀ n, IsOpen (q '' U n) := fun n ↦ by
    change IsOpen (q ⁻¹' (q '' U n))
    have hpre : q ⁻¹' (q '' U n) = ⋃ γ : Γ, (γ : PSL(2, ℝ)) • U n := by
      ext z; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨w, hw, hwz⟩
        obtain ⟨γ, rfl⟩ := Quotient.exact hwz.symm
        exact ⟨γ, w, hw, rfl⟩
      · rintro ⟨γ, w, hw, rfl⟩
        exact ⟨w, hw, (Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨γ, rfl⟩)).symm⟩
    rw [hpre]
    exact isOpen_iUnion fun γ : Γ ↦ (hU_open n).smul (γ : PSL(2, ℝ))
  have hU_mono : Monotone U := fun m n hmn z hz ↦ by
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
    change dist (cayleyBallHomeomorph z : ℂ) 0 < _ at hz ⊢
    linarith
  have hU_cov : (Set.univ : Set (MulAction.orbitRel.Quotient Γ ℍ)) ⊆ ⋃ n : ℕ, q '' U n := by
    intro x _
    rw [Set.mem_iUnion]
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
    have hnorm : ‖(cayleyBallHomeomorph z : ℂ)‖ < 1 :=
      mem_ball_zero_iff.mp (cayleyBallHomeomorph z).2
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖(cayleyBallHomeomorph z : ℂ)‖))
    refine ⟨n, z, ?_, rfl⟩
    change dist (cayleyBallHomeomorph z : ℂ) 0 < 1 - 1 / ((n : ℝ) + 2)
    rw [dist_zero_right]
    have hpos : 0 < 1 - ‖(cayleyBallHomeomorph z : ℂ)‖ := sub_pos.mpr hnorm
    have hdiv : 1 / ((n : ℝ) + 2) < 1 - ‖(cayleyBallHomeomorph z : ℂ)‖ := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hpos).mp hn
      nlinarith
    linarith
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun n ↦ q '' U n) hqU_open hU_cov
  let N : ℕ := s.sup (id : ℕ → ℕ)
  let rad : ℝ := 1 - 1 / ((N : ℝ) + 2)
  have hrad1 : rad < 1 := by
    dsimp [rad]; linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 2) by positivity]
  let Csub : Set (Metric.ball (0 : ℂ) 1) := Subtype.val ⁻¹' Metric.closedBall (0 : ℂ) rad
  have hC_img : Subtype.val '' Csub = Metric.closedBall (0 : ℂ) rad := by
    ext w; constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hw
      refine ⟨⟨w, ?_⟩, hw, rfl⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hw' : ‖w‖ ≤ rad := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      exact hw'.trans_lt hrad1
  have hC_comp : IsCompact Csub := by
    refine Topology.IsInducing.subtypeVal.isCompact_iff.mpr ?_
    rw [hC_img]; exact isCompact_closedBall 0 rad
  refine ⟨cayleyBallHomeomorph.symm '' Csub,
    hC_comp.image cayleyBallHomeomorph.symm.continuous, fun z ↦ ?_⟩
  obtain ⟨m, hm_mem, y, hyU, hqy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (q z)))
  have hyN : y ∈ U N := hU_mono (Finset.le_sup (f := (id : ℕ → ℕ)) hm_mem) hyU
  obtain ⟨δ, hδy⟩ := Quotient.exact hqy.symm
  change (δ : PSL(2, ℝ)) • y = z at hδy
  refine ⟨δ, ?_⟩
  rw [← hδy]
  exact Set.smul_mem_smul_set
    ⟨cayleyBallHomeomorph y, Metric.ball_subset_closedBall hyN,
      cayleyBallHomeomorph.symm_apply_apply y⟩

/-- **Section 3 (Discreteness & finite multiplicity of conjugacy classes)**: for any discrete
cocompact subgroup `Γ ≤ PSL(2, ℝ)` and any bound `B : ℝ`, there are only finitely many conjugacy
classes `c : ConjClasses Γ` of hyperbolic elements in `Γ` with translation length `≤ B`. -/
theorem finite_conjClasses_translationLength_le (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] (B : ℝ) :
    { c : ConjClasses Γ |
      ∃ (γ : Γ) (hh : TauCeti.UpperHalfPlane.IsHyperbolic (γ : PSL(2, ℝ))),
        ConjClasses.mk γ = c ∧
        TauCeti.UpperHalfPlane.translationLength hh ≤ B }.Finite := by
  obtain ⟨K, hK_comp, hK_cov⟩ := exists_compact_fundamental_set Γ
  obtain ⟨R, hK_sub⟩ := hK_comp.isBounded.subset_closedBall UpperHalfPlane.I
  let R' : ℝ := max R 0 + max B 0
  have hfin_elts : ({ γ' : Γ |
      ((γ' : PSL(2, ℝ)) • K ∩ Metric.closedBall UpperHalfPlane.I R').Nonempty }).Finite :=
    (properlyDiscontinuousSMul_iff.mp (inferInstance : ProperlyDiscontinuousSMul Γ ℍ))
      hK_comp (isCompact_closedBall UpperHalfPlane.I R')
  refine (hfin_elts.image ConjClasses.mk).subset ?_
  rintro _ ⟨γ, hh, rfl, hlen⟩
  let z₀ : ℍ := hyperbolicAxis hh • UpperHalfPlane.I
  have hz₀_ax : z₀ ∈ Set.range (geodesicLine (hyperbolicAxis hh)) :=
    ⟨0, (geodesicLine_zero _).trans rfl⟩
  have hdist₀ : dist ((γ : PSL(2, ℝ)) • z₀) z₀ = TauCeti.UpperHalfPlane.translationLength hh :=
    dist_smul_eq_translationLength_of_mem_axis hh hz₀_ax
  obtain ⟨δ, w, hwK, hδw⟩ := hK_cov z₀
  let γ' : Γ := δ⁻¹ * γ * δ
  let u_δ : Γˣ := ⟨δ, δ⁻¹, mul_inv_cancel δ, inv_mul_cancel δ⟩
  have hconj : ConjClasses.mk γ' = ConjClasses.mk γ :=
    ConjClasses.mk_eq_mk_iff_isConj.mpr ⟨u_δ, by simp [SemiconjBy, u_δ, γ', mul_assoc]⟩
  refine ⟨γ', ?_, hconj⟩
  refine ⟨(γ' : PSL(2, ℝ)) • w, Set.smul_mem_smul_set hwK, ?_⟩
  rw [Metric.mem_closedBall]
  have hw_ball : dist w UpperHalfPlane.I ≤ R := Metric.mem_closedBall.mp (hK_sub hwK)
  have hstep : dist ((γ' : PSL(2, ℝ)) • w) w ≤ B := by
    have hact : (γ' : PSL(2, ℝ)) • w = (δ : PSL(2, ℝ))⁻¹ • ((γ : PSL(2, ℝ)) • z₀) := by
      simp only [γ', Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, hδw]
    have hw_eq : w = (δ : PSL(2, ℝ))⁻¹ • z₀ := by rw [← hδw, inv_smul_smul]
    rw [hact, hw_eq, (isometry_smul ℍ (δ : PSL(2, ℝ))⁻¹).dist_eq, hdist₀]
    exact hlen
  have htri := dist_triangle ((γ' : PSL(2, ℝ)) • w) w UpperHalfPlane.I
  have hB0 : B ≤ max B 0 := le_max_left B 0
  have hR0 : R ≤ max R 0 := le_max_left R 0
  dsimp [R']
  linarith

/-- **Section 3 (Discreteness of the length spectrum and simple length spectrum)**: for any discrete
cocompact subgroup `Γ ≤ PSL(2, ℝ)` and any bound `B : ℝ`, both `lengthSpectrum Γ ∩ (-∞, B]` and
`simpleLengthSpectrum Γ ∩ (-∞, B]` are finite. -/
theorem finite_lengthSpectrum_inter_Iic (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] (B : ℝ) :
    (Fuchsian.lengthSpectrum Γ ∩ Set.Iic B).Finite ∧
      (simpleLengthSpectrum Γ ∩ Set.Iic B).Finite := by
  let S := { c : ConjClasses Γ |
    ∃ (γ : Γ) (hh : TauCeti.UpperHalfPlane.IsHyperbolic (γ : PSL(2, ℝ))),
      ConjClasses.mk γ = c ∧ TauCeti.UpperHalfPlane.translationLength hh ≤ B }
  have hS_fin : S.Finite := finite_conjClasses_translationLength_le Γ B
  let lenC : ConjClasses Γ → ℝ :=
    Quotient.lift
      (fun γ : Γ ↦ Matrix.ProjectiveSpecialLinearGroup.translationLength (γ : PSL(2, ℝ)))
      (fun a b hab ↦ by
        obtain ⟨c, hc⟩ := isConj_iff.mp hab.symm
        have hval : (a : PSL(2, ℝ)) =
            (c : PSL(2, ℝ)) * (b : PSL(2, ℝ)) * (c : PSL(2, ℝ))⁻¹ := by
          simpa [Subgroup.coe_mul, Subgroup.coe_inv] using (congrArg Subtype.val hc).symm
        rw [hval, Matrix.ProjectiveSpecialLinearGroup.translationLength_conj])
  have hsub : Fuchsian.lengthSpectrum Γ ∩ Set.Iic B ⊆ lenC '' S := by
    rintro ℓ ⟨hmem, hle⟩
    rw [Fuchsian.mem_lengthSpectrum_iff] at hmem
    obtain ⟨g, hgΓ, hg_hyp, rfl⟩ := hmem
    have hh : TauCeti.UpperHalfPlane.IsHyperbolic g :=
      (isHyperbolic_iff_pslIsHyperbolic g).mpr hg_hyp
    have hlen_eq : Matrix.ProjectiveSpecialLinearGroup.translationLength g =
        TauCeti.UpperHalfPlane.translationLength hh :=
      pslTranslationLength_eq_translationLength hh
    exact ⟨ConjClasses.mk ⟨g, hgΓ⟩, ⟨⟨g, hgΓ⟩, hh, rfl, hlen_eq ▸ hle⟩, rfl⟩
  have hfin₁ : (Fuchsian.lengthSpectrum Γ ∩ Set.Iic B).Finite := (hS_fin.image lenC).subset hsub
  exact ⟨hfin₁, hfin₁.subset
    (Set.inter_subset_inter_left _ (simpleLengthSpectrum_subset_lengthSpectrum Γ))⟩

/-- **Section 3 (Finite multiplicity of each length)**: for any discrete cocompact subgroup
`Γ ≤ PSL(2, ℝ)` and any `ℓ : ℝ`, only finitely many conjugacy classes of hyperbolic elements in `Γ`
have translation length equal to `ℓ`. -/
theorem finite_conjClasses_translationLength_eq (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] (ℓ : ℝ) :
    { c : ConjClasses Γ |
      ∃ (γ : Γ) (hh : TauCeti.UpperHalfPlane.IsHyperbolic (γ : PSL(2, ℝ))),
        ConjClasses.mk γ = c ∧
        TauCeti.UpperHalfPlane.translationLength hh = ℓ }.Finite :=
  (finite_conjClasses_translationLength_le Γ ℓ).subset fun _ ⟨γ, hh, hc, heq⟩ ↦
    ⟨γ, hh, hc, heq.le⟩

/-- **Fact 3.1.1 (Section 3.1)**: for every genus `g ≥ 2` and nontrivial element
`a ≠ 1` in `Orientable g 0`, the geodesic length function `lengthFn · a` is real-analytic in
Fenchel–Nielsen coordinates (`fnChart hg`) on `fnDomain g` and nonconstant on
`TeichmullerSpace hg`. -/
theorem fact_analyticOnNhd_lengthFn {g : ℕ} (hg : 2 ≤ g) {a : Orientable g 0} (ha : a ≠ 1) :
    AnalyticOnNhd ℝ
      (fun x : EuclideanSpace ℝ (Fin (6 * g - 6)) ↦
        (by classical exact
          if hx : x ∈ fnDomain g then lengthFn ((fnChart hg).symm ⟨x, hx⟩) a else 0 : ℝ))
      (fnDomain g) ∧
    ∃ X₁ X₂ : TeichmullerSpace hg, lengthFn X₁ a ≠ lengthFn X₂ a :=
  ⟨analyticOnNhd_lengthFn_fnChart hg ha, exists_ne_lengthFn_of_ne_one hg ha⟩

/-! ### 2. Section 1.3 & Section 3.1: Collar Inequality and Simple-Geodesic Characterizations -/

/-- **Equation `(3)` (Section 3.1 — Fuchsian group form)**: Buser's collar
inequality `1 ≤ sinh(ℓ(g₁) / 2) * sinh(ℓ(g₂) / 2)` for transversely intersecting hyperbolic
elements `g₁, g₂` in a discrete torsion-free Fuchsian group `Γ` when `g₁` has a simple axis. -/
theorem collarInequality_fuchsian (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (htf : ∀ g ∈ Γ, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    {g₁ g₂ : PSL(2, ℝ)} (hg₁ : g₁ ∈ Γ) (hg₂ : g₂ ∈ Γ)
    (h₁ : TauCeti.UpperHalfPlane.IsHyperbolic g₁)
    (h₂ : TauCeti.UpperHalfPlane.IsHyperbolic g₂)
    (hsimple : UpperHalfPlane.IsSimpleAxis Γ h₁) {t₁ t₂ : ℝ}
    (hinter : geodesicLine (hyperbolicAxis h₁) t₁ = geodesicLine (hyperbolicAxis h₂) t₂)
    (hne : Set.range (geodesicLine (hyperbolicAxis h₁)) ≠
      Set.range (geodesicLine (hyperbolicAxis h₂))) :
    1 ≤ Real.sinh (Matrix.ProjectiveSpecialLinearGroup.translationLength g₁ / 2) *
      Real.sinh (Matrix.ProjectiveSpecialLinearGroup.translationLength g₂ / 2) :=
  UpperHalfPlane.buserCollar_sinh_mul_sinh_ge_one Γ htf hg₁ hg₂ h₁ h₂ hsimple hinter hne

/-- **Equation `(3)` (Section 3.1 — Teichmüller space form)**: if `a₁` is simple
(`IsSimpleElt hg a₁`) and `axesIntersect X a₁ a₂`, then
`1 ≤ sinh(lengthFn X a₁ / 2) * sinh(lengthFn X a₂ / 2)`. -/
theorem collarInequality_teichmuller {g : ℕ} {hg : 2 ≤ g} {X : TeichmullerSpace hg}
    {a₁ a₂ : Orientable g 0} (hsimple : IsSimpleElt hg a₁) (hinter : axesIntersect X a₁ a₂) :
    1 ≤ Real.sinh (lengthFn X a₁ / 2) * Real.sinh (lengthFn X a₂ / 2) :=
  buserCollar_lengthFn hsimple hinter

/-- **Section 3.1 `ε`-thin-part corollary**: on `thinPart hg ε`, there is a simple element `a₁` of
length `< ε` such that every `a₂` transversely intersecting `a₁` satisfies
`1 ≤ sinh(ε / 2) * sinh(lengthFn X a₂ / 2)`. -/
theorem collarInequality_thinPart {g : ℕ} {hg : 2 ≤ g} {ε : ℝ} {X : TeichmullerSpace hg}
    (hX : X ∈ thinPart hg ε) :
    ∃ a₁, IsSimpleElt hg a₁ ∧ lengthFn X a₁ < ε ∧
      ∀ a₂, axesIntersect X a₁ a₂ → 1 ≤ Real.sinh (ε / 2) * Real.sinh (lengthFn X a₂ / 2) :=
  exists_buserCollar_of_mem_thinPart hX

/-- **Fact 1.3.1 (Section 1.3)**: for every genus `g ≥ 2` and nontrivial element
`a : Orientable g 0`, the image of `lengthFn · a : TeichmullerSpace hg → ℝ` equals `(0, ∞)` if and
only if `a` is simple (`IsSimpleElt hg a`). -/
theorem fact_1_3_1_range_lengthFn_iff_isSimpleElt {g : ℕ} (hg : 2 ≤ g)
    {a : Orientable g 0} (ha : a ≠ 1) :
    Set.range (fun X : TeichmullerSpace hg ↦ lengthFn X a) = Set.Ioi 0 ↔ IsSimpleElt hg a :=
  range_lengthFn_eq_Ioi_iff_isSimpleElt hg ha

/-- **Proposition 3.1.2 (Section 3.1 — universal non-simple lower bound for arbitrary discrete
torsion-free Fuchsian groups, including all finite-volume closed and cusped hyperbolic surfaces)**:
in any discrete torsion-free subgroup `Γ ≤ PSL(2, ℝ)` (for instance, the uniformizing Fuchsian
group of any finite-volume hyperbolic surface of arbitrary genus and cusp count, including the
three-punctured sphere `Σ_{0, 3}`), every hyperbolic element `g ∈ Γ` whose axis is not simple
(`¬ UpperHalfPlane.IsSimpleAxis Γ hh`) has translation length at least `2 * Real.arsinh 1 > 0`. -/
theorem prop_characterise_simple_nonSimple_lower_bound_fuchsian
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (htf : ∀ u ∈ Γ, ∀ n : ℕ, 0 < n → u ^ n = 1 → u = 1)
    {g : PSL(2, ℝ)} (hg : g ∈ Γ) (hh : TauCeti.UpperHalfPlane.IsHyperbolic g)
    (hns : ¬ UpperHalfPlane.IsSimpleAxis Γ hh) :
    2 * Real.arsinh 1 ≤ TauCeti.UpperHalfPlane.translationLength hh := by
  rw [UpperHalfPlane.isSimpleAxis_iff] at hns
  push Not at hns
  obtain ⟨δ, hδ, hne_ax, hnot_disj⟩ := hns
  rw [Set.not_disjoint_iff] at hnot_disj
  obtain ⟨z, hzδ, hzg⟩ := hnot_disj
  have hg₂ : δ * g * δ⁻¹ ∈ Γ := Γ.mul_mem (Γ.mul_mem hδ hg) (Γ.inv_mem hδ)
  have hh₂ : TauCeti.UpperHalfPlane.IsHyperbolic (δ * g * δ⁻¹) := isHyperbolic_conj δ hh
  have hconj : Set.range (geodesicLine (hyperbolicAxis hh₂)) =
      δ • Set.range (geodesicLine (hyperbolicAxis hh)) :=
    range_geodesicLine_hyperbolicAxis_conj δ hh
  rw [← hconj] at hzδ hne_ax
  obtain ⟨t₁, ht₁⟩ := hzg
  obtain ⟨t₂, ht₂⟩ := hzδ
  have hcollar := UpperHalfPlane.one_le_sinh_half_mul_sinh_half_mul_sin_of_axes_inter
    Γ htf hg hg₂ hh hh₂ (ht₁.trans ht₂.symm) hne_ax.symm
  dsimp only at hcollar
  rw [Matrix.ProjectiveSpecialLinearGroup.translationLength_conj,
    pslTranslationLength_eq_translationLength hh] at hcollar
  have hpos : 0 < Real.sinh (TauCeti.UpperHalfPlane.translationLength hh / 2) :=
    Real.sinh_pos_iff.mpr (half_pos (TauCeti.UpperHalfPlane.translationLength_pos hh))
  have hsin_le :
      Real.sin (geodesicAngle
        (hyperbolicAxis hh * ↑(Matrix.SpecialLinearGroup.dilation t₁))
        (hyperbolicAxis hh₂ * ↑(Matrix.SpecialLinearGroup.dilation t₂))) ≤ 1 :=
    Real.sin_le_one _
  have hsq : 1 ≤ Real.sinh (TauCeti.UpperHalfPlane.translationLength hh / 2) ^ 2 := by
    nlinarith [sq_nonneg (Real.sinh (TauCeti.UpperHalfPlane.translationLength hh / 2))]
  have h1le : 1 ≤ Real.sinh (TauCeti.UpperHalfPlane.translationLength hh / 2) := by nlinarith
  have harsinh : Real.arsinh 1 ≤ TauCeti.UpperHalfPlane.translationLength hh / 2 := by
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh]
    exact h1le
  linarith

/-- **Proposition 3.1.2 (Section 3.1 — closed-surface Teichmüller characterization)**: for every
closed orientable hyperbolic surface of genus `g ≥ 2` and nontrivial element `a : Orientable g 0`:
1. `sInf (Set.range (lengthFn · a)) = 0` if and only if `IsSimpleElt hg a`;
2. if `¬ IsSimpleElt hg a`, then `2 * arsinh 1 ≤ lengthFn X a` uniformly for all `X` (see also
   `prop_characterise_simple_nonSimple_lower_bound_fuchsian` for arbitrary discrete torsion-free
   Fuchsian groups, including all finite-volume cusped surfaces);
3. `lengthFn · a` is unbounded above on `TeichmullerSpace hg` (`∀ M, ∃ X, M < lengthFn X a`). -/
theorem prop_characterise_simple_sInf_lengthFn {g : ℕ} (hg : 2 ≤ g)
    {a : Orientable g 0} (ha : a ≠ 1) :
    (sInf (Set.range (fun X : TeichmullerSpace hg ↦ lengthFn X a)) = 0 ↔ IsSimpleElt hg a) ∧
    (¬ IsSimpleElt hg a → ∀ X : TeichmullerSpace hg, 2 * Real.arsinh 1 ≤ lengthFn X a) ∧
    (∀ M : ℝ, ∃ X : TeichmullerSpace hg, M < lengthFn X a) :=
  ⟨sInf_lengthFn_eq_zero_iff_isSimpleElt hg ha,
    fun hns X ↦ two_mul_arsinh_one_le_lengthFn_of_not_isSimpleElt ha hns X,
    tendsto_lengthFn_pinch_of_ne_one hg ha⟩

/-! ### 3. Section 5: Counter-Clockwise Angle on Teichmüller Space & Trace–Angle Relation -/

/-- Counter-clockwise line-to-line intersection angle `ccwAngleFn X a₁ a₂ ∈ (0, π)` on
`TeichmullerSpace hg` (and `0` when `¬ axesIntersect X a₁ a₂`), defined by reducing
`angleFn X a₁ a₂` modulo `π`. -/
def ccwAngleFn {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) (a₁ a₂ : Orientable g 0) : ℝ :=
  modPiAngle (angleFn X a₁ a₂)

/-- Definitional unfolding of `ccwAngleFn`. -/
theorem ccwAngleFn_def {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) (a₁ a₂ : Orientable g 0) :
    ccwAngleFn X a₁ a₂ = modPiAngle (angleFn X a₁ a₂) := by rfl

/-- On any marked representation `r`, `ccwAngleFn (mk r) a₁ a₂` coincides with `ccwLineAngle`
applied to the unoriented axes of `r.1 a₁` and `r.1 a₂`. -/
theorem ccwAngleFn_mk_eq_ccwLineAngle {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a₁ a₂ : Orientable g 0} (ha₁ : a₁ ≠ 1) (ha₂ : a₂ ≠ 1) :
    ccwAngleFn (mk r) a₁ a₂ =
      ccwLineAngle
        (Set.range (geodesicLine (hyperbolicAxis (r.2.isHyperbolic_of_ne_one ha₁))))
        (Set.range (geodesicLine (hyperbolicAxis (r.2.isHyperbolic_of_ne_one ha₂)))) := by
  rw [ccwAngleFn_def, angleFn_mk,
    ccwLineAngle_eq_modPiAngle (r.2.isHyperbolic_of_ne_one ha₁) (r.2.isHyperbolic_of_ne_one ha₂)]

/-- **Orientation dichotomy for `ccwAngleFn`**: for intersecting elements `a₁, a₂`, whether
`ccwAngleFn X a₁ a₂` equals `unorientedAngleFn X a₁ a₂` or `π - unorientedAngleFn X a₁ a₂`
(`= unorientedAngleFn X a₁ a₂⁻¹`) is independent of `X ∈ TeichmullerSpace hg`. -/
theorem ccwAngleFn_eq_ite_unorientedAngleFn {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    {a₁ a₂ : Orientable g 0} (h : axesIntersect X a₁ a₂) :
    ccwAngleFn X a₁ a₂ =
      if angleFn (basepoint hg) a₁ a₂ < Real.pi then unorientedAngleFn X a₁ a₂
      else Real.pi - unorientedAngleFn X a₁ a₂ := by
  rw [ccwAngleFn_def, angleFn_eq_ite_unorientedAngleFn X h, modPiAngle_def]
  have hu := unorientedAngleFn_mem_Ioo h
  split_ifs with hlt h2
  · rfl
  · exact absurd hu.2 h2
  · exfalso; linarith [hu.2]
  · ring

/-- Expressing `ccwAngleFn X a₁ a₂` directly as `unorientedAngleFn X a₁ b` where `b = a₂` or
`b = a₂⁻¹` according to the basepoint orientation. -/
theorem ccwAngleFn_eq_unorientedAngleFn_or_inv {g : ℕ} {hg : 2 ≤ g}
    {a₁ a₂ : Orientable g 0} (hbase : axesIntersect (basepoint hg) a₁ a₂) :
    (∀ X : TeichmullerSpace hg, ccwAngleFn X a₁ a₂ = unorientedAngleFn X a₁ a₂) ∨
      (∀ X : TeichmullerSpace hg, ccwAngleFn X a₁ a₂ = unorientedAngleFn X a₁ a₂⁻¹) := by
  by_cases hlt : angleFn (basepoint hg) a₁ a₂ < Real.pi
  · left
    intro X
    have hX := (axesIntersect_iff_const X (basepoint hg) a₁ a₂).mpr hbase
    rw [ccwAngleFn_eq_ite_unorientedAngleFn X hX, ite_eq_left hlt]
  · right
    intro X
    have hX := (axesIntersect_iff_const X (basepoint hg) a₁ a₂).mpr hbase
    rw [ccwAngleFn_eq_ite_unorientedAngleFn X hX, ite_eq_right hlt,
      unorientedAngleFn_inv_right hX]

/-- **Equation `(4)` (Section 5.1 — cosine form)**: trace-difference formula for
`cos (angleFn X a₁ a₂)`. -/
theorem traceAngleRelation_cos {g : ℕ} {hg : 2 ≤ g} {X : TeichmullerSpace hg}
    {a₁ a₂ : Orientable g 0} (h : axesIntersect X a₁ a₂) :
    Real.cos (angleFn X a₁ a₂) =
      (traceSq X (a₁ * a₂) - traceSq X (a₁ * a₂⁻¹)) /
        Real.sqrt (traceSq X a₁ * traceSq X a₂ * (traceSq X a₁ - 4) * (traceSq X a₂ - 4)) :=
  cos_angleFn_eq_traceSq_diff h

/-- **Equation `(4)` (Section 5.1 — commutator sine-squared form)**:
`sin^2(angleFn X a₁ a₂)` and `sin^2(ccwAngleFn X a₁ a₂)` in terms of `commutatorTraceFn` and
`traceSq` (equivalently `sinh(ℓ/2)`). -/
theorem traceAngleRelation_sin_sq {g : ℕ} {hg : 2 ≤ g} {X : TeichmullerSpace hg}
    {a₁ a₂ : Orientable g 0} (h : axesIntersect X a₁ a₂) :
    Real.sin (angleFn X a₁ a₂) ^ 2 =
        4 * (2 - commutatorTraceFn X a₁ a₂) / ((traceSq X a₁ - 4) * (traceSq X a₂ - 4)) ∧
      Real.sin (ccwAngleFn X a₁ a₂) ^ 2 =
        (2 - commutatorTraceFn X a₁ a₂) /
          (4 * Real.sinh (lengthFn X a₁ / 2) ^ 2 * Real.sinh (lengthFn X a₂ / 2) ^ 2) := by
  refine ⟨sin_sq_angleFn_eq_commutatorTraceFn h, ?_⟩
  have hbase : axesIntersect (basepoint hg) a₁ a₂ :=
    (axesIntersect_iff_const X (basepoint hg) a₁ a₂).mp h
  have hsin_eq : Real.sin (ccwAngleFn X a₁ a₂) ^ 2 =
      Real.sin (unorientedAngleFn X a₁ a₂) ^ 2 := by
    rw [ccwAngleFn_eq_ite_unorientedAngleFn X h]
    split_ifs
    · rfl
    · rw [Real.sin_pi_sub]
  rw [hsin_eq, sin_sq_unorientedAngleFn_eq_commutatorTraceFn h,
    traceSq_sub_four_eq_four_mul_sinh_sq_half_lengthFn X a₁,
    traceSq_sub_four_eq_four_mul_sinh_sq_half_lengthFn X a₂]
  have hs₁ : Real.sinh (lengthFn X a₁ / 2) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (half_pos (lengthFn_pos X (axesIntersect_ne_one_left h)))).ne'
  have hs₂ : Real.sinh (lengthFn X a₂ / 2) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (half_pos (lengthFn_pos X (axesIntersect_ne_one_right h)))).ne'
  field_simp [hs₁, hs₂]

/-- **Proposition (Section 5 — Real-analyticity of intersection angles on Teichmüller space)**:
for every genus `g ≥ 2` and transversely intersecting elements `a₁, a₂ : Orientable g 0`, the angle
functions `ccwAngleFn · a₁ a₂`, `unorientedAngleFn · a₁ a₂`, and `angleFn · a₁ a₂` are all
real-analytic on `fnDomain g` in Fenchel–Nielsen coordinates `fnChart hg`. -/
theorem prop_analyticOnNhd_angles_fnChart {g : ℕ} (hg : 2 ≤ g)
    {a₁ a₂ : Orientable g 0} (hinter : axesIntersect (basepoint hg) a₁ a₂) :
    AnalyticOnNhd ℝ
      (fun x : EuclideanSpace ℝ (Fin (6 * g - 6)) ↦
        (by classical exact
          if hx : x ∈ fnDomain g then ccwAngleFn ((fnChart hg).symm ⟨x, hx⟩) a₁ a₂ else 0 : ℝ))
      (fnDomain g) ∧
    AnalyticOnNhd ℝ
      (fun x : EuclideanSpace ℝ (Fin (6 * g - 6)) ↦
        (by classical exact
          if hx : x ∈ fnDomain g then
            unorientedAngleFn ((fnChart hg).symm ⟨x, hx⟩) a₁ a₂
          else 0 : ℝ))
      (fnDomain g) ∧
    AnalyticOnNhd ℝ
      (fun x : EuclideanSpace ℝ (Fin (6 * g - 6)) ↦
        (by classical exact
          if hx : x ∈ fnDomain g then angleFn ((fnChart hg).symm ⟨x, hx⟩) a₁ a₂ else 0 : ℝ))
      (fnDomain g) := by
  refine ⟨?_, analyticOnNhd_unorientedAngleFn_fnChart hg hinter,
    analyticOnNhd_angleFn_fnChart hg hinter⟩
  rcases ccwAngleFn_eq_unorientedAngleFn_or_inv hinter with heq | heq
  · refine (analyticOnNhd_unorientedAngleFn_fnChart hg hinter).congr (isOpen_fnDomain g)
      fun x hx ↦ ?_
    rw [dite_eq_left hx, dite_eq_left hx, heq]
  · have hinter' : axesIntersect (basepoint hg) a₁ a₂⁻¹ :=
      (axesIntersect_inv_right (basepoint hg) a₁ a₂).mpr hinter
    refine (analyticOnNhd_unorientedAngleFn_fnChart hg hinter').congr (isOpen_fnDomain g)
      fun x hx ↦ ?_
    rw [dite_eq_left hx, dite_eq_left hx, heq]

/-! ### 4. Section 5.1: Cross-Ratio Formula (Equation `(5)`) & Sign-Correction Witness -/

/-- **Corrected Equation `(5)` (Section 5.1)**: for unit-circle ideal endpoints
`±1` and `±exp(iθ)` (`cos θ ≠ -1`), the exact complex cross-ratio product equals
`-tan(θ / 2) ^ 2` (with a minus sign), while its complex modulus equals `+tan(θ / 2) ^ 2`. -/
theorem crossRatio_formula_corrected (θ : ℝ) (hcos : Real.cos θ ≠ -1) :
    ((1 - Complex.exp (θ * Complex.I)) / (1 + Complex.exp (θ * Complex.I))) *
        ((-1 + Complex.exp (θ * Complex.I)) / (-1 - Complex.exp (θ * Complex.I))) =
      -((Real.tan (θ / 2) ^ 2 : ℝ) : ℂ) ∧
    ((1 - Complex.exp (θ * Complex.I)) / (1 + Complex.exp (θ * Complex.I))) ^ 2 =
      -((Real.tan (θ / 2) ^ 2 : ℝ) : ℂ) ∧
    ‖((1 - Complex.exp (θ * Complex.I)) / (1 + Complex.exp (θ * Complex.I))) ^ 2‖ =
      Real.tan (θ / 2) ^ 2 := by
  have hcr := UpperHalfPlane.crossRatio_axes_eq_neg_tan_sq θ hcos
  have habs := UpperHalfPlane.abs_crossRatio_axes_eq_tan_sq θ hcos
  have h1p : 1 + Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re, Complex.exp_ofReal_mul_I_re] at hre
    exact hcos (by linarith)
  have hm1 : -1 - Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
    rw [show -1 - Complex.exp ((θ : ℂ) * Complex.I) = -(1 + Complex.exp ((θ : ℂ) * Complex.I)) by
      ring]
    exact neg_ne_zero.mpr h1p
  have hsq_eq :
      ((1 - Complex.exp ((θ : ℂ) * Complex.I)) / (1 + Complex.exp ((θ : ℂ) * Complex.I))) *
        ((-1 + Complex.exp ((θ : ℂ) * Complex.I)) / (-1 - Complex.exp ((θ : ℂ) * Complex.I))) =
      ((1 - Complex.exp ((θ : ℂ) * Complex.I)) / (1 + Complex.exp ((θ : ℂ) * Complex.I))) ^ 2 := by
    rw [sq]; field_simp [h1p, hm1]; ring
  exact ⟨hcr, hsq_eq ▸ hcr, hsq_eq ▸ habs⟩

/-- **Sign-discrepancy witness for Equation `(5)` (Section 5.1, `axes_mondal.tex:1145–1152`)**:
under standard Lean axioms, for every intersection angle `θ ∈ (0, π)`, the complex expression
`((1 - e^{iθ}) / (1 + e^{iθ})) ^ 2` printed in Equation `(5)` is strictly negative real
(`= -tan^2(θ / 2)`) and is never equal to `+tan^2(θ / 2)` without the minus sign (whereas its
complex modulus used in Section 6.1 equals `+tan^2(θ / 2)`). -/
theorem crossRatio_formula_sign_disproof {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    ((1 - Complex.exp (θ * Complex.I)) / (1 + Complex.exp (θ * Complex.I))) ^ 2 ≠
      ((Real.tan (θ / 2) : ℂ) ^ 2) := by
  have hcos : Real.cos θ ≠ -1 := by
    have hgt : -1 < Real.cos θ := by
      simpa [Real.cos_pi] using
        Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
    linarith
  have htan_pos : 0 < Real.tan (θ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hθ.1) (by linarith [hθ.2])
  obtain ⟨_, hsq, _⟩ := crossRatio_formula_corrected θ hcos
  intro hfalse
  rw [hsq, ← Complex.ofReal_pow] at hfalse
  have hre := congrArg Complex.re hfalse
  simp only [Complex.neg_re, Complex.ofReal_re] at hre
  nlinarith [sq_pos_of_pos htan_pos]

end Papers.arxiv_1709_08958
