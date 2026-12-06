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

public import PaperLib.Analysis.Complex.Fuchsian.LengthSpectrum
public import PaperLib.Analysis.Complex.Fuchsian.LimitSet
public import PaperLib.Geometry.Hyperbolic.CollarInequality
public import PaperLib.Topology.SurfaceMappingClass.TeichmullerInvariants

import PaperLib.Topology.SurfaceMappingClass.FenchelNielsenTwist
import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxes
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Commensurable
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Angle

/-!
# Definitions for `arXiv:1709.08958`: Geodesic Intersections and Isoaxial Fuchsian Groups

This module formalizes the foundational definitions of Greg McShane, *Geodesic intersections and
isoxial Fuchsian groups* (`arXiv:1709.08958`), linking them directly to the canonical Fuchsian and
Teichmüller carriers in `PaperLib`:

* **Isoaxiality and determination by axes** (Section 1.1): `PaperLib.Fuchsian.axisSet`,
  `PaperLib.Fuchsian.IsIsoaxial`, `PaperLib.Fuchsian.autAxes`, and `IsDeterminedByAxes`
  (determination up to commensurability by hyperbolic axes among discrete cofinite Fuchsian groups).
* **Line-to-line counter-clockwise intersection angle** (Section 1.2): `modPiAngle` and
  `ccwLineAngle L₁ L₂ ∈ (0, π)`, proved independent of axis orientation and invariant under the
  diagonal `PSL(2, ℝ)` action (`ccwLineAngle_smul`).
* **Angle spectrum and multiplicity** (Section 1.2): `IntersectingAxisPair`,
  `AxisIntersectionQuot`, `quotAngle`, `angleSpectrumSet`, and `angleMultiplicity`.
* **Simple length spectrum** (Section 3): `simpleLengthSpectrum` alongside
  `Fuchsian.lengthSpectrum`.
-/

public section

noncomputable section

open Filter Fuchsian Metric MulAction OnePoint PaperLib.Fuchsian Real Set Subgroup TauCeti
  TauCeti.SurfaceGroup TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real Topology

namespace Papers.arxiv_1709_08958

/-! ### 1. Determination Up to Commensurability by Hyperbolic Axes (Section 1.1) -/

/-- **Definition** (Section 1.1): A Fuchsian group `Γ ≤ PSL(2, ℝ)` is *determined (up to
commensurability) by its axes* (within the class of cofinite Fuchsian groups of Section 1) if every
discrete cofinite subgroup `Δ ≤ PSL(2, ℝ)` isoaxial with `Γ` (`PaperLib.Fuchsian.IsIsoaxial Γ Δ`,
i.e., `axisSet Γ = axisSet Δ`) is commensurable with `Γ` (`Subgroup.Commensurable Γ Δ`). -/
def IsDeterminedByAxes (Γ : Subgroup PSL(2, ℝ)) : Prop :=
  ∀ Δ : Subgroup PSL(2, ℝ), DiscreteTopology Δ → Δ.IsCofinite →
    PaperLib.Fuchsian.IsIsoaxial Γ Δ → Subgroup.Commensurable Γ Δ

/-- Definitional unfolding of `IsDeterminedByAxes`. -/
theorem isDeterminedByAxes_def (Γ : Subgroup PSL(2, ℝ)) :
    IsDeterminedByAxes Γ ↔
      ∀ Δ : Subgroup PSL(2, ℝ), DiscreteTopology Δ → Δ.IsCofinite →
        PaperLib.Fuchsian.IsIsoaxial Γ Δ → Subgroup.Commensurable Γ Δ := by rfl

/-- Simp characterization of `IsDeterminedByAxes`. -/
@[simp]
theorem isDeterminedByAxes_iff {Γ : Subgroup PSL(2, ℝ)} :
    IsDeterminedByAxes Γ ↔
      ∀ Δ : Subgroup PSL(2, ℝ), DiscreteTopology Δ → Δ.IsCofinite →
        PaperLib.Fuchsian.IsIsoaxial Γ Δ → Subgroup.Commensurable Γ Δ := by rfl

private lemma mem_conjAct_smul_iff_defs {h x : PSL(2, ℝ)} {G : Subgroup PSL(2, ℝ)} :
    x ∈ ConjAct.toConjAct h • G ↔ h⁻¹ * x * h ∈ G := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.toConjAct_smul, inv_inv]

/-- Conjugation invariance of `IsDeterminedByAxes` under `PSL(2, ℝ)`. -/
theorem isDeterminedByAxes_conj_iff (g : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ)) :
    IsDeterminedByAxes (ConjAct.toConjAct g • Γ) ↔ IsDeterminedByAxes Γ := by
  have haux : ∀ (h : PSL(2, ℝ)) (G : Subgroup PSL(2, ℝ)),
      IsDeterminedByAxes G → IsDeterminedByAxes (ConjAct.toConjAct h • G) := by
    intro h G hdet Δ hdisc hcof hiso
    let Δ' : Subgroup PSL(2, ℝ) := ConjAct.toConjAct h⁻¹ • Δ
    have hdisc' : DiscreteTopology Δ' := by
      let f : Δ' → Δ := fun y ↦ ⟨h * y.1 * h⁻¹, by
        have hy := mem_conjAct_smul_iff_defs.mp y.2
        simpa [mul_assoc] using hy⟩
      have hf_inj : Function.Injective f := fun y₁ y₂ heq ↦ Subtype.ext <| by
        have hval : h * y₁.1 * h⁻¹ = h * y₂.1 * h⁻¹ := congrArg Subtype.val heq
        calc y₁.1 = h⁻¹ * (h * y₁.1 * h⁻¹) * h := by group
          _ = h⁻¹ * (h * y₂.1 * h⁻¹) * h := by rw [hval]
          _ = y₂.1 := by group
      have hf_cont : Continuous f :=
        ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
      have hopen : ∀ x : Δ', IsOpen ({x} : Set Δ') := fun x ↦ by
        have hpre : f ⁻¹' ({f x} : Set Δ) = {x} := by
          ext z; simp [hf_inj.eq_iff]
        rw [← hpre]
        exact (isOpen_discrete ({f x} : Set Δ)).preimage hf_cont
      exact discreteTopology_iff_forall_isOpen.mpr fun s ↦ by
        rw [show s = ⋃ x ∈ s, ({x} : Set Δ') by ext y; simp]
        exact isOpen_biUnion fun x _ ↦ hopen x
    have hcof' : Δ'.IsCofinite := (Subgroup.isCofinite_conjAct_smul_iff h⁻¹).mpr hcof
    have hiso' : IsIsoaxial G Δ' := by
      rw [isIsoaxial_def] at hiso ⊢
      rw [axisSet_conj] at hiso
      rw [axisSet_conj, ← hiso, ← Set.image_comp]
      ext L; simp [inv_smul_smul]
    have hcomm' : Subgroup.Commensurable G Δ' := hdet Δ' hdisc' hcof' hiso'
    have hmapG : G.map (MulAut.conj h).toMonoidHom = ConjAct.toConjAct h • G := by
      ext x
      rw [Subgroup.mem_map, mem_conjAct_smul_iff_defs]
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact ⟨fun ⟨y, hy, heq⟩ ↦ heq ▸ by simpa [mul_assoc] using hy,
        fun hx ↦ ⟨h⁻¹ * x * h, hx, by group⟩⟩
    have hmapΔ : Δ'.map (MulAut.conj h).toMonoidHom = Δ := by
      ext x
      rw [Subgroup.mem_map]
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' := mem_conjAct_smul_iff_defs.mp hy
        simpa [mul_assoc] using hy'
      · intro hx
        refine ⟨h⁻¹ * x * h, mem_conjAct_smul_iff_defs.mpr ?_, by group⟩
        simpa [mul_assoc] using hx
    rw [← hmapG, ← hmapΔ]
    exact (Subgroup.Commensurable.map_injective_iff (MulAut.conj h).injective).mpr hcomm'
  exact ⟨fun h ↦ by simpa [← mul_smul] using haux g⁻¹ _ h, haux g Γ⟩

/-! ### 2. Counter-Clockwise Unoriented Line-to-Line Intersection Angle (Section 1.2) -/

/-- Reduction of an oriented angle `θ ∈ [0, 2π)` modulo `π` into `[0, π)` (`θ` if `θ < π`, and
`θ - π` otherwise). -/
def modPiAngle (θ : ℝ) : ℝ :=
  if θ < Real.pi then θ else θ - Real.pi

/-- Definitional unfolding of `modPiAngle`. -/
theorem modPiAngle_def (θ : ℝ) :
    modPiAngle θ = if θ < Real.pi then θ else θ - Real.pi := by rfl

/-- `modPiAngle 0 = 0`. -/
@[simp]
theorem modPiAngle_zero : modPiAngle 0 = 0 := by
  rw [modPiAngle_def, ite_eq_left Real.pi_pos]

/-- For `θ ∈ (0, 2π) \ {π}`, `modPiAngle θ ∈ (0, π)`. -/
theorem modPiAngle_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) (hne : θ ≠ Real.pi) :
    modPiAngle θ ∈ Set.Ioo 0 Real.pi := by
  rw [modPiAngle_def]
  split_ifs with hlt
  · exact ⟨hθ.1, hlt⟩
  · have hgt : Real.pi < θ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    exact ⟨by linarith, by linarith [hθ.2]⟩

/-- Doubling `modPiAngle θ` in `Real.Angle` agrees with `((2 * θ : ℝ) : Real.Angle)`. -/
theorem coe_two_mul_modPiAngle (θ : ℝ) :
    ((2 * modPiAngle θ : ℝ) : Real.Angle) = ((2 * θ : ℝ) : Real.Angle) := by
  rw [modPiAngle_def]
  split_ifs with hlt
  · rfl
  · rw [show 2 * (θ - Real.pi) = 2 * θ - 2 * Real.pi by ring, Real.Angle.coe_sub,
      Real.Angle.coe_two_pi, sub_zero]

/-- Two angles `θ₁, θ₂ ∈ (0, 2π) \ {π}` have equal `modPiAngle` whenever their doubles in
`Real.Angle` coincide. -/
theorem modPiAngle_eq_of_coe_two_mul_eq {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Set.Ioo 0 (2 * Real.pi)) (hne₁ : θ₁ ≠ Real.pi)
    (h₂ : θ₂ ∈ Set.Ioo 0 (2 * Real.pi)) (hne₂ : θ₂ ≠ Real.pi)
    (h2 : ((2 * θ₁ : ℝ) : Real.Angle) = ((2 * θ₂ : ℝ) : Real.Angle)) :
    modPiAngle θ₁ = modPiAngle θ₂ := by
  have hm₁ := modPiAngle_mem_Ioo h₁ hne₁
  have hm₂ := modPiAngle_mem_Ioo h₂ hne₂
  have hc : ((2 * modPiAngle θ₁ : ℝ) : Real.Angle) = ((2 * modPiAngle θ₂ : ℝ) : Real.Angle) := by
    rw [coe_two_mul_modPiAngle, coe_two_mul_modPiAngle, h2]
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hmem₁ : 2 * modPiAngle θ₁ ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi) :=
    ⟨by linarith [hm₁.1], by linarith [hm₁.2]⟩
  have hmem₂ : 2 * modPiAngle θ₂ ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi) :=
    ⟨by linarith [hm₂.1], by linarith [hm₂.2]⟩
  have heq : 2 * modPiAngle θ₁ = 2 * modPiAngle θ₂ :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico hmem₁ hmem₂).mp hc
  linarith

private lemma two_nsmul_geodesicAxisAngle_eq_of_range_eq_left {g₁ g₁' g₂ : PSL(2, ℝ)}
    (h₁ : IsHyperbolic g₁) (h₁' : IsHyperbolic g₁') (h₂ : IsHyperbolic g₂)
    (hinter : AxesIntersect g₁ g₂)
    (hrange : Set.range (geodesicLine (hyperbolicAxis h₁')) =
      Set.range (geodesicLine (hyperbolicAxis h₁))) :
    2 • geodesicAxisAngle g₁' g₂ = 2 • geodesicAxisAngle g₁ g₂ := by
  obtain ⟨hne, z, ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ := (Fuchsian.axesIntersect_iff h₁ h₂).mp hinter
  have hz₁ : z ∈ Set.range (geodesicLine (hyperbolicAxis h₁)) := ⟨t₁, ht₁⟩
  have hz₂ : z ∈ Set.range (geodesicLine (hyperbolicAxis h₂)) := ⟨t₂, ht₂⟩
  have hne' : Set.range (geodesicLine (hyperbolicAxis h₁')) ≠
      Set.range (geodesicLine (hyperbolicAxis h₂)) := hrange.trans_ne hne
  have hz₁' : z ∈ Set.range (geodesicLine (hyperbolicAxis h₁')) := hrange.symm ▸ hz₁
  let σ : PSL(2, ℝ) := hyperbolicAxis h₁ * ((Matrix.SpecialLinearGroup.dilation t₁ : SL(2, ℝ)) :
    PSL(2, ℝ))
  have hσz : σ • UpperHalfPlane.I = z := by
    rw [← geodesicLine_zero σ, show σ = hyperbolicAxis h₁ * _ from rfl,
      geodesicLine_mul_dilation, add_zero, ht₁]
  have h_smul_ne : ∀ {g : PSL(2, ℝ)} (hg : IsHyperbolic g), g • z ≠ z := fun hg heq ↦ by
    have hle := translationLength_le_dist_smul hg z
    rw [heq, dist_self] at hle
    exact (translationLength_pos hg).not_ge hle
  let k₂ : PSL(2, ℝ) := σ⁻¹ * hyperbolicAxis h₂ *
    ((Matrix.SpecialLinearGroup.dilation t₂ : SL(2, ℝ)) : PSL(2, ℝ))
  have hk₂I : k₂ • UpperHalfPlane.I = UpperHalfPlane.I := by
    dsimp [k₂]
    rw [← geodesicLine_zero (σ⁻¹ * hyperbolicAxis h₂ * _), geodesicLine_mul_dilation, add_zero,
      ← smul_geodesicLine, ht₂, ← hσz, inv_smul_smul]
  obtain ⟨φ, hφ⟩ := Matrix.ProjectiveSpecialLinearGroup.exists_rotation_eq_of_smul_I_eq_I hk₂I
  have hg₂_pt : σ⁻¹ • (g₂ • z) =
      geodesicLine (↑(Matrix.SpecialLinearGroup.rotation φ)) (translationLength h₂) := by
    have hconj₂ : (hyperbolicAxis h₂)⁻¹ * g₂ * hyperbolicAxis h₂ =
        ((Matrix.SpecialLinearGroup.dilation (translationLength h₂) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      have h2 := congrArg (fun x ↦ (hyperbolicAxis h₂)⁻¹ * x * hyperbolicAxis h₂)
        (eq_conj_dilation_translationLength h₂)
      simpa [mul_assoc] using h2
    have hinv : (((Matrix.SpecialLinearGroup.dilation t₂ : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ =
        ((Matrix.SpecialLinearGroup.dilation (-t₂) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv]
    have hk₂' : σ⁻¹ * hyperbolicAxis h₂ =
        k₂ * ((Matrix.SpecialLinearGroup.dilation (-t₂) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      dsimp [k₂]; rw [← hinv]; group
    have hcomm : ((Matrix.SpecialLinearGroup.dilation (-t₂) : SL(2, ℝ)) : PSL(2, ℝ)) *
        ((Matrix.SpecialLinearGroup.dilation (translationLength h₂) : SL(2, ℝ)) : PSL(2, ℝ)) *
        ((Matrix.SpecialLinearGroup.dilation (-t₂) : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ =
        ((Matrix.SpecialLinearGroup.dilation (translationLength h₂) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv, neg_neg,
        ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        ← Matrix.SpecialLinearGroup.dilation_add, ← Matrix.SpecialLinearGroup.dilation_add]
      congr 2; ring
    have hσ₂ : σ⁻¹ * g₂ * σ = (↑(Matrix.SpecialLinearGroup.rotation φ) : PSL(2, ℝ)) *
        ((Matrix.SpecialLinearGroup.dilation (translationLength h₂) : SL(2, ℝ)) : PSL(2, ℝ)) *
        (↑(Matrix.SpecialLinearGroup.rotation φ) : PSL(2, ℝ))⁻¹ := by
      calc σ⁻¹ * g₂ * σ = (σ⁻¹ * hyperbolicAxis h₂) *
            ((hyperbolicAxis h₂)⁻¹ * g₂ * hyperbolicAxis h₂) *
            (σ⁻¹ * hyperbolicAxis h₂)⁻¹ := by group
        _ = k₂ * (((Matrix.SpecialLinearGroup.dilation (-t₂) : SL(2, ℝ)) : PSL(2, ℝ)) *
            ((Matrix.SpecialLinearGroup.dilation (translationLength h₂) : SL(2, ℝ)) : PSL(2, ℝ)) *
            ((Matrix.SpecialLinearGroup.dilation (-t₂) : SL(2, ℝ)) : PSL(2, ℝ))⁻¹) * k₂⁻¹ := by
            rw [hconj₂, hk₂']; group
        _ = _ := by rw [hcomm, hφ]
    rw [← hσz, ← mul_smul, ← mul_smul, hσ₂, mul_smul, mul_smul,
      show ((↑(Matrix.SpecialLinearGroup.rotation φ) : PSL(2, ℝ))⁻¹) • UpperHalfPlane.I =
        UpperHalfPlane.I by
        rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.rotation_inv,
          UpperHalfPlane.pslMk_smul, rotation_smul_I],
      UpperHalfPlane.pslMk_smul (Matrix.SpecialLinearGroup.dilation _),
      ← geodesicLine_one_eq_dilation_smul_I, smul_geodesicLine, mul_one]
  have hangle_eval : ∀ {g : PSL(2, ℝ)} (hg : IsHyperbolic g),
      Set.range (geodesicLine (hyperbolicAxis hg)) = Set.range (geodesicLine σ) →
      2 • UpperHalfPlane.orientedAngle z (g • z) (g₂ • z) = ((4 * φ : ℝ) : Real.Angle) := by
    intro g hg hr
    rcases TopologicalSpace.eq_mul_dilation_or_pslS_of_range_geodesicLine_eq hr.symm with
      ⟨s, hs⟩ | ⟨s, hs⟩
    · have hg_conj : σ⁻¹ * g * σ =
          ((Matrix.SpecialLinearGroup.dilation (translationLength hg) : SL(2, ℝ)) :
            PSL(2, ℝ)) := by
        have hc := eq_conj_dilation_translationLength hg
        rw [hs] at hc
        calc σ⁻¹ * g * σ = σ⁻¹ * ((σ * ↑(Matrix.SpecialLinearGroup.dilation s)) *
              ↑(Matrix.SpecialLinearGroup.dilation (translationLength hg)) *
              (σ * ↑(Matrix.SpecialLinearGroup.dilation s))⁻¹) * σ := by rw [← hc]
          _ = ↑(Matrix.SpecialLinearGroup.dilation s) *
              ↑(Matrix.SpecialLinearGroup.dilation (translationLength hg)) *
              (↑(Matrix.SpecialLinearGroup.dilation s))⁻¹ := by group
          _ = ↑(Matrix.SpecialLinearGroup.dilation (translationLength hg)) := by
              rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
                Matrix.SpecialLinearGroup.dilation_inv, ← Matrix.SpecialLinearGroup.dilation_add,
                ← Matrix.SpecialLinearGroup.dilation_add]
              congr 2; ring
      have hg_pt : σ⁻¹ • (g • z) = geodesicLine 1 (translationLength hg) := by
        rw [← hσz, ← mul_smul, ← mul_smul, hg_conj, geodesicLine_one_eq_dilation_smul_I,
          UpperHalfPlane.pslMk_smul]
      rw [← orientedAngle_smul σ⁻¹ (h_smul_ne hg).symm (h_smul_ne h₂).symm,
        show σ⁻¹ • z = UpperHalfPlane.I by rw [← hσz, inv_smul_smul], hg_pt, hg₂_pt,
        orientedAngle_I_geodesicLine_one_rotation (translationLength_pos hg)
          (translationLength_pos h₂) φ, two_nsmul, ← Real.Angle.coe_add]
      congr 1; ring
    · have hg_conj : σ⁻¹ * g * σ =
          pslS * ((Matrix.SpecialLinearGroup.dilation (translationLength hg) : SL(2, ℝ)) :
            PSL(2, ℝ)) * pslS⁻¹ := by
        have hc := eq_conj_dilation_translationLength hg
        rw [hs] at hc
        have hd_comm : ((Matrix.SpecialLinearGroup.dilation s : SL(2, ℝ)) : PSL(2, ℝ)) *
            ((Matrix.SpecialLinearGroup.dilation (translationLength hg) : SL(2, ℝ)) : PSL(2, ℝ)) *
            ((Matrix.SpecialLinearGroup.dilation s : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ =
            ((Matrix.SpecialLinearGroup.dilation (translationLength hg) : SL(2, ℝ)) : PSL(2, ℝ)) :=
          by
            rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
              Matrix.SpecialLinearGroup.dilation_inv, ← Matrix.SpecialLinearGroup.dilation_add,
              ← Matrix.SpecialLinearGroup.dilation_add]
            congr 2; ring
        calc σ⁻¹ * g * σ = σ⁻¹ * ((σ * pslS * ↑(Matrix.SpecialLinearGroup.dilation s)) *
              ↑(Matrix.SpecialLinearGroup.dilation (translationLength hg)) *
              (σ * pslS * ↑(Matrix.SpecialLinearGroup.dilation s))⁻¹) * σ := by rw [← hc]
          _ = pslS * (↑(Matrix.SpecialLinearGroup.dilation s) *
              ↑(Matrix.SpecialLinearGroup.dilation (translationLength hg)) *
              (↑(Matrix.SpecialLinearGroup.dilation s))⁻¹) * pslS⁻¹ := by group
          _ = _ := by rw [hd_comm]
      have hpslS : pslS = (↑(Matrix.SpecialLinearGroup.rotation (Real.pi / 2)) : PSL(2, ℝ)) :=
        Matrix.SpecialLinearGroup.pslMk_rotation_pi_div_two.symm
      have hg_pt : σ⁻¹ • (g • z) =
          geodesicLine (↑(Matrix.SpecialLinearGroup.rotation (Real.pi / 2)))
            (translationLength hg) := by
        rw [← hσz, ← mul_smul, ← mul_smul, hg_conj, hpslS, mul_smul, mul_smul,
          show ((↑(Matrix.SpecialLinearGroup.rotation (Real.pi / 2)) : PSL(2, ℝ))⁻¹) •
            UpperHalfPlane.I = UpperHalfPlane.I by
            rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.rotation_inv,
              UpperHalfPlane.pslMk_smul, rotation_smul_I],
          UpperHalfPlane.pslMk_smul (Matrix.SpecialLinearGroup.dilation _),
          ← geodesicLine_one_eq_dilation_smul_I, smul_geodesicLine, mul_one]
      have hrot_smul : ∀ (ψ : ℝ) (r : ℝ),
          geodesicLine (↑(Matrix.SpecialLinearGroup.rotation ψ)) r =
            (↑(Matrix.SpecialLinearGroup.rotation (Real.pi / 2)) : PSL(2, ℝ)) •
              geodesicLine (↑(Matrix.SpecialLinearGroup.rotation (ψ - Real.pi / 2))) r := by
        intro ψ r
        rw [smul_geodesicLine, ← QuotientGroup.mk_mul, ← Matrix.SpecialLinearGroup.rotation_add]
        congr 3; ring
      have hne_I1 : UpperHalfPlane.I ≠ geodesicLine 1 (translationLength hg) := fun heq ↦ by
        have hI1 : geodesicLine 1 0 = UpperHalfPlane.I := by rw [geodesicLine_zero, one_smul]
        exact (translationLength_pos hg).ne (geodesicLine_injective 1 (hI1.trans heq))
      have hne_I2 : UpperHalfPlane.I ≠
          geodesicLine (↑(Matrix.SpecialLinearGroup.rotation (φ - Real.pi / 2)))
            (translationLength h₂) := fun heq ↦ by
        have hI2 :
            geodesicLine (↑(Matrix.SpecialLinearGroup.rotation (φ - Real.pi / 2))) 0 =
              UpperHalfPlane.I := by
          rw [geodesicLine_zero, UpperHalfPlane.pslMk_smul, rotation_smul_I]
        exact (translationLength_pos h₂).ne (geodesicLine_injective _ (hI2.trans heq))
      rw [← orientedAngle_smul σ⁻¹ (h_smul_ne hg).symm (h_smul_ne h₂).symm,
        show σ⁻¹ • z = UpperHalfPlane.I by rw [← hσz, inv_smul_smul], hg_pt, hg₂_pt,
        hrot_smul (Real.pi / 2), hrot_smul φ, sub_self,
        show Matrix.SpecialLinearGroup.rotation 0 = 1 from Matrix.SpecialLinearGroup.rotation_zero,
        QuotientGroup.mk_one,
        show UpperHalfPlane.I = (↑(Matrix.SpecialLinearGroup.rotation (Real.pi / 2)) : PSL(2, ℝ)) •
          UpperHalfPlane.I by rw [UpperHalfPlane.pslMk_smul, rotation_smul_I],
        orientedAngle_smul _ hne_I1 hne_I2,
        orientedAngle_I_geodesicLine_one_rotation (translationLength_pos hg)
          (translationLength_pos h₂) (φ - Real.pi / 2),
        two_nsmul, ← Real.Angle.coe_add,
        show 2 * (φ - Real.pi / 2) + 2 * (φ - Real.pi / 2) = 4 * φ - 2 * Real.pi by ring,
        Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]
  have hr₁ : Set.range (geodesicLine (hyperbolicAxis h₁)) = Set.range (geodesicLine σ) := by
    dsimp [σ]; rw [range_geodesicLine_mul_dilation]
  rw [geodesicAxisAngle_eq_orientedAngle h₁' h₂ hne' hz₁' hz₂,
    geodesicAxisAngle_eq_orientedAngle h₁ h₂ hne hz₁ hz₂,
    hangle_eval h₁' (hrange.trans hr₁), hangle_eval h₁ hr₁]

/-- Two pairs of hyperbolic elements `(g₁, g₂)` and `(g₁', g₂')` with the same unoriented axis pairs
have identical `modPiAngle (geodesicAxisIntersectionAngle · ·)`. -/
theorem modPiAngle_geodesicAxisIntersectionAngle_eq_of_range_eq {g₁ g₂ g₁' g₂' : PSL(2, ℝ)}
    (h₁ : IsHyperbolic g₁) (h₂ : IsHyperbolic g₂)
    (h₁' : IsHyperbolic g₁') (h₂' : IsHyperbolic g₂')
    (hr₁ : Set.range (geodesicLine (hyperbolicAxis h₁')) =
      Set.range (geodesicLine (hyperbolicAxis h₁)))
    (hr₂ : Set.range (geodesicLine (hyperbolicAxis h₂')) =
      Set.range (geodesicLine (hyperbolicAxis h₂))) :
    modPiAngle (geodesicAxisIntersectionAngle g₁' g₂') =
      modPiAngle (geodesicAxisIntersectionAngle g₁ g₂) := by
  by_cases hinter : AxesIntersect g₁ g₂
  · obtain ⟨hne, z, hz₁, hz₂⟩ := (Fuchsian.axesIntersect_iff h₁ h₂).mp hinter
    have hinter_mid : AxesIntersect g₁' g₂ :=
      (Fuchsian.axesIntersect_iff h₁' h₂).mpr ⟨hr₁.trans_ne hne, z, hr₁.symm ▸ hz₁, hz₂⟩
    have hinter' : AxesIntersect g₁' g₂' :=
      (Fuchsian.axesIntersect_iff h₁' h₂').mpr
        ⟨fun heq ↦ hne (hr₁.symm.trans (heq.trans hr₂)), z, hr₁.symm ▸ hz₁, hr₂.symm ▸ hz₂⟩
    have hdouble1 := two_nsmul_geodesicAxisAngle_eq_of_range_eq_left h₁ h₁' h₂ hinter hr₁
    have hdouble2 := two_nsmul_geodesicAxisAngle_eq_of_range_eq_left h₂ h₂' h₁' hinter_mid.symm hr₂
    have hdouble : 2 • geodesicAxisAngle g₁' g₂' = 2 • geodesicAxisAngle g₁ g₂ := by
      have hs1 : geodesicAxisAngle g₁' g₂' = -geodesicAxisAngle g₂' g₁' :=
        geodesicAxisAngle_swap g₂' g₁'
      have hs2 : geodesicAxisAngle g₁' g₂ = -geodesicAxisAngle g₂ g₁' :=
        geodesicAxisAngle_swap g₂ g₁'
      rw [hs1, smul_neg, hdouble2, ← smul_neg, ← hs2, hdouble1]
    have hne_pi : ∀ {a b : PSL(2, ℝ)}, AxesIntersect a b →
        geodesicAxisIntersectionAngle a b ≠ Real.pi := fun hab hp ↦
      geodesicAxisAngle_ne_pi_of_axesIntersect hab
        (by rw [← coe_geodesicAxisIntersectionAngle, hp])
    refine modPiAngle_eq_of_coe_two_mul_eq
      (geodesicAxisIntersectionAngle_mem_Ioo hinter') (hne_pi hinter')
      (geodesicAxisIntersectionAngle_mem_Ioo hinter) (hne_pi hinter) ?_
    rw [two_mul, Real.Angle.coe_add, ← two_nsmul,
      two_mul, Real.Angle.coe_add, ← two_nsmul,
      coe_geodesicAxisIntersectionAngle, coe_geodesicAxisIntersectionAngle, hdouble]
  · have hinter' : ¬ AxesIntersect g₁' g₂' := fun h' ↦ by
      obtain ⟨hne', z, hz₁', hz₂'⟩ := (Fuchsian.axesIntersect_iff h₁' h₂').mp h'
      exact hinter ((Fuchsian.axesIntersect_iff h₁ h₂).mpr
        ⟨fun heq ↦ hne' (hr₁.trans (heq.trans hr₂.symm)), z, hr₁ ▸ hz₁', hr₂ ▸ hz₂'⟩)
    rw [geodesicAxisIntersectionAngle_eq_zero_of_not hinter',
      geodesicAxisIntersectionAngle_eq_zero_of_not hinter]

/-- Predicate that `(L₁, L₂)` is a pair of distinct transversely intersecting hyperbolic axes in
`ℍ`. -/
def IsIntersectingGeodesicLines (L₁ L₂ : Set ℍ) : Prop :=
  ∃ (g₁ g₂ : PSL(2, ℝ)) (h₁ : IsHyperbolic g₁) (h₂ : IsHyperbolic g₂),
    L₁ = Set.range (geodesicLine (hyperbolicAxis h₁)) ∧
    L₂ = Set.range (geodesicLine (hyperbolicAxis h₂)) ∧
    AxesIntersect g₁ g₂

/-- **Definition** (Section 1.2): Counter-clockwise intersection angle `ccwLineAngle L₁ L₂ ∈ (0, π)`
from an unoriented hyperbolic geodesic `L₁` to a distinct transversely intersecting unoriented
hyperbolic geodesic `L₂` at their unique intersection point in `ℍ` (and `0` otherwise). -/
def ccwLineAngle (L₁ L₂ : Set ℍ) : ℝ := by
  classical
  exact if h : IsIntersectingGeodesicLines L₁ L₂ then
    modPiAngle (geodesicAxisIntersectionAngle h.choose h.choose_spec.choose)
  else 0

/-- **Orientation-independent evaluation of `ccwLineAngle`**: for any hyperbolic elements
`g₁, g₂ : PSL(2, ℝ)`, `ccwLineAngle` on their unoriented axes equals
`modPiAngle (geodesicAxisIntersectionAngle g₁ g₂)`. -/
theorem ccwLineAngle_eq_modPiAngle {g₁ g₂ : PSL(2, ℝ)}
    (h₁ : IsHyperbolic g₁) (h₂ : IsHyperbolic g₂) :
    ccwLineAngle (Set.range (geodesicLine (hyperbolicAxis h₁)))
      (Set.range (geodesicLine (hyperbolicAxis h₂))) =
      modPiAngle (geodesicAxisIntersectionAngle g₁ g₂) := by
  classical
  by_cases hinter : AxesIntersect g₁ g₂
  · have hex : IsIntersectingGeodesicLines
        (Set.range (geodesicLine (hyperbolicAxis h₁)))
        (Set.range (geodesicLine (hyperbolicAxis h₂))) :=
      ⟨g₁, g₂, h₁, h₂, rfl, rfl, hinter⟩
    rw [ccwLineAngle, dite_eq_left hex]
    obtain ⟨h₁', h₂', hr₁, hr₂, _⟩ := hex.choose_spec.choose_spec
    exact modPiAngle_geodesicAxisIntersectionAngle_eq_of_range_eq
      h₁ h₂ h₁' h₂' hr₁.symm hr₂.symm
  · have hnot : ¬ IsIntersectingGeodesicLines
        (Set.range (geodesicLine (hyperbolicAxis h₁)))
        (Set.range (geodesicLine (hyperbolicAxis h₂))) := by
      rintro ⟨g₁', g₂', h₁', h₂', hr₁, hr₂, hinter'⟩
      obtain ⟨hne', z, hz₁', hz₂'⟩ := (Fuchsian.axesIntersect_iff h₁' h₂').mp hinter'
      exact hinter ((Fuchsian.axesIntersect_iff h₁ h₂).mpr
        ⟨fun heq ↦ hne' (hr₁.symm.trans (heq.trans hr₂)), z, hr₁.symm ▸ hz₁', hr₂.symm ▸ hz₂'⟩)
    rw [ccwLineAngle, dite_eq_right hnot, geodesicAxisIntersectionAngle_eq_zero_of_not hinter,
      modPiAngle_zero]

/-- When `L₁, L₂` are distinct transversely intersecting hyperbolic geodesics,
`ccwLineAngle L₁ L₂ ∈ (0, π)`. -/
theorem ccwLineAngle_mem_Ioo {L₁ L₂ : Set ℍ} (h : IsIntersectingGeodesicLines L₁ L₂) :
    ccwLineAngle L₁ L₂ ∈ Set.Ioo 0 Real.pi := by
  obtain ⟨g₁, g₂, h₁, h₂, rfl, rfl, hinter⟩ := h
  rw [ccwLineAngle_eq_modPiAngle h₁ h₂]
  refine modPiAngle_mem_Ioo (geodesicAxisIntersectionAngle_mem_Ioo hinter) fun hp ↦ ?_
  exact geodesicAxisAngle_ne_pi_of_axesIntersect hinter
    (by rw [← coe_geodesicAxisIntersectionAngle, hp])

/-- Reversing the order of two intersecting geodesics replaces `θ` by `π - θ`. -/
theorem ccwLineAngle_swap {L₁ L₂ : Set ℍ} (h : IsIntersectingGeodesicLines L₁ L₂) :
    ccwLineAngle L₂ L₁ = Real.pi - ccwLineAngle L₁ L₂ := by
  obtain ⟨g₁, g₂, h₁, h₂, rfl, rfl, hinter⟩ := h
  rw [ccwLineAngle_eq_modPiAngle h₂ h₁, ccwLineAngle_eq_modPiAngle h₁ h₂,
    geodesicAxisIntersectionAngle_swap hinter]
  have hmem := geodesicAxisIntersectionAngle_mem_Ioo hinter
  have hne : geodesicAxisIntersectionAngle g₁ g₂ ≠ Real.pi := fun hp ↦
    geodesicAxisAngle_ne_pi_of_axesIntersect hinter
      (by rw [← coe_geodesicAxisIntersectionAngle, hp])
  rw [modPiAngle_def, modPiAngle_def]
  by_cases hlt : geodesicAxisIntersectionAngle g₁ g₂ < Real.pi
  · have hnot : ¬ 2 * Real.pi - geodesicAxisIntersectionAngle g₁ g₂ < Real.pi := by linarith
    rw [ite_eq_left hlt, ite_eq_right hnot]; ring
  · have hgt : Real.pi < geodesicAxisIntersectionAngle g₁ g₂ :=
      lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    have hlt2 : 2 * Real.pi - geodesicAxisIntersectionAngle g₁ g₂ < Real.pi := by linarith
    rw [ite_eq_right hlt, ite_eq_left hlt2]; ring

/-- **Conformal `PSL(2, ℝ)` invariance of `ccwLineAngle`**: acting diagonally on `(L₁, L₂)` by any
`g ∈ PSL(2, ℝ)` preserves `ccwLineAngle`. -/
@[simp]
theorem ccwLineAngle_smul (g : PSL(2, ℝ)) (L₁ L₂ : Set ℍ) :
    ccwLineAngle (g • L₁) (g • L₂) = ccwLineAngle L₁ L₂ := by
  classical
  by_cases h : IsIntersectingGeodesicLines L₁ L₂
  · obtain ⟨g₁, g₂, h₁, h₂, rfl, rfl, hinter⟩ := h
    rw [← range_geodesicLine_hyperbolicAxis_conj g h₁,
      ← range_geodesicLine_hyperbolicAxis_conj g h₂,
      ccwLineAngle_eq_modPiAngle (isHyperbolic_conj g h₁) (isHyperbolic_conj g h₂),
      ccwLineAngle_eq_modPiAngle h₁ h₂, geodesicAxisIntersectionAngle_conj]
  · have h' : ¬ IsIntersectingGeodesicLines (g • L₁) (g • L₂) := by
      rintro ⟨g₁', g₂', h₁', h₂', hr₁, hr₂, hinter'⟩
      apply h
      refine ⟨g⁻¹ * g₁' * g⁻¹⁻¹, g⁻¹ * g₂' * g⁻¹⁻¹, isHyperbolic_conj g⁻¹ h₁',
        isHyperbolic_conj g⁻¹ h₂', ?_, ?_, ?_⟩
      · rw [range_geodesicLine_hyperbolicAxis_conj g⁻¹ h₁', ← hr₁, inv_smul_smul]
      · rw [range_geodesicLine_hyperbolicAxis_conj g⁻¹ h₂', ← hr₂, inv_smul_smul]
      · exact (Fuchsian.axesIntersect_conj g⁻¹ g₁' g₂').mpr hinter'
    rw [ccwLineAngle, dite_eq_right h', ccwLineAngle, dite_eq_right h]

/-- Two distinct axes in `axisSet Γ` with nonempty intersection satisfy
`IsIntersectingGeodesicLines`. -/
theorem isIntersectingGeodesicLines_of_mem_axisSet {Γ : Subgroup PSL(2, ℝ)} {L₁ L₂ : Set ℍ}
    (hL₁ : L₁ ∈ axisSet Γ) (hL₂ : L₂ ∈ axisSet Γ) (hne : L₁ ≠ L₂)
    (hinter : (L₁ ∩ L₂).Nonempty) :
    IsIntersectingGeodesicLines L₁ L₂ := by
  obtain ⟨g₁, h₁, _, rfl⟩ := mem_axisSet_iff.mp hL₁
  obtain ⟨g₂, h₂, _, rfl⟩ := mem_axisSet_iff.mp hL₂
  obtain ⟨z, hz₁, hz₂⟩ := hinter
  exact ⟨g₁, g₂, h₁, h₂, rfl, rfl, (Fuchsian.axesIntersect_iff h₁ h₂).mpr ⟨hne, z, hz₁, hz₂⟩⟩

/-! ### 3. Angle Spectrum and Multiplicity of a Fuchsian Group (Section 1.2) -/

/-- **Definition** (Section 1.2): Ordered pairs `(L₁, L₂)` of distinct transversely intersecting
axes in `axisSet Γ`. -/
def IntersectingAxisPair (Γ : Subgroup PSL(2, ℝ)) : Type :=
  { p : Set ℍ × Set ℍ //
    p.1 ∈ axisSet Γ ∧ p.2 ∈ axisSet Γ ∧ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).Nonempty }

namespace IntersectingAxisPair

/-- Construct an `IntersectingAxisPair Γ` from two distinct transversely intersecting axes. -/
def mk {Γ : Subgroup PSL(2, ℝ)} (L₁ L₂ : Set ℍ) (h₁ : L₁ ∈ axisSet Γ) (h₂ : L₂ ∈ axisSet Γ)
    (hne : L₁ ≠ L₂) (hinter : (L₁ ∩ L₂).Nonempty) : IntersectingAxisPair Γ :=
  ⟨(L₁, L₂), h₁, h₂, hne, hinter⟩

/-- First geodesic axis of an intersecting axis pair. -/
def fst {Γ : Subgroup PSL(2, ℝ)} (p : IntersectingAxisPair Γ) : Set ℍ :=
  (Subtype.val p).1

/-- Second geodesic axis of an intersecting axis pair. -/
def snd {Γ : Subgroup PSL(2, ℝ)} (p : IntersectingAxisPair Γ) : Set ℍ :=
  (Subtype.val p).2

/-- The first axis belongs to `axisSet Γ`. -/
theorem fst_mem {Γ : Subgroup PSL(2, ℝ)} (p : IntersectingAxisPair Γ) :
    p.fst ∈ axisSet Γ :=
  (Subtype.property p).1

/-- The second axis belongs to `axisSet Γ`. -/
theorem snd_mem {Γ : Subgroup PSL(2, ℝ)} (p : IntersectingAxisPair Γ) :
    p.snd ∈ axisSet Γ :=
  (Subtype.property p).2.1

/-- The two axes are distinct. -/
theorem ne {Γ : Subgroup PSL(2, ℝ)} (p : IntersectingAxisPair Γ) :
    p.fst ≠ p.snd :=
  (Subtype.property p).2.2.1

/-- The two axes have nonempty intersection in `ℍ`. -/
theorem inter_nonempty {Γ : Subgroup PSL(2, ℝ)} (p : IntersectingAxisPair Γ) :
    (p.fst ∩ p.snd).Nonempty :=
  (Subtype.property p).2.2.2

@[simp]
theorem fst_mk {Γ : Subgroup PSL(2, ℝ)} (L₁ L₂ : Set ℍ) (h₁ : L₁ ∈ axisSet Γ)
    (h₂ : L₂ ∈ axisSet Γ) (hne : L₁ ≠ L₂) (hinter : (L₁ ∩ L₂).Nonempty) :
    (mk L₁ L₂ h₁ h₂ hne hinter).fst = L₁ := by rfl

@[simp]
theorem snd_mk {Γ : Subgroup PSL(2, ℝ)} (L₁ L₂ : Set ℍ) (h₁ : L₁ ∈ axisSet Γ)
    (h₂ : L₂ ∈ axisSet Γ) (hne : L₁ ≠ L₂) (hinter : (L₁ ∩ L₂).Nonempty) :
    (mk L₁ L₂ h₁ h₂ hne hinter).snd = L₂ := by rfl

@[ext]
theorem ext {Γ : Subgroup PSL(2, ℝ)} {p q : IntersectingAxisPair Γ}
    (h₁ : p.fst = q.fst) (h₂ : p.snd = q.snd) : p = q := by
  exact Subtype.ext (Prod.ext h₁ h₂)

end IntersectingAxisPair

/-- Diagonal `Γ`-action on `IntersectingAxisPair Γ`. -/
instance instMulActionIntersectingAxisPair (Γ : Subgroup PSL(2, ℝ)) :
    MulAction Γ (IntersectingAxisPair Γ) where
  smul γ p := IntersectingAxisPair.mk ((γ : PSL(2, ℝ)) • p.fst) ((γ : PSL(2, ℝ)) • p.snd)
    (smul_mem_axisSet γ.2 p.fst_mem) (smul_mem_axisSet γ.2 p.snd_mem)
    (fun heq ↦ p.ne (by simpa [inv_smul_smul] using congrArg ((γ : PSL(2, ℝ))⁻¹ • ·) heq))
    (let ⟨z, hz₁, hz₂⟩ := p.inter_nonempty
     ⟨(γ : PSL(2, ℝ)) • z, Set.mem_inter (Set.smul_mem_smul_set hz₁) (Set.smul_mem_smul_set hz₂)⟩)
  one_smul p := by
    refine IntersectingAxisPair.ext ?_ ?_
    · change (1 : PSL(2, ℝ)) • p.fst = p.fst; exact one_smul _ _
    · change (1 : PSL(2, ℝ)) • p.snd = p.snd; exact one_smul _ _
  mul_smul γ₁ γ₂ p := by
    refine IntersectingAxisPair.ext ?_ ?_
    · change ((γ₁ * γ₂ : Γ) : PSL(2, ℝ)) • p.fst = (γ₁ : PSL(2, ℝ)) • ((γ₂ : PSL(2, ℝ)) • p.fst)
      exact mul_smul (γ₁ : PSL(2, ℝ)) (γ₂ : PSL(2, ℝ)) p.fst
    · change ((γ₁ * γ₂ : Γ) : PSL(2, ℝ)) • p.snd = (γ₁ : PSL(2, ℝ)) • ((γ₂ : PSL(2, ℝ)) • p.snd)
      exact mul_smul (γ₁ : PSL(2, ℝ)) (γ₂ : PSL(2, ℝ)) p.snd

@[simp]
theorem smul_intersectingAxisPair_fst {Γ : Subgroup PSL(2, ℝ)} (γ : Γ)
    (p : IntersectingAxisPair Γ) : (γ • p).fst = (γ : PSL(2, ℝ)) • p.fst := by rfl

@[simp]
theorem smul_intersectingAxisPair_snd {Γ : Subgroup PSL(2, ℝ)} (γ : Γ)
    (p : IntersectingAxisPair Γ) : (γ • p).snd = (γ : PSL(2, ℝ)) • p.snd := by rfl

/-- **Definition** (Section 1.2): The quotient `AxisIntersectionQuot Γ` of ordered intersecting axis
pairs of `Γ` modulo the diagonal action of `Γ` (representing closed-geodesic intersections on
`ℍ / Γ`). -/
abbrev AxisIntersectionQuot (Γ : Subgroup PSL(2, ℝ)) : Type :=
  MulAction.orbitRel.Quotient Γ (IntersectingAxisPair Γ)

/-- Counter-clockwise intersection angle descended to `AxisIntersectionQuot Γ`. -/
def quotAngle {Γ : Subgroup PSL(2, ℝ)} (q : AxisIntersectionQuot Γ) : ℝ :=
  Quotient.liftOn' q (fun p : IntersectingAxisPair Γ ↦ ccwLineAngle p.fst p.snd)
    (by
      rintro p₁ p₂ ⟨γ, rfl⟩
      change ccwLineAngle (γ • p₂).fst (γ • p₂).snd = ccwLineAngle p₂.fst p₂.snd
      rw [smul_intersectingAxisPair_fst, smul_intersectingAxisPair_snd]
      exact ccwLineAngle_smul (γ : PSL(2, ℝ)) p₂.fst p₂.snd)

@[simp]
theorem quotAngle_mk {Γ : Subgroup PSL(2, ℝ)} (p : IntersectingAxisPair Γ) :
    quotAngle (Quotient.mk'' p : AxisIntersectionQuot Γ) = ccwLineAngle p.fst p.snd := by rfl

/-- Every value of `quotAngle` lies strictly in `(0, π)`. -/
theorem quotAngle_mem_Ioo {Γ : Subgroup PSL(2, ℝ)} (q : AxisIntersectionQuot Γ) :
    quotAngle q ∈ Set.Ioo 0 Real.pi := by
  induction q using Quotient.inductionOn' with | _ p =>
    exact ccwLineAngle_mem_Ioo
      (isIntersectingGeodesicLines_of_mem_axisSet p.fst_mem p.snd_mem p.ne p.inter_nonempty)

/-- **Definition** (Section 1.2): The *angle spectrum* (underlying set of intersection angles in
`(0, π)`) of a Fuchsian group `Γ ≤ PSL(2, ℝ)`. -/
def angleSpectrumSet (Γ : Subgroup PSL(2, ℝ)) : Set ℝ :=
  Set.range (quotAngle (Γ := Γ))

/-- Definitional unfolding of `angleSpectrumSet`. -/
theorem angleSpectrumSet_def (Γ : Subgroup PSL(2, ℝ)) :
    angleSpectrumSet Γ = Set.range (quotAngle (Γ := Γ)) := by rfl

/-- Membership characterization of `angleSpectrumSet Γ` directly in terms of `axisSet Γ`. -/
theorem mem_angleSpectrumSet_iff {Γ : Subgroup PSL(2, ℝ)} {θ : ℝ} :
    θ ∈ angleSpectrumSet Γ ↔
      ∃ L₁ ∈ axisSet Γ, ∃ L₂ ∈ axisSet Γ,
        L₁ ≠ L₂ ∧ (L₁ ∩ L₂).Nonempty ∧ ccwLineAngle L₁ L₂ = θ := by
  rw [angleSpectrumSet_def, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨q, rfl⟩
    induction q using Quotient.inductionOn' with | _ p =>
      exact ⟨p.fst, p.fst_mem, p.snd, p.snd_mem, p.ne, p.inter_nonempty, rfl⟩
  · rintro ⟨L₁, hL₁, L₂, hL₂, hne, hinter, rfl⟩
    exact ⟨Quotient.mk'' (IntersectingAxisPair.mk L₁ L₂ hL₁ hL₂ hne hinter), rfl⟩

/-- `angleSpectrumSet Γ ⊆ (0, π)`. -/
theorem angleSpectrumSet_subset_Ioo (Γ : Subgroup PSL(2, ℝ)) :
    angleSpectrumSet Γ ⊆ Set.Ioo 0 Real.pi := by
  rw [angleSpectrumSet_def]
  rintro _ ⟨q, rfl⟩
  exact quotAngle_mem_Ioo q

/-- **Definition** (Section 1.2): The *multiplicity* `angleMultiplicity Γ θ : ℕ∞` of an angle `θ` in
the angle spectrum of `Γ`, counting distinct `Γ`-orbits of ordered intersecting axis pairs meeting
at counter-clockwise angle `θ`. -/
def angleMultiplicity (Γ : Subgroup PSL(2, ℝ)) (θ : ℝ) : ℕ∞ :=
  { q : AxisIntersectionQuot Γ | quotAngle q = θ }.encard

/-- Definitional unfolding of `angleMultiplicity`. -/
theorem angleMultiplicity_def (Γ : Subgroup PSL(2, ℝ)) (θ : ℝ) :
    angleMultiplicity Γ θ = { q : AxisIntersectionQuot Γ | quotAngle q = θ }.encard := by rfl

/-- `0 < angleMultiplicity Γ θ` if and only if `θ ∈ angleSpectrumSet Γ`. -/
theorem pos_angleMultiplicity_iff_mem_angleSpectrumSet {Γ : Subgroup PSL(2, ℝ)} {θ : ℝ} :
    0 < angleMultiplicity Γ θ ↔ θ ∈ angleSpectrumSet Γ := by
  rw [angleMultiplicity_def, Set.encard_pos, angleSpectrumSet_def]
  simp only [Set.Nonempty, Set.mem_ofPred_eq, Set.mem_range]

/-- Bijection of `AxisIntersectionQuot` induced by `PSL(2, ℝ)` conjugation. -/
def axisIntersectionQuotConjEquiv (g : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ)) :
    AxisIntersectionQuot Γ ≃ AxisIntersectionQuot (ConjAct.toConjAct g • Γ) where
  toFun := Quotient.map'
    (fun p ↦ IntersectingAxisPair.mk (g • p.fst) (g • p.snd)
      (by rw [axisSet_conj]; exact ⟨p.fst, p.fst_mem, rfl⟩)
      (by rw [axisSet_conj]; exact ⟨p.snd, p.snd_mem, rfl⟩)
      (fun heq ↦ p.ne (by simpa [inv_smul_smul] using congrArg (g⁻¹ • ·) heq))
      (let ⟨z, hz₁, hz₂⟩ := p.inter_nonempty
       ⟨g • z, Set.smul_mem_smul_set hz₁, Set.smul_mem_smul_set hz₂⟩))
    (by
      rintro p₁ p₂ ⟨γ, rfl⟩
      refine ⟨⟨g * γ.1 * g⁻¹, mem_conjAct_smul_iff_defs.mpr (by simp [mul_assoc])⟩, ?_⟩
      exact IntersectingAxisPair.ext (by simp [mul_smul]) (by simp [mul_smul]))
  invFun := Quotient.map'
    (fun p ↦ IntersectingAxisPair.mk (g⁻¹ • p.fst) (g⁻¹ • p.snd)
      (mem_axisSet_conj.mp p.fst_mem) (mem_axisSet_conj.mp p.snd_mem)
      (fun heq ↦ p.ne (by simpa [smul_inv_smul] using congrArg (g • ·) heq))
      (let ⟨z, hz₁, hz₂⟩ := p.inter_nonempty
       ⟨g⁻¹ • z, Set.smul_mem_smul_set hz₁, Set.smul_mem_smul_set hz₂⟩))
    (by
      rintro p₁ p₂ ⟨γ, rfl⟩
      refine ⟨⟨g⁻¹ * γ.1 * g, mem_conjAct_smul_iff_defs.mp γ.2⟩, ?_⟩
      exact IntersectingAxisPair.ext (by simp [mul_smul]) (by simp [mul_smul]))
  left_inv q := by
    induction q using Quotient.inductionOn' with | _ p =>
      exact congrArg Quotient.mk''
        (IntersectingAxisPair.ext (inv_smul_smul g _) (inv_smul_smul g _))
  right_inv q := by
    induction q using Quotient.inductionOn' with | _ p =>
      exact congrArg Quotient.mk''
        (IntersectingAxisPair.ext (smul_inv_smul g _) (smul_inv_smul g _))

@[simp]
theorem quotAngle_axisIntersectionQuotConjEquiv (g : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ))
    (q : AxisIntersectionQuot Γ) :
    quotAngle (axisIntersectionQuotConjEquiv g Γ q) = quotAngle q := by
  induction q using Quotient.inductionOn' with | _ p =>
    exact ccwLineAngle_smul g p.fst p.snd

/-- Conjugation invariance of `angleSpectrumSet`. -/
@[simp]
theorem angleSpectrumSet_conj (g : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ)) :
    angleSpectrumSet (ConjAct.toConjAct g • Γ) = angleSpectrumSet Γ := by
  ext θ
  rw [angleSpectrumSet_def, angleSpectrumSet_def,
    ← (axisIntersectionQuotConjEquiv g Γ).surjective.range_comp]
  simp only [Function.comp_def, quotAngle_axisIntersectionQuotConjEquiv]

/-- Conjugation invariance of `angleMultiplicity`. -/
@[simp]
theorem angleMultiplicity_conj (g : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ)) (θ : ℝ) :
    angleMultiplicity (ConjAct.toConjAct g • Γ) θ = angleMultiplicity Γ θ := by
  rw [angleMultiplicity_def, angleMultiplicity_def]
  have himg : (axisIntersectionQuotConjEquiv g Γ) ''
      { q : AxisIntersectionQuot Γ | quotAngle q = θ } =
      { q : AxisIntersectionQuot (ConjAct.toConjAct g • Γ) | quotAngle q = θ } := by
    ext q; constructor
    · rintro ⟨q₀, hq₀, rfl⟩
      simpa using hq₀
    · intro hq
      refine ⟨(axisIntersectionQuotConjEquiv g Γ).symm q, ?_,
        (axisIntersectionQuotConjEquiv g Γ).apply_symm_apply q⟩
      change quotAngle ((axisIntersectionQuotConjEquiv g Γ).symm q) = θ
      rw [← quotAngle_axisIntersectionQuotConjEquiv g Γ,
        (axisIntersectionQuotConjEquiv g Γ).apply_symm_apply]
      exact hq
  rw [← himg, (axisIntersectionQuotConjEquiv g Γ).injective.encard_image]

/-! ### 4. Simple Length Spectrum (Section 3) -/

/-- **Definition** (Section 3): The *simple length spectrum* of a Fuchsian group `Γ ≤ PSL(2, ℝ)`,
consisting of translation lengths of hyperbolic elements `g ∈ Γ` whose axis `IsSimpleAxis Γ hg` has
no transverse `Γ`-translate self-intersections. -/
def simpleLengthSpectrum (Γ : Subgroup PSL(2, ℝ)) : Set ℝ :=
  { ℓ : ℝ | ∃ (g : PSL(2, ℝ)) (hg : IsHyperbolic g),
    g ∈ Γ ∧ IsSimpleAxis Γ hg ∧ translationLength hg = ℓ }

/-- Definitional unfolding of `simpleLengthSpectrum`. -/
theorem simpleLengthSpectrum_def (Γ : Subgroup PSL(2, ℝ)) :
    simpleLengthSpectrum Γ =
      { ℓ : ℝ | ∃ (g : PSL(2, ℝ)) (hg : IsHyperbolic g),
        g ∈ Γ ∧ IsSimpleAxis Γ hg ∧ translationLength hg = ℓ } := by rfl

/-- Every element of `simpleLengthSpectrum Γ` belongs to `Fuchsian.lengthSpectrum Γ`. -/
theorem simpleLengthSpectrum_subset_lengthSpectrum (Γ : Subgroup PSL(2, ℝ)) :
    simpleLengthSpectrum Γ ⊆ Fuchsian.lengthSpectrum Γ := by
  rw [simpleLengthSpectrum_def]
  rintro _ ⟨g, hg, hgΓ, _, rfl⟩
  rw [Fuchsian.mem_lengthSpectrum_iff]
  exact ⟨g, hgΓ, (isHyperbolic_iff_pslIsHyperbolic g).mp hg,
    Fuchsian.pslTranslationLength_eq_translationLength hg⟩

end Papers.arxiv_1709_08958
