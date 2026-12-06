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

public import PaperLib.Analysis.Complex.Fuchsian.MessRigidity
public import PaperLib.NumberTheory.Automorphic.ArithmeticHyperbolic.FuchsianCommensurator
public import Papers.arxiv_1709_08958.Defs

import PaperLib.Analysis.Complex.Fuchsian.NonElementary
import PaperLib.Topology.SurfaceMappingClass.BoundaryHalfPlanes
import PaperLib.Topology.SurfaceMappingClass.FenchelNielsenTwist
import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxes
import PaperLib.Topology.SurfaceMappingClass.TeichmullerSpace
import Mathlib.Data.ZMod.Basic
import TauCeti.Analysis.Complex.Fuchsian.Covolume
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Basic

/-!
# Sections 1.1–1.2 & Section 2: Isoaxiality, Angle Multiplicity, Mess Rigidity, Arithmetic Groups

This module formalizes Sections 1.1, 1.2 (through Lemma 1.2.1), and Section 2 (Sections 2.1 and
2.2) of Greg McShane, *Geodesic intersections and isoxial Fuchsian groups* (`arXiv:1709.08958v1`):

1. **Section 1.1 & 1.2 basic properties** (standard Lean axioms):
   * Conjugation equivariance of `axisSet` (`axisSet_conj_eq`, Equation `(1)`).
   * Commensurable Fuchsian groups are isoaxial (`isIsoaxial_of_commensurable_groups`), while an
     explicit index-`2` commensurable pair has distinct length spectra
     (`exists_commensurable_index_two_ne_lengthSpectrum`).
   * Isoaxial groups have identical angle spectra (`angleSpectrumSet_eq_of_isIsoaxial`).
2. **Lemma 1.2.1** (standard Lean axioms):
   * `finiteIndex_and_isDeterminedByAxes_of_discrete_autAxes` and
     `lemma_1_2_1_autAxes_finiteIndex`: if a discrete cofinite Fuchsian group `Γ` has at least one
     angle in `angleSpectrumSet Γ` of finite multiplicity (`angleMultiplicity Γ θ < ⊤`), then
     `autAxes Γ` is discrete, `[autAxes Γ : Γ] < ∞`, and `Γ` is determined up to commensurability
     by its axes (`IsDeterminedByAxes Γ`).
3. **Section 2 & Section 2.1: Subgroup chain and Mess's theorem** (standard Lean axioms):
   * `subgroup_chain_commensurator_autAxes` (`Γ ≤ commensurator Γ ≤ autAxes Γ`).
   * `mess_rigidity_secondKind` (Theorem 2.1.1 `[Mess]`): non-elementary convex cocompact Fuchsian
     groups of the second kind have finite index in `autAxes Γ` and are determined up to
     commensurability by their axes among non-elementary convex cocompact Fuchsian groups, together
     with the elementary sharpness counterexample `mess_elementary_counterexample`.
4. **Section 2.2: Long–Reid, Borel density, and arithmetic infinite angle multiplicity**:
   * `longReid_commensurator_eq_autAxes_thm` (Theorem 2.2.1 `[Long–Reid]`).
   * `isoaxial_le_commensurator_of_isArithmetic` and `longReid_arithmetic_isoaxial_commensurable`
     (Corollary 2.2.2: any pair of isoaxial cofinite arithmetic Fuchsian groups is commensurable).
   * `dense_autAxes_and_infinite_index_of_isArithmetic` (density of `autAxes Γ` in `PSL(2, ℝ)` and
     `[autAxes Γ : Γ] = ∞` for cofinite arithmetic `Γ`).
   * `arithmetic_commensurator_inter_in_open` (Lemma 2.2.3: dense-commensurator open-ball
     realization of geodesic intersections), `corollary_infinite_angleMultiplicity_of_isArithmetic`
     (Corollary 2.2.4: every angle in `angleSpectrumSet Γ` has infinite multiplicity `⊤`), and the
     explicit `PSL(2, ℤ)` witness `exists_psl2z_angle_infinite_multiplicity`.
-/

public section

noncomputable section

open Filter Fuchsian Metric MulAction OnePoint PaperLib.Fuchsian Real Set Subgroup TauCeti
  TauCeti.ModularGroup TauCeti.UpperHalfPlane Topology UpperHalfPlane
open Matrix.SpecialLinearGroup (dilation)
open scoped MatrixGroups Pointwise Real Topology

namespace Papers.arxiv_1709_08958

/-! ### 1. Section 1.1 & 1.2: Basic Properties of `axisSet` and `angleSpectrumSet` -/

/-- **Equation `(1)` (Section 1.1)**: conjugating a subgroup `Γ ≤ PSL(2, ℝ)` by
`g ∈ PSL(2, ℝ)` translates its set of hyperbolic axes by `g`. -/
theorem axisSet_conj_eq (g : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ)) :
    axisSet (ConjAct.toConjAct g • Γ) = (g • ·) '' axisSet Γ :=
  axisSet_conj g Γ

/-- **Section 1.1**: commensurable subgroups of `PSL(2, ℝ)` are isoaxial
(`axisSet Γ₁ = axisSet Γ₂`). -/
theorem isIsoaxial_of_commensurable_groups {Γ₁ Γ₂ : Subgroup PSL(2, ℝ)}
    (h : Subgroup.Commensurable Γ₁ Γ₂) : IsIsoaxial Γ₁ Γ₂ :=
  isIsoaxial_of_commensurable h

/-- **Section 1.2**: isoaxial Fuchsian groups have the same underlying angle spectrum
(`angleSpectrumSet Γ₁ = angleSpectrumSet Γ₂`). -/
theorem angleSpectrumSet_eq_of_isIsoaxial {Γ₁ Γ₂ : Subgroup PSL(2, ℝ)}
    (h : IsIsoaxial Γ₁ Γ₂) : angleSpectrumSet Γ₁ = angleSpectrumSet Γ₂ := by
  have hax : axisSet Γ₁ = axisSet Γ₂ := (isIsoaxial_def Γ₁ Γ₂).mp h
  ext θ
  rw [mem_angleSpectrumSet_iff, mem_angleSpectrumSet_iff, hax]

private lemma pslMk_dilation_zpow (t : ℝ) (n : ℤ) :
    (((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) ^ n) =
      ((dilation ((n : ℝ) * t) : SL(2, ℝ)) : PSL(2, ℝ)) := by
  rw [← QuotientGroup.mk_zpow, Matrix.SpecialLinearGroup.dilation_zpow]

private lemma pslMk_dilation_injective :
    Function.Injective (fun t : ℝ ↦ ((dilation t : SL(2, ℝ)) : PSL(2, ℝ))) := by
  intro t₁ t₂ heq
  change ((dilation t₁ : SL(2, ℝ)) : PSL(2, ℝ)) = ((dilation t₂ : SL(2, ℝ)) : PSL(2, ℝ)) at heq
  have h1 : (((dilation (t₁ - t₂) : SL(2, ℝ)) : PSL(2, ℝ))) = 1 := by
    rw [sub_eq_add_neg, Matrix.SpecialLinearGroup.dilation_add, QuotientGroup.mk_mul,
      ← Matrix.SpecialLinearGroup.dilation_inv, QuotientGroup.mk_inv, heq, mul_inv_cancel]
  have htr := congrArg Fuchsian.pslAbsTrace h1
  rw [Fuchsian.pslAbsTrace_one, Fuchsian.pslAbsTrace_mk] at htr
  have hmat : Matrix.trace (dilation (t₁ - t₂) : Matrix (Fin 2) (Fin 2) ℝ) =
      Real.exp ((t₁ - t₂) / 2) + Real.exp (-((t₁ - t₂) / 2)) := by
    rw [Matrix.trace_fin_two]
    simp [Matrix.SpecialLinearGroup.coe_dilation]
  rw [hmat, abs_of_pos (by positivity)] at htr
  have hsq : (Real.exp ((t₁ - t₂) / 2) - 1) ^ 2 = 0 := by
    have hprod : Real.exp ((t₁ - t₂) / 2) * Real.exp (-((t₁ - t₂) / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos ((t₁ - t₂) / 2)]
  have h0 : (t₁ - t₂) / 2 = 0 :=
    Real.exp_injective (by rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq), Real.exp_zero])
  linarith

/-- **Section 1.2 witness**: there exist discrete Fuchsian groups `Γ₂ ≤ Γ₁` such that `Γ₂` has
index `2` in `Γ₁` (`Γ₂.relIndex Γ₁ = 2`), `Γ₁` and `Γ₂` are commensurable and isoaxial, yet
`Fuchsian.lengthSpectrum Γ₁ ≠ Fuchsian.lengthSpectrum Γ₂`. -/
theorem exists_commensurable_index_two_ne_lengthSpectrum :
    ∃ Γ₁ Γ₂ : Subgroup PSL(2, ℝ),
      DiscreteTopology Γ₁ ∧ DiscreteTopology Γ₂ ∧
      Γ₂ ≤ Γ₁ ∧ Γ₂.relIndex Γ₁ = 2 ∧
      Subgroup.Commensurable Γ₁ Γ₂ ∧ IsIsoaxial Γ₁ Γ₂ ∧
      Fuchsian.lengthSpectrum Γ₁ ≠ Fuchsian.lengthSpectrum Γ₂ := by
  let g₁ : PSL(2, ℝ) := ((dilation 1 : SL(2, ℝ)) : PSL(2, ℝ))
  let g₂ : PSL(2, ℝ) := ((dilation 2 : SL(2, ℝ)) : PSL(2, ℝ))
  let Γ₁ : Subgroup PSL(2, ℝ) := Subgroup.zpowers g₁
  let Γ₂ : Subgroup PSL(2, ℝ) := Subgroup.zpowers g₂
  have hd₁ : DiscreteTopology Γ₁ := discreteTopology_zpowers_dilation 1 one_ne_zero
  have hd₂ : DiscreteTopology Γ₂ := discreteTopology_zpowers_dilation 2 two_ne_zero
  have hg₂_sq : g₂ = g₁ ^ (2 : ℤ) := by
    dsimp [g₁, g₂]
    simpa using (pslMk_dilation_zpow 1 2).symm
  have hle : Γ₂ ≤ Γ₁ := by
    rw [Subgroup.zpowers_le]
    exact ⟨2, hg₂_sq.symm⟩
  have h_uniq : ∀ m n : ℤ, g₁ ^ m = g₁ ^ n → m = n := fun m n heq ↦ by
    rw [pslMk_dilation_zpow, pslMk_dilation_zpow, mul_one, mul_one] at heq
    exact Int.cast_injective (pslMk_dilation_injective heq)
  let e : Multiplicative ℤ ≃* Γ₁ :=
    { toFun := fun m ↦ ⟨g₁ ^ Multiplicative.toAdd m, ⟨Multiplicative.toAdd m, rfl⟩⟩
      invFun := fun x ↦ Multiplicative.ofAdd x.2.choose
      left_inv := fun m ↦ Multiplicative.toAdd.injective <| by
        change (⟨Multiplicative.toAdd m, rfl⟩ : g₁ ^ Multiplicative.toAdd m ∈ Γ₁).choose =
          Multiplicative.toAdd m
        exact h_uniq _ _
          (Exists.choose_spec (⟨Multiplicative.toAdd m, rfl⟩ : g₁ ^ Multiplicative.toAdd m ∈ Γ₁))
      right_inv := fun x ↦ Subtype.ext (Exists.choose_spec x.2)
      map_mul' := fun a b ↦ Subtype.ext (by simp [toAdd_mul, _root_.zpow_add]) }
  let φ : Γ₁ →* Multiplicative (ZMod 2) :=
    (Int.castAddHom (ZMod 2)).toMultiplicative.comp e.symm.toMonoidHom
  have hφ_surj : Function.Surjective φ := by
    intro y
    refine ⟨e (Multiplicative.ofAdd (ZMod.val (Multiplicative.toAdd y) : ℤ)), ?_⟩
    simp [φ]
  have hker : φ.ker = Γ₂.subgroupOf Γ₁ := by
    ext ⟨x, m, rfl⟩
    have hem : e.symm ⟨g₁ ^ m, m, rfl⟩ = Multiplicative.ofAdd m := by
      apply e.injective
      rw [MulEquiv.apply_symm_apply]
      rfl
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, φ, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, hem, AddMonoidHom.toMultiplicative_apply_apply,
      Int.coe_castAddHom, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      dsimp only; push_cast
      rw [hg₂_sq]
      exact (zpow_mul g₁ 2 k).symm
    · rintro ⟨k, hk⟩
      have hm : m = 2 * k := h_uniq m (2 * k) (by rw [← hk, hg₂_sq, zpow_mul])
      exact ⟨k, hm⟩
  let eqv : (Γ₁ ⧸ φ.ker) ≃ Fin 2 :=
    (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv.trans
      (Multiplicative.toAdd.trans (ZMod.finEquiv 2).toEquiv)
  have hidx : Γ₂.relIndex Γ₁ = 2 := by
    rw [Subgroup.relIndex, ← hker, Subgroup.index, Nat.card_eq_of_equiv_fin eqv]
  have hfin₁ : (Γ₂.subgroupOf Γ₁).FiniteIndex := ⟨by rw [← Subgroup.relIndex, hidx]; decide⟩
  have hcomm : Subgroup.Commensurable Γ₁ Γ₂ := by
    refine ⟨?_, Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr hfin₁⟩
    rw [Subgroup.isFiniteRelIndex_iff_finiteIndex, Subgroup.subgroupOf_eq_top.mpr hle]
    infer_instance
  have hiso : IsIsoaxial Γ₁ Γ₂ := isIsoaxial_of_commensurable hcomm
  have hne_spec : Fuchsian.lengthSpectrum Γ₁ ≠ Fuchsian.lengthSpectrum Γ₂ := by
    intro heq
    have h1_mem : (1 : ℝ) ∈ Fuchsian.lengthSpectrum Γ₁ := by
      rw [Fuchsian.lengthSpectrum_zpowers_dilation_one]
      exact ⟨1, zero_lt_one, Nat.cast_one⟩
    rw [heq, Fuchsian.mem_lengthSpectrum_iff] at h1_mem
    obtain ⟨g, ⟨k, rfl⟩, hg_hyp, hlen⟩ := h1_mem
    have hg_eq : g₂ ^ k = ((dilation ((k : ℝ) * 2) : SL(2, ℝ)) : PSL(2, ℝ)) :=
      pslMk_dilation_zpow 2 k
    have hk0 : k ≠ 0 := fun h0 ↦ by
      have hg1 : g₂ ^ k = 1 := by rw [h0, _root_.zpow_zero]
      have h4 := (four_lt_pslTraceSq_iff_isHyperbolic 1).mpr
        ((isHyperbolic_iff_pslIsHyperbolic 1).mpr (hg1 ▸ hg_hyp))
      rw [pslTraceSq_one] at h4
      exact lt_irrefl 4 h4
    have htr1 : pslAbsTrace (g₂ ^ k) = 2 * Real.cosh (1 / 2) := by
      have hh' : TauCeti.UpperHalfPlane.IsHyperbolic (g₂ ^ k) :=
        (isHyperbolic_iff_pslIsHyperbolic _).mpr hg_hyp
      rw [pslAbsTrace_eq_two_mul_cosh_half_translationLength hh',
        ← pslTranslationLength_eq_translationLength hh', hlen]
    have htr2 : pslAbsTrace (g₂ ^ k) = 2 * Real.cosh |(k : ℝ)| := by
      have hmat : Matrix.trace (dilation ((k : ℝ) * 2) : Matrix (Fin 2) (Fin 2) ℝ) =
          Real.exp (k : ℝ) + Real.exp (-(k : ℝ)) := by
        rw [Matrix.trace_fin_two]
        simp [Matrix.SpecialLinearGroup.coe_dilation, show (k : ℝ) * 2 / 2 = (k : ℝ) by ring]
      rw [hg_eq, pslAbsTrace_mk, hmat, abs_of_pos (by positivity), Real.cosh_abs, Real.cosh_eq]
      ring
    have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
      exact_mod_cast this
    have hcosh_le : Real.cosh |(k : ℝ)| ≤ Real.cosh (1 / 2 : ℝ) := by linarith
    have habs_le : |(|(k : ℝ)|)| ≤ |(1 / 2 : ℝ)| := Real.cosh_le_cosh.mp hcosh_le
    rw [abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at habs_le
    linarith
  exact ⟨Γ₁, Γ₂, hd₁, hd₂, hle, hidx, hcomm, hiso, hne_spec⟩

/-! ### 2. Lemma 1.2.1: Finite Angle Multiplicity Implies Finite Index -/

/-- If `Γ ≤ PSL(2, ℝ)` is cofinite and `autAxes Γ` is discrete in `PSL(2, ℝ)`, then `autAxes Γ` is
cofinite, `[autAxes Γ : Γ] < ∞`, and `Γ` is determined up to commensurability by its axes
(`IsDeterminedByAxes Γ`). -/
theorem finiteIndex_and_isDeterminedByAxes_of_discrete_autAxes
    (Γ : Subgroup PSL(2, ℝ)) (hcof : Γ.IsCofinite)
    (hdisc : DiscreteTopology (autAxes Γ)) :
    (autAxes Γ).IsCofinite ∧ (Γ.subgroupOf (autAxes Γ)).FiniteIndex ∧ IsDeterminedByAxes Γ := by
  have ⟨hcof_aut, hfin_Γ⟩ :=
    (Subgroup.isCofinite_iff_isCofinite_and_finiteIndex (le_autAxes Γ)).mp hcof
  refine ⟨hcof_aut, hfin_Γ, (isDeterminedByAxes_def Γ).mpr fun Δ hΔ_disc hΔ_cof hiso ↦ ?_⟩
  have haut_eq : autAxes Γ = autAxes Δ := autAxes_eq_of_isIsoaxial hiso
  have hle_Δ : Δ ≤ autAxes Γ := haut_eq.symm ▸ le_autAxes Δ
  have ⟨_, hfin_Δ⟩ :=
    (Subgroup.isCofinite_iff_isCofinite_and_finiteIndex hle_Δ).mp hΔ_cof
  have h_fi_sub : ∀ {A B C : Subgroup PSL(2, ℝ)} (hAB : A ≤ B),
      (C.subgroupOf B).FiniteIndex → (C.subgroupOf A).FiniteIndex := by
    intro A B C hAB hfi
    have : Finite (B ⧸ C.subgroupOf B) := Subgroup.finite_quotient_of_finiteIndex
    let ψ : (A ⧸ C.subgroupOf A) → (B ⧸ C.subgroupOf B) :=
      Quotient.lift
        (fun x : A ↦ QuotientGroup.mk (s := C.subgroupOf B) (Subgroup.inclusion hAB x))
        (fun x₁ x₂ h ↦ QuotientGroup.eq.mpr
          (by simpa [Subgroup.mem_subgroupOf] using QuotientGroup.leftRel_apply.mp h))
    have hψ_inj : Function.Injective ψ := fun q₁ q₂ hq ↦ by
      obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      dsimp only [ψ] at hq
      exact QuotientGroup.eq.mpr
        (by simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.mp hq)
    have : Finite (A ⧸ C.subgroupOf A) := Finite.of_injective ψ hψ_inj
    exact Subgroup.finiteIndex_of_finite_quotient
  have hrel₁ : (Δ.subgroupOf Γ).FiniteIndex := h_fi_sub (le_autAxes Γ) hfin_Δ
  have hrel₂ : (Γ.subgroupOf Δ).FiniteIndex := h_fi_sub hle_Δ hfin_Γ
  exact ⟨Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr hrel₂,
    Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr hrel₁⟩

/-- **Lemma 1.2.1 (Section 1.2)**: let `Γ ≤ PSL(2, ℝ)` be a discrete cofinite Fuchsian
group. If there exists `θ ∈ angleSpectrumSet Γ` with finite multiplicity
(`angleMultiplicity Γ θ < ⊤`), then `autAxes Γ` is discrete, `[autAxes Γ : Γ] < ∞`, and
`IsDeterminedByAxes Γ` holds. -/
theorem lemma_1_2_1_autAxes_finiteIndex
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] (hcof : Γ.IsCofinite)
    (hfin_mult : ∃ θ ∈ angleSpectrumSet Γ, angleMultiplicity Γ θ < ⊤) :
    DiscreteTopology (autAxes Γ) ∧ (Γ.subgroupOf (autAxes Γ)).FiniteIndex ∧
      IsDeterminedByAxes Γ := by
  obtain ⟨θ, hθ_mem, hθ_lt⟩ := hfin_mult
  let F_quot : Set (AxisIntersectionQuot Γ) := { q | quotAngle q = θ }
  have hF_fin : F_quot.Finite := by
    rw [angleMultiplicity_def, Set.encard_lt_top_iff] at hθ_lt
    exact hθ_lt
  let S : Set ℍ :=
    { z : ℍ | ∃ p : IntersectingAxisPair Γ, ccwLineAngle p.fst p.snd = θ ∧ z ∈ p.fst ∩ p.snd }
  have h_uniq_pt : ∀ (p : IntersectingAxisPair Γ) {z₁ z₂ : ℍ},
      z₁ ∈ p.fst ∩ p.snd → z₂ ∈ p.fst ∩ p.snd → z₁ = z₂ := by
    intro p z₁ z₂ hz₁ hz₂
    obtain ⟨g₁, h₁, _, hr₁⟩ := mem_axisSet_iff.mp p.fst_mem
    obtain ⟨g₂, h₂, _, hr₂⟩ := mem_axisSet_iff.mp p.snd_mem
    rw [hr₁, hr₂] at hz₁ hz₂
    have hne : Set.range (geodesicLine (hyperbolicAxis h₁)) ≠
        Set.range (geodesicLine (hyperbolicAxis h₂)) := hr₁ ▸ hr₂ ▸ p.ne
    have hinter : AxesIntersect g₁ g₂ :=
      (Fuchsian.axesIntersect_iff h₁ h₂).mpr ⟨hne, z₁, hz₁.1, hz₁.2⟩
    exact (existsUnique_of_axesIntersect h₁ h₂ hinter).unique hz₁ hz₂
  let repZ : AxisIntersectionQuot Γ → ℍ := fun q ↦ (Quotient.out q).inter_nonempty.choose
  have hS_eq : S = ⋃ q ∈ F_quot, MulAction.orbit Γ (repZ q) := by
    ext z
    simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨p, hpθ, hz⟩
      let q : AxisIntersectionQuot Γ := Quotient.mk'' p
      have hqF : q ∈ F_quot := by
        change quotAngle (Quotient.mk'' p) = θ
        rw [quotAngle_mk]
        exact hpθ
      have hout : Quotient.mk'' (Quotient.out q) = q := Quotient.out_eq' q
      obtain ⟨γ, hγ⟩ := Quotient.exact' hout.symm
      have hz_out : (γ : PSL(2, ℝ))⁻¹ • z ∈ (Quotient.out q).fst ∩ (Quotient.out q).snd := by
        have h1 : p.fst = (γ : PSL(2, ℝ)) • (Quotient.out q).fst := by
          simpa using congrArg IntersectingAxisPair.fst hγ.symm
        have h2 : p.snd = (γ : PSL(2, ℝ)) • (Quotient.out q).snd := by
          simpa using congrArg IntersectingAxisPair.snd hγ.symm
        rw [h1, h2] at hz
        exact ⟨by simpa [inv_smul_smul] using Set.smul_mem_smul_set (a := (γ : PSL(2, ℝ))⁻¹) hz.1,
          by simpa [inv_smul_smul] using Set.smul_mem_smul_set (a := (γ : PSL(2, ℝ))⁻¹) hz.2⟩
      have heq_z : (γ : PSL(2, ℝ))⁻¹ • z = repZ q :=
        h_uniq_pt (Quotient.out q) hz_out (Quotient.out q).inter_nonempty.choose_spec
      exact ⟨q, hqF, γ, by rw [← heq_z]; exact smul_inv_smul (γ : PSL(2, ℝ)) z⟩
    · rintro ⟨q, hqF, γ, rfl⟩
      have hq_out : ccwLineAngle (Quotient.out q).fst (Quotient.out q).snd = θ := by
        rw [← quotAngle_mk]
        exact (congrArg quotAngle (Quotient.out_eq' q)).trans hqF
      refine ⟨γ • Quotient.out q, ?_, ?_⟩
      · simp [hq_out]
      · rw [smul_intersectingAxisPair_fst, smul_intersectingAxisPair_snd]
        exact ⟨Set.smul_mem_smul_set (Quotient.out q).inter_nonempty.choose_spec.1,
          Set.smul_mem_smul_set (Quotient.out q).inter_nonempty.choose_spec.2⟩
  have hS_disc : DiscreteTopology S := by
    rw [discreteTopology_iff_forall_isOpen]
    intro U
    suffices ∀ x : S, IsOpen ({x} : Set S) by
      rw [show U = ⋃ x ∈ U, ({x} : Set S) by ext y; simp]
      exact isOpen_biUnion fun x _ ↦ this x
    rintro ⟨x₀, hx₀⟩
    have hfin_ball : (S ∩ Metric.closedBall x₀ 1).Finite := by
      rw [hS_eq, Set.iUnion₂_inter]
      refine hF_fin.biUnion fun q _ ↦ ?_
      have hpd : ({γ : Γ | (γ • ({repZ q} : Set ℍ) ∩ Metric.closedBall x₀ 1).Nonempty}).Finite :=
        (properlyDiscontinuousSMul_iff.mp (inferInstance : ProperlyDiscontinuousSMul Γ ℍ))
          isCompact_singleton (isCompact_closedBall x₀ 1)
      refine (hpd.image fun γ : Γ ↦ (γ : PSL(2, ℝ)) • repZ q).subset ?_
      rintro z ⟨⟨γ, hγz⟩, hzB⟩
      rw [← hγz] at hzB ⊢
      exact ⟨γ, ⟨(γ : PSL(2, ℝ)) • repZ q, ⟨repZ q, Set.mem_singleton _, rfl⟩, hzB⟩, rfl⟩
    let D : Set ℍ := (S ∩ Metric.closedBall x₀ 1) \ {x₀}
    have hD_cl : IsClosed D := hfin_ball.sdiff.isClosed
    have hV_open : IsOpen (Metric.ball x₀ 1 \ D) := Metric.isOpen_ball.sdiff hD_cl
    rw [isOpen_induced_iff]
    refine ⟨Metric.ball x₀ 1 \ D, hV_open, ?_⟩
    ext ⟨y, hyS⟩
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_singleton_iff,
      Subtype.ext_iff, D]
    constructor
    · rintro ⟨hyB, hnot⟩
      by_contra hne
      exact hnot ⟨⟨hyS, Metric.ball_subset_closedBall hyB⟩, hne⟩
    · rintro rfl
      exact ⟨Metric.mem_ball_self zero_lt_one, fun h ↦ h.2 rfl⟩
  have hS_inv : ∀ h ∈ autAxes Γ, h • S ⊆ S := by
    rintro h hh _ ⟨z, ⟨p, hpθ, hz⟩, rfl⟩
    have hL₁ : h • p.fst ∈ axisSet Γ := (mem_autAxes_iff_forall.mp hh p.fst).mpr p.fst_mem
    have hL₂ : h • p.snd ∈ axisSet Γ := (mem_autAxes_iff_forall.mp hh p.snd).mpr p.snd_mem
    have hne : h • p.fst ≠ h • p.snd := fun heq ↦
      p.ne (by simpa [inv_smul_smul] using congrArg (h⁻¹ • ·) heq)
    have hz' : h • z ∈ (h • p.fst) ∩ (h • p.snd) :=
      ⟨Set.smul_mem_smul_set hz.1, Set.smul_mem_smul_set hz.2⟩
    have hinter' : (h • p.fst ∩ h • p.snd).Nonempty := ⟨h • z, hz'⟩
    refine ⟨IntersectingAxisPair.mk (h • p.fst) (h • p.snd) hL₁ hL₂ hne hinter', ?_, ?_⟩
    · rw [IntersectingAxisPair.fst_mk, IntersectingAxisPair.snd_mk, ccwLineAngle_smul]
      exact hpθ
    · rw [IntersectingAxisPair.fst_mk, IntersectingAxisPair.snd_mk]
      exact hz'
  obtain ⟨L₁, hL₁, L₂, hL₂, hneL, hinterL, hθ₀⟩ := mem_angleSpectrumSet_iff.mp hθ_mem
  have ⟨z₀, hz₀⟩ := hinterL
  have hz₀_S : z₀ ∈ S := ⟨IntersectingAxisPair.mk L₁ L₂ hL₁ hL₂ hneL hinterL,
    by rw [IntersectingAxisPair.fst_mk, IntersectingAxisPair.snd_mk]; exact hθ₀,
    by rw [IntersectingAxisPair.fst_mk, IntersectingAxisPair.snd_mk]; exact hz₀⟩
  have hne_Γ : IsNonElementary Γ := isNonElementary_of_isCofinite hcof
  obtain ⟨γ₀, hγ₀_mem, hγ₀_hyp⟩ := hne_Γ.exists_isHyperbolic
  have hγ₀_hyp' : TauCeti.UpperHalfPlane.IsHyperbolic γ₀ :=
    (isHyperbolic_iff_exists_conj_dilation.mp hγ₀_hyp) |>
      (TauCeti.UpperHalfPlane.isHyperbolic_def γ₀).mpr
  have hz₁_S : γ₀ • z₀ ∈ S := hS_inv γ₀ (le_autAxes Γ hγ₀_mem) (Set.smul_mem_smul_set hz₀_S)
  have hz_ne : z₀ ≠ γ₀ • z₀ := fun heq ↦ by
    have hle := translationLength_le_dist_smul hγ₀_hyp' z₀
    rw [← heq, dist_self] at hle
    exact (translationLength_pos hγ₀_hyp').not_ge hle
  have hdisc_aut : DiscreteTopology (autAxes Γ) :=
    discreteTopology_of_invariant_discrete_two_points hS_disc hS_inv hz₀_S hz₁_S hz_ne
  have ⟨_, hfin_idx, hdet⟩ :=
    finiteIndex_and_isDeterminedByAxes_of_discrete_autAxes Γ hcof hdisc_aut
  exact ⟨hdisc_aut, hfin_idx, hdet⟩

/-! ### 3. Section 2 & Section 2.1: Subgroup Chain and Mess's Rigidity Theorem -/

/-- **Section 2**: for every subgroup `Γ ≤ PSL(2, ℝ)`, `Γ ≤ commensurator Γ ≤ autAxes Γ`. -/
theorem subgroup_chain_commensurator_autAxes (Γ : Subgroup PSL(2, ℝ)) :
    Γ ≤ Subgroup.Commensurable.commensurator Γ ∧
      Subgroup.Commensurable.commensurator Γ ≤ autAxes Γ :=
  ⟨le_commensurator Γ, commensurator_le_autAxes Γ⟩

/-- **Theorem (`[Mess]`, Section 2.1)**: if `Γ ≤ PSL(2, ℝ)` is a non-elementary convex cocompact
Fuchsian group of the second kind (`IsSecondKind Γ`), then `autAxes Γ` is discrete,
`[autAxes Γ : Γ] < ∞`, and every non-elementary convex cocompact Fuchsian group `Δ ≤ PSL(2, ℝ)`
isoaxial with `Γ` is also of the second kind and commensurable with `Γ`. -/
theorem mess_rigidity_secondKind {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsNonElementary Γ) (hcc : IsConvexCocompact Γ) (h2 : IsSecondKind Γ) :
    DiscreteTopology (autAxes Γ) ∧
      (Γ.subgroupOf (autAxes Γ)).FiniteIndex ∧
      ∀ Δ : Subgroup PSL(2, ℝ),
        IsNonElementary Δ → IsConvexCocompact Δ → IsIsoaxial Γ Δ →
          Subgroup.Commensurable Γ Δ := by
  obtain ⟨hdisc, hfin, _⟩ := mess_autAxes_discrete_and_finiteIndex hΓ hcc h2
  refine ⟨hdisc, hfin, fun Δ hΔ hccΔ hiso ↦ ?_⟩
  have hlim_sub : limitSet Δ ⊆ limitSet Γ := by
    rw [limitSet_eq_closure_hyperbolicFixedPoints hΔ]
    refine (isClosed_limitSet Γ).closure_subset_iff.mpr ?_
    rintro _ ⟨g, hgΔ, hg_hyp, rfl⟩
    have hax : Set.range (geodesicLine (hyperbolicAxis hg_hyp)) ∈ axisSet Γ := by
      rw [(isIsoaxial_def Γ Δ).mp hiso]
      exact mem_axisSet_iff.mpr ⟨g, hg_hyp, hgΔ, rfl⟩
    obtain ⟨k, hk_hyp, hkΓ, hreq⟩ := mem_axisSet_iff.mp hax
    have hend : ({repellingFixedPoint hg_hyp, attractingFixedPoint hg_hyp} : Set (OnePoint ℝ)) =
        {repellingFixedPoint hk_hyp, attractingFixedPoint hk_hyp} := by
      rw [← hyperbolicAxis_smul_zero, ← hyperbolicAxis_smul_infty,
        ← hyperbolicAxis_smul_zero hk_hyp, ← hyperbolicAxis_smul_infty hk_hyp]
      rcases TopologicalSpace.eq_mul_dilation_or_pslS_of_range_geodesicLine_eq hreq with
        ⟨s, hs⟩ | ⟨s, hs⟩
      · rw [hs, mul_smul, mul_smul, dilation_smul_zero, dilation_smul_infty]
      · rw [hs, mul_smul, mul_smul, mul_smul, mul_smul, dilation_smul_zero, dilation_smul_infty,
          pslS_smul_zero, pslS_smul_infty]
        exact Set.pair_comm _ _
    have hmem : attractingFixedPoint hg_hyp ∈
        ({repellingFixedPoint hk_hyp, attractingFixedPoint hk_hyp} : Set (OnePoint ℝ)) := by
      rw [← hend]; exact Or.inr rfl
    rcases hmem with heq | heq
    · exact heq ▸ repellingFixedPoint_mem_limitSet hkΓ hk_hyp
    · exact heq ▸ attractingFixedPoint_mem_limitSet hkΓ hk_hyp
  have h2Δ : IsSecondKind Δ := by
    obtain ⟨ξ, hξ⟩ := isSecondKind_iff.mp h2
    exact isSecondKind_iff.mpr ⟨ξ, fun hm ↦ hξ (hlim_sub hm)⟩
  exact mess_commensurable_of_isIsoaxial_of_isSecondKind hΓ hcc h2 hΔ hccΔ h2Δ hiso

/-- **Sharpness of non-elementarity in Mess's theorem**: there exist discrete, elementary, convex
cocompact Fuchsian groups `Γ₁, Γ₂` of the second kind that are isoaxial yet not commensurable. -/
theorem mess_elementary_counterexample :
    ∃ Γ₁ Γ₂ : Subgroup PSL(2, ℝ),
      DiscreteTopology Γ₁ ∧ IsElementary Γ₁ ∧ IsConvexCocompact Γ₁ ∧ IsSecondKind Γ₁ ∧
      DiscreteTopology Γ₂ ∧ IsElementary Γ₂ ∧ IsConvexCocompact Γ₂ ∧ IsSecondKind Γ₂ ∧
      IsIsoaxial Γ₁ Γ₂ ∧ ¬ Subgroup.Commensurable Γ₁ Γ₂ :=
  exists_elementary_isIsoaxial_not_commensurable

/-! ### 4. Section 2.2: Long–Reid, Borel Density, and Arithmetic Infinite Angle Multiplicity -/

/-- **Theorem 2.2.1 (`[Long-Reid]`, Section 2.2)**: for any discrete cofinite arithmetic
Fuchsian group `Γ ≤ PSL(2, ℝ)`, `commensurator Γ = autAxes Γ`. -/
theorem longReid_commensurator_eq_autAxes_thm
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] (hcof : Γ.IsCofinite)
    (harith : IsArithmetic Γ) :
    Subgroup.Commensurable.commensurator Γ = autAxes Γ :=
  longReid_commensurator_eq_autAxes Γ hcof (isNonElementary_of_isCofinite hcof) harith

/-- **Section 2.2 discussion**: if `Γ₁ ≤ PSL(2, ℝ)` is a discrete cofinite arithmetic Fuchsian
group and `Γ₂ ≤ PSL(2, ℝ)` is isoaxial with `Γ₁`, then `Γ₂ ≤ commensurator Γ₁`. -/
theorem isoaxial_le_commensurator_of_isArithmetic
    (Γ₁ Γ₂ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ₁] (hcof₁ : Γ₁.IsCofinite)
    (harith₁ : IsArithmetic Γ₁) (hiso : IsIsoaxial Γ₁ Γ₂) :
    Γ₂ ≤ Subgroup.Commensurable.commensurator Γ₁ := by
  rw [longReid_commensurator_eq_autAxes_thm Γ₁ hcof₁ harith₁, autAxes_eq_of_isIsoaxial hiso]
  exact le_autAxes Γ₂

/-- **Corollary 2.2.2 (Section 2.2)**: any pair of discrete cofinite arithmetic Fuchsian groups
`Γ₁, Γ₂ ≤ PSL(2, ℝ)` that are isoaxial (`IsIsoaxial Γ₁ Γ₂`) are commensurable
(`Subgroup.Commensurable Γ₁ Γ₂`). -/
theorem longReid_arithmetic_isoaxial_commensurable
    (Γ₁ Γ₂ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ₁] [DiscreteTopology Γ₂]
    (hcof₁ : Γ₁.IsCofinite) (hcof₂ : Γ₂.IsCofinite)
    (harith₁ : IsArithmetic Γ₁) (harith₂ : IsArithmetic Γ₂)
    (hiso : IsIsoaxial Γ₁ Γ₂) :
    Subgroup.Commensurable Γ₁ Γ₂ :=
  longReid_commensurable_of_isIsoaxial_of_isArithmetic hcof₁ hcof₂
    (isNonElementary_of_isCofinite hcof₁) (isNonElementary_of_isCofinite hcof₂)
    harith₁ harith₂ hiso

/-- **Lemma 2.2.3 (Section 2.2)**: for any discrete cofinite arithmetic Fuchsian group
`Γ ≤ PSL(2, ℝ)`, `autAxes Γ` is dense in `PSL(2, ℝ)` and `[autAxes Γ : Γ] = ∞`. -/
theorem dense_autAxes_and_infinite_index_of_isArithmetic
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] (hcof : Γ.IsCofinite) (harith : IsArithmetic Γ) :
    Dense (autAxes Γ : Set PSL(2, ℝ)) ∧ ¬ (Γ.subgroupOf (autAxes Γ)).FiniteIndex :=
  let hne := isNonElementary_of_isCofinite hcof
  ⟨dense_autAxes_of_isArithmetic Γ hcof hne harith,
    not_finiteIndex_autAxes_of_isArithmetic Γ hcof hne harith⟩

/-- **Corollary 2.2.4 (Section 2.2)**: if `Γ ≤ PSL(2, ℝ)` is a
discrete cofinite arithmetic Fuchsian group, then every angle `θ ∈ angleSpectrumSet Γ` has infinite
multiplicity (`angleMultiplicity Γ θ = ⊤`). -/
theorem corollary_infinite_angleMultiplicity_of_isArithmetic
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] (hcof : Γ.IsCofinite) (harith : IsArithmetic Γ)
    {θ : ℝ} (hθ : θ ∈ angleSpectrumSet Γ) :
    angleMultiplicity Γ θ = ⊤ := by
  by_contra hne_top
  have hlt : angleMultiplicity Γ θ < ⊤ := lt_top_iff_ne_top.mpr hne_top
  have ⟨_, hfin, _⟩ := lemma_1_2_1_autAxes_finiteIndex Γ hcof ⟨θ, hθ, hlt⟩
  exact (dense_autAxes_and_infinite_index_of_isArithmetic Γ hcof harith).2 hfin

/-- **Direct commensurator open-set realization (Section 2.2 proof of Corollary 2.2.4)**: for any
discrete cofinite arithmetic Fuchsian group `Γ`, any hyperbolic elements `a, b ∈ Γ` with
transversely intersecting axes at `z₀ ∈ ℍ`, and any nonempty open subset `U ⊆ ℍ`, there exist
`g ∈ commensurator Γ` and positive powers `m₁, m₂ > 0` such that `(g * a * g⁻¹) ^ m₁ ∈ Γ` and
`(g * b * g⁻¹) ^ m₂ ∈ Γ` intersect inside `U` at the exact same angle `ccwLineAngle` and
`geodesicAxisAngle`, yielding infinitely many distinct `Γ`-orbits of intersection points in
`ℍ / Γ`. -/
theorem arithmetic_commensurator_inter_in_open
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] (hcof : Γ.IsCofinite) (harith : IsArithmetic Γ)
    {a b : PSL(2, ℝ)} (ha : a ∈ Γ) (hb : b ∈ Γ)
    (hha : TauCeti.UpperHalfPlane.IsHyperbolic a)
    (hhb : TauCeti.UpperHalfPlane.IsHyperbolic b)
    (hab : AxesIntersect a b) {z₀ : ℍ}
    (hz₀₁ : z₀ ∈ Set.range (geodesicLine (hyperbolicAxis hha)))
    (hz₀₂ : z₀ ∈ Set.range (geodesicLine (hyperbolicAxis hhb)))
    {U : Set ℍ} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    (∃ (g : PSL(2, ℝ)) (m₁ m₂ : ℕ),
      g ∈ Subgroup.Commensurable.commensurator Γ ∧
      0 < m₁ ∧ 0 < m₂ ∧
      (g * a * g⁻¹) ^ m₁ ∈ Γ ∧
      (g * b * g⁻¹) ^ m₂ ∈ Γ ∧
      g • z₀ ∈ U ∧
      AxesIntersect ((g * a * g⁻¹) ^ m₁) ((g * b * g⁻¹) ^ m₂) ∧
      geodesicAxisAngle ((g * a * g⁻¹) ^ m₁) ((g * b * g⁻¹) ^ m₂) = geodesicAxisAngle a b) ∧
    Set.Infinite {q : MulAction.orbitRel.Quotient Γ ℍ |
      ∃ p₁ ∈ Γ, ∃ p₂ ∈ Γ,
        ∃ (hp₁ : TauCeti.UpperHalfPlane.IsHyperbolic p₁)
          (hp₂ : TauCeti.UpperHalfPlane.IsHyperbolic p₂)
          (z : ℍ),
          AxesIntersect p₁ p₂ ∧
          geodesicAxisAngle p₁ p₂ = geodesicAxisAngle a b ∧
          z ∈ Set.range (geodesicLine (hyperbolicAxis hp₁)) ∩
            Set.range (geodesicLine (hyperbolicAxis hp₂)) ∧
          Quotient.mk (MulAction.orbitRel Γ ℍ) z = q} := by
  have hne := isNonElementary_of_isCofinite hcof
  obtain ⟨g, m₁, m₂, hgc, hm₁, hm₂, hp₁, hp₂, hgU, hinter, hang, _⟩ :=
    exists_commensurable_axis_inter_in_open Γ hcof hne harith ha hb hha hhb hab hz₀₁ hz₀₂
      hU_open hU_ne
  exact ⟨⟨g, m₁, m₂, hgc, hm₁, hm₂, hp₁, hp₂, hgU, hinter, hang⟩,
    infinite_angle_multiplicity_of_isArithmetic Γ hcof hne harith ha hb hab⟩

/-- **Concrete arithmetic non-vacuity witness (`PSL(2, ℤ)`)**: the modular group
`psl2zToPSL2R.range` is discrete, cofinite, and arithmetic, has a nonempty angle spectrum, has
dense commensurator equal to `autAxes psl2zToPSL2R.range`, and satisfies
`angleMultiplicity _ θ = ⊤` for at least one explicit angle
`θ ∈ angleSpectrumSet psl2zToPSL2R.range`. -/
theorem exists_psl2z_angle_infinite_multiplicity :
    DiscreteTopology psl2zToPSL2R.range ∧
      psl2zToPSL2R.range.IsCofinite ∧
      IsArithmetic psl2zToPSL2R.range ∧
      Subgroup.Commensurable.commensurator psl2zToPSL2R.range = autAxes psl2zToPSL2R.range ∧
      ∃ θ ∈ angleSpectrumSet psl2zToPSL2R.range,
        angleMultiplicity psl2zToPSL2R.range θ = ⊤ := by
  have hdisc : DiscreteTopology psl2zToPSL2R.range := inferInstance
  have hcof : psl2zToPSL2R.range.IsCofinite := isCofinite_psl2zToPSL2RRange
  have harith : IsArithmetic psl2zToPSL2R.range := isArithmetic_range_psl2zToPSL2R
  have hcomm_eq :
      Subgroup.Commensurable.commensurator psl2zToPSL2R.range = autAxes psl2zToPSL2R.range :=
    longReid_commensurator_eq_autAxes_thm psl2zToPSL2R.range hcof harith
  let M₁ : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![2, 1; 1, 1], by decide⟩
  let M₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 1; 1, 2], by decide⟩
  let g₁ : PSL(2, ℝ) := sl2zToPSL2R M₁
  let g₂ : PSL(2, ℝ) := sl2zToPSL2R M₂
  have hg₁_mem : g₁ ∈ psl2zToPSL2R.range := by
    rw [← TauCeti.range_sl2zToPSL2R_eq_range_psl2zToPSL2R]
    exact ⟨M₁, rfl⟩
  have hg₂_mem : g₂ ∈ psl2zToPSL2R.range := by
    rw [← TauCeti.range_sl2zToPSL2R_eq_range_psl2zToPSL2R]
    exact ⟨M₂, rfl⟩
  let A₁ : SL(2, ℝ) := ⟨!![2, 1; 1, 1], by rw [Matrix.det_fin_two]; norm_num⟩
  let A₂ : SL(2, ℝ) := ⟨!![1, 1; 1, 2], by rw [Matrix.det_fin_two]; norm_num⟩
  have hg₁_eq : g₁ = (A₁ : PSL(2, ℝ)) := by
    dsimp only [g₁]
    rw [sl2zToPSL2R_apply]; congr 1; ext i j
    rw [Matrix.SpecialLinearGroup.map_apply_coe]
    fin_cases i <;> fin_cases j <;> simp [A₁, M₁]
  have hg₂_eq : g₂ = (A₂ : PSL(2, ℝ)) := by
    dsimp only [g₂]
    rw [sl2zToPSL2R_apply]; congr 1; ext i j
    rw [Matrix.SpecialLinearGroup.map_apply_coe]
    fin_cases i <;> fin_cases j <;> simp [A₂, M₂]
  have hh₁ : TauCeti.UpperHalfPlane.IsHyperbolic g₁ := by
    rw [← four_lt_pslTraceSq_iff_isHyperbolic, hg₁_eq, pslTraceSq_mk, Matrix.trace_fin_two]
    dsimp [A₁]; norm_num
  have hh₂ : TauCeti.UpperHalfPlane.IsHyperbolic g₂ := by
    rw [← four_lt_pslTraceSq_iff_isHyperbolic, hg₂_eq, pslTraceSq_mk, Matrix.trace_fin_two]
    dsimp [A₂]; norm_num
  let r_pos : ℝ := (1 + Real.sqrt 5) / 2
  let r_neg : ℝ := (1 - Real.sqrt 5) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hfix₁_pos : g₁ • (r_pos : OnePoint ℝ) = (r_pos : OnePoint ℝ) := by
    rw [hg₁_eq, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite,
      Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    have hden : (A₁ 1 0 : ℝ) * r_pos + (A₁ 1 1 : ℝ) ≠ 0 := by
      dsimp [A₁, r_pos]; linarith
    rw [ite_eq_right hden, OnePoint.coe_eq_coe, div_eq_iff hden]
    dsimp [A₁, r_pos]; nlinarith [hsq5]
  have hfix₁_neg : g₁ • (r_neg : OnePoint ℝ) = (r_neg : OnePoint ℝ) := by
    rw [hg₁_eq, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite,
      Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    have hden : (A₁ 1 0 : ℝ) * r_neg + (A₁ 1 1 : ℝ) ≠ 0 := by
      dsimp [A₁, r_neg]; intro h0; nlinarith [hsq5]
    rw [ite_eq_right hden, OnePoint.coe_eq_coe, div_eq_iff hden]
    dsimp [A₁, r_neg]; nlinarith [hsq5]
  let s_pos : ℝ := (-1 + Real.sqrt 5) / 2
  let s_neg : ℝ := (-1 - Real.sqrt 5) / 2
  have hfix₂_pos : g₂ • (s_pos : OnePoint ℝ) = (s_pos : OnePoint ℝ) := by
    rw [hg₂_eq, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite,
      Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    have hden : (A₂ 1 0 : ℝ) * s_pos + (A₂ 1 1 : ℝ) ≠ 0 := by
      dsimp [A₂, s_pos]; linarith
    rw [ite_eq_right hden, OnePoint.coe_eq_coe, div_eq_iff hden]
    dsimp [A₂, s_pos]; nlinarith [hsq5]
  have hfix₂_neg : g₂ • (s_neg : OnePoint ℝ) = (s_neg : OnePoint ℝ) := by
    rw [hg₂_eq, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite,
      Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    have hden : (A₂ 1 0 : ℝ) * s_neg + (A₂ 1 1 : ℝ) ≠ 0 := by
      dsimp [A₂, s_neg]; intro h0; nlinarith [hsq5]
    rw [ite_eq_right hden, OnePoint.coe_eq_coe, div_eq_iff hden]
    dsimp [A₂, s_neg]; nlinarith [hsq5]
  have hr_ne : r_pos ≠ r_neg := by dsimp [r_pos, r_neg]; linarith
  have hs_ne : s_pos ≠ s_neg := by dsimp [s_pos, s_neg]; linarith
  have h_mem_I : ∀ {g : PSL(2, ℝ)} (hh : TauCeti.UpperHalfPlane.IsHyperbolic g) {u v : ℝ},
      u ≠ v → g • (u : OnePoint ℝ) = (u : OnePoint ℝ) →
      g • (v : OnePoint ℝ) = (v : OnePoint ℝ) →
      ((v - u) / 2) ^ 2 = ((u + v) / 2) ^ 2 + 1 →
      UpperHalfPlane.I ∈ Set.range (geodesicLine (hyperbolicAxis hh)) ∧
        ({hyperbolicAxis hh • ((0 : ℝ) : OnePoint ℝ),
          hyperbolicAxis hh • (∞ : OnePoint ℝ)} : Set (OnePoint ℝ)) =
          {(u : OnePoint ℝ), (v : OnePoint ℝ)} := by
    intro g hh u v huv hfu hfv hrad
    have hfu' := (smul_eq_self_iff_of_isHyperbolic hh (u : OnePoint ℝ)).mp hfu
    have hfv' := (smul_eq_self_iff_of_isHyperbolic hh (v : OnePoint ℝ)).mp hfv
    rw [← hyperbolicAxis_smul_zero hh, ← hyperbolicAxis_smul_infty hh] at hfu' hfv'
    have hpair : ({hyperbolicAxis hh • ((0 : ℝ) : OnePoint ℝ),
        hyperbolicAxis hh • (∞ : OnePoint ℝ)} : Set (OnePoint ℝ)) =
        {(u : OnePoint ℝ), (v : OnePoint ℝ)} := by
      have huv' : (u : OnePoint ℝ) ≠ (v : OnePoint ℝ) := OnePoint.coe_eq_coe.not.mpr huv
      rcases hfu' with hu0 | hui <;> rcases hfv' with hv0 | hvi
      · exact absurd (hu0.trans hv0.symm) huv'
      · rw [hu0, hvi]
      · rw [hv0, hui, Set.pair_comm]
      · exact absurd (hui.trans hvi.symm) huv'
    refine ⟨?_, hpair⟩
    rw [mem_range_geodesicLine_iff_sideForm_eq_zero]
    have hu_mem : (u : OnePoint ℝ) ∈ ({hyperbolicAxis hh • ((0 : ℝ) : OnePoint ℝ),
        hyperbolicAxis hh • (∞ : OnePoint ℝ)} : Set (OnePoint ℝ)) := by
      rw [hpair]; exact Or.inl rfl
    have hv_mem : (v : OnePoint ℝ) ∈ ({hyperbolicAxis hh • ((0 : ℝ) : OnePoint ℝ),
        hyperbolicAxis hh • (∞ : OnePoint ℝ)} : Set (OnePoint ℝ)) := by
      rw [hpair]; exact Or.inr rfl
    rcases hu_mem with hu0 | hui <;> rcases hv_mem with hv0 | hvi
    · exact absurd (OnePoint.coe_eq_coe.mp (hu0.trans hv0.symm)) huv
    · obtain ⟨κ, _, hsf⟩ := exists_sideForm_eq_of_smul_zero_of_smul_infty hu0.symm hvi.symm
      rw [hsf UpperHalfPlane.I]
      have hns : Complex.normSq ((UpperHalfPlane.I : ℂ) - (((u + v) / 2 : ℝ) : ℂ)) =
          ((u + v) / 2) ^ 2 + 1 := by
        rw [Complex.normSq_apply]
        simp only [UpperHalfPlane.coe_I, Complex.sub_re, Complex.I_re, Complex.ofReal_re, zero_sub,
          Complex.sub_im, Complex.I_im, Complex.ofReal_im, sub_zero]
        ring
      rw [hns, hrad, sub_self, mul_zero]
    · obtain ⟨κ, _, hsf⟩ := exists_sideForm_eq_of_smul_zero_of_smul_infty hv0.symm hui.symm
      rw [hsf UpperHalfPlane.I]
      have hns : Complex.normSq ((UpperHalfPlane.I : ℂ) - (((v + u) / 2 : ℝ) : ℂ)) =
          ((u + v) / 2) ^ 2 + 1 := by
        rw [Complex.normSq_apply]
        simp only [UpperHalfPlane.coe_I, Complex.sub_re, Complex.I_re, Complex.ofReal_re, zero_sub,
          Complex.sub_im, Complex.I_im, Complex.ofReal_im, sub_zero]
        ring
      rw [hns, show ((u - v) / 2) ^ 2 = ((v - u) / 2) ^ 2 by ring, hrad, sub_self, mul_zero]
    · exact absurd (OnePoint.coe_eq_coe.mp (hui.trans hvi.symm)) huv
  have hI₁ := h_mem_I hh₁ hr_ne hfix₁_pos hfix₁_neg (by dsimp [r_pos, r_neg]; nlinarith [hsq5])
  have hI₂ := h_mem_I hh₂ hs_ne hfix₂_pos hfix₂_neg (by dsimp [s_pos, s_neg]; nlinarith [hsq5])
  have hne_axes : Set.range (geodesicLine (hyperbolicAxis hh₁)) ≠
      Set.range (geodesicLine (hyperbolicAxis hh₂)) := by
    intro heq
    have hpair_eq : ({(r_pos : OnePoint ℝ), (r_neg : OnePoint ℝ)} : Set (OnePoint ℝ)) =
        {(s_pos : OnePoint ℝ), (s_neg : OnePoint ℝ)} := by
      rw [← hI₁.2, ← hI₂.2]
      rcases TopologicalSpace.eq_mul_dilation_or_pslS_of_range_geodesicLine_eq heq with
        ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht, mul_smul, mul_smul, dilation_smul_zero, dilation_smul_infty]
      · rw [ht, mul_smul, mul_smul, mul_smul, mul_smul, dilation_smul_zero, dilation_smul_infty,
          pslS_smul_zero, pslS_smul_infty]
        exact Set.pair_comm _ _
    have hmem : (r_pos : OnePoint ℝ) ∈ ({(s_pos : OnePoint ℝ), (s_neg : OnePoint ℝ)} :
        Set (OnePoint ℝ)) := hpair_eq ▸ Or.inl rfl
    rcases hmem with h1 | h2
    · have := OnePoint.coe_eq_coe.mp h1
      dsimp [r_pos, s_pos] at this; linarith
    · have := OnePoint.coe_eq_coe.mp h2
      dsimp [r_pos, s_neg] at this; linarith
  let θ₀ := ccwLineAngle (Set.range (geodesicLine (hyperbolicAxis hh₁)))
    (Set.range (geodesicLine (hyperbolicAxis hh₂)))
  have hθ₀_mem : θ₀ ∈ angleSpectrumSet psl2zToPSL2R.range := by
    rw [mem_angleSpectrumSet_iff]
    exact ⟨_, mem_axisSet_iff.mpr ⟨g₁, hh₁, hg₁_mem, rfl⟩,
      _, mem_axisSet_iff.mpr ⟨g₂, hh₂, hg₂_mem, rfl⟩,
      hne_axes, ⟨UpperHalfPlane.I, hI₁.1, hI₂.1⟩, rfl⟩
  exact ⟨hdisc, hcof, harith, hcomm_eq, θ₀, hθ₀_mem,
    corollary_infinite_angleMultiplicity_of_isArithmetic psl2zToPSL2R.range hcof harith hθ₀_mem⟩

end Papers.arxiv_1709_08958
