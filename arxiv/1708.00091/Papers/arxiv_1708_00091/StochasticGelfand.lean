module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Arthur J. Parzygnat, "Discrete probabilistic and algebraic
dynamics: a stochastic commutative Gelfand-Naimark Theorem", arXiv:1708.00091
(v2), https://arxiv.org/abs/1708.00091. Original paper copyright (c) 2017 Arthur
J. Parzygnat, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1708_00091.BaireAndBarycenter
public import Papers.arxiv_1708_00091.GelfandDeterministic

/-!
# Stochastic Commutative Gelfand–Naimark Duality

Formalization of Sections 4.4, 4.5 (main theorems and propositions), and 4.6
(`states_arXiv_v2.tex`, lines 4788–5492 and 5626–5822) of
Arthur J. Parzygnat, *"Discrete probabilistic and algebraic dynamics: a stochastic commutative
Gelfand-Naimark Theorem"*, `arXiv:1708.00091v2`.

## Main declarations

* **Section 4.4**: `stochToContinuousMap`,
  `stochToUnitalPosMap`, `stochToUnitalCPHom`, `compHausStochToCCAlgPos`,
  `compHausStochToCCAlgPos_map_delta`, `compHausToCCAlg_comp_cCAlgToCCAlgPos_eq`.
* **Section 4.5**:
  `riesz_markov_kakutani_state`, `riesz_apply_isOpen_eq_sSup`, `riesz_apply_isClosed_eq_sInf`,
  `riesz_outer_eq_inner_of_measurableSet`, `unitalCPHomToStochHom`,
  `existsUnique_stochHom_of_unitalPosMap`, `instFullCompHausStochToCCAlgPos`,
  `instFaithfulCompHausStochToCCAlgPos`, `extremePoints_stateSpace_eq_characterSpace`,
  `closure_convexHull_characterSpace_eq_stateSpace`, `regProbMeasToWeakDual`,
  `existsUnique_stateRepresentingMeas`, `stateRepresentingMeas`,
  `stateSpaceHomeomorphRegProbMeas`, `pullbackStateOfUnitalCPHom`,
  `existsUnique_pullbackStateMeas`, `cCAlgPosToCompHausStochObj`, `stochSpectrumHom`,
  `cCAlgPosToCompHausStoch`.
* **Section 4.6**: `map_evalHomeomorph_eq_stateRepresentingMeas`,
  `evalHomeomorphCompHausStoch`, `stochEvalNatIso`, `stochGelfandNatIso`,
  `stochGelfandNaimark_zigzag_compHausStoch`, `stochGelfandNaimark_zigzag_cCAlgPos`,
  `stochGelfandNaimarkEquiv`, `cCAlgPosOpEquivCompHausStoch`,
  `stochSpectrumHom_starAlgHom_eq_dirac`, `cCAlgToCompHaus_comp_delta_eq`.

## Source correspondence

* `states_arXiv_v2.tex`:
  * Proposition 4.103, Equation (4.104):
    `stochToContinuousMap`, `stochToUnitalPosMap`, `stochToUnitalCPHom`
  * Theorem 4.106: `compHausStochToCCAlgPos`,
    `compHausStochToCCAlgPos_map_delta`, `compHausToCCAlg_comp_cCAlgToCCAlgPos_eq`
  * Theorem 4.112 & Remark (lines 4990–5012): `riesz_markov_kakutani_state`,
    `riesz_apply_isOpen_eq_sSup`, `riesz_apply_isClosed_eq_sInf`,
    `riesz_outer_eq_inner_of_measurableSet`
  * Proposition 4.122, Equation (4.123) (lines 5014–5055): `unitalCPHomToStochHom`,
    `existsUnique_stochHom_of_unitalPosMap`, `instFullCompHausStochToCCAlgPos`,
    `instFaithfulCompHausStochToCCAlgPos`
  * Example 4.129 & Krein–Milman (lines 5185–5199):
    `extremePoints_stateSpace_eq_characterSpace`,
    `closure_convexHull_characterSpace_eq_stateSpace`
  * Theorem 4.134,
    Equation (4.135): `existsUnique_stateRepresentingMeas`,
    `stateRepresentingMeas`, `stateSpaceHomeomorphRegProbMeas`
  * Theorem 4.145,
    Equation (4.146): `pullbackStateOfUnitalCPHom`,
    `existsUnique_pullbackStateMeas`, `stochSpectrumHom`
  * Theorem 4.151: `cCAlgPosToCompHausStochObj`, `cCAlgPosToCompHausStoch`
  * Section 4.6, Theorem 4.162:
    `map_evalHomeomorph_eq_stateRepresentingMeas`, `evalHomeomorphCompHausStoch`,
    `stochEvalNatIso`, `stochGelfandNatIso`, `stochGelfandNaimark_zigzag_compHausStoch`,
    `stochGelfandNaimark_zigzag_cCAlgPos`, `stochGelfandNaimarkEquiv`,
    `cCAlgPosOpEquivCompHausStoch`
  * Deterministic compatibility (lines 5785–5814): `stochSpectrumHom_starAlgHom_eq_dirac`,
    `cCAlgToCompHaus_comp_delta_eq`

-/

@[expose] public section

noncomputable section

open CategoryTheory Filter MeasureTheory Set Topology
open scoped ComplexOrder ENNReal NNReal

namespace Papers.arxiv_1708_00091

universe u

/-! ### Section 4.4: From continuous probability theory to algebra -/

section StochasticToAlgebra

/-- Integration against a continuous stochastic map `μ : X ⟶ Y` sends `φ : C(Y, ℂ)` to a
continuous function `x ↦ ∫ y, φ y ∂(μ x)` on `X` (Proposition 4.103,
Equation (4.104)). -/
def stochToContinuousMap {X Y : CompHausStoch.{u}} (μ : X ⟶ Y) (φ : C(Y, ℂ)) : C(X, ℂ) where
  toFun x := ∫ y, φ y ∂(μ x : Measure Y)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (RegProbMeas.tendsto_iff_forall_integral_tendsto.mp μ.continuous.continuousAt) φ

@[simp]
theorem stochToContinuousMap_apply {X Y : CompHausStoch.{u}} (μ : X ⟶ Y)
    (φ : C(Y, ℂ)) (x : X) :
    stochToContinuousMap μ φ x = ∫ y, φ y ∂(μ x : Measure Y) := rfl

/-- The unital positive map `C^μ : C(Y, ℂ) → C(X, ℂ)` induced by a continuous stochastic map
`μ : X ⟶ Y` (Proposition 4.103). -/
def stochToUnitalPosMap {X Y : CompHausStoch.{u}} (μ : X ⟶ Y) :
    UnitalPosMap C(Y, ℂ) C(X, ℂ) :=
  UnitalPosMap.mk₀
    { toFun := stochToContinuousMap μ
      map_add' φ ψ := ContinuousMap.ext fun x ↦
        integral_add (φ.integrable (μ x : Measure Y)) (ψ.integrable (μ x : Measure Y))
      map_smul' c φ := ContinuousMap.ext fun x ↦ integral_smul c φ }
    (fun φ hφ x ↦ integral_nonneg fun y ↦ hφ y)
    (ContinuousMap.ext fun x ↦ by
      change ∫ y, (1 : C(Y, ℂ)) y ∂(μ x : Measure Y) = 1
      simp [integral_const, Measure.real])

@[simp]
theorem stochToUnitalPosMap_apply {X Y : CompHausStoch.{u}} (μ : X ⟶ Y)
    (φ : C(Y, ℂ)) (x : X) :
    stochToUnitalPosMap μ φ x = ∫ y, φ y ∂(μ x : Measure Y) := rfl

/-- The unital completely positive map `C^μ : C(Y, ℂ) → C(X, ℂ)` induced by a continuous
stochastic map `μ : X ⟶ Y` (Proposition 4.103). -/
def stochToUnitalCPHom {X Y : CompHausStoch.{u}} (μ : X ⟶ Y) :
    UnitalCPHom C(Y, ℂ) C(X, ℂ) :=
  (stochToUnitalPosMap μ).toUnitalCPHom

@[simp]
theorem stochToUnitalCPHom_apply {X Y : CompHausStoch.{u}} (μ : X ⟶ Y)
    (φ : C(Y, ℂ)) (x : X) :
    stochToUnitalCPHom μ φ x = ∫ y, φ y ∂(μ x : Measure Y) := rfl

/-- The contravariant functor `C : CompHausStochᵒᵖ ⥤ cCAlgPos` sending `X ↦ C(X, ℂ)` and
`μ ↦ C^μ` (Theorem 4.106). -/
def compHausStochToCCAlgPos : CompHausStoch.{u}ᵒᵖ ⥤ cCAlgPos.{u} where
  obj X := cCAlgPos.of C(X.unop, ℂ)
  map μ := stochToUnitalCPHom μ.unop
  map_id X := UnitalCPHom.ext fun φ ↦ ContinuousMap.ext fun x ↦ by
    change ∫ y, φ y ∂(RegProbMeas.dirac x : Measure X.unop) = φ x
    rw [RegProbMeas.toMeasure_dirac, integral_dirac]
  map_comp {X Y Z} μ ν := UnitalCPHom.ext fun φ ↦ ContinuousMap.ext fun z ↦ by
    change ∫ x, φ x ∂(((ν.unop ≫ μ.unop) z : RegProbMeas X.unop) : Measure X.unop) =
      ∫ y, (∫ x, φ x ∂(μ.unop y : Measure X.unop)) ∂(ν.unop z : Measure Y.unop)
    rw [CompHausStoch.comp_apply]
    exact RegProbMeas.integral_bind (ν.unop z) μ.unop.toContinuousMap (φ.integrable _)

/-- Carrier unfolding for `compHausStochToCCAlgPos.obj`. -/
theorem compHausStochToCCAlgPos_obj (X : CompHausStoch.{u}ᵒᵖ) :
    (compHausStochToCCAlgPos.obj X : Type u) = C(X.unop, ℂ) := rfl

@[simp]
theorem compHausStochToCCAlgPos_map_apply {X Y : CompHausStoch.{u}ᵒᵖ} (μ : X ⟶ Y)
    (φ : C(X.unop, ℂ)) :
    (compHausStochToCCAlgPos.map μ φ : C(Y.unop, ℂ)) = stochToContinuousMap μ.unop φ := rfl

/-- On deterministic Dirac morphisms, `stochToUnitalCPHom` agrees with precomposition
(Theorem 4.106). -/
theorem compHausStochToCCAlgPos_map_delta {X Y : CompHaus.{u}} (f : X ⟶ Y)
    (φ : C(Y, ℂ)) (x : X) :
    stochToUnitalCPHom (CompHausStoch.deltaFunctor.map f) φ x = φ (f x) := by
  let _ : MeasurableSpace Y := _root_.borel Y
  have _ : BorelSpace Y := ⟨rfl⟩
  change ∫ y, φ y ∂(RegProbMeas.dirac (f x) : Measure Y) = φ (f x)
  rw [RegProbMeas.toMeasure_dirac, integral_dirac]

/-- Commutativity of the deterministic/stochastic `C` functor square
(Theorem 4.106). -/
theorem compHausToCCAlg_comp_cCAlgToCCAlgPos_eq :
    compHausToCCAlg.{u} ⋙ cCAlgToCCAlgPos.{u} =
      CompHausStoch.deltaFunctor.{u}.op ⋙ compHausStochToCCAlgPos.{u} := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
  change cCAlgToCCAlgPos.map (compHausToCCAlg.map f) =
    𝟙 _ ≫ compHausStochToCCAlgPos.map (CompHausStoch.deltaFunctor.op.map f) ≫ 𝟙 _
  rw [Category.comp_id, Category.id_comp]
  refine cCAlgPos.hom_ext fun φ ↦ ContinuousMap.ext fun y ↦ ?_
  exact (compHausStochToCCAlgPos_map_delta f.unop φ y).symm

end StochasticToAlgebra

/-! ### Section 4.5: Riesz–Markov–Kakutani, full faithfulness, and stochastic spectrum -/

section RieszMarkovKakutani

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y]

omit [T2Space Y] [BorelSpace Y] in
private lemma integral_real_eq_re_state {I : TauCeti.stateSpace C(Y, ℂ)} {μ : RegProbMeas Y}
    (hμ : ∀ φ : C(Y, ℂ), ∫ y, φ y ∂(μ : Measure Y) = I.1 φ) (φ : C(Y, ℝ)) :
    ∫ y, φ y ∂(μ : Measure Y) = (I.1 (φ.realToRCLike ℂ)).re := by
  have h := hμ (φ.realToRCLike ℂ)
  have hre : (∫ y, (φ.realToRCLike ℂ) y ∂(μ : Measure Y)).re = ∫ y, φ y ∂(μ : Measure Y) := by
    change (∫ y, (φ y : ℂ) ∂(μ : Measure Y)).re = _
    rw [integral_complex_ofReal, Complex.ofReal_re]
  rw [← hre, h]

/-- **Riesz–Markov–Kakutani Representation Theorem for states** (Theorem 4.112): every state
`I` on `C(Y, ℂ)` is represented by a unique regular Borel probability measure `μ` on `Y`. -/
theorem riesz_markov_kakutani_state (I : TauCeti.stateSpace C(Y, ℂ)) :
    ∃! μ : RegProbMeas Y, ∀ φ : C(Y, ℂ), ∫ y, φ y ∂(μ : Measure Y) = I.1 φ :=
  RegProbMeas.existsUnique_regProbMeas_of_state I

/-- Open-set supremum formula in the Riesz–Markov–Kakutani Representation Theorem
(Theorem 4.112). -/
theorem riesz_apply_isOpen_eq_sSup {I : TauCeti.stateSpace C(Y, ℂ)} {μ : RegProbMeas Y}
    (hμ : ∀ φ : C(Y, ℂ), ∫ y, φ y ∂(μ : Measure Y) = I.1 φ)
    {U : Set Y} (hU : IsOpen U) :
    (μ : Measure Y).real U =
      sSup { r : ℝ | ∃ φ : C(Y, ℝ),
        (∀ y, 0 ≤ φ y ∧ φ y ≤ U.indicator 1 y) ∧ r = (I.1 (φ.realToRCLike ℂ)).re } := by
  have hind_eq : (μ : Measure Y).real U =
      ∫ y, U.indicator (fun _ ↦ (1 : ℝ)) y ∂(μ : Measure Y) := by
    rw [integral_indicator hU.measurableSet]; simp
  have hind_int : Integrable (U.indicator (fun _ ↦ (1 : ℝ))) (μ : Measure Y) :=
    (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator hU.measurableSet
  rw [hind_eq, integral_eq_sSup_continuousMap (μ : Measure Y)
    (lowerSemicontinuous_indicator_one_of_isOpen hU)
    (fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y) hind_int]
  congr 1; ext r
  exact ⟨fun ⟨φ, hφ, hr⟩ ↦ ⟨φ, hφ, hr ▸ integral_real_eq_re_state hμ φ⟩,
    fun ⟨φ, hφ, hr⟩ ↦ ⟨φ, hφ, hr ▸ integral_real_eq_re_state hμ φ⟩⟩

/-- Closed-set infimum formula in the Riesz–Markov–Kakutani Representation Theorem
(Theorem 4.112). -/
theorem riesz_apply_isClosed_eq_sInf {I : TauCeti.stateSpace C(Y, ℂ)} {μ : RegProbMeas Y}
    (hμ : ∀ φ : C(Y, ℂ), ∫ y, φ y ∂(μ : Measure Y) = I.1 φ)
    {K : Set Y} (hK : IsClosed K) :
    (μ : Measure Y).real K =
      sInf { r : ℝ | ∃ φ : C(Y, ℝ),
        (∀ y, K.indicator 1 y ≤ φ y) ∧ r = (I.1 (φ.realToRCLike ℂ)).re } := by
  let T : Set ℝ := { r : ℝ | ∃ φ : C(Y, ℝ),
    (∀ y, K.indicator 1 y ≤ φ y) ∧ r = (I.1 (φ.realToRCLike ℂ)).re }
  have hT_ne : T.Nonempty := ⟨(I.1 ((1 : C(Y, ℝ)).realToRCLike ℂ)).re, 1, fun y ↦ by
    by_cases hy : y ∈ K <;> simp [hy], rfl⟩
  have hT_lb : ∀ r ∈ T, (μ : Measure Y).real K ≤ r := by
    rintro _ ⟨φ, hφ, rfl⟩
    rw [← integral_real_eq_re_state hμ φ]
    have hind_eq : (μ : Measure Y).real K = ∫ y, K.indicator (1 : Y → ℝ) y ∂(μ : Measure Y) := by
      rw [integral_indicator hK.measurableSet]; simp
    have hind_int : Integrable (K.indicator (1 : Y → ℝ)) (μ : Measure Y) :=
      (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator hK.measurableSet
    rw [hind_eq]; exact integral_mono hind_int (φ.integrable _) hφ
  have hT_bdd : BddBelow T := ⟨(μ : Measure Y).real K, hT_lb⟩
  refine le_antisymm (le_csInf hT_ne hT_lb) ?_
  have hcompl : (μ : Measure Y).real Kᶜ = 1 - (μ : Measure Y).real K :=
    probReal_compl_eq_one_sub hK.measurableSet
  have hS_ne : ({ r : ℝ | ∃ ψ : C(Y, ℝ),
      (∀ y, 0 ≤ ψ y ∧ ψ y ≤ Kᶜ.indicator 1 y) ∧ r = (I.1 (ψ.realToRCLike ℂ)).re } :
        Set ℝ).Nonempty :=
    ⟨(I.1 ((0 : C(Y, ℝ)).realToRCLike ℂ)).re, 0,
      fun y ↦ ⟨le_rfl, Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y⟩, rfl⟩
  have hle_compl : (μ : Measure Y).real Kᶜ ≤ 1 - sInf T := by
    rw [riesz_apply_isOpen_eq_sSup hμ hK.isOpen_compl]
    refine csSup_le hS_ne ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    let φ : C(Y, ℝ) := 1 - ψ
    have hφ : ∀ y, K.indicator 1 y ≤ φ y := fun y ↦ by
      change K.indicator (1 : Y → ℝ) y ≤ 1 - ψ y
      by_cases hy : y ∈ K
      · have hψ0 : ψ y = 0 := le_antisymm (by simpa [not_not.mpr hy] using (hψ y).2) (hψ y).1
        simp [hy, hψ0]
      · have hψ1 : ψ y ≤ 1 := by simpa [show y ∈ Kᶜ from hy] using (hψ y).2
        simp [hy, hψ1]
    have hinf_le : sInf T ≤ (I.1 (φ.realToRCLike ℂ)).re := csInf_le hT_bdd ⟨φ, hφ, rfl⟩
    rw [← integral_real_eq_re_state hμ φ] at hinf_le
    rw [← integral_real_eq_re_state hμ ψ]
    have hsub : ∫ y, φ y ∂(μ : Measure Y) = 1 - ∫ y, ψ y ∂(μ : Measure Y) := by
      change ∫ y, ((1 : ℝ) - ψ y) ∂(μ : Measure Y) = _
      rw [integral_sub (integrable_const 1) (ψ.integrable _)]
      simp [integral_const, Measure.real]
    linarith
  linarith

omit [CompactSpace Y] in
/-- Outer and inner approximations of a Borel set `E` by open supersets and closed subsets both
recover `μ.real E` for every regular probability measure `μ` (Theorem 4.112, lines
4973–5012). -/
theorem riesz_outer_eq_inner_of_measurableSet (μ : RegProbMeas Y)
    {E : Set Y} (hE : MeasurableSet E) :
    sInf { (μ : Measure Y).real U | (U : Set Y) (_ : IsOpen U) (_ : E ⊆ U) } =
      (μ : Measure Y).real E ∧
    sSup { (μ : Measure Y).real K | (K : Set Y) (_ : IsClosed K) (_ : K ⊆ E) } =
      (μ : Measure Y).real E := by
  have hexists : ∀ (F : Set Y) (ε : ℝ), 0 < ε →
      ∃ U : Set Y, F ⊆ U ∧ IsOpen U ∧ (μ : Measure Y).real U ≤ (μ : Measure Y).real F + ε := by
    intro F ε hε
    obtain ⟨U, hFU, hU, hU_lt⟩ := F.exists_isOpen_lt_add (μ := (μ : Measure Y))
      (measure_ne_top _ F) (ENNReal.ofReal_pos.mpr hε).ne'
    refine ⟨U, hFU, hU, ?_⟩
    have hle := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ F, ENNReal.ofReal_ne_top⟩) hU_lt.le
    rwa [ENNReal.toReal_add (measure_ne_top _ F) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε.le] at hle
  constructor
  · let S : Set ℝ := { (μ : Measure Y).real U | (U : Set Y) (_ : IsOpen U) (_ : E ⊆ U) }
    have hne : S.Nonempty := ⟨(μ : Measure Y).real Set.univ, Set.univ, isOpen_univ,
      Set.subset_univ E, rfl⟩
    have hlb : ∀ r ∈ S, (μ : Measure Y).real E ≤ r := by
      rintro _ ⟨U, -, hEU, rfl⟩; exact measureReal_mono hEU
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_csInf hne hlb)
    obtain ⟨U, hEU, hU, hU_le⟩ := hexists E ε hε
    exact (csInf_le ⟨(μ : Measure Y).real E, hlb⟩ ⟨U, hU, hEU, rfl⟩).trans hU_le
  · let S : Set ℝ := { (μ : Measure Y).real K | (K : Set Y) (_ : IsClosed K) (_ : K ⊆ E) }
    have hne : S.Nonempty := ⟨0, ∅, isClosed_empty, Set.empty_subset E, by simp⟩
    have hub : ∀ r ∈ S, r ≤ (μ : Measure Y).real E := by
      rintro _ ⟨K, -, hKE, rfl⟩; exact measureReal_mono hKE
    refine le_antisymm (csSup_le hne hub) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨U, hEcU, hU, hU_le⟩ := hexists Eᶜ ε hε
    have hUc_le : (μ : Measure Y).real Uᶜ ≤ sSup S :=
      le_csSup ⟨(μ : Measure Y).real E, hub⟩
        ⟨Uᶜ, hU.isClosed_compl, Set.compl_subset_comm.mp hEcU, rfl⟩
    have hcE := probReal_compl_eq_one_sub (μ := (μ : Measure Y)) hE
    have hcU := probReal_compl_eq_one_sub (μ := (μ : Measure Y)) hU.measurableSet
    linarith

end RieszMarkovKakutani

section FullFaithfulness

/-- Explicit preimage of a `UnitalCPHom C(Y, ℂ) C(X, ℂ)` under `compHausStochToCCAlgPos`,
constructed via Riesz–Markov–Kakutani representation on `ev_x ∘ f`
(Equation (4.123)). -/
def unitalCPHomToStochHom {X Y : CompHausStoch.{u}} (f : UnitalCPHom C(Y, ℂ) C(X, ℂ)) :
    X ⟶ Y where
  toContinuousMap :=
    ((RegProbMeas.regProbMeasHomeomorphStateSpace (Y := Y)).symm :
        C(TauCeti.stateSpace C(Y, ℂ), RegProbMeas Y)).comp
      ⟨fun x ↦ ⟨StrongDual.toWeakDual (LinearMap.mkContinuous
          { toFun φ := f φ x
            map_add' φ ψ := by rw [map_add]; rfl
            map_smul' c φ := by rw [map_smul]; rfl }
          1 fun φ ↦ by
            rw [one_mul]
            exact (ContinuousMap.norm_coe_le_norm (f φ) x).trans (f.norm_apply_le φ)),
          by
            rw [TauCeti.mem_stateSpace_iff_map_one]
            refine ⟨fun φ hφ ↦ f.toUnitalPosMap.map_nonneg hφ x, ?_⟩
            change f 1 x = 1; rw [map_one]; rfl⟩,
        Continuous.subtype_mk (WeakDual.continuous_of_continuous_eval fun φ ↦
          (f φ).continuous) _⟩

@[simp]
theorem integral_unitalCPHomToStochHom {X Y : CompHausStoch.{u}}
    (f : UnitalCPHom C(Y, ℂ) C(X, ℂ)) (x : X) (φ : C(Y, ℂ)) :
    ∫ y, φ y ∂(unitalCPHomToStochHom f x : Measure Y) = f φ x :=
  RegProbMeas.integral_regProbMeasHomeomorphStateSpace_symm _ φ

/-- Every unital positive map `f : C(Y, ℂ) → C(X, ℂ)` is represented by a unique continuous
stochastic map `μ : X ⟶ Y` (Equation (4.123), lines 5014–5055). -/
theorem existsUnique_stochHom_of_unitalPosMap {X Y : CompHausStoch.{u}}
    (f : UnitalPosMap C(Y, ℂ) C(X, ℂ)) :
    ∃! μ : X ⟶ Y, ∀ (x : X) (φ : C(Y, ℂ)), f φ x = ∫ y, φ y ∂(μ x : Measure Y) := by
  refine ⟨unitalCPHomToStochHom f.toUnitalCPHom, fun x φ ↦
      (integral_unitalCPHomToStochHom f.toUnitalCPHom x φ).symm, fun μ hμ ↦ ?_⟩
  refine CompHausStoch.hom_ext fun x ↦
    RegProbMeas.regProbMeasHomeomorphStateSpace.injective ?_
  refine Subtype.ext <| DFunLike.ext _ _ fun φ ↦ ?_
  change ∫ y, φ y ∂(μ x : Measure Y) =
    ∫ y, φ y ∂(unitalCPHomToStochHom f.toUnitalCPHom x : Measure Y)
  rw [integral_unitalCPHomToStochHom]
  exact (hμ x φ).symm

/-- The functor `compHausStochToCCAlgPos` is full (lines 5014–5055). -/
instance instFullCompHausStochToCCAlgPos : compHausStochToCCAlgPos.{u}.Full where
  map_surjective f :=
    ⟨(unitalCPHomToStochHom f).op,
      cCAlgPos.hom_ext fun φ ↦ ContinuousMap.ext fun y ↦
        integral_unitalCPHomToStochHom f y φ⟩

/-- The functor `compHausStochToCCAlgPos` is faithful (lines 5014–5055). -/
instance instFaithfulCompHausStochToCCAlgPos : compHausStochToCCAlgPos.{u}.Faithful where
  map_injective {X Y} μ ν h := by
    refine Quiver.Hom.unop_inj (CompHausStoch.hom_ext fun y ↦
      RegProbMeas.regProbMeasHomeomorphStateSpace.injective ?_)
    refine Subtype.ext <| DFunLike.ext _ _ fun φ ↦ ?_
    have hφ : (compHausStochToCCAlgPos.map μ φ : C(Y.unop, ℂ)) =
        (compHausStochToCCAlgPos.map ν φ : C(Y.unop, ℂ)) :=
      DFunLike.congr_fun (F := UnitalCPHom _ _) h φ
    exact congrArg (fun g : C(Y.unop, ℂ) ↦ g y) hφ

end FullFaithfulness

section KreinMilmanAndStateRepresentation

/-- On a commutative unital $C^*$-algebra `A`, the extreme points of `TauCeti.stateSpace A`
coincide with the character space `WeakDual.characterSpace ℂ A`
(Example 4.129). -/
theorem extremePoints_stateSpace_eq_characterSpace {A : Type*}
    [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    extremePoints ℝ (TauCeti.stateSpace A) =
      (WeakDual.characterSpace ℂ A : Set (WeakDual ℂ A)) := by
  ext φ; exact TauCeti.mem_extremePoints_stateSpace_iff_mem_characterSpace

/-- Krein–Milman theorem for commutative $C^*$-algebras (lines 5185–5199): `TauCeti.stateSpace A`
is the weak-* closure of the convex hull of `WeakDual.characterSpace ℂ A`. -/
theorem closure_convexHull_characterSpace_eq_stateSpace {A : Type*}
    [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    closure (convexHull ℝ (WeakDual.characterSpace ℂ A : Set (WeakDual ℂ A))) =
      TauCeti.stateSpace A := by
  rw [← extremePoints_stateSpace_eq_characterSpace]
  exact TauCeti.closure_convexHull_extremePoints_stateSpace

section StateRepresentingMeasure

section RegProbMeasToWeakDual

variable (A : Type*) [CommCStarAlgebra A]
  [MeasurableSpace (WeakDual.characterSpace ℂ A)] [BorelSpace (WeakDual.characterSpace ℂ A)]

/-- Continuous affine map sending a regular Borel probability measure `μ` on `σ(A)` to the
functional `a ↦ ∫ χ, χ a ∂μ` in `WeakDual ℂ A`. -/
def regProbMeasToWeakDual (μ : RegProbMeas (WeakDual.characterSpace ℂ A)) :
    WeakDual ℂ A :=
  StrongDual.toWeakDual (LinearMap.mkContinuous
    { toFun a := ∫ χ, χ a ∂(μ : Measure (WeakDual.characterSpace ℂ A))
      map_add' a b := by
        have ha : Integrable (fun χ : WeakDual.characterSpace ℂ A ↦ χ a) (μ : Measure _) :=
          (gelfandStarTransform A a).integrable _
        have hb : Integrable (fun χ : WeakDual.characterSpace ℂ A ↦ χ b) (μ : Measure _) :=
          (gelfandStarTransform A b).integrable _
        simpa [map_add] using integral_add ha hb
      map_smul' c a := by
        simpa [map_smul] using integral_smul c (fun χ : WeakDual.characterSpace ℂ A ↦ χ a) }
    1 fun a ↦ by
      rw [one_mul]
      refine (norm_integral_le_of_norm_le_const (.of_forall fun χ ↦
        characterSpace_norm_apply_le χ a)).trans_eq ?_
      simp [Measure.real])

@[simp]
theorem regProbMeasToWeakDual_apply (μ : RegProbMeas (WeakDual.characterSpace ℂ A)) (a : A) :
    regProbMeasToWeakDual A μ a = ∫ χ, χ a ∂(μ : Measure (WeakDual.characterSpace ℂ A)) := rfl

private lemma continuous_regProbMeasToWeakDual :
    Continuous (regProbMeasToWeakDual A) := by
  refine WeakDual.continuous_of_continuous_eval fun a ↦ ?_
  rw [continuous_iff_continuousAt]
  intro μ
  exact (RegProbMeas.tendsto_iff_forall_integral_tendsto.mp continuous_id.continuousAt)
    (gelfandStarTransform A a)

private lemma regular_convexComb {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ₁ μ₂ : RegProbMeas X) (a b : ℝ≥0) :
    (a • (μ₁ : Measure X) + b • (μ₂ : Measure X)).Regular := by
  have _ : (μ₁ : Measure X).InnerRegular :=
    ⟨fun s hs r hr ↦ MeasurableSet.exists_lt_isCompact_of_ne_top hs (measure_ne_top _ s) hr⟩
  have _ : (μ₂ : Measure X).InnerRegular :=
    ⟨fun s hs r hr ↦ MeasurableSet.exists_lt_isCompact_of_ne_top hs (measure_ne_top _ s) hr⟩
  have _ : (a • (μ₁ : Measure X) + b • (μ₂ : Measure X)).InnerRegular := inferInstance
  exact inferInstance

private lemma convex_range_regProbMeasToWeakDual :
    Convex ℝ (Set.range (regProbMeasToWeakDual A)) := by
  rintro _ ⟨μ₁, rfl⟩ _ ⟨μ₂, rfl⟩ t₁ t₂ ht₁ ht₂ hsum
  let a : ℝ≥0 := ⟨t₁, ht₁⟩
  let b : ℝ≥0 := ⟨t₂, ht₂⟩
  let m : Measure (WeakDual.characterSpace ℂ A) := a • (μ₁ : Measure _) + b • (μ₂ : Measure _)
  have hm_prob : IsProbabilityMeasure m := by
    refine ⟨?_⟩
    simp only [m, add_apply, smul_apply, measure_univ]
    rw [← add_smul, show a + b = 1 from Subtype.ext hsum, one_smul]
  refine ⟨⟨m.toProbabilityMeasure, regular_convexComb μ₁ μ₂ a b⟩, DFunLike.ext _ _ fun x ↦ ?_⟩
  change ∫ (χ : WeakDual.characterSpace ℂ A), χ x
      ∂(a • (μ₁ : Measure _) + b • (μ₂ : Measure _)) =
    t₁ • ∫ (χ : WeakDual.characterSpace ℂ A), χ x ∂(μ₁ : Measure _) +
      t₂ • ∫ (χ : WeakDual.characterSpace ℂ A), χ x ∂(μ₂ : Measure _)
  have hx₁ : Integrable (fun χ : WeakDual.characterSpace ℂ A ↦ χ x) (a • (μ₁ : Measure _)) :=
    (gelfandStarTransform A x).integrable _
  have hx₂ : Integrable (fun χ : WeakDual.characterSpace ℂ A ↦ χ x) (b • (μ₂ : Measure _)) :=
    (gelfandStarTransform A x).integrable _
  rw [integral_add_measure hx₁ hx₂, integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  rfl

end RegProbMeasToWeakDual

section StateRepresentingMeasureDecls

variable {A : Type*} [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma regProbMeasToWeakDual_mem_stateSpace
    [MeasurableSpace (WeakDual.characterSpace ℂ A)] [BorelSpace (WeakDual.characterSpace ℂ A)]
    (μ : RegProbMeas (WeakDual.characterSpace ℂ A)) :
    regProbMeasToWeakDual A μ ∈ TauCeti.stateSpace A := by
  rw [TauCeti.mem_stateSpace_iff_map_one]
  refine ⟨fun a ha ↦ integral_nonneg fun χ ↦
      TauCeti.map_nonneg_of_mem_stateSpace (TauCeti.characterSpace_subset_stateSpace χ.2) ha, ?_⟩
  change ∫ (χ : WeakDual.characterSpace ℂ A), χ (1 : A) ∂(μ : Measure _) = 1
  simp [map_one, integral_const, Measure.real]

/-- **State Representation Theorem on the Gelfand Spectrum**
(Theorem 4.134,
Equation (4.135)): every state `ω` on a commutative unital
$C^*$-algebra `A` is represented by a unique regular Borel probability measure `μ` on
`WeakDual.characterSpace ℂ A`. Existence is proved via Krein–Milman, convex combinations of Dirac
measures on characters, and vague compactness of `RegProbMeas (WeakDual.characterSpace ℂ A)`. -/
theorem existsUnique_stateRepresentingMeas (ω : TauCeti.stateSpace A)
    [MeasurableSpace (WeakDual.characterSpace ℂ A)] [BorelSpace (WeakDual.characterSpace ℂ A)] :
    ∃! μ : RegProbMeas (WeakDual.characterSpace ℂ A),
      ∀ a : A, ∫ χ, χ a ∂(μ : Measure (WeakDual.characterSpace ℂ A)) = ω.1 a := by
  have hchar_sub : (WeakDual.characterSpace ℂ A : Set (WeakDual ℂ A)) ⊆
      Set.range (regProbMeasToWeakDual A) := fun χ hχ ↦ by
    refine ⟨RegProbMeas.dirac ⟨χ, hχ⟩, DFunLike.ext _ _ fun a ↦ ?_⟩
    rw [regProbMeasToWeakDual_apply, RegProbMeas.toMeasure_dirac, integral_dirac]
    rfl
  have hclosed : IsClosed (Set.range (regProbMeasToWeakDual A)) :=
    (isCompact_range (continuous_regProbMeasToWeakDual A)).isClosed
  have hstate_sub : TauCeti.stateSpace A ⊆ Set.range (regProbMeasToWeakDual A) := by
    rw [← closure_convexHull_characterSpace_eq_stateSpace]
    exact closure_minimal (convexHull_min hchar_sub (convex_range_regProbMeasToWeakDual A)) hclosed
  obtain ⟨μ, hμ⟩ := hstate_sub ω.2
  refine ⟨μ, fun a ↦ DFunLike.congr_fun hμ a, fun ν hν ↦
    RegProbMeas.regProbMeasHomeomorphStateSpace.injective ?_⟩
  refine Subtype.ext <| DFunLike.ext _ _ fun φ ↦ ?_
  set a : A := (gelfandStarTransform A).symm φ
  have hφ : ∀ χ : WeakDual.characterSpace ℂ A, φ χ = χ a := fun χ ↦
    (DFunLike.congr_fun ((gelfandStarTransform A).apply_symm_apply φ) χ).symm
  change ∫ χ, φ χ ∂(ν : Measure _) = ∫ χ, φ χ ∂(μ : Measure _)
  simp_rw [hφ]
  exact (hν a).trans (DFunLike.congr_fun hμ a).symm

/-- The unique regular Borel probability measure on `WeakDual.characterSpace ℂ A` representing a
state `ω : TauCeti.stateSpace A` (Theorem 4.134). -/
def stateRepresentingMeas (ω : TauCeti.stateSpace A)
    [MeasurableSpace (WeakDual.characterSpace ℂ A)] [BorelSpace (WeakDual.characterSpace ℂ A)] :
    RegProbMeas (WeakDual.characterSpace ℂ A) :=
  (existsUnique_stateRepresentingMeas ω).choose

@[simp]
theorem integral_stateRepresentingMeas (ω : TauCeti.stateSpace A)
    [MeasurableSpace (WeakDual.characterSpace ℂ A)] [BorelSpace (WeakDual.characterSpace ℂ A)]
    (a : A) :
    ∫ χ, χ a ∂(stateRepresentingMeas ω : Measure (WeakDual.characterSpace ℂ A)) = ω.1 a :=
  (existsUnique_stateRepresentingMeas ω).choose_spec.1 a

/-- Uniqueness criterion for `stateRepresentingMeas`. -/
theorem stateRepresentingMeas_unique (ω : TauCeti.stateSpace A)
    [MeasurableSpace (WeakDual.characterSpace ℂ A)] [BorelSpace (WeakDual.characterSpace ℂ A)]
    {μ : RegProbMeas (WeakDual.characterSpace ℂ A)}
    (hμ : ∀ a : A, ∫ χ, χ a ∂(μ : Measure (WeakDual.characterSpace ℂ A)) = ω.1 a) :
    μ = stateRepresentingMeas ω :=
  (existsUnique_stateRepresentingMeas ω).choose_spec.2 μ hμ

end StateRepresentingMeasureDecls

section StateSpaceHomeomorph

variable (A : Type*) [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [MeasurableSpace (WeakDual.characterSpace ℂ A)] [BorelSpace (WeakDual.characterSpace ℂ A)]

/-- Canonical homeomorphism between `TauCeti.stateSpace A` and
`RegProbMeas (WeakDual.characterSpace ℂ A)` (Theorem 4.134). -/
def stateSpaceHomeomorphRegProbMeas :
    TauCeti.stateSpace A ≃ₜ RegProbMeas (WeakDual.characterSpace ℂ A) where
  toFun ω := stateRepresentingMeas ω
  invFun μ := ⟨regProbMeasToWeakDual A μ, by exact regProbMeasToWeakDual_mem_stateSpace μ⟩
  left_inv ω := Subtype.ext <| DFunLike.ext _ _ fun a ↦ integral_stateRepresentingMeas ω a
  right_inv μ := (stateRepresentingMeas_unique _ fun _ ↦ rfl).symm
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro ω
    change Tendsto (fun ξ ↦ stateRepresentingMeas ξ) (𝓝 ω) (𝓝 (stateRepresentingMeas ω))
    rw [RegProbMeas.tendsto_iff_forall_integral_tendsto]
    intro φ
    set a : A := (gelfandStarTransform A).symm φ
    have hφ : ∀ χ : WeakDual.characterSpace ℂ A, φ χ = χ a := fun χ ↦
      (DFunLike.congr_fun ((gelfandStarTransform A).apply_symm_apply φ) χ).symm
    simp_rw [hφ, integral_stateRepresentingMeas]
    exact ((WeakDual.eval_continuous a).comp continuous_subtype_val).continuousAt
  continuous_invFun := by exact Continuous.subtype_mk (continuous_regProbMeasToWeakDual A) _

@[simp]
theorem stateSpaceHomeomorphRegProbMeas_apply (ω : TauCeti.stateSpace A) :
    stateSpaceHomeomorphRegProbMeas A ω = stateRepresentingMeas ω := rfl

@[simp]
theorem stateSpaceHomeomorphRegProbMeas_symm_apply
    (μ : RegProbMeas (WeakDual.characterSpace ℂ A)) (a : A) :
    ((stateSpaceHomeomorphRegProbMeas A).symm μ).1 a =
      ∫ χ, χ a ∂(μ : Measure (WeakDual.characterSpace ℂ A)) := rfl

end StateSpaceHomeomorph

end StateRepresentingMeasure

end KreinMilmanAndStateRepresentation

section StochasticSpectrumFunctor

/-- Pullback of a character `χ ∈ σ(A)` along a unital completely positive map `f : B → A` yields a
state `χ ∘ f` on `B` (Theorem 4.145). -/
def pullbackStateOfUnitalCPHom {B A : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (f : UnitalCPHom B A) (χ : WeakDual.characterSpace ℂ A) :
    TauCeti.stateSpace B :=
  ⟨StrongDual.toWeakDual ((WeakDual.toStrongDual χ.1).comp
      (LinearMap.mkContinuous f.toLinearMap 1 fun b ↦ by
        rw [one_mul]; exact f.norm_apply_le b)),
    by
      rw [TauCeti.mem_stateSpace_iff_map_one]
      refine ⟨fun b hb ↦ TauCeti.map_nonneg_of_mem_stateSpace
          (TauCeti.characterSpace_subset_stateSpace χ.2) (f.toUnitalPosMap.map_nonneg hb), ?_⟩
      change χ (f 1) = 1; rw [map_one, map_one]⟩

@[simp]
theorem pullbackStateOfUnitalCPHom_apply {B A : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (f : UnitalCPHom B A) (χ : WeakDual.characterSpace ℂ A) (b : B) :
    (pullbackStateOfUnitalCPHom f χ).1 b = χ (f b) := rfl

/-- For a unital positive map `f : B → A` between commutative $C^*$-algebras and any character
`χ ∈ σ(A)`, there exists a unique regular Borel probability measure `μ` on `σ(B)` representing
`χ ∘ f` (Theorem 4.145,
Equation (4.146)). -/
theorem existsUnique_pullbackStateMeas {B A : Type*}
    [CommCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (f : UnitalPosMap B A) (χ : WeakDual.characterSpace ℂ A)
    [MeasurableSpace (WeakDual.characterSpace ℂ B)]
    [BorelSpace (WeakDual.characterSpace ℂ B)] :
    ∃! μ : RegProbMeas (WeakDual.characterSpace ℂ B),
      ∀ b : B, ∫ ψ, ψ b ∂(μ : Measure (WeakDual.characterSpace ℂ B)) = χ (f b) :=
  existsUnique_stateRepresentingMeas (pullbackStateOfUnitalCPHom f.toUnitalCPHom χ)

/-- Unital completely positive form of `existsUnique_pullbackStateMeas`
(Theorem 4.145). -/
theorem existsUnique_pullbackStateMeas_cp {B A : Type*}
    [CommCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (f : UnitalCPHom B A) (χ : WeakDual.characterSpace ℂ A)
    [MeasurableSpace (WeakDual.characterSpace ℂ B)]
    [BorelSpace (WeakDual.characterSpace ℂ B)] :
    ∃! μ : RegProbMeas (WeakDual.characterSpace ℂ B),
      ∀ b : B, ∫ ψ, ψ b ∂(μ : Measure (WeakDual.characterSpace ℂ B)) = χ (f b) :=
  existsUnique_stateRepresentingMeas (pullbackStateOfUnitalCPHom f χ)

/-- Object action of the stochastic spectrum functor `σ : cCAlgPosᵒᵖ ⥤ CompHausStoch`, defined as
`deltaObj (CompHaus.of (WeakDual.characterSpace ℂ A))` so that it matches
`cCAlgToCompHaus ⋙ CompHausStoch.deltaFunctor` definitionally (Theorem 4.151). -/
abbrev cCAlgPosToCompHausStochObj (A : cCAlgPos.{u}) : CompHausStoch.{u} :=
  CompHausStoch.deltaObj (CompHaus.of (WeakDual.characterSpace ℂ A))

/-- Carrier unfolding for `cCAlgPosToCompHausStochObj`. -/
theorem cCAlgPosToCompHausStochObj_carrier (A : cCAlgPos.{u}) :
    (cCAlgPosToCompHausStochObj A : Type u) = WeakDual.characterSpace ℂ A := rfl

/-- Morphism action `σ^f : σ(A) ⇝ σ(B)` of the stochastic spectrum functor on a morphism
`f : B ⟶ A` in `cCAlgPos`, sending `χ ↦ stateRepresentingMeas (χ ∘ f)`
(Theorem 4.145, Equation (4.146)). -/
def stochSpectrumHom {B A : cCAlgPos.{u}} (f : B ⟶ A) :
    cCAlgPosToCompHausStochObj A ⟶ cCAlgPosToCompHausStochObj B :=
  let _ : MeasurableSpace (WeakDual.characterSpace ℂ B) :=
    _root_.borel (WeakDual.characterSpace ℂ B)
  have _ : BorelSpace (WeakDual.characterSpace ℂ B) := ⟨rfl⟩
  let g : C(WeakDual.characterSpace ℂ A, RegProbMeas (WeakDual.characterSpace ℂ B)) :=
    { toFun χ := stateRepresentingMeas (pullbackStateOfUnitalCPHom f χ)
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro χ
        change Tendsto (fun ξ ↦ stateRepresentingMeas (pullbackStateOfUnitalCPHom f ξ))
          (𝓝 χ) (𝓝 (stateRepresentingMeas (pullbackStateOfUnitalCPHom f χ)))
        rw [RegProbMeas.tendsto_iff_forall_integral_tendsto]
        intro φ
        set b : B := (gelfandStarTransform B).symm φ
        have hφ : ∀ ψ : WeakDual.characterSpace ℂ B, φ ψ = ψ b := fun ψ ↦
          (DFunLike.congr_fun ((gelfandStarTransform B).apply_symm_apply φ) ψ).symm
        simp_rw [hφ, integral_stateRepresentingMeas, pullbackStateOfUnitalCPHom_apply]
        exact ((WeakDual.eval_continuous (f b)).comp continuous_subtype_val).continuousAt }
  ⟨g⟩

/-- Pointwise formula for `stochSpectrumHom`. -/
theorem stochSpectrumHom_apply {B A : cCAlgPos.{u}} (f : B ⟶ A)
    (χ : WeakDual.characterSpace ℂ A) :
    let _ : MeasurableSpace (WeakDual.characterSpace ℂ B) :=
      _root_.borel (WeakDual.characterSpace ℂ B)
    have _ : BorelSpace (WeakDual.characterSpace ℂ B) := ⟨rfl⟩
    (stochSpectrumHom f χ : RegProbMeas (WeakDual.characterSpace ℂ B)) =
      stateRepresentingMeas (pullbackStateOfUnitalCPHom f χ) := rfl

@[simp]
theorem integral_stochSpectrumHom {B A : cCAlgPos.{u}} (f : B ⟶ A)
    (χ : WeakDual.characterSpace ℂ A) (b : B) :
    ∫ (ψ : WeakDual.characterSpace ℂ B), ψ b
      ∂(RegProbMeas.toMeasure (stochSpectrumHom f χ)) = χ (f b) := by
  let _ : MeasurableSpace (WeakDual.characterSpace ℂ B) :=
    _root_.borel (WeakDual.characterSpace ℂ B)
  have _ : BorelSpace (WeakDual.characterSpace ℂ B) := ⟨rfl⟩
  exact integral_stateRepresentingMeas (pullbackStateOfUnitalCPHom f χ) b

/-- The **stochastic spectrum functor** `σ : cCAlgPosᵒᵖ ⥤ CompHausStoch`
(Theorem 4.151). -/
def cCAlgPosToCompHausStoch : cCAlgPos.{u}ᵒᵖ ⥤ CompHausStoch.{u} where
  obj A := cCAlgPosToCompHausStochObj A.unop
  map f := stochSpectrumHom f.unop
  map_id A := by
    let _ : MeasurableSpace (WeakDual.characterSpace ℂ A.unop) :=
      _root_.borel (WeakDual.characterSpace ℂ A.unop)
    have _ : BorelSpace (WeakDual.characterSpace ℂ A.unop) := ⟨rfl⟩
    refine CompHausStoch.hom_ext fun χ ↦ ?_
    let χ' : WeakDual.characterSpace ℂ A.unop := χ
    change stateRepresentingMeas (pullbackStateOfUnitalCPHom (𝟙 A.unop) χ') =
      RegProbMeas.dirac χ'
    refine (stateRepresentingMeas_unique (pullbackStateOfUnitalCPHom (𝟙 A.unop) χ') fun a ↦ ?_).symm
    rw [RegProbMeas.toMeasure_dirac, integral_dirac]
    rfl
  map_comp {A B C} f g := by
    let _ : MeasurableSpace (WeakDual.characterSpace ℂ B.unop) :=
      _root_.borel (WeakDual.characterSpace ℂ B.unop)
    have _ : BorelSpace (WeakDual.characterSpace ℂ B.unop) := ⟨rfl⟩
    let _ : MeasurableSpace (WeakDual.characterSpace ℂ C.unop) :=
      _root_.borel (WeakDual.characterSpace ℂ C.unop)
    have _ : BorelSpace (WeakDual.characterSpace ℂ C.unop) := ⟨rfl⟩
    refine CompHausStoch.hom_ext fun χ ↦ ?_
    let χ' : WeakDual.characterSpace ℂ A.unop := χ
    let μf : RegProbMeas (WeakDual.characterSpace ℂ B.unop) := stochSpectrumHom f.unop χ'
    let νg : C(WeakDual.characterSpace ℂ B.unop, RegProbMeas (WeakDual.characterSpace ℂ C.unop)) :=
      (stochSpectrumHom g.unop).toContinuousMap
    change stateRepresentingMeas (pullbackStateOfUnitalCPHom (g.unop ≫ f.unop) χ') = μf.bind νg
    refine (stateRepresentingMeas_unique (pullbackStateOfUnitalCPHom (g.unop ≫ f.unop) χ')
      fun c ↦ ?_).symm
    rw [RegProbMeas.integral_bind μf νg (f := fun φ : WeakDual.characterSpace ℂ C.unop ↦ φ c)
      ((gelfandStarTransform C.unop c).integrable _)]
    have hinner : ∀ ψ : WeakDual.characterSpace ℂ B.unop,
        ∫ (φ : WeakDual.characterSpace ℂ C.unop), φ c ∂(νg ψ : Measure _) = ψ (g.unop c) :=
      fun ψ ↦ integral_stochSpectrumHom g.unop ψ c
    simp_rw [hinner]
    exact integral_stochSpectrumHom f.unop χ' (g.unop c)

/-- Carrier unfolding for `cCAlgPosToCompHausStoch.obj`. -/
theorem cCAlgPosToCompHausStoch_obj (A : cCAlgPos.{u}ᵒᵖ) :
    (cCAlgPosToCompHausStoch.obj A : Type u) = WeakDual.characterSpace ℂ A.unop := rfl

@[simp]
theorem cCAlgPosToCompHausStoch_map_apply {A B : cCAlgPos.{u}ᵒᵖ} (f : A ⟶ B)
    (χ : WeakDual.characterSpace ℂ A.unop) :
    cCAlgPosToCompHausStoch.map f χ = stochSpectrumHom f.unop χ := rfl

end StochasticSpectrumFunctor

/-! ### Section 4.6: The stochastic commutative Gelfand–Naimark Theorem -/

section StochasticGelfandNaimark

/-- Pushforward relation between the Riesz–Markov–Kakutani measure `ν` on `X` and the
state-representing measure `μ` on `σ(C(X, ℂ))` along the evaluation homeomorphism
`h_X : X ≃ₜ σ(C(X, ℂ))` (lines 5629–5648). -/
theorem map_evalHomeomorph_eq_stateRepresentingMeas {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    (ω : TauCeti.stateSpace C(X, ℂ))
    [MeasurableSpace (WeakDual.characterSpace ℂ C(X, ℂ))]
    [BorelSpace (WeakDual.characterSpace ℂ C(X, ℂ))] :
    let hX : X ≃ₜ WeakDual.characterSpace ℂ C(X, ℂ) := WeakDual.CharacterSpace.homeoEval X ℂ
    let ν : RegProbMeas X := RegProbMeas.regProbMeasHomeomorphStateSpace.symm ω
    RegProbMeas.map (hX : C(X, WeakDual.characterSpace ℂ C(X, ℂ))) ν =
        stateRepresentingMeas ω ∧
      RegProbMeas.map (hX.symm : C(WeakDual.characterSpace ℂ C(X, ℂ), X))
        (stateRepresentingMeas ω) = ν := by
  intro hX ν
  have h1 : RegProbMeas.map (hX : C(X, WeakDual.characterSpace ℂ C(X, ℂ))) ν =
      stateRepresentingMeas ω := by
    refine stateRepresentingMeas_unique ω fun φ ↦ ?_
    rw [RegProbMeas.integral_map (hX : C(X, WeakDual.characterSpace ℂ C(X, ℂ))) ν
      (g := fun χ : WeakDual.characterSpace ℂ C(X, ℂ) ↦ χ φ)
      (gelfandStarTransform C(X, ℂ) φ).continuous.aestronglyMeasurable]
    exact RegProbMeas.integral_regProbMeasHomeomorphStateSpace_symm ω φ
  refine ⟨h1, ?_⟩
  rw [← h1, ← RegProbMeas.map_comp]
  have hcomp :
      (hX.symm : C(WeakDual.characterSpace ℂ C(X, ℂ), X)).comp
        (hX : C(X, WeakDual.characterSpace ℂ C(X, ℂ))) = ContinuousMap.id X :=
    ContinuousMap.ext fun x ↦ hX.symm_apply_apply x
  rw [hcomp, RegProbMeas.map_id]

/-- The canonical evaluation homeomorphism `h_X : X ≃ₜ σ(C(X, ℂ))` for an object
`X : CompHausStoch`, preserving the bundled Borel structure on `X` (Theorem 4.162). -/
def evalHomeomorphCompHausStoch (X : CompHausStoch.{u}) :
    X ≃ₜ cCAlgPosToCompHausStochObj (cCAlgPos.of C(X, ℂ)) :=
  WeakDual.CharacterSpace.homeoEval X ℂ

@[simp]
theorem evalHomeomorphCompHausStoch_apply (X : CompHausStoch.{u}) (x : X) :
    evalHomeomorphCompHausStoch X x = WeakDual.CharacterSpace.homeoEval X ℂ x := rfl

private lemma dirac_bind_eq {X Y : CompHausStoch.{u}} (ν : X ⟶ Y) (x : X) :
    (RegProbMeas.dirac x).bind ν.toContinuousMap = ν x := by
  refine RegProbMeas.ext fun E _ ↦ ?_
  rw [RegProbMeas.toMeasure_bind, RegProbMeas.toMeasure_dirac]
  have hmeas : Measurable fun y : X ↦ (ν.toContinuousMap y : Measure Y) :=
    Measure.measurable_of_measurable_coe _ fun s hs ↦ ν.measurable_eval_ennreal hs
  rw [Measure.dirac_bind hmeas x]
  rfl

/-- Natural isomorphism `h : 𝟭 CompHausStoch ≅ C.rightOp ⋙ σ` (Theorem 4.162,
part i). -/
def stochEvalNatIso :
    𝟭 CompHausStoch.{u} ≅
      compHausStochToCCAlgPos.{u}.rightOp ⋙ cCAlgPosToCompHausStoch.{u} :=
  NatIso.ofComponents
    (fun X ↦
      let hX := evalHomeomorphCompHausStoch X
      let f : C(X, cCAlgPosToCompHausStochObj (cCAlgPos.of C(X, ℂ))) := hX
      let g : C(cCAlgPosToCompHausStochObj (cCAlgPos.of C(X, ℂ)), X) := hX.symm
      { hom := CompHausStoch.diracStoch f
        inv := CompHausStoch.diracStoch g
        hom_inv_id := by
          change CompHausStoch.Hom.comp (CompHausStoch.diracStoch g)
            (CompHausStoch.diracStoch f) = 𝟙 X
          rw [CompHausStoch.diracStoch_comp,
            show g.comp f = ContinuousMap.id X from ContinuousMap.ext fun x ↦ hX.symm_apply_apply x]
          rfl
        inv_hom_id := by
          change CompHausStoch.Hom.comp (CompHausStoch.diracStoch f)
            (CompHausStoch.diracStoch g) = 𝟙 (cCAlgPosToCompHausStochObj (cCAlgPos.of C(X, ℂ)))
          rw [CompHausStoch.diracStoch_comp,
            show f.comp g = ContinuousMap.id _ from ContinuousMap.ext fun χ ↦ hX.apply_symm_apply χ]
          rfl })
    (fun {X Y} μ ↦ by
      let _ : MeasurableSpace (WeakDual.characterSpace ℂ C(Y, ℂ)) :=
        _root_.borel (WeakDual.characterSpace ℂ C(Y, ℂ))
      have _ : BorelSpace (WeakDual.characterSpace ℂ C(Y, ℂ)) := ⟨rfl⟩
      let fX : C(X, cCAlgPosToCompHausStochObj (cCAlgPos.of C(X, ℂ))) :=
        evalHomeomorphCompHausStoch X
      let fY : C(Y, cCAlgPosToCompHausStochObj (cCAlgPos.of C(Y, ℂ))) :=
        evalHomeomorphCompHausStoch Y
      let σμ : cCAlgPosToCompHausStochObj (cCAlgPos.of C(X, ℂ)) ⟶
          cCAlgPosToCompHausStochObj (cCAlgPos.of C(Y, ℂ)) :=
        stochSpectrumHom (B := cCAlgPos.of C(Y, ℂ)) (A := cCAlgPos.of C(X, ℂ))
          (stochToUnitalCPHom μ)
      refine CompHausStoch.hom_ext fun x ↦ ?_
      change (μ ≫ CompHausStoch.diracStoch fY) x = (CompHausStoch.diracStoch fX ≫ σμ) x
      have hrhs : (CompHausStoch.diracStoch fX ≫ σμ) x = σμ (fX x) := by
        rw [CompHausStoch.comp_apply, CompHausStoch.diracStoch_apply]
        exact dirac_bind_eq σμ (fX x)
      rw [hrhs]
      let hY : C(Y, WeakDual.characterSpace ℂ C(Y, ℂ)) := WeakDual.CharacterSpace.homeoEval Y ℂ
      change RegProbMeas.map hY (μ x) =
        stateRepresentingMeas (pullbackStateOfUnitalCPHom (stochToUnitalCPHom μ)
          (WeakDual.CharacterSpace.homeoEval X ℂ x))
      refine stateRepresentingMeas_unique _ fun φ ↦ ?_
      rw [RegProbMeas.integral_map hY (μ x)
        (g := fun χ : WeakDual.characterSpace ℂ C(Y, ℂ) ↦ χ φ)
        (gelfandStarTransform C(Y, ℂ) φ).continuous.aestronglyMeasurable]
      rfl)

/-- Component formula for `stochEvalNatIso.hom`. -/
theorem stochEvalNatIso_hom_app_apply (X : CompHausStoch.{u}) (x : X) :
    stochEvalNatIso.hom.app X x = RegProbMeas.dirac (evalHomeomorphCompHausStoch X x) := rfl

/-- Natural isomorphism `Γ : 𝟭 cCAlgPos ≅ σ.rightOp ⋙ C` (Theorem 4.162,
part ii). -/
def stochGelfandNatIso :
    𝟭 cCAlgPos.{u} ≅
      cCAlgPosToCompHausStoch.{u}.rightOp ⋙ compHausStochToCCAlgPos.{u} :=
  NatIso.ofComponents
    (fun A ↦
      { hom := starAlgHomToUnitalCPHom (gelfandStarTransform A).toStarAlgHom
        inv := starAlgHomToUnitalCPHom (gelfandStarTransform A).symm.toStarAlgHom
        hom_inv_id := cCAlgPos.hom_ext fun a ↦ (gelfandStarTransform A).symm_apply_apply a
        inv_hom_id := cCAlgPos.hom_ext fun φ ↦ (gelfandStarTransform A).apply_symm_apply φ })
    (fun {B A} f ↦ by
      refine cCAlgPos.hom_ext fun b ↦ ContinuousMap.ext fun χ ↦ ?_
      let χ' : WeakDual.characterSpace ℂ A := χ
      change χ' (f b) = ∫ (ψ : WeakDual.characterSpace ℂ B), ψ b
        ∂(RegProbMeas.toMeasure (stochSpectrumHom f χ'))
      exact (integral_stochSpectrumHom f χ' b).symm)

/-- Component formula for `stochGelfandNatIso.hom`. -/
theorem stochGelfandNatIso_hom_app_apply (A : cCAlgPos.{u}) (a : A) :
    (stochGelfandNatIso.hom.app A a : C(WeakDual.characterSpace ℂ A, ℂ)) =
      gelfandStarTransform A a := rfl

/-- First stochastic Gelfand–Naimark zig-zag identity (Theorem 4.162):
`C(h_X) ∘ Γ_{C(X)} = id_{C(X)}`. -/
theorem stochGelfandNaimark_zigzag_compHausStoch (X : CompHausStoch.{u}) :
    stochGelfandNatIso.hom.app (compHausStochToCCAlgPos.obj (Opposite.op X)) ≫
      compHausStochToCCAlgPos.map (stochEvalNatIso.hom.app X).op =
        𝟙 (compHausStochToCCAlgPos.obj (Opposite.op X)) := by
  let _ : MeasurableSpace (WeakDual.characterSpace ℂ C(X, ℂ)) :=
    _root_.borel (WeakDual.characterSpace ℂ C(X, ℂ))
  have _ : BorelSpace (WeakDual.characterSpace ℂ C(X, ℂ)) := ⟨rfl⟩
  refine cCAlgPos.hom_ext fun φ ↦ ?_
  let φ' : C(X, ℂ) := φ
  refine ContinuousMap.ext fun x ↦ ?_
  change ∫ (χ : WeakDual.characterSpace ℂ C(X, ℂ)), (gelfandStarTransform C(X, ℂ) φ') χ
      ∂(RegProbMeas.dirac (WeakDual.CharacterSpace.homeoEval X ℂ x) : Measure _) = φ' x
  rw [RegProbMeas.toMeasure_dirac, integral_dirac]
  rfl

/-- Second stochastic Gelfand–Naimark zig-zag identity (Theorem 4.162):
`σ(Γ_A) ∘ h_{σ(A)} = id_{σ(A)}`. -/
theorem stochGelfandNaimark_zigzag_cCAlgPos (A : cCAlgPos.{u}) :
    stochEvalNatIso.hom.app (cCAlgPosToCompHausStoch.obj (Opposite.op A)) ≫
      cCAlgPosToCompHausStoch.map (stochGelfandNatIso.hom.app A).op =
        𝟙 (cCAlgPosToCompHausStoch.obj (Opposite.op A)) := by
  let _ : MeasurableSpace (WeakDual.characterSpace ℂ A) :=
    _root_.borel (WeakDual.characterSpace ℂ A)
  have _ : BorelSpace (WeakDual.characterSpace ℂ A) := ⟨rfl⟩
  refine CompHausStoch.hom_ext fun χ ↦ ?_
  let σΓ : cCAlgPosToCompHausStochObj (cCAlgPos.of C(cCAlgPosToCompHausStochObj A, ℂ)) ⟶
      cCAlgPosToCompHausStochObj A :=
    stochSpectrumHom (stochGelfandNatIso.hom.app A)
  let hχ := evalHomeomorphCompHausStoch (cCAlgPosToCompHausStochObj A) χ
  change (RegProbMeas.dirac hχ).bind σΓ.toContinuousMap = RegProbMeas.dirac χ
  rw [dirac_bind_eq σΓ hχ]
  let χ' : WeakDual.characterSpace ℂ A := χ
  change stateRepresentingMeas
      (pullbackStateOfUnitalCPHom (B := A) (A := C(WeakDual.characterSpace ℂ A, ℂ))
        (stochGelfandNatIso.hom.app A)
        (WeakDual.CharacterSpace.homeoEval (WeakDual.characterSpace ℂ A) ℂ χ')) =
    RegProbMeas.dirac χ'
  refine (stateRepresentingMeas_unique _ fun a ↦ ?_).symm
  rw [RegProbMeas.toMeasure_dirac, integral_dirac]
  rfl

/-- **Stochastic Commutative Gelfand–Naimark Theorem** (Theorem 4.162):
the functors `C : CompHausStoch ⥤ cCAlgPosᵒᵖ` and `σ : cCAlgPosᵒᵖ ⥤ CompHausStoch` form an
adjoint equivalence of categories. -/
def stochGelfandNaimarkEquiv : CompHausStoch.{u} ≌ cCAlgPos.{u}ᵒᵖ where
  functor := compHausStochToCCAlgPos.{u}.rightOp
  inverse := cCAlgPosToCompHausStoch.{u}
  unitIso := stochEvalNatIso.{u}
  counitIso :=
    NatIso.ofComponents
      (fun A ↦ (stochGelfandNatIso.{u}.app A.unop).op)
      (fun {A B} f ↦ by
        refine Quiver.Hom.unop_inj ?_
        exact (stochGelfandNatIso.{u}.hom.naturality f.unop).symm)
  functor_unitIso_comp X := by
    refine Quiver.Hom.unop_inj ?_
    exact stochGelfandNaimark_zigzag_compHausStoch X

/-- Dual form of the stochastic commutative Gelfand–Naimark equivalence
`cCAlgPosᵒᵖ ≌ CompHausStoch` (Theorem 4.162). -/
def cCAlgPosOpEquivCompHausStoch : cCAlgPos.{u}ᵒᵖ ≌ CompHausStoch.{u} :=
  stochGelfandNaimarkEquiv.symm

/-- On a unital $*$-homomorphism `f : B →⋆ₐ[ℂ] A`, the stochastic spectrum map assigns to each
character `χ ∈ σ(A)` the Dirac point mass at `χ ∘ f` (lines 5785–5814). -/
theorem stochSpectrumHom_starAlgHom_eq_dirac {B A : cCAlgPos.{u}}
    (f : B →⋆ₐ[ℂ] A) (χ : WeakDual.characterSpace ℂ A) :
    stochSpectrumHom (B := B) (A := A) (starAlgHomToUnitalCPHom f) χ =
      RegProbMeas.dirac (Y := cCAlgPosToCompHausStochObj B)
        (characterSpaceCompContinuous f χ) := by
  let _ : MeasurableSpace (WeakDual.characterSpace ℂ B) :=
    _root_.borel (WeakDual.characterSpace ℂ B)
  have _ : BorelSpace (WeakDual.characterSpace ℂ B) := ⟨rfl⟩
  change stateRepresentingMeas (pullbackStateOfUnitalCPHom (starAlgHomToUnitalCPHom f) χ) =
    RegProbMeas.dirac (characterSpaceCompContinuous f χ)
  refine (stateRepresentingMeas_unique _ fun b ↦ ?_).symm
  rw [RegProbMeas.toMeasure_dirac, integral_dirac]
  rfl

/-- Commutativity of the deterministic/stochastic spectrum functor square (lines 5785–5814):
`cCAlgToCompHaus ⋙ CompHausStoch.deltaFunctor = cCAlgToCCAlgPos.op ⋙ cCAlgPosToCompHausStoch`. -/
theorem cCAlgToCompHaus_comp_delta_eq :
    cCAlgToCompHaus.{u} ⋙ CompHausStoch.deltaFunctor.{u} =
      cCAlgToCCAlgPos.{u}.op ⋙ cCAlgPosToCompHausStoch.{u} := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun A B f ↦ ?_
  change CompHausStoch.deltaFunctor.map (cCAlgToCompHaus.map f) =
    𝟙 _ ≫ cCAlgPosToCompHausStoch.map (cCAlgToCCAlgPos.op.map f) ≫ 𝟙 _
  rw [Category.comp_id, Category.id_comp]
  refine CompHausStoch.hom_ext fun χ ↦ ?_
  exact (stochSpectrumHom_starAlgHom_eq_dirac (B := cCAlgPos.of B.unop)
    (A := cCAlgPos.of A.unop) f.unop χ).symm

end StochasticGelfandNaimark

end Papers.arxiv_1708_00091
