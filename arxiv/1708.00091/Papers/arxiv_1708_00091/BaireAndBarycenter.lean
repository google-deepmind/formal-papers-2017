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

public import PaperLib.Analysis.FunctionSpace.RadonBaire
public import Papers.arxiv_1708_00091.CompHausStoch

/-!
# Categorical Probability, Barycenters, and the Baire Approach

Formalization of Sections 5.2–5.3 ("Categorical probability theory" and "The Baire approach",
lines 5960–6224) of Arthur J. Parzygnat, *"Discrete probabilistic and algebraic dynamics: a
stochastic commutative Gelfand-Naimark Theorem"*, `arXiv:1708.00091v2`.

## Main declarations

* `RegProbMeas.instMeasurableSpace`, `RegProbMeas.instBorelSpace`: the Borel σ-algebra on
  `RegProbMeas Y` induced by the vague topology.
* `RegProbMeas.map`, `RegProbMeas.toMeasure_map`, `RegProbMeas.continuous_map`,
  `RegProbMeas.map_id`, `RegProbMeas.map_dirac`, `RegProbMeas.map_comp`: functorial pushforward of
  regular Borel probability measures along continuous maps.
* `RegProbMeas.barycenter`, `RegProbMeas.toMeasure_barycenter`,
  `RegProbMeas.barycenter_apply_ennreal`, `RegProbMeas.barycenter_apply_real`,
  `RegProbMeas.integral_barycenter`, `RegProbMeas.map_barycenter`, `RegProbMeas.barycenter_dirac`,
  `RegProbMeas.barycenter_map_dirac`, `RegProbMeas.barycenter_barycenter`: the barycenter map
  `RegProbMeas (RegProbMeas X) → RegProbMeas X`, its integral formulas, naturality, and Giry monad
  unit/associativity laws.
* `regProbMeasFunctor`, `diracNatTrans`, `barycenterNatTrans`, `regProbMeasMonad`,
  `CompHausStoch.comp_eq_barycenter_map`, `CompHausStoch.comp_toContinuousMap_eq`,
  `CompHausStoch.comp_deltaObj_eq_monad_kleisli`: the Giry monad on `CompHaus` and the
  Kleisli-composition factorization in `CompHausStoch`.
* `baireMeasurableSpace_eq_tauCeti_baire`, `tauCeti_baire_eq_generateFrom_isCompact_isGδ`,
  `isPiSystem_isCompact_isGδ`: equality of the compactly supported and continuous-function Baire
  σ-algebras on compact Hausdorff spaces and generation by the π-system of compact `Gδ` sets.
* `upperSemicontinuous_probabilityMeasure_eval_of_isCompact_isGδ`,
  `measurable_probabilityMeasure_eval_ennreal_of_baire`,
  `measurable_probabilityMeasure_eval_of_baire`: Iddo's Lemma establishing upper semicontinuity on
  compact `Gδ` sets and Borel measurability of Baire-set evaluation on all Borel probability
  measures `ProbabilityMeasure Y`.
* `iddosLemma_iInter_gt_counterexample`: explicit counterexample on `unitInterval` witnessing the
  strict-inequality proof gap at line 6198 of Lemma 5.8.
* `RegProbMeas.ext_of_baire_eq`, `RegProbMeas.existsUnique_of_baire`: unique extension of a Baire
  probability measure to a regular Borel probability measure on a compact Hausdorff space.

## Source correspondence

* `states_arXiv_v2.tex` (Sections 5.2–5.3, lines 5960–6224):
  * Section 5.2 (lines 5960–6127): `regProbMeasFunctor`, `diracNatTrans`,
    `barycenterNatTrans`, `regProbMeasMonad`, `RegProbMeas.barycenter`,
    `RegProbMeas.barycenter_apply_real`, `CompHausStoch.comp_eq_barycenter_map`,
    `CompHausStoch.comp_toContinuousMap_eq`, `CompHausStoch.comp_deltaObj_eq_monad_kleisli`
  * Section 5.3 (lines 6129–6224): `baireMeasurableSpace_eq_tauCeti_baire`,
    `tauCeti_baire_eq_generateFrom_isCompact_isGδ`, `RegProbMeas.ext_of_baire_eq`,
    `RegProbMeas.existsUnique_of_baire`
  * Lemma 5.8 (lines 6137–6211): `isPiSystem_isCompact_isGδ`,
    `upperSemicontinuous_probabilityMeasure_eval_of_isCompact_isGδ`,
    `measurable_probabilityMeasure_eval_ennreal_of_baire`,
    `measurable_probabilityMeasure_eval_of_baire`, `iddosLemma_iInter_gt_counterexample`

-/

@[expose] public section

noncomputable section

open CategoryTheory Filter MeasureTheory Set Topology
open scoped ComplexOrder ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_1708_00091

namespace RegProbMeas

section MeasurableStructure

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]

/-- The Borel σ-algebra on `RegProbMeas Y` induced by the vague topology. -/
instance instMeasurableSpace : MeasurableSpace (RegProbMeas Y) :=
  _root_.borel (RegProbMeas Y)

/-- Compatibility of `RegProbMeas.instMeasurableSpace` with the vague topology. -/
instance instBorelSpace : BorelSpace (RegProbMeas Y) :=
  ⟨rfl⟩

end MeasurableStructure

section Map

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- Functorial pushforward of a regular Borel probability measure along a continuous map
between compact Hausdorff spaces (Section 5.2). -/
def map (f : C(X, Y)) (μ : RegProbMeas X) : RegProbMeas Y :=
  μ.bind ⟨fun x ↦ dirac (f x), continuous_dirac.comp f.continuous⟩

/-- Unfolding formula for `RegProbMeas.map`. -/
theorem map_def (f : C(X, Y)) (μ : RegProbMeas X) :
    map f μ = μ.bind ⟨fun x ↦ dirac (f x), continuous_dirac.comp f.continuous⟩ :=
  rfl

@[simp]
theorem toMeasure_map (f : C(X, Y)) (μ : RegProbMeas X) :
    (map f μ : Measure Y) = (μ : Measure X).map f := by
  rw [map_def, toMeasure_bind]
  simp_rw [ContinuousMap.coe_mk, toMeasure_dirac]
  exact Measure.bind_dirac_eq_map (μ : Measure X) f.continuous.measurable

/-- Set evaluation in `ℝ≥0∞` for `RegProbMeas.map`. -/
theorem map_apply_ennreal (f : C(X, Y)) (μ : RegProbMeas X) {E : Set Y} (hE : MeasurableSet E) :
    (map f μ : Measure Y) E = (μ : Measure X) (f ⁻¹' E) := by
  rw [toMeasure_map, Measure.map_apply f.continuous.measurable hE]

/-- Set evaluation in `ℝ` for `RegProbMeas.map`. -/
theorem map_apply_real (f : C(X, Y)) (μ : RegProbMeas X) {E : Set Y} (hE : MeasurableSet E) :
    (map f μ : Measure Y).real E = (μ : Measure X).real (f ⁻¹' E) := by
  simp only [measureReal_def, map_apply_ennreal f μ hE]

/-- Bochner integral identity for `RegProbMeas.map`. -/
theorem integral_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : C(X, Y)) (μ : RegProbMeas X) {g : Y → E}
    (hg : AEStronglyMeasurable g (map f μ : Measure Y)) :
    ∫ y, g y ∂(map f μ : Measure Y) = ∫ x, g (f x) ∂(μ : Measure X) := by
  rw [toMeasure_map] at hg ⊢
  exact MeasureTheory.integral_map f.continuous.measurable.aemeasurable hg

/-- Pushforward along a continuous map `f : C(X, Y)` is continuous in the vague topology
(Section 5.2). -/
theorem continuous_map (f : C(X, Y)) : Continuous (map f : RegProbMeas X → RegProbMeas Y) := by
  rw [continuous_iff_continuousAt]
  intro μ
  change Tendsto (map f) (𝓝 μ) (𝓝 (map f μ))
  rw [tendsto_iff_forall_integral_tendsto]
  intro φ
  have h_eq : (fun ν : RegProbMeas X ↦ ∫ y, φ y ∂(map f ν : Measure Y)) =
      fun ν : RegProbMeas X ↦ ∫ x, (φ.comp f) x ∂(ν : Measure X) := by
    ext ν
    exact integral_map f ν φ.continuous.aestronglyMeasurable
  have h_lim : ∫ y, φ y ∂(map f μ : Measure Y) = ∫ x, (φ.comp f) x ∂(μ : Measure X) :=
    congrFun h_eq μ
  rw [h_eq, h_lim]
  exact (tendsto_iff_forall_integral_tendsto.mp (continuous_id.continuousAt (x := μ))) (φ.comp f)

@[simp]
theorem map_id (μ : RegProbMeas X) : map (ContinuousMap.id X) μ = μ := by
  refine ext fun E _ ↦ ?_
  rw [toMeasure_map, ContinuousMap.coe_id, Measure.map_id]

@[simp]
theorem map_dirac (f : C(X, Y)) (x : X) : map f (dirac x) = dirac (f x) := by
  refine ext fun E hE ↦ ?_
  rw [toMeasure_map, toMeasure_dirac, toMeasure_dirac,
    Measure.map_apply f.continuous.measurable hE,
    Measure.dirac_apply' _ (f.continuous.measurable hE), Measure.dirac_apply' _ hE]
  rfl

end Map

section MapComp

variable {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  [MeasurableSpace Z] [BorelSpace Z]

/-- Functorial composition law for `RegProbMeas.map` (Section 5.2). -/
theorem map_comp (f : C(X, Y)) (g : C(Y, Z)) (μ : RegProbMeas X) :
    map (g.comp f) μ = map g (map f μ) := by
  refine ext fun E _ ↦ ?_
  rw [toMeasure_map, toMeasure_map, toMeasure_map, ContinuousMap.coe_comp,
    Measure.map_map g.continuous.measurable f.continuous.measurable]

end MapComp

section Barycenter

private lemma continuous_integral_complex {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (φ : C(Y, ℂ)) :
    Continuous fun μ : RegProbMeas Y ↦ ∫ y, φ y ∂(μ : Measure Y) := by
  rw [continuous_iff_continuousAt]
  intro μ
  exact (tendsto_iff_forall_integral_tendsto.mp continuous_id.continuousAt) φ

variable (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

/-- The barycenter map `b_X : RegProbMeas (RegProbMeas X) → RegProbMeas X` sending a regular
probability measure `Ω` on `RegProbMeas X` to its center of mass
`E ↦ ∫ μ, μ(E) dΩ(μ)` (Section 5.2, lines 6004–6010). -/
def barycenter : C(RegProbMeas (RegProbMeas X), RegProbMeas X) where
  toFun Ω := Ω.bind (ContinuousMap.id (RegProbMeas X))
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro Ω
    change Tendsto (fun Θ : RegProbMeas (RegProbMeas X) ↦
        Θ.bind (ContinuousMap.id (RegProbMeas X)))
      (𝓝 Ω) (𝓝 (Ω.bind (ContinuousMap.id (RegProbMeas X))))
    rw [tendsto_iff_forall_integral_tendsto]
    intro φ
    let ψ : C(RegProbMeas X, ℂ) :=
      ⟨fun μ : RegProbMeas X ↦ ∫ x, φ x ∂(μ : Measure X), continuous_integral_complex φ⟩
    have h_eq :
        (fun Θ : RegProbMeas (RegProbMeas X) ↦
          ∫ x, φ x ∂((Θ.bind (ContinuousMap.id (RegProbMeas X)) : RegProbMeas X) : Measure X)) =
          fun Θ : RegProbMeas (RegProbMeas X) ↦ ∫ μ, ψ μ ∂(Θ : Measure (RegProbMeas X)) := by
      ext Θ
      exact integral_bind Θ (ContinuousMap.id (RegProbMeas X)) (φ.integrable _)
    have h_lim :
        ∫ x, φ x ∂((Ω.bind (ContinuousMap.id (RegProbMeas X)) : RegProbMeas X) : Measure X) =
          ∫ μ, ψ μ ∂(Ω : Measure (RegProbMeas X)) :=
      congrFun h_eq Ω
    rw [h_eq, h_lim]
    exact (tendsto_iff_forall_integral_tendsto.mp (continuous_id.continuousAt (x := Ω))) ψ

variable {X}

/-- Unfolding formula for `RegProbMeas.barycenter`. -/
theorem barycenter_def (Ω : RegProbMeas (RegProbMeas X)) :
    barycenter X Ω = Ω.bind (ContinuousMap.id (RegProbMeas X)) :=
  rfl

@[simp]
theorem toMeasure_barycenter (Ω : RegProbMeas (RegProbMeas X)) :
    (barycenter X Ω : Measure X) = ((Ω : Measure (RegProbMeas X)).map toMeasure).join := by
  rw [barycenter_def, toMeasure_bind]
  have hmeas : Measurable (toMeasure : RegProbMeas X → Measure X) :=
    measurable_toMeasure_of_continuous continuous_id
  rw [Measure.join_eq_bind, Measure.bind_map hmeas.aemeasurable aemeasurable_id]
  rfl

/-- Set evaluation in `ℝ≥0∞` for `RegProbMeas.barycenter`. -/
theorem barycenter_apply_ennreal (Ω : RegProbMeas (RegProbMeas X))
    {E : Set X} (hE : MeasurableSet E) :
    (barycenter X Ω : Measure X) E =
      ∫⁻ μ : RegProbMeas X, (μ : Measure X) E ∂(Ω : Measure (RegProbMeas X)) := by
  rw [barycenter_def]
  exact bind_apply_ennreal Ω (ContinuousMap.id (RegProbMeas X)) hE

/-- Set evaluation in `ℝ` for `RegProbMeas.barycenter`
(Section 5.2, lines 6008, 6020–6026). -/
theorem barycenter_apply_real (Ω : RegProbMeas (RegProbMeas X))
    {E : Set X} (hE : MeasurableSet E) :
    (barycenter X Ω : Measure X).real E =
      ∫ μ : RegProbMeas X, (μ : Measure X).real E ∂(Ω : Measure (RegProbMeas X)) := by
  rw [barycenter_def]
  exact bind_apply_real Ω (ContinuousMap.id (RegProbMeas X)) hE

/-- Bochner integral identity for `RegProbMeas.barycenter`. -/
theorem integral_barycenter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : RegProbMeas (RegProbMeas X)) {f : X → E}
    (hf : Integrable f (barycenter X Ω : Measure X)) :
    ∫ x, f x ∂(barycenter X Ω : Measure X) =
      ∫ μ : RegProbMeas X, (∫ x, f x ∂(μ : Measure X)) ∂(Ω : Measure (RegProbMeas X)) := by
  rw [barycenter_def] at hf ⊢
  exact integral_bind Ω (ContinuousMap.id (RegProbMeas X)) hf

@[simp]
theorem barycenter_dirac (μ : RegProbMeas X) : barycenter X (dirac μ) = μ := by
  refine ext fun E hE ↦ ?_
  rw [barycenter_apply_ennreal _ hE, toMeasure_dirac,
    lintegral_dirac' _ (measurable_eval_ennreal hE)]

@[simp]
theorem barycenter_map_dirac (μ : RegProbMeas X) :
    barycenter X (map ⟨dirac, continuous_dirac⟩ μ) = μ := by
  refine ext fun E hE ↦ ?_
  rw [barycenter_apply_ennreal _ hE, toMeasure_map, ContinuousMap.coe_mk,
    lintegral_map (measurable_eval_ennreal hE) continuous_dirac.measurable]
  simp [toMeasure_dirac, Measure.dirac_apply' _ hE, lintegral_indicator hE]

/-- Giry monad associativity for `RegProbMeas.barycenter`. -/
theorem barycenter_barycenter (Φ : RegProbMeas (RegProbMeas (RegProbMeas X))) :
    barycenter X (barycenter (RegProbMeas X) Φ) = barycenter X (map (barycenter X) Φ) := by
  refine ext fun E hE ↦ ?_
  rw [barycenter_apply_ennreal _ hE, barycenter_apply_ennreal _ hE, toMeasure_map,
    lintegral_map (measurable_eval_ennreal hE) (barycenter X).continuous.measurable]
  rw [barycenter_def, toMeasure_bind]
  simp_rw [ContinuousMap.id_apply]
  have hmeas_to : Measurable (toMeasure : RegProbMeas (RegProbMeas X) → Measure (RegProbMeas X)) :=
    measurable_toMeasure_of_continuous continuous_id
  rw [Measure.lintegral_bind hmeas_to.aemeasurable (measurable_eval_ennreal hE).aemeasurable]
  refine lintegral_congr fun Ω ↦ ?_
  exact (barycenter_apply_ennreal Ω hE).symm

end Barycenter

section Naturality

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- Naturality of the barycenter map with respect to pushforward along continuous maps
(Section 5.2). -/
theorem map_barycenter (f : C(X, Y)) (Ω : RegProbMeas (RegProbMeas X)) :
    map f (barycenter X Ω) = barycenter Y (map ⟨map f, continuous_map f⟩ Ω) := by
  refine ext fun E hE ↦ ?_
  let F : C(RegProbMeas X, RegProbMeas Y) := ⟨map f, continuous_map f⟩
  have hFm : Measurable (F : RegProbMeas X → RegProbMeas Y) := F.continuous.measurable
  rw [map_apply_ennreal f _ hE, barycenter_apply_ennreal _ (f.continuous.measurable hE),
    barycenter_apply_ennreal _ hE, toMeasure_map,
    lintegral_map (measurable_eval_ennreal hE) hFm]
  refine lintegral_congr fun μ ↦ ?_
  exact (map_apply_ennreal f μ hE).symm

end Naturality

end RegProbMeas

universe u

/-- The regular Borel probability measure endofunctor `ProbMeas : CompHaus ⥤ CompHaus`
(Section 5.2). -/
def regProbMeasFunctor : CompHaus.{u} ⥤ CompHaus.{u} where
  obj X :=
    @CompHaus.of (@RegProbMeas (X : Type u) _ (_root_.borel (X : Type u)))
      (@RegProbMeas.instTopologicalSpace (X : Type u) inferInstance (_root_.borel (X : Type u))
        (@BorelSpace.opensMeasurable (X : Type u) inferInstance (_root_.borel (X : Type u))
          (@BorelSpace.mk (X : Type u) inferInstance (_root_.borel (X : Type u)) rfl)))
      (@RegProbMeas.instCompactSpace (X : Type u) inferInstance inferInstance inferInstance
        (_root_.borel (X : Type u))
        (@BorelSpace.mk (X : Type u) inferInstance (_root_.borel (X : Type u)) rfl))
      (@RegProbMeas.instT2Space (X : Type u) inferInstance inferInstance inferInstance
        (_root_.borel (X : Type u))
        (@BorelSpace.mk (X : Type u) inferInstance (_root_.borel (X : Type u)) rfl))
  map {X Y} f :=
    let _ : MeasurableSpace (X : Type u) := _root_.borel (X : Type u)
    have _ : BorelSpace (X : Type u) := ⟨rfl⟩
    let _ : MeasurableSpace (Y : Type u) := _root_.borel (Y : Type u)
    have _ : BorelSpace (Y : Type u) := ⟨rfl⟩
    CompHausLike.ofHom _
      ⟨RegProbMeas.map (X := (X : Type u)) (Y := (Y : Type u)) f.hom.hom,
        RegProbMeas.continuous_map (X := (X : Type u)) (Y := (Y : Type u)) f.hom.hom⟩
  map_id X := by
    let _ : MeasurableSpace (X : Type u) := _root_.borel (X : Type u)
    have _ : BorelSpace (X : Type u) := ⟨rfl⟩
    refine ConcreteCategory.hom_ext _ _ fun μ ↦ ?_
    exact RegProbMeas.map_id (X := (X : Type u)) μ
  map_comp {X Y Z} f g := by
    let _ : MeasurableSpace (X : Type u) := _root_.borel (X : Type u)
    have _ : BorelSpace (X : Type u) := ⟨rfl⟩
    let _ : MeasurableSpace (Y : Type u) := _root_.borel (Y : Type u)
    have _ : BorelSpace (Y : Type u) := ⟨rfl⟩
    let _ : MeasurableSpace (Z : Type u) := _root_.borel (Z : Type u)
    have _ : BorelSpace (Z : Type u) := ⟨rfl⟩
    refine ConcreteCategory.hom_ext _ _ fun μ ↦ ?_
    exact RegProbMeas.map_comp (X := (X : Type u)) (Y := (Y : Type u)) (Z := (Z : Type u))
      f.hom.hom g.hom.hom μ

/-- Unfolding formula for the object carrier of `regProbMeasFunctor`. -/
lemma regProbMeasFunctor_obj (X : CompHaus.{u}) :
    (regProbMeasFunctor.obj X : Type u) = @RegProbMeas (X : Type u) _ (_root_.borel (X : Type u)) :=
  rfl

/-- Unfolding formula for the morphism action of `regProbMeasFunctor`. -/
lemma regProbMeasFunctor_map_apply {X Y : CompHaus.{u}} (f : X ⟶ Y)
    (μ : @RegProbMeas (X : Type u) _ (_root_.borel (X : Type u))) :
    let _ : MeasurableSpace (X : Type u) := _root_.borel (X : Type u)
    let _ : MeasurableSpace (Y : Type u) := _root_.borel (Y : Type u)
    have _ : BorelSpace (X : Type u) := ⟨rfl⟩
    have _ : BorelSpace (Y : Type u) := ⟨rfl⟩
    (regProbMeasFunctor.map f) μ = RegProbMeas.map (X := (X : Type u)) (Y := (Y : Type u))
      f.hom.hom μ :=
  rfl

/-- The Dirac unit natural transformation `δ : 𝟭 CompHaus ⟶ regProbMeasFunctor`
(Section 5.2). -/
def diracNatTrans : 𝟭 CompHaus.{u} ⟶ regProbMeasFunctor where
  app X :=
    let _ : MeasurableSpace (X : Type u) := _root_.borel (X : Type u)
    have _ : BorelSpace (X : Type u) := ⟨rfl⟩
    ConcreteCategory.ofHom (C := CompHaus.{u}) (X := X) (Y := regProbMeasFunctor.obj X)
      ⟨RegProbMeas.dirac (Y := (X : Type u)), RegProbMeas.continuous_dirac (Y := (X : Type u))⟩
  naturality {X Y} f := by
    let _ : MeasurableSpace (X : Type u) := _root_.borel (X : Type u)
    have _ : BorelSpace (X : Type u) := ⟨rfl⟩
    let _ : MeasurableSpace (Y : Type u) := _root_.borel (Y : Type u)
    have _ : BorelSpace (Y : Type u) := ⟨rfl⟩
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact (RegProbMeas.map_dirac (X := (X : Type u)) (Y := (Y : Type u)) f.hom.hom x).symm

/-- The barycenter multiplication natural transformation
`b : regProbMeasFunctor ⋙ regProbMeasFunctor ⟶ regProbMeasFunctor`
(Section 5.2). -/
def barycenterNatTrans :
    regProbMeasFunctor.{u} ⋙ regProbMeasFunctor.{u} ⟶ regProbMeasFunctor.{u} where
  app X :=
    let _ : MeasurableSpace (X : Type u) := _root_.borel (X : Type u)
    have _ : BorelSpace (X : Type u) := ⟨rfl⟩
    ConcreteCategory.ofHom (C := CompHaus.{u})
      (X := regProbMeasFunctor.obj (regProbMeasFunctor.obj X)) (Y := regProbMeasFunctor.obj X)
      (RegProbMeas.barycenter (X : Type u))
  naturality {X Y} f := by
    let _ : MeasurableSpace (X : Type u) := _root_.borel (X : Type u)
    have _ : BorelSpace (X : Type u) := ⟨rfl⟩
    let _ : MeasurableSpace (Y : Type u) := _root_.borel (Y : Type u)
    have _ : BorelSpace (Y : Type u) := ⟨rfl⟩
    refine ConcreteCategory.hom_ext _ _ fun Ω ↦ ?_
    change RegProbMeas.barycenter (Y : Type u)
        (RegProbMeas.map (X := RegProbMeas (X : Type u)) (Y := RegProbMeas (Y : Type u))
          ⟨RegProbMeas.map f.hom.hom, RegProbMeas.continuous_map f.hom.hom⟩ Ω) =
      RegProbMeas.map (X := (X : Type u)) (Y := (Y : Type u)) f.hom.hom
        (RegProbMeas.barycenter (X : Type u) Ω)
    exact (RegProbMeas.map_barycenter (X := (X : Type u)) (Y := (Y : Type u)) f.hom.hom Ω).symm

/-- The Giry monad structure on `CompHaus` formed by `regProbMeasFunctor`, `diracNatTrans`, and
`barycenterNatTrans` (Section 5.2). -/
def regProbMeasMonad : CategoryTheory.Monad CompHaus.{u} where
  toFunctor := regProbMeasFunctor.{u}
  η := diracNatTrans.{u}
  μ := barycenterNatTrans.{u}
  assoc X := by
    let _ : MeasurableSpace (X : Type u) := _root_.borel (X : Type u)
    have _ : BorelSpace (X : Type u) := ⟨rfl⟩
    have _ : BorelSpace (RegProbMeas (X : Type u)) := inferInstance
    refine ConcreteCategory.hom_ext _ _ fun Φ ↦ ?_
    exact (RegProbMeas.barycenter_barycenter (X := (X : Type u)) Φ).symm
  left_unit X := by
    let _ : MeasurableSpace (X : Type u) := _root_.borel (X : Type u)
    have _ : BorelSpace (X : Type u) := ⟨rfl⟩
    refine ConcreteCategory.hom_ext _ _ fun μ ↦ ?_
    exact RegProbMeas.barycenter_dirac (X := (X : Type u)) μ
  right_unit X := by
    let _ : MeasurableSpace (X : Type u) := _root_.borel (X : Type u)
    have _ : BorelSpace (X : Type u) := ⟨rfl⟩
    refine ConcreteCategory.hom_ext _ _ fun μ ↦ ?_
    exact RegProbMeas.barycenter_map_dirac (X := (X : Type u)) μ

namespace CompHausStoch

/-- Kleisli-composition factorization of morphisms in `CompHausStoch` via the barycenter map
(Section 5.2, lines 6030–6053):
`((μ ≫ ν) x) = b_Z (ν_* (μ x))`. -/
theorem comp_eq_barycenter_map {X Y Z : CompHausStoch.{u}} (μ : X ⟶ Y) (ν : Y ⟶ Z) (x : X) :
    (μ ≫ ν) x = RegProbMeas.barycenter Z (RegProbMeas.map ν.toContinuousMap (μ x)) := by
  refine RegProbMeas.ext fun E hE ↦ ?_
  rw [comp_eval_ennreal μ ν x hE, RegProbMeas.barycenter_apply_ennreal _ hE,
    RegProbMeas.toMeasure_map, lintegral_map (RegProbMeas.measurable_eval_ennreal hE)
      ν.toContinuousMap.continuous.measurable]
  rfl

/-- Continuous-map factorization of composition in `CompHausStoch` as
`b_Z ∘ ProbMeas(ν) ∘ μ` (Section 5.2, lines 6034–6037). -/
theorem comp_toContinuousMap_eq {X Y Z : CompHausStoch.{u}} (μ : X ⟶ Y) (ν : Y ⟶ Z) :
    (μ ≫ ν).toContinuousMap =
      (RegProbMeas.barycenter Z).comp
        (ContinuousMap.comp ⟨RegProbMeas.map ν.toContinuousMap,
          RegProbMeas.continuous_map ν.toContinuousMap⟩ μ.toContinuousMap) :=
  ContinuousMap.ext fun x ↦ comp_eq_barycenter_map μ ν x

/-- On `deltaObj` objects, `CompHausStoch` composition agrees pointwise with Kleisli composition
for `regProbMeasMonad` (Section 5.2, lines 5974–5977, 6030–6053). -/
theorem comp_deltaObj_eq_monad_kleisli {X Y Z : CompHaus.{u}}
    (μ : deltaObj X ⟶ deltaObj Y) (ν : deltaObj Y ⟶ deltaObj Z) (x : X) :
    (μ ≫ ν) x =
      regProbMeasMonad.μ.app Z ((regProbMeasMonad.toFunctor.map
        (ConcreteCategory.ofHom (C := CompHaus.{u}) (X := Y)
          (Y := regProbMeasMonad.toFunctor.obj Z) ν.toContinuousMap)) (μ x)) :=
  comp_eq_barycenter_map μ ν x

end CompHausStoch

section BaireSigmaAlgebra

/-- On a compact Hausdorff space `X` (and in fact any compact topological space), the compactly
supported Baire σ-algebra `baireMeasurableSpace X` coincides with `TauCeti.baire X`. -/
theorem baireMeasurableSpace_eq_tauCeti_baire (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    baireMeasurableSpace X = TauCeti.baire X := by
  refine le_antisymm (baireMeasurableSpace_le_tauCeti_baire X) ?_
  rw [TauCeti.baire_le_iff]
  intro f
  rw [measurable_iff_comap_le, baireMeasurableSpace_def]
  exact le_iSup_of_le (f : X → ℝ) <|
    le_iSup_of_le f.continuous <|
      le_iSup_of_le (HasCompactSupport.of_compactSpace (f : X → ℝ)) le_rfl

/-- On a compact Hausdorff space `X`, `TauCeti.baire X` is generated by the compact `Gδ` sets
(Section 5.3, Lemma 5.8). -/
theorem tauCeti_baire_eq_generateFrom_isCompact_isGδ
    (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    TauCeti.baire X = MeasurableSpace.generateFrom {K : Set X | IsCompact K ∧ IsGδ K} := by
  rw [← baireMeasurableSpace_eq_tauCeti_baire X,
    baireMeasurableSpace_eq_generateFrom_isCompact_isGδ X]

/-- On a Hausdorff space `X`, the collection of compact `Gδ` sets forms a π-system
(Lemma 5.8, step i). -/
theorem isPiSystem_isCompact_isGδ (X : Type*) [TopologicalSpace X] [T2Space X] :
    IsPiSystem {K : Set X | IsCompact K ∧ IsGδ K} := by
  rintro K₁ ⟨hK₁c, hK₁g⟩ K₂ ⟨hK₂c, hK₂g⟩ _
  exact ⟨hK₁c.inter hK₂c, hK₁g.inter hK₂g⟩

end BaireSigmaAlgebra

section IddosLemma

private lemma exists_antitone_continuousMap_tendsto_indicator
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {K : Set Y} (hK : IsCompact K) (hG : IsGδ K) :
    ∃ f : ℕ → C(Y, ℝ),
      (∀ n y, 0 ≤ f n y ∧ f n y ≤ 1) ∧
      Antitone f ∧
      ∀ y : Y, Tendsto (fun n ↦ f n y) atTop (𝓝 (K.indicator (fun _ ↦ (1 : ℝ)) y)) := by
  obtain ⟨U, hU_open, hK_eq⟩ := isGδ_iff_eq_iInter_nat.mp hG
  have hg_exists : ∀ n : ℕ, ∃ g : C(Y, ℝ),
      (∀ y, 0 ≤ g y ∧ g y ≤ 1) ∧ (∀ y ∈ K, g y = 1) ∧ ∀ y ∉ U n, g y = 0 := fun n ↦ by
    obtain ⟨φ, hφK, C, _, hCU, hφC⟩ := exists_continuous_unitInterval_of_isClosed_subset_isOpen
      hK.isClosed (hU_open n) (hK_eq ▸ Set.iInter_subset U n)
    exact ⟨⟨fun y ↦ (φ y : ℝ), continuous_subtype_val.comp φ.continuous⟩,
      fun y ↦ (φ y).2, fun y hy ↦ hφK y hy, fun y hyU ↦ hφC y fun hyC ↦ hyU (hCU hyC)⟩
  choose g hg_bound hg_K hg_out using hg_exists
  let f : ℕ → C(Y, ℝ) := fun n ↦ (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one g
  have hf_bound : ∀ n y, 0 ≤ f n y ∧ f n y ≤ 1 := fun n y ↦ by
    simp only [f, ContinuousMap.inf'_apply]
    exact ⟨Finset.le_inf' Finset.nonempty_range_add_one _ fun k _ ↦ (hg_bound k y).1,
      (Finset.inf'_le (fun k ↦ g k y) (Finset.mem_range.mpr (Nat.succ_pos n))).trans
        (hg_bound 0 y).2⟩
  have hf_anti : Antitone f := fun m n hmn ↦
    Finset.le_inf' Finset.nonempty_range_add_one _ fun k hk ↦
      Finset.inf'_le g (Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le
        (Nat.add_le_add_right hmn 1)))
  refine ⟨f, hf_bound, hf_anti, fun y ↦ ?_⟩
  by_cases hyK : y ∈ K
  · have hconst : ∀ n, f n y = 1 := fun n ↦ le_antisymm (hf_bound n y).2 (by
      simp only [f, ContinuousMap.inf'_apply]
      exact Finset.le_inf' Finset.nonempty_range_add_one _ fun k _ ↦ (hg_K k y hyK).ge)
    simp_rw [hconst, Set.indicator_of_mem hyK]
    exact tendsto_const_nhds
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, y ∉ U N := by
      by_contra h; push Not at h; exact hyK (hK_eq ▸ Set.mem_iInter.mpr h)
    have hzero : ∀ n ≥ N, f n y = 0 := fun n hn ↦ le_antisymm (by
      simp only [f, ContinuousMap.inf'_apply]
      exact (Finset.inf'_le (fun k ↦ g k y) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans
        (hg_out N y hN).le) (hf_bound n y).1
    rw [Set.indicator_of_notMem hyK]
    exact tendsto_atTop_of_eventually_const hzero

private lemma measureReal_eq_iInf_integral_of_antitone
    {Y : Type*} [TopologicalSpace Y] {m : MeasurableSpace Y} (μ : Measure Y)
    [IsProbabilityMeasure μ] {K : Set Y} (hKm : MeasurableSet K) {f : ℕ → C(Y, ℝ)}
    (hf_meas : ∀ n, Measurable (f n)) (hf_bound : ∀ n y, 0 ≤ f n y ∧ f n y ≤ 1)
    (hf_anti : Antitone f)
    (hf_lim : ∀ y, Tendsto (fun n ↦ f n y) atTop (𝓝 (K.indicator (fun _ ↦ (1 : ℝ)) y))) :
    μ.real K = ⨅ n : ℕ, ∫ y, f n y ∂μ := by
  have hf_int : ∀ n, Integrable (f n) μ := fun n ↦
    (integrable_const (1 : ℝ)).mono' (hf_meas n).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (hf_bound n y).1]; exact (hf_bound n y).2)
  have htend_int :
      Tendsto (fun n ↦ ∫ y, f n y ∂μ) atTop (𝓝 (∫ y, K.indicator (fun _ ↦ (1 : ℝ)) y ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hf_meas n).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (hf_bound n y).1]; exact (hf_bound n y).2)
      (Eventually.of_forall hf_lim)
  rw [integral_indicator hKm, setIntegral_const, smul_eq_mul, mul_one] at htend_int
  have h_anti_int : Antitone fun n ↦ ∫ y, f n y ∂μ := fun m n hmn ↦
    integral_mono (hf_int n) (hf_int m) fun y ↦ hf_anti hmn y
  have h_bdd : BddBelow (Set.range fun n : ℕ ↦ ∫ y, f n y ∂μ) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact integral_nonneg fun y ↦ (hf_bound n y).1⟩
  exact tendsto_nhds_unique htend_int (tendsto_atTop_ciInf h_anti_int h_bdd)

/-- On a compact Hausdorff Borel space `Y`, evaluation `μ ↦ μ.real K` on any compact `Gδ` set
`K` is upper semicontinuous on the entire space `ProbabilityMeasure Y` of Borel probability
measures (without assuming regularity; Lemma 5.8). -/
theorem upperSemicontinuous_probabilityMeasure_eval_of_isCompact_isGδ
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {K : Set Y} (hK : IsCompact K) (hG : IsGδ K) :
    UpperSemicontinuous fun μ : ProbabilityMeasure Y ↦ (μ : Measure Y).real K := by
  obtain ⟨f, hf_bound, hf_anti, hf_lim⟩ :=
    exists_antitone_continuousMap_tendsto_indicator hK hG
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro a
  have h_eq :
      (fun μ : ProbabilityMeasure Y ↦ (μ : Measure Y).real K) ⁻¹' Set.Iio a =
        ⋃ n : ℕ, { μ : ProbabilityMeasure Y | ∫ y, f n y ∂(μ : Measure Y) < a } := by
    ext μ
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq]
    rw [measureReal_eq_iInf_integral_of_antitone (μ : Measure Y) hK.isClosed.measurableSet
      (fun n ↦ (f n).continuous.measurable) hf_bound hf_anti hf_lim]
    have h_bdd : BddBelow (Set.range fun n : ℕ ↦ ∫ y, f n y ∂(μ : Measure Y)) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact integral_nonneg fun y ↦ (hf_bound n y).1⟩
    exact ciInf_lt_iff h_bdd
  rw [h_eq]
  exact isOpen_iUnion fun n ↦
    isOpen_Iio.preimage (ProbabilityMeasure.continuous_integral_continuousMap (f n))

/-- **Iddo's Lemma (`ℝ≥0∞` form, Lemma 5.8):** for every Baire set `E ⊆ Y` in a
compact Hausdorff space `Y`, the evaluation map `μ ↦ μ(E)` on `ProbabilityMeasure Y` is Borel
measurable with respect to the Borel σ-algebra of the topology of weak (vague) convergence. -/
theorem measurable_probabilityMeasure_eval_ennreal_of_baire
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {E : Set Y} (hE : MeasurableSet[TauCeti.baire Y] E) :
    Measurable[_root_.borel (ProbabilityMeasure Y), inferInstance]
      fun μ : ProbabilityMeasure Y ↦ (μ : Measure Y) E := by
  let _ : MeasurableSpace (ProbabilityMeasure Y) := _root_.borel (ProbabilityMeasure Y)
  have _ : BorelSpace (ProbabilityMeasure Y) := ⟨rfl⟩
  induction E, hE using MeasurableSpace.induction_on_inter
      (tauCeti_baire_eq_generateFrom_isCompact_isGδ Y) (isPiSystem_isCompact_isGδ Y) with
  | empty => simp [measurable_const]
  | basic K hK =>
    have h_eq : (fun μ : ProbabilityMeasure Y ↦ (μ : Measure Y) K) =
        fun μ : ProbabilityMeasure Y ↦ ENNReal.ofReal ((μ : Measure Y).real K) := by
      ext μ
      exact (ofReal_measureReal (μ := (μ : Measure Y)) (s := K)).symm
    rw [h_eq]
    exact ENNReal.continuous_ofReal.measurable.comp
      (upperSemicontinuous_probabilityMeasure_eval_of_isCompact_isGδ hK.1 hK.2).measurable
  | compl E hEm ih =>
    have hEm_borel : MeasurableSet E :=
      BorelSpace.measurable_eq (α := Y) ▸ TauCeti.baire_le_borel _ hEm
    have h_eq : (fun μ : ProbabilityMeasure Y ↦ (μ : Measure Y) Eᶜ) =
        fun μ : ProbabilityMeasure Y ↦ 1 - (μ : Measure Y) E := by
      ext μ
      exact prob_compl_eq_one_sub hEm_borel
    rw [h_eq]
    exact measurable_const.sub ih
  | iUnion f hfd hfm ihf =>
    have hfm_borel : ∀ i, MeasurableSet (f i) := fun i ↦
      BorelSpace.measurable_eq (α := Y) ▸ TauCeti.baire_le_borel _ (hfm i)
    have h_eq : (fun μ : ProbabilityMeasure Y ↦ (μ : Measure Y) (⋃ i, f i)) =
        fun μ : ProbabilityMeasure Y ↦ ∑' i, (μ : Measure Y) (f i) := by
      ext μ
      exact measure_iUnion hfd hfm_borel
    rw [h_eq]
    exact Measurable.tsum ihf

/-- **Iddo's Lemma (Lemma 5.8, lines 6138–6211):** for every Baire set `E ⊆ Y` in
a compact Hausdorff space `Y`, the real-valued evaluation map `μ ↦ μ.real E` on
`ProbabilityMeasure Y` is Borel measurable with respect to the Borel σ-algebra of the topology of
weak (vague) convergence. -/
theorem measurable_probabilityMeasure_eval_of_baire
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {E : Set Y} (hE : MeasurableSet[TauCeti.baire Y] E) :
    Measurable[_root_.borel (ProbabilityMeasure Y), inferInstance]
      fun μ : ProbabilityMeasure Y ↦ (μ : Measure Y).real E :=
  ENNReal.measurable_toReal.comp (measurable_probabilityMeasure_eval_ennreal_of_baire hE)

/-- Explicit counterexample on `unitInterval` witnessing the proof-step discrepancy at line 6198
of Lemma 5.8: for `K = {0}`, `f_n(x) = max(0, 1 - (n + 1) x)`, `a = 0`, and
`μ = volume`, the sequence `f_n` is antitone in `[0, 1]` and converges pointwise to `χ_K`, yet
`∫ f_n dμ > 0` for all `n` while `μ(K) = 0`, so
`ev_K⁻¹((0, ∞)) ≠ ⋂ n, {ν | ∫ f_n dν > 0}`. -/
theorem iddosLemma_iInter_gt_counterexample :
    let K : Set unitInterval := {(0 : unitInterval)}
    let f : ℕ → C(unitInterval, ℝ) := fun n ↦
      ⟨fun x ↦ max 0 (1 - ((n : ℝ) + 1) * (x : ℝ)), by fun_prop⟩
    let μ : ProbabilityMeasure unitInterval := (volume : Measure unitInterval).toProbabilityMeasure
    IsCompact K ∧
      IsGδ K ∧
      (∀ n x, 0 ≤ f n x ∧ f n x ≤ 1) ∧
      Antitone f ∧
      (∀ x : unitInterval, Tendsto (fun n ↦ f n x) atTop (𝓝 (K.indicator (fun _ ↦ (1 : ℝ)) x))) ∧
      (∀ n : ℕ, 0 < ∫ x, f n x ∂(μ : Measure unitInterval)) ∧
      (μ : Measure unitInterval).real K = 0 ∧
      (fun ν : ProbabilityMeasure unitInterval ↦ (ν : Measure unitInterval).real K) ⁻¹'
          Set.Ioi 0 ≠
        ⋂ n : ℕ,
          { ν : ProbabilityMeasure unitInterval | 0 < ∫ x, f n x ∂(ν : Measure unitInterval) } := by
  intro K f μ
  have hK_comp : IsCompact K := isCompact_singleton
  have hK_gdelta : IsGδ K := (isClosed_singleton : IsClosed K).isGδ
  have hf_bound : ∀ n x, 0 ≤ f n x ∧ f n x ≤ 1 := fun n x ↦ by
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    have hnn : 0 ≤ ((n : ℝ) + 1) * (x : ℝ) := mul_nonneg (by positivity) x.2.1
    linarith
  have hf_anti : Antitone f := fun m n hmn x ↦ by
    refine max_le_max_left 0 ?_
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hmul : ((m : ℝ) + 1) * (x : ℝ) ≤ ((n : ℝ) + 1) * (x : ℝ) :=
      mul_le_mul_of_nonneg_right hmn' x.2.1
    linarith
  have hf_lim : ∀ x : unitInterval,
      Tendsto (fun n ↦ f n x) atTop (𝓝 (K.indicator (fun _ ↦ (1 : ℝ)) x)) := fun x ↦ by
    by_cases hx : x ∈ K
    · obtain rfl : x = 0 := Set.mem_singleton_iff.mp hx
      simp_rw [show ∀ n, f n 0 = 1 from fun n ↦ by simp [f], Set.indicator_of_mem hx]
      exact tendsto_const_nhds
    · have hx_pos : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 fun hx0 ↦
        hx (Set.mem_singleton_iff.mpr (Subtype.ext hx0.symm))
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hx_pos
      have hzero : ∀ n ≥ N, f n x = 0 := fun n hn ↦ by
        have hle : ((N : ℝ) + 1) ≤ ((n : ℝ) + 1) := by exact_mod_cast Nat.add_le_add_right hn 1
        have h1 : 1 < ((n : ℝ) + 1) * (x : ℝ) := by
          have h1' : 1 / ((N : ℝ) + 1) * ((N : ℝ) + 1) < (x : ℝ) * ((N : ℝ) + 1) :=
            mul_lt_mul_of_pos_right hN (by positivity)
          have hcancel : 1 / ((N : ℝ) + 1) * ((N : ℝ) + 1) = 1 := by field_simp
          nlinarith [mul_le_mul_of_nonneg_left hle hx_pos.le]
        simp only [f, ContinuousMap.coe_mk]
        exact max_eq_left (by linarith)
      rw [Set.indicator_of_notMem hx]
      exact tendsto_atTop_of_eventually_const hzero
  have hμ_int : ∀ n : ℕ, 0 < ∫ x, f n x ∂(μ : Measure unitInterval) := fun n ↦ by
    let c : ℝ := 1 / (2 * ((n : ℝ) + 1))
    have hc_pos : 0 < c := by positivity
    have hc_le : c ≤ 1 := div_le_one_of_le₀
      (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) (by positivity)
    let cI : unitInterval := ⟨c, hc_pos.le, hc_le⟩
    let A : Set unitInterval := Set.Iic cI
    have h_ind_le : ∀ x : unitInterval, A.indicator (fun _ ↦ (1 / 2 : ℝ)) x ≤ f n x := fun x ↦ by
      by_cases hxA : x ∈ A
      · rw [Set.indicator_of_mem hxA]
        have hmul : ((n : ℝ) + 1) * (x : ℝ) ≤ ((n : ℝ) + 1) * c :=
          mul_le_mul_of_nonneg_left hxA (by positivity)
        have hc_eq : ((n : ℝ) + 1) * c = 1 / 2 := by dsimp [c]; field_simp
        exact le_max_of_le_right (by linarith)
      · rw [Set.indicator_of_notMem hxA]
        exact (hf_bound n x).1
    have h_ind_int : Integrable (A.indicator (fun _ ↦ (1 / 2 : ℝ))) (μ : Measure unitInterval) :=
      (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator measurableSet_Iic
    have h_lhs : ∫ x, A.indicator (fun _ ↦ (1 / 2 : ℝ)) x ∂(μ : Measure unitInterval) =
        c * (1 / 2 : ℝ) := by
      rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul]
      change (volume : Measure unitInterval).real A * (1 / 2 : ℝ) = c * (1 / 2 : ℝ)
      rw [measureReal_def, unitInterval.volume_Iic cI, ENNReal.toReal_ofReal hc_pos.le]
    exact (mul_pos hc_pos (by norm_num)).trans_le
      (h_lhs ▸ integral_mono h_ind_int ((f n).integrable _) h_ind_le)
  have hμ_K : (μ : Measure unitInterval).real K = 0 := by
    change (volume : Measure unitInterval).real {(0 : unitInterval)} = 0; simp [measureReal_def]
  have h_ne :
      (fun ν : ProbabilityMeasure unitInterval ↦ (ν : Measure unitInterval).real K) ⁻¹'
          Set.Ioi 0 ≠
        ⋂ n : ℕ,
          { ν : ProbabilityMeasure unitInterval | 0 < ∫ x, f n x ∂(ν : Measure unitInterval) } := by
    intro h_eq
    have hmem_rhs : μ ∈ ⋂ n : ℕ,
        { ν : ProbabilityMeasure unitInterval | 0 < ∫ x, f n x ∂(ν : Measure unitInterval) } :=
      Set.mem_iInter.mpr hμ_int
    rw [← h_eq] at hmem_rhs
    simp only [Set.mem_preimage, Set.mem_Ioi, hμ_K, lt_self_iff_false] at hmem_rhs
  exact ⟨hK_comp, hK_gdelta, hf_bound, hf_anti, hf_lim, hμ_int, hμ_K, h_ne⟩

end IddosLemma

section UniqueBaireExtension

section BaireHelpers

private lemma integrable_continuousMap_baire {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (μ₀ : @Measure Y (TauCeti.baire Y)) [@IsProbabilityMeasure Y (TauCeti.baire Y) μ₀]
    (φ : C(Y, ℂ)) : Integrable[TauCeti.baire Y] φ μ₀ := by
  let _ : MeasurableSpace Y := TauCeti.baire Y
  have _ : IsProbabilityMeasure μ₀ := ‹_›
  let φ_re : C(Y, ℝ) := ⟨fun y ↦ (φ y).re, Complex.continuous_re.comp φ.continuous⟩
  let φ_im : C(Y, ℝ) := ⟨fun y ↦ (φ y).im, Complex.continuous_im.comp φ.continuous⟩
  have hmeas : Measurable (φ : Y → ℂ) := by
    have h_eq : (φ : Y → ℂ) = fun y ↦ (φ_re y : ℂ) + (φ_im y : ℂ) * Complex.I := by
      ext y
      exact (Complex.re_add_im (φ y)).symm
    rw [h_eq]
    exact (Complex.continuous_ofReal.measurable.comp φ_re.measurable_baire).add
      ((Complex.continuous_ofReal.measurable.comp φ_im.measurable_baire).mul measurable_const)
  exact (integrable_const ‖φ‖).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall φ.norm_coe_le_norm)

private def stateOfBaireMeasure {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (μ₀ : @Measure Y (TauCeti.baire Y)) [@IsProbabilityMeasure Y (TauCeti.baire Y) μ₀] :
    TauCeti.stateSpace C(Y, ℂ) :=
  let _ : MeasurableSpace Y := TauCeti.baire Y
  have _ : IsProbabilityMeasure μ₀ := ‹_›
  ⟨StrongDual.toWeakDual (LinearMap.mkContinuous
    { toFun φ := ∫ y, φ y ∂μ₀
      map_add' φ₁ φ₂ :=
        integral_add (integrable_continuousMap_baire μ₀ φ₁) (integrable_continuousMap_baire μ₀ φ₂)
      map_smul' c φ := integral_smul c φ }
    1 fun φ ↦ by
      rw [one_mul]
      refine (norm_integral_le_of_norm_le_const (.of_forall φ.norm_coe_le_norm)).trans_eq ?_
      simp [Measure.real]), by
    rw [TauCeti.mem_stateSpace_iff_map_one]
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · change 0 ≤ ∫ y, a y ∂μ₀
      exact integral_nonneg fun y ↦ ha y
    · change ∫ y, (1 : C(Y, ℂ)) y ∂μ₀ = 1
      simp [integral_const, Measure.real]⟩

private lemma stateOfBaireMeasure_apply_real {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (μ₀ : @Measure Y (TauCeti.baire Y)) [@IsProbabilityMeasure Y (TauCeti.baire Y) μ₀]
    (g : C(Y, ℝ)) :
    ((stateOfBaireMeasure μ₀).1 (g.realToRCLike ℂ)).re =
      @integral Y ℝ _ _ (TauCeti.baire Y) μ₀ g := by
  let _ : MeasurableSpace Y := TauCeti.baire Y
  have _ : IsProbabilityMeasure μ₀ := ‹_›
  change (∫ y, (g.realToRCLike ℂ) y ∂μ₀).re = ∫ y, g y ∂μ₀
  have hre : (∫ y, (g.realToRCLike ℂ) y ∂μ₀).re = ∫ y, ((g.realToRCLike ℂ) y).re ∂μ₀ :=
    (integral_re (integrable_continuousMap_baire μ₀ (g.realToRCLike ℂ))).symm
  rw [hre]
  congr 1

private lemma baire_eq_of_forall_continuous_integral_eq
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (μ₁ μ₂ : @Measure Y (TauCeti.baire Y))
    [@IsProbabilityMeasure Y (TauCeti.baire Y) μ₁]
    [@IsProbabilityMeasure Y (TauCeti.baire Y) μ₂]
    (h : ∀ g : C(Y, ℝ),
      @integral Y ℝ _ _ (TauCeti.baire Y) μ₁ g =
        @integral Y ℝ _ _ (TauCeti.baire Y) μ₂ g) :
    μ₁ = μ₂ := by
  let _ : MeasurableSpace Y := TauCeti.baire Y
  have _ : IsProbabilityMeasure μ₁ := ‹_›
  have _ : IsProbabilityMeasure μ₂ := ‹_›
  refine Measure.ext fun E hE ↦ ?_
  induction E, hE using MeasurableSpace.induction_on_inter
      (tauCeti_baire_eq_generateFrom_isCompact_isGδ Y) (isPiSystem_isCompact_isGδ Y) with
  | empty => simp
  | basic K hK =>
    obtain ⟨f, hf_bound, hf_anti, hf_lim⟩ :=
      exists_antitone_continuousMap_tendsto_indicator hK.1 hK.2
    have hKm : MeasurableSet K := by
      change MeasurableSet[TauCeti.baire Y] K
      rw [tauCeti_baire_eq_generateFrom_isCompact_isGδ Y]
      exact MeasurableSpace.measurableSet_generateFrom hK
    have h_real : μ₁.real K = μ₂.real K := by
      rw [measureReal_eq_iInf_integral_of_antitone μ₁ hKm (fun n ↦ (f n).measurable_baire)
          hf_bound hf_anti hf_lim,
        measureReal_eq_iInf_integral_of_antitone μ₂ hKm (fun n ↦ (f n).measurable_baire)
          hf_bound hf_anti hf_lim]
      simp_rw [h]
    rw [← ofReal_measureReal (μ := μ₁) (s := K), ← ofReal_measureReal (μ := μ₂) (s := K), h_real]
  | compl E hEm ih => rw [prob_compl_eq_one_sub hEm, prob_compl_eq_one_sub hEm, ih]
  | iUnion f hfd hfm ihf => rw [measure_iUnion hfd hfm, measure_iUnion hfd hfm]; simp_rw [ihf]

end BaireHelpers

namespace RegProbMeas

/-- **Unique regular Borel extension (uniqueness):** two regular Borel probability measures on a
compact Hausdorff space `Y` that agree on all Baire sets are equal
(Section 5.3, lines 6214–6216). -/
theorem ext_of_baire_eq {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ ν : RegProbMeas Y}
    (h : ∀ E : Set Y, MeasurableSet[TauCeti.baire Y] E → (μ : Measure Y) E = (ν : Measure Y) E) :
    μ = ν := by
  have hm : TauCeti.baire Y ≤ ‹MeasurableSpace Y› :=
    BorelSpace.measurable_eq (α := Y) ▸ TauCeti.baire_le_borel
  have htrim : (μ : Measure Y).trim hm = (ν : Measure Y).trim hm := by
    refine @Measure.ext Y (TauCeti.baire Y) _ _ fun E hE ↦ ?_
    rw [trim_measurableSet_eq hm hE, trim_measurableSet_eq hm hE, h E hE]
  have hint_real : ∀ g : C(Y, ℝ), ∫ y, g y ∂(μ : Measure Y) = ∫ y, g y ∂(ν : Measure Y) :=
    fun g ↦ by
      have hg_sm : StronglyMeasurable[TauCeti.baire Y] g := g.measurable_baire.stronglyMeasurable
      rw [integral_trim hm hg_sm, htrim, ← integral_trim hm hg_sm]
  have hint_complex : ∀ φ : C(Y, ℂ), ∫ y, φ y ∂(μ : Measure Y) = ∫ y, φ y ∂(ν : Measure Y) :=
    fun φ ↦ by
      let u : C(Y, ℝ) := ⟨fun y ↦ (φ y).re, Complex.continuous_re.comp φ.continuous⟩
      let v : C(Y, ℝ) := ⟨fun y ↦ (φ y).im, Complex.continuous_im.comp φ.continuous⟩
      have hre : ∀ ρ : RegProbMeas Y, (∫ y, φ y ∂(ρ : Measure Y)).re = ∫ y, u y ∂(ρ : Measure Y) :=
        fun ρ ↦ by simpa [u] using (integral_re (φ.integrable (ρ : Measure Y))).symm
      have him : ∀ ρ : RegProbMeas Y, (∫ y, φ y ∂(ρ : Measure Y)).im = ∫ y, v y ∂(ρ : Measure Y) :=
        fun ρ ↦ by simpa [v] using (integral_im (φ.integrable (ρ : Measure Y))).symm
      exact Complex.ext ((hre μ).trans ((hint_real u).trans (hre ν).symm))
        ((him μ).trans ((hint_real v).trans (him ν).symm))
  exact regProbMeasHomeomorphStateSpace.injective <| Subtype.ext <|
    DFunLike.ext _ _ fun φ ↦ by
      rw [regProbMeasHomeomorphStateSpace_apply, regProbMeasHomeomorphStateSpace_apply,
        hint_complex φ]

/-- **Unique regular Borel extension (existence and uniqueness):** every Baire probability measure
on a compact Hausdorff space `Y` extends uniquely to a regular Borel probability measure on `Y`
(Section 5.3, lines 6214–6216). -/
theorem existsUnique_of_baire {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ₀ : @Measure Y (TauCeti.baire Y)) [@IsProbabilityMeasure Y (TauCeti.baire Y) μ₀] :
    ∃! μ : RegProbMeas Y,
      ∀ E : Set Y, MeasurableSet[TauCeti.baire Y] E → (μ : Measure Y) E = μ₀ E := by
  let ψ : TauCeti.stateSpace C(Y, ℂ) := stateOfBaireMeasure μ₀
  let μ : RegProbMeas Y := regProbMeasHomeomorphStateSpace.symm ψ
  have hm : TauCeti.baire Y ≤ ‹MeasurableSpace Y› :=
    BorelSpace.measurable_eq (α := Y) ▸ TauCeti.baire_le_borel
  have htrim_prob : @IsProbabilityMeasure Y (TauCeti.baire Y) ((μ : Measure Y).trim hm) :=
    @IsProbabilityMeasure.mk Y (TauCeti.baire Y) _ (by
      rw [trim_measurableSet_eq hm (@MeasurableSet.univ Y (TauCeti.baire Y))]
      exact measure_univ)
  have hint_real : ∀ g : C(Y, ℝ),
      @integral Y ℝ _ _ (TauCeti.baire Y) ((μ : Measure Y).trim hm) g =
        @integral Y ℝ _ _ (TauCeti.baire Y) μ₀ g := by
    intro g
    rw [← integral_trim hm g.measurable_baire.stronglyMeasurable]
    have hc := integral_regProbMeasHomeomorphStateSpace_symm ψ (g.realToRCLike ℂ)
    have hre : (∫ y, (g.realToRCLike ℂ) y ∂(μ : Measure Y)).re = ∫ y, g y ∂(μ : Measure Y) := by
      simpa using (integral_re ((g.realToRCLike ℂ).integrable (μ : Measure Y))).symm
    rw [← hre, hc]
    exact stateOfBaireMeasure_apply_real μ₀ g
  have htrim_eq : (μ : Measure Y).trim hm = μ₀ :=
    @baire_eq_of_forall_continuous_integral_eq Y _ _ _ _ μ₀ htrim_prob ‹_› hint_real
  have h_eq : ∀ E : Set Y, MeasurableSet[TauCeti.baire Y] E → (μ : Measure Y) E = μ₀ E :=
    fun E hE ↦ by rw [← trim_measurableSet_eq hm hE, htrim_eq]
  exact ⟨μ, h_eq, fun ν hν ↦ ext_of_baire_eq fun E hE ↦ (hν E hE).trans (h_eq E hE).symm⟩

end RegProbMeas

end UniqueBaireExtension

end Papers.arxiv_1708_00091
