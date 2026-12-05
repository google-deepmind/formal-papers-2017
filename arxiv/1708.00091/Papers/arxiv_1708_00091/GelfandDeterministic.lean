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

public import Mathlib.Topology.Category.CompHaus.Basic
public import Papers.arxiv_1708_00091.CStarMaps

/-!
# Commutative Gelfand–Naimark Duality

Formalization of Section 3 ("An equivalence between spaces and algebraic structures",
`states_arXiv_v2.tex`, lines 2305–3418) of Arthur J. Parzygnat,
*"Discrete probabilistic and algebraic dynamics: a stochastic commutative Gelfand-Naimark Theorem"*,
`arXiv:1708.00091v2`.

## Main declarations

* **Spaces to algebras (`Section 3.1`)**: `continuousMapCCAlg`, `continuousMap_norm_eq_iSup_norm`,
  `continuousMapStarAlgHom`, `compHausToCCAlg`, `compHausToCCAlg_obj`.
* **Seminorms and weak-* topology (`Section 3.2`)**: `linearMapSeminorm`,
  `withSeminorms_isTopologicalAddGroup`, `withSeminorms_continuousSMul`,
  `withSeminorms_locallyConvexSpace`, `withSeminorms_t2Space_iff_separating`,
  `withSeminorms_single_t2Space_iff`, `strongDual_completeSpace`, `strongDual_opNorm_eq_sInf`,
  `linearDualSeminormFamily`, `linearDualSeminormFamily_separating`,
  `weakDual_seminormFamily_separating`, `strongDual_seminormFamily_separating`,
  `weakDual_hasBasis_ball`, `weakDual_tendsto_iff_forall_eval_tendsto`,
  `weakDual_topologicalSpace_eq_iInf_eval`, `weakDual_le_of_forall_continuous_eval`,
  `weakDual_isCompact_closedBall`.
* **Spectrum of a commutative Banach/$C^*$-algebra (`Section 3.3`)**:
  `characterSpace_map_one`, `characterSpace_ne_zero_of_isUnit`, `characterSpace_norm_apply_le`,
  `characterSpace_compactSpace`, `characterSpace_t2Space`, `characterSpace_nonempty`,
  `characterSpaceCompContinuous`, `tendsto_characterSpaceCompContinuous`, `cCAlgToCompHaus`,
  `cCAlgToCompHaus_obj`.
* **Gelfand transform and evaluation (`Section 3.4`)**: `gelfandTransform_norm_le`,
  `gelfandStarTransform_isometry`, `gelfandNatIso`, `evalHomeomorph`,
  `not_injective_continuousMapEval_of_not_t2Space`, `indiscreteBool_compactSpace`,
  `indiscreteBool_not_t2Space`, `indiscreteBool_evalChar_eq`, `evalNatIso`.
* **Commutative Gelfand–Naimark equivalence (`Section 3.5`)**: `gelfandNaimark_zigzag_compHaus`,
  `gelfandNaimark_zigzag_cCAlg`, `gelfandNaimarkEquiv`, `cCAlgOpEquivCompHaus`.

## Source correspondence

* Section 3: `GelfandDeterministic.lean`.
* Section 3.1, Example 3.1: `ContinuousMap.instCommCStarAlgebra`,
  `continuousMapCCAlg`, `ContinuousMap.norm_eq_iSup_norm`, `continuousMap_norm_eq_iSup_norm`.
* Proposition 3.3, Equation (3.4): `continuousMapStarAlgHom`,
  `continuousMapStarAlgHom_apply`.
* Notation 3.6, Proposition 3.7, Equation (3.8):
  `CompHaus`, `compHausToCCAlg`, `compHausToCCAlg_obj`, `compHausToCCAlg_map_apply`.
* Section 3.2, Definition 3.13, Example 3.15,
  Notation 3.18, Definition 3.19: `Seminorm`, `linearMapSeminorm`, `WithSeminorms`,
  `withSeminorms_single_t2Space_iff`.
* Proposition 3.21: `withSeminorms_isTopologicalAddGroup`,
  `withSeminorms_continuousSMul`, `withSeminorms_locallyConvexSpace`,
  `withSeminorms_t2Space_iff_separating`.
* Proposition 3.23: `StrongDual`, `strongDual_completeSpace`,
  `strongDual_opNorm_eq_sInf`.
* Proposition 3.26: `linearDualSeminormFamily`,
  `linearDualSeminormFamily_separating`, `weakDual_seminormFamily_separating`,
  `strongDual_seminormFamily_separating`.
* Proposition 3.29: `weakDual_hasBasis_ball`.
* Proposition 3.32: `weakDual_tendsto_iff_forall_eval_tendsto`.
* Weakest topology characterization & Banach–Alaoglu (`lines 2727–2758`):
  `weakDual_topologicalSpace_eq_iInf_eval`, `weakDual_le_of_forall_continuous_eval`,
  `weakDual_isCompact_closedBall`.
* Definition 3.38: `WeakDual.characterSpace`.
* Proposition 3.41: `characterSpace_map_one`, `characterSpace_ne_zero_of_isUnit`,
  `characterSpace_norm_apply_le`.
* Spectrum compactness, Hausdorffness, and nonemptiness (`line 2833`):
  `characterSpace_compactSpace`, `characterSpace_t2Space`, `characterSpace_nonempty`.
* Proposition 3.43, Equation (3.44):
  `characterSpaceCompContinuous`, `characterSpaceCompContinuous_apply`,
  `tendsto_characterSpaceCompContinuous`.
* Proposition 3.50: `cCAlgToCompHaus`, `cCAlgToCompHaus_obj`,
  `cCAlgToCompHaus_map_apply`.
* Notation 3.55, Equation (3.56), Proposition 3.57:
  `WeakDual.gelfandTransform`, `gelfandTransform_norm_le`, `gelfandTransform_isometry`,
  `gelfandTransform_bijective`, `gelfandStarTransform`, `gelfandStarTransform_isometry`.
* Proposition 3.59: `gelfandNatIso`, `gelfandNatIso_hom_app_apply`.
* Proposition 3.63, Equation (3.64): `evalHomeomorph`, `evalHomeomorph_apply`.
* Remark 3.65: `not_injective_continuousMapEval_of_not_t2Space`,
  `indiscreteBool_compactSpace`, `indiscreteBool_not_t2Space`, `indiscreteBool_evalChar_eq`.
* Proposition 3.66: `evalNatIso`, `evalNatIso_hom_app_apply`.
* Adjoint equivalence and zig-zag identities (`lines 3259–3418`):
  `gelfandNaimark_zigzag_compHaus`, `gelfandNaimark_zigzag_cCAlg`, `gelfandNaimarkEquiv`,
  `cCAlgOpEquivCompHaus`.

-/

@[expose] public section

open CategoryTheory Filter Topology
open scoped ComplexOrder CStarAlgebra

namespace Papers.arxiv_1708_00091

universe u

section SpacesToAlgebras

/-- Bundle `C(X, ℂ)` as an object of `cCAlg` for any compact topological space `X`, without
requiring `T2Space X` (Example 3.1). -/
noncomputable def continuousMapCCAlg (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    cCAlg.{u} :=
  cCAlg.of C(X, ℂ)

/-- Carrier unfolding for `continuousMapCCAlg`. -/
lemma continuousMapCCAlg_coe (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    (continuousMapCCAlg X : Type u) = C(X, ℂ) := rfl

/-- The uniform norm on `C(X, ℂ)` is the supremum of pointwise norms (Example 3.1). -/
theorem continuousMap_norm_eq_iSup_norm {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (φ : C(X, ℂ)) : ‖φ‖ = ⨆ x : X, ‖φ x‖ :=
  ContinuousMap.norm_eq_iSup_norm φ

/-- Precomposition $C^f(\varphi) = \varphi \circ f$ along a continuous map $f : C(X, Y)$ as a
unital $*$-homomorphism $C(Y, \mathbb{C}) \to^\star C(X, \mathbb{C})$
(Proposition 3.3, Equation (3.4)). -/
noncomputable def continuousMapStarAlgHom {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : C(Y, ℂ) →⋆ₐ[ℂ] C(X, ℂ) :=
  f.compStarAlgHom' ℂ ℂ

/-- Underlying continuous-map composition formula for `continuousMapStarAlgHom`. -/
lemma continuousMapStarAlgHom_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (φ : C(Y, ℂ)) : continuousMapStarAlgHom f φ = φ.comp f := rfl

@[simp]
lemma continuousMapStarAlgHom_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (φ : C(Y, ℂ)) (x : X) : continuousMapStarAlgHom f φ x = φ (f x) := rfl

/-- The contravariant functor $C : \mathcal{H}^{\op} \to \mathbf{cC\text{*-}Alg}$ sending
$X \mapsto C(X, \mathbb{C})$ and $f \mapsto (\varphi \mapsto \varphi \circ f)$
(Notation 3.6, Proposition 3.7, Equation (3.8)). -/
noncomputable def compHausToCCAlg : CompHaus.{u}ᵒᵖ ⥤ cCAlg.{u} where
  obj X := cCAlg.of C(X.unop, ℂ)
  map f := (ConcreteCategory.hom f.unop).compStarAlgHom' ℂ ℂ
  map_id _ := StarAlgHom.ext fun _ ↦ ContinuousMap.ext fun _ ↦ by simp; rfl
  map_comp _ _ := StarAlgHom.ext fun _ ↦ ContinuousMap.ext fun _ ↦ by simp; rfl

/-- Carrier unfolding for `compHausToCCAlg.obj` (deliberately untagged to avoid `simpNF`). -/
lemma compHausToCCAlg_obj (X : CompHaus.{u}ᵒᵖ) :
    (compHausToCCAlg.obj X : Type u) = C(X.unop, ℂ) := rfl

@[simp]
lemma compHausToCCAlg_map_apply {X Y : CompHaus.{u}ᵒᵖ} (f : X ⟶ Y) (φ : C(X.unop, ℂ)) :
    (compHausToCCAlg.map f φ : C(Y.unop, ℂ)) =
      φ.comp (ConcreteCategory.hom (C := CompHaus.{u}) f.unop) := rfl

end SpacesToAlgebras

section TopologicalPreliminaries

/-- A complex-linear map `φ : V →ₗ[ℂ] W` into a normed space induces a seminorm `v ↦ ‖φ v‖`. -/
noncomputable def linearMapSeminorm {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [SeminormedAddCommGroup W] [NormedSpace ℂ W] (φ : V →ₗ[ℂ] W) : Seminorm ℂ V :=
  (normSeminorm ℂ W).comp φ

@[simp]
lemma linearMapSeminorm_apply {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [SeminormedAddCommGroup W] [NormedSpace ℂ W] (φ : V →ₗ[ℂ] W) (v : V) :
    linearMapSeminorm φ v = ‖φ v‖ := rfl

/-- A space whose topology is induced by a family of complex seminorms has continuous addition
(Proposition 3.21). -/
theorem withSeminorms_isTopologicalAddGroup {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] {p : SeminormFamily ℂ E ι} (hp : WithSeminorms p) :
    IsTopologicalAddGroup E :=
  hp.isTopologicalAddGroup

/-- A space whose topology is induced by a family of complex seminorms has continuous scalar
multiplication (Proposition 3.21). -/
theorem withSeminorms_continuousSMul {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] {p : SeminormFamily ℂ E ι} (hp : WithSeminorms p) :
    ContinuousSMul ℂ E :=
  hp.continuousSMul

/-- A space whose topology is induced by a family of complex seminorms is locally convex
(Proposition 3.21). -/
theorem withSeminorms_locallyConvexSpace {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace E] {p : SeminormFamily ℂ E ι}
    (hp : WithSeminorms p) : LocallyConvexSpace ℝ E :=
  hp.toLocallyConvexSpace

/-- A space whose topology is induced by a family of complex seminorms is Hausdorff if and only if
the family separates points (Proposition 3.21). -/
theorem withSeminorms_t2Space_iff_separating {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] {p : SeminormFamily ℂ E ι} (hp : WithSeminorms p) :
    T2Space E ↔ ∀ x : E, x ≠ 0 → ∃ i, p i x ≠ 0 := by
  have hgrp : IsTopologicalAddGroup E := hp.isTopologicalAddGroup
  refine ⟨fun _ ↦ hp.separating_iff_T1.mpr inferInstance, fun hsep ↦ ?_⟩
  have ht1 : T1Space E := hp.separating_iff_T1.mp hsep
  infer_instance

/-- A topology induced by a single seminorm is Hausdorff if and only if the seminorm is a norm
(Example 3.15). -/
theorem withSeminorms_single_t2Space_iff {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] {p : Seminorm ℂ E} (hp : WithSeminorms (fun _ : Unit ↦ p)) :
    T2Space E ↔ ∀ x : E, x ≠ 0 → p x ≠ 0 := by
  rw [withSeminorms_t2Space_iff_separating hp]
  exact ⟨fun h x hx ↦ let ⟨_, hi⟩ := h x hx; hi, fun h x hx ↦ ⟨(), h x hx⟩⟩

/-- The topological dual `StrongDual ℂ V` of a complex normed space is complete
(Proposition 3.23). -/
theorem strongDual_completeSpace (V : Type*) [SeminormedAddCommGroup V] [NormedSpace ℂ V] :
    CompleteSpace (StrongDual ℂ V) :=
  inferInstance

/-- Operator norm characterization on `StrongDual ℂ V` (Proposition 3.23). -/
theorem strongDual_opNorm_eq_sInf {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℂ V]
    (χ : StrongDual ℂ V) :
    ‖χ‖ = sInf { M : ℝ | 0 ≤ M ∧ ∀ v : V, ‖χ v‖ ≤ M * ‖v‖ } :=
  ContinuousLinearMap.norm_def χ

/-- The seminorm family `‖χ‖_v = ‖χ v‖` on the algebraic dual `Module.Dual ℂ V`
(Proposition 3.26). -/
noncomputable def linearDualSeminormFamily (V : Type*) [AddCommGroup V] [Module ℂ V] :
    SeminormFamily ℂ (Module.Dual ℂ V) V :=
  fun v ↦ linearMapSeminorm (Module.Dual.eval ℂ V v)

@[simp]
lemma linearDualSeminormFamily_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : V) (χ : Module.Dual ℂ V) : linearDualSeminormFamily V v χ = ‖χ v‖ := rfl

/-- The evaluation seminorms separate points on the algebraic dual `Module.Dual ℂ V`
(Proposition 3.26). -/
theorem linearDualSeminormFamily_separating (V : Type*) [AddCommGroup V] [Module ℂ V] :
    ∀ χ : Module.Dual ℂ V, χ ≠ 0 → ∃ v : V, linearDualSeminormFamily V v χ ≠ 0 := by
  intro χ hχ
  by_contra! hall
  apply hχ
  ext v
  exact norm_eq_zero.mp (hall v)

/-- `WeakDual.seminormFamily ℂ V` separates points on `WeakDual ℂ V`
(Proposition 3.26). -/
theorem weakDual_seminormFamily_separating (V : Type*) [SeminormedAddCommGroup V]
    [NormedSpace ℂ V] :
    ∀ χ : WeakDual ℂ V, χ ≠ 0 → ∃ v : V, WeakDual.seminormFamily ℂ V v χ ≠ 0 := by
  intro χ hχ
  by_contra! hall
  apply hχ
  refine DFunLike.ext _ _ fun v ↦ ?_
  exact norm_eq_zero.mp (hall v)

/-- `WeakDual.seminormFamily ℂ V` separates points on `StrongDual ℂ V`
(Proposition 3.26). -/
theorem strongDual_seminormFamily_separating (V : Type*) [SeminormedAddCommGroup V]
    [NormedSpace ℂ V] :
    ∀ χ : StrongDual ℂ V, χ ≠ 0 →
      ∃ v : V, WeakDual.seminormFamily ℂ V v (StrongDual.toWeakDual χ) ≠ 0 := by
  intro χ hχ
  by_contra! hall
  apply hχ
  ext v
  exact norm_eq_zero.mp (hall v)

/-- Finite intersections of seminorm open balls form a neighborhood basis in the weak-* topology
(Proposition 3.29). -/
theorem weakDual_hasBasis_ball {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℂ V]
    (χ : WeakDual ℂ V) :
    (𝓝 χ).HasBasis (fun sr : Finset V × ℝ ↦ 0 < sr.2)
      fun sr ↦ ⋂ v ∈ sr.1, {ξ : WeakDual ℂ V | ‖χ v - ξ v‖ < sr.2} := by
  refine (WeakDual.withSeminorms ℂ V).hasBasis_ball.congr (fun _ ↦ Iff.rfl) ?_
  intro ⟨s, r⟩ hr
  ext ξ
  rw [Seminorm.ball_finset_sup_eq_iInter _ _ _ hr]
  simp only [Set.mem_iInter, Seminorm.mem_ball, WeakDual.seminormFamily_apply,
    Set.mem_ofPred_eq]
  refine forall₂_congr fun v _ ↦ ?_
  rw [show (ξ - χ) v = ξ v - χ v from rfl, norm_sub_rev]

/-- Convergence in the weak-* topology is equivalent to pointwise evaluation convergence
(Proposition 3.32). -/
theorem weakDual_tendsto_iff_forall_eval_tendsto {Θ V : Type*} {F : Filter Θ}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {χ : Θ → WeakDual ℂ V} {χ₀ : WeakDual ℂ V} :
    Tendsto χ F (𝓝 χ₀) ↔ ∀ v : V, Tendsto (fun θ ↦ χ θ v) F (𝓝 (χ₀ v)) :=
  tendsto_iff_forall_eval_tendsto_topDualPairing

/-- The weak-* topology equals the infimum of the topologies induced by the evaluation maps
$\mathrm{ev}_v : V^* \to \mathbb{C}$ (`line 2727`). -/
theorem weakDual_topologicalSpace_eq_iInf_eval (V : Type*) [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] :
    instTopologicalSpaceWeakDual ℂ V =
      ⨅ v : V, TopologicalSpace.induced (fun χ : WeakDual ℂ V ↦ χ v) inferInstance := by
  change TopologicalSpace.induced (fun (χ : WeakDual ℂ V) (v : V) ↦ χ v)
      Pi.topologicalSpace = _
  simp_rw [Pi.topologicalSpace, induced_iInf, induced_compose, Function.comp_def]

/-- The weak-* topology is the weakest (coarsest) topology making every evaluation map continuous
(`line 2727`). -/
theorem weakDual_le_of_forall_continuous_eval (V : Type*) [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] (t : TopologicalSpace (WeakDual ℂ V))
    (ht : ∀ v : V, Continuous[t, inferInstance] (fun χ : WeakDual ℂ V ↦ χ v)) :
    t ≤ instTopologicalSpaceWeakDual ℂ V :=
  le_of_le_of_eq (le_iInf fun v ↦ (ht v).le_induced) (weakDual_topologicalSpace_eq_iInf_eval V).symm

/-- Banach–Alaoglu theorem: closed norm balls in `StrongDual ℂ V` are weak-* compact in
`WeakDual ℂ V` (`line 2745`). -/
theorem weakDual_isCompact_closedBall (V : Type*) [SeminormedAddCommGroup V] [NormedSpace ℂ V]
    (r : ℝ) :
    IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ V) r) :=
  WeakDual.isCompact_closedBall 0 r

end TopologicalPreliminaries

section CharacterSpaceSection

/-- Every character maps the unit `1` to `1` (Proposition 3.41). -/
theorem characterSpace_map_one {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (χ : WeakDual.characterSpace ℂ A) : χ 1 = 1 :=
  map_one χ

/-- Every character maps invertible elements to nonzero complex numbers
(Proposition 3.41). -/
theorem characterSpace_ne_zero_of_isUnit {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (χ : WeakDual.characterSpace ℂ A) {a : A} (ha : IsUnit a) : χ a ≠ 0 :=
  (IsUnit.map χ ha).ne_zero

/-- Every character on a complex Banach algebra is contractive: `‖χ a‖ ≤ ‖a‖`
(Proposition 3.41). -/
theorem characterSpace_norm_apply_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (χ : WeakDual.characterSpace ℂ A) (a : A) : ‖χ a‖ ≤ ‖a‖ := by
  have hmem : χ a ∈ spectrum ℂ a := WeakDual.CharacterSpace.apply_mem_spectrum χ a
  have hle_spec : (‖χ a‖₊ : ENNReal) ≤ spectralRadius ℂ a := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun z _ ↦ (‖z‖₊ : ENNReal)) (χ a) hmem
  have hle_real : (‖χ a‖₊ : ENNReal) ≤ ENNReal.ofReal ‖a‖ := by
    refine hle_spec.trans ?_
    rw [spectrum.spectralRadius_eq_gelfandRadius a]
    exact ENNReal.ofReal_le_ofReal (gelfandRadius_le_norm a)
  have hle_toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_real
  rwa [toReal_coe_nnNorm, ENNReal.toReal_ofReal (norm_nonneg a)] at hle_toReal

/-- The character space of a complex Banach algebra is compact (`line 2833`). -/
theorem characterSpace_compactSpace (A : Type*) [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] : CompactSpace (WeakDual.characterSpace ℂ A) :=
  inferInstance

/-- The character space of a complex Banach algebra is Hausdorff (`line 2833`). -/
theorem characterSpace_t2Space (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] :
    T2Space (WeakDual.characterSpace ℂ A) :=
  inferInstance

/-- The character space of a nontrivial commutative complex Banach algebra is nonempty
(`line 2833`). -/
theorem characterSpace_nonempty (A : Type*) [NormedCommRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [Nontrivial A] : Nonempty (WeakDual.characterSpace ℂ A) :=
  inferInstance

/-- Precomposition $\sigma^f(\chi) = \chi \circ f$ along a unital $*$-homomorphism
$f : B \to^\star A$ as a continuous map $\sigma(A) \to \sigma(B)$
(Proposition 3.43, Equation (3.44)). -/
noncomputable def characterSpaceCompContinuous {A B : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarRing A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [StarRing B]
    (f : B →⋆ₐ[ℂ] A) : C(WeakDual.characterSpace ℂ A, WeakDual.characterSpace ℂ B) :=
  WeakDual.CharacterSpace.compContinuousMap f

@[simp]
lemma characterSpaceCompContinuous_apply {A B : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarRing A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [StarRing B]
    (f : B →⋆ₐ[ℂ] A) (χ : WeakDual.characterSpace ℂ A) (b : B) :
    characterSpaceCompContinuous f χ b = χ (f b) := rfl

/-- Net/filter continuity of $\sigma^f$ via pointwise weak-* convergence
(Proposition 3.43). -/
theorem tendsto_characterSpaceCompContinuous {Θ A B : Type*} {F : Filter Θ}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [StarRing A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [StarRing B]
    (f : B →⋆ₐ[ℂ] A) {χ : Θ → WeakDual.characterSpace ℂ A}
    {χ₀ : WeakDual.characterSpace ℂ A} (hχ : Tendsto χ F (𝓝 χ₀)) :
    Tendsto (fun θ ↦ characterSpaceCompContinuous f (χ θ)) F
      (𝓝 (characterSpaceCompContinuous f χ₀)) := by
  have hindA : Topology.IsInducing
      (Subtype.val : WeakDual.characterSpace ℂ A → WeakDual ℂ A) := ⟨rfl⟩
  have hindB : Topology.IsInducing
      (Subtype.val : WeakDual.characterSpace ℂ B → WeakDual ℂ B) := ⟨rfl⟩
  rw [hindA.tendsto_nhds_iff, weakDual_tendsto_iff_forall_eval_tendsto] at hχ
  rw [hindB.tendsto_nhds_iff, weakDual_tendsto_iff_forall_eval_tendsto]
  intro b
  exact hχ (f b)

/-- The contravariant spectrum functor $\sigma : \mathbf{cC\text{*-}Alg}^{\op} \to \mathcal{H}$
sending $A \mapsto \sigma(A)$ and $f \mapsto \sigma^f$ (Proposition 3.50). -/
noncomputable def cCAlgToCompHaus : cCAlg.{u}ᵒᵖ ⥤ CompHaus.{u} where
  obj A := CompHaus.of (WeakDual.characterSpace ℂ A.unop)
  map f := ConcreteCategory.ofHom (WeakDual.CharacterSpace.compContinuousMap f.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- Carrier unfolding for `cCAlgToCompHaus.obj` (deliberately untagged to avoid `simpNF`). -/
lemma cCAlgToCompHaus_obj (A : cCAlg.{u}ᵒᵖ) :
    (cCAlgToCompHaus.obj A : Type u) = WeakDual.characterSpace ℂ A.unop := rfl

@[simp]
lemma cCAlgToCompHaus_map_apply {A B : cCAlg.{u}ᵒᵖ} (f : A ⟶ B)
    (χ : WeakDual.characterSpace ℂ A.unop) :
    (cCAlgToCompHaus.map f χ : WeakDual.characterSpace ℂ B.unop) =
      characterSpaceCompContinuous f.unop χ := rfl

end CharacterSpaceSection

section GelfandTransformSection

/-- The Gelfand transform on a commutative complex Banach algebra is contractive
(Notation 3.55, Equation (3.56), Proposition 3.57). -/
theorem gelfandTransform_norm_le {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (a : A) : ‖WeakDual.gelfandTransform ℂ A a‖ ≤ ‖a‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg a)]
  intro χ
  exact characterSpace_norm_apply_le χ a

/-- On a commutative complex $C^*$-algebra, `gelfandStarTransform A` is an isometry
(Proposition 3.57). -/
theorem gelfandStarTransform_isometry (A : Type*) [CommCStarAlgebra A] :
    Isometry (gelfandStarTransform A) :=
  gelfandTransform_isometry A

/-- The Gelfand transform natural isomorphism
$\Gamma : \mathrm{id}_{\mathbf{cC\text{*-}Alg}} \Rightarrow C \circ \sigma$
(Proposition 3.59). -/
noncomputable def gelfandNatIso :
    𝟭 cCAlg.{u} ≅ cCAlgToCompHaus.{u}.rightOp ⋙ compHausToCCAlg.{u} :=
  NatIso.ofComponents
    (fun A ↦
      { hom := (gelfandStarTransform A).toStarAlgHom
        inv := (gelfandStarTransform A).symm.toStarAlgHom
        hom_inv_id := cCAlg.hom_ext fun a ↦ (gelfandStarTransform A).symm_apply_apply a
        inv_hom_id := cCAlg.hom_ext fun φ ↦ (gelfandStarTransform A).apply_symm_apply φ })
    fun f ↦ gelfandStarTransform_naturality f

/-- Component formula for `gelfandNatIso.hom`. -/
lemma gelfandNatIso_hom_app_apply (A : cCAlg.{u}) (a : A) :
    (gelfandNatIso.hom.app A a : C(WeakDual.characterSpace ℂ A, ℂ)) =
      gelfandStarTransform A a := rfl

/-- Left-inverse component identity for `gelfandNatIso`. -/
lemma gelfandNatIso_inv_hom_apply (A : cCAlg.{u}) (a : A) :
    gelfandNatIso.inv.app A (gelfandNatIso.hom.app A a) = a :=
  (gelfandStarTransform A).symm_apply_apply a

/-- The canonical evaluation homeomorphism $h_X : X \simeq_t \sigma(C(X, \mathbb{C}))$
for a compact Hausdorff space $X$ (Proposition 3.63, Equation (3.64)). -/
noncomputable def evalHomeomorph (X : CompHaus.{u}) :
    X ≃ₜ WeakDual.characterSpace ℂ C(X, ℂ) :=
  WeakDual.CharacterSpace.homeoEval X ℂ

@[simp]
lemma evalHomeomorph_apply (X : CompHaus.{u}) (x : X) (φ : C(X, ℂ)) :
    evalHomeomorph X x φ = φ x := rfl

/-- If a topological space is not Hausdorff, then continuous $\mathbb{C}$-valued functions cannot
separate all distinct points, so `WeakDual.CharacterSpace.continuousMapEval X ℂ` is not
injective (Remark 3.65). -/
theorem not_injective_continuousMapEval_of_not_t2Space (X : Type*) [TopologicalSpace X]
    (h : ¬ T2Space X) :
    ¬ Function.Injective (WeakDual.CharacterSpace.continuousMapEval X ℂ) := by
  rw [t2Space_iff, Pairwise] at h
  push Not at h
  obtain ⟨x, y, hne, hnotsep⟩ := h
  intro hinj
  have hev : WeakDual.CharacterSpace.continuousMapEval X ℂ x ≠
      WeakDual.CharacterSpace.continuousMapEval X ℂ y := fun heq ↦ hne (hinj heq)
  rw [DFunLike.ne_iff] at hev
  obtain ⟨φ, hφ⟩ := hev
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hφ
  exact hnotsep (φ ⁻¹' U) (φ ⁻¹' V) (hU.preimage φ.continuous) (hV.preimage φ.continuous)
    hxU hyV (hUV.preimage φ)

/-- `Bool` with the indiscrete topology `⊤` is compact (Remark 3.65). -/
theorem indiscreteBool_compactSpace : @CompactSpace Bool ⊤ := by
  let _ : TopologicalSpace Bool := ⊤
  exact Finite.compactSpace

/-- `Bool` with the indiscrete topology `⊤` is not Hausdorff (Remark 3.65). -/
theorem indiscreteBool_not_t2Space : ¬ @T2Space Bool ⊤ := by
  let _ : TopologicalSpace Bool := ⊤
  intro ht2
  obtain ⟨U, V, hU, hV, hfU, htV, hUV⟩ := @t2_separation Bool ⊤ ht2 false true Bool.false_ne_true
  rw [TopologicalSpace.isOpen_top_iff] at hU hV
  rcases hU with rfl | rfl <;> rcases hV with rfl | rfl
  · exact hfU
  · exact hfU
  · exact htV
  · exact hUV.ne_of_mem hfU (Set.mem_univ _) rfl

/-- On `Bool` with the indiscrete topology `⊤`, `false ≠ true` yet their evaluation characters on
`C(Bool, ℂ)` coincide (Remark 3.65). -/
theorem indiscreteBool_evalChar_eq :
    let _ : TopologicalSpace Bool := ⊤
    (false : Bool) ≠ true ∧
      WeakDual.CharacterSpace.continuousMapEval Bool ℂ false =
        WeakDual.CharacterSpace.continuousMapEval Bool ℂ true := by
  let _ : TopologicalSpace Bool := ⊤
  refine ⟨Bool.false_ne_true, ?_⟩
  ext φ
  simp only [WeakDual.CharacterSpace.continuousMapEval_apply_apply]
  have hconst : ∀ b : Bool, φ b = φ false := fun b ↦ by
    by_contra hne
    have hopen : IsOpen (φ ⁻¹' ({φ b}ᶜ)) := isClosed_singleton.isOpen_compl.preimage φ.continuous
    rw [TopologicalSpace.isOpen_top_iff] at hopen
    rcases hopen with hemp | huniv
    · have hf : false ∈ φ ⁻¹' ({φ b}ᶜ) := by simp [Ne.symm hne]
      rw [hemp] at hf
      exact hf
    · have hb : b ∈ φ ⁻¹' ({φ b}ᶜ) := huniv ▸ Set.mem_univ b
      simp at hb
  exact (hconst true).symm

/-- The evaluation natural isomorphism
$h : \mathrm{id}_{\mathcal{H}} \Rightarrow \sigma \circ C$
(Proposition 3.66). -/
noncomputable def evalNatIso :
    𝟭 CompHaus.{u} ≅ compHausToCCAlg.{u}.rightOp ⋙ cCAlgToCompHaus.{u} :=
  NatIso.ofComponents
    (fun X ↦
      { hom := ConcreteCategory.ofHom (C := CompHaus.{u}) (X := X)
          (Y := cCAlgToCompHaus.obj (Opposite.op (compHausToCCAlg.obj (Opposite.op X))))
          (evalHomeomorph X : C(X, WeakDual.characterSpace ℂ C(X, ℂ)))
        inv := ConcreteCategory.ofHom (C := CompHaus.{u})
          (X := cCAlgToCompHaus.obj (Opposite.op (compHausToCCAlg.obj (Opposite.op X)))) (Y := X)
          ((evalHomeomorph X).symm : C(WeakDual.characterSpace ℂ C(X, ℂ), X))
        hom_inv_id := ConcreteCategory.hom_ext _ _ fun x ↦ (evalHomeomorph X).symm_apply_apply x
        inv_hom_id := ConcreteCategory.hom_ext _ _ fun χ ↦ (evalHomeomorph X).apply_symm_apply χ })
    fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext <| DFunLike.ext _ _ fun _ ↦ rfl

/-- Component formula for `evalNatIso.hom`. -/
lemma evalNatIso_hom_app_apply (X : CompHaus.{u}) (x : X) :
    (evalNatIso.hom.app X x : WeakDual.characterSpace ℂ C(X, ℂ)) = evalHomeomorph X x := rfl

end GelfandTransformSection

section GelfandNaimarkEquivalence

/-- First Gelfand–Naimark zig-zag triangle identity (`lines 3317–3360`):
$C(h_X) \circ \Gamma_{C(X)} = \mathrm{id}_{C(X)}$ for every $X \in \mathcal{H}$. -/
theorem gelfandNaimark_zigzag_compHaus (X : CompHaus.{u}) :
    gelfandNatIso.hom.app (compHausToCCAlg.obj (Opposite.op X)) ≫
      compHausToCCAlg.map (evalNatIso.hom.app X).op =
        𝟙 (compHausToCCAlg.obj (Opposite.op X)) := by
  refine cCAlg.hom_ext fun φ ↦ ContinuousMap.ext fun x ↦ ?_
  rfl

/-- Second Gelfand–Naimark zig-zag triangle identity (`lines 3389–3401`):
$\sigma(\Gamma_A) \circ h_{\sigma(A)} = \mathrm{id}_{\sigma(A)}$ for every
$A \in \mathbf{cC\text{*-}Alg}$. -/
theorem gelfandNaimark_zigzag_cCAlg (A : cCAlg.{u}) :
    evalNatIso.hom.app (cCAlgToCompHaus.obj (Opposite.op A)) ≫
      cCAlgToCompHaus.map (gelfandNatIso.hom.app A).op =
        𝟙 (cCAlgToCompHaus.obj (Opposite.op A)) := by
  refine ConcreteCategory.hom_ext _ _ fun χ ↦ Subtype.ext <| DFunLike.ext _ _ fun a ↦ rfl

/-- The commutative Gelfand–Naimark adjoint equivalence
$\mathcal{H} \simeq \mathbf{cC\text{*-}Alg}^{\op}$ (`lines 3268–3402`). -/
noncomputable def gelfandNaimarkEquiv : CompHaus.{u} ≌ cCAlg.{u}ᵒᵖ where
  functor := compHausToCCAlg.{u}.rightOp
  inverse := cCAlgToCompHaus.{u}
  unitIso := evalNatIso.{u}
  counitIso :=
    NatIso.ofComponents
      (fun A ↦ (gelfandNatIso.{u}.app A.unop).op)
      (fun {A B} f ↦ by
        refine Quiver.Hom.unop_inj ?_
        exact (gelfandNatIso.{u}.hom.naturality f.unop).symm)
  functor_unitIso_comp X := by
    refine Quiver.Hom.unop_inj ?_
    exact gelfandNaimark_zigzag_compHaus X

/-- The dual commutative Gelfand–Naimark adjoint equivalence
$\mathbf{cC\text{*-}Alg}^{\op} \simeq \mathcal{H}$ (`lines 3268–3278`). -/
noncomputable def cCAlgOpEquivCompHaus : cCAlg.{u}ᵒᵖ ≌ CompHaus.{u} :=
  gelfandNaimarkEquiv.symm

end GelfandNaimarkEquivalence

end Papers.arxiv_1708_00091
