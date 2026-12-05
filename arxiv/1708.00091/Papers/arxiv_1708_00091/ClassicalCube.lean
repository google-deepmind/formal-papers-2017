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

public import Papers.arxiv_1708_00091.ExamplesAndFiniteEquiv
public import Papers.arxiv_1708_00091.StochasticGelfand

/-!
# The Classical Cube of Deterministic and Stochastic Dualities

Completes the face commutativity of the classical cube in Section 5.1 ("Categories of classical
and quantum dynamics", `states_arXiv_v2.tex`, lines 5831–5931) of
Arthur J. Parzygnat, *"Discrete probabilistic and algebraic dynamics: a stochastic commutative
Gelfand-Naimark Theorem"*, `arXiv:1708.00091v2`.

## Main declarations

* `classicalCube_bottom_face_iso`: natural isomorphism completing the bottom face of the classical
  cube (`FinSetStochᵒᵖ ⥤ CompHausStochᵒᵖ ⥤ cCAlgPos` vs `FinSetStochᵒᵖ ⥤ fdcCAlgPos ⥤ cCAlgPos`).
* `classicalCube_front_face`: strict commutativity of the front face (`FinSetFunᵒᵖ` /
  `FinSetStochᵒᵖ` / `fdcCAlg` / `fdcCAlgPos`).
* `classicalCube_back_face_C`, `classicalCube_back_face_sigma`: strict commutativity of the back
  face in both the continuous-function direction `C` and the spectrum direction `σ`.
* `classicalCube_right_face`: strict commutativity of the right face (`fdcCAlg` / `cCAlg` /
  `fdcCAlgPos` / `cCAlgPos`).

## Source correspondence

* `states_arXiv_v2.tex` (Section 5.1, lines 5831–5931):
  * Bottom face (lines 5835–5865): `classicalCube_bottom_face_iso`.
  * Front face: `classicalCube_front_face` (from `finSetFunToFdcCAlg_comp_inclusion`).
  * Back face: `classicalCube_back_face_C` (from `compHausToCCAlg_comp_cCAlgToCCAlgPos_eq`),
    `classicalCube_back_face_sigma` (from `cCAlgToCompHaus_comp_delta_eq`).
  * Right face: `classicalCube_right_face` (from `quantumCube_left_face`).
  * Left face and top face: `classicalCube_left_face`, `classicalCube_top_face_iso`
    (in `ExamplesAndFiniteEquiv.lean`).
  * Quantum cube extension (lines 5887–5931) and slice category `CPCAlg/ℂ` (lines 5948–5957):
    `quantumCube_*_face`, `StateEvolutionCat`, `stateEvolutionObjEquiv`, `stateEvolutionHomEquiv`
    (in `ExamplesAndFiniteEquiv.lean`).

-/

public section

noncomputable section

open CategoryTheory MeasureTheory
open scoped BigOperators ComplexOrder ENNReal

namespace Papers.arxiv_1708_00091

universe u

section ClassicalCube

private lemma integral_toProbabilityMeasure_discrete {X : Type u} [Fintype X]
    {m : MeasurableSpace X} [DiscreteMeasurableSpace X] (p : FinProbMeas X) (φ : X → ℂ) :
    ∫ x, φ x ∂(p.toProbabilityMeasure : Measure X) = ∑ x : X, (p x : ℂ) * φ x := by
  rw [integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change (p.toPMF.toMeasure.real {x}) • φ x = (p x : ℂ) * φ x
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
    FinProbMeas.toPMF_apply, ENNReal.toReal_ofReal (p.apply_nonneg x), Complex.real_smul]

/-- Bottom face of the classical cube (Section 5.1): natural isomorphism
$C \circ (\mathbf{FinSetStoch}^{\op} \hookrightarrow \mathcal{H}_{\mathrm{Stoch}}^{\op}) \cong
(\mathbf{fdcC\text{*-}AlgPos} \hookrightarrow \mathbf{cC\text{*-}AlgPos}) \circ C_{\mathrm{fin}}$.
-/
def classicalCube_bottom_face_iso :
    finSetStochToCompHausStoch.{u}.op ⋙ compHausStochToCCAlgPos.{u} ≅
      finSetStochToFdcCAlgPos.{u} ⋙ fdcCAlgPosToCCAlgPos.{u} :=
  NatIso.ofComponents
    (fun X ↦
      let Z : CompHausStoch.{u} := (finSetStochToCompHausStoch.op.obj X).unop
      have : DiscreteTopology Z := ⟨rfl⟩
      let fwd : C(Z, ℂ) →⋆ₐ[ℂ] (X.unop → ℂ) :=
        { toFun := fun (φ : C(Z, ℂ)) ↦ (φ : X.unop → ℂ),
          map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
          map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl, map_star' := fun _ ↦ rfl }
      let bwd : (X.unop → ℂ) →⋆ₐ[ℂ] C(Z, ℂ) :=
        { toFun := fun f ↦ (⟨f, continuous_of_discreteTopology⟩ : C(Z, ℂ)),
          map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
          map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl, map_star' := fun _ ↦ rfl }
      { hom := starAlgHomToUnitalCPHom fwd
        inv := starAlgHomToUnitalCPHom bwd
        hom_inv_id := cCAlgPos.hom_ext fun _ ↦ ContinuousMap.ext fun _ ↦ rfl
        inv_hom_id := cCAlgPos.hom_ext fun _ ↦ funext fun _ ↦ rfl })
    fun {X Y} f ↦ by
      refine cCAlgPos.hom_ext fun φ ↦ funext fun y ↦ ?_
      let _ : Fintype X.unop := X.unop.fintype
      let ZX : CompHausStoch.{u} := (finSetStochToCompHausStoch.op.obj X).unop
      let ψ : C(ZX, ℂ) := φ
      let _ : MeasurableSpace X.unop := ZX.meas
      have : DiscreteTopology ZX := ⟨rfl⟩
      have : DiscreteMeasurableSpace X.unop :=
        ⟨fun s ↦ (isOpen_discrete (α := ZX) s).measurableSet⟩
      change ∫ x : X.unop, ψ x ∂((f.unop y).toProbabilityMeasure : Measure X.unop) =
        ∑ x : X.unop, (f.unop y x : ℂ) * ψ x
      exact integral_toProbabilityMeasure_discrete (f.unop y) (fun x ↦ ψ x)

/-- Front face of the classical cube (Section 5.1): strict commutativity
on finite systems (`FinSetFunᵒᵖ` / `FinSetStochᵒᵖ` / `fdcCAlg` / `fdcCAlgPos`). -/
theorem classicalCube_front_face :
    finSetFunToFdcCAlg.{u} ⋙ fdcCAlgToFdcCAlgPos.{u} =
      deltaFunctor.{u}.op ⋙ finSetStochToFdcCAlgPos.{u} :=
  finSetFunToFdcCAlg_comp_inclusion.{u}

/-- Back face of the classical cube in the continuous-function direction
(Section 5.1): strict commutativity of `C` with the deterministic inclusions. -/
theorem classicalCube_back_face_C :
    compHausToCCAlg.{u} ⋙ cCAlgToCCAlgPos.{u} =
      CompHausStoch.deltaFunctor.{u}.op ⋙ compHausStochToCCAlgPos.{u} :=
  compHausToCCAlg_comp_cCAlgToCCAlgPos_eq.{u}

/-- Back face of the classical cube in the spectrum direction (Section 5.1):
strict commutativity of `σ` with the deterministic inclusions. -/
theorem classicalCube_back_face_sigma :
    cCAlgToCompHaus.{u} ⋙ CompHausStoch.deltaFunctor.{u} =
      cCAlgToCCAlgPos.{u}.op ⋙ cCAlgPosToCompHausStoch.{u} :=
  cCAlgToCompHaus_comp_delta_eq.{u}

/-- Right face of the classical cube (Section 5.1): strict commutativity
of the algebraic inclusion square (`fdcCAlg` / `cCAlg` / `fdcCAlgPos` / `cCAlgPos`). -/
theorem classicalCube_right_face :
    fdcCAlgToCCAlg.{u} ⋙ cCAlgToCCAlgPos.{u} =
      fdcCAlgToFdcCAlgPos.{u} ⋙ fdcCAlgPosToCCAlgPos.{u} :=
  quantumCube_left_face.{u}

end ClassicalCube

end Papers.arxiv_1708_00091
