module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Ahrens, Peter LeFanu Lumsdaine,
   and Vladimir Voevodsky, "Categorical structures for type theory in univalent foundations",
   arXiv:1705.04310v2 (2018-09-08; Logical Methods in Computer Science 14(3), 2018,
   DOI: 10.23638/LMCS-14(3:18)2018), https://arxiv.org/abs/1705.04310. Original paper copyright
   (c) 2017-2018 Benedikt Ahrens, Peter LeFanu Lumsdaine, and Vladimir Voevodsky, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1705_04310.CwFPathEquiv
public import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# CwF Structures as Relative Universes and Transfer to the Rezk Completion

Formalization of Sections 5.2 and 1 (unified comparison diagrams) of Benedikt Ahrens, Peter
LeFanu Lumsdaine, and Vladimir Voevodsky, *Categorical structures for type theory in univalent
foundations* (`arXiv:1705.04310v2`, `ALV1-lmcs.tex`, 2018-09-08), together with concrete
intended-domain instantiations (`famCwF` on `Type 0`, `famCwFRezk`, and `zmod2CwF` transferred to
the non-gaunt Rezk completion `RezkCompletion (SingleObj (Multiplicative (ZMod 2)))`).

## Main declarations

- **CwF structures and representable maps as relative universes**:
  - `cwfEquivRelUnivYoneda`, `arrowRelUnivYonedaGroupoidEquivRepMap`,
    `cwfGroupoidEquivRelUnivYoneda`, `cwfQuotientEquivRelUnivYoneda`.
  - `repMapEquivWeakRelUnivYoneda`, `repMapGroupoidEquivWeakRelUnivYoneda`,
    `repMapQuotientEquivWeakRelUnivYoneda`.
- **Transfers along weak equivalences and Rezk completion**:
  - `yonedaCompPrecompNatTrans`, `yonedaCompPrecompNatIso`, `precompFunctor`,
    `precompEquivalence`, `transferPreShvFunctor`, `yonedaTransferIso`.
  - `transferCwFWeakEquiv`, `transferCwFWeakEquiv_unique_of_isGauntCategory`,
    `transferCwFWeakEquiv_unique_path`, `repMapGroupoidEquivOfWeakEquiv`,
    `repMapQuotientEquivOfWeakEquiv`.
  - `transferCwFRezk`, `repMapGroupoidEquivCwFPathRezk`, `repMapGroupoidEquivCwFRezk`,
    `repMapQuotientEquivCwFPathRezk`, `repMapQuotientEquivCwFRezk`.
  - Unified diagram commutativity: `arrowRelUnivTransfer`,
    `cwfGroupoidEquivRelUnivYonedaForgetIso`, `cwfToRelUniv_forget_eq_cwfToRepMap`,
    `arrowRelUnivTransfer_forget_eq`, `cwfToRelUniv_transferCwFWeakEquiv_eq`,
    `cwfToRepMap_transferCwFRezk_eq`, `transferCwFRezk_quotient_eq`,
    `splitTypeCatQuotientToCwFRezk`, `splitTypeCatQuotientToCwFRezk_eq`,
    `cwfPathQuotientEquivRelUnivPathYoneda`,
    `cwfPathToRelUnivPath_forget_eq_cwfToRepMap`, `transferCwFRezk_pathQuotient_eq`,
    `splitTypeCatQuotientToCwFPathRezk`, `splitTypeCatQuotientToCwFPathRezk_eq`,
    `arrowRelUnivPathTransfer`, `arrowRelUnivPathTransfer_forget_eq`,
    `cwfToRelUnivPath_transferCwFRezk_eq`, `cwfEquivRelUnivYoneda_forget_eq`,
    `cwfEquivRelUnivYoneda_transferCwFWeakEquiv_eq`, `cwfEquivRelUnivYoneda_transferCwFRezk_eq`,
    `cwfToRepMap_transferCwFWeakEquiv_toArrow`, `cwfPathGroupoidEquivRelUnivPathYoneda`,
    `cwfPathGroupoidEquivRelUnivPathYonedaForgetIso`, `cwfPathTransferRezk`,
    `cwfPathTransferRezk_forget_eq`.
- **Concrete intended-domain instantiations**:
  - `famEl`, `famCwF`, `famSplitTypeCat`, `famRepMap`, `famCwF_nontrivial_fibers`,
    `famCwFRezk`, `famCwFRezk_quotient_eq`.
  - `zmod2CwF`, `zmod2CwFRezk`, `zmod2CwFRezk_quotient_eq`.

## Source correspondence

- `ALV1-lmcs.tex` (`arXiv:1705.04310v2`, 2018-09-08):
  - Section 1 summary diagram (lines 208–222) and Section 5 diagram (lines 972–987):
    `cwfGroupoidEquivRelUnivYonedaForgetIso`, `cwfToRelUniv_forget_eq_cwfToRepMap`,
    `arrowRelUnivTransfer_forget_eq`, `cwfToRelUniv_transferCwFWeakEquiv_eq`,
    `cwfToRepMap_transferCwFRezk_eq`, `transferCwFRezk_quotient_eq`,
    `splitTypeCatQuotientToCwFRezk`, `splitTypeCatQuotientToCwFRezk_eq`,
    `cwfPathToRelUnivPath_forget_eq_cwfToRepMap`, `transferCwFRezk_pathQuotient_eq`,
    `splitTypeCatQuotientToCwFPathRezk_eq`, `arrowRelUnivPathTransfer_forget_eq`,
    `cwfToRelUnivPath_transferCwFRezk_eq`, `cwfEquivRelUnivYoneda_forget_eq`,
    `cwfEquivRelUnivYoneda_transferCwFRezk_eq`,
    `cwfPathGroupoidEquivRelUnivPathYonedaForgetIso`, `cwfPathTransferRezk_forget_eq`.
  - Problem 5.3 (`problem:equiv_cwf_relu`) and Construction 5.4 (`construction:equiv_cwf_relu`,
    `weq_cwf_structure_RelUnivYo`):
    `cwfEquivRelUnivYoneda`, `cwfGroupoidEquivRelUnivYoneda`, `cwfQuotientEquivRelUnivYoneda`.
  - Problem 5.5 (`problem:equiv_rep_relwku`) and Construction 5.6 (`construction:equiv_rep_relwku`,
    `weq_rep_map_weakRelUnivYo`):
    `repMapEquivWeakRelUnivYoneda`, `repMapGroupoidEquivWeakRelUnivYoneda`,
    `repMapQuotientEquivWeakRelUnivYoneda`.
  - Problem 5.7 (`problem:transfer_cwf`) and Construction 5.8 (`construction:transfer_cwf`,
    `transfer_cwf_weak_equivalence`):
    `yonedaCompPrecompNatIso`, `yonedaTransferIso`, `transferCwFWeakEquiv`,
    `transferCwFWeakEquiv_unique_of_isGauntCategory`, `transferCwFWeakEquiv_unique_path`.
  - Problem 5.9 (`problem:transfer_rep`) and Construction 5.10 (`construction:transfer_rep`,
    `transfer_rep_map_weak_equivalence`):
    `repMapGroupoidEquivOfWeakEquiv`, `repMapQuotientEquivOfWeakEquiv`.
  - Problem 5.11 and Construction 5.12 (`problem:weq_cwf_reprc`, `weq_rep_map_cwf_Rezk`):
    `transferCwFRezk`, `repMapGroupoidEquivCwFPathRezk`, `repMapGroupoidEquivCwFRezk`,
    `repMapQuotientEquivCwFPathRezk`, `repMapQuotientEquivCwFRezk`.
-/

public section

namespace Papers.arxiv_1705_04310

open CategoryTheory Opposite CategoryTheory.Limits

universe w v v₁ v₂ u u₁ u₂

section CwFAndRepAsRelUniverses

variable {C : Type u} [Category.{v} C]

/-- Problem 5.3 (`problem:equiv_cwf_relu`) / Construction 5.4
(`construction:equiv_cwf_relu`, `weq_cwf_structure_RelUnivYo`): strict type equivalence
between `CwFStructure C` and pairs `(p, U)` of `p : Arrow (Cᵒᵖ ⥤ Type v)` and
`RelUniverse yoneda p`. -/
@[expose]
def cwfEquivRelUnivYoneda (C : Type u) [Category.{v} C] :
    CwFStructure C ≃ Σ p : Arrow (Cᵒᵖ ⥤ Type v), RelUniverse (yoneda (C := C)) p where
  toFun K :=
    ⟨Arrow.mk K.p,
      { pullback := fun {Γ} f ↦
          { dom := K.ext Γ (yonedaEquiv f)
            proj := K.π (yonedaEquiv f)
            top := yonedaEquiv.symm (K.te (yonedaEquiv f))
            isPullback := by
              simpa [Equiv.symm_apply_apply] using K.isPullback (yonedaEquiv f) } }⟩
  invFun P :=
    { ty := P.1.right
      tm := P.1.left
      p := P.1.hom
      ext := fun Γ A ↦ (P.2.pullback (yonedaEquiv.symm A)).dom
      π := fun {Γ} A ↦ (P.2.pullback (yonedaEquiv.symm A)).proj
      te := fun {Γ} A ↦ yonedaEquiv (P.2.pullback (yonedaEquiv.symm A)).top
      p_te := fun {Γ} A ↦ by
        have hw := (P.2.pullback (yonedaEquiv.symm A)).w
        have h := congrArg yonedaEquiv hw
        rw [yonedaEquiv_comp, yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply] at h
        exact h
      isPullback := fun {Γ} A ↦ by
        simpa [Equiv.symm_apply_apply] using (P.2.pullback (yonedaEquiv.symm A)).isPullback }
  left_inv K := by
    let aux : ∀ (φ : (Γ : C) → K.ty.obj (op Γ) → K.ty.obj (op Γ))
        (hφ : φ = fun _ A ↦ A)
        (ψ : (Γ : C) → K.tm.obj (op Γ) → K.tm.obj (op Γ))
        (hψ : ψ = fun _ t ↦ t)
        (hp : ∀ {Γ} (A : K.ty.obj (op Γ)),
          K.p.app (op (K.ext Γ (φ Γ A))) (ψ (K.ext Γ (φ Γ A)) (K.te (φ Γ A))) =
            K.ty.map (K.π (φ Γ A)).op A)
        (hpb : ∀ {Γ} (A : K.ty.obj (op Γ)),
          IsPullback (yonedaEquiv.symm (ψ (K.ext Γ (φ Γ A)) (K.te (φ Γ A))))
            (yoneda.map (K.π (φ Γ A))) K.p (yonedaEquiv.symm A)),
        ({ ty := K.ty, tm := K.tm, p := K.p,
           ext := fun Γ A ↦ K.ext Γ (φ Γ A),
           π := fun {Γ} A ↦ K.π (φ Γ A),
           te := fun {Γ} A ↦ ψ (K.ext Γ (φ Γ A)) (K.te (φ Γ A)),
           p_te := hp, isPullback := hpb } : CwFStructure C) = K := by
      rintro φ rfl ψ rfl hp hpb
      rfl
    exact aux
      (fun _ A ↦ yonedaEquiv (yonedaEquiv.symm A))
      (funext fun _ ↦ funext fun _ ↦ Equiv.apply_symm_apply yonedaEquiv _)
      (fun _ t ↦ yonedaEquiv (yonedaEquiv.symm t))
      (funext fun _ ↦ funext fun _ ↦ Equiv.apply_symm_apply yonedaEquiv _)
      _ _
  right_inv P := by
    obtain ⟨⟨left, right, hom⟩, U⟩ := P
    dsimp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom]
    congr 1
    ext Γ f
    let aux : ∀ (g : yoneda.obj Γ ⟶ right) (hg : g = f)
        (hpb : IsPullback (yonedaEquiv.symm (yonedaEquiv (U.pullback g).top))
          (yoneda.map (U.pullback g).proj) hom f),
        ({ dom := (U.pullback g).dom
           proj := (U.pullback g).proj
           top := yonedaEquiv.symm (yonedaEquiv (U.pullback g).top)
           isPullback := hpb } :
          FPullback (yoneda (C := C)) { left := left, right := right, hom := hom } f) =
          U.pullback f := by
      rintro g rfl hpb
      exact FPullback.ext_eq rfl (by simp) (by simp [Equiv.symm_apply_apply])
    exact aux (yonedaEquiv.symm (yonedaEquiv f)) (Equiv.symm_apply_apply yonedaEquiv f) _

@[simp]
lemma cwfEquivRelUnivYoneda_apply_fst (K : CwFStructure C) :
    (cwfEquivRelUnivYoneda C K).1 = Arrow.mk K.p := rfl

@[simp]
lemma cwfEquivRelUnivYoneda_symm_apply_ty
    (P : Σ p : Arrow (Cᵒᵖ ⥤ Type v), RelUniverse (yoneda (C := C)) p) :
    ((cwfEquivRelUnivYoneda C).symm P).ty = P.1.right := rfl

@[simp]
lemma cwfEquivRelUnivYoneda_symm_apply_tm
    (P : Σ p : Arrow (Cᵒᵖ ⥤ Type v), RelUniverse (yoneda (C := C)) p) :
    ((cwfEquivRelUnivYoneda C).symm P).tm = P.1.left := rfl

@[simp]
lemma cwfEquivRelUnivYoneda_symm_apply_p
    (P : Σ p : Arrow (Cᵒᵖ ⥤ Type v), RelUniverse (yoneda (C := C)) p) :
    ((cwfEquivRelUnivYoneda C).symm P).p = P.1.hom := rfl

/-- Groupoid equivalence `ArrowRelUnivObj (yoneda (C := C)) ≌ RepMapObj C`. -/
@[expose]
noncomputable def arrowRelUnivYonedaGroupoidEquivRepMap (C : Type u) [Category.{v} C] :
    ArrowRelUnivObj (yoneda (C := C)) ≌ RepMapObj C where
  functor :=
    { obj U :=
        ⟨{ ty := U.arrow.right
           tm := U.arrow.left
           p := U.arrow.hom
           isRepresentable :=
             (isRepresentable_iff_weakRelUniverse U.arrow).mpr U.univ.toWeakRelUniverse }⟩
      map φ := RepMapIso.ofArrowIso φ.iso
      map_id _ := repMapIso_eq_of_app (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      map_comp _ _ := repMapIso_eq_of_app (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) }
  inverse :=
    { obj R :=
        ⟨R.toRepMap.toArrow,
          ⟨fun {Γ} f ↦ by
            have F := FiberRep.equivFPullback R.toRepMap.toArrow (yonedaEquiv f)
              (R.toRepMap.isRepresentable (yonedaEquiv f)).some
            rw [Equiv.symm_apply_apply] at F
            exact F⟩⟩
      map ψ := ⟨RepMapIso.toArrowIso ψ⟩
      map_id _ := ArrowRelUnivIso.ext (Iso.ext (Arrow.hom_ext _ _ rfl rfl))
      map_comp _ _ := ArrowRelUnivIso.ext (Iso.ext (Arrow.hom_ext _ _ rfl rfl)) }
  unitIso := NatIso.ofComponents
    (fun U ↦ (Groupoid.isoEquivHom _ _).symm ⟨Iso.refl U.arrow⟩)
    (fun φ ↦ ArrowRelUnivIso.ext (Iso.ext (Arrow.hom_ext _ _
      (by change φ.iso.hom.left ≫ 𝟙 _ = 𝟙 _ ≫ φ.iso.hom.left; simp)
      (by change φ.iso.hom.right ≫ 𝟙 _ = 𝟙 _ ≫ φ.iso.hom.right; simp))))
  counitIso := NatIso.ofComponents
    (fun R ↦ (Groupoid.isoEquivHom _ _).symm (RepMapIso.refl R.toRepMap))
    (fun _ ↦ repMapIso_eq_of_app (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
  functor_unitIso_comp _ := repMapIso_eq_of_app (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Problem 5.3 (`problem:equiv_cwf_relu`) / Construction 5.4
(`construction:equiv_cwf_relu`, `weq_cwf_structure_RelUnivYo`): equivalence of groupoids
`CwFObj C ≌ ArrowRelUnivObj (yoneda (C := C))`. -/
@[expose]
noncomputable def cwfGroupoidEquivRelUnivYoneda (C : Type u) [Category.{v} C] :
    CwFObj C ≌ ArrowRelUnivObj (yoneda (C := C)) :=
  (cwfGroupoidEquivRepMapGroupoid C).trans (arrowRelUnivYonedaGroupoidEquivRepMap C).symm

/-- Problem 5.3 (`problem:equiv_cwf_relu`) / Construction 5.4
(`construction:equiv_cwf_relu`, `weq_cwf_structure_RelUnivYo`): bijection between
isomorphism classes of CwF structures and `yoneda`-relative universes on `C`. -/
@[expose]
noncomputable def cwfQuotientEquivRelUnivYoneda (C : Type u) [Category.{v} C] :
    Quotient (cwfSetoid C) ≃ Quotient (arrowRelUnivSetoid (yoneda (C := C))) where
  toFun := Quotient.lift
    (fun K ↦ ⟦⟨(cwfEquivRelUnivYoneda C K).1, (cwfEquivRelUnivYoneda C K).2⟩⟧)
    fun _ _ ⟨φ⟩ ↦ Quotient.sound ⟨⟨Arrow.isoMk φ.tmIso φ.tyIso φ.p_comm⟩⟩
  invFun := Quotient.lift
    (fun U ↦ ⟦(cwfEquivRelUnivYoneda C).symm ⟨U.arrow, U.univ⟩⟧)
    fun _ _ ⟨φ⟩ ↦ Quotient.sound ⟨cwfIsoOfRepMapIso (RepMapIso.ofArrowIso φ.iso)⟩
  left_inv := Quotient.ind fun K ↦
    Quotient.sound ⟨cwfIsoOfRepMapIso (RepMapIso.refl K.toRepMap)⟩
  right_inv := Quotient.ind fun U ↦ Quotient.sound ⟨⟨Iso.refl U.arrow⟩⟩

@[simp, grind =]
lemma cwfQuotientEquivRelUnivYoneda_mk (K : CwFStructure C) :
    cwfQuotientEquivRelUnivYoneda C ⟦K⟧ =
      ⟦⟨(cwfEquivRelUnivYoneda C K).1, (cwfEquivRelUnivYoneda C K).2⟩⟧ := rfl

/-- Unquotiented groupoid-level compatibility on the left-hand side: passing from `CwFObj C` to
`ArrowRelUnivObj (yoneda (C := C))` via `cwfGroupoidEquivRelUnivYoneda C` and then to `RepMapObj C`
is naturally isomorphic to `cwfForgetFunctor C`. -/
@[expose]
noncomputable def cwfGroupoidEquivRelUnivYonedaForgetIso (C : Type u) [Category.{v} C] :
    (cwfGroupoidEquivRelUnivYoneda C).functor ⋙
        (arrowRelUnivYonedaGroupoidEquivRepMap C).functor ≅
      cwfForgetFunctor C :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (cwfGroupoidEquivRepMapGroupoid C).functor
      (arrowRelUnivYonedaGroupoidEquivRepMap C).counitIso ≪≫
    Functor.rightUnitor _

/-- Problem 5.5 (`problem:equiv_rep_relwku`) / Construction 5.6
(`construction:equiv_rep_relwku`, `weq_rep_map_weakRelUnivYo`): strict type equivalence
between `RepMap C` and weak `yoneda`-relative universes `WeakRelUnivObj (yoneda (C := C))`. -/
@[expose]
def repMapEquivWeakRelUnivYoneda (C : Type u) [Category.{v} C] :
    RepMap C ≃ WeakRelUnivObj (yoneda (C := C)) where
  toFun R :=
    ⟨R.toArrow, (isRepresentable_iff_weakRelUniverse R.toArrow).mp R.isRepresentable⟩
  invFun U :=
    { ty := U.arrow.right
      tm := U.arrow.left
      p := U.arrow.hom
      isRepresentable := (isRepresentable_iff_weakRelUniverse U.arrow).mpr U.weak }
  left_inv R := by
    obtain ⟨ty, tm, p, h⟩ := R
    rfl
  right_inv U := by
    obtain ⟨⟨left, right, hom⟩, w⟩ := U
    rfl

@[simp]
lemma repMapEquivWeakRelUnivYoneda_apply_arrow (R : RepMap C) :
    (repMapEquivWeakRelUnivYoneda C R).arrow = R.toArrow := rfl

@[simp]
lemma repMapEquivWeakRelUnivYoneda_symm_apply_p (U : WeakRelUnivObj (yoneda (C := C))) :
    ((repMapEquivWeakRelUnivYoneda C).symm U).p = U.arrow.hom := rfl

/-- Problem 5.5 (`problem:equiv_rep_relwku`) / Construction 5.6
(`construction:equiv_rep_relwku`, `weq_rep_map_weakRelUnivYo`): equivalence of
groupoids `RepMapObj C ≌ WeakRelUnivObj (yoneda (C := C))`. -/
@[expose]
def repMapGroupoidEquivWeakRelUnivYoneda (C : Type u) [Category.{v} C] :
    RepMapObj C ≌ WeakRelUnivObj (yoneda (C := C)) where
  functor :=
    { obj R := repMapEquivWeakRelUnivYoneda C R.toRepMap
      map φ := ⟨RepMapIso.toArrowIso φ⟩
      map_id _ := WeakRelUnivObj.hom_ext (Iso.ext (Arrow.hom_ext _ _ rfl rfl))
      map_comp _ _ := WeakRelUnivObj.hom_ext (Iso.ext (Arrow.hom_ext _ _ rfl rfl)) }
  inverse :=
    { obj U := ⟨(repMapEquivWeakRelUnivYoneda C).symm U⟩
      map ψ := RepMapIso.ofArrowIso ψ.iso
      map_id _ := repMapIso_eq_of_app (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      map_comp _ _ := repMapIso_eq_of_app (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) }
  unitIso := NatIso.ofComponents
    (fun R ↦ (Groupoid.isoEquivHom _ _).symm (RepMapIso.refl R.toRepMap))
    (fun _ ↦ repMapIso_eq_of_app (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
  counitIso := NatIso.ofComponents
    (fun U ↦ (Groupoid.isoEquivHom _ _).symm (WeakRelUnivIso.refl U))
    (fun ψ ↦ WeakRelUnivObj.hom_ext (Iso.ext (Arrow.hom_ext _ _
      (by change ψ.iso.hom.left ≫ 𝟙 _ = 𝟙 _ ≫ ψ.iso.hom.left; simp)
      (by change ψ.iso.hom.right ≫ 𝟙 _ = 𝟙 _ ≫ ψ.iso.hom.right; simp))))
  functor_unitIso_comp R := WeakRelUnivObj.hom_ext (Iso.ext (Arrow.hom_ext _ _
    (by change (𝟙 R.toRepMap.tm) ≫ 𝟙 _ = 𝟙 _; simp)
    (by change (𝟙 R.toRepMap.ty) ≫ 𝟙 _ = 𝟙 _; simp)))

/-- Problem 5.5 (`problem:equiv_rep_relwku`) / Construction 5.6
(`construction:equiv_rep_relwku`, `weq_rep_map_weakRelUnivYo`): bijection between
isomorphism classes of representable maps of presheaves and weak `yoneda`-relative universes. -/
@[expose]
def repMapQuotientEquivWeakRelUnivYoneda (C : Type u) [Category.{v} C] :
    Quotient (repMapSetoid C) ≃ Quotient (weakRelUnivSetoid (yoneda (C := C))) where
  toFun := Quotient.lift (fun R ↦ ⟦repMapEquivWeakRelUnivYoneda C R⟧)
    fun _ _ ⟨φ⟩ ↦ Quotient.sound ⟨⟨RepMapIso.toArrowIso φ⟩⟩
  invFun := Quotient.lift (fun U ↦ ⟦(repMapEquivWeakRelUnivYoneda C).symm U⟧)
    fun _ _ ⟨ψ⟩ ↦ Quotient.sound ⟨RepMapIso.ofArrowIso ψ.iso⟩
  left_inv := Quotient.ind fun R ↦ Quotient.sound ⟨RepMapIso.refl R⟩
  right_inv := Quotient.ind fun U ↦ Quotient.sound ⟨WeakRelUnivIso.refl U⟩

@[simp, grind =]
lemma repMapQuotientEquivWeakRelUnivYoneda_mk (R : RepMap C) :
    repMapQuotientEquivWeakRelUnivYoneda C ⟦R⟧ = ⟦repMapEquivWeakRelUnivYoneda C R⟧ := rfl

end CwFAndRepAsRelUniverses

section TransferAndRezkCompletion

/-- For any functor `G : A ⥤ X`, the canonical comparison natural transformation
`yoneda ⟶ G ⋙ yoneda ⋙ precomp(G.op)` sending `f : b ⟶ a` to `G.map f`. -/
@[expose, simps]
def yonedaCompPrecompNatTrans {A : Type u₁} [Category.{v} A] {X : Type u₂} [Category.{v} X]
    (G : A ⥤ X) :
    yoneda (C := A) ⟶
      G ⋙ yoneda (C := X) ⋙ (Functor.whiskeringLeft Aᵒᵖ Xᵒᵖ (Type v)).obj G.op where
  app a :=
    { app := fun b ↦ ↾fun f ↦ G.map f
      naturality := fun b₁ b₂ g ↦ by
        refine ConcreteCategory.ext (TypeCat.Fun.ext (funext fun f ↦ ?_))
        change G.map (g.unop ≫ f) = G.map g.unop ≫ G.map f
        exact G.map_comp g.unop f }
  naturality a₁ a₂ f := by
    refine NatTrans.ext (funext fun b ↦ ConcreteCategory.ext (TypeCat.Fun.ext (funext fun g ↦ ?_)))
    change G.map (g ≫ f) = G.map g ≫ G.map f
    exact G.map_comp g f

/-- When `G : A ⥤ X` is fully faithful, `yonedaCompPrecompNatTrans G` is a natural
isomorphism. -/
@[expose]
noncomputable def yonedaCompPrecompNatIso {A : Type u₁} [Category.{v} A] {X : Type u₂}
    [Category.{v} X] (G : A ⥤ X) [G.Full] [G.Faithful] :
    yoneda (C := A) ≅
      G ⋙ yoneda (C := X) ⋙ (Functor.whiskeringLeft Aᵒᵖ Xᵒᵖ (Type v)).obj G.op :=
  NatIso.ofComponents
    (fun a ↦ NatIso.ofComponents
      (fun b ↦
        { hom := ↾fun f ↦ G.map f
          inv := ↾fun g ↦ G.preimage g
          hom_inv_id := by
            refine ConcreteCategory.ext (TypeCat.Fun.ext (funext fun f ↦ ?_))
            exact G.preimage_map f
          inv_hom_id := by
            refine ConcreteCategory.ext (TypeCat.Fun.ext (funext fun g ↦ ?_))
            exact G.map_preimage g })
      (fun {b₁ b₂} g ↦ by
        refine ConcreteCategory.ext (TypeCat.Fun.ext (funext fun f ↦ ?_))
        change G.map (g.unop ≫ f) = G.map g.unop ≫ G.map f
        exact G.map_comp g.unop f))
    (fun {a₁ a₂} f ↦ by
      refine NatTrans.ext
        (funext fun b ↦ ConcreteCategory.ext (TypeCat.Fun.ext (funext fun g ↦ ?_)))
      change G.map (g ≫ f) = G.map g ≫ G.map f
      exact G.map_comp g f)

/-- Precomposition functor `(Dᵒᵖ ⥤ Type v) ⥤ (Cᵒᵖ ⥤ Type v)` along `F.op`. -/
abbrev precompFunctor {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]
    (F : C ⥤ D) : (Dᵒᵖ ⥤ Type v) ⥤ (Cᵒᵖ ⥤ Type v) :=
  (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type v)).obj F.op

/-- When `F : C ⥤ D` is a weak equivalence, precomposition `precompFunctor F` is an equivalence
of presheaf categories. -/
@[expose]
noncomputable def precompEquivalence {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]
    (F : C ⥤ D) (hF : IsWeakEquivalence F) :
    (Dᵒᵖ ⥤ Type v) ≌ (Cᵒᵖ ⥤ Type v) :=
  let : F.IsEquivalence := isEquivalence_of_isWeakEquivalence F hF
  F.op.asEquivalence.symm.congrLeft

/-- The quasi-inverse functor `(Cᵒᵖ ⥤ Type v) ⥤ (Dᵒᵖ ⥤ Type v)` to `precompFunctor F` when
`F : C ⥤ D` is a weak equivalence. -/
@[expose]
noncomputable def transferPreShvFunctor {C : Type u₁} [Category.{v} C] {D : Type u₂}
    [Category.{v} D] (F : C ⥤ D) (hF : IsWeakEquivalence F) :
    (Cᵒᵖ ⥤ Type v) ⥤ (Dᵒᵖ ⥤ Type v) :=
  (precompEquivalence F hF).inverse

/-- `transferPreShvFunctor F hF` is an equivalence of categories. -/
noncomputable instance instIsEquivalenceTransferPreShvFunctor {C : Type u₁} [Category.{v} C]
    {D : Type u₂} [Category.{v} D] (F : C ⥤ D) (hF : IsWeakEquivalence F) :
    (transferPreShvFunctor F hF).IsEquivalence :=
  (precompEquivalence F hF).symm.isEquivalence_functor

/-- Natural isomorphism `yoneda ⋙ transferPreShvFunctor F hF ≅ F ⋙ yoneda` for any weak
equivalence `F : C ⥤ D`. -/
@[expose]
noncomputable def yonedaTransferIso {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]
    (F : C ⥤ D) (hF : IsWeakEquivalence F) :
    yoneda (C := C) ⋙ transferPreShvFunctor F hF ≅ F ⋙ yoneda (C := D) :=
  let : F.IsEquivalence := isEquivalence_of_isWeakEquivalence F hF
  let e := precompEquivalence F hF
  let hff : e.functor.FullyFaithful := e.fullyFaithfulFunctor
  let isoC (c : C) :
      e.functor.obj ((yoneda (C := C) ⋙ transferPreShvFunctor F hF).obj c) ≅
        e.functor.obj ((F ⋙ yoneda (C := D)).obj c) :=
    e.counitIso.app (yoneda.obj c) ≪≫ (yonedaCompPrecompNatIso F).app c
  NatIso.ofComponents
    (fun c ↦ hff.preimageIso (isoC c))
    (fun {c₁ c₂} f ↦ hff.map_injective (by
      change e.functor.map ((transferPreShvFunctor F hF).map (yoneda.map f) ≫
          (hff.preimageIso (isoC c₂)).hom) =
        e.functor.map ((hff.preimageIso (isoC c₁)).hom ≫ (F ⋙ yoneda (C := D)).map f)
      rw [e.functor.map_comp, e.functor.map_comp,
        Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.preimageIso_hom,
        hff.map_preimage, hff.map_preimage]
      change (e.inverse ⋙ e.functor).map (yoneda.map f) ≫
          e.counitIso.hom.app (yoneda.obj c₂) ≫ (yonedaCompPrecompNatIso F).hom.app c₂ =
        (e.counitIso.hom.app (yoneda.obj c₁) ≫ (yonedaCompPrecompNatIso F).hom.app c₁) ≫
          (F ⋙ yoneda (C := D) ⋙ precompFunctor F).map f
      rw [← Category.assoc, e.counitIso.hom.naturality (yoneda.map f), Category.assoc,
        Category.assoc]
      congr 1
      exact (yonedaCompPrecompNatIso F).hom.naturality f))

/-- Problem 5.7 (`problem:transfer_cwf`) / Construction 5.8
(`construction:transfer_cwf`, `transfer_cwf_weak_equivalence`): transfer of a CwF structure
along a weak equivalence `F : C ⥤ D` via relative universes on Yoneda. -/
@[expose]
noncomputable def transferCwFWeakEquiv {C : Type u₁} [Category.{v} C] {D : Type u₂}
    [Category.{v} D] (F : C ⥤ D) (hF : IsWeakEquivalence F) (K : CwFStructure C) :
    CwFStructure D :=
  let : F.IsEquivalence := isEquivalence_of_isWeakEquivalence F hF
  let S := transferPreShvFunctor F hF
  let : PreservesLimitsOfShape WalkingCospan S :=
    (Adjunction.isEquivalencePreservesLimits.{0, 0} S).preservesLimitsOfShape
  let U := (cwfEquivRelUnivYoneda C K).2
  let U' := transferRelUniverseOfEssSurj (yonedaTransferIso F hF) (Arrow.mk K.p) U
  (cwfEquivRelUnivYoneda D).symm ⟨S.mapArrow.obj (Arrow.mk K.p), U'⟩

@[simp]
lemma transferCwFWeakEquiv_p {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]
    (F : C ⥤ D) (hF : IsWeakEquivalence F) (K : CwFStructure C) :
    Arrow.mk (transferCwFWeakEquiv F hF K).p =
      (transferPreShvFunctor F hF).mapArrow.obj (Arrow.mk K.p) := rfl

/-- Problem 5.7 (`problem:transfer_cwf`) / Construction 5.8
(`construction:transfer_cwf`, gaunt uniqueness): when `D` is gaunt,
`transferCwFWeakEquiv F hF K` is the unique `CwFStructure D` over the transferred arrow. -/
theorem transferCwFWeakEquiv_unique_of_isGauntCategory {C : Type u₁} [Category.{v} C]
    {D : Type u₂} [Category.{v} D] (hD : IsGauntCategory D) (F : C ⥤ D)
    (hF : IsWeakEquivalence F) (K : CwFStructure C) (K' : CwFStructure D)
    (hArrow : Arrow.mk K'.p = (transferPreShvFunctor F hF).mapArrow.obj (Arrow.mk K.p)) :
    transferCwFWeakEquiv F hF K = K' := by
  apply (cwfEquivRelUnivYoneda D).injective
  have h1 : (cwfEquivRelUnivYoneda D (transferCwFWeakEquiv F hF K)).1 =
      (transferPreShvFunctor F hF).mapArrow.obj (Arrow.mk K.p) := rfl
  have h2 : (cwfEquivRelUnivYoneda D K').1 =
      (transferPreShvFunctor F hF).mapArrow.obj (Arrow.mk K.p) := hArrow
  have hSub := RelUniverse.subsingleton_of_isGauntCategory (yoneda (C := D))
    ((transferPreShvFunctor F hF).mapArrow.obj (Arrow.mk K.p)) hD
  have aux : ∀ {p₁ p₂ p₀ : Arrow (Dᵒᵖ ⥤ Type v)} (hp₁ : p₁ = p₀) (hp₂ : p₂ = p₀)
      (U₁ : RelUniverse (yoneda (C := D)) p₁) (U₂ : RelUniverse (yoneda (C := D)) p₂),
      Subsingleton (RelUniverse (yoneda (C := D)) p₀) →
      (⟨p₁, U₁⟩ : Σ p, RelUniverse (yoneda (C := D)) p) = ⟨p₂, U₂⟩ := by
    rintro p₁ p₂ p₀ rfl rfl U₁ U₂ hS
    congr 1
    exact hS.allEq U₁ U₂
  exact aux h1 h2 _ _ hSub

/-- Problem 5.7 (`problem:transfer_cwf`) / Construction 5.8
(`construction:transfer_cwf`, univalent path uniqueness): when `D` carries a univalent
path groupoid `GD`, any `CwFStructure D` over the transferred arrow admits a unique `CwFPathIso`
from `transferCwFWeakEquiv F hF K` realizing the canonical arrow equality. -/
theorem transferCwFWeakEquiv_unique_path {C : Type u₁} [Category.{v} C] {D : Type u₂}
    [Category.{v} D] {GD : PathGroupoid.{w} D} (hGD : GD.IsUnivalent)
    (F : C ⥤ D) (hF : IsWeakEquivalence F) (K : CwFStructure C) (K' : CwFStructure D)
    (hArrow : Arrow.mk K'.p = (transferPreShvFunctor F hF).mapArrow.obj (Arrow.mk K.p)) :
    ∃! φ : CwFPathIso (G := GD) ⟨transferCwFWeakEquiv F hF K⟩ ⟨K'⟩,
      φ.tyIso = eqToIso (congrArg Arrow.right hArrow.symm) ∧
        φ.tmIso = eqToIso (congrArg Arrow.left hArrow.symm) := by
  let eArrow : (transferCwFWeakEquiv F hF K).toRepMap.toArrow ≅ K'.toRepMap.toArrow :=
    eqToIso hArrow.symm
  let r : RepMapIso (transferCwFWeakEquiv F hF K).toRepMap K'.toRepMap :=
    RepMapIso.ofArrowIso eArrow
  let φ₀ : CwFPathIso (G := GD) ⟨transferCwFWeakEquiv F hF K⟩ ⟨K'⟩ :=
    cwfPathIsoOfRepMapIso hGD r
  have hty₀ : φ₀.tyIso = eqToIso (congrArg Arrow.right hArrow.symm) := by
    change Arrow.rightFunc.mapIso (eqToIso hArrow.symm) = _
    exact eqToIso_map Arrow.rightFunc hArrow.symm
  have htm₀ : φ₀.tmIso = eqToIso (congrArg Arrow.left hArrow.symm) := by
    change Arrow.leftFunc.mapIso (eqToIso hArrow.symm) = _
    exact eqToIso_map Arrow.leftFunc hArrow.symm
  refine ⟨φ₀, ⟨hty₀, htm₀⟩, fun φ ⟨hty, htm⟩ ↦ ?_⟩
  have hff := (cwfPathGroupoidEquivRepMapGroupoid hGD).fullyFaithfulFunctor
  apply hff.map_injective
  exact RepMapObj.hom_ext (hty.trans hty₀.symm) (htm.trans htm₀.symm)

/-- Problem 5.9 (`problem:transfer_rep`) / Construction 5.10
(`construction:transfer_rep`, `transfer_rep_map_weak_equivalence`): any weak equivalence
`F : C ⥤ D` induces an equivalence of groupoids `RepMapObj C ≌ RepMapObj D`. -/
@[expose]
noncomputable def repMapGroupoidEquivOfWeakEquiv {C : Type u₁} [Category.{v} C] {D : Type u₂}
    [Category.{v} D] (F : C ⥤ D) (hF : IsWeakEquivalence F) :
    RepMapObj C ≌ RepMapObj D :=
  let : F.IsEquivalence := isEquivalence_of_isWeakEquivalence F hF
  (repMapGroupoidEquivWeakRelUnivYoneda C).trans
    ((weakRelUnivGroupoidEquiv (yonedaTransferIso F hF)).trans
      (repMapGroupoidEquivWeakRelUnivYoneda D).symm)

@[simp]
lemma repMapGroupoidEquivOfWeakEquiv_functor_obj_toArrow {C : Type u₁} [Category.{v} C]
    {D : Type u₂} [Category.{v} D] (F : C ⥤ D) (hF : IsWeakEquivalence F) (R : RepMapObj C) :
    ((repMapGroupoidEquivOfWeakEquiv F hF).functor.obj R).toRepMap.toArrow =
      (transferPreShvFunctor F hF).mapArrow.obj R.toRepMap.toArrow := rfl

/-- Problem 5.9 (`problem:transfer_rep`) / Construction 5.10
(`construction:transfer_rep`, `transfer_rep_map_weak_equivalence`): any weak equivalence
`F : C ⥤ D` induces a bijection `Quotient (repMapSetoid C) ≃ Quotient (repMapSetoid D)`. -/
@[expose]
noncomputable def repMapQuotientEquivOfWeakEquiv {C : Type u₁} [Category.{v} C] {D : Type u₂}
    [Category.{v} D] (F : C ⥤ D) (hF : IsWeakEquivalence F) :
    Quotient (repMapSetoid C) ≃ Quotient (repMapSetoid D) :=
  let : F.IsEquivalence := isEquivalence_of_isWeakEquivalence F hF
  (repMapQuotientEquivWeakRelUnivYoneda C).trans
    ((weakRelUnivQuotientEquiv (yonedaTransferIso F hF)).trans
      (repMapQuotientEquivWeakRelUnivYoneda D).symm)

@[simp, grind =]
lemma repMapQuotientEquivOfWeakEquiv_mk {C : Type u₁} [Category.{v} C] {D : Type u₂}
    [Category.{v} D] (F : C ⥤ D) (hF : IsWeakEquivalence F) (R : RepMap C) :
    repMapQuotientEquivOfWeakEquiv F hF ⟦R⟧ =
      ⟦((repMapGroupoidEquivOfWeakEquiv F hF).functor.obj ⟨R⟩).toRepMap⟧ := rfl

/-- Transfer of a CwF structure from an arbitrary category `C` to its Rezk completion
`RezkCompletion C`. -/
@[expose]
noncomputable def transferCwFRezk (C : Type u) [Category.{v} C] (K : CwFStructure C) :
    CwFStructure (RezkCompletion C) :=
  transferCwFWeakEquiv (rezkEta C) (isWeakEquivalence_rezkEta C) K

/-- Problem 5.11 / Construction 5.12 (`problem:weq_cwf_reprc`, `weq_rep_map_cwf_Rezk`,
path-groupoid equivalence): for any `C`, `RepMapObj C ≌ CwFPathObj (rezkPathGroupoid C)` between
representable maps on `C` and CwF structures on `RezkCompletion C` with `rezkPathGroupoid C`. -/
@[expose]
noncomputable def repMapGroupoidEquivCwFPathRezk (C : Type u) [Category.{v} C] :
    RepMapObj C ≌ CwFPathObj (rezkPathGroupoid C) :=
  (repMapGroupoidEquivOfWeakEquiv (rezkEta C) (isWeakEquivalence_rezkEta C)).trans
    (cwfPathGroupoidEquivRepMapGroupoid (isUnivalent_rezkPathGroupoid C)).symm

/-- Problem 5.11 / Construction 5.12 (`problem:weq_cwf_reprc`, `weq_rep_map_cwf_Rezk`,
path-groupoid quotient bijection): for any `C`, bijection between isomorphism classes of
representable maps on `C` and path-groupoid isomorphism classes of CwF structures on
`RezkCompletion C` via `isUnivalent_rezkPathGroupoid C`. -/
@[expose]
noncomputable def repMapQuotientEquivCwFPathRezk (C : Type u) [Category.{v} C] :
    Quotient (repMapSetoid C) ≃ Quotient (cwfPathSetoid (rezkPathGroupoid C)) :=
  (repMapQuotientEquivOfWeakEquiv (rezkEta C) (isWeakEquivalence_rezkEta C)).trans
    (cwfPathQuotientEquivRepMap (isUnivalent_rezkPathGroupoid C)).symm

@[simp, grind =]
lemma repMapQuotientEquivCwFPathRezk_mk (C : Type u) [Category.{v} C] (R : RepMap C) :
    repMapQuotientEquivCwFPathRezk C ⟦R⟧ =
      (cwfPathQuotientEquivRepMap (isUnivalent_rezkPathGroupoid C)).symm
        (repMapQuotientEquivOfWeakEquiv (rezkEta C) (isWeakEquivalence_rezkEta C) ⟦R⟧) := rfl

/-- Problem 5.11 / Construction 5.12 (`problem:weq_cwf_reprc`, `weq_rep_map_cwf_Rezk`):
for any category `C`, equivalence of groupoids `RepMapObj C ≌ CwFObj (RezkCompletion C)` between
representable maps on `C` and CwF structures on its Rezk completion, routed through the
univalent path groupoid `rezkPathGroupoid C`. -/
@[expose]
noncomputable def repMapGroupoidEquivCwFRezk (C : Type u) [Category.{v} C] :
    RepMapObj C ≌ CwFObj (RezkCompletion C) :=
  (repMapGroupoidEquivCwFPathRezk C).trans
    (cwfPathGroupoidEquivCwFObj (isUnivalent_rezkPathGroupoid C))

/-- Problem 5.11 / Construction 5.12 (`problem:weq_cwf_reprc`, `weq_rep_map_cwf_Rezk`):
for any category `C`, bijection between isomorphism classes of representable maps on `C` and
isomorphism classes of CwF structures on `RezkCompletion C`, routed through `cwfPathSetoid`. -/
@[expose]
noncomputable def repMapQuotientEquivCwFRezk (C : Type u) [Category.{v} C] :
    Quotient (repMapSetoid C) ≃ Quotient (cwfSetoid (RezkCompletion C)) :=
  (repMapQuotientEquivCwFPathRezk C).trans
    (cwfPathQuotientEquivCwFQuotient (isUnivalent_rezkPathGroupoid C))

@[simp, grind =]
lemma repMapQuotientEquivCwFRezk_mk (C : Type u) [Category.{v} C] (R : RepMap C) :
    repMapQuotientEquivCwFRezk C ⟦R⟧ =
      cwfPathQuotientEquivCwFQuotient (isUnivalent_rezkPathGroupoid C)
        (repMapQuotientEquivCwFPathRezk C ⟦R⟧) := rfl

/-- Transfer map on isomorphism classes of `yoneda`-relative universes induced by a weak
equivalence `F : C ⥤ D`. -/
@[expose]
noncomputable def arrowRelUnivTransfer {C : Type u₁} [Category.{v} C] {D : Type u₂}
    [Category.{v} D] (F : C ⥤ D) (hF : IsWeakEquivalence F) :
    Quotient (arrowRelUnivSetoid (yoneda (C := C))) →
      Quotient (arrowRelUnivSetoid (yoneda (C := D))) :=
  let : F.IsEquivalence := isEquivalence_of_isWeakEquivalence F hF
  let S := transferPreShvFunctor F hF
  let : PreservesLimitsOfShape WalkingCospan S :=
    (Adjunction.isEquivalencePreservesLimits.{0, 0} S).preservesLimitsOfShape
  Quotient.lift
    (fun U ↦ ⟦⟨S.mapArrow.obj U.arrow,
      transferRelUniverseOfEssSurj (yonedaTransferIso F hF) U.arrow U.univ⟩⟧)
    fun _ _ ⟨φ⟩ ↦ Quotient.sound ⟨⟨S.mapArrow.mapIso φ.iso⟩⟩

/-- Forgetting a CwF structure to a representable map agrees with passing to `yoneda`-relative
universes and forgetting to weak relative universes. -/
theorem cwfToRelUniv_forget_eq_cwfToRepMap (C : Type u) [Category.{v} C] (K : CwFStructure C) :
    arrowRelUnivForgetToWeak (yoneda (C := C)) (cwfQuotientEquivRelUnivYoneda C ⟦K⟧) =
      repMapQuotientEquivWeakRelUnivYoneda C (cwfQuotientEquivRepMap C ⟦K⟧) := rfl

/-- Forgetting a transferred `yoneda`-relative universe along a weak equivalence agrees with
applying the weak-relative-universe transfer equivalence. -/
theorem arrowRelUnivTransfer_forget_eq {C : Type u₁} [Category.{v} C] {D : Type u₂}
    [Category.{v} D] (F : C ⥤ D) (hF : IsWeakEquivalence F)
    (q : Quotient (arrowRelUnivSetoid (yoneda (C := C)))) :
    let : F.IsEquivalence := isEquivalence_of_isWeakEquivalence F hF
    arrowRelUnivForgetToWeak (yoneda (C := D)) (arrowRelUnivTransfer F hF q) =
      weakRelUnivQuotientEquiv (yonedaTransferIso F hF)
        (arrowRelUnivForgetToWeak (yoneda (C := C)) q) := by
  refine Quotient.inductionOn q fun U ↦ ?_
  exact Quotient.sound ⟨WeakRelUnivIso.refl _⟩

/-- `transferCwFWeakEquiv F hF` agrees with `arrowRelUnivTransfer F hF` under
`cwfQuotientEquivRelUnivYoneda`. -/
theorem cwfToRelUniv_transferCwFWeakEquiv_eq {C : Type u₁} [Category.{v} C] {D : Type u₂}
    [Category.{v} D] (F : C ⥤ D) (hF : IsWeakEquivalence F) (K : CwFStructure C) :
    cwfQuotientEquivRelUnivYoneda D ⟦transferCwFWeakEquiv F hF K⟧ =
      arrowRelUnivTransfer F hF (cwfQuotientEquivRelUnivYoneda C ⟦K⟧) :=
  Quotient.sound ⟨⟨Iso.refl _⟩⟩

/-- Commutativity of the Rezk comparison square: forgetting `transferCwFRezk C K` to
`RepMap` agrees in `Quotient (repMapSetoid (RezkCompletion C))` with transferring `K.toRepMap`
along `rezkEta C`. -/
theorem cwfToRepMap_transferCwFRezk_eq (C : Type u) [Category.{v} C]
    (K : CwFStructure C) :
    (⟦(transferCwFRezk C K).toRepMap⟧ : Quotient (repMapSetoid (RezkCompletion C))) =
      repMapQuotientEquivOfWeakEquiv (rezkEta C) (isWeakEquivalence_rezkEta C) ⟦K.toRepMap⟧ := by
  rw [repMapQuotientEquivOfWeakEquiv_mk]
  refine Quotient.sound ⟨⟨Iso.refl _, Iso.refl _, rfl⟩⟩

/-- In `Quotient (cwfSetoid (RezkCompletion C))`, `⟦transferCwFRezk C K⟧` equals the image of
`⟦K.toRepMap⟧` under `repMapQuotientEquivCwFRezk C`. -/
theorem transferCwFRezk_quotient_eq (C : Type u) [Category.{v} C] (K : CwFStructure C) :
    (⟦transferCwFRezk C K⟧ : Quotient (cwfSetoid (RezkCompletion C))) =
      repMapQuotientEquivCwFRezk C ⟦K.toRepMap⟧ := by
  apply (cwfQuotientEquivRepMap (RezkCompletion C)).injective
  rw [cwfQuotientEquivRepMap_mk, cwfToRepMap_transferCwFRezk_eq, repMapQuotientEquivCwFRezk_mk,
    repMapQuotientEquivCwFPathRezk_mk, repMapQuotientEquivOfWeakEquiv_mk]
  simp

/-- Full chain from split type-category structures on `C` to CwF structures on `RezkCompletion C`
up to isomorphism. -/
@[expose]
noncomputable def splitTypeCatQuotientToCwFRezk (C : Type u) [Category.{v} C] :
    Quotient (splitTypeCatSetoid C) → Quotient (cwfSetoid (RezkCompletion C)) :=
  fun q ↦ repMapQuotientEquivCwFRezk C (cwfQuotientEquivRepMap C
    ((cwfQuotientEquivSplitTypeCat (C := C)).symm q))

@[simp]
lemma splitTypeCatQuotientToCwFRezk_mk (C : Type u) [Category.{v} C]
    (S : SplitTypeCatStructure C) :
    splitTypeCatQuotientToCwFRezk C ⟦S⟧ =
      repMapQuotientEquivCwFRezk C ⟦(splitTypeCatToCwF S).toRepMap⟧ := rfl

/-- Full unified comparison commutativity: composing the equivalences from split type-category
structures on `C` to CwF structures on `RezkCompletion C` sends `⟦S⟧` to
`⟦transferCwFRezk C (splitTypeCatToCwF S)⟧`. -/
theorem splitTypeCatQuotientToCwFRezk_eq (C : Type u) [Category.{v} C]
    (S : SplitTypeCatStructure C) :
    splitTypeCatQuotientToCwFRezk C ⟦S⟧ = ⟦transferCwFRezk C (splitTypeCatToCwF S)⟧ :=
  (transferCwFRezk_quotient_eq C (splitTypeCatToCwF S)).symm

/-- For any category `C` with a univalent path groupoid `G`, bijection between `G`-path
isomorphism classes of CwF structures and `G`-path isomorphism classes of `yoneda`-relative
universes on `C`. -/
@[expose]
noncomputable def cwfPathQuotientEquivRelUnivPathYoneda {C : Type u} [Category.{v} C]
    {G : PathGroupoid.{w} C} (hG : G.IsUnivalent) :
    Quotient (cwfPathSetoid G) ≃
      Quotient (arrowRelUnivPathSetoid (yoneda (C := C)) hG) :=
  (cwfPathQuotientEquivRepMap hG).trans
    ((repMapQuotientEquivWeakRelUnivYoneda C).trans
      (arrowRelUnivPathQuotientEquivWeak (yoneda (C := C)) hG).symm)

@[simp]
lemma cwfPathQuotientEquivRelUnivPathYoneda_apply {C : Type u} [Category.{v} C]
    {G : PathGroupoid.{w} C} (hG : G.IsUnivalent) (q : Quotient (cwfPathSetoid G)) :
    arrowRelUnivPathQuotientEquivWeak (yoneda (C := C)) hG
        (cwfPathQuotientEquivRelUnivPathYoneda hG q) =
      repMapQuotientEquivWeakRelUnivYoneda C (cwfPathQuotientEquivRepMap hG q) := by
  simp [cwfPathQuotientEquivRelUnivPathYoneda]

/-- On any category `C` with univalent `G : PathGroupoid C`, passing from `CwFPathObj G` to
`ArrowRelUnivPathObj yoneda hG` and forgetting to weak relative universes agrees with forgetting to
`RepMap C` first. -/
theorem cwfPathToRelUnivPath_forget_eq_cwfToRepMap {C : Type u} [Category.{v} C]
    {G : PathGroupoid.{w} C} (hG : G.IsUnivalent) (K : CwFStructure C) :
    arrowRelUnivPathQuotientEquivWeak (yoneda (C := C)) hG
        (cwfPathQuotientEquivRelUnivPathYoneda hG ⟦K⟧) =
      repMapQuotientEquivWeakRelUnivYoneda C (cwfPathQuotientEquivRepMap hG ⟦K⟧) :=
  cwfPathQuotientEquivRelUnivPathYoneda_apply hG ⟦K⟧

/-- Path-groupoid version of `transferCwFRezk_quotient_eq`: in
`Quotient (cwfPathSetoid (rezkPathGroupoid C))`, `⟦transferCwFRezk C K⟧` equals
`repMapQuotientEquivCwFPathRezk C ⟦K.toRepMap⟧`. -/
theorem transferCwFRezk_pathQuotient_eq (C : Type u) [Category.{v} C] (K : CwFStructure C) :
    (⟦transferCwFRezk C K⟧ : Quotient (cwfPathSetoid (rezkPathGroupoid C))) =
      repMapQuotientEquivCwFPathRezk C ⟦K.toRepMap⟧ := by
  apply (cwfPathQuotientEquivRepMap (isUnivalent_rezkPathGroupoid C)).injective
  rw [cwfPathQuotientEquivRepMap_mk, cwfToRepMap_transferCwFRezk_eq,
    repMapQuotientEquivCwFPathRezk_mk, Equiv.apply_symm_apply]

/-- Full chain from split type-category structures on `C` to `rezkPathGroupoid C`-path isomorphism
classes of CwF structures on `RezkCompletion C`. -/
@[expose]
noncomputable def splitTypeCatQuotientToCwFPathRezk (C : Type u) [Category.{v} C] :
    Quotient (splitTypeCatSetoid C) → Quotient (cwfPathSetoid (rezkPathGroupoid C)) :=
  fun q ↦ repMapQuotientEquivCwFPathRezk C (cwfQuotientEquivRepMap C
    ((cwfQuotientEquivSplitTypeCat (C := C)).symm q))

@[simp]
lemma splitTypeCatQuotientToCwFPathRezk_mk (C : Type u) [Category.{v} C]
    (S : SplitTypeCatStructure C) :
    splitTypeCatQuotientToCwFPathRezk C ⟦S⟧ =
      repMapQuotientEquivCwFPathRezk C ⟦(splitTypeCatToCwF S).toRepMap⟧ := rfl

/-- Full path-groupoid unified comparison commutativity: composing the equivalences from split
type-category structures on `C` to `rezkPathGroupoid C`-path isomorphism classes of CwF structures
on `RezkCompletion C` sends `⟦S⟧` to `⟦transferCwFRezk C (splitTypeCatToCwF S)⟧`. -/
theorem splitTypeCatQuotientToCwFPathRezk_eq (C : Type u) [Category.{v} C]
    (S : SplitTypeCatStructure C) :
    splitTypeCatQuotientToCwFPathRezk C ⟦S⟧ = ⟦transferCwFRezk C (splitTypeCatToCwF S)⟧ :=
  (transferCwFRezk_pathQuotient_eq C (splitTypeCatToCwF S)).symm

/-- Transfer map from isomorphism classes of `yoneda`-relative universes on `C` to
`rezkPathGroupoid C`-path isomorphism classes of `yoneda`-relative universes on
`RezkCompletion C`. -/
@[expose]
noncomputable def arrowRelUnivPathTransfer (C : Type u) [Category.{v} C] :
    Quotient (arrowRelUnivSetoid (yoneda (C := C))) →
      Quotient (arrowRelUnivPathSetoid (yoneda (C := RezkCompletion C))
        (isUnivalent_rezkPathGroupoid C)) :=
  let F := rezkEta C
  let hF := isWeakEquivalence_rezkEta C
  let : F.IsEquivalence := isEquivalence_of_isWeakEquivalence F hF
  let S := transferPreShvFunctor F hF
  let : PreservesLimitsOfShape WalkingCospan S :=
    (Adjunction.isEquivalencePreservesLimits.{0, 0} S).preservesLimitsOfShape
  Quotient.lift
    (fun U ↦ ⟦⟨S.mapArrow.obj U.arrow,
      transferRelUniverseOfEssSurj (yonedaTransferIso F hF) U.arrow U.univ⟩⟧)
    fun _ _ ⟨φ⟩ ↦ Quotient.sound ⟨ArrowRelUnivPathIso.ofArrowIso (S.mapArrow.mapIso φ.iso)⟩

/-- Path-groupoid Rezk transfer of `yoneda`-relative universes commutes with forgetting to weak
relative universes. -/
theorem arrowRelUnivPathTransfer_forget_eq (C : Type u) [Category.{v} C]
    (q : Quotient (arrowRelUnivSetoid (yoneda (C := C)))) :
    let F := rezkEta C
    let hF := isWeakEquivalence_rezkEta C
    let : F.IsEquivalence := isEquivalence_of_isWeakEquivalence F hF
    arrowRelUnivPathQuotientEquivWeak (yoneda (C := RezkCompletion C))
        (isUnivalent_rezkPathGroupoid C) (arrowRelUnivPathTransfer C q) =
      weakRelUnivQuotientEquiv (yonedaTransferIso F hF)
        (arrowRelUnivForgetToWeak (yoneda (C := C)) q) := by
  refine Quotient.inductionOn q fun U ↦ ?_
  exact Quotient.sound ⟨WeakRelUnivIso.refl _⟩

/-- `transferCwFRezk C` agrees with `arrowRelUnivPathTransfer C` in
`Quotient (arrowRelUnivPathSetoid (yoneda (C := RezkCompletion C)) _)`. -/
theorem cwfToRelUnivPath_transferCwFRezk_eq (C : Type u) [Category.{v} C]
    (K : CwFStructure C) :
    cwfPathQuotientEquivRelUnivPathYoneda (isUnivalent_rezkPathGroupoid C) ⟦transferCwFRezk C K⟧ =
      arrowRelUnivPathTransfer C (cwfQuotientEquivRelUnivYoneda C ⟦K⟧) := by
  apply (arrowRelUnivPathQuotientEquivWeak (yoneda (C := RezkCompletion C))
    (isUnivalent_rezkPathGroupoid C)).injective
  rw [cwfPathToRelUnivPath_forget_eq_cwfToRepMap, arrowRelUnivPathTransfer_forget_eq]
  rw [cwfPathQuotientEquivRepMap_mk, cwfToRepMap_transferCwFRezk_eq,
    repMapQuotientEquivOfWeakEquiv_mk]
  exact Quotient.sound ⟨WeakRelUnivIso.refl _⟩

/-- Strict (unquotiented) left-hand unified diagram commutativity for an arbitrary category `C`:
converting a CwF structure to a `yoneda`-relative universe and forgetting to a weak relative
universe is strictly equal (`rfl`) to forgetting to a representable map and converting to a weak
`yoneda`-relative universe. -/
theorem cwfEquivRelUnivYoneda_forget_eq (C : Type u) [Category.{v} C] (K : CwFStructure C) :
    (⟨(cwfEquivRelUnivYoneda C K).1, (cwfEquivRelUnivYoneda C K).2.toWeakRelUniverse⟩ :
        WeakRelUnivObj (yoneda (C := C))) =
      repMapEquivWeakRelUnivYoneda C K.toRepMap :=
  rfl

/-- Strict (unquotiented) transfer-to-universe commutativity: applying `cwfEquivRelUnivYoneda D` to
`transferCwFWeakEquiv F hF K` equals the transferred `yoneda`-relative universe structure on
`(transferPreShvFunctor F hF).mapArrow.obj (Arrow.mk K.p)`. -/
theorem cwfEquivRelUnivYoneda_transferCwFWeakEquiv_eq {C : Type u₁} [Category.{v} C]
    {D : Type u₂} [Category.{v} D] (F : C ⥤ D) (hF : IsWeakEquivalence F) (K : CwFStructure C) :
    let : F.IsEquivalence := isEquivalence_of_isWeakEquivalence F hF
    let S := transferPreShvFunctor F hF
    let : PreservesLimitsOfShape WalkingCospan S :=
      (Adjunction.isEquivalencePreservesLimits.{0, 0} S).preservesLimitsOfShape
    cwfEquivRelUnivYoneda D (transferCwFWeakEquiv F hF K) =
      ⟨S.mapArrow.obj (cwfEquivRelUnivYoneda C K).1,
        transferRelUniverseOfEssSurj (yonedaTransferIso F hF)
          (cwfEquivRelUnivYoneda C K).1 (cwfEquivRelUnivYoneda C K).2⟩ := by
  dsimp only [transferCwFWeakEquiv]
  exact (cwfEquivRelUnivYoneda D).apply_symm_apply _

/-- Strict (unquotiented) Rezk transfer-to-universe commutativity for an arbitrary category `C`. -/
theorem cwfEquivRelUnivYoneda_transferCwFRezk_eq (C : Type u) [Category.{v} C]
    (K : CwFStructure C) :
    let F := rezkEta C
    let hF := isWeakEquivalence_rezkEta C
    let : F.IsEquivalence := isEquivalence_of_isWeakEquivalence F hF
    let S := transferPreShvFunctor F hF
    let : PreservesLimitsOfShape WalkingCospan S :=
      (Adjunction.isEquivalencePreservesLimits.{0, 0} S).preservesLimitsOfShape
    cwfEquivRelUnivYoneda (RezkCompletion C) (transferCwFRezk C K) =
      ⟨S.mapArrow.obj (cwfEquivRelUnivYoneda C K).1,
        transferRelUniverseOfEssSurj (yonedaTransferIso F hF)
          (cwfEquivRelUnivYoneda C K).1 (cwfEquivRelUnivYoneda C K).2⟩ :=
  cwfEquivRelUnivYoneda_transferCwFWeakEquiv_eq (rezkEta C) (isWeakEquivalence_rezkEta C) K

/-- Strict (unquotiented) arrow-level commutativity for `transferCwFWeakEquiv`: forgetting
`transferCwFWeakEquiv F hF K` to `RepMap` has underlying arrow equal to
`(transferPreShvFunctor F hF).mapArrow.obj K.toRepMap.toArrow`. -/
theorem cwfToRepMap_transferCwFWeakEquiv_toArrow {C : Type u₁} [Category.{v} C]
    {D : Type u₂} [Category.{v} D] (F : C ⥤ D) (hF : IsWeakEquivalence F) (K : CwFStructure C) :
    (transferCwFWeakEquiv F hF K).toRepMap.toArrow =
      (transferPreShvFunctor F hF).mapArrow.obj K.toRepMap.toArrow :=
  rfl

/-- Groupoid equivalence `CwFPathObj G ≌ ArrowRelUnivPathObj (yoneda (C := C)) hG` for any
univalent path groupoid `G` on `C`. -/
@[expose]
noncomputable def cwfPathGroupoidEquivRelUnivPathYoneda {C : Type u} [Category.{v} C]
    {G : PathGroupoid.{w} C} (hG : G.IsUnivalent) :
    CwFPathObj G ≌ ArrowRelUnivPathObj (yoneda (C := C)) hG :=
  (cwfPathGroupoidEquivRepMapGroupoid hG).trans
    ((repMapGroupoidEquivWeakRelUnivYoneda C).trans
      (arrowRelUnivPathGroupoidEquivWeak (yoneda (C := C)) hG).symm)

/-- Unquotiented groupoid-level commutativity for univalent `G`: passing from `CwFPathObj G` to
`ArrowRelUnivPathObj yoneda hG` and forgetting to `WeakRelUnivObj yoneda` is naturally isomorphic
to forgetting to `RepMapObj C` and converting to `WeakRelUnivObj yoneda`. -/
@[expose]
noncomputable def cwfPathGroupoidEquivRelUnivPathYonedaForgetIso {C : Type u} [Category.{v} C]
    {G : PathGroupoid.{w} C} (hG : G.IsUnivalent) :
    (cwfPathGroupoidEquivRelUnivPathYoneda hG).functor ⋙
        (arrowRelUnivPathGroupoidEquivWeak (yoneda (C := C)) hG).functor ≅
      cwfPathForgetFunctor G ⋙ (repMapGroupoidEquivWeakRelUnivYoneda C).functor :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft
      ((cwfPathGroupoidEquivRepMapGroupoid hG).functor ⋙
        (repMapGroupoidEquivWeakRelUnivYoneda C).functor)
      (arrowRelUnivPathGroupoidEquivWeak (yoneda (C := C)) hG).counitIso ≪≫
    Functor.rightUnitor _

/-- Rezk transfer of `G`-path isomorphism classes of CwF structures for an **arbitrary** (possibly
non-univalent) path groupoid `G : PathGroupoid C` on `C`, into `rezkPathGroupoid C`-path
isomorphism classes on `RezkCompletion C`. -/
@[expose]
noncomputable def cwfPathTransferRezk (C : Type u) [Category.{v} C] (G : PathGroupoid.{w} C) :
    Quotient (cwfPathSetoid G) → Quotient (cwfPathSetoid (rezkPathGroupoid C)) :=
  Quotient.lift (fun K ↦ ⟦transferCwFRezk C K⟧) fun K₁ K₂ ⟨φ⟩ ↦ by
    have h₁ := transferCwFRezk_pathQuotient_eq C K₁
    have h₂ := transferCwFRezk_pathQuotient_eq C K₂
    have hrep : (⟦K₁.toRepMap⟧ : Quotient (repMapSetoid C)) = ⟦K₂.toRepMap⟧ :=
      Quotient.sound ⟨⟨φ.tyIso, φ.tmIso, φ.p_comm⟩⟩
    exact h₁.trans (congrArg (repMapQuotientEquivCwFPathRezk C) hrep) |>.trans h₂.symm

@[simp]
lemma cwfPathTransferRezk_mk (C : Type u) [Category.{v} C] (G : PathGroupoid.{w} C)
    (K : CwFStructure C) :
    cwfPathTransferRezk C G ⟦K⟧ = ⟦transferCwFRezk C K⟧ := rfl

/-- For an arbitrary (possibly non-univalent) `G : PathGroupoid C`, `cwfPathTransferRezk C G`
commutes with forgetting `CwFPathObj G` to `RepMap` and `repMapQuotientEquivCwFPathRezk C`. -/
theorem cwfPathTransferRezk_forget_eq (C : Type u) [Category.{v} C] {G : PathGroupoid.{w} C}
    (q : Quotient (cwfPathSetoid G)) :
    cwfPathTransferRezk C G q =
      repMapQuotientEquivCwFPathRezk C
        (Quotient.lift (fun K : CwFStructure C ↦ (⟦K.toRepMap⟧ : Quotient (repMapSetoid C)))
          (fun _ _ h ↦ by
            rcases h with ⟨φ⟩
            exact Quotient.sound ⟨⟨φ.tyIso, φ.tmIso, φ.p_comm⟩⟩) q) := by
  refine Quotient.inductionOn q fun K ↦ ?_
  exact transferCwFRezk_pathQuotient_eq C K

end TransferAndRezkCompletion

section ConcreteInstantiations

/-- Fiber type family for the concrete dependent `Fam` model over `Type 0`: `false ↦ PUnit`,
`true ↦ Bool`. -/
@[expose] def famEl (b : Bool) : Type 0 :=
  cond b Bool PUnit

/-- Concrete dependent CwF model `famCwF : CwFStructure (Type 0)` where types over `Γ` are maps
`Γ → Bool` and terms are dependent sections `(γ : Γ) → famEl (A γ)`. -/
@[expose] def famCwF : CwFStructure (Type 0) where
  ty :=
    { obj := fun Γ ↦ Γ.unop → Bool
      map := fun f ↦ ↾fun (A : _ → Bool) γ ↦ A (f.unop γ)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  tm :=
    { obj := fun Γ ↦ Σ A : Γ.unop → Bool, (γ : Γ.unop) → famEl (A γ)
      map := fun f ↦ ↾fun (t : Σ A : _ → Bool, _) ↦
        ⟨fun γ ↦ t.1 (f.unop γ), fun γ ↦ t.2 (f.unop γ)⟩
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  p :=
    { app := fun _ ↦ ↾fun t ↦ t.1
      naturality := fun _ _ _ ↦ rfl }
  ext Γ A := Σ γ : Γ, famEl (A γ)
  π _ := ↾Sigma.fst
  te A := ⟨fun x ↦ A x.1, fun x ↦ x.2⟩
  p_te _ := rfl
  isPullback {Γ} A := by
    refine IsPullback.of_forall_isPullback_app fun Δ ↦ ?_
    rw [CategoryTheory.Limits.Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · refine ConcreteCategory.ext (TypeCat.Fun.ext (funext fun g ↦ rfl))
    · intro g₁ g₂ ⟨hg₁, hg₂⟩
      refine ConcreteCategory.ext (TypeCat.Fun.ext (funext fun δ ↦ ?_))
      have hfst : (ConcreteCategory.hom g₁ δ).1 = (ConcreteCategory.hom g₂ δ).1 :=
        congrArg (fun (h : (yoneda.obj Γ).obj Δ) ↦ ConcreteCategory.hom h δ) hg₂
      have hB : (fun δ' ↦ A (ConcreteCategory.hom g₁ δ').1) =
          (fun δ' ↦ A (ConcreteCategory.hom g₂ δ').1) :=
        (Sigma.ext_iff.mp hg₁).1
      have ht : (fun δ' ↦ (ConcreteCategory.hom g₁ δ').2) ≍
          (fun δ' ↦ (ConcreteCategory.hom g₂ δ').2) :=
        (Sigma.ext_iff.mp hg₁).2
      have hδ : (ConcreteCategory.hom g₁ δ).2 ≍ (ConcreteCategory.hom g₂ δ).2 := by
        have aux : ∀ {B₁ B₂ : Δ.unop → Bool}
            {t₁ : (δ' : Δ.unop) → famEl (B₁ δ')} {t₂ : (δ' : Δ.unop) → famEl (B₂ δ')},
            B₁ = B₂ → t₁ ≍ t₂ → t₁ δ ≍ t₂ δ := by
          rintro B _ t₁ t₂ rfl ht'
          exact heq_of_eq (congrFun (eq_of_heq ht') δ)
        exact aux hB ht
      exact Sigma.ext hfst hδ
    · rintro ⟨B, t⟩ f hB
      dsimp [yonedaEquiv] at hB
      have hBf : B = fun δ ↦ A (ConcreteCategory.hom f δ) := hB
      subst hBf
      refine ⟨↾fun δ ↦ ⟨ConcreteCategory.hom f δ, t δ⟩, rfl, rfl⟩

/-- The induced split type-category structure on `Type 0` from `famCwF`. -/
@[expose] noncomputable def famSplitTypeCat : SplitTypeCatStructure (Type 0) :=
  cwfToSplitTypeCat famCwF

/-- The underlying representable map of `famCwF`. -/
@[expose] def famRepMap : RepMap (Type 0) :=
  famCwF.toRepMap

/-- Concrete CwF transferred from the large locally small category `Type 0` (`famCwF`) to its
Rezk completion `RezkCompletion (Type 0)`. -/
@[expose] noncomputable def famCwFRezk : CwFStructure (RezkCompletion (Type 0)) :=
  transferCwFRezk (Type 0) famCwF

/-- Regression witness verifying that `repMapQuotientEquivCwFRezk` applies directly to the large
locally small category `Type 0` (`famRepMap`) and matches `famCwFRezk`. -/
theorem famCwFRezk_quotient_eq :
    repMapQuotientEquivCwFRezk (Type 0) ⟦famRepMap⟧ = ⟦famCwFRezk⟧ :=
  (transferCwFRezk_quotient_eq (Type 0) famCwF).symm

/-- Non-degeneracy witness for `famCwF`: over `PUnit`, the fiber over `fun _ ↦ true` has
cardinality 2 while the fiber over `fun _ ↦ false` has cardinality 1, so the two extended contexts
are not isomorphic. -/
theorem famCwF_nontrivial_fibers :
    IsEmpty (famCwF.ext PUnit.{1} (fun _ : PUnit.{1} ↦ true) ≅
      famCwF.ext PUnit.{1} (fun _ : PUnit.{1} ↦ false)) := by
  refine ⟨fun e ↦ ?_⟩
  have h1 : famCwF.ext PUnit.{1} (fun _ : PUnit.{1} ↦ true) ≃ Bool :=
    { toFun := fun x ↦ x.2
      invFun := fun b ↦ ⟨PUnit.unit, b⟩
      left_inv := fun ⟨⟨⟩, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h2 : famCwF.ext PUnit.{1} (fun _ : PUnit.{1} ↦ false) ≃ PUnit.{1} :=
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦ ⟨PUnit.unit, PUnit.unit⟩
      left_inv := fun ⟨⟨⟩, ⟨⟩⟩ ↦ rfl
      right_inv := fun ⟨⟩ ↦ rfl }
  let eqv : Bool ≃ PUnit.{1} := h1.symm.trans (e.toEquiv.trans h2)
  have htf : (eqv true : PUnit.{1}) = eqv false := Subsingleton.elim _ _
  have h : (true : Bool) = false := eqv.injective htf
  cases h

/-- Concrete non-trivial CwF on the non-gaunt one-object groupoid `SingleObj (Multiplicative
(ZMod 2))`, with two types per context given by `yoneda.obj star` and `p = 𝟙`. -/
@[expose] def zmod2CwF : CwFStructure (SingleObj (Multiplicative (ZMod 2))) where
  ty := yoneda.obj (SingleObj.star (Multiplicative (ZMod 2)))
  tm := yoneda.obj (SingleObj.star (Multiplicative (ZMod 2)))
  p := 𝟙 _
  ext Γ _ := Γ
  π _ := 𝟙 _
  te A := A
  p_te _ := by simp
  isPullback {Γ} A := by
    refine IsPullback.of_forall_isPullback_app fun Δ ↦ ?_
    rw [CategoryTheory.Limits.Types.isPullback_iff]
    refine ⟨by simp [yonedaEquiv], ?_, ?_⟩
    · intro g₁ g₂ ⟨_, hg₂⟩
      simpa using hg₂
    · intro t f h
      refine ⟨f, ?_, by simp⟩
      dsimp [yonedaEquiv] at h ⊢
      simpa using h.symm

/-- Concrete CwF transferred from `zmod2CwF` to the non-gaunt Rezk completion
`RezkCompletion (SingleObj (Multiplicative (ZMod 2)))`. -/
@[expose] noncomputable def zmod2CwFRezk :
    CwFStructure (RezkCompletion (SingleObj (Multiplicative (ZMod 2)))) :=
  transferCwFRezk (SingleObj (Multiplicative (ZMod 2))) zmod2CwF

/-- Joint intended-domain sanity witness: `zmod2CwF` transfers to `zmod2CwFRezk` on a genuinely
non-gaunt Rezk completion, matching the quotient equivalence `repMapQuotientEquivCwFRezk`. -/
theorem zmod2CwFRezk_quotient_eq :
    repMapQuotientEquivCwFRezk (SingleObj (Multiplicative (ZMod 2))) ⟦zmod2CwF.toRepMap⟧ =
      ⟦zmod2CwFRezk⟧ :=
  (transferCwFRezk_quotient_eq (SingleObj (Multiplicative (ZMod 2))) zmod2CwF).symm

end ConcreteInstantiations

end Papers.arxiv_1705_04310
