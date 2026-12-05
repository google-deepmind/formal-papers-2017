module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Morrison, David Penneys, "Monoidal
   categories enriched in braided monoidal categories", arXiv:1701.00567,
   https://arxiv.org/abs/1701.00567. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1701_00567.OplaxBraidedLift
public import Papers.arxiv_1701_00567.EnrichingFromOplax
public import Papers.arxiv_1701_00567.EnrichingFromOplaxMonoidal
public import Papers.arxiv_1701_00567.VMonoidalFunctor

/-!
# Section 7 (Part 2): Equivalence $\mathcal{C} \simeq_{\mathcal{V}} \mathcal{C}^{\mathcal{V}}
\dslash \mathcal{F}$

Formalizes Theorem 7.4 (`enriched.tex:3644-3914`) of Morrison
and Penneys (`arXiv:1701.00567v1`) under standard Lean axioms.

Given a rigid $\mathcal{V}$-monoidal category $\mathcal{C}$ and a left adjunction
$\mathcal{F} \dashv \mathrm{Tr}_{\mathcal{V}}$, we lift $\mathcal{F}$ to a braided oplax monoidal
functor $\mathcal{F}^Z : \mathcal{V} \to Z(\mathcal{C}^{\mathcal{V}})$, form the quotient
$\mathcal{V}$-monoidal category $\mathcal{C}^{\mathcal{V}} \dslash \mathcal{F}$, and construct
mutually inverse strict $\mathcal{V}$-monoidal functors
`toQuotFunctor : VMonoidalFunctor V C (QuotCat (liftedTraceAdjunction adj))` and
`fromQuotFunctor : VMonoidalFunctor V (QuotCat (liftedTraceAdjunction adj)) C`, yielding the
$\mathcal{V}$-monoidal equivalence `fromEnrichedToFunctorAndBack`.

## Main declarations

- `Papers.arxiv_1701_00567.liftedTraceAdjunction`: the adjunction
  `forgetF (oplaxCenterLift adj) ⊣ traceFunctor V C` obtained from `adj : F ⊣ traceFunctor V C`.
- `Papers.arxiv_1701_00567.toQuotMap` and `Papers.arxiv_1701_00567.fromQuotMap`: the
  hom-object morphisms $\mathcal{G}_{a \to b}$ and $\mathcal{H}_{x \to y}$ defined as mates
  (Equation (7.5)), together with `evalMor_eq_whiskerLeft_toQuotMap` (Equation (7.6)) and
  `quotEvalMor_eq_whiskerLeft_fromQuotMap` (Equation (7.7)).
- `Papers.arxiv_1701_00567.toQuotFunctor`, `Papers.arxiv_1701_00567.fromQuotFunctor`,
  `Papers.arxiv_1701_00567.toQuotFunctor_isStrict`, and
  `Papers.arxiv_1701_00567.fromQuotFunctor_isStrict`: the strict $\mathcal{V}$-monoidal functors
  $\mathcal{G}$ and $\mathcal{H}$.
- `Papers.arxiv_1701_00567.toQuotEquiv` and
  `Papers.arxiv_1701_00567.fromEnrichedToFunctorAndBack`: Theorem 7.4.

## Source correspondence

- `enriched.tex`, Section 7 (`lines 3644–3914`,
  `arXiv:1701.00567v1`).
-/

@[expose] public section

namespace Papers.arxiv_1701_00567

open CategoryTheory MonoidalCategory BraidedCategory ForgetEnrichment

universe w v u₁

section FromEnrichedToFunctorAndBack

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C] [RigidVMonoidal V C]
variable {F : V ⥤ ForgetEnrichment V C}

/-- Re-package `adj : F ⊣ traceFunctor V C` as an adjunction for `forgetF (oplaxCenterLift adj)`,
which agrees definitionally with `F` on objects and morphisms. -/
def liftedTraceAdjunction (adj : F ⊣ traceFunctor V C) :
    forgetF (oplaxCenterLift adj) ⊣ traceFunctor V C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun v X ↦ adj.homEquiv v X
      homEquiv_naturality_left_symm := fun f g ↦ adj.homEquiv_naturality_left_symm f g
      homEquiv_naturality_right := fun f g ↦ adj.homEquiv_naturality_right f g }

theorem liftedTraceAdjunction_homEquiv_apply (adj : F ⊣ traceFunctor V C)
    (v : V) (X : ForgetEnrichment V C) (f : (forgetF (oplaxCenterLift adj)).obj v ⟶ X) :
    (liftedTraceAdjunction adj).homEquiv v X f = adj.homEquiv v X f := by
  rw [liftedTraceAdjunction, Adjunction.mkOfHomEquiv_homEquiv]; rfl

theorem liftedTraceAdjunction_homEquiv_symm_apply (adj : F ⊣ traceFunctor V C)
    (v : V) (X : ForgetEnrichment V C) (g : v ⟶ (traceFunctor V C).obj X) :
    ((liftedTraceAdjunction adj).homEquiv v X).symm g = (adj.homEquiv v X).symm g := by
  rw [liftedTraceAdjunction, Adjunction.mkOfHomEquiv_homEquiv]; rfl

/-- Left-naturality evaluation formula for `homAdjunction adj a`. -/
theorem homAdjunction_homEquiv_symm_eq (adj : F ⊣ traceFunctor V C)
    (a b : C) {v : V} (f : v ⟶ (a ⟶[V] b)) :
    ((homAdjunction adj a).homEquiv v (ForgetEnrichment.of V b)).symm f =
      (ForgetEnrichment.of V a ◁ F.map f) ≫ evalMor adj a b := by
  have h := (homAdjunction adj a).homEquiv_naturality_left_symm
    (Y := ForgetEnrichment.of V b) f (𝟙 ((homFromFunctor V a).obj (ForgetEnrichment.of V b)))
  have hid : f ≫ 𝟙 ((homFromFunctor V a).obj (ForgetEnrichment.of V b)) = f :=
    Category.comp_id f
  rw [hid] at h
  exact h.trans (congrArg ((leftMulFunctor F a).map f ≫ ·)
    (evalMor_eq_homEquiv_symm_id adj a b).symm)

/-- Hom-object morphism $\mathcal{G}_{a \to b} : \mathcal{C}(a \to b) \to
\mathcal{C}^{\mathcal{V}} \dslash \mathcal{F}(a \to b)$ (`enriched.tex:3710, 3724-3742`),
defined as the mate of `evalMor adj a b` under `quotAdj (liftedTraceAdjunction adj)`. -/
noncomputable def toQuotMap (adj : F ⊣ traceFunctor V C) [F.OplaxMonoidal] [adj.IsMonoidal]
    (a b : C) :
    (a ⟶[V] b) ⟶
      (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V a) ⟶[V]
        QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V b)) :=
  (quotAdj (liftedTraceAdjunction adj) (QuotCat.of (ForgetEnrichment.of V a))).homEquiv
    (a ⟶[V] b) (ForgetEnrichment.of V b) (evalMor adj a b)

/-- Hom-object morphism $\mathcal{H}_{x \to y} : \mathcal{C}^{\mathcal{V}} \dslash
\mathcal{F}(x \to y) \to \mathcal{C}(x \to y)$ (`enriched.tex:3716, 3744-3762`), defined as the
mate of `quotEvalMor (liftedTraceAdjunction adj) x y` under `homAdjunction adj`. -/
noncomputable def fromQuotMap (adj : F ⊣ traceFunctor V C) [F.OplaxMonoidal] [adj.IsMonoidal]
    (x y : QuotCat (liftedTraceAdjunction adj)) :
    (x ⟶[V] y) ⟶ (ForgetEnrichment.to V x.to ⟶[V] ForgetEnrichment.to V y.to) :=
  (homAdjunction adj (ForgetEnrichment.to V x.to)).homEquiv (x ⟶[V] y) y.to
    (quotEvalMor (liftedTraceAdjunction adj) x y)

/-- Formula Equation (7.6) (`enriched.tex:3767-3791`):
$\varepsilon_{a \to b} = (\mathrm{id}_a \mathcal{F}(\mathcal{G}_{a \to b})) \circ
\bar{\varepsilon}_{a \to b}$. -/
@[reassoc]
theorem evalMor_eq_whiskerLeft_toQuotMap (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] (a b : C) :
    evalMor adj a b =
      (ForgetEnrichment.of V a ◁ F.map (toQuotMap adj a b)) ≫
        quotEvalMor (liftedTraceAdjunction adj)
          (QuotCat.of (ForgetEnrichment.of V a)) (QuotCat.of (ForgetEnrichment.of V b)) := by
  have h := quotAdj_homEquiv_symm_eq (adj := liftedTraceAdjunction adj)
    (QuotCat.of (ForgetEnrichment.of V a)) (QuotCat.of (ForgetEnrichment.of V b))
    (toQuotMap adj a b)
  exact (((quotAdj (liftedTraceAdjunction adj) (QuotCat.of (ForgetEnrichment.of V a))).homEquiv
    (a ⟶[V] b) (ForgetEnrichment.of V b)).symm_apply_apply (evalMor adj a b)).symm.trans h

/-- Formula Equation (7.7) (`enriched.tex:3794-3818`):
$\bar{\varepsilon}_{x \to y} = (\mathrm{id}_x \mathcal{F}(\mathcal{H}_{x \to y})) \circ
\varepsilon_{x \to y}$. -/
@[reassoc]
theorem quotEvalMor_eq_whiskerLeft_fromQuotMap (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] (x y : QuotCat (liftedTraceAdjunction adj)) :
    quotEvalMor (liftedTraceAdjunction adj) x y =
      (ForgetEnrichment.of V (ForgetEnrichment.to V x.to) ◁ F.map (fromQuotMap adj x y)) ≫
        evalMor adj (ForgetEnrichment.to V x.to) (ForgetEnrichment.to V y.to) := by
  rw [← homAdjunction_homEquiv_symm_eq adj (ForgetEnrichment.to V x.to)
    (ForgetEnrichment.to V y.to)]
  exact (((homAdjunction adj (ForgetEnrichment.to V x.to)).homEquiv
    (x ⟶[V] y) y.to).symm_apply_apply
    (quotEvalMor (liftedTraceAdjunction adj) x y)).symm

private lemma homAdjunction_eq_quotAdj_comp_iso (adj : F ⊣ traceFunctor V C)
    (a : C) (v : V) (B : ForgetEnrichment V C)
    (f : ForgetEnrichment.of V a ⊗ F.obj v ⟶ B) :
    (homAdjunction adj a).homEquiv v B f =
      (quotAdj (liftedTraceAdjunction adj) (QuotCat.of (ForgetEnrichment.of V a))).homEquiv v B f ≫
        (homFromLeftDualIso V a (ForgetEnrichment.to V B)).hom := by
  rw [homAdjunction_homEquiv_apply,
    quotAdj_homEquiv_apply (liftedTraceAdjunction adj) (QuotCat.of (ForgetEnrichment.of V a)) v B f]
  exact congrArg (· ≫ (homFromLeftDualIso V a (ForgetEnrichment.to V B)).hom)
    ((liftedTraceAdjunction_homEquiv_apply adj v _ _).symm)

/-- `toQuotMap adj a b` coincides with the Frobenius reciprocity isomorphism
`(homFromLeftDualIso V a b).inv`. -/
theorem toQuotMap_eq_homFromLeftDualIso_inv (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] (a b : C) :
    toQuotMap adj a b = (homFromLeftDualIso V a b).inv := by
  have h : (homAdjunction adj a).homEquiv (a ⟶[V] b) (ForgetEnrichment.of V b)
        (evalMor adj a b) =
      (quotAdj (liftedTraceAdjunction adj) (QuotCat.of (ForgetEnrichment.of V a))).homEquiv
        (a ⟶[V] b) (ForgetEnrichment.of V b) (evalMor adj a b) ≫
        (homFromLeftDualIso V a b).hom :=
    homAdjunction_eq_quotAdj_comp_iso adj a (a ⟶[V] b) (ForgetEnrichment.of V b)
      (evalMor adj a b)
  rw [homAdjunction_homEquiv_evalMor] at h
  have h1 : 𝟙 (a ⟶[V] b) ≫ (homFromLeftDualIso V a b).inv = toQuotMap adj a b :=
    ((homFromLeftDualIso V a b).comp_inv_eq).mpr h
  exact h1.symm.trans (Category.id_comp _)

/-- `fromQuotMap adj x y` coincides with the Frobenius reciprocity isomorphism
`(homFromLeftDualIso V (ForgetEnrichment.to V x.to) (ForgetEnrichment.to V y.to)).hom`. -/
theorem fromQuotMap_eq_homFromLeftDualIso_hom (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] (x y : QuotCat (liftedTraceAdjunction adj)) :
    fromQuotMap adj x y =
      (homFromLeftDualIso V (ForgetEnrichment.to V x.to) (ForgetEnrichment.to V y.to)).hom := by
  cases x with
  | of x₀ =>
    have h := homAdjunction_eq_quotAdj_comp_iso adj (ForgetEnrichment.to V x₀)
      (QuotCat.of x₀ ⟶[V] y) y.to (quotEvalMor (liftedTraceAdjunction adj) (QuotCat.of x₀) y)
    exact h.trans ((congrArg (· ≫ (homFromLeftDualIso V (ForgetEnrichment.to V x₀)
      (ForgetEnrichment.to V y.to)).hom)
        (quotAdj_homEquiv_quotEvalMor (liftedTraceAdjunction adj) (QuotCat.of x₀) y)).trans
      (Category.id_comp _))

/-- `toQuotMap` and `fromQuotMap` are mutually inverse on hom-objects (`enriched.tex:3910-3913`). -/
@[reassoc (attr := simp)]
theorem toQuotMap_comp_fromQuotMap (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] (a b : C) :
    toQuotMap adj a b ≫
        fromQuotMap adj (QuotCat.of (ForgetEnrichment.of V a))
          (QuotCat.of (ForgetEnrichment.of V b)) =
      𝟙 (a ⟶[V] b) := by
  rw [toQuotMap_eq_homFromLeftDualIso_inv, fromQuotMap_eq_homFromLeftDualIso_hom]
  exact Iso.inv_hom_id _

/-- `fromQuotMap` and `toQuotMap` are mutually inverse on hom-objects (`enriched.tex:3910-3913`). -/
@[reassoc (attr := simp)]
theorem fromQuotMap_comp_toQuotMap (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] (x y : QuotCat (liftedTraceAdjunction adj)) :
    fromQuotMap adj x y ≫
        toQuotMap adj (ForgetEnrichment.to V x.to) (ForgetEnrichment.to V y.to) =
      𝟙 (x ⟶[V] y) := by
  rw [fromQuotMap_eq_homFromLeftDualIso_hom, toQuotMap_eq_homFromLeftDualIso_inv]
  exact Iso.hom_inv_id _

/-- `toQuotMap` preserves enriched identities (Equation (2.2)). -/
theorem toQuotMap_id (adj : F ⊣ traceFunctor V C) [F.OplaxMonoidal] [adj.IsMonoidal] (a : C) :
    eId V a ≫ toQuotMap adj a a =
      eId V (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V a)) := by
  apply quotHom_ext_of_mate (liftedTraceAdjunction adj) (QuotCat.of (ForgetEnrichment.of V a))
    (QuotCat.of (ForgetEnrichment.of V a))
  have hrhs : ((QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V a)).to ◁
        (forgetF (oplaxCenterLift adj)).map
          (eId V (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V a)))) ≫
        quotEvalMor (liftedTraceAdjunction adj) (QuotCat.of (ForgetEnrichment.of V a))
          (QuotCat.of (ForgetEnrichment.of V a)) =
      (ForgetEnrichment.of V a ◁ Functor.OplaxMonoidal.η F) ≫
        (ρ_ (ForgetEnrichment.of V a)).hom := by
    rw [QuotCat.eId_def, quotAdj_homEquiv_symm_quotUnit]
    exact congrArg (· ≫ (ρ_ (ForgetEnrichment.of V a)).hom)
      (congrArg (ForgetEnrichment.of V a ◁ ·) (oplaxCenterLift_forget_η adj))
  rw [hrhs]
  have hlhs : ((QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V a)).to ◁
        (forgetF (oplaxCenterLift adj)).map (eId V a ≫ toQuotMap adj a a)) ≫
      quotEvalMor (liftedTraceAdjunction adj) (QuotCat.of (ForgetEnrichment.of V a))
        (QuotCat.of (ForgetEnrichment.of V a)) =
      (ForgetEnrichment.of V a ◁ F.map (eId V a)) ≫ evalMor adj a a := by
    have hmc : (forgetF (oplaxCenterLift adj)).map (eId V a ≫ toQuotMap adj a a) =
        F.map (eId V a) ≫ F.map (toQuotMap adj a a) :=
      CategoryTheory.Functor.map_comp (forgetF (oplaxCenterLift adj)) _ _
    have hwl : ((QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V a)).to ◁
          (F.map (eId V a) ≫ F.map (toQuotMap adj a a))) ≫
        quotEvalMor (liftedTraceAdjunction adj) (QuotCat.of (ForgetEnrichment.of V a))
          (QuotCat.of (ForgetEnrichment.of V a)) =
        (ForgetEnrichment.of V a ◁ F.map (eId V a)) ≫
          ((ForgetEnrichment.of V a ◁ F.map (toQuotMap adj a a)) ≫
            quotEvalMor (liftedTraceAdjunction adj) (QuotCat.of (ForgetEnrichment.of V a))
              (QuotCat.of (ForgetEnrichment.of V a))) :=
      MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _
    exact (congrArg (fun x ↦ ((QuotCat.of (adj := liftedTraceAdjunction adj)
      (ForgetEnrichment.of V a)).to ◁ x) ≫ _) hmc).trans
        (hwl.trans (congrArg ((ForgetEnrichment.of V a ◁ F.map (eId V a)) ≫ ·)
          (evalMor_eq_whiskerLeft_toQuotMap adj a a).symm))
  refine hlhs.trans ?_
  have h2 : eId V a =
      (homAdjunction adj a).homEquiv (𝟙_ V) (ForgetEnrichment.of V a)
        ((ForgetEnrichment.of V a ◁ Functor.OplaxMonoidal.η F) ≫
          (ρ_ (ForgetEnrichment.of V a)).hom) := by
    let u : 𝟙_ V ⟶ (vUnit V C ⟶[V] ForgetEnrichment.to V (F.obj (𝟙_ V))) := adj.unit.app (𝟙_ V)
    have hu : u ≫ postCompHom V (vUnit V C)
          (ForgetEnrichment.homTo V (Functor.OplaxMonoidal.η F)) =
        eId V (vUnit V C) := by
      have h1 : adj.unit.app (𝟙_ V) ≫ (traceFunctor V C).map (Functor.OplaxMonoidal.η F) =
          adj.homEquiv (𝟙_ V) (𝟙_ (ForgetEnrichment V C)) (Functor.OplaxMonoidal.η F) :=
        (Adjunction.homEquiv_unit adj (𝟙_ V) (𝟙_ (ForgetEnrichment V C))
          (Functor.OplaxMonoidal.η F)).symm
      have h2 : adj.homEquiv (𝟙_ V) (ForgetEnrichment.of V (vUnit V C))
            (Functor.OplaxMonoidal.η F) = eId V (vUnit V C) := by
        rw [traceAdj_oplax_η_eq adj]
        exact (adj.homEquiv (𝟙_ V) (ForgetEnrichment.of V (vUnit V C))).apply_symm_apply _
      exact (congrArg (adj.unit.app (𝟙_ V) ≫ ·)
        (traceFunctor_map V (Functor.OplaxMonoidal.η F)).symm).trans (h1.trans h2)
    let g : 𝟙_ V ⟶ (vTensor V a (ForgetEnrichment.to V (F.obj (𝟙_ V))) ⟶[V] a) :=
      ForgetEnrichment.homTo V (X := ForgetEnrichment.of V a ⊗ F.obj (𝟙_ V))
        (Y := ForgetEnrichment.of V a)
        ((ForgetEnrichment.of V a ◁ Functor.OplaxMonoidal.η F) ≫
          (ρ_ (ForgetEnrichment.of V a)).hom)
    have hη : g =
        unitTensor V (eId V a) (ForgetEnrichment.homTo V (Functor.OplaxMonoidal.η F)) ≫
          eHomCast V rfl (tensor_vUnit V a) := by
      have hcast : ForgetEnrichment.homTo V
            (eqToHom (IsStrictMonoidal.tensorObj_tensorUnit (ForgetEnrichment.of V a))) =
          eId V (vTensor V a (vUnit V C)) ≫ eHomCast V rfl (tensor_vUnit V a) := by
        have hEq : ∀ {X Y : ForgetEnrichment V C} (h : X = Y),
            ForgetEnrichment.homTo V (eqToHom h) =
              eId V (ForgetEnrichment.to V X) ≫
                eHomCast V rfl (congrArg (ForgetEnrichment.to V) h) := by
          intro X Y h; subst h; simp
        exact hEq (IsStrictMonoidal.tensorObj_tensorUnit (ForgetEnrichment.of V a))
      have hu_right : ∀ {x y y' : C} (hy : y = y') (f : 𝟙_ V ⟶ (x ⟶[V] y)),
          unitComp V f (eId V y ≫ eHomCast V rfl hy) = f ≫ eHomCast V rfl hy := by
        intro x y y' hy f; subst hy; simp
      change ForgetEnrichment.homTo V
          ((ForgetEnrichment.of V a ◁ Functor.OplaxMonoidal.η F) ≫
            (ρ_ (ForgetEnrichment.of V a)).hom) = _
      rw [ForgetEnrichment.homTo_comp, Category.assoc, ← unitComp_def, homTo_whiskerLeft,
        IsStrictMonoidal.rightUnitor_hom_eq (ForgetEnrichment.of V a), hcast]
      dsimp only [forgetEnrichment_to_tensorObj, forgetEnrichment_to_tensorUnit, to_of]
      exact hu_right (tensor_vUnit V a) _
    have hpost_cod : ∀ {x x' y y' : C} (hy : y = y') (f : 𝟙_ V ⟶ (x' ⟶[V] y)),
        postCompHom V x (f ≫ eHomCast V rfl hy) = postCompHom V x f ≫ eHomCast V rfl hy := by
      intro x x' y y' hy f; subst hy; simp
    have hpost_dom : ∀ {x x' a' b' : C} (hx : x = x') (g : 𝟙_ V ⟶ (a' ⟶[V] b')),
        eHomCast V hx rfl ≫ postCompHom V x' g = postCompHom V x g ≫ eHomCast V hx rfl := by
      intro x x' a' b' hx g; subst hx; simp
    have hwl_post :
        ((a ⟶[V] a) ◁ postCompHom V (vUnit V C)
            (ForgetEnrichment.homTo V (Functor.OplaxMonoidal.η F))) ≫
          eTensorHom V a (vUnit V C) a (vUnit V C) =
        eTensorHom V a (vUnit V C) a (ForgetEnrichment.to V (F.obj (𝟙_ V))) ≫
          postCompHom V (vTensor V a (vUnit V C))
            (unitTensor V (eId V a) (ForgetEnrichment.homTo V (Functor.OplaxMonoidal.η F))) := by
      have hid : (ρ_ (a ⟶[V] a)).inv ≫ ((a ⟶[V] a) ◁ eId V a) ≫ eComp V a a a =
          𝟙 (a ⟶[V] a) := e_comp_id V a a
      rw [← id_tensorHom, ← hid, postCompHom_def, postCompHom_def, unitTensor_def]
      rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc]
      dsimp only [forgetEnrichment_to_tensorUnit, to_of]
      rw [e_braided_interchange_symm V a a a (vUnit V C)
          (ForgetEnrichment.to V (F.obj (𝟙_ V))) (vUnit V C)]
      have hδ : ((ρ_ (a ⟶[V] a)).inv ⊗ₘ (ρ_ (vUnit V C ⟶[V]
            ForgetEnrichment.to V (F.obj (𝟙_ V)))).inv) ≫
          (((a ⟶[V] a) ◁ eId V a) ⊗ₘ ((vUnit V C ⟶[V]
            ForgetEnrichment.to V (F.obj (𝟙_ V))) ◁
            ForgetEnrichment.homTo V (Functor.OplaxMonoidal.η F))) ≫
          tensorδ (a ⟶[V] a) (vUnit V C ⟶[V] ForgetEnrichment.to V (F.obj (𝟙_ V)))
            (a ⟶[V] a) (ForgetEnrichment.to V (F.obj (𝟙_ V)) ⟶[V] vUnit V C) =
          (ρ_ ((a ⟶[V] a) ⊗ (vUnit V C ⟶[V] ForgetEnrichment.to V (F.obj (𝟙_ V))))).inv ≫
            (((a ⟶[V] a) ⊗ (vUnit V C ⟶[V] ForgetEnrichment.to V (F.obj (𝟙_ V)))) ◁
              ((λ_ (𝟙_ V)).inv ≫
                (eId V a ⊗ₘ ForgetEnrichment.homTo V (Functor.OplaxMonoidal.η F)))) := by
        have ht : (((a ⟶[V] a) ◁ eId V a) ⊗ₘ ((vUnit V C ⟶[V]
              ForgetEnrichment.to V (F.obj (𝟙_ V))) ◁
              ForgetEnrichment.homTo V (Functor.OplaxMonoidal.η F))) ≫
            tensorδ (a ⟶[V] a) (vUnit V C ⟶[V] ForgetEnrichment.to V (F.obj (𝟙_ V)))
              (a ⟶[V] a) (ForgetEnrichment.to V (F.obj (𝟙_ V)) ⟶[V] vUnit V C) =
            tensorδ (a ⟶[V] a) (vUnit V C ⟶[V] ForgetEnrichment.to V (F.obj (𝟙_ V)))
              (𝟙_ V) (𝟙_ V) ≫
            (((a ⟶[V] a) ⊗ (vUnit V C ⟶[V] ForgetEnrichment.to V (F.obj (𝟙_ V)))) ◁
              (eId V a ⊗ₘ ForgetEnrichment.homTo V (Functor.OplaxMonoidal.η F))) := by
          have hm := congrArg (tensorδ _ _ (𝟙_ V) (𝟙_ V) ≫ · ≫ tensorδ _ _ _ _)
            (tensorμ_natural (𝟙 (a ⟶[V] a))
              (𝟙 (vUnit V C ⟶[V] ForgetEnrichment.to V (F.obj (𝟙_ V))))
              (eId V a) (ForgetEnrichment.homTo V (Functor.OplaxMonoidal.η F)))
          simp only [Category.assoc, tensorδ_tensorμ_assoc, tensorμ_tensorδ, Category.comp_id,
            id_tensorHom_id] at hm
          simpa only [MonoidalCategory.id_tensorHom, forgetEnrichment_to_tensorUnit] using hm.symm
        rw [ht, ← Category.assoc, MonoidalCategory.whiskerLeft_comp]
        simp only [← Category.assoc]
        congr 1
        dsimp [tensorδ]
        simp only [braiding_inv_tensorUnit_right]
        monoidal
      slice_lhs 1 3 => rw [hδ]
      rw [rightUnitor_inv_naturality_assoc, tensorHom_def (eTensorHom V a (vUnit V C) a _)]
      simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc]
    symm
    refine (homAdjunction_homEquiv adj a _).trans ?_
    change (λ_ (𝟙_ V)).inv ≫ (eId V a ⊗ₘ u) ≫
        eTensorHom V a (vUnit V C) a (ForgetEnrichment.to V (F.obj (𝟙_ V))) ≫
        eHomCast V (tensor_vUnit V a) rfl ≫ postCompHom V a g = eId V a
    rw [hη, hpost_cod]
    slice_lhs 4 5 => rw [hpost_dom]
    simp only [Category.assoc]
    slice_lhs 3 4 => rw [← hwl_post]
    simp only [Category.assoc]
    slice_lhs 2 3 =>
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, hu]
    simp only [Category.assoc]
    slice_lhs 1 3 => rw [← unitTensor_def]
    rw [unitTensor_eId, Category.assoc, eHomCast_trans, eId_comp_eHomCast]
  have h2' := congrArg ((homAdjunction adj a).homEquiv (𝟙_ V) (ForgetEnrichment.of V a)).symm h2
  rw [homAdjunction_homEquiv_symm_eq, Equiv.symm_apply_apply] at h2'
  exact h2'

/-- `toQuotMap` preserves enriched composition (Equation (2.1),
`enriched.tex:3838-3905`). -/
theorem toQuotMap_comp (adj : F ⊣ traceFunctor V C) [F.OplaxMonoidal] [adj.IsMonoidal]
    (a b c : C) :
    eComp V a b c ≫ toQuotMap adj a c =
      (toQuotMap adj a b ⊗ₘ toQuotMap adj b c) ≫
        eComp V (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V a))
          (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V b))
          (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V c)) := by
  let adj' := liftedTraceAdjunction adj
  apply quotHom_ext_of_mate adj' (QuotCat.of (ForgetEnrichment.of V a))
    (QuotCat.of (ForgetEnrichment.of V c))
  have hlhs : ((QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to ◁
        (forgetF (oplaxCenterLift adj)).map (eComp V a b c ≫ toQuotMap adj a c)) ≫
      quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V a))
        (QuotCat.of (ForgetEnrichment.of V c)) =
      (ForgetEnrichment.of V a ◁ Functor.OplaxMonoidal.δ F (a ⟶[V] b) (b ⟶[V] c)) ≫
        (α_ (ForgetEnrichment.of V a) (F.obj (a ⟶[V] b)) (F.obj (b ⟶[V] c))).inv ≫
        (evalMor adj a b ▷ F.obj (b ⟶[V] c)) ≫ evalMor adj b c := by
    have hmc : (forgetF (oplaxCenterLift adj)).map (eComp V a b c ≫ toQuotMap adj a c) =
        F.map (eComp V a b c) ≫ F.map (toQuotMap adj a c) :=
      CategoryTheory.Functor.map_comp (forgetF (oplaxCenterLift adj)) _ _
    have hwl : ((QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to ◁
          (F.map (eComp V a b c) ≫ F.map (toQuotMap adj a c))) ≫
        quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V a))
          (QuotCat.of (ForgetEnrichment.of V c)) =
        (ForgetEnrichment.of V a ◁ F.map (eComp V a b c)) ≫
          ((ForgetEnrichment.of V a ◁ F.map (toQuotMap adj a c)) ≫
            quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V a))
              (QuotCat.of (ForgetEnrichment.of V c))) :=
      MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _
    refine (congrArg (fun x ↦ ((QuotCat.of (adj := adj')
      (ForgetEnrichment.of V a)).to ◁ x) ≫ _) hmc).trans (hwl.trans ?_)
    rw [← evalMor_eq_whiskerLeft_toQuotMap, ← homAdjunction_homEquiv_symm_eq,
      homAdjunction_homEquiv_symm_eComp]
  have hrhs : ((QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to ◁
        (forgetF (oplaxCenterLift adj)).map
          ((toQuotMap adj a b ⊗ₘ toQuotMap adj b c) ≫
            eComp V (QuotCat.of (adj := adj') (ForgetEnrichment.of V a))
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V b))
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V c)))) ≫
      quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V a))
        (QuotCat.of (ForgetEnrichment.of V c)) =
      (ForgetEnrichment.of V a ◁ Functor.OplaxMonoidal.δ F (a ⟶[V] b) (b ⟶[V] c)) ≫
        (α_ (ForgetEnrichment.of V a) (F.obj (a ⟶[V] b)) (F.obj (b ⟶[V] c))).inv ≫
        (evalMor adj a b ▷ F.obj (b ⟶[V] c)) ≫ evalMor adj b c := by
    have h1 : (forgetF (oplaxCenterLift adj)).map
          ((toQuotMap adj a b ⊗ₘ toQuotMap adj b c) ≫
            eComp V (QuotCat.of (adj := adj') (ForgetEnrichment.of V a))
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V b))
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V c))) =
        (forgetF (oplaxCenterLift adj)).map (toQuotMap adj a b ⊗ₘ toQuotMap adj b c) ≫
          (forgetF (oplaxCenterLift adj)).map
            (quotComp adj' (QuotCat.of (ForgetEnrichment.of V a))
              (QuotCat.of (ForgetEnrichment.of V b))
              (QuotCat.of (ForgetEnrichment.of V c))) :=
      CategoryTheory.Functor.map_comp (forgetF (oplaxCenterLift adj)) _ _
    have hq : ((QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to ◁
          (forgetF (oplaxCenterLift adj)).map
            ((toQuotMap adj a b ⊗ₘ toQuotMap adj b c) ≫
              eComp V (QuotCat.of (adj := adj') (ForgetEnrichment.of V a))
                (QuotCat.of (adj := adj') (ForgetEnrichment.of V b))
                (QuotCat.of (adj := adj') (ForgetEnrichment.of V c)))) ≫
          quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V a))
            (QuotCat.of (ForgetEnrichment.of V c)) =
        ((QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to ◁
          (forgetF (oplaxCenterLift adj)).map (toQuotMap adj a b ⊗ₘ toQuotMap adj b c)) ≫
          (((QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to ◁
            (forgetF (oplaxCenterLift adj)).map
              (quotComp adj' (QuotCat.of (ForgetEnrichment.of V a))
                (QuotCat.of (ForgetEnrichment.of V b))
                (QuotCat.of (ForgetEnrichment.of V c)))) ≫
            quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V a))
              (QuotCat.of (ForgetEnrichment.of V c))) := by
      rw [h1, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hδ1 : Functor.OplaxMonoidal.δ (forgetF (oplaxCenterLift adj))
          (a ⟶[V] b) (b ⟶[V] c) =
        Functor.OplaxMonoidal.δ F (a ⟶[V] b) (b ⟶[V] c) :=
      oplaxCenterLift_forget_δ adj (a ⟶[V] b) (b ⟶[V] c)
    have hnat : ((forgetF (oplaxCenterLift adj)).map (toQuotMap adj a b ⊗ₘ toQuotMap adj b c) ≫
          Functor.OplaxMonoidal.δ (forgetF (oplaxCenterLift adj))
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
              QuotCat.of (adj := adj') (ForgetEnrichment.of V b))
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V b) ⟶[V]
              QuotCat.of (adj := adj') (ForgetEnrichment.of V c))) =
        Functor.OplaxMonoidal.δ (forgetF (oplaxCenterLift adj)) (a ⟶[V] b) (b ⟶[V] c) ≫
          ((forgetF (oplaxCenterLift adj)).map (toQuotMap adj a b) ⊗ₘ
            (forgetF (oplaxCenterLift adj)).map (toQuotMap adj b c)) :=
      (Functor.OplaxMonoidal.δ_natural (forgetF (oplaxCenterLift adj))
        (toQuotMap adj a b) (toQuotMap adj b c)).symm
    have hmid : ((forgetF (oplaxCenterLift adj)).map (toQuotMap adj a b ⊗ₘ toQuotMap adj b c) ≫
          Functor.OplaxMonoidal.δ (forgetF (oplaxCenterLift adj))
            ((quotRightHom (traceFunctor V C)
              (QuotCat.of (ForgetEnrichment.of V a))).obj
              (QuotCat.of (ForgetEnrichment.of V b)).to)
            ((quotRightHom (traceFunctor V C)
              (QuotCat.of (ForgetEnrichment.of V b))).obj
              (QuotCat.of (ForgetEnrichment.of V c)).to)) =
        Functor.OplaxMonoidal.δ F (a ⟶[V] b) (b ⟶[V] c) ≫
          ((forgetF (oplaxCenterLift adj)).map (toQuotMap adj a b) ⊗ₘ
            (forgetF (oplaxCenterLift adj)).map (toQuotMap adj b c)) :=
      hnat.trans (congrArg (· ≫ _) hδ1)
    have hq2 : ((QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to ◁
          (forgetF (oplaxCenterLift adj)).map (toQuotMap adj a b ⊗ₘ toQuotMap adj b c)) ≫
        (((QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to ◁
          (forgetF (oplaxCenterLift adj)).map
            (quotComp adj' (QuotCat.of (ForgetEnrichment.of V a))
              (QuotCat.of (ForgetEnrichment.of V b))
              (QuotCat.of (ForgetEnrichment.of V c)))) ≫
          quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V a))
            (QuotCat.of (ForgetEnrichment.of V c))) =
      ((ForgetEnrichment.of V a ◁ Functor.OplaxMonoidal.δ F (a ⟶[V] b) (b ⟶[V] c)) ≫
        (ForgetEnrichment.of V a ◁
          ((forgetF (oplaxCenterLift adj)).map (toQuotMap adj a b) ⊗ₘ
            (forgetF (oplaxCenterLift adj)).map (toQuotMap adj b c)))) ≫
        (α_ (ForgetEnrichment.of V a)
          ((forgetF (oplaxCenterLift adj)).obj
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
              QuotCat.of (adj := adj') (ForgetEnrichment.of V b)))
          ((forgetF (oplaxCenterLift adj)).obj
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V b) ⟶[V]
              QuotCat.of (adj := adj') (ForgetEnrichment.of V c)))).inv ≫
        ((quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V a))
          (QuotCat.of (ForgetEnrichment.of V b))) ▷
            (forgetF (oplaxCenterLift adj)).obj
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V b) ⟶[V]
                QuotCat.of (adj := adj') (ForgetEnrichment.of V c))) ≫
        quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V b))
          (QuotCat.of (ForgetEnrichment.of V c)) := by
      have hce := congrArg (((QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to ◁
        (forgetF (oplaxCenterLift adj)).map (toQuotMap adj a b ⊗ₘ toQuotMap adj b c)) ≫ ·)
        (quotComp_eval adj' (QuotCat.of (ForgetEnrichment.of V a))
          (QuotCat.of (ForgetEnrichment.of V b)) (QuotCat.of (ForgetEnrichment.of V c)))
      refine hce.trans ?_
      have hw := MonoidalCategory.whiskerLeft_comp (ForgetEnrichment.of V a)
        (Functor.OplaxMonoidal.δ F (a ⟶[V] b) (b ⟶[V] c))
        ((forgetF (oplaxCenterLift adj)).map (toQuotMap adj a b) ⊗ₘ
          (forgetF (oplaxCenterLift adj)).map (toQuotMap adj b c))
      have hwl := (MonoidalCategory.whiskerLeft_comp (ForgetEnrichment.of V a)
        ((forgetF (oplaxCenterLift adj)).map (toQuotMap adj a b ⊗ₘ toQuotMap adj b c))
        (Functor.OplaxMonoidal.δ (forgetF (oplaxCenterLift adj))
          ((quotRightHom (traceFunctor V C)
            (QuotCat.of (ForgetEnrichment.of V a))).obj
            (QuotCat.of (ForgetEnrichment.of V b)).to)
          ((quotRightHom (traceFunctor V C)
            (QuotCat.of (ForgetEnrichment.of V b))).obj
            (QuotCat.of (ForgetEnrichment.of V c)).to))).symm.trans
        ((congrArg (ForgetEnrichment.of V a ◁ ·) hmid).trans hw)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hwl)
    refine hq.trans (hq2.trans ?_)
    simp only [Category.assoc]
    congr 1
    have hten : ((forgetF (oplaxCenterLift adj)).map (toQuotMap adj a b) ⊗ₘ
          (forgetF (oplaxCenterLift adj)).map (toQuotMap adj b c)) =
        ((forgetF (oplaxCenterLift adj)).map (toQuotMap adj a b) ▷
            (forgetF (oplaxCenterLift adj)).obj (b ⟶[V] c)) ≫
          ((forgetF (oplaxCenterLift adj)).obj
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
                QuotCat.of (adj := adj') (ForgetEnrichment.of V b)) ◁
            (forgetF (oplaxCenterLift adj)).map (toQuotMap adj b c)) :=
      tensorHom_def ((forgetF (oplaxCenterLift adj)).map (toQuotMap adj a b))
        ((forgetF (oplaxCenterLift adj)).map (toQuotMap adj b c))
    have h1 := congrArg (ForgetEnrichment.of V a ◁ ·) hten
    have h2 := h1.trans (MonoidalCategory.whiskerLeft_comp (ForgetEnrichment.of V a)
      ((forgetF (oplaxCenterLift adj)).map (toQuotMap adj a b) ▷
        (forgetF (oplaxCenterLift adj)).obj (b ⟶[V] c))
      ((forgetF (oplaxCenterLift adj)).obj
          (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
            QuotCat.of (adj := adj') (ForgetEnrichment.of V b)) ◁
        (forgetF (oplaxCenterLift adj)).map (toQuotMap adj b c)))
    have h3 : (ForgetEnrichment.of V a ◁
          ((forgetF (oplaxCenterLift adj)).map (toQuotMap adj a b) ⊗ₘ
            (forgetF (oplaxCenterLift adj)).map (toQuotMap adj b c))) ≫
        (α_ (ForgetEnrichment.of V a)
          ((forgetF (oplaxCenterLift adj)).obj
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
              QuotCat.of (adj := adj') (ForgetEnrichment.of V b)))
          ((forgetF (oplaxCenterLift adj)).obj
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V b) ⟶[V]
              QuotCat.of (adj := adj') (ForgetEnrichment.of V c)))).inv ≫
        ((quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V a))
          (QuotCat.of (ForgetEnrichment.of V b))) ▷
            (forgetF (oplaxCenterLift adj)).obj
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V b) ⟶[V]
                QuotCat.of (adj := adj') (ForgetEnrichment.of V c))) ≫
        quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V b))
          (QuotCat.of (ForgetEnrichment.of V c)) =
      (α_ (ForgetEnrichment.of V a) (F.obj (a ⟶[V] b)) (F.obj (b ⟶[V] c))).inv ≫
        (evalMor adj a b ▷ F.obj (b ⟶[V] c)) ≫ evalMor adj b c := by
      rw [h2, Category.assoc, associator_inv_naturality_right_assoc,
        associator_inv_naturality_middle_assoc]
      congr 1
      slice_lhs 2 3 => rw [whisker_exchange]
      simp only [Category.assoc]
      have hev1 : (ForgetEnrichment.of V a ◁
            (forgetF (oplaxCenterLift adj)).map (toQuotMap adj a b)) ≫
          quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V a))
            (QuotCat.of (ForgetEnrichment.of V b)) = evalMor adj a b :=
        (evalMor_eq_whiskerLeft_toQuotMap adj a b).symm
      have hev2 : (ForgetEnrichment.of V b ◁
            (forgetF (oplaxCenterLift adj)).map (toQuotMap adj b c)) ≫
          quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V b))
            (QuotCat.of (ForgetEnrichment.of V c)) = evalMor adj b c :=
        (evalMor_eq_whiskerLeft_toQuotMap adj b c).symm
      rw [← comp_whiskerRight_assoc, hev1, hev2]
      rfl
    exact h3
  exact hlhs.trans hrhs.symm

/-- `fromQuotMap` preserves enriched identities. -/
theorem fromQuotMap_id (adj : F ⊣ traceFunctor V C) [F.OplaxMonoidal] [adj.IsMonoidal]
    (x : QuotCat (liftedTraceAdjunction adj)) :
    eId V x ≫ fromQuotMap adj x x = eId V (ForgetEnrichment.to V x.to) := by
  cases x with
  | of x₀ =>
    let a := ForgetEnrichment.to V x₀
    calc
      eId V (QuotCat.of (ForgetEnrichment.of V a)) ≫ fromQuotMap adj _ _ =
          (eId V a ≫ toQuotMap adj a a) ≫ fromQuotMap adj _ _ := by rw [toQuotMap_id]
      _ = eId V a ≫ (toQuotMap adj a a ≫ fromQuotMap adj _ _) := Category.assoc _ _ _
      _ = eId V a := by rw [toQuotMap_comp_fromQuotMap, Category.comp_id]

/-- `fromQuotMap` preserves enriched composition. -/
theorem fromQuotMap_comp (adj : F ⊣ traceFunctor V C) [F.OplaxMonoidal] [adj.IsMonoidal]
    (x y z : QuotCat (liftedTraceAdjunction adj)) :
    eComp V x y z ≫ fromQuotMap adj x z =
      (fromQuotMap adj x y ⊗ₘ fromQuotMap adj y z) ≫
        eComp V (ForgetEnrichment.to V x.to) (ForgetEnrichment.to V y.to)
          (ForgetEnrichment.to V z.to) := by
  cases x with
  | of x₀ =>
    cases y with
    | of y₀ =>
      cases z with
      | of z₀ =>
        obtain ⟨a, rfl⟩ : ∃ a, ForgetEnrichment.of V a = x₀ := ⟨ForgetEnrichment.to V x₀, rfl⟩
        obtain ⟨b, rfl⟩ : ∃ b, ForgetEnrichment.of V b = y₀ := ⟨ForgetEnrichment.to V y₀, rfl⟩
        obtain ⟨c, rfl⟩ : ∃ c, ForgetEnrichment.of V c = z₀ := ⟨ForgetEnrichment.to V z₀, rfl⟩
        have h : ((homFromLeftDualIso V a b).hom ⊗ₘ (homFromLeftDualIso V b c).hom) ≫
              (eComp V a b c ≫ (homFromLeftDualIso V a c).inv) ≫
                (homFromLeftDualIso V a c).hom =
            ((homFromLeftDualIso V a b).hom ⊗ₘ (homFromLeftDualIso V b c).hom) ≫
              (((homFromLeftDualIso V a b).inv ⊗ₘ (homFromLeftDualIso V b c).inv) ≫
                eComp V (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V a))
                  (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V b))
                  (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V c))) ≫
                (homFromLeftDualIso V a c).hom := by
          have h0 := toQuotMap_comp adj a b c
          rw [toQuotMap_eq_homFromLeftDualIso_inv, toQuotMap_eq_homFromLeftDualIso_inv,
            toQuotMap_eq_homFromLeftDualIso_inv] at h0
          exact congrArg (((homFromLeftDualIso V a b).hom ⊗ₘ (homFromLeftDualIso V b c).hom) ≫
            · ≫ (homFromLeftDualIso V a c).hom) h0
        have hinv : ((homFromLeftDualIso V a b).hom ⊗ₘ (homFromLeftDualIso V b c).hom) ≫
              ((homFromLeftDualIso V a b).inv ⊗ₘ (homFromLeftDualIso V b c).inv) =
            𝟙 ((vUnit V C ⟶[V] vTensor V (leftDual V a) b) ⊗
              (vUnit V C ⟶[V] vTensor V (leftDual V b) c)) := by
          refine (tensorHom_comp_tensorHom (C := V)
            (homFromLeftDualIso V a b).hom (homFromLeftDualIso V b c).hom
            (homFromLeftDualIso V a b).inv (homFromLeftDualIso V b c).inv).trans ?_
          rw [Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id]
        have hL : ((homFromLeftDualIso V a b).hom ⊗ₘ (homFromLeftDualIso V b c).hom) ≫
              (eComp V a b c ≫ (homFromLeftDualIso V a c).inv) ≫
                (homFromLeftDualIso V a c).hom =
            ((homFromLeftDualIso V a b).hom ⊗ₘ (homFromLeftDualIso V b c).hom) ≫
              eComp V a b c := by
          congr 1
          exact (Category.assoc _ _ _).trans
            ((congrArg (eComp V a b c ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))
        have hR : ((homFromLeftDualIso V a b).hom ⊗ₘ (homFromLeftDualIso V b c).hom) ≫
              (((homFromLeftDualIso V a b).inv ⊗ₘ (homFromLeftDualIso V b c).inv) ≫
                eComp V (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V a))
                  (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V b))
                  (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V c))) ≫
                (homFromLeftDualIso V a c).hom =
            eComp V (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V a))
              (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V b))
              (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V c)) ≫
              (homFromLeftDualIso V a c).hom := by
          have ha := (Category.assoc
            ((homFromLeftDualIso V a b).hom ⊗ₘ (homFromLeftDualIso V b c).hom)
            ((homFromLeftDualIso V a b).inv ⊗ₘ (homFromLeftDualIso V b c).inv)
            (eComp V (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V a))
              (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V b))
              (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V c)))).symm.trans
            ((congrArg (· ≫ eComp V
              (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V a))
              (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V b))
              (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V c))) hinv).trans
              (Category.id_comp _))
          exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (homFromLeftDualIso V a c).hom) ha)
        have hres : eComp V
              (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V a))
              (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V b))
              (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V c)) ≫
              (homFromLeftDualIso V a c).hom =
            ((homFromLeftDualIso V a b).hom ⊗ₘ (homFromLeftDualIso V b c).hom) ≫
              eComp V a b c :=
          hR.symm.trans (h.symm.trans hL)
        rw [fromQuotMap_eq_homFromLeftDualIso_hom, fromQuotMap_eq_homFromLeftDualIso_hom,
          fromQuotMap_eq_homFromLeftDualIso_hom]
        exact hres

/-- Underlying $\mathcal{V}$-enriched functor $\mathcal{G} : \mathcal{C} \to
\mathcal{C}^{\mathcal{V}} \dslash \mathcal{F}$. -/
noncomputable def toQuotEnrichedFunctor (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] :
    EnrichedFunctor V C (QuotCat (liftedTraceAdjunction adj)) where
  obj c := QuotCat.of (ForgetEnrichment.of V c)
  map a b := toQuotMap adj a b
  map_id a := toQuotMap_id adj a
  map_comp a b c := toQuotMap_comp adj a b c

/-- Underlying $\mathcal{V}$-enriched functor $\mathcal{H} :
\mathcal{C}^{\mathcal{V}} \dslash \mathcal{F} \to \mathcal{C}$. -/
noncomputable def fromQuotEnrichedFunctor (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] :
    EnrichedFunctor V (QuotCat (liftedTraceAdjunction adj)) C where
  obj x := ForgetEnrichment.to V x.to
  map x y := fromQuotMap adj x y
  map_id x := fromQuotMap_id adj x
  map_comp x y z := fromQuotMap_comp adj x y z

theorem toQuotEnrichedFunctor_tensor_nat (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] (a b c d : C) :
    eTensorHom V a b c d ≫
        (toQuotEnrichedFunctor adj).map (vTensor V a b) (vTensor V c d) ≫
        eHomCast V (rfl : (toQuotEnrichedFunctor adj).obj (vTensor V a b) =
          vTensor V ((toQuotEnrichedFunctor adj).obj a) ((toQuotEnrichedFunctor adj).obj b))
          (rfl : (toQuotEnrichedFunctor adj).obj (vTensor V c d) =
            vTensor V ((toQuotEnrichedFunctor adj).obj c) ((toQuotEnrichedFunctor adj).obj d)) =
      ((toQuotEnrichedFunctor adj).map a c ⊗ₘ (toQuotEnrichedFunctor adj).map b d) ≫
        eTensorHom V ((toQuotEnrichedFunctor adj).obj a) ((toQuotEnrichedFunctor adj).obj b)
          ((toQuotEnrichedFunctor adj).obj c) ((toQuotEnrichedFunctor adj).obj d) := by
  let FZ := oplaxCenterLift adj
  let adj' := liftedTraceAdjunction adj
  rw [eHomCast_rfl, Category.comp_id]
  apply quotHom_ext_of_mate adj'
    (QuotCat.of (ForgetEnrichment.of V (vTensor V a b)))
    (QuotCat.of (ForgetEnrichment.of V (vTensor V c d)))
  have hlhs : ((QuotCat.of (adj := adj') (ForgetEnrichment.of V (vTensor V a b))).to ◁
        (forgetF FZ).map (eTensorHom V a b c d ≫
          (toQuotEnrichedFunctor adj).map (vTensor V a b) (vTensor V c d))) ≫
      quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V (vTensor V a b)))
        (QuotCat.of (ForgetEnrichment.of V (vTensor V c d))) =
      ((homAdjunction adj (vTensor V a b)).homEquiv ((a ⟶[V] c) ⊗ (b ⟶[V] d))
        (ForgetEnrichment.of V (vTensor V c d))).symm (eTensorHom V a b c d) := by
    change (ForgetEnrichment.of V (vTensor V a b) ◁
          ((forgetF FZ).map (eTensorHom V a b c d ≫
            toQuotMap adj (vTensor V a b) (vTensor V c d)))) ≫
        quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V (vTensor V a b)))
          (QuotCat.of (ForgetEnrichment.of V (vTensor V c d))) = _
    rw [CategoryTheory.Functor.map_comp (forgetF FZ), MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    change (ForgetEnrichment.of V (vTensor V a b) ◁ F.map (eTensorHom V a b c d)) ≫
        ((ForgetEnrichment.of V (vTensor V a b) ◁
          F.map (toQuotMap adj (vTensor V a b) (vTensor V c d))) ≫
        quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V (vTensor V a b)))
          (QuotCat.of (ForgetEnrichment.of V (vTensor V c d)))) = _
    rw [← evalMor_eq_whiskerLeft_toQuotMap, ← homAdjunction_homEquiv_symm_eq]
  have hrhs : ((QuotCat.of (adj := adj') (ForgetEnrichment.of V (vTensor V a b))).to ◁
        (forgetF FZ).map
          (((toQuotEnrichedFunctor adj).map a c ⊗ₘ (toQuotEnrichedFunctor adj).map b d) ≫
            eTensorHom V ((toQuotEnrichedFunctor adj).obj a) ((toQuotEnrichedFunctor adj).obj b)
              ((toQuotEnrichedFunctor adj).obj c) ((toQuotEnrichedFunctor adj).obj d))) ≫
      quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V (vTensor V a b)))
        (QuotCat.of (ForgetEnrichment.of V (vTensor V c d))) =
      ((homAdjunction adj (vTensor V a b)).homEquiv ((a ⟶[V] c) ⊗ (b ⟶[V] d))
        (ForgetEnrichment.of V (vTensor V c d))).symm (eTensorHom V a b c d) := by
    rw [homAdjunction_homEquiv_symm_eTensorHom]
    have hq : ((QuotCat.of (adj := adj') (ForgetEnrichment.of V (vTensor V a b))).to ◁
          (forgetF FZ).map
            (((toQuotEnrichedFunctor adj).map a c ⊗ₘ (toQuotEnrichedFunctor adj).map b d) ≫
              eTensorHom V ((toQuotEnrichedFunctor adj).obj a) ((toQuotEnrichedFunctor adj).obj b)
                ((toQuotEnrichedFunctor adj).obj c) ((toQuotEnrichedFunctor adj).obj d))) ≫
        quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V (vTensor V a b)))
          (QuotCat.of (ForgetEnrichment.of V (vTensor V c d))) =
      (((QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to ⊗
          (QuotCat.of (adj := adj') (ForgetEnrichment.of V b)).to) ◁
          (forgetF FZ).map (toQuotMap adj a c ⊗ₘ toQuotMap adj b d)) ≫
        ((((QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to ⊗
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V b)).to) ◁
            (forgetF FZ).map (quotTensorHom adj'
              (QuotCat.of (ForgetEnrichment.of V a)) (QuotCat.of (ForgetEnrichment.of V b))
              (QuotCat.of (ForgetEnrichment.of V c)) (QuotCat.of (ForgetEnrichment.of V d)))) ≫
          quotEvalMor adj'
            (QuotCat.of ((QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to ⊗
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V b)).to))
            (QuotCat.of ((QuotCat.of (adj := adj') (ForgetEnrichment.of V c)).to ⊗
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V d)).to))) := by
      have h1 : (forgetF FZ).map
            (((toQuotEnrichedFunctor adj).map a c ⊗ₘ (toQuotEnrichedFunctor adj).map b d) ≫
              eTensorHom V ((toQuotEnrichedFunctor adj).obj a) ((toQuotEnrichedFunctor adj).obj b)
                ((toQuotEnrichedFunctor adj).obj c) ((toQuotEnrichedFunctor adj).obj d)) =
          (forgetF FZ).map (toQuotMap adj a c ⊗ₘ toQuotMap adj b d) ≫
            (forgetF FZ).map (quotTensorHom adj'
              (QuotCat.of (ForgetEnrichment.of V a)) (QuotCat.of (ForgetEnrichment.of V b))
              (QuotCat.of (ForgetEnrichment.of V c)) (QuotCat.of (ForgetEnrichment.of V d))) :=
        CategoryTheory.Functor.map_comp (forgetF FZ) _ _
      exact (congrArg (fun x ↦ ((QuotCat.of (adj := adj')
        (ForgetEnrichment.of V (vTensor V a b))).to ◁ x) ≫ _) h1).trans
          (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _)
    have hδ1 : Functor.OplaxMonoidal.δ (forgetF FZ) (a ⟶[V] c) (b ⟶[V] d) =
        Functor.OplaxMonoidal.δ F (a ⟶[V] c) (b ⟶[V] d) :=
      oplaxCenterLift_forget_δ adj (a ⟶[V] c) (b ⟶[V] d)
    have hnat : ((forgetF FZ).map (toQuotMap adj a c ⊗ₘ toQuotMap adj b d) ≫
          Functor.OplaxMonoidal.δ (forgetF FZ)
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
              QuotCat.of (adj := adj') (ForgetEnrichment.of V c))
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V b) ⟶[V]
              QuotCat.of (adj := adj') (ForgetEnrichment.of V d))) =
        Functor.OplaxMonoidal.δ (forgetF FZ) (a ⟶[V] c) (b ⟶[V] d) ≫
          ((forgetF FZ).map (toQuotMap adj a c) ⊗ₘ (forgetF FZ).map (toQuotMap adj b d)) :=
      (Functor.OplaxMonoidal.δ_natural (forgetF FZ) (toQuotMap adj a c) (toQuotMap adj b d)).symm
    have hmid : ((forgetF FZ).map (toQuotMap adj a c ⊗ₘ toQuotMap adj b d) ≫
          Functor.OplaxMonoidal.δ (forgetF FZ)
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
              QuotCat.of (adj := adj') (ForgetEnrichment.of V c))
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V b) ⟶[V]
              QuotCat.of (adj := adj') (ForgetEnrichment.of V d))) =
        Functor.OplaxMonoidal.δ F (a ⟶[V] c) (b ⟶[V] d) ≫
          ((forgetF FZ).map (toQuotMap adj a c) ⊗ₘ (forgetF FZ).map (toQuotMap adj b d)) :=
      hnat.trans (congrArg (· ≫ _) hδ1)
    have hq2 : (((QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to ⊗
          (QuotCat.of (adj := adj') (ForgetEnrichment.of V b)).to) ◁
          (forgetF FZ).map (toQuotMap adj a c ⊗ₘ toQuotMap adj b d)) ≫
        ((((QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to ⊗
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V b)).to) ◁
            (forgetF FZ).map (quotTensorHom adj'
              (QuotCat.of (ForgetEnrichment.of V a)) (QuotCat.of (ForgetEnrichment.of V b))
              (QuotCat.of (ForgetEnrichment.of V c)) (QuotCat.of (ForgetEnrichment.of V d)))) ≫
          quotEvalMor adj'
            (QuotCat.of ((QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to ⊗
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V b)).to))
            (QuotCat.of ((QuotCat.of (adj := adj') (ForgetEnrichment.of V c)).to ⊗
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V d)).to))) =
      ((ForgetEnrichment.of V (vTensor V a b) ◁
          Functor.OplaxMonoidal.δ F (a ⟶[V] c) (b ⟶[V] d)) ≫
        (ForgetEnrichment.of V (vTensor V a b) ◁
          ((forgetF FZ).map (toQuotMap adj a c) ⊗ₘ (forgetF FZ).map (toQuotMap adj b d)))) ≫
        (α_ (QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to
          (QuotCat.of (adj := adj') (ForgetEnrichment.of V b)).to
          ((forgetF FZ).obj
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
              QuotCat.of (adj := adj') (ForgetEnrichment.of V c)) ⊗
            (forgetF FZ).obj
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V b) ⟶[V]
                QuotCat.of (adj := adj') (ForgetEnrichment.of V d)))).hom ≫
        ((QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to ◁
          (α_ (QuotCat.of (adj := adj') (ForgetEnrichment.of V b)).to
            ((forgetF FZ).obj
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
                QuotCat.of (adj := adj') (ForgetEnrichment.of V c)))
            ((forgetF FZ).obj
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V b) ⟶[V]
                QuotCat.of (adj := adj') (ForgetEnrichment.of V d)))).inv) ≫
        ((QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to ◁
          ((centerHalfBraiding FZ (QuotCat.of (adj := adj') (ForgetEnrichment.of V b)).to
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
              QuotCat.of (adj := adj') (ForgetEnrichment.of V c))).hom ▷
            (forgetF FZ).obj
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V b) ⟶[V]
                QuotCat.of (adj := adj') (ForgetEnrichment.of V d)))) ≫
        ((QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to ◁
          (α_ ((forgetF FZ).obj
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
              QuotCat.of (adj := adj') (ForgetEnrichment.of V c)))
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V b)).to
            ((forgetF FZ).obj
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V b) ⟶[V]
                QuotCat.of (adj := adj') (ForgetEnrichment.of V d)))).hom) ≫
        (α_ (QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to
          ((forgetF FZ).obj
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
              QuotCat.of (adj := adj') (ForgetEnrichment.of V c)))
          ((QuotCat.of (adj := adj') (ForgetEnrichment.of V b)).to ⊗
            (forgetF FZ).obj
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V b) ⟶[V]
                QuotCat.of (adj := adj') (ForgetEnrichment.of V d)))).inv ≫
        (quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V a))
            (QuotCat.of (ForgetEnrichment.of V c)) ⊗ₘ
          quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V b))
            (QuotCat.of (ForgetEnrichment.of V d))) := by
      have hce := congrArg ((((QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to ⊗
        (QuotCat.of (adj := adj') (ForgetEnrichment.of V b)).to) ◁
        (forgetF FZ).map (toQuotMap adj a c ⊗ₘ toQuotMap adj b d)) ≫ ·)
        (quotTensorHom_eval adj'
          (QuotCat.of (ForgetEnrichment.of V a)) (QuotCat.of (ForgetEnrichment.of V b))
          (QuotCat.of (ForgetEnrichment.of V c)) (QuotCat.of (ForgetEnrichment.of V d)))
      refine hce.trans ?_
      have hw := MonoidalCategory.whiskerLeft_comp (ForgetEnrichment.of V (vTensor V a b))
        (Functor.OplaxMonoidal.δ F (a ⟶[V] c) (b ⟶[V] d))
        ((forgetF FZ).map (toQuotMap adj a c) ⊗ₘ (forgetF FZ).map (toQuotMap adj b d))
      have hwl := (MonoidalCategory.whiskerLeft_comp (ForgetEnrichment.of V (vTensor V a b))
        ((forgetF FZ).map (toQuotMap adj a c ⊗ₘ toQuotMap adj b d))
        (Functor.OplaxMonoidal.δ (forgetF FZ)
          (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
            QuotCat.of (adj := adj') (ForgetEnrichment.of V c))
          (QuotCat.of (adj := adj') (ForgetEnrichment.of V b) ⟶[V]
            QuotCat.of (adj := adj') (ForgetEnrichment.of V d)))).symm.trans
        ((congrArg (ForgetEnrichment.of V (vTensor V a b) ◁ ·) hmid).trans hw)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hwl)
    refine hq.trans (hq2.trans ?_)
    simp only [Category.assoc]
    congr 1
    have hhb : (centerHalfBraiding FZ (ForgetEnrichment.of V b) (a ⟶[V] c)).hom =
        halfBraidingHom adj b (a ⟶[V] c) := by
      rw [centerHalfBraiding_hom]
      change ((halfBraiding adj (a ⟶[V] c)).β (ForgetEnrichment.of V b)).inv = _
      rw [halfBraiding_β]
      exact halfBraidingIso_hom adj b (a ⟶[V] c)
    have hten : ((forgetF FZ).map (toQuotMap adj a c) ⊗ₘ (forgetF FZ).map (toQuotMap adj b d)) =
        ((forgetF FZ).map (toQuotMap adj a c) ▷ (forgetF FZ).obj (b ⟶[V] d)) ≫
          ((forgetF FZ).obj (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
            QuotCat.of (adj := adj') (ForgetEnrichment.of V c)) ◁
            (forgetF FZ).map (toQuotMap adj b d)) :=
      tensorHom_def ((forgetF FZ).map (toQuotMap adj a c)) ((forgetF FZ).map (toQuotMap adj b d))
    have h1 := congrArg ((ForgetEnrichment.of V a ⊗ ForgetEnrichment.of V b) ◁ ·) hten
    have h2 := h1.trans (MonoidalCategory.whiskerLeft_comp
      (ForgetEnrichment.of V a ⊗ ForgetEnrichment.of V b)
      ((forgetF FZ).map (toQuotMap adj a c) ▷ (forgetF FZ).obj (b ⟶[V] d))
      ((forgetF FZ).obj (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
        QuotCat.of (adj := adj') (ForgetEnrichment.of V c)) ◁
        (forgetF FZ).map (toQuotMap adj b d)))
    have h3 : (ForgetEnrichment.of V (vTensor V a b) ◁
          ((forgetF FZ).map (toQuotMap adj a c) ⊗ₘ (forgetF FZ).map (toQuotMap adj b d))) ≫
        (α_ (QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to
          (QuotCat.of (adj := adj') (ForgetEnrichment.of V b)).to
          ((forgetF FZ).obj
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
              QuotCat.of (adj := adj') (ForgetEnrichment.of V c)) ⊗
            (forgetF FZ).obj
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V b) ⟶[V]
                QuotCat.of (adj := adj') (ForgetEnrichment.of V d)))).hom ≫
        ((QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to ◁
          (α_ (QuotCat.of (adj := adj') (ForgetEnrichment.of V b)).to
            ((forgetF FZ).obj
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
                QuotCat.of (adj := adj') (ForgetEnrichment.of V c)))
            ((forgetF FZ).obj
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V b) ⟶[V]
                QuotCat.of (adj := adj') (ForgetEnrichment.of V d)))).inv) ≫
        ((QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to ◁
          ((centerHalfBraiding FZ (QuotCat.of (adj := adj') (ForgetEnrichment.of V b)).to
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
              QuotCat.of (adj := adj') (ForgetEnrichment.of V c))).hom ▷
            (forgetF FZ).obj
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V b) ⟶[V]
                QuotCat.of (adj := adj') (ForgetEnrichment.of V d)))) ≫
        ((QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to ◁
          (α_ ((forgetF FZ).obj
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
              QuotCat.of (adj := adj') (ForgetEnrichment.of V c)))
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V b)).to
            ((forgetF FZ).obj
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V b) ⟶[V]
                QuotCat.of (adj := adj') (ForgetEnrichment.of V d)))).hom) ≫
        (α_ (QuotCat.of (adj := adj') (ForgetEnrichment.of V a)).to
          ((forgetF FZ).obj
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
              QuotCat.of (adj := adj') (ForgetEnrichment.of V c)))
          ((QuotCat.of (adj := adj') (ForgetEnrichment.of V b)).to ⊗
            (forgetF FZ).obj
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V b) ⟶[V]
                QuotCat.of (adj := adj') (ForgetEnrichment.of V d)))).inv ≫
        (quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V a))
            (QuotCat.of (ForgetEnrichment.of V c)) ⊗ₘ
          quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V b))
            (QuotCat.of (ForgetEnrichment.of V d))) =
      (α_ (ForgetEnrichment.of V a) (ForgetEnrichment.of V b)
          (F.obj (a ⟶[V] c) ⊗ F.obj (b ⟶[V] d))).hom ≫
        (ForgetEnrichment.of V a ◁
          (α_ (ForgetEnrichment.of V b) (F.obj (a ⟶[V] c)) (F.obj (b ⟶[V] d))).inv) ≫
        (ForgetEnrichment.of V a ◁
          (halfBraidingHom adj b (a ⟶[V] c) ▷ F.obj (b ⟶[V] d))) ≫
        (ForgetEnrichment.of V a ◁
          (α_ (F.obj (a ⟶[V] c)) (ForgetEnrichment.of V b) (F.obj (b ⟶[V] d))).hom) ≫
        (α_ (ForgetEnrichment.of V a) (F.obj (a ⟶[V] c))
          (ForgetEnrichment.of V b ⊗ F.obj (b ⟶[V] d))).inv ≫
        (evalMor adj a c ⊗ₘ evalMor adj b d) := by
      let hb : ForgetEnrichment.of V b ⊗ (forgetF FZ).obj (a ⟶[V] c) ⟶
          (forgetF FZ).obj (a ⟶[V] c) ⊗ ForgetEnrichment.of V b :=
        halfBraidingHom adj b (a ⟶[V] c)
      let ev1 : ForgetEnrichment.of V a ⊗ (forgetF FZ).obj (a ⟶[V] c) ⟶
          ForgetEnrichment.of V c := evalMor adj a c
      let ev2 : ForgetEnrichment.of V b ⊗ (forgetF FZ).obj (b ⟶[V] d) ⟶
          ForgetEnrichment.of V d := evalMor adj b d
      change ((ForgetEnrichment.of V a ⊗ ForgetEnrichment.of V b) ◁
          ((forgetF FZ).map (toQuotMap adj a c) ⊗ₘ (forgetF FZ).map (toQuotMap adj b d))) ≫
        (α_ (ForgetEnrichment.of V a) (ForgetEnrichment.of V b)
          ((forgetF FZ).obj
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
              QuotCat.of (adj := adj') (ForgetEnrichment.of V c)) ⊗
            (forgetF FZ).obj
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V b) ⟶[V]
                QuotCat.of (adj := adj') (ForgetEnrichment.of V d)))).hom ≫
        (ForgetEnrichment.of V a ◁
          (α_ (ForgetEnrichment.of V b)
            ((forgetF FZ).obj
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
                QuotCat.of (adj := adj') (ForgetEnrichment.of V c)))
            ((forgetF FZ).obj
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V b) ⟶[V]
                QuotCat.of (adj := adj') (ForgetEnrichment.of V d)))).inv) ≫
        (ForgetEnrichment.of V a ◁
          ((centerHalfBraiding FZ (ForgetEnrichment.of V b)
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
              QuotCat.of (adj := adj') (ForgetEnrichment.of V c))).hom ▷
            (forgetF FZ).obj
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V b) ⟶[V]
                QuotCat.of (adj := adj') (ForgetEnrichment.of V d)))) ≫
        (ForgetEnrichment.of V a ◁
          (α_ ((forgetF FZ).obj
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
              QuotCat.of (adj := adj') (ForgetEnrichment.of V c)))
            (ForgetEnrichment.of V b)
            ((forgetF FZ).obj
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V b) ⟶[V]
                QuotCat.of (adj := adj') (ForgetEnrichment.of V d)))).hom) ≫
        (α_ (ForgetEnrichment.of V a)
          ((forgetF FZ).obj
            (QuotCat.of (adj := adj') (ForgetEnrichment.of V a) ⟶[V]
              QuotCat.of (adj := adj') (ForgetEnrichment.of V c)))
          (ForgetEnrichment.of V b ⊗
            (forgetF FZ).obj
              (QuotCat.of (adj := adj') (ForgetEnrichment.of V b) ⟶[V]
                QuotCat.of (adj := adj') (ForgetEnrichment.of V d)))).inv ≫
        (quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V a))
            (QuotCat.of (ForgetEnrichment.of V c)) ⊗ₘ
          quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V b))
            (QuotCat.of (ForgetEnrichment.of V d))) =
      (α_ (ForgetEnrichment.of V a) (ForgetEnrichment.of V b)
          ((forgetF FZ).obj (a ⟶[V] c) ⊗ (forgetF FZ).obj (b ⟶[V] d))).hom ≫
        (ForgetEnrichment.of V a ◁
          (α_ (ForgetEnrichment.of V b) ((forgetF FZ).obj (a ⟶[V] c))
            ((forgetF FZ).obj (b ⟶[V] d))).inv) ≫
        (ForgetEnrichment.of V a ◁ (hb ▷ (forgetF FZ).obj (b ⟶[V] d))) ≫
        (ForgetEnrichment.of V a ◁
          (α_ ((forgetF FZ).obj (a ⟶[V] c)) (ForgetEnrichment.of V b)
            ((forgetF FZ).obj (b ⟶[V] d))).hom) ≫
        (α_ (ForgetEnrichment.of V a) ((forgetF FZ).obj (a ⟶[V] c))
          (ForgetEnrichment.of V b ⊗ (forgetF FZ).obj (b ⟶[V] d))).inv ≫
        (ev1 ⊗ₘ ev2)
      rw [h2, Category.assoc]
      slice_lhs 2 7 =>
        rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          associator_inv_naturality_right]
        simp only [Category.assoc]
        rw [whisker_exchange_assoc, associator_naturality_right]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [associator_inv_naturality_right]
      simp only [Category.assoc]
      have hhb' : (centerHalfBraiding FZ (ForgetEnrichment.of V b) (a ⟶[V] c)).hom = hb := hhb
      slice_lhs 1 6 =>
        rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          associator_inv_naturality_middle]
        simp only [Category.assoc]
        rw [← comp_whiskerRight_assoc, centerHalfBraiding_natural_V, hhb',
          comp_whiskerRight_assoc, associator_naturality_left]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [associator_inv_naturality_middle]
      simp only [Category.assoc]
      congr 5
      rw [← tensorHom_def_assoc, tensorHom_comp_tensorHom]
      have hev1 : (ForgetEnrichment.of V a ◁ (forgetF FZ).map (toQuotMap adj a c)) ≫
          quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V a))
            (QuotCat.of (ForgetEnrichment.of V c)) = ev1 :=
        (evalMor_eq_whiskerLeft_toQuotMap adj a c).symm
      have hev2 : (ForgetEnrichment.of V b ◁ (forgetF FZ).map (toQuotMap adj b d)) ≫
          quotEvalMor adj' (QuotCat.of (ForgetEnrichment.of V b))
            (QuotCat.of (ForgetEnrichment.of V d)) = ev2 :=
        (evalMor_eq_whiskerLeft_toQuotMap adj b d).symm
      exact congrArg₂ (· ⊗ₘ ·) hev1 hev2
    exact h3
  exact hlhs.trans hrhs.symm

/-- Strict $\mathcal{V}$-monoidal functor $\mathcal{G} : \mathcal{C} \to
\mathcal{C}^{\mathcal{V}} \dslash \mathcal{F}$ (`enriched.tex:3710-3714`). -/
noncomputable def toQuotFunctor (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] :
    VMonoidalFunctor V C (QuotCat (liftedTraceAdjunction adj)) :=
  VMonoidalFunctor.mkStrict (toQuotEnrichedFunctor adj) rfl (fun _ _ ↦ rfl)
    (toQuotEnrichedFunctor_tensor_nat adj)

/-- `toQuotFunctor adj` is a strict $\mathcal{V}$-monoidal functor. -/
theorem toQuotFunctor_isStrict (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] :
    (toQuotFunctor adj).IsStrict :=
  VMonoidalFunctor.mkStrict_isStrict _ _ _ _

theorem fromQuotEnrichedFunctor_tensor_nat (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] (x y z w : QuotCat (liftedTraceAdjunction adj)) :
    eTensorHom V x y z w ≫
        (fromQuotEnrichedFunctor adj).map (vTensor V x y) (vTensor V z w) ≫
        eHomCast V (rfl : (fromQuotEnrichedFunctor adj).obj (vTensor V x y) =
          vTensor V ((fromQuotEnrichedFunctor adj).obj x) ((fromQuotEnrichedFunctor adj).obj y))
          (rfl : (fromQuotEnrichedFunctor adj).obj (vTensor V z w) =
            vTensor V ((fromQuotEnrichedFunctor adj).obj z)
              ((fromQuotEnrichedFunctor adj).obj w)) =
      ((fromQuotEnrichedFunctor adj).map x z ⊗ₘ (fromQuotEnrichedFunctor adj).map y w) ≫
        eTensorHom V ((fromQuotEnrichedFunctor adj).obj x) ((fromQuotEnrichedFunctor adj).obj y)
          ((fromQuotEnrichedFunctor adj).obj z) ((fromQuotEnrichedFunctor adj).obj w) := by
  cases x with
  | of x₀ =>
    cases y with
    | of y₀ =>
      cases z with
      | of z₀ =>
        cases w with
        | of w₀ =>
          obtain ⟨a, rfl⟩ : ∃ a, ForgetEnrichment.of V a = x₀ := ⟨ForgetEnrichment.to V x₀, rfl⟩
          obtain ⟨b, rfl⟩ : ∃ b, ForgetEnrichment.of V b = y₀ := ⟨ForgetEnrichment.to V y₀, rfl⟩
          obtain ⟨c, rfl⟩ : ∃ c, ForgetEnrichment.of V c = z₀ := ⟨ForgetEnrichment.to V z₀, rfl⟩
          obtain ⟨d, rfl⟩ : ∃ d, ForgetEnrichment.of V d = w₀ := ⟨ForgetEnrichment.to V w₀, rfl⟩
          rw [eHomCast_rfl, Category.comp_id]
          have h : ((homFromLeftDualIso V a c).hom ⊗ₘ (homFromLeftDualIso V b d).hom) ≫
                (eTensorHom V a b c d ≫
                  (homFromLeftDualIso V (vTensor V a b) (vTensor V c d)).inv) ≫
                  (homFromLeftDualIso V (vTensor V a b) (vTensor V c d)).hom =
              ((homFromLeftDualIso V a c).hom ⊗ₘ (homFromLeftDualIso V b d).hom) ≫
                (((homFromLeftDualIso V a c).inv ⊗ₘ (homFromLeftDualIso V b d).inv) ≫
                  eTensorHom V
                    (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V a))
                    (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V b))
                    (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V c))
                    (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V d))) ≫
                  (homFromLeftDualIso V (vTensor V a b) (vTensor V c d)).hom := by
            have h0 := toQuotEnrichedFunctor_tensor_nat adj a b c d
            rw [eHomCast_rfl, Category.comp_id] at h0
            dsimp only [toQuotEnrichedFunctor] at h0
            rw [toQuotMap_eq_homFromLeftDualIso_inv, toQuotMap_eq_homFromLeftDualIso_inv,
              toQuotMap_eq_homFromLeftDualIso_inv] at h0
            exact congrArg (((homFromLeftDualIso V a c).hom ⊗ₘ (homFromLeftDualIso V b d).hom) ≫
              · ≫ (homFromLeftDualIso V (vTensor V a b) (vTensor V c d)).hom) h0
          have hinv : ((homFromLeftDualIso V a c).hom ⊗ₘ (homFromLeftDualIso V b d).hom) ≫
                ((homFromLeftDualIso V a c).inv ⊗ₘ (homFromLeftDualIso V b d).inv) =
              𝟙 ((vUnit V C ⟶[V] vTensor V (leftDual V a) c) ⊗
                (vUnit V C ⟶[V] vTensor V (leftDual V b) d)) := by
            refine (tensorHom_comp_tensorHom (C := V)
              (homFromLeftDualIso V a c).hom (homFromLeftDualIso V b d).hom
              (homFromLeftDualIso V a c).inv (homFromLeftDualIso V b d).inv).trans ?_
            rw [Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id]
          have hL : ((homFromLeftDualIso V a c).hom ⊗ₘ (homFromLeftDualIso V b d).hom) ≫
                (eTensorHom V a b c d ≫
                  (homFromLeftDualIso V (vTensor V a b) (vTensor V c d)).inv) ≫
                  (homFromLeftDualIso V (vTensor V a b) (vTensor V c d)).hom =
              ((homFromLeftDualIso V a c).hom ⊗ₘ (homFromLeftDualIso V b d).hom) ≫
                eTensorHom V a b c d := by
            congr 1
            exact (Category.assoc _ _ _).trans
              ((congrArg (eTensorHom V a b c d ≫ ·) (Iso.inv_hom_id _)).trans
                (Category.comp_id _))
          have hR : ((homFromLeftDualIso V a c).hom ⊗ₘ (homFromLeftDualIso V b d).hom) ≫
                (((homFromLeftDualIso V a c).inv ⊗ₘ (homFromLeftDualIso V b d).inv) ≫
                  eTensorHom V
                    (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V a))
                    (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V b))
                    (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V c))
                    (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V d))) ≫
                  (homFromLeftDualIso V (vTensor V a b) (vTensor V c d)).hom =
              eTensorHom V
                (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V a))
                (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V b))
                (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V c))
                (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V d)) ≫
                (homFromLeftDualIso V (vTensor V a b) (vTensor V c d)).hom := by
            have ha := (Category.assoc
              ((homFromLeftDualIso V a c).hom ⊗ₘ (homFromLeftDualIso V b d).hom)
              ((homFromLeftDualIso V a c).inv ⊗ₘ (homFromLeftDualIso V b d).inv)
              (eTensorHom V
                (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V a))
                (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V b))
                (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V c))
                (QuotCat.of (adj :=
                  liftedTraceAdjunction adj) (ForgetEnrichment.of V d)))).symm.trans
              ((congrArg (· ≫ eTensorHom V
                (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V a))
                (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V b))
                (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V c))
                (QuotCat.of (adj := liftedTraceAdjunction adj)
                  (ForgetEnrichment.of V d))) hinv).trans
                (Category.id_comp _))
            exact (Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ (homFromLeftDualIso V (vTensor V a b) (vTensor V c d)).hom) ha)
          have hres : eTensorHom V
                (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V a))
                (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V b))
                (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V c))
                (QuotCat.of (adj := liftedTraceAdjunction adj) (ForgetEnrichment.of V d)) ≫
                (homFromLeftDualIso V (vTensor V a b) (vTensor V c d)).hom =
              ((homFromLeftDualIso V a c).hom ⊗ₘ (homFromLeftDualIso V b d).hom) ≫
                eTensorHom V a b c d :=
            hR.symm.trans (h.symm.trans hL)
          dsimp only [fromQuotEnrichedFunctor]
          rw [fromQuotMap_eq_homFromLeftDualIso_hom, fromQuotMap_eq_homFromLeftDualIso_hom,
            fromQuotMap_eq_homFromLeftDualIso_hom]
          exact hres

/-- Strict $\mathcal{V}$-monoidal functor $\mathcal{H} :
\mathcal{C}^{\mathcal{V}} \dslash \mathcal{F} \to \mathcal{C}$ (`enriched.tex:3716-3720`). -/
noncomputable def fromQuotFunctor (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] :
    VMonoidalFunctor V (QuotCat (liftedTraceAdjunction adj)) C :=
  VMonoidalFunctor.mkStrict (fromQuotEnrichedFunctor adj) rfl (fun _ _ ↦ rfl)
    (fromQuotEnrichedFunctor_tensor_nat adj)

/-- `fromQuotFunctor adj` is a strict $\mathcal{V}$-monoidal functor. -/
theorem fromQuotFunctor_isStrict (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] :
    (fromQuotFunctor adj).IsStrict :=
  VMonoidalFunctor.mkStrict_isStrict _ _ _ _

/-- Theorem 7.4 (`enriched.tex:3644-3914`):
$\mathcal{C}$ and $\mathcal{C}^{\mathcal{V}} \dslash \mathcal{F}$ are $\mathcal{V}$-monoidally
equivalent via `toQuotFunctor adj` and `fromQuotFunctor adj`. -/
noncomputable def toQuotEquiv (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] :
    VMonoidalEquivalence V C (QuotCat (liftedTraceAdjunction adj)) :=
  VMonoidalEquivalence.ofStrictObjMapInverse (toQuotFunctor adj) (fromQuotFunctor adj)
    (toQuotFunctor_isStrict adj) (fromQuotFunctor_isStrict adj)
    (fun _ ↦ rfl)
    (fun x ↦ QuotCat.ext (ForgetEnrichment.of_to V x.to))
    (fun a b ↦ by
      change toQuotMap adj a b ≫ fromQuotMap adj _ _ ≫ eHomCast V rfl rfl = 𝟙 (a ⟶[V] b)
      rw [eHomCast_rfl, Category.comp_id]
      exact toQuotMap_comp_fromQuotMap adj a b)
    (fun x y ↦ by
      cases x with
      | of x₀ =>
        cases y with
        | of y₀ =>
          change fromQuotMap adj (QuotCat.of x₀) (QuotCat.of y₀) ≫
              toQuotMap adj (ForgetEnrichment.to V x₀) (ForgetEnrichment.to V y₀) ≫
              eHomCast V rfl rfl = 𝟙 (QuotCat.of x₀ ⟶[V] QuotCat.of y₀)
          rw [eHomCast_rfl, Category.comp_id]
          exact fromQuotMap_comp_toQuotMap adj (QuotCat.of x₀) (QuotCat.of y₀))

/-- Alias for `toQuotEquiv` matching Theorem 7.4. -/
noncomputable abbrev fromEnrichedToFunctorAndBack (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] :
    VMonoidalEquivalence V C (QuotCat (liftedTraceAdjunction adj)) :=
  toQuotEquiv adj

end FromEnrichedToFunctorAndBack

end Papers.arxiv_1701_00567
