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

public import Mathlib.CategoryTheory.Monoidal.Functor
public import Papers.arxiv_1701_00567.BasicNotions
public import Papers.arxiv_1701_00567.RigidVMonoidal
public import Papers.arxiv_1701_00567.UnderlyingCategory

import Papers.arxiv_1701_00567.StrictMonoidal

/-!
# Section 4 and Appendix B: Adjunctions, Mates, and Evaluations

Formalizes Section 4 (`enriched.tex:1725-2021`) and Appendix B (`enriched.tex:4817-5218`) of
Morrison and Penneys (`arXiv:1701.00567v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1701_00567.mate_symm_comp`, `Papers.arxiv_1701_00567.mate_comp`:
  naturality identities for mates under an arbitrary adjunction (Remark 4.1).
- `Papers.arxiv_1701_00567.traceAdjOplax`, `Papers.arxiv_1701_00567.traceAdj_oplax_η`,
  `Papers.arxiv_1701_00567.traceAdj_oplax_δ`: the oplax monoidal structure on a left adjoint
  `F` of `traceFunctor V C` and the explicit formula for its oplaxitor (Lemma 4.4).
- `Papers.arxiv_1701_00567.leftMulFunctor`, `Papers.arxiv_1701_00567.homAdjunction`,
  `Papers.arxiv_1701_00567.evalMor`: the left-multiplication adjunction
  `(leftMulFunctor F a) ⊣ (homFromFunctor V a)` (Equation (4.2)) and evaluation counit
  `ε_{a → b}` in a left-rigid $\mathcal{V}$-monoidal category.
- `Papers.arxiv_1701_00567.mate_id_leftMul`, `Papers.arxiv_1701_00567.homAdjunction_homEquiv`,
  `Papers.arxiv_1701_00567.simplify_eId_unit_evalMor`,
  `Papers.arxiv_1701_00567.homAdjunction_homEquiv_symm_eComp`,
  `Papers.arxiv_1701_00567.adjunction_compatibility_comp`: explicit mate computations for
  identities, general morphisms, evaluation, and enriched composition (Lemma 4.6,
  Corollary 4.7, Corollary 4.8, Proposition 4.9, and
  Lemma 4.10).

## Source correspondence

- `enriched.tex`, Section 4 (`lines 1725–2021`) and Appendix B
  (`lines 4817–5218`) (`arXiv:1701.00567v1`).

## Formalization notes

In `enriched.tex:1838` (Corollary 4.7), `Tr_V(f)` denotes
post-composition `R_a(f)` = `postCompHom V a (homTo V f)` as shown in the accompanying diagram
(`enriched.tex:1840-1858`), and in `enriched.tex:1926` (Lemma 4.10), the
reference to `Equation (4.1)` refers to `Equation (4.2)` (`homAdjunction`),
matching the diagram (`enriched.tex:1928-1964`) and proof (`enriched.tex:1967-2020`).
-/

public section

namespace Papers.arxiv_1701_00567

open CategoryTheory MonoidalCategory BraidedCategory ForgetEnrichment

universe w v u₁ u₂

section RemarkMates

variable {A : Type u₁} {B : Type u₂} [Category.{v} A] [Category.{w} B]
  {L : B ⥤ A} {R : A ⥤ B} (adj : L ⊣ R)

/-- First mate naturality (Remark 4.1, `enriched.tex:1734-1735`): the inverse mate of
`f₁ ≫ f₂` equals `L.map f₁` followed by the inverse mate of `f₂`. -/
theorem mate_symm_comp {v w : B} {c : A} (f₁ : v ⟶ w) (f₂ : w ⟶ R.obj c) :
    (adj.homEquiv v c).symm (f₁ ≫ f₂) = L.map f₁ ≫ (adj.homEquiv w c).symm f₂ :=
  adj.homEquiv_naturality_left_symm f₁ f₂

private lemma mate_symm_eq_map_comp_mate_id {v : B} {b : A} (f : v ⟶ R.obj b) :
    (adj.homEquiv v b).symm f = L.map f ≫ (adj.homEquiv (R.obj b) b).symm (𝟙 (R.obj b)) := by
  simpa using adj.homEquiv_naturality_left_symm f (𝟙 (R.obj b))

/-- Second mate naturality (Remark 4.1, `enriched.tex:1737-1738`): the mate of `g₁ ≫ g₂`
equals the mate of `g₁` followed by `R.map g₂`. -/
theorem mate_comp {u : B} {a b : A} (g₁ : L.obj u ⟶ a) (g₂ : a ⟶ b) :
    adj.homEquiv u b (g₁ ≫ g₂) = adj.homEquiv u a g₁ ≫ R.map g₂ :=
  adj.homEquiv_naturality_right g₁ g₂

private lemma mate_eq_mate_id_comp_map {v : B} {b : A} (g : L.obj v ⟶ b) :
    adj.homEquiv v b g = adj.homEquiv v (L.obj v) (𝟙 (L.obj v)) ≫ R.map g := by
  simpa using adj.homEquiv_naturality_right (𝟙 (L.obj v)) g

end RemarkMates

section TraceAdjunctionOplax

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C]
variable {F : V ⥤ ForgetEnrichment V C}

/-- Lemma 4.4 (`enriched.tex:1765-1779`): the left adjoint `F` of
`traceFunctor V C` carries an oplax monoidal structure induced by `adj.leftAdjointOplaxMonoidal`. -/
@[implicit_reducible]
def traceAdjOplax (adj : F ⊣ traceFunctor V C) : F.OplaxMonoidal :=
  adj.leftAdjointOplaxMonoidal

/-- Explicit formula for the oplax unit `η F` in a monoidal adjunction `F ⊣ traceFunctor V C`. -/
theorem traceAdj_oplax_η (adj : F ⊣ traceFunctor V C) [F.OplaxMonoidal] [adj.IsMonoidal] :
    Functor.OplaxMonoidal.η F =
      (adj.homEquiv (𝟙_ V) (𝟙_ (ForgetEnrichment V C))).symm
        (Functor.LaxMonoidal.ε (traceFunctor V C)) := by
  rw [Equiv.eq_symm_apply, Adjunction.homEquiv_unit]
  exact adj.unit_app_unit_comp_map_η

/-- Explicit formula for the oplax unit `η F` in terms of `eId V (vUnit V C)`. -/
theorem traceAdj_oplax_η_eq (adj : F ⊣ traceFunctor V C) [F.OplaxMonoidal] [adj.IsMonoidal] :
    Functor.OplaxMonoidal.η F =
      (adj.homEquiv (𝟙_ V) (ForgetEnrichment.of V (vUnit V C))).symm (eId V (vUnit V C)) := by
  exact traceAdj_oplax_η adj

/-- Explicit formula for the oplaxitor `δ F u v` (`enriched.tex:1771-1775`) as the mate of
`(adj.unit.app u ⊗ₘ adj.unit.app v) ≫ μ (traceFunctor V C) (F.obj u) (F.obj v)`. -/
theorem traceAdj_oplax_δ (adj : F ⊣ traceFunctor V C) [F.OplaxMonoidal] [adj.IsMonoidal]
    (u v : V) :
    Functor.OplaxMonoidal.δ F u v =
      (adj.homEquiv (u ⊗ v) (F.obj u ⊗ F.obj v)).symm
        ((adj.unit.app u ⊗ₘ adj.unit.app v) ≫
          Functor.LaxMonoidal.μ (traceFunctor V C) (F.obj u) (F.obj v)) := by
  rw [Equiv.eq_symm_apply, Adjunction.homEquiv_unit]
  exact adj.unit_app_tensor_comp_map_δ u v

/-- Expanded formula for `δ F u v` using the explicit laxitor `eTensorHom` of
`traceFunctor V C`. -/
theorem traceAdj_oplax_δ_eq (adj : F ⊣ traceFunctor V C) [F.OplaxMonoidal] [adj.IsMonoidal]
    (u v : V) :
    Functor.OplaxMonoidal.δ F u v =
      (adj.homEquiv (u ⊗ v) (F.obj u ⊗ F.obj v)).symm
        (((adj.unit.app u : u ⟶ (vUnit V C ⟶[V] ForgetEnrichment.to V (F.obj u))) ⊗ₘ
            (adj.unit.app v : v ⟶ (vUnit V C ⟶[V] ForgetEnrichment.to V (F.obj v)))) ≫
          eTensorHom V (vUnit V C) (vUnit V C)
            (ForgetEnrichment.to V (F.obj u)) (ForgetEnrichment.to V (F.obj v)) ≫
          eHomCast V (vUnit_tensor V (vUnit V C)) rfl) := by
  exact (traceAdj_oplax_δ adj u v).trans (by rw [traceFunctor_μ]; rfl)

end TraceAdjunctionOplax

section HomFromLeftDualIso

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C] [LeftRigidVMonoidal V C]

/-- Frobenius reciprocity isomorphism `(1_C ⟶[V] a^* ⊗ b) ≅ (a ⟶[V] b)` used in
Adjunction (4.2) (`enriched.tex:1800-1802`). -/
def homFromLeftDualIso (a b : C) :
    (vUnit V C ⟶[V] vTensor V (leftDual V a) b) ≅ (a ⟶[V] b) where
  hom := (vTensorLeftDualHomIso V a (vUnit V C) b).inv ≫ eHomCast V (tensor_vUnit V a) rfl
  inv := eHomCast V (tensor_vUnit V a).symm rfl ≫ (vTensorLeftDualHomIso V a (vUnit V C) b).hom
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc (eHomCast V _ rfl), eHomCast_trans, eHomCast_rfl,
      Category.id_comp, Iso.inv_hom_id]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (vTensorLeftDualHomIso V a (vUnit V C) b).hom,
      Iso.hom_inv_id, Category.id_comp, eHomCast_trans, eHomCast_rfl]

end HomFromLeftDualIso

section LeftMulAdjunction

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C]

/-- Left-multiplication functor $\mathcal{L}_a : \mathcal{V} \to \mathcal{C}^{\mathcal{V}}$,
sending $v \mapsto a \otimes \mathcal{F}(v)$ (`enriched.tex:1787`). -/
@[expose]
def leftMulFunctor (F : V ⥤ ForgetEnrichment V C) (a : C) : V ⥤ ForgetEnrichment V C :=
  F ⋙ tensorLeft (ForgetEnrichment.of V a)

@[simp]
theorem leftMulFunctor_obj (F : V ⥤ ForgetEnrichment V C) (a : C) (v : V) :
    (leftMulFunctor F a).obj v = ForgetEnrichment.of V a ⊗ F.obj v := rfl

@[simp]
theorem leftMulFunctor_map (F : V ⥤ ForgetEnrichment V C) (a : C) {u v : V} (f : u ⟶ v) :
    (leftMulFunctor F a).map f = ForgetEnrichment.of V a ◁ F.map f := rfl

section Rigid

variable [LeftRigidVMonoidal V C]

theorem homFromLeftDualIso_hom (a b : C) :
    (homFromLeftDualIso V a b).hom =
      (vTensorLeftDualHomIso V a (vUnit V C) b).inv ≫ eHomCast V (tensor_vUnit V a) rfl := by
  rfl

theorem homFromLeftDualIso_inv (a b : C) :
    (homFromLeftDualIso V a b).inv =
      eHomCast V (tensor_vUnit V a).symm rfl ≫ (vTensorLeftDualHomIso V a (vUnit V C) b).hom := by
  rfl

omit [LeftRigidVMonoidal V C] in
private lemma eHomCast_dom_postCompHom_local {x x' a b : C} (hx : x = x')
    (g : 𝟙_ V ⟶ (a ⟶[V] b)) :
    eHomCast V hx rfl ≫ postCompHom V x' g = postCompHom V x g ≫ eHomCast V hx rfl := by
  subst hx; simp

@[reassoc]
theorem homFromLeftDualIso_natural (a : C) {b b' : C} (g : 𝟙_ V ⟶ (b ⟶[V] b')) :
    postCompHom V (vUnit V C) (unitTensor V (eId V (leftDual V a)) g) ≫
        (homFromLeftDualIso V a b').hom =
      (homFromLeftDualIso V a b).hom ≫ postCompHom V a g := by
  rw [homFromLeftDualIso_hom, homFromLeftDualIso_hom]
  have hnat : (vTensorLeftDualHomIso V a (vUnit V C) b).inv ≫
      postCompHom V (vTensor V a (vUnit V C)) g =
      postCompHom V (vUnit V C) (unitTensor V (eId V (leftDual V a)) g) ≫
        (vTensorLeftDualHomIso V a (vUnit V C) b').inv := by
    rw [← cancel_mono (vTensorLeftDualHomIso V a (vUnit V C) b').hom,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ← cancel_epi (vTensorLeftDualHomIso V a (vUnit V C) b).hom,
      Iso.hom_inv_id_assoc, vTensorLeftDualHomIso_hom, vTensorLeftDualHomIso_hom]
    exact vTensorLeftHomIso_natural_cod V (leftDual V a) a (vUnit V C) g
  rw [← Category.assoc, ← hnat, Category.assoc, Category.assoc,
    eHomCast_dom_postCompHom_local]

private def homAdjunctionEquiv {F : V ⥤ ForgetEnrichment V C}
    (adj : F ⊣ traceFunctor V C) (a : C) (v : V) (B : ForgetEnrichment V C) :
    ((leftMulFunctor F a).obj v ⟶ B) ≃ (v ⟶ (homFromFunctor V a).obj B) where
  toFun f :=
    adj.homEquiv v ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗ B)
      (tensorLeftHomEquiv (F.obj v) (ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C)
        (ForgetEnrichment.of V a) B f) ≫
      (homFromLeftDualIso V a (ForgetEnrichment.to V B)).hom
  invFun g :=
    (tensorLeftHomEquiv (F.obj v) (ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C)
      (ForgetEnrichment.of V a) B).symm
      ((adj.homEquiv v ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗ B)).symm
        (g ≫ (homFromLeftDualIso V a (ForgetEnrichment.to V B)).inv))
  left_inv f := by
    let q : v ⟶ (vUnit V C ⟶[V] vTensor V (leftDual V a) (ForgetEnrichment.to V B)) :=
      adj.homEquiv v ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗ B)
        (tensorLeftHomEquiv (F.obj v) (ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C)
          (ForgetEnrichment.of V a) B f)
    have hqi : (q ≫ (homFromLeftDualIso V a (ForgetEnrichment.to V B)).hom) ≫
        (homFromLeftDualIso V a (ForgetEnrichment.to V B)).inv = q := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hq : (adj.homEquiv v ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗ B)).symm
          ((q ≫ (homFromLeftDualIso V a (ForgetEnrichment.to V B)).hom) ≫
            (homFromLeftDualIso V a (ForgetEnrichment.to V B)).inv) =
        (tensorLeftHomEquiv (F.obj v) (ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C)
          (ForgetEnrichment.of V a) B f) := by
      refine (congrArg
        (adj.homEquiv v ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗ B)).symm
        hqi).trans ?_
      exact (adj.homEquiv v
        ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗ B)).symm_apply_apply _
    exact (congrArg (tensorLeftHomEquiv (F.obj v)
        (ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C)
        (ForgetEnrichment.of V a) B).symm hq).trans
      ((tensorLeftHomEquiv (F.obj v) (ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C)
        (ForgetEnrichment.of V a) B).symm_apply_apply f)
  right_inv g := by
    let g' : v ⟶ (a ⟶[V] ForgetEnrichment.to V B) := g
    let q : v ⟶ (vUnit V C ⟶[V] vTensor V (leftDual V a) (ForgetEnrichment.to V B)) :=
      g' ≫ (homFromLeftDualIso V a (ForgetEnrichment.to V B)).inv
    have hq1 := (tensorLeftHomEquiv (F.obj v)
      (ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C)
      (ForgetEnrichment.of V a) B).apply_symm_apply
      ((adj.homEquiv v ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗ B)).symm q)
    have hq2 := (adj.homEquiv v
      ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗ B)).apply_symm_apply q
    have hq : (adj.homEquiv v ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗ B))
        ((tensorLeftHomEquiv (F.obj v) (ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C)
          (ForgetEnrichment.of V a) B)
          ((tensorLeftHomEquiv (F.obj v) (ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C)
            (ForgetEnrichment.of V a) B).symm
            ((adj.homEquiv v ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗ B)).symm q))) =
        q :=
      (congrArg (adj.homEquiv v ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗ B))
        hq1).trans hq2
    refine (congrArg (· ≫ (homFromLeftDualIso V a (ForgetEnrichment.to V B)).hom) hq).trans ?_
    dsimp only [q]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Adjunction (4.2) (`enriched.tex:1789-1806`):
`(leftMulFunctor F a) ⊣ (homFromFunctor V a)`. -/
def homAdjunction {F : V ⥤ ForgetEnrichment V C} (adj : F ⊣ traceFunctor V C) (a : C) :
    leftMulFunctor F a ⊣ homFromFunctor V a :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homAdjunctionEquiv adj a
      homEquiv_naturality_left_symm := fun {v' v B} f g ↦ by
        have h1 : (homAdjunctionEquiv adj a v' B).symm (f ≫ g) =
            (tensorLeftHomEquiv (F.obj v') (ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C)
              (ForgetEnrichment.of V a) B).symm
              ((adj.homEquiv v' ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗ B)).symm
                ((f ≫ g) ≫ (homFromLeftDualIso V a (ForgetEnrichment.to V B)).inv)) := rfl
        have h2 : (homAdjunctionEquiv adj a v B).symm g =
            (tensorLeftHomEquiv (F.obj v) (ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C)
              (ForgetEnrichment.of V a) B).symm
              ((adj.homEquiv v ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗ B)).symm
                (g ≫ (homFromLeftDualIso V a (ForgetEnrichment.to V B)).inv)) := rfl
        have ha : (adj.homEquiv v' ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗ B)).symm
              ((f ≫ g) ≫ (homFromLeftDualIso V a (ForgetEnrichment.to V B)).inv) =
            F.map f ≫
              (adj.homEquiv v ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗ B)).symm
                (g ≫ (homFromLeftDualIso V a (ForgetEnrichment.to V B)).inv) := by
          let g' : v ⟶ (a ⟶[V] ForgetEnrichment.to V B) := g
          exact (congrArg
            (adj.homEquiv v' ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗ B)).symm
            (Category.assoc f g' (homFromLeftDualIso V a (ForgetEnrichment.to V B)).inv)).trans
            (adj.homEquiv_naturality_left_symm f _)
        have hb := (congrArg (tensorLeftHomEquiv (F.obj v')
            (ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C)
            (ForgetEnrichment.of V a) B).symm ha).trans
          (tensorLeftHomEquiv_symm_naturality (F.map f) _)
        exact h1.trans (hb.trans (congrArg ((leftMulFunctor F a).map f ≫ ·) h2.symm))
      homEquiv_naturality_right := fun {v B B'} f g ↦ by
        have h1 : homAdjunctionEquiv adj a v B' (f ≫ g) =
            adj.homEquiv v ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗ B')
              (tensorLeftHomEquiv (F.obj v) (ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C)
                (ForgetEnrichment.of V a) B' (f ≫ g)) ≫
              (homFromLeftDualIso V a (ForgetEnrichment.to V B')).hom := rfl
        have h2 : homAdjunctionEquiv adj a v B f =
            adj.homEquiv v ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗ B)
              (tensorLeftHomEquiv (F.obj v) (ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C)
                (ForgetEnrichment.of V a) B f) ≫
              (homFromLeftDualIso V a (ForgetEnrichment.to V B)).hom := rfl
        have ha : adj.homEquiv v ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗ B')
              (tensorLeftHomEquiv (F.obj v) (ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C)
                (ForgetEnrichment.of V a) B' (f ≫ g)) =
            adj.homEquiv v ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗ B)
              (tensorLeftHomEquiv (F.obj v) (ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C)
                (ForgetEnrichment.of V a) B f) ≫
              (traceFunctor V C).map
                ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ◁ g) := by
          let f' : ForgetEnrichment.of V a ⊗ F.obj v ⟶ B := f
          exact (congrArg (adj.homEquiv v
              ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗ B'))
            (tensorLeftHomEquiv_naturality f' g)).trans (adj.homEquiv_naturality_right _ _)
        have htr : (traceFunctor V C).map
              ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ◁ g) ≫
              (homFromLeftDualIso V a (ForgetEnrichment.to V B')).hom =
            (homFromLeftDualIso V a (ForgetEnrichment.to V B)).hom ≫
              (homFromFunctor V a).map g :=
          homFromLeftDualIso_natural a (ForgetEnrichment.homTo V g)
        exact h1.trans ((congrArg (· ≫ (homFromLeftDualIso V a
          (ForgetEnrichment.to V B')).hom) ha).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) htr).trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ (homFromFunctor V a).map g) h2.symm))))) }

theorem homAdjunction_homEquiv_apply {F : V ⥤ ForgetEnrichment V C}
    (adj : F ⊣ traceFunctor V C) (a : C) (v : V) (B : ForgetEnrichment V C)
    (f : ForgetEnrichment.of V a ⊗ F.obj v ⟶ B) :
    (homAdjunction adj a).homEquiv v B f =
      adj.homEquiv v ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗ B)
        (tensorLeftHomEquiv (F.obj v) (ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C)
          (ForgetEnrichment.of V a) B f) ≫
        (homFromLeftDualIso V a (ForgetEnrichment.to V B)).hom := by
  rw [homAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

theorem homAdjunction_homEquiv_symm_apply {F : V ⥤ ForgetEnrichment V C}
    (adj : F ⊣ traceFunctor V C) (a : C) (v : V) (B : ForgetEnrichment V C)
    (g : v ⟶ (a ⟶[V] ForgetEnrichment.to V B)) :
    ((homAdjunction adj a).homEquiv v B).symm g =
      (tensorLeftHomEquiv (F.obj v) (ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C)
        (ForgetEnrichment.of V a) B).symm
        ((adj.homEquiv v ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗ B)).symm
          (g ≫ (homFromLeftDualIso V a (ForgetEnrichment.to V B)).inv)) := by
  rw [homAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- Evaluation morphism $\varepsilon_{a \to b} : a \otimes \mathcal{F}(\mathcal{C}(a \to b)) \to b$
(`enriched.tex:1815-1818`), defined as the counit of `homAdjunction adj a` at `of V b`. -/
def evalMor {F : V ⥤ ForgetEnrichment V C} (adj : F ⊣ traceFunctor V C) (a b : C) :
    ForgetEnrichment.of V a ⊗ F.obj (a ⟶[V] b) ⟶ ForgetEnrichment.of V b :=
  (homAdjunction adj a).counit.app (ForgetEnrichment.of V b)

theorem evalMor_def {F : V ⥤ ForgetEnrichment V C} (adj : F ⊣ traceFunctor V C) (a b : C) :
    evalMor adj a b = (homAdjunction adj a).counit.app (ForgetEnrichment.of V b) := by
  rfl

theorem homAdjunction_homEquiv_evalMor {F : V ⥤ ForgetEnrichment V C}
    (adj : F ⊣ traceFunctor V C) (a b : C) :
    (homAdjunction adj a).homEquiv (a ⟶[V] b) (ForgetEnrichment.of V b) (evalMor adj a b) =
      𝟙 (a ⟶[V] b) := by
  rw [evalMor_def]
  have hc : (homAdjunction adj a).counit.app (ForgetEnrichment.of V b) =
      ((homAdjunction adj a).homEquiv (a ⟶[V] b) (ForgetEnrichment.of V b)).symm
        (𝟙 (a ⟶[V] b)) :=
    ((homAdjunction adj a).homEquiv_symm_id (ForgetEnrichment.of V b)).symm
  dsimp only [homFromFunctor_obj, to_of] at hc
  rw [hc]
  exact ((homAdjunction adj a).homEquiv (a ⟶[V] b) (ForgetEnrichment.of V b)).apply_symm_apply _

theorem evalMor_eq_homEquiv_symm_id {F : V ⥤ ForgetEnrichment V C}
    (adj : F ⊣ traceFunctor V C) (a b : C) :
    evalMor adj a b =
      ((homAdjunction adj a).homEquiv (a ⟶[V] b) (ForgetEnrichment.of V b)).symm
        (𝟙 (a ⟶[V] b)) := by
  rw [evalMor_def]
  exact ((homAdjunction adj a).homEquiv_symm_id (ForgetEnrichment.of V b)).symm

end Rigid

end LeftMulAdjunction

section ComputingMates

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C]

private lemma homOf_eHomCast' {a a' b b' : C} (ha : a = a') (hb : b = b')
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    ForgetEnrichment.homOf V (f ≫ eHomCast V ha hb) =
      eqToHom (congrArg (ForgetEnrichment.of V) ha.symm) ≫
        ForgetEnrichment.homOf V f ≫ eqToHom (congrArg (ForgetEnrichment.of V) hb) := by
  subst ha; subst hb; simp

@[reassoc]
private lemma postCompHom_eHomCast_cod' (x : C) {a b b' : C} (hb : b = b')
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    postCompHom V x (f ≫ eHomCast V rfl hb) = postCompHom V x f ≫ eHomCast V rfl hb := by
  subst hb; simp

private lemma postCompHom_eHomCast' {x x' a a' b b' : C} (hx : x = x') (ha : a = a')
    (hb : b = b') (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    eHomCast V hx ha ≫ postCompHom V x' (f ≫ eHomCast V ha hb) =
      postCompHom V x f ≫ eHomCast V hx hb := by
  subst hx ha hb; simp

private lemma eHomCast_dom_postCompHom' {x x' a b : C} (hx : x = x')
    (g : 𝟙_ V ⟶ (a ⟶[V] b)) :
    eHomCast V hx rfl ≫ postCompHom V x' g = postCompHom V x g ≫ eHomCast V hx rfl := by
  subst hx; simp

private lemma unitTensor_eHomCast_left' {a a' b c c' d : C} (ha : a = a') (hc : c = c')
    (f : 𝟙_ V ⟶ (a ⟶[V] c)) (g : 𝟙_ V ⟶ (b ⟶[V] d)) :
    unitTensor V (f ≫ eHomCast V ha hc) g =
      unitTensor V f g ≫
        eHomCast V (congrArg (vTensor V · b) ha) (congrArg (vTensor V · d) hc) := by
  subst ha hc; simp

private lemma unitTensor_eHomCast_right' {a b b' c d d' : C} (hb : b = b') (hd : d = d')
    (f : 𝟙_ V ⟶ (a ⟶[V] c)) (g : 𝟙_ V ⟶ (b ⟶[V] d)) :
    unitTensor V f (g ≫ eHomCast V hb hd) =
      unitTensor V f g ≫
        eHomCast V (congrArg (vTensor V a) hb) (congrArg (vTensor V c) hd) := by
  subst hb hd; simp

private lemma unitComp_eHomCast_mid' {a a' b b' b'' c c' : C} (ha : a = a') (hb : b = b')
    (hb'' : b'' = b') (hc : c = c') (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b'' ⟶[V] c)) :
    unitComp V (f ≫ eHomCast V ha hb) (g ≫ eHomCast V hb'' hc) =
      unitComp V (f ≫ eHomCast V ha (hb.trans hb''.symm)) (g ≫ eHomCast V rfl hc) := by
  cases ha; cases hb; cases hb''; cases hc; simp

private lemma tensorδ_whiskerLeft_unit' (X₁ X₂ Y₁ Y₂ : V) (h₁ : 𝟙_ V ⟶ X₂) (h₂ : 𝟙_ V ⟶ Y₂) :
    ((ρ_ X₁).inv ⊗ₘ (ρ_ Y₁).inv) ≫ ((X₁ ◁ h₁) ⊗ₘ (Y₁ ◁ h₂)) ≫ tensorδ X₁ Y₁ X₂ Y₂ =
      (ρ_ (X₁ ⊗ Y₁)).inv ≫ ((X₁ ⊗ Y₁) ◁ ((λ_ (𝟙_ V)).inv ≫ (h₁ ⊗ₘ h₂))) := by
  have ht : ((X₁ ◁ h₁) ⊗ₘ (Y₁ ◁ h₂)) ≫ tensorδ X₁ Y₁ X₂ Y₂ =
      tensorδ X₁ Y₁ (𝟙_ V) (𝟙_ V) ≫ ((X₁ ⊗ Y₁) ◁ (h₁ ⊗ₘ h₂)) := by
    have hm := congrArg (tensorδ X₁ Y₁ (𝟙_ V) (𝟙_ V) ≫ · ≫ tensorδ X₁ Y₁ X₂ Y₂)
      (tensorμ_natural (𝟙 X₁) (𝟙 Y₁) h₁ h₂)
    simp only [Category.assoc, tensorδ_tensorμ_assoc, tensorμ_tensorδ, Category.comp_id,
      id_tensorHom_id] at hm
    simpa only [MonoidalCategory.id_tensorHom] using hm.symm
  rw [ht, ← Category.assoc, MonoidalCategory.whiskerLeft_comp]
  simp only [← Category.assoc]
  congr 1
  dsimp [tensorδ]
  simp only [braiding_inv_tensorUnit_right]
  monoidal

@[reassoc]
private lemma postCompHom_whiskerRight_eTensorHom' (u₁ u₂ a b c : C) (g : 𝟙_ V ⟶ (a ⟶[V] b)) :
    (postCompHom V u₁ g ▷ (u₂ ⟶[V] c)) ≫ eTensorHom V u₁ u₂ b c =
      eTensorHom V u₁ u₂ a c ≫
        postCompHom V (vTensor V u₁ u₂) (unitTensor V g (eId V c)) := by
  have hid : (ρ_ (u₂ ⟶[V] c)).inv ≫ ((u₂ ⟶[V] c) ◁ eId V c) ≫ eComp V u₂ c c =
      𝟙 (u₂ ⟶[V] c) := e_comp_id V u₂ c
  rw [← tensorHom_id, ← hid, postCompHom_def, postCompHom_def, unitTensor_def]
  rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
    e_braided_interchange_symm V u₁ a b u₂ c c]
  slice_lhs 1 3 => rw [tensorδ_whiskerLeft_unit']
  rw [rightUnitor_inv_naturality_assoc, tensorHom_def (eTensorHom V u₁ u₂ a c)]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc]

@[reassoc]
private lemma whiskerLeft_postCompHom_eTensorHom' (u₁ u₂ a b c : C) (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    ((u₁ ⟶[V] a) ◁ postCompHom V u₂ g) ≫ eTensorHom V u₁ u₂ a c =
      eTensorHom V u₁ u₂ a b ≫
        postCompHom V (vTensor V u₁ u₂) (unitTensor V (eId V a) g) := by
  have hid : (ρ_ (u₁ ⟶[V] a)).inv ≫ ((u₁ ⟶[V] a) ◁ eId V a) ≫ eComp V u₁ a a =
      𝟙 (u₁ ⟶[V] a) := e_comp_id V u₁ a
  rw [← id_tensorHom, ← hid, postCompHom_def, postCompHom_def, unitTensor_def]
  rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
    e_braided_interchange_symm V u₁ a a u₂ b c]
  slice_lhs 1 3 => rw [tensorδ_whiskerLeft_unit']
  rw [rightUnitor_inv_naturality_assoc, tensorHom_def (eTensorHom V u₁ u₂ a b)]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc]

private def traceUnit {F : V ⥤ ForgetEnrichment V C}
    (adj : F ⊣ traceFunctor V C) (v : V) :
    v ⟶ (vUnit V C ⟶[V] ForgetEnrichment.to V (F.obj v)) :=
  adj.unit.app v

private lemma traceUnit_eq {F : V ⥤ ForgetEnrichment V C}
    (adj : F ⊣ traceFunctor V C) (v : V) :
    traceUnit adj v =
      (adj.unit.app v : v ⟶ (vUnit V C ⟶[V] ForgetEnrichment.to V (F.obj v))) := rfl

section Rigid

variable [LeftRigidVMonoidal V C]

private lemma tensorLeftHomEquiv_id_homTo (a : C) (X : ForgetEnrichment V C) :
    ForgetEnrichment.homTo V
        (tensorLeftHomEquiv X (ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C)
          (ForgetEnrichment.of V a) (ForgetEnrichment.of V a ⊗ X)
          (𝟙 (ForgetEnrichment.of V a ⊗ X))) =
      unitTensor V (vCoev V (leftDual V a) a) (eId V (ForgetEnrichment.to V X)) ≫
        eHomCast V (vUnit_tensor V (ForgetEnrichment.to V X))
          (vTensor_assoc V (leftDual V a) a (ForgetEnrichment.to V X)) := by
  let b := ForgetEnrichment.to V X
  have h : tensorLeftHomEquiv X (ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C)
      (ForgetEnrichment.of V a) (ForgetEnrichment.of V a ⊗ X)
      (𝟙 (ForgetEnrichment.of V a ⊗ X)) =
      ForgetEnrichment.homOf V
        (unitTensor V (vCoev V (leftDual V a) a) (eId V b) ≫
          eHomCast V (vUnit_tensor V b) (vTensor_assoc V (leftDual V a) a b)) := by
    dsimp only [tensorLeftHomEquiv, Equiv.coe_fn_mk]
    rw [MonoidalCategory.whiskerLeft_id, Category.comp_id,
      IsStrictMonoidal.leftUnitor_inv_eq, IsStrictMonoidal.associator_hom_eq,
      forgetEnrichment_leftCoev,
      homOf_eHomCast' (vUnit_tensor V b) (vTensor_assoc V (leftDual V a) a b)]
    congr 1
  exact (congrArg (ForgetEnrichment.homTo V) h).trans (homTo_homOf _ _)

private lemma zigzag_leftMul_unitComp (a b : C) :
    unitComp V
      (unitTensor V (eId V a)
          (unitTensor V (vCoev V (leftDual V a) a) (eId V b) ≫
            eHomCast V (vUnit_tensor V b) (vTensor_assoc V (leftDual V a) a b)) ≫
        eHomCast V rfl (vTensor_assoc V a (leftDual V a) (vTensor V a b)).symm)
      (unitTensor V (vEv V (leftDual V a) a) (eId V (vTensor V a b)) ≫
        eHomCast V rfl (vUnit_tensor V (vTensor V a b))) =
      eId V (vTensor V a b) := by
  have h := congrArg (unitTensor V · (eId V b)) (vCoev_vEv V (leftDual V a) a)
  rw [unitTensor_eId, ← unitComp_eId_left V (eId V b), ← unitTensor_unitComp_interchange,
    unitTensor_eHomCast_left', unitTensor_eHomCast_left'] at h
  have ha1 :
      unitTensor V (unitTensor V (eId V a) (vCoev V (leftDual V a) a)) (eId V b) ≫
        eHomCast V (congrArg (vTensor V · b) (tensor_vUnit V a))
          (congrArg (vTensor V · b) (vTensor_assoc V a (leftDual V a) a).symm) =
      (unitTensor V (eId V a)
          (unitTensor V (vCoev V (leftDual V a) a) (eId V b) ≫
            eHomCast V (vUnit_tensor V b) (vTensor_assoc V (leftDual V a) a b)) ≫
        eHomCast V rfl (vTensor_assoc V a (leftDual V a) (vTensor V a b)).symm) ≫
        eHomCast V rfl (vTensor_assoc V (vTensor V a (leftDual V a)) a b).symm := by
    have hass := unitTensor_assoc V (eId V a) (vCoev V (leftDual V a) a) (eId V b)
    rw [unitTensor_eHomCast_right', Category.assoc, eHomCast_trans, Category.assoc,
      eHomCast_trans, ← hass, Category.assoc, eHomCast_trans]
  have ha2 :
      unitTensor V (unitTensor V (vEv V (leftDual V a) a) (eId V a)) (eId V b) ≫
        eHomCast V rfl (congrArg (vTensor V · b) (vUnit_tensor V a)) =
      (unitTensor V (vEv V (leftDual V a) a) (eId V (vTensor V a b)) ≫
        eHomCast V rfl (vUnit_tensor V (vTensor V a b))) ≫
        eHomCast V (vTensor_assoc V (vTensor V a (leftDual V a)) a b).symm rfl := by
    have hass := unitTensor_assoc V (vEv V (leftDual V a) a) (eId V a) (eId V b)
    rw [← unitTensor_eId V a b, ← hass, Category.assoc, eHomCast_trans, Category.assoc,
      eHomCast_trans]
  rw [ha1, ha2, unitComp_eHomCast_mid'] at h
  simpa only [eHomCast_rfl, Category.comp_id] using h

private lemma mate_id_leftMul_eq_traceUnit {F : V ⥤ ForgetEnrichment V C}
    (adj : F ⊣ traceFunctor V C) (a : C) (v : V) :
    (homAdjunction adj a).homEquiv v (ForgetEnrichment.of V a ⊗ F.obj v)
        (𝟙 (ForgetEnrichment.of V a ⊗ F.obj v)) =
      traceUnit adj v ≫
        tensorLeftHom V (vUnit V C) (ForgetEnrichment.to V (F.obj v)) (eId V a) ≫
        eHomCast V (tensor_vUnit V a) rfl := by
  have hunit :
      adj.homEquiv v
          ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗
            (ForgetEnrichment.of V a ⊗ F.obj v))
          (tensorLeftHomEquiv (F.obj v) (ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C)
            (ForgetEnrichment.of V a) (ForgetEnrichment.of V a ⊗ F.obj v)
            (𝟙 (ForgetEnrichment.of V a ⊗ F.obj v))) ≫
          (homFromLeftDualIso V a (vTensor V a (ForgetEnrichment.to V (F.obj v)))).hom =
        (traceUnit adj v ≫
          postCompHom V (vUnit V C)
            (ForgetEnrichment.homTo V
              (tensorLeftHomEquiv (F.obj v) (ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C)
                (ForgetEnrichment.of V a) (ForgetEnrichment.of V a ⊗ F.obj v)
                (𝟙 (ForgetEnrichment.of V a ⊗ F.obj v))))) ≫
          (homFromLeftDualIso V a (vTensor V a (ForgetEnrichment.to V (F.obj v)))).hom := by
    exact congrArg (· ≫ (homFromLeftDualIso V a
        (vTensor V a (ForgetEnrichment.to V (F.obj v)))).hom)
      (Adjunction.homEquiv_unit adj v
        ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗
          (ForgetEnrichment.of V a ⊗ F.obj v))
        (tensorLeftHomEquiv (F.obj v) (ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C)
          (ForgetEnrichment.of V a) (ForgetEnrichment.of V a ⊗ F.obj v)
          (𝟙 (ForgetEnrichment.of V a ⊗ F.obj v))))
  refine (homAdjunction_homEquiv_apply adj a v (ForgetEnrichment.of V a ⊗ F.obj v)
    (𝟙 (ForgetEnrichment.of V a ⊗ F.obj v))).trans ?_
  change adj.homEquiv v ((ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C) ⊗
        (ForgetEnrichment.of V a ⊗ F.obj v))
      (tensorLeftHomEquiv (F.obj v) (ᘁ(ForgetEnrichment.of V a) : ForgetEnrichment V C)
        (ForgetEnrichment.of V a) (ForgetEnrichment.of V a ⊗ F.obj v)
        (𝟙 (ForgetEnrichment.of V a ⊗ F.obj v))) ≫
      (homFromLeftDualIso V a (vTensor V a (ForgetEnrichment.to V (F.obj v)))).hom =
    traceUnit adj v ≫ tensorLeftHom V (vUnit V C) (ForgetEnrichment.to V (F.obj v)) (eId V a) ≫
      eHomCast V (tensor_vUnit V a) rfl
  rw [hunit, tensorLeftHomEquiv_id_homTo, homFromLeftDualIso_hom,
    vTensorLeftDualHomIso_inv, vTensorLeftHomIso_inv]
  simp only [Category.assoc]
  have hpt := postCompHom_tensorLeftHom V (vUnit V C)
    (unitTensor V (vCoev V (leftDual V a) a) (eId V (ForgetEnrichment.to V (F.obj v))) ≫
      eHomCast V (vUnit_tensor V (ForgetEnrichment.to V (F.obj v)))
        (vTensor_assoc V (leftDual V a) a (ForgetEnrichment.to V (F.obj v))))
    (eId V a)
  slice_lhs 2 3 => rw [hpt]
  simp only [Category.assoc]
  rw [← postCompHom_eHomCast_cod'_assoc, postCompHom_comp_assoc,
    zigzag_leftMul_unitComp, postCompHom_eId, Category.id_comp]

/-- Lemma 4.6 (`enriched.tex:1826-1830`, Appendix B `enriched.tex:4821-4986`):
the mate of `𝟙 (a ⊗ F.obj v)` under `homAdjunction adj a` equals
`adj.unit.app v ≫ tensorLeftHom V (vUnit V C) (to V (F.obj v)) (eId V a) ≫ eHomCast ...`. -/
theorem mate_id_leftMul_eq_tensorLeftHom {F : V ⥤ ForgetEnrichment V C}
    (adj : F ⊣ traceFunctor V C) (a : C) (v : V) :
    (homAdjunction adj a).homEquiv v (ForgetEnrichment.of V a ⊗ F.obj v)
        (𝟙 (ForgetEnrichment.of V a ⊗ F.obj v)) =
      adj.unit.app v ≫
        tensorLeftHom V (vUnit V C) (ForgetEnrichment.to V (F.obj v)) (eId V a) ≫
        eHomCast V (tensor_vUnit V a) rfl :=
  mate_id_leftMul_eq_traceUnit adj a v

private lemma mate_id_leftMul_traceUnit {F : V ⥤ ForgetEnrichment V C}
    (adj : F ⊣ traceFunctor V C) (a : C) (v : V) :
    (homAdjunction adj a).homEquiv v (ForgetEnrichment.of V a ⊗ F.obj v)
        (𝟙 (ForgetEnrichment.of V a ⊗ F.obj v)) =
      (λ_ v).inv ≫
        (eId V a ⊗ₘ traceUnit adj v) ≫
        eTensorHom V a (vUnit V C) a (ForgetEnrichment.to V (F.obj v)) ≫
        eHomCast V (tensor_vUnit V a) rfl := by
  rw [mate_id_leftMul_eq_traceUnit]
  dsimp only [homFromFunctor_obj, forgetEnrichment_to_tensorObj, to_of]
  rw [tensorLeftHom_def, ← Category.assoc, leftUnitor_inv_naturality_assoc,
    ← tensorHom_def'_assoc]
  simp only [Category.assoc]

/-- Lemma 4.6 (`enriched.tex:1826-1830`, Appendix B `enriched.tex:4821-4986`):
the mate of `𝟙 (a ⊗ F.obj v)` under `homAdjunction adj a` equals
`(λ_ v).inv ≫ (eId V a ⊗ₘ adj.unit.app v) ≫ eTensorHom ... ≫ eHomCast V (tensor_vUnit V a) rfl`. -/
theorem mate_id_leftMul {F : V ⥤ ForgetEnrichment V C}
    (adj : F ⊣ traceFunctor V C) (a : C) (v : V) :
    (homAdjunction adj a).homEquiv v (ForgetEnrichment.of V a ⊗ F.obj v)
        (𝟙 (ForgetEnrichment.of V a ⊗ F.obj v)) =
      (λ_ v).inv ≫
        (eId V a ⊗ₘ (adj.unit.app v : v ⟶ (vUnit V C ⟶[V] ForgetEnrichment.to V (F.obj v)))) ≫
        eTensorHom V a (vUnit V C) a (ForgetEnrichment.to V (F.obj v)) ≫
        eHomCast V (tensor_vUnit V a) rfl :=
  mate_id_leftMul_traceUnit adj a v

/-- Corollary 4.7 (`enriched.tex:1834-1859`):
the mate of `f : of V a ⊗ F.obj v ⟶ B` equals the mate of `𝟙 (of V a ⊗ F.obj v)` followed
by `(homFromFunctor V a).map f = postCompHom V a (homTo V f)`. -/
theorem homAdjunction_homEquiv_eq_mate_id {F : V ⥤ ForgetEnrichment V C}
    (adj : F ⊣ traceFunctor V C) (a : C) {v : V} {B : ForgetEnrichment V C}
    (f : ForgetEnrichment.of V a ⊗ F.obj v ⟶ B) :
    (homAdjunction adj a).homEquiv v B f =
      (homAdjunction adj a).homEquiv v (ForgetEnrichment.of V a ⊗ F.obj v)
          (𝟙 (ForgetEnrichment.of V a ⊗ F.obj v)) ≫
        postCompHom V a (ForgetEnrichment.homTo V f) :=
  mate_eq_mate_id_comp_map (homAdjunction adj a) f

private lemma homAdjunction_homEquiv_traceUnit {F : V ⥤ ForgetEnrichment V C}
    (adj : F ⊣ traceFunctor V C) (a : C) {v : V} {B : ForgetEnrichment V C}
    (f : ForgetEnrichment.of V a ⊗ F.obj v ⟶ B) :
    (homAdjunction adj a).homEquiv v B f =
      (λ_ v).inv ≫
        (eId V a ⊗ₘ traceUnit adj v) ≫
        eTensorHom V a (vUnit V C) a (ForgetEnrichment.to V (F.obj v)) ≫
        eHomCast V (tensor_vUnit V a) rfl ≫
        postCompHom V a (ForgetEnrichment.homTo V (X := ForgetEnrichment.of V a ⊗ F.obj v) f) := by
  rw [homAdjunction_homEquiv_eq_mate_id, mate_id_leftMul_traceUnit]
  dsimp only [homFromFunctor_obj, forgetEnrichment_to_tensorObj, to_of]
  simp only [Category.assoc]

/-- Corollary 4.7 (`enriched.tex:1834-1859`):
explicit formula for `(homAdjunction adj a).homEquiv v B f` matching the diagram
`enriched.tex:1840-1858`. -/
theorem homAdjunction_homEquiv {F : V ⥤ ForgetEnrichment V C}
    (adj : F ⊣ traceFunctor V C) (a : C) {v : V} {B : ForgetEnrichment V C}
    (f : ForgetEnrichment.of V a ⊗ F.obj v ⟶ B) :
    (homAdjunction adj a).homEquiv v B f =
      (λ_ v).inv ≫
        (eId V a ⊗ₘ (adj.unit.app v : v ⟶ (vUnit V C ⟶[V] ForgetEnrichment.to V (F.obj v)))) ≫
        eTensorHom V a (vUnit V C) a (ForgetEnrichment.to V (F.obj v)) ≫
        eHomCast V (tensor_vUnit V a) rfl ≫
        postCompHom V a (ForgetEnrichment.homTo V (X := ForgetEnrichment.of V a ⊗ F.obj v) f) :=
  homAdjunction_homEquiv_traceUnit adj a f

private lemma simplify_eId_unit_evalMor_traceUnit {F : V ⥤ ForgetEnrichment V C}
    (adj : F ⊣ traceFunctor V C) (a b : C) :
    (λ_ (a ⟶[V] b)).inv ≫
        (eId V a ⊗ₘ traceUnit adj (a ⟶[V] b)) ≫
        eTensorHom V a (vUnit V C) a (ForgetEnrichment.to V (F.obj (a ⟶[V] b))) ≫
        eHomCast V (tensor_vUnit V a) rfl ≫
        postCompHom V a
          (ForgetEnrichment.homTo V (X := ForgetEnrichment.of V a ⊗ F.obj (a ⟶[V] b))
            (evalMor adj a b)) =
      𝟙 (a ⟶[V] b) := by
  rw [← homAdjunction_homEquiv_traceUnit, homAdjunction_homEquiv_evalMor]

/-- Corollary 4.8 (`enriched.tex:1861-1891`):
combining `eId V a`, `adj.unit`, and `evalMor adj a b` simplifies to `𝟙 (a ⟶[V] b)`. -/
@[reassoc]
theorem simplify_eId_unit_evalMor {F : V ⥤ ForgetEnrichment V C}
    (adj : F ⊣ traceFunctor V C) (a b : C) :
    (λ_ (a ⟶[V] b)).inv ≫
        (eId V a ⊗ₘ
          (adj.unit.app (a ⟶[V] b) :
            (a ⟶[V] b) ⟶ (vUnit V C ⟶[V] ForgetEnrichment.to V (F.obj (a ⟶[V] b))))) ≫
        eTensorHom V a (vUnit V C) a (ForgetEnrichment.to V (F.obj (a ⟶[V] b))) ≫
        eHomCast V (tensor_vUnit V a) rfl ≫
        postCompHom V a
          (ForgetEnrichment.homTo V (X := ForgetEnrichment.of V a ⊗ F.obj (a ⟶[V] b))
            (evalMor adj a b)) =
      𝟙 (a ⟶[V] b) :=
  simplify_eId_unit_evalMor_traceUnit adj a b

omit [LeftRigidVMonoidal V C] in
private lemma whiskerLeft_eComp_postCompHom {a b d c : C} {Y : V}
    (g : Y ⟶ (b ⟶[V] d)) (h : 𝟙_ V ⟶ (d ⟶[V] c)) :
    ((a ⟶[V] b) ◁ g) ≫ eComp V a b d ≫ postCompHom V a h =
      ((a ⟶[V] b) ◁ (g ≫ postCompHom V b h)) ≫ eComp V a b c := by
  rw [postCompHom_def, postCompHom_def]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  congr 1
  rw [rightUnitor_inv_naturality_assoc]
  slice_lhs 2 3 => rw [← whisker_exchange]
  simp only [Category.assoc]
  rw [rightUnitor_tensor_inv_assoc, ← associator_inv_naturality_right_assoc,
    ← e_assoc', Iso.inv_hom_id_assoc]

private lemma whiskerLeft_traceUnit_eTensorHom_postComp_evalMor {F : V ⥤ ForgetEnrichment V C}
    (adj : F ⊣ traceFunctor V C) (a b c : C) :
    ((a ⟶[V] b) ◁ traceUnit adj (b ⟶[V] c)) ≫
        eTensorHom V a (vUnit V C) b (ForgetEnrichment.to V (F.obj (b ⟶[V] c))) ≫
        eHomCast V (tensor_vUnit V a) rfl ≫
        postCompHom V a
          (ForgetEnrichment.homTo V (X := ForgetEnrichment.of V b ⊗ F.obj (b ⟶[V] c))
            (evalMor adj b c)) =
      eComp V a b c := by
  dsimp only [forgetEnrichment_to_tensorObj, to_of]
  let x := ForgetEnrichment.to V (F.obj (b ⟶[V] c))
  let η : (b ⟶[V] c) ⟶ (vUnit V C ⟶[V] x) := traceUnit adj (b ⟶[V] c)
  have hidL : 𝟙 (a ⟶[V] b) =
      (ρ_ (a ⟶[V] b)).inv ≫ ((a ⟶[V] b) ◁ eId V b) ≫ eComp V a b b :=
    (e_comp_id V a b).symm
  have hidR : η = (λ_ (b ⟶[V] c)).inv ≫ (eId V (vUnit V C) ⊗ₘ η) ≫
      eComp V (vUnit V C) (vUnit V C) x := by
    conv_lhs =>
      rw [← Category.comp_id η, ← e_id_comp V (vUnit V C) x, leftUnitor_inv_naturality_assoc,
        ← tensorHom_def'_assoc]
  have htensor : ((a ⟶[V] b) ◁ η) =
      ((ρ_ (a ⟶[V] b)).inv ⊗ₘ (λ_ (b ⟶[V] c)).inv) ≫
        (((a ⟶[V] b) ◁ eId V b) ⊗ₘ (eId V (vUnit V C) ⊗ₘ η)) ≫
        (eComp V a b b ⊗ₘ eComp V (vUnit V C) (vUnit V C) x) := by
    conv_lhs =>
      rw [← id_tensorHom]
      rw [hidL, hidR]
      simp only [← tensorHom_comp_tensorHom]
  have hδ : (((a ⟶[V] b) ◁ eId V b) ⊗ₘ (eId V (vUnit V C) ⊗ₘ η)) ≫
        tensorδ (a ⟶[V] b) (vUnit V C ⟶[V] vUnit V C) (b ⟶[V] b) (vUnit V C ⟶[V] x) =
      tensorδ (a ⟶[V] b) (𝟙_ V) (𝟙_ V) (b ⟶[V] c) ≫
        (((a ⟶[V] b) ◁ eId V (vUnit V C)) ⊗ₘ (eId V b ⊗ₘ η)) := by
    have hn := congrArg (tensorδ (a ⟶[V] b) (𝟙_ V) (𝟙_ V) (b ⟶[V] c) ≫ · ≫
        tensorδ (a ⟶[V] b) (vUnit V C ⟶[V] vUnit V C) (b ⟶[V] b) (vUnit V C ⟶[V] x))
      (tensorμ_natural (𝟙 (a ⟶[V] b)) (eId V (vUnit V C)) (eId V b) η)
    simp only [Category.assoc, tensorδ_tensorμ_assoc, tensorμ_tensorδ, Category.comp_id,
      MonoidalCategory.id_tensorHom] at hn
    exact hn.symm
  have hunitδ : ((ρ_ (a ⟶[V] b)).inv ⊗ₘ (λ_ (b ⟶[V] c)).inv) ≫
      tensorδ (a ⟶[V] b) (𝟙_ V) (𝟙_ V) (b ⟶[V] c) =
      (ρ_ (a ⟶[V] b)).inv ⊗ₘ (λ_ (b ⟶[V] c)).inv := by
    dsimp [tensorδ]
    simp only [braiding_inv_tensorUnit_left]
    monoidal
  rw [htensor]
  simp only [Category.assoc]
  slice_lhs 3 4 =>
    rw [e_braided_interchange_symm V a b b (vUnit V C) (vUnit V C) x]
  slice_lhs 2 3 => rw [hδ]
  slice_lhs 1 2 => rw [hunitδ]
  simp only [Category.assoc]
  slice_lhs 1 3 =>
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, e_right_unitality,
      ← Category.assoc ((λ_ (b ⟶[V] c)).inv),
      ← Category.id_comp (eHomCast V (tensor_vUnit V a).symm (tensor_vUnit V b).symm),
      ← tensorHom_comp_tensorHom, id_tensorHom]
  have hec : (eHomCast V (tensor_vUnit V a).symm (tensor_vUnit V b).symm ⊗ₘ
        eTensorHom V b (vUnit V C) b x) ≫
      eComp V (vTensor V a (vUnit V C)) (vTensor V b (vUnit V C)) (vTensor V b x) =
      ((a ⟶[V] b) ◁ (eTensorHom V b (vUnit V C) b x ≫ eHomCast V (tensor_vUnit V b) rfl)) ≫
        eComp V a b (vTensor V b x) ≫ eHomCast V (tensor_vUnit V a).symm rfl := by
    have hsplit : eTensorHom V b (vUnit V C) b x =
        (eTensorHom V b (vUnit V C) b x ≫ eHomCast V (tensor_vUnit V b) rfl) ≫
          eHomCast V (tensor_vUnit V b).symm rfl := by
      simp [Category.assoc, eHomCast_trans]
    conv_lhs => rw [hsplit, ← Category.id_comp (eHomCast V (tensor_vUnit V a).symm
      (tensor_vUnit V b).symm), ← tensorHom_comp_tensorHom, Category.assoc,
      ← eComp_comp_eHomCast V (tensor_vUnit V a).symm (tensor_vUnit V b).symm rfl,
      id_tensorHom]
  slice_lhs 2 3 => rw [hec]
  simp only [Category.assoc, eHomCast_trans, eHomCast_rfl, Category.id_comp]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_eComp_postCompHom]
  have hsimp : (((λ_ (b ⟶[V] c)).inv ≫ (eId V b ⊗ₘ η)) ≫
      eTensorHom V b (vUnit V C) b x ≫ eHomCast V (tensor_vUnit V b) rfl) ≫
      postCompHom V b
        (ForgetEnrichment.homTo V (X := ForgetEnrichment.of V b ⊗ F.obj (b ⟶[V] c))
          (evalMor adj b c)) = 𝟙 (b ⟶[V] c) := by
    simp only [Category.assoc]
    exact simplify_eId_unit_evalMor_traceUnit adj b c
  rw [hsimp, MonoidalCategory.whiskerLeft_id, Category.id_comp]

private lemma whiskerLeft_unit_eTensorHom_postComp_evalMor {F : V ⥤ ForgetEnrichment V C}
    (adj : F ⊣ traceFunctor V C) (a b c : C) :
    ((a ⟶[V] b) ◁
        (adj.unit.app (b ⟶[V] c) :
          (b ⟶[V] c) ⟶ (vUnit V C ⟶[V] ForgetEnrichment.to V (F.obj (b ⟶[V] c))))) ≫
        eTensorHom V a (vUnit V C) b (ForgetEnrichment.to V (F.obj (b ⟶[V] c))) ≫
        eHomCast V (tensor_vUnit V a) rfl ≫
        postCompHom V a
          (ForgetEnrichment.homTo V (X := ForgetEnrichment.of V b ⊗ F.obj (b ⟶[V] c))
            (evalMor adj b c)) =
      eComp V a b c :=
  whiskerLeft_traceUnit_eTensorHom_postComp_evalMor adj a b c

omit [LeftRigidVMonoidal V C] in
private lemma homTo_comp_unitComp {X Y Z : ForgetEnrichment V C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ForgetEnrichment.homTo V (f ≫ g) =
      unitComp V (ForgetEnrichment.homTo V f) (ForgetEnrichment.homTo V g) := by
  rw [ForgetEnrichment.homTo_comp, unitComp_def, Category.assoc]

omit [LeftRigidVMonoidal V C] in
private lemma homTo_eqToHom' {X Y : ForgetEnrichment V C} (h : X = Y) :
    ForgetEnrichment.homTo V (eqToHom h) =
      eId V (ForgetEnrichment.to V X) ≫ eHomCast V rfl (congrArg (ForgetEnrichment.to V) h) := by
  subst h; simp

omit [LeftRigidVMonoidal V C] in
private lemma whiskerLeft_eHomCast_eTensorHom {u₁ u₂ u₂' a c : C} (hu : u₂ = u₂') :
    ((u₁ ⟶[V] a) ◁ eHomCast V hu rfl) ≫ eTensorHom V u₁ u₂' a c =
      eTensorHom V u₁ u₂ a c ≫ eHomCast V (congrArg (vTensor V u₁) hu) rfl := by
  subst hu; simp

omit [LeftRigidVMonoidal V C] in
private lemma whiskerRight_eHomCast_eTensorHom {u₁ u₁' u₂ a c : C} (hu : u₁ = u₁') :
    (eHomCast V hu rfl ▷ (u₂ ⟶[V] c)) ≫ eTensorHom V u₁' u₂ a c =
      eTensorHom V u₁ u₂ a c ≫ eHomCast V (congrArg (vTensor V · u₂) hu) rfl := by
  subst hu; simp

/-- Proposition 4.9 (`enriched.tex:1896-1916`, Appendix B
`enriched.tex:4989-5217`): the mate under `homAdjunction adj a` of the composite of two
evaluation morphisms via `Functor.OplaxMonoidal.δ F` is the enriched composition `eComp V a b c`. -/
theorem homAdjunction_homEquiv_comp_evalMor {F : V ⥤ ForgetEnrichment V C}
    (adj : F ⊣ traceFunctor V C) [F.OplaxMonoidal] [adj.IsMonoidal] (a b c : C) :
    (homAdjunction adj a).homEquiv ((a ⟶[V] b) ⊗ (b ⟶[V] c)) (ForgetEnrichment.of V c)
        ((ForgetEnrichment.of V a ◁
            Functor.OplaxMonoidal.δ F (a ⟶[V] b) (b ⟶[V] c)) ≫
          (α_ (ForgetEnrichment.of V a) (F.obj (a ⟶[V] b)) (F.obj (b ⟶[V] c))).inv ≫
          (evalMor adj a b ▷ F.obj (b ⟶[V] c)) ≫ evalMor adj b c) =
      eComp V a b c := by
  let u := (a ⟶[V] b)
  let v := (b ⟶[V] c)
  let x := ForgetEnrichment.to V (F.obj u)
  let y := ForgetEnrichment.to V (F.obj v)
  let z := ForgetEnrichment.to V (F.obj (u ⊗ v))
  let g₁ : ForgetEnrichment.of V a ⊗ F.obj (u ⊗ v) ⟶
      ForgetEnrichment.of V a ⊗ (F.obj u ⊗ F.obj v) :=
    ForgetEnrichment.of V a ◁ Functor.OplaxMonoidal.δ F u v
  let g₂ : ForgetEnrichment.of V a ⊗ (F.obj u ⊗ F.obj v) ⟶ ForgetEnrichment.of V c :=
    (α_ (ForgetEnrichment.of V a) (F.obj u) (F.obj v)).inv ≫
      (evalMor adj a b ▷ F.obj v) ≫ evalMor adj b c
  refine ((mate_comp (homAdjunction adj a) g₁ g₂).trans
    (congrArg ((homAdjunction adj a).homEquiv _ _ g₁ ≫ ·) (homFromFunctor_map V a g₂))).trans ?_
  have htr := congrArg (· ≫ postCompHom V a (ForgetEnrichment.homTo V g₂))
    (homAdjunction_homEquiv_traceUnit adj a g₁)
  refine htr.trans ?_
  have h1w : ForgetEnrichment.homTo V g₁ =
      unitTensor V (eId V a) (ForgetEnrichment.homTo V (Functor.OplaxMonoidal.δ F u v)) :=
    homTo_whiskerLeft V (ForgetEnrichment.of V a) (Functor.OplaxMonoidal.δ F u v)
  rw [h1w]
  simp only [Category.assoc]
  have hδ : traceUnit adj (u ⊗ v) ≫
        postCompHom V (vUnit V C) (ForgetEnrichment.homTo V (Functor.OplaxMonoidal.δ F u v)) =
      (traceUnit adj u ⊗ₘ traceUnit adj v) ≫
        eTensorHom V (vUnit V C) (vUnit V C) x y ≫
        eHomCast V (vUnit_tensor V (vUnit V C)) rfl := by
    have ha := (Adjunction.homEquiv_unit adj (u ⊗ v) (F.obj u ⊗ F.obj v)
      (Functor.OplaxMonoidal.δ F u v)).symm
    have hb : adj.homEquiv (u ⊗ v) (F.obj u ⊗ F.obj v) (Functor.OplaxMonoidal.δ F u v) =
        (traceUnit adj u ⊗ₘ traceUnit adj v) ≫
          eTensorHom V (vUnit V C) (vUnit V C) x y ≫
          eHomCast V (vUnit_tensor V (vUnit V C)) rfl := by
      rw [traceAdj_oplax_δ_eq adj u v, Equiv.apply_symm_apply]; rfl
    exact (ha.trans hb)
  have h1 : (λ_ (u ⊗ v)).inv ≫
        (eId V a ⊗ₘ traceUnit adj (u ⊗ v)) ≫
        eTensorHom V a (vUnit V C) a z ≫
        eHomCast V (tensor_vUnit V a) rfl ≫
        postCompHom V a
          (unitTensor V (eId V a) (ForgetEnrichment.homTo V (Functor.OplaxMonoidal.δ F u v))) =
      (((λ_ u).inv ≫ (eId V a ⊗ₘ traceUnit adj u)) ⊗ₘ traceUnit adj v) ≫
        (eTensorHom V a (vUnit V C) a x ▷ (vUnit V C ⟶[V] y)) ≫
        eTensorHom V (vTensor V a (vUnit V C)) (vUnit V C) (vTensor V a x) y ≫
        eHomCast V (congrArg (vTensor V · (vUnit V C)) (tensor_vUnit V a))
          (vTensor_assoc V a x y) ≫
        eHomCast V (tensor_vUnit V a) rfl := by
    have h1a : eTensorHom V a (vUnit V C) a z ≫
          eHomCast V (tensor_vUnit V a) rfl ≫
          postCompHom V a
            (unitTensor V (eId V a) (ForgetEnrichment.homTo V (Functor.OplaxMonoidal.δ F u v))) =
        ((a ⟶[V] a) ◁
            postCompHom V (vUnit V C) (ForgetEnrichment.homTo V (Functor.OplaxMonoidal.δ F u v))) ≫
          eTensorHom V a (vUnit V C) a (vTensor V x y) ≫
          eHomCast V (tensor_vUnit V a) rfl := by
      dsimp only [forgetEnrichment_to_tensorObj, to_of]
      rw [eHomCast_dom_postCompHom' (tensor_vUnit V a) _,
        ← whiskerLeft_postCompHom_eTensorHom'_assoc]
    slice_lhs 3 5 => rw [h1a]
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, hδ]
    have hsplit : (eId V a ⊗ₘ
          ((traceUnit adj u ⊗ₘ traceUnit adj v) ≫
            eTensorHom V (vUnit V C) (vUnit V C) x y ≫
            eHomCast V (vUnit_tensor V (vUnit V C)) rfl)) =
        (eId V a ⊗ₘ (traceUnit adj u ⊗ₘ traceUnit adj v)) ≫
          ((a ⟶[V] a) ◁ eTensorHom V (vUnit V C) (vUnit V C) x y) ≫
          ((a ⟶[V] a) ◁ eHomCast V (vUnit_tensor V (vUnit V C)) rfl) := by
      rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
        ← tensorHom_def_assoc]
    rw [hsplit]
    simp only [Category.assoc]
    slice_lhs 4 5 => rw [whiskerLeft_eHomCast_eTensorHom (vUnit_tensor V (vUnit V C))]
    slice_lhs 3 4 =>
      rw [← Category.id_comp ((a ⟶[V] a) ◁ eTensorHom V (vUnit V C) (vUnit V C) x y),
        ← Iso.inv_hom_id (α_ (a ⟶[V] a) (vUnit V C ⟶[V] x) (vUnit V C ⟶[V] y))]
    simp only [Category.assoc]
    slice_lhs 4 6 => rw [← e_tensor_assoc_hom]
    simp only [Category.assoc]
    slice_lhs 2 3 => rw [associator_inv_naturality]
    simp only [Category.assoc]
    have hl' : (λ_ (u ⊗ v)).inv ≫ (α_ (𝟙_ V) u v).inv = ((λ_ u).inv ▷ v) := by monoidal
    slice_lhs 1 2 => rw [hl']
    simp only [Category.assoc]
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
      eHomCast_trans, eHomCast_trans]
    symm
    simp only [eHomCast_trans]
  slice_lhs 1 5 => rw [h1]
  have hg2 : postCompHom V a (ForgetEnrichment.homTo V g₂) =
      eHomCast V rfl (vTensor_assoc V a x y).symm ≫
        postCompHom V a
          (unitTensor V
            (ForgetEnrichment.homTo V (X := ForgetEnrichment.of V a ⊗ F.obj u) (evalMor adj a b))
            (eId V y)) ≫
        postCompHom V a
          (ForgetEnrichment.homTo V (X := ForgetEnrichment.of V b ⊗ F.obj v)
            (evalMor adj b c)) := by
    dsimp only [g₂]
    rw [homTo_comp_unitComp, homTo_comp_unitComp, ← postCompHom_comp, ← postCompHom_comp]
    congr 1
    rw [IsStrictMonoidal.associator_inv_eq, homTo_eqToHom']
    dsimp only [forgetEnrichment_to_tensorObj, to_of]
    rw [postCompHom_eHomCast_cod', postCompHom_eId, Category.id_comp]
  rw [hg2]
  simp only [Category.assoc]
  have he456 :
      eHomCast V (congrArg (vTensor V · (vUnit V C)) (tensor_vUnit V a)) (vTensor_assoc V a x y) ≫
        eHomCast V (tensor_vUnit V a) rfl ≫
        eHomCast V rfl (vTensor_assoc V a x y).symm =
      eHomCast V (congrArg (vTensor V · (vUnit V C)) (tensor_vUnit V a)) rfl ≫
        eHomCast V (tensor_vUnit V a) rfl := by
    simp [eHomCast_trans]
  slice_lhs 4 6 => rw [he456]
  simp only [Category.assoc]
  slice_lhs 3 4 => rw [← whiskerRight_eHomCast_eTensorHom (tensor_vUnit V a)]
  simp only [Category.assoc]
  slice_lhs 4 6 =>
    rw [eHomCast_dom_postCompHom' (tensor_vUnit V a) _,
      ← postCompHom_whiskerRight_eTensorHom'_assoc]
  simp only [Category.assoc]
  rw [tensorHom_def']
  simp only [Category.assoc]
  slice_lhs 2 5 =>
    rw [← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight, Category.assoc,
      simplify_eId_unit_evalMor_traceUnit adj a b, id_whiskerRight]
  simp only [Category.id_comp]
  dsimp only [to_of]
  simp only [Category.assoc]
  exact whiskerLeft_traceUnit_eTensorHom_postComp_evalMor adj a b c

/-- Inverse mate version of Proposition 4.9: the inverse mate of `eComp V a b c` under
`homAdjunction adj a` equals
`(of V a ◁ δ F _ _) ≫ (α_ ...).inv ≫ (evalMor adj a b ▷ _) ≫ evalMor adj b c`. -/
theorem homAdjunction_homEquiv_symm_eComp {F : V ⥤ ForgetEnrichment V C}
    (adj : F ⊣ traceFunctor V C) [F.OplaxMonoidal] [adj.IsMonoidal] (a b c : C) :
    ((homAdjunction adj a).homEquiv ((a ⟶[V] b) ⊗ (b ⟶[V] c)) (ForgetEnrichment.of V c)).symm
        (eComp V a b c) =
      (ForgetEnrichment.of V a ◁ Functor.OplaxMonoidal.δ F (a ⟶[V] b) (b ⟶[V] c)) ≫
        (α_ (ForgetEnrichment.of V a) (F.obj (a ⟶[V] b)) (F.obj (b ⟶[V] c))).inv ≫
        (evalMor adj a b ▷ F.obj (b ⟶[V] c)) ≫
        evalMor adj b c :=
  ((homAdjunction adj a).homEquiv _ _).symm_apply_eq.mpr
    (homAdjunction_homEquiv_comp_evalMor adj a b c).symm

/-- Lemma 4.10 (`enriched.tex:1920-2020`):
the inverse mate of `(f' ⊗ₘ g') ≫ eComp V a b c` under `homAdjunction adj a` equals
`(of V a ◁ δ F u v) ≫ (α_ (of V a) (F.obj u) (F.obj v)).inv ≫ (f ▷ F.obj v) ≫ g`,
where `f'` and `g'` are the mates of `f` and `g`. -/
theorem adjunction_compatibility_comp {F : V ⥤ ForgetEnrichment V C}
    (adj : F ⊣ traceFunctor V C) [F.OplaxMonoidal] [adj.IsMonoidal]
    {a b c : C} {u v : V} (f : ForgetEnrichment.of V a ⊗ F.obj u ⟶ ForgetEnrichment.of V b)
    (g : ForgetEnrichment.of V b ⊗ F.obj v ⟶ ForgetEnrichment.of V c) :
    ((homAdjunction adj a).homEquiv (u ⊗ v) (ForgetEnrichment.of V c)).symm
        ((((homAdjunction adj a).homEquiv u (ForgetEnrichment.of V b) f) ⊗ₘ
            ((homAdjunction adj b).homEquiv v (ForgetEnrichment.of V c) g)) ≫
          eComp V a b c) =
      (ForgetEnrichment.of V a ◁ Functor.OplaxMonoidal.δ F u v) ≫
        (α_ (ForgetEnrichment.of V a) (F.obj u) (F.obj v)).inv ≫
        (f ▷ F.obj v) ≫ g := by
  let f' : u ⟶ (a ⟶[V] b) := (homAdjunction adj a).homEquiv u (ForgetEnrichment.of V b) f
  let g' : v ⟶ (b ⟶[V] c) := (homAdjunction adj b).homEquiv v (ForgetEnrichment.of V c) g
  have hf : (ForgetEnrichment.of V a ◁ F.map f') ≫ evalMor adj a b = f := by
    have h := mate_symm_eq_map_comp_mate_id (homAdjunction adj a) (b := ForgetEnrichment.of V b)
      ((homAdjunction adj a).homEquiv u (ForgetEnrichment.of V b) f)
    have h1 := ((homAdjunction adj a).homEquiv u (ForgetEnrichment.of V b)).symm_apply_apply f
    have h2 : ((homAdjunction adj a).homEquiv ((homFromFunctor V a).obj (ForgetEnrichment.of V b))
        (ForgetEnrichment.of V b)).symm (𝟙 ((homFromFunctor V a).obj (ForgetEnrichment.of V b))) =
        evalMor adj a b :=
      Adjunction.homEquiv_symm_id (homAdjunction adj a) (ForgetEnrichment.of V b)
    exact (congrArg ((ForgetEnrichment.of V a ◁ F.map f') ≫ ·) h2.symm).trans
      (h.symm.trans h1)
  have hg : (ForgetEnrichment.of V b ◁ F.map g') ≫ evalMor adj b c = g := by
    have h := mate_symm_eq_map_comp_mate_id (homAdjunction adj b) (b := ForgetEnrichment.of V c)
      ((homAdjunction adj b).homEquiv v (ForgetEnrichment.of V c) g)
    have h1 := ((homAdjunction adj b).homEquiv v (ForgetEnrichment.of V c)).symm_apply_apply g
    have h2 : ((homAdjunction adj b).homEquiv ((homFromFunctor V b).obj (ForgetEnrichment.of V c))
        (ForgetEnrichment.of V c)).symm (𝟙 ((homFromFunctor V b).obj (ForgetEnrichment.of V c))) =
        evalMor adj b c :=
      Adjunction.homEquiv_symm_id (homAdjunction adj b) (ForgetEnrichment.of V c)
    exact (congrArg ((ForgetEnrichment.of V b ◁ F.map g') ≫ ·) h2.symm).trans
      (h.symm.trans h1)
  refine (mate_symm_comp (homAdjunction adj a) (c := ForgetEnrichment.of V c)
    (f' ⊗ₘ g') (eComp V a b c)).trans ?_
  change (ForgetEnrichment.of V a ◁ F.map (f' ⊗ₘ g')) ≫
      ((homAdjunction adj a).homEquiv ((a ⟶[V] b) ⊗ (b ⟶[V] c)) (ForgetEnrichment.of V c)).symm
        (eComp V a b c) =
    (ForgetEnrichment.of V a ◁ Functor.OplaxMonoidal.δ F u v) ≫
      (α_ (ForgetEnrichment.of V a) (F.obj u) (F.obj v)).inv ≫ (f ▷ F.obj v) ≫ g
  rw [homAdjunction_homEquiv_symm_eComp,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← Functor.OplaxMonoidal.δ_natural,
    MonoidalCategory.whiskerLeft_comp_assoc]
  congr 1
  rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc]
  congr 1
  slice_lhs 2 3 => rw [whisker_exchange]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, hf, hg]

/-- Forward mate form of Lemma 4.10 (`enriched.tex:1920-2020`). -/
theorem homAdjunction_homEquiv_comp {F : V ⥤ ForgetEnrichment V C}
    (adj : F ⊣ traceFunctor V C) [F.OplaxMonoidal] [adj.IsMonoidal]
    {a b c : C} {u v : V} (f : ForgetEnrichment.of V a ⊗ F.obj u ⟶ ForgetEnrichment.of V b)
    (g : ForgetEnrichment.of V b ⊗ F.obj v ⟶ ForgetEnrichment.of V c) :
    (homAdjunction adj a).homEquiv (u ⊗ v) (ForgetEnrichment.of V c)
        ((ForgetEnrichment.of V a ◁ Functor.OplaxMonoidal.δ F u v) ≫
          (α_ (ForgetEnrichment.of V a) (F.obj u) (F.obj v)).inv ≫
          (f ▷ F.obj v) ≫ g) =
      (((homAdjunction adj a).homEquiv u (ForgetEnrichment.of V b) f) ⊗ₘ
          ((homAdjunction adj b).homEquiv v (ForgetEnrichment.of V c) g)) ≫
        eComp V a b c :=
  (((homAdjunction adj a).homEquiv (u ⊗ v) (ForgetEnrichment.of V c)).eq_symm_apply).mp
    (adjunction_compatibility_comp adj f g).symm

end Rigid

end ComputingMates

end Papers.arxiv_1701_00567
