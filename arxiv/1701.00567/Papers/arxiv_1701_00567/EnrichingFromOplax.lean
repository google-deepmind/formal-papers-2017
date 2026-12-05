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

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Papers.arxiv_1701_00567.StrictMonoidal
public import Papers.arxiv_1701_00567.BasicNotions
public import Papers.arxiv_1701_00567.RigidVMonoidal
public import Papers.arxiv_1701_00567.OplaxBraided
public import Papers.arxiv_1701_00567.OplaxBraidedLift

/-!
# Sections 6.1–6.2: Quotient Category $\mathcal{T} \dslash \mathcal{F}$ and Composition

Formalizes Sections 6.1–6.2 (`enriched.tex:2703-2995`) of Morrison and
Penneys (`arXiv:1701.00567v1`) under standard Lean axioms. The $\mathcal{V}$-monoidal and rigid
structures (Sections 6.3–6.5 through Lemma 6.10) follow in `EnrichingFromOplaxMonoidal.lean`.

Given a braided monoidal category $\mathcal{V}$, a rigid monoidal category $\mathcal{T}$, a
braided oplax monoidal functor $\mathcal{F}^Z : \mathcal{V} \to Z(\mathcal{T})$, and a right
adjoint $R$ to $\mathcal{F} := \mathcal{F}^Z \circ R_{\text{forget}}$, we construct the
$\mathcal{V}$-enriched category `QuotCat adj` ($\mathcal{T} \dslash \mathcal{F}$) without assuming
`[IsIso (Functor.OplaxMonoidal.η FZ)]`.

## Main declarations

- `Papers.arxiv_1701_00567.forgetF`, `Papers.arxiv_1701_00567.centerHalfBraiding`,
  `Papers.arxiv_1701_00567.forgetF_tensorμ`: the underlying oplax monoidal functor
  $\mathcal{F} : \mathcal{V} \to \mathcal{T}$ and its half-braiding isomorphisms.
- `Papers.arxiv_1701_00567.QuotCat`, `Papers.arxiv_1701_00567.quotLeftMul`,
  `Papers.arxiv_1701_00567.quotRightHom`, `Papers.arxiv_1701_00567.quotAdj`:
  the object type of $\mathcal{T} \dslash \mathcal{F}$ and Adjunction (6.1).
- `Papers.arxiv_1701_00567.quotUnit`, `Papers.arxiv_1701_00567.quotEvalMor`,
  `Papers.arxiv_1701_00567.quotComp`, and
  `Papers.arxiv_1701_00567.instEnrichedCategoryQuotCat`: identity, evaluation, composition,
  and the `EnrichedCategory V (QuotCat adj)` instance.

## Source correspondence

- `enriched.tex`, Sections 6.1–6.2 (`lines 2703–2995`,
  `arXiv:1701.00567v1`).

## Formalization notes

All constructions and proofs in Sections 6.1–6.2 work without assuming
`[IsIso (Functor.OplaxMonoidal.η FZ)]`.
-/

public section

namespace Papers.arxiv_1701_00567

open CategoryTheory MonoidalCategory BraidedCategory

universe w w' v u₁

/-! ### 1. Underlying Functor `forgetF` and Half-Braidings -/

section CenterHalfBraiding

variable {V : Type v} [Category.{w} V]
variable {T : Type u₁} [Category.{w'} T] [MonoidalCategory T]

/-- Underlying functor $\mathcal{F} : \mathcal{V} \to \mathcal{T}$ obtained by composing
`FZ : V ⥤ RevCenter T` with `RevCenter.forget T` (`enriched.tex:2707`). -/
@[expose] def forgetF (FZ : V ⥤ RevCenter T) : V ⥤ T :=
  FZ ⋙ RevCenter.forget T

theorem forgetF_eq_comp (FZ : V ⥤ RevCenter T) :
    forgetF FZ = FZ ⋙ RevCenter.forget T := rfl

@[simp]
theorem forgetF_obj (FZ : V ⥤ RevCenter T) (v : V) :
    (forgetF FZ).obj v = (FZ.obj v).toCenter.1 := rfl

@[simp]
theorem forgetF_map (FZ : V ⥤ RevCenter T) {u v : V} (g : u ⟶ v) :
    (forgetF FZ).map g = (FZ.map g).toHom.f := rfl

noncomputable instance instOplaxMonoidalForgetF [MonoidalCategory V] (FZ : V ⥤ RevCenter T)
    [FZ.OplaxMonoidal] : (forgetF FZ).OplaxMonoidal :=
  inferInstanceAs ((FZ ⋙ RevCenter.forget T).OplaxMonoidal)

theorem forgetF_η [MonoidalCategory V] (FZ : V ⥤ RevCenter T) [FZ.OplaxMonoidal] :
    Functor.OplaxMonoidal.η (forgetF FZ) = (Functor.OplaxMonoidal.η FZ).toHom.f := by
  change Functor.OplaxMonoidal.η (FZ ⋙ RevCenter.forget T) = _
  rw [Functor.OplaxMonoidal.comp_η, RevCenter.forget_map, RevCenter.forget_η]
  exact Category.comp_id _

theorem forgetF_δ [MonoidalCategory V] (FZ : V ⥤ RevCenter T) [FZ.OplaxMonoidal] (u v : V) :
    Functor.OplaxMonoidal.δ (forgetF FZ) u v = (Functor.OplaxMonoidal.δ FZ u v).toHom.f := by
  change Functor.OplaxMonoidal.δ (FZ ⋙ RevCenter.forget T) u v = _
  rw [Functor.OplaxMonoidal.comp_δ, RevCenter.forget_map, RevCenter.forget_δ]
  exact Category.comp_id _

/-- Half-braiding isomorphism $c \otimes \mathcal{F}(v) \cong \mathcal{F}(v) \otimes c$
induced by `(FZ.obj v).toCenter`. -/
def centerHalfBraiding (FZ : V ⥤ RevCenter T) (c : T) (v : V) :
    c ⊗ (forgetF FZ).obj v ≅ (forgetF FZ).obj v ⊗ c :=
  ((FZ.obj v).toCenter.2.β c).symm

theorem centerHalfBraiding_hom (FZ : V ⥤ RevCenter T) (c : T) (v : V) :
    (centerHalfBraiding FZ c v).hom = ((FZ.obj v).toCenter.2.β c).inv := by rfl

theorem centerHalfBraiding_inv (FZ : V ⥤ RevCenter T) (c : T) (v : V) :
    (centerHalfBraiding FZ c v).inv = ((FZ.obj v).toCenter.2.β c).hom := by rfl

@[reassoc]
theorem centerHalfBraiding_natural_obj (FZ : V ⥤ RevCenter T) {c₁ c₂ : T} (f : c₁ ⟶ c₂)
    (v : V) :
    (f ▷ (forgetF FZ).obj v) ≫ (centerHalfBraiding FZ c₂ v).hom =
      (centerHalfBraiding FZ c₁ v).hom ≫ ((forgetF FZ).obj v ◁ f) :=
  (FZ.obj v).toCenter.2.naturality_inv f

@[reassoc]
theorem centerHalfBraiding_natural_V (FZ : V ⥤ RevCenter T) (c : T) {u v : V} (g : u ⟶ v) :
    (c ◁ (forgetF FZ).map g) ≫ (centerHalfBraiding FZ c v).hom =
      (centerHalfBraiding FZ c u).hom ≫ ((forgetF FZ).map g ▷ c) := by
  have hcomm : ((forgetF FZ).map g ▷ c) ≫ (centerHalfBraiding FZ c v).inv =
      (centerHalfBraiding FZ c u).inv ≫ (c ◁ (forgetF FZ).map g) :=
    (FZ.map g).toHom.comm c
  rw [← cancel_epi (centerHalfBraiding FZ c u).inv, Iso.inv_hom_id_assoc,
    ← Category.assoc, ← hcomm, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem centerHalfBraiding_tensor_obj (FZ : V ⥤ RevCenter T) (c₁ c₂ : T) (v : V) :
    (centerHalfBraiding FZ (c₁ ⊗ c₂) v).hom =
      (α_ c₁ c₂ ((forgetF FZ).obj v)).hom ≫
        (c₁ ◁ (centerHalfBraiding FZ c₂ v).hom) ≫
        (α_ c₁ ((forgetF FZ).obj v) c₂).inv ≫
        ((centerHalfBraiding FZ c₁ v).hom ▷ c₂) ≫
        (α_ ((forgetF FZ).obj v) c₁ c₂).hom :=
  (FZ.obj v).toCenter.2.monoidal_inv c₁ c₂

theorem centerHalfBraiding_tensorUnit (FZ : V ⥤ RevCenter T) (v : V) :
    (centerHalfBraiding FZ (𝟙_ T) v).hom =
      (λ_ ((forgetF FZ).obj v)).hom ≫ (ρ_ ((forgetF FZ).obj v)).inv := by
  have hβ : (centerHalfBraiding FZ (𝟙_ T) v).inv =
      (ρ_ ((forgetF FZ).obj v)).hom ≫ (λ_ ((forgetF FZ).obj v)).inv :=
    HalfBraiding.β_tensorUnit_hom (FZ.obj v).toCenter.2
  rw [← cancel_epi (centerHalfBraiding FZ (𝟙_ T) v).inv, Iso.inv_hom_id, hβ]
  simp

@[reassoc]
theorem centerHalfBraiding_η [MonoidalCategory V] (FZ : V ⥤ RevCenter T) [FZ.OplaxMonoidal]
    (c : T) :
    (centerHalfBraiding FZ c (𝟙_ V)).hom ≫ (Functor.OplaxMonoidal.η (forgetF FZ) ▷ c) ≫
        (λ_ c).hom =
      (c ◁ Functor.OplaxMonoidal.η (forgetF FZ)) ≫ (ρ_ c).hom := by
  have hc : (Functor.OplaxMonoidal.η (forgetF FZ) ▷ c) ≫ ((λ_ c).hom ≫ (ρ_ c).inv) =
      (centerHalfBraiding FZ c (𝟙_ V)).inv ≫ (c ◁ Functor.OplaxMonoidal.η (forgetF FZ)) := by
    rw [forgetF_η]
    exact (Functor.OplaxMonoidal.η FZ).toHom.comm c
  rw [← cancel_mono (ρ_ c).inv, Category.assoc, Category.assoc, Category.assoc, hc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

@[reassoc]
theorem centerHalfBraiding_δ [MonoidalCategory V] (FZ : V ⥤ RevCenter T) [FZ.OplaxMonoidal]
    (c : T) (u v : V) :
    (centerHalfBraiding FZ c (u ⊗ v)).hom ≫ (Functor.OplaxMonoidal.δ (forgetF FZ) u v ▷ c) =
      (c ◁ Functor.OplaxMonoidal.δ (forgetF FZ) u v) ≫
        (α_ c ((forgetF FZ).obj u) ((forgetF FZ).obj v)).inv ≫
        ((centerHalfBraiding FZ c u).hom ▷ (forgetF FZ).obj v) ≫
        (α_ ((forgetF FZ).obj u) c ((forgetF FZ).obj v)).hom ≫
        ((forgetF FZ).obj u ◁ (centerHalfBraiding FZ c v).hom) ≫
        (α_ ((forgetF FZ).obj u) ((forgetF FZ).obj v) c).inv := by
  have hc : (Functor.OplaxMonoidal.δ (forgetF FZ) u v ▷ c) ≫
      (α_ ((forgetF FZ).obj u) ((forgetF FZ).obj v) c).hom ≫
      ((forgetF FZ).obj u ◁ (centerHalfBraiding FZ c v).inv) ≫
      (α_ ((forgetF FZ).obj u) c ((forgetF FZ).obj v)).inv ≫
      ((centerHalfBraiding FZ c u).inv ▷ (forgetF FZ).obj v) ≫
      (α_ c ((forgetF FZ).obj u) ((forgetF FZ).obj v)).hom =
      (centerHalfBraiding FZ c (u ⊗ v)).inv ≫
        (c ◁ Functor.OplaxMonoidal.δ (forgetF FZ) u v) := by
    rw [forgetF_δ]
    exact (Functor.OplaxMonoidal.δ FZ u v).toHom.comm c
  have h1 := congrArg (fun m ↦
    (centerHalfBraiding FZ c (u ⊗ v)).hom ≫ m ≫
      (α_ c ((forgetF FZ).obj u) ((forgetF FZ).obj v)).inv ≫
      ((centerHalfBraiding FZ c u).hom ▷ (forgetF FZ).obj v) ≫
      (α_ ((forgetF FZ).obj u) c ((forgetF FZ).obj v)).hom ≫
      ((forgetF FZ).obj u ◁ (centerHalfBraiding FZ c v).hom) ≫
      (α_ ((forgetF FZ).obj u) ((forgetF FZ).obj v) c).inv) hc
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at h1
  simp only [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.hom_inv_id, Category.comp_id] at h1
  exact h1

@[reassoc]
theorem oplax_braided_forgetF [MonoidalCategory V] [BraidedCategory V]
    (FZ : V ⥤ RevCenter T) [FZ.OplaxMonoidal] [FZ.OplaxBraided] (u v : V) :
    (forgetF FZ).map (β_ u v).hom ≫ Functor.OplaxMonoidal.δ (forgetF FZ) v u =
      Functor.OplaxMonoidal.δ (forgetF FZ) u v ≫
        (centerHalfBraiding FZ ((forgetF FZ).obj u) v).hom := by
  have h := congrArg (fun m ↦ m.toHom.f) (Functor.OplaxBraided.braided (F := FZ) u v)
  simp only [RevCenter.comp_toHom, RevCenter.braiding_hom_toHom, Center.comp_f,
    Center.braiding_inv_f'] at h
  rw [forgetF_map, forgetF_δ, forgetF_δ]
  exact h

/-- Compatibility of `forgetF FZ` with `tensorμ` and `centerHalfBraiding`. -/
theorem forgetF_tensorμ [MonoidalCategory V] [BraidedCategory V]
    (FZ : V ⥤ RevCenter T) [FZ.OplaxMonoidal] [FZ.OplaxBraided] (W X Y Z : V) :
    (forgetF FZ).map (tensorμ W X Y Z) ≫
        Functor.OplaxMonoidal.δ (forgetF FZ) (W ⊗ Y) (X ⊗ Z) ≫
        (Functor.OplaxMonoidal.δ (forgetF FZ) W Y ⊗ₘ
          Functor.OplaxMonoidal.δ (forgetF FZ) X Z) =
      Functor.OplaxMonoidal.δ (forgetF FZ) (W ⊗ X) (Y ⊗ Z) ≫
        (Functor.OplaxMonoidal.δ (forgetF FZ) W X ⊗ₘ
          Functor.OplaxMonoidal.δ (forgetF FZ) Y Z) ≫
        (α_ ((forgetF FZ).obj W) ((forgetF FZ).obj X)
          ((forgetF FZ).obj Y ⊗ (forgetF FZ).obj Z)).hom ≫
        ((forgetF FZ).obj W ◁
          (α_ ((forgetF FZ).obj X) ((forgetF FZ).obj Y) ((forgetF FZ).obj Z)).inv) ≫
        ((forgetF FZ).obj W ◁
          ((centerHalfBraiding FZ ((forgetF FZ).obj X) Y).hom ▷ (forgetF FZ).obj Z)) ≫
        ((forgetF FZ).obj W ◁
          (α_ ((forgetF FZ).obj Y) ((forgetF FZ).obj X) ((forgetF FZ).obj Z)).hom) ≫
        (α_ ((forgetF FZ).obj W) ((forgetF FZ).obj Y)
          ((forgetF FZ).obj X ⊗ (forgetF FZ).obj Z)).inv := by
  dsimp only [tensorμ]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [tensorHom_def (Functor.OplaxMonoidal.δ (forgetF FZ) W Y)
    (Functor.OplaxMonoidal.δ (forgetF FZ) X Z)]
  slice_lhs 5 7 => rw [← Functor.OplaxMonoidal.associativity_inv (forgetF FZ) W Y (X ⊗ Z)]
  slice_lhs 4 5 => rw [← Functor.OplaxMonoidal.δ_natural_right]
  slice_lhs 7 8 => rw [← associator_inv_naturality_right]
  slice_lhs 5 7 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← Functor.OplaxMonoidal.associativity (forgetF FZ) Y X Z, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp]
  slice_lhs 3 4 => rw [← Functor.OplaxMonoidal.δ_natural_right]
  slice_lhs 4 5 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← Functor.OplaxMonoidal.δ_natural_left,
      MonoidalCategory.whiskerLeft_comp]
  slice_lhs 5 6 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight, oplax_braided_forgetF,
      comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  slice_lhs 2 3 => rw [← Functor.OplaxMonoidal.δ_natural_right]
  slice_lhs 3 5 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← Functor.OplaxMonoidal.associativity_inv (forgetF FZ) X Y Z,
      MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
  slice_lhs 1 3 => rw [← Functor.OplaxMonoidal.associativity (forgetF FZ) W X (Y ⊗ Z)]
  slice_lhs 3 4 => rw [← associator_naturality_right]
  slice_lhs 2 3 => rw [← tensorHom_def]
  simp only [Category.assoc]

end CenterHalfBraiding

/-! ### 2. `QuotCat`, Adjunction (6.1), Units, and Evaluations -/

section QuotAdjunction

variable {V : Type v} [Category.{w} V]
variable {T : Type u₁} [Category.{w'} T] [MonoidalCategory T]
variable {R : T ⥤ V} {FZ : V ⥤ RevCenter T}

/-- The $\mathcal{V}$-enriched category $\mathcal{T} \dslash \mathcal{F}$ associated to
`FZ : V ⥤ RevCenter T` and an adjunction `adj : forgetF FZ ⊣ R` (`enriched.tex:2707, 2730`). -/
@[ext]
structure QuotCat (adj : forgetF FZ ⊣ R) : Type u₁ where
  of ::
  /-- The underlying object in `T`. -/
  «to» : T

namespace QuotCat

@[simp]
theorem to_of {adj : forgetF FZ ⊣ R} (x : T) : (QuotCat.of (adj := adj) x).to = x := rfl

@[simp]
theorem of_to {adj : forgetF FZ ⊣ R} (a : QuotCat adj) : QuotCat.of a.to = a := rfl

end QuotCat

variable [RigidCategory T]

/-- Left-multiplication functor $\mathcal{L}_a : \mathcal{V} \to \mathcal{T}$ sending
$v \mapsto a \otimes \mathcal{F}(v)$ (`enriched.tex:2731`). -/
@[expose] def quotLeftMul {adj : forgetF FZ ⊣ R} (FZ : V ⥤ RevCenter T) (a : QuotCat adj) :
    V ⥤ T :=
  forgetF FZ ⋙ tensorLeft a.to

/-- Right-hom functor $\bar{\mathcal{R}}_a : \mathcal{T} \to \mathcal{V}$ sending
$b \mapsto R(a^* \otimes b)$ (`enriched.tex:2732`). -/
@[expose] def quotRightHom {adj : forgetF FZ ⊣ R} (R : T ⥤ V) (a : QuotCat adj) : T ⥤ V :=
  tensorLeft (ᘁa.to : T) ⋙ R

omit [RigidCategory T] in
@[simp]
theorem quotLeftMul_obj {adj : forgetF FZ ⊣ R} (a : QuotCat adj) (v : V) :
    (quotLeftMul FZ a).obj v = a.to ⊗ (forgetF FZ).obj v := rfl

omit [RigidCategory T] in
@[simp]
theorem quotLeftMul_map {adj : forgetF FZ ⊣ R} (a : QuotCat adj) {u v : V} (g : u ⟶ v) :
    (quotLeftMul FZ a).map g = a.to ◁ (forgetF FZ).map g := rfl

@[simp]
theorem quotRightHom_obj {adj : forgetF FZ ⊣ R} (a : QuotCat adj) (b : T) :
    (quotRightHom R a).obj b = R.obj ((ᘁa.to : T) ⊗ b) := rfl

@[simp]
theorem quotRightHom_map {adj : forgetF FZ ⊣ R} (a : QuotCat adj) {b c : T} (f : b ⟶ c) :
    (quotRightHom R a).map f = R.map ((ᘁa.to : T) ◁ f) := rfl

/-- Adjunction (6.1) (`enriched.tex:2734-2752`):
$\mathcal{T}(a \mathcal{F}(v) \to b) \cong \mathcal{V}(v \to \bar{\mathcal{R}}_a(b))$. -/
def quotAdj (adj : forgetF FZ ⊣ R) (a : QuotCat adj) : quotLeftMul FZ a ⊣ quotRightHom R a :=
  adj.comp (tensorLeftAdjunction (ᘁa.to : T) a.to)

theorem quotAdj_homEquiv_apply (adj : forgetF FZ ⊣ R) (a : QuotCat adj) (v : V) (b : T)
    (f : a.to ⊗ (forgetF FZ).obj v ⟶ b) :
    (quotAdj adj a).homEquiv v b f =
      adj.homEquiv v ((ᘁa.to : T) ⊗ b)
        (tensorLeftHomEquiv ((forgetF FZ).obj v) (ᘁa.to : T) a.to b f) := by
  dsimp only [quotAdj, quotLeftMul, quotRightHom]
  rw [Adjunction.comp_homEquiv]
  dsimp only [Equiv.trans_apply]
  rw [tensorLeftAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

theorem quotAdj_homEquiv_symm_apply (adj : forgetF FZ ⊣ R) (a : QuotCat adj) (v : V) (b : T)
    (g : v ⟶ (quotRightHom R a).obj b) :
    ((quotAdj adj a).homEquiv v b).symm g =
      (tensorLeftHomEquiv ((forgetF FZ).obj v) (ᘁa.to : T) a.to b).symm
        ((adj.homEquiv v ((ᘁa.to : T) ⊗ b)).symm g) := by
  dsimp only [quotAdj, quotLeftMul, quotRightHom]
  rw [Adjunction.comp_homEquiv]
  dsimp only [Equiv.symm_trans_apply]
  rw [tensorLeftAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- Identity morphism $j_a : 1_{\mathcal{V}} \to \mathcal{T} \dslash \mathcal{F}(a \to a)$
(`enriched.tex:2799-2801`), defined as the mate of $(a \triangleleft \eta_{\mathcal{F}}) \circ
\rho_a$ without assuming `[IsIso (Functor.OplaxMonoidal.η FZ)]`. -/
noncomputable def quotUnit [MonoidalCategory V] [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R)
    (a : QuotCat adj) : 𝟙_ V ⟶ (quotRightHom R a).obj a.to :=
  (quotAdj adj a).homEquiv (𝟙_ V) a.to
    ((a.to ◁ Functor.OplaxMonoidal.η (forgetF FZ)) ≫ (ρ_ a.to).hom)

theorem quotUnit_def [MonoidalCategory V] [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R)
    (a : QuotCat adj) :
    quotUnit adj a = (quotAdj adj a).homEquiv (𝟙_ V) a.to
      ((a.to ◁ Functor.OplaxMonoidal.η (forgetF FZ)) ≫ (ρ_ a.to).hom) := by rfl

/-- Evaluation morphism $\bar{\varepsilon}_{a \to b} : a \otimes \mathcal{F}(\mathcal{T} \dslash
\mathcal{F}(a \to b)) \to b$ (`enriched.tex:2810-2813`), defined as
`(quotAdj adj a).counit.app b.to`. -/
def quotEvalMor (adj : forgetF FZ ⊣ R) (a b : QuotCat adj) :
    a.to ⊗ (forgetF FZ).obj ((quotRightHom R a).obj b.to) ⟶ b.to :=
  (quotAdj adj a).counit.app b.to

theorem quotEvalMor_def (adj : forgetF FZ ⊣ R) (a b : QuotCat adj) :
    quotEvalMor adj a b = (quotAdj adj a).counit.app b.to := by rfl

theorem quotAdj_homEquiv_symm_id (adj : forgetF FZ ⊣ R) (a b : QuotCat adj) :
    ((quotAdj adj a).homEquiv ((quotRightHom R a).obj b.to) b.to).symm
        (𝟙 ((quotRightHom R a).obj b.to)) =
      quotEvalMor adj a b :=
  (quotAdj adj a).homEquiv_symm_id b.to

theorem quotAdj_homEquiv_quotEvalMor (adj : forgetF FZ ⊣ R) (a b : QuotCat adj) :
    (quotAdj adj a).homEquiv ((quotRightHom R a).obj b.to) b.to (quotEvalMor adj a b) =
      𝟙 ((quotRightHom R a).obj b.to) := by
  rw [← quotAdj_homEquiv_symm_id adj a b]
  exact ((quotAdj adj a).homEquiv _ _).apply_symm_apply _

theorem quotAdj_homEquiv_quotUnit [MonoidalCategory V] [FZ.OplaxMonoidal]
    (adj : forgetF FZ ⊣ R) (a : QuotCat adj) :
    (quotAdj adj a).homEquiv (𝟙_ V) a.to
        ((a.to ◁ Functor.OplaxMonoidal.η (forgetF FZ)) ≫ (ρ_ a.to).hom) =
      quotUnit adj a := by rfl

theorem quotAdj_homEquiv_symm_eq (adj : forgetF FZ ⊣ R) (a b : QuotCat adj) {v : V}
    (f : v ⟶ (quotRightHom R a).obj b.to) :
    ((quotAdj adj a).homEquiv v b.to).symm f =
      (a.to ◁ (forgetF FZ).map f) ≫ quotEvalMor adj a b := by
  have h := (quotAdj adj a).homEquiv_naturality_left_symm f (𝟙 ((quotRightHom R a).obj b.to))
  rw [Category.comp_id, quotAdj_homEquiv_symm_id] at h
  exact h

@[reassoc (attr := simp)]
theorem quotAdj_homEquiv_symm_quotUnit [MonoidalCategory V] [FZ.OplaxMonoidal]
    (adj : forgetF FZ ⊣ R) (a : QuotCat adj) :
    (a.to ◁ (forgetF FZ).map (quotUnit adj a)) ≫ quotEvalMor adj a a =
      (a.to ◁ Functor.OplaxMonoidal.η (forgetF FZ)) ≫ (ρ_ a.to).hom := by
  rw [← quotAdj_homEquiv_symm_eq, quotUnit_def]
  exact ((quotAdj adj a).homEquiv (𝟙_ V) a.to).symm_apply_apply _

theorem quotHom_ext_of_mate (adj : forgetF FZ ⊣ R) (a b : QuotCat adj) {v : V}
    {f g : v ⟶ (quotRightHom R a).obj b.to}
    (h : (a.to ◁ (forgetF FZ).map f) ≫ quotEvalMor adj a b =
      (a.to ◁ (forgetF FZ).map g) ≫ quotEvalMor adj a b) : f = g :=
  ((quotAdj adj a).homEquiv v b.to).symm.injective
    (by
      change ((quotAdj adj a).homEquiv v b.to).symm f =
        ((quotAdj adj a).homEquiv v b.to).symm g
      rw [quotAdj_homEquiv_symm_eq, quotAdj_homEquiv_symm_eq]
      exact h)

theorem quotAdj_homEquiv_comp (adj : forgetF FZ ⊣ R) (a b c : QuotCat adj) {v : V}
    (f : a.to ⊗ (forgetF FZ).obj v ⟶ b.to) (g : b.to ⟶ c.to) :
    (quotAdj adj a).homEquiv v c.to (f ≫ g) =
      (quotAdj adj a).homEquiv v b.to f ≫ (quotRightHom R a).map g :=
  (quotAdj adj a).homEquiv_naturality_right f g

theorem quotAdj_homEquiv_symm_comp (adj : forgetF FZ ⊣ R) (a b : QuotCat adj) {u v : V}
    (f : u ⟶ v) (g : v ⟶ (quotRightHom R a).obj b.to) :
    (a.to ◁ (forgetF FZ).map (f ≫ g)) ≫ quotEvalMor adj a b =
      (a.to ◁ (forgetF FZ).map f) ≫ (a.to ◁ (forgetF FZ).map g) ≫ quotEvalMor adj a b := by
  rw [CategoryTheory.Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]

end QuotAdjunction

/-! ### 3. Composition and `EnrichedCategory` Structure on `QuotCat` -/

section QuotEnrichedCategory

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
variable {T : Type u₁} [Category.{w'} T] [MonoidalCategory T] [RigidCategory T]
variable {R : T ⥤ V} {FZ : V ⥤ RevCenter T}

/-- Composition morphism $(-\circ_{\mathcal{T} \dslash \mathcal{F}} -)$ on hom-objects of
`QuotCat adj` (`enriched.tex:2852-2875`). -/
noncomputable def quotComp [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R) (a b c : QuotCat adj) :
    (quotRightHom R a).obj b.to ⊗ (quotRightHom R b).obj c.to ⟶ (quotRightHom R a).obj c.to :=
  (quotAdj adj a).homEquiv
    ((quotRightHom R a).obj b.to ⊗ (quotRightHom R b).obj c.to) c.to
    ((a.to ◁ Functor.OplaxMonoidal.δ (forgetF FZ)
        ((quotRightHom R a).obj b.to) ((quotRightHom R b).obj c.to)) ≫
      (α_ a.to ((forgetF FZ).obj ((quotRightHom R a).obj b.to))
        ((forgetF FZ).obj ((quotRightHom R b).obj c.to))).inv ≫
      (quotEvalMor adj a b ▷ (forgetF FZ).obj ((quotRightHom R b).obj c.to)) ≫
      quotEvalMor adj b c)

theorem quotComp_def [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R) (a b c : QuotCat adj) :
    quotComp adj a b c =
      (quotAdj adj a).homEquiv
        ((quotRightHom R a).obj b.to ⊗ (quotRightHom R b).obj c.to) c.to
        ((a.to ◁ Functor.OplaxMonoidal.δ (forgetF FZ)
            ((quotRightHom R a).obj b.to) ((quotRightHom R b).obj c.to)) ≫
          (α_ a.to ((forgetF FZ).obj ((quotRightHom R a).obj b.to))
            ((forgetF FZ).obj ((quotRightHom R b).obj c.to))).inv ≫
          (quotEvalMor adj a b ▷ (forgetF FZ).obj ((quotRightHom R b).obj c.to)) ≫
          quotEvalMor adj b c) := by rfl

/-- Lemma 6.5 (`enriched.tex:2877-2894`): compatibility of `quotComp`
with `quotEvalMor`. -/
@[reassoc]
theorem quotComp_eval [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R) (a b c : QuotCat adj) :
    (a.to ◁ (forgetF FZ).map (quotComp adj a b c)) ≫ quotEvalMor adj a c =
      (a.to ◁ Functor.OplaxMonoidal.δ (forgetF FZ)
          ((quotRightHom R a).obj b.to) ((quotRightHom R b).obj c.to)) ≫
        (α_ a.to ((forgetF FZ).obj ((quotRightHom R a).obj b.to))
          ((forgetF FZ).obj ((quotRightHom R b).obj c.to))).inv ≫
        (quotEvalMor adj a b ▷ (forgetF FZ).obj ((quotRightHom R b).obj c.to)) ≫
        quotEvalMor adj b c := by
  rw [← quotAdj_homEquiv_symm_eq, quotComp_def]
  exact ((quotAdj adj a).homEquiv _ _).symm_apply_apply _

private lemma quotComp_mate_tensorHom [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R)
    {a b c : QuotCat adj} {u v : V}
    (f : u ⟶ (quotRightHom R a).obj b.to) (g : v ⟶ (quotRightHom R b).obj c.to) :
    (a.to ◁ (forgetF FZ).map ((f ⊗ₘ g) ≫ quotComp adj a b c)) ≫ quotEvalMor adj a c =
      (a.to ◁ Functor.OplaxMonoidal.δ (forgetF FZ) u v) ≫
        (α_ a.to ((forgetF FZ).obj u) ((forgetF FZ).obj v)).inv ≫
        (((a.to ◁ (forgetF FZ).map f) ≫ quotEvalMor adj a b) ▷ (forgetF FZ).obj v) ≫
        (b.to ◁ (forgetF FZ).map g) ≫ quotEvalMor adj b c := by
  rw [CategoryTheory.Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    quotComp_eval, ← MonoidalCategory.whiskerLeft_comp_assoc, ← Functor.OplaxMonoidal.δ_natural,
    MonoidalCategory.whiskerLeft_comp_assoc]
  congr 1
  rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc]
  congr 1
  slice_lhs 2 3 => rw [whisker_exchange]
  simp only [Category.assoc, comp_whiskerRight]

/-- Left unitality of composition `quotComp` with `quotUnit`. -/
@[reassoc]
theorem quotComp_id_left [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R) (a b : QuotCat adj) :
    (λ_ ((quotRightHom R a).obj b.to)).inv ≫
        (quotUnit adj a ▷ (quotRightHom R a).obj b.to) ≫ quotComp adj a a b =
      𝟙 ((quotRightHom R a).obj b.to) := by
  apply quotHom_ext_of_mate adj a b
  rw [CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    ← tensorHom_id (quotUnit adj a), quotAdj_homEquiv_symm_comp, quotComp_mate_tensorHom]
  simp only [quotAdj_homEquiv_symm_quotUnit, CategoryTheory.Functor.map_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, comp_whiskerRight, Category.assoc]
  slice_lhs 3 4 => rw [← associator_inv_naturality_middle]
  slice_lhs 1 3 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← Functor.OplaxMonoidal.left_unitality]
  simp only [Category.assoc]
  have htri : (a.to ◁ (λ_ ((forgetF FZ).obj ((quotRightHom R a).obj b.to))).inv) ≫
      (α_ a.to (𝟙_ T) ((forgetF FZ).obj ((quotRightHom R a).obj b.to))).inv ≫
      ((ρ_ a.to).hom ▷ (forgetF FZ).obj ((quotRightHom R a).obj b.to)) =
      𝟙 (a.to ⊗ (forgetF FZ).obj ((quotRightHom R a).obj b.to)) := by
    monoidal
  slice_lhs 1 3 => rw [htri]
  rw [Category.id_comp]

/-- Right unitality of composition `quotComp` with `quotUnit`. -/
@[reassoc]
theorem quotComp_id_right [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R) (a b : QuotCat adj) :
    (ρ_ ((quotRightHom R a).obj b.to)).inv ≫
        ((quotRightHom R a).obj b.to ◁ quotUnit adj b) ≫ quotComp adj a b b =
      𝟙 ((quotRightHom R a).obj b.to) := by
  apply quotHom_ext_of_mate adj a b
  rw [CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    ← id_tensorHom ((quotRightHom R a).obj b.to) (quotUnit adj b),
    quotAdj_homEquiv_symm_comp, quotComp_mate_tensorHom]
  simp only [quotAdj_homEquiv_symm_quotUnit, CategoryTheory.Functor.map_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  slice_lhs 4 5 => rw [← whisker_exchange]
  slice_lhs 5 6 => rw [rightUnitor_naturality]
  slice_lhs 3 4 => rw [← associator_inv_naturality_right]
  slice_lhs 1 3 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← Functor.OplaxMonoidal.right_unitality]
  simp only [Category.assoc]
  have htri : (a.to ◁ (ρ_ ((forgetF FZ).obj ((quotRightHom R a).obj b.to))).inv) ≫
      (α_ a.to ((forgetF FZ).obj ((quotRightHom R a).obj b.to)) (𝟙_ T)).inv ≫
      (ρ_ (a.to ⊗ (forgetF FZ).obj ((quotRightHom R a).obj b.to))).hom =
      𝟙 (a.to ⊗ (forgetF FZ).obj ((quotRightHom R a).obj b.to)) := by
    monoidal
  slice_lhs 1 3 => rw [htri]
  rw [Category.id_comp]

/-- Lemma 6.6 (`enriched.tex:2896-2994`): associativity of `quotComp`. -/
@[reassoc]
theorem quotComp_assoc [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R) (a b c d : QuotCat adj) :
    (α_ ((quotRightHom R a).obj b.to) ((quotRightHom R b).obj c.to)
          ((quotRightHom R c).obj d.to)).inv ≫
        (quotComp adj a b c ▷ (quotRightHom R c).obj d.to) ≫ quotComp adj a c d =
      ((quotRightHom R a).obj b.to ◁ quotComp adj b c d) ≫ quotComp adj a b d := by
  apply quotHom_ext_of_mate adj a d
  rw [← tensorHom_id (quotComp adj a b c) ((quotRightHom R c).obj d.to),
    ← id_tensorHom ((quotRightHom R a).obj b.to) (quotComp adj b c d),
    quotAdj_homEquiv_symm_comp, quotComp_mate_tensorHom, quotComp_mate_tensorHom]
  rw [quotComp_eval, quotComp_eval]
  simp only [CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, comp_whiskerRight, Category.assoc]
  slice_lhs 3 4 => rw [← associator_inv_naturality_middle]
  slice_lhs 1 3 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← Functor.OplaxMonoidal.associativity_inv, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  congr 1
  have hpent :
      ((a.to ◁ (α_ ((forgetF FZ).obj ((quotRightHom R a).obj b.to))
            ((forgetF FZ).obj ((quotRightHom R b).obj c.to))
            ((forgetF FZ).obj ((quotRightHom R c).obj d.to))).inv) ≫
        (α_ a.to ((forgetF FZ).obj ((quotRightHom R a).obj b.to) ⊗
            (forgetF FZ).obj ((quotRightHom R b).obj c.to))
          ((forgetF FZ).obj ((quotRightHom R c).obj d.to))).inv ≫
        (((α_ a.to ((forgetF FZ).obj ((quotRightHom R a).obj b.to))
            ((forgetF FZ).obj ((quotRightHom R b).obj c.to))).inv ▷
          (forgetF FZ).obj ((quotRightHom R c).obj d.to)))) =
      (α_ a.to ((forgetF FZ).obj ((quotRightHom R a).obj b.to))
          ((forgetF FZ).obj ((quotRightHom R b).obj c.to) ⊗
            (forgetF FZ).obj ((quotRightHom R c).obj d.to))).inv ≫
        ((α_ (a.to ⊗ (forgetF FZ).obj ((quotRightHom R a).obj b.to))
            ((forgetF FZ).obj ((quotRightHom R b).obj c.to))
            ((forgetF FZ).obj ((quotRightHom R c).obj d.to))).inv) := by
    monoidal
  slice_lhs 2 4 => rw [hpent]
  slice_lhs 1 2 => rw [associator_inv_naturality_right]
  simp only [Category.assoc]
  congr 1
  slice_lhs 2 3 => rw [← associator_inv_naturality_left]
  slice_lhs 1 2 => rw [whisker_exchange]
  simp only [Category.assoc]

/-- The `V`-enriched category structure on `QuotCat adj` ($\mathcal{T} \dslash \mathcal{F}$). -/
noncomputable instance instEnrichedCategoryQuotCat [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R) :
    EnrichedCategory V (QuotCat adj) where
  Hom a b := (quotRightHom R a).obj b.to
  id a := quotUnit adj a
  comp a b c := quotComp adj a b c
  id_comp a b := quotComp_id_left adj a b
  comp_id a b := quotComp_id_right adj a b
  assoc a b c d := quotComp_assoc adj a b c d

namespace QuotCat

theorem hom_def [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R) (a b : QuotCat adj) :
    (a ⟶[V] b) = R.obj ((ᘁa.to : T) ⊗ b.to) := by rfl

theorem eId_def [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R) (a : QuotCat adj) :
    eId V a = quotUnit adj a := by rfl

theorem eComp_def [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R) (a b c : QuotCat adj) :
    eComp V a b c = quotComp adj a b c := by rfl

end QuotCat

end QuotEnrichedCategory

end Papers.arxiv_1701_00567
