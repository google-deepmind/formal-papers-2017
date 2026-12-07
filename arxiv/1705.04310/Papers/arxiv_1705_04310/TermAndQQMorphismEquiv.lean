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

public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Groupoid
public import Papers.arxiv_1705_04310.Structures
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# Equivalence between Term-Structures and `q`-Morphism Structures

Formalization of the construction of compatible `q`-morphism structures from term-structures, the
inverse construction of compatible term-structures from `q`-morphism structures, the resulting
groupoid and quotient equivalences over a fixed object extension structure `X`, and the terminal
category example (Example 3.20), from Section 3.2 of Benedikt Ahrens, Peter LeFanu Lumsdaine, and
Vladimir Voevodsky, *Categorical structures for type theory in univalent foundations*
(`arXiv:1705.04310v2`, `ALV1-lmcs.tex`, 2018-09-08).

In Lean 4, propositional equality `Eq` is `Prop`-valued rather than univalent, so reconstructing
a term-structure from its compatible `q`-morphism structure yields a canonically isomorphic term
presheaf rather than a strictly equal one. Following the paper's categorical remark, we establish
that the groupoid `TermObj X` of term-structures over `X` has subsingleton hom-types and is
equivalent to `Discrete (QQMorphismStructure X)`, inducing a canonical bijection on isomorphism
classes `Quotient (termSetoid X) ≃ QQMorphismStructure X`.

## Main declarations

- **Construction of compatible `q`-morphism structures**:
  - `compatibleQQFromTerm`, `compatible_compatibleQQFromTerm`,
    `eq_compatibleQQFromTerm_of_compatible`.
- **Construction of compatible term-structures**:
  - `compatibleTermFromQQ`, `compatible_compatibleTermFromQQ`,
    `compatibleQQFromTerm_compatibleTermFromQQ`.
- **Fiberwise groupoid and quotient equivalences**:
  - `TermStructureIso`, `TermStructureIso.subsingleton`, `TermObj`, `termSetoid`.
  - `compatibleTermFromQQCompatibleQQFromTermIso`, `compatibleQQFromTerm_eq_iff_nonempty_iso`,
    `termGroupoidEquivQQMorphism`, `termQuotientEquivQQMorphism`,
    `termSigmaQuotientEquivQQMorphism`, `ObjExtTermIso`, `ObjExtTermObj`, `objExtTermSetoid`,
    `objExtTermGroupoidEquivObjExtQQ`, `objExtTermQuotientEquivObjExtQQ`.
- **Terminal category example (Example 3.20)**:
  - `terminalTy`, `terminalObjExt`, `terminalObjExt_eq_of_ty_eq`, `instUniqueObjExtTerminalTy`,
    `instUniqueQQMorphismTerminalObjExt`, `termStructureTerminalObjExtEquiv`,
    `nonempty_termEquivQQMorphism_terminalObjExt_iff`,
    `isEmpty_termEquivQQMorphism_terminalObjExt_of_distinct_singletons`.

## Source correspondence

Corresponds to `ALV1-lmcs.tex` (`arXiv:1705.04310v2`, 2018-09-08), Section 3.2 (lines 616–714):

- Problem 3.12 (`problem:term-to-compatible-qmor`) and Construction 3.13
  (`compatible_qq_from_term`):
  `compatibleQQFromTerm`, `compatible_compatibleQQFromTerm`,
  `eq_compatibleQQFromTerm_of_compatible`.
- Problem 3.14 (`problem:qmor-to-compatible-term`) and Construction 3.15
  (`compatible_term_from_qq`):
  `compatibleTermFromQQ`, `compatible_compatibleTermFromQQ`,
  `compatibleQQFromTerm_compatibleTermFromQQ`.
- Problem 3.16 (`problem:weq-term-qmor`) and Construction 3.17 (`construction:weq-term-qmor`,
  `weq_cwf'_sty'`):
  `TermStructureIso`, `compatibleTermFromQQCompatibleQQFromTermIso`,
  `compatibleQQFromTerm_eq_iff_nonempty_iso`, `termGroupoidEquivQQMorphism`,
  `termQuotientEquivQQMorphism`, `termSigmaQuotientEquivQQMorphism`,
  `objExtTermGroupoidEquivObjExtQQ`, `objExtTermQuotientEquivObjExtQQ`.
- Example 3.20 (`ex:no-bijec-in-zf`, lines 688–714):
  `terminalTy`, `terminalObjExt`, `terminalObjExt_eq_of_ty_eq`, `instUniqueObjExtTerminalTy`,
  `instUniqueQQMorphismTerminalObjExt`, `termStructureTerminalObjExtEquiv`,
  `nonempty_termEquivQQMorphism_terminalObjExt_iff`,
  `isEmpty_termEquivQQMorphism_terminalObjExt_of_distinct_singletons`.
-/

public section

namespace Papers.arxiv_1705_04310

open CategoryTheory Opposite

universe v u

section Helpers

variable {C : Type u} [Category.{v} C]

/-- Composition of two `compextcompare` hom-morphisms collapses to a single `compextcompare`. -/
@[reassoc]
lemma compextcompare_hom_comp_hom {ty : C → Type v} (ext : (Γ : C) → ty Γ → C)
    {Γ : C} {A B D : ty Γ} (e₁ : A = B) (e₂ : B = D) :
    (compextcompare ext e₁).hom ≫ (compextcompare ext e₂).hom =
      (compextcompare ext (e₁.trans e₂)).hom := by
  cases e₁
  cases e₂
  simp

@[reassoc]
private lemma compextcompare_hom_comp_inv {ty : C → Type v} (ext : (Γ : C) → ty Γ → C)
    {Γ : C} {A B : ty Γ} (e : A = B) :
    (compextcompare ext e).hom ≫ (compextcompare ext e).inv = 𝟙 (ext Γ A) := by
  cases e
  simp

@[reassoc]
private lemma compextcompare_inv_comp_hom {ty : C → Type v} (ext : (Γ : C) → ty Γ → C)
    {Γ : C} {A B : ty Γ} (e : A = B) :
    (compextcompare ext e).inv ≫ (compextcompare ext e).hom = 𝟙 (ext Γ B) := by
  cases e
  simp

private lemma compextcompare_inv_eq_symm_hom {ty : C → Type v} (ext : (Γ : C) → ty Γ → C)
    {Γ : C} {A B : ty Γ} (e : A = B) :
    (compextcompare ext e).inv = (compextcompare ext e.symm).hom := by
  cases e
  rfl

private lemma te_compextcompare {X : ObjExtStructure C} (Y : TermStructure X)
    {Γ : C} {A B : X.ty.obj (op Γ)} (e : A = B) :
    Y.tm.map (compextcompare X.ext e).hom.op (Y.te B) = Y.te A := by
  cases e
  simp

/-- Congruence of `Z.q f A` along an equality `f₁ = f₂` of base morphisms. -/
lemma q_congr_arg {X : ObjExtStructure C} (Z : QQMorphismStructure X)
    {Γ' Γ : C} {f₁ f₂ : Γ' ⟶ Γ} (h : f₁ = f₂) (A : X.ty.obj (op Γ)) :
    (compextcompare X.ext (by rw [h])).hom ≫ Z.q f₂ A = Z.q f₁ A := by
  subst h
  exact Category.id_comp (Z.q f₁ A)

/-- Two natural transformations out of `Y.tm` are equal whenever they agree on every generic
variable term `Y.te A`. -/
lemma natTrans_from_term_eq_of_app_te {X : ObjExtStructure C}
    (Y : TermStructure X) {F : Cᵒᵖ ⥤ Type v} {α β : Y.tm ⟶ F}
    (h : ∀ {Γ : C} (A : X.ty.obj (op Γ)),
      α.app (op (X.ext Γ A)) (Y.te A) = β.app (op (X.ext Γ A)) (Y.te A)) :
    α = β := by
  refine hom_ext_yoneda fun Γ t ↦ ?_
  let A : X.ty.obj (op Γ) := yonedaEquiv (t ≫ Y.p)
  have hcomm : t ≫ Y.p = 𝟙 (yoneda.obj Γ) ≫ yonedaEquiv.symm A := by
    simp [A]
  let s : yoneda.obj Γ ⟶ yoneda.obj (X.ext Γ A) := (Y.isPullback A).lift t (𝟙 _) hcomm
  have hs : s ≫ yonedaEquiv.symm (Y.te A) = t := (Y.isPullback A).lift_fst _ _ _
  calc
    t ≫ α = s ≫ (yonedaEquiv.symm (Y.te A) ≫ α) := by rw [← hs, Category.assoc]
    _ = s ≫ yonedaEquiv.symm (α.app (op (X.ext Γ A)) (Y.te A)) := by
      rw [yonedaEquiv_symm_naturality_right]
    _ = s ≫ yonedaEquiv.symm (β.app (op (X.ext Γ A)) (Y.te A)) := by rw [h A]
    _ = s ≫ (yonedaEquiv.symm (Y.te A) ≫ β) := by
      rw [yonedaEquiv_symm_naturality_right]
    _ = t ≫ β := by rw [← hs, Category.assoc]

end Helpers

section Problem12

variable {C : Type u} [Category.{v} C] {X : ObjExtStructure C}

private lemma compatibleQQFromTerm_sq_comm (Y : TermStructure X) {Γ' Γ : C} (f : Γ' ⟶ Γ)
    (A : X.ty.obj (op Γ)) :
    yonedaEquiv.symm (Y.te (X.ty.map f.op A)) ≫ Y.p =
      yoneda.map (X.π (X.ty.map f.op A) ≫ f) ≫ yonedaEquiv.symm A := by
  rw [yonedaEquiv_symm_naturality_right, Y.p_te, yonedaEquiv_symm_naturality_left]
  simp

/-- Problem 3.12 / Construction 3.13 (`problem:term-to-compatible-qmor`): given a
term-structure `Y` over `X`, constructs the canonical split `q`-morphism structure over `X`
(`compatible_qq_from_term`) using `Y.isPullback` and full faithfulness of `yoneda`. -/
@[expose] noncomputable def compatibleQQFromTerm (Y : TermStructure X) : QQMorphismStructure X where
  q {Γ' Γ} f A := Yoneda.fullyFaithful.preimage
    ((Y.isPullback A).lift
      (yonedaEquiv.symm (Y.te (X.ty.map f.op A)))
      (yoneda.map (X.π (X.ty.map f.op A) ≫ f))
      (by
        rw [yonedaEquiv_symm_naturality_right, Y.p_te, yonedaEquiv_symm_naturality_left]
        simp))
  isPullback {Γ' Γ} f A := by
    let l := (Y.isPullback A).lift
      (yonedaEquiv.symm (Y.te (X.ty.map f.op A)))
      (yoneda.map (X.π (X.ty.map f.op A) ≫ f))
      (compatibleQQFromTerm_sq_comm Y f A)
    let qm : X.ext Γ' (X.ty.map f.op A) ⟶ X.ext Γ A := Yoneda.fullyFaithful.preimage l
    have hmap : yoneda.map qm = l := Yoneda.fullyFaithful.map_preimage l
    have hqπ : qm ≫ X.π A = X.π (X.ty.map f.op A) ≫ f := by
      apply Yoneda.fullyFaithful.map_injective
      rw [yoneda.map_comp, hmap, (Y.isPullback A).lift_snd, yoneda.map_comp]
    have hqte : yoneda.map qm ≫ yonedaEquiv.symm (Y.te A) =
        yonedaEquiv.symm (Y.te (X.ty.map f.op A)) := by
      rw [hmap]
      exact (Y.isPullback A).lift_fst _ _ _
    have hcomm : yoneda.map qm ≫ yoneda.map (X.π A) =
        yoneda.map (X.π (X.ty.map f.op A)) ≫ yoneda.map f := by
      rw [← yoneda.map_comp, ← yoneda.map_comp, hqπ]
    have hOuter : IsPullback (yoneda.map qm ≫ yonedaEquiv.symm (Y.te A))
        (yoneda.map (X.π (X.ty.map f.op A))) Y.p (yoneda.map f ≫ yonedaEquiv.symm A) := by
      rw [hqte, yonedaEquiv_symm_naturality_left]
      exact Y.isPullback (X.ty.map f.op A)
    have hLeft : IsPullback (yoneda.map qm) (yoneda.map (X.ty.map f.op A |> X.π))
        (yoneda.map (X.π A)) (yoneda.map f) :=
      IsPullback.of_right hOuter hcomm (Y.isPullback A)
    exact IsPullback.of_map yoneda hqπ hLeft
  q_id {Γ} A := by
    symm
    apply Yoneda.fullyFaithful.map_injective
    rw [Yoneda.fullyFaithful.map_preimage]
    refine (Y.isPullback A).hom_ext ?_ ?_
    · rw [(Y.isPullback A).lift_fst, yonedaEquiv_symm_naturality_left, te_compextcompare Y]
    · rw [(Y.isPullback A).lift_snd, ← yoneda.map_comp, compextcompare_comp_proj,
        Category.comp_id]
  q_comp {Γ'' Γ' Γ} f' f A := by
    symm
    apply Yoneda.fullyFaithful.map_injective
    rw [Yoneda.fullyFaithful.map_preimage]
    let l₁ := (Y.isPullback (X.ty.map f.op A)).lift
      (yonedaEquiv.symm (Y.te (X.ty.map f'.op (X.ty.map f.op A))))
      (yoneda.map (X.π (X.ty.map f'.op (X.ty.map f.op A)) ≫ f'))
      (compatibleQQFromTerm_sq_comm Y f' (X.ty.map f.op A))
    let l₂ := (Y.isPullback A).lift
      (yonedaEquiv.symm (Y.te (X.ty.map f.op A)))
      (yoneda.map (X.π (X.ty.map f.op A) ≫ f))
      (compatibleQQFromTerm_sq_comm Y f A)
    let q₁ := Yoneda.fullyFaithful.preimage l₁
    let q₂ := Yoneda.fullyFaithful.preimage l₂
    have hq₁ : yoneda.map q₁ = l₁ := Yoneda.fullyFaithful.map_preimage l₁
    have hq₂ : yoneda.map q₂ = l₂ := Yoneda.fullyFaithful.map_preimage l₂
    have hq₁π : q₁ ≫ X.π (X.ty.map f.op A) = X.π (X.ty.map f'.op (X.ty.map f.op A)) ≫ f' := by
      apply Yoneda.fullyFaithful.map_injective
      rw [yoneda.map_comp, hq₁, (Y.isPullback _).lift_snd, yoneda.map_comp]
    have hq₂π : q₂ ≫ X.π A = X.π (X.ty.map f.op A) ≫ f := by
      apply Yoneda.fullyFaithful.map_injective
      rw [yoneda.map_comp, hq₂, (Y.isPullback A).lift_snd, yoneda.map_comp]
    have hq₁te : yoneda.map q₁ ≫ yonedaEquiv.symm (Y.te (X.ty.map f.op A)) =
        yonedaEquiv.symm (Y.te (X.ty.map f'.op (X.ty.map f.op A))) := by
      rw [hq₁]
      exact (Y.isPullback (X.ty.map f.op A)).lift_fst _ _ _
    have hq₂te : yoneda.map q₂ ≫ yonedaEquiv.symm (Y.te A) =
        yonedaEquiv.symm (Y.te (X.ty.map f.op A)) := by
      rw [hq₂]
      exact (Y.isPullback A).lift_fst _ _ _
    refine (Y.isPullback A).hom_ext ?_ ?_
    · rw [(Y.isPullback A).lift_fst, yoneda.map_comp, yoneda.map_comp, Category.assoc,
        Category.assoc, hq₂te, hq₁te, yonedaEquiv_symm_naturality_left, te_compextcompare Y]
    · rw [(Y.isPullback A).lift_snd, ← yoneda.map_comp, Category.assoc, Category.assoc, hq₂π,
        ← Category.assoc q₁ _ f, hq₁π, Category.assoc _ f' f, ← Category.assoc _ (X.π _),
        compextcompare_comp_proj]

/-- Characterization of `yoneda.map ((compatibleQQFromTerm Y).q f A)` as the pullback lift. -/
lemma yoneda_map_compatibleQQFromTerm_q (Y : TermStructure X) {Γ' Γ : C} (f : Γ' ⟶ Γ)
    (A : X.ty.obj (op Γ)) :
    yoneda.map ((compatibleQQFromTerm Y).q f A) =
      (Y.isPullback A).lift
        (yonedaEquiv.symm (Y.te (X.ty.map f.op A)))
        (yoneda.map (X.π (X.ty.map f.op A) ≫ f))
        (by
          rw [yonedaEquiv_symm_naturality_right, Y.p_te, yonedaEquiv_symm_naturality_left]
          simp) :=
  Yoneda.fullyFaithful.map_preimage _

/-- The `q`-morphism structure `compatibleQQFromTerm Y` is compatible with `Y`. -/
theorem compatible_compatibleQQFromTerm (Y : TermStructure X) :
    Compatible Y (compatibleQQFromTerm Y) := by
  rw [compatible_iff]
  intro Γ' Γ f A
  apply yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_naturality_left, yoneda_map_compatibleQQFromTerm_q]
  exact ((Y.isPullback A).lift_fst _ _ _).symm

/-- Uniqueness of compatible `q`-morphism structures: any `q`-morphism structure `Z` over `X`
compatible with `Y` coincides with `compatibleQQFromTerm Y`. -/
theorem eq_compatibleQQFromTerm_of_compatible {Y : TermStructure X} {Z : QQMorphismStructure X}
    (h : Compatible Y Z) : Z = compatibleQQFromTerm Y := by
  ext Γ' Γ f A
  apply Yoneda.fullyFaithful.map_injective
  rw [yoneda_map_compatibleQQFromTerm_q]
  refine (Y.isPullback A).hom_ext ?_ ?_
  · rw [(Y.isPullback A).lift_fst, yonedaEquiv_symm_naturality_left, ← h.apply f A]
  · rw [(Y.isPullback A).lift_snd, ← yoneda.map_comp, Z.q_comp_π]

end Problem12

section Problem14

variable {C : Type u} [Category.{v} C] {X : ObjExtStructure C}

/-- Extensionality for dependent pairs `(A, s)` of a type `A` and a section `s` of `X.π A`. -/
lemma section_sigma_ext {Γ : C} {A₁ A₂ : X.ty.obj (op Γ)}
    {s₁ : Γ ⟶ X.ext Γ A₁} {hs₁ : s₁ ≫ X.π A₁ = 𝟙 Γ}
    {s₂ : Γ ⟶ X.ext Γ A₂} {hs₂ : s₂ ≫ X.π A₂ = 𝟙 Γ}
    (hA : A₁ = A₂) (hs : s₁ ≫ (compextcompare X.ext hA).hom = s₂) :
    (⟨A₁, ⟨s₁, hs₁⟩⟩ : Σ A : X.ty.obj (op Γ), { s : Γ ⟶ X.ext Γ A // s ≫ X.π A = 𝟙 Γ }) =
      ⟨A₂, ⟨s₂, hs₂⟩⟩ := by
  cases hA
  simp only [compextcompare_refl, Iso.refl_hom, Category.comp_id] at hs
  subst hs
  rfl

private lemma section_sigma_ext_snd {Γ : C} {A₁ A₂ : X.ty.obj (op Γ)}
    {s₁ : Γ ⟶ X.ext Γ A₁} {hs₁ : s₁ ≫ X.π A₁ = 𝟙 Γ}
    {s₂ : Γ ⟶ X.ext Γ A₂} {hs₂ : s₂ ≫ X.π A₂ = 𝟙 Γ}
    (h : (⟨A₁, ⟨s₁, hs₁⟩⟩ : Σ A : X.ty.obj (op Γ), { s : Γ ⟶ X.ext Γ A // s ≫ X.π A = 𝟙 Γ }) =
      ⟨A₂, ⟨s₂, hs₂⟩⟩) :
    s₁ ≫ (compextcompare X.ext (congrArg Sigma.fst h)).hom = s₂ := by
  have aux : ∀ {B₁ B₂ : X.ty.obj (op Γ)}
      {p₁ : { s : Γ ⟶ X.ext Γ B₁ // s ≫ X.π B₁ = 𝟙 Γ }}
      {p₂ : { s : Γ ⟶ X.ext Γ B₂ // s ≫ X.π B₂ = 𝟙 Γ }}
      (e : (⟨B₁, p₁⟩ : Σ A : X.ty.obj (op Γ), { s : Γ ⟶ X.ext Γ A // s ≫ X.π A = 𝟙 Γ }) =
        ⟨B₂, p₂⟩),
      p₁.1 ≫ (compextcompare X.ext (congrArg Sigma.fst e)).hom = p₂.1 := by
    intro B₁ B₂ p₁ p₂ e
    cases e
    simp
  exact aux h

private lemma compatibleTermFromQQ_map_sq {Γ₁ Γ₂ : Cᵒᵖ} (f : Γ₁ ⟶ Γ₂)
    (A : X.ty.obj Γ₁) (s : Γ₁.unop ⟶ X.ext Γ₁.unop A) (hs : s ≫ X.π A = 𝟙 Γ₁.unop) :
    (f.unop ≫ s) ≫ X.π A = 𝟙 Γ₂.unop ≫ f.unop := by
  rw [Category.assoc, hs, Category.comp_id, Category.id_comp]

/-- Problem 3.14 / Construction 3.15 (`problem:qmor-to-compatible-term`): given a
`q`-morphism structure `Z` over `X`, constructs a term-structure over `X`
(`compatible_term_from_qq`) whose terms over `Γ` are pairs `(A, s)` of a type `A` and a section
`s` of `X.π A`, reindexed by pulling back along `Z.isPullback`. -/
@[expose] noncomputable def compatibleTermFromQQ (Z : QQMorphismStructure X) : TermStructure X where
  tm :=
    { obj := fun Γ ↦
        Σ A : X.ty.obj Γ, { s : Γ.unop ⟶ X.ext Γ.unop A // s ≫ X.π A = 𝟙 Γ.unop }
      map := fun {Γ₁ Γ₂} f ↦ ↾fun x ↦
        ⟨X.ty.map f x.1,
          ⟨(Z.isPullback f.unop x.1).lift (f.unop ≫ x.2.1) (𝟙 Γ₂.unop)
              (by rw [Category.assoc, x.2.2, Category.comp_id, Category.id_comp]),
            (Z.isPullback f.unop x.1).lift_snd _ _ _⟩⟩
      map_id := fun Γ ↦ by
        rcases Γ with ⟨Γ⟩
        refine ConcreteCategory.ext (TypeCat.Fun.ext (funext fun x ↦ ?_))
        rcases x with ⟨A, ⟨s, hs⟩⟩
        have hA : X.ty.map (𝟙 (op Γ)) A = A := by simp
        refine section_sigma_ext hA ?_
        dsimp only
        simp only [unop_id, Category.id_comp]
        rw [← Z.q_id A, IsPullback.lift_fst]
      map_comp := fun {Γ₁ Γ₂ Γ₃} f g ↦ by
        rcases Γ₁ with ⟨Γ₁⟩
        rcases Γ₂ with ⟨Γ₂⟩
        rcases Γ₃ with ⟨Γ₃⟩
        rcases f with ⟨f⟩
        rcases g with ⟨g⟩
        refine ConcreteCategory.ext (TypeCat.Fun.ext (funext fun x ↦ ?_))
        rcases x with ⟨A, ⟨s, hs⟩⟩
        dsimp
        have hA : X.ty.map (f.op ≫ g.op) A = X.ty.map g.op (X.ty.map f.op A) := by simp
        refine section_sigma_ext hA ?_
        have hq : (compextcompare X.ext hA).hom ≫
            Z.q g (X.ty.map f.op A) ≫ Z.q f A = Z.q (g ≫ f) A :=
          (Z.q_comp g f A).symm
        refine (Z.isPullback g (X.ty.map f.op A)).hom_ext ?_ ?_
        · refine (Z.isPullback f A).hom_ext ?_ ?_
          · simp only [Category.assoc]
            rw [hq, IsPullback.lift_fst]
            symm
            rw [← Category.assoc, (Z.isPullback g (X.ty.map f.op A)).lift_fst, Category.assoc,
              (Z.isPullback f A).lift_fst]
          · simp only [Category.assoc, Z.q_comp_π, compextcompare_comp_proj_assoc X.ext X.π hA]
            rw [← Category.assoc]
            trans 𝟙 Γ₃ ≫ g
            · exact congrArg (· ≫ g) ((Z.isPullback (g ≫ f) A).lift_snd _ _ _)
            · symm
              rw [← Category.assoc]
              exact congrArg (· ≫ g) ((Z.isPullback g (X.ty.map f.op A)).lift_snd _ _ _)
        · rw [Category.assoc, compextcompare_comp_proj X.ext X.π hA]
          trans 𝟙 Γ₃
          · exact (Z.isPullback (g ≫ f) A).lift_snd _ _ _
          · exact ((Z.isPullback g (X.ty.map f.op A)).lift_snd _ _ _).symm }
  p :=
    { app := fun _ ↦ ↾fun x ↦ x.1
      naturality := fun _ _ _ ↦ rfl }
  te {Γ} A :=
    ⟨X.ty.map (X.π A).op A,
      ⟨(Z.isPullback (X.π A) A).lift (𝟙 (X.ext Γ A)) (𝟙 (X.ext Γ A)) rfl,
        (Z.isPullback (X.π A) A).lift_snd _ _ _⟩⟩
  p_te _ := rfl
  isPullback {Γ} A := by
    refine IsPullback.of_forall_isPullback_app fun Δ ↦ ?_
    rw [CategoryTheory.Limits.Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · refine ConcreteCategory.ext (TypeCat.Fun.ext (funext fun g ↦ ?_))
      dsimp [yonedaEquiv]
      rw [Functor.map_comp_apply]
    · intro g₁ g₂ ⟨hg₁, hg₂⟩
      have hcomm₁ : (g₁ ≫ X.π A) = (g₂ ≫ X.π A) := hg₂
      let d := (Z.isPullback (X.π A) A).lift (𝟙 (X.ext Γ A)) (𝟙 (X.ext Γ A)) rfl
      have hd : d ≫ Z.q (X.π A) A = 𝟙 (X.ext Γ A) := (Z.isPullback (X.π A) A).lift_fst _ _ _
      have hd_π : d ≫ X.π (X.ty.map (X.π A).op A) = 𝟙 (X.ext Γ A) :=
        (Z.isPullback (X.π A) A).lift_snd _ _ _
      let s₁ := (Z.isPullback g₁ (X.ty.map (X.π A).op A)).lift (g₁ ≫ d) (𝟙 Δ.unop)
        (compatibleTermFromQQ_map_sq g₁.op _ d hd_π)
      let s₂ := (Z.isPullback g₂ (X.ty.map (X.π A).op A)).lift (g₂ ≫ d) (𝟙 Δ.unop)
        (compatibleTermFromQQ_map_sq g₂.op _ d hd_π)
      have hs₁q : s₁ ≫ Z.q g₁ (X.ty.map (X.π A).op A) = g₁ ≫ d :=
        (Z.isPullback g₁ (X.ty.map (X.π A).op A)).lift_fst _ _ _
      have hs₂q : s₂ ≫ Z.q g₂ (X.ty.map (X.π A).op A) = g₂ ≫ d :=
        (Z.isPullback g₂ (X.ty.map (X.π A).op A)).lift_fst _ _ _
      have hg₁_eq : g₁ = s₁ ≫ (compextcompare X.ext (by simp)).inv ≫ Z.q (g₁ ≫ X.π A) A := by
        rw [Z.q_comp g₁ (X.π A) A, ← Category.assoc, Category.assoc s₁,
          compextcompare_inv_comp_hom_assoc, ← Category.assoc, hs₁q, Category.assoc, hd,
          Category.comp_id]
      have hg₂_eq : g₂ = s₂ ≫ (compextcompare X.ext (by simp)).inv ≫ Z.q (g₂ ≫ X.π A) A := by
        rw [Z.q_comp g₂ (X.π A) A, ← Category.assoc, Category.assoc s₂,
          compextcompare_inv_comp_hom_assoc, ← Category.assoc, hs₂q, Category.assoc, hd,
          Category.comp_id]
      have hfst : X.ty.map g₁.op (X.ty.map (X.π A).op A) =
          X.ty.map g₂.op (X.ty.map (X.π A).op A) := congrArg Sigma.fst hg₁
      have hs_eq : s₁ ≫ (compextcompare X.ext hfst).hom = s₂ :=
        section_sigma_ext_snd hg₁
      rw [hg₁_eq, hg₂_eq, ← hs_eq, Category.assoc]
      congr 1
      have hq' : (compextcompare X.ext hfst).hom ≫ (compextcompare X.ext (by simp)).inv ≫
          Z.q (g₂ ≫ X.π A) A = (compextcompare X.ext (by simp)).inv ≫ Z.q (g₁ ≫ X.π A) A := by
        have e₁ : X.ty.map (g₁ ≫ X.π A).op A = X.ty.map g₁.op (X.ty.map (X.π A).op A) := by
          simp
        have e₂ : X.ty.map (g₂ ≫ X.π A).op A = X.ty.map g₂.op (X.ty.map (X.π A).op A) := by
          simp
        have e₁₂ : X.ty.map (g₁ ≫ X.π A).op A = X.ty.map (g₂ ≫ X.π A).op A := by
          rw [hcomm₁]
        calc
          (compextcompare X.ext hfst).hom ≫ (compextcompare X.ext e₂).inv ≫ Z.q (g₂ ≫ X.π A) A
            = ((compextcompare X.ext hfst).hom ≫ (compextcompare X.ext e₂.symm).hom) ≫
                Z.q (g₂ ≫ X.π A) A := by
              rw [← Category.assoc, compextcompare_inv_eq_symm_hom]
          _ = (compextcompare X.ext (hfst.trans e₂.symm)).hom ≫ Z.q (g₂ ≫ X.π A) A := by
              rw [compextcompare_hom_comp_hom]
          _ = (compextcompare X.ext e₁.symm).hom ≫
                ((compextcompare X.ext e₁₂).hom ≫ Z.q (g₂ ≫ X.π A) A) := by
              rw [← Category.assoc, compextcompare_hom_comp_hom]
          _ = (compextcompare X.ext e₁).inv ≫ Z.q (g₁ ≫ X.π A) A := by
              rw [q_congr_arg Z hcomm₁ A, ← compextcompare_inv_eq_symm_hom]
      exact hq'.symm
    · rintro ⟨B, ⟨s, hs⟩⟩ f hB
      have e : B = X.ty.map f.op A := hB
      let g : Δ.unop ⟶ X.ext Γ A := s ≫ (compextcompare X.ext e).hom ≫ Z.q f A
      refine ⟨g, ?_, ?_⟩
      · have hgπ : g ≫ X.π A = f := by
          change (s ≫ (compextcompare X.ext e).hom ≫ Z.q f A) ≫ X.π A = f
          rw [Category.assoc, Category.assoc, Z.q_comp_π,
            ← Category.assoc (compextcompare X.ext e).hom, compextcompare_comp_proj,
            ← Category.assoc, hs, Category.id_comp]
        have hB' : X.ty.map g.op (X.ty.map (X.π A).op A) = B := by
          rw [← Functor.map_comp_apply, ← op_comp, hgπ, e]
        refine section_sigma_ext hB' ?_
        have hs_goal :
            (Z.isPullback g (X.ty.map (X.π A).op A)).lift
              (g ≫ (Z.isPullback (X.π A) A).lift (𝟙 _) (𝟙 _) rfl) (𝟙 Δ.unop)
              (compatibleTermFromQQ_map_sq g.op _ _
                ((Z.isPullback (X.π A) A).lift_snd _ _ _)) ≫
              (compextcompare X.ext hB').hom = s := by
          rw [← cancel_mono (compextcompare X.ext e).hom]
          refine (Z.isPullback f A).hom_ext ?_ ?_
          · simp only [Category.assoc]
            rw [compextcompare_hom_comp_hom_assoc]
            have hq_lhs : (compextcompare X.ext (hB'.trans e)).hom ≫ Z.q f A =
                (compextcompare X.ext (by simp :
                  X.ty.map g.op (X.ty.map (X.π A).op A) = X.ty.map (g ≫ X.π A).op A)).hom ≫
                Z.q (g ≫ X.π A) A := by
              rw [← q_congr_arg Z hgπ A, ← Category.assoc, compextcompare_hom_comp_hom]
            rw [hq_lhs, Z.q_comp g (X.π A) A, compextcompare_hom_comp_hom_assoc,
              compextcompare_refl, Iso.refl_hom, Category.id_comp (Z.q g _ ≫ Z.q (X.π A) A),
              ← Category.assoc _ (Z.q g _), (Z.isPullback g _).lift_fst, Category.assoc,
              (Z.isPullback (X.π A) A).lift_fst, Category.comp_id]
          · simp only [Category.assoc, compextcompare_comp_proj]
            rw [(Z.isPullback g _).lift_snd, hs]
        exact hs_goal
      · change (s ≫ (compextcompare X.ext e).hom ≫ Z.q f A) ≫ X.π A = f
        rw [Category.assoc, Category.assoc, Z.q_comp_π,
          ← Category.assoc (compextcompare X.ext e).hom, compextcompare_comp_proj,
          ← Category.assoc, hs, Category.id_comp]

lemma compatibleTermFromQQ_tm_obj (Z : QQMorphismStructure X) (Γ : Cᵒᵖ) :
    (compatibleTermFromQQ Z).tm.obj Γ =
      Σ A : X.ty.obj Γ, { s : Γ.unop ⟶ X.ext Γ.unop A // s ≫ X.π A = 𝟙 Γ.unop } :=
  rfl

@[simp]
lemma compatibleTermFromQQ_p_app (Z : QQMorphismStructure X) (Γ : Cᵒᵖ)
    (x : (compatibleTermFromQQ Z).tm.obj Γ) :
    (compatibleTermFromQQ Z).p.app Γ x = x.1 :=
  rfl

lemma compatibleTermFromQQ_te_fst (Z : QQMorphismStructure X) {Γ : C} (A : X.ty.obj (op Γ)) :
    ((compatibleTermFromQQ Z).te A).1 = X.ty.map (X.π A).op A :=
  rfl

/-- Universal property in the `q`-coordinate for the generic section `te A` of
`compatibleTermFromQQ Z`. -/
@[reassoc]
lemma compatibleTermFromQQ_te_snd_comp_q (Z : QQMorphismStructure X) {Γ : C}
    (A : X.ty.obj (op Γ)) :
    ((compatibleTermFromQQ Z).te A).2.1 ≫ Z.q (X.π A) A = 𝟙 (X.ext Γ A) :=
  (Z.isPullback (X.π A) A).lift_fst _ _ _

/-- Section condition `s ≫ π = 𝟙` for the generic variable term `te A` of
`compatibleTermFromQQ Z`. -/
@[reassoc]
lemma compatibleTermFromQQ_te_snd_comp_π (Z : QQMorphismStructure X) {Γ : C}
    (A : X.ty.obj (op Γ)) :
    ((compatibleTermFromQQ Z).te A).2.1 ≫ X.π (X.ty.map (X.π A).op A) = 𝟙 (X.ext Γ A) :=
  ((compatibleTermFromQQ Z).te A).2.2

@[simp]
lemma compatibleTermFromQQ_tm_map_fst (Z : QQMorphismStructure X) {Γ₁ Γ₂ : Cᵒᵖ} (f : Γ₁ ⟶ Γ₂)
    (x : (compatibleTermFromQQ Z).tm.obj Γ₁) :
    ((compatibleTermFromQQ Z).tm.map f x).1 = X.ty.map f x.1 :=
  rfl

/-- Pullback commutation with `Z.q` for reindexing a section term under `compatibleTermFromQQ Z`. -/
@[reassoc]
lemma compatibleTermFromQQ_tm_map_snd_comp_q (Z : QQMorphismStructure X) {Γ₁ Γ₂ : Cᵒᵖ}
    (f : Γ₁ ⟶ Γ₂) (x : (compatibleTermFromQQ Z).tm.obj Γ₁) :
    ((compatibleTermFromQQ Z).tm.map f x).2.1 ≫ Z.q f.unop x.1 = f.unop ≫ x.2.1 :=
  (Z.isPullback f.unop x.1).lift_fst _ _ _

/-- Section condition `s ≫ π = 𝟙` for a reindexed term under `compatibleTermFromQQ Z`. -/
@[reassoc]
lemma compatibleTermFromQQ_tm_map_snd_comp_π (Z : QQMorphismStructure X) {Γ₁ Γ₂ : Cᵒᵖ}
    (f : Γ₁ ⟶ Γ₂) (x : (compatibleTermFromQQ Z).tm.obj Γ₁) :
    ((compatibleTermFromQQ Z).tm.map f x).2.1 ≫ X.π (X.ty.map f x.1) = 𝟙 Γ₂.unop :=
  ((compatibleTermFromQQ Z).tm.map f x).2.2

/-- The term-structure `compatibleTermFromQQ Z` is compatible with `Z`. -/
theorem compatible_compatibleTermFromQQ (Z : QQMorphismStructure X) :
    Compatible (compatibleTermFromQQ Z) Z := by
  rw [compatible_iff]
  intro Γ' Γ f A
  dsimp only [compatibleTermFromQQ]
  have hA : X.ty.map (X.π (X.ty.map f.op A)).op (X.ty.map f.op A) =
      X.ty.map (Z.q f A).op (X.ty.map (X.π A).op A) := by
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, Z.q_comp_π]
  refine section_sigma_ext hA ?_
  dsimp only
  simp only [Quiver.Hom.unop_op]
  refine (Z.isPullback (Z.q f A) (X.ty.map (X.π A).op A)).hom_ext ?_ ?_
  · refine (Z.isPullback (X.π A) A).hom_ext ?_ ?_
    · simp only [Category.assoc]
      have hq : (compextcompare X.ext hA).hom ≫
          Z.q (Z.q f A) (X.ty.map (X.π A).op A) ≫ Z.q (X.π A) A =
          Z.q (X.π (X.ty.map f.op A)) (X.ty.map f.op A) ≫ Z.q f A := by
        have e₂ : X.ty.map (X.π (X.ty.map f.op A) ≫ f).op A =
            X.ty.map (X.π (X.ty.map f.op A)).op (X.ty.map f.op A) := by simp
        rw [← cancel_epi (compextcompare X.ext e₂).hom, ← Z.q_comp (X.π (X.ty.map f.op A)) f A,
          ← q_congr_arg Z (Z.q_comp_π f A).symm A, Z.q_comp (Z.q f A) (X.π A) A,
          ← Category.assoc (compextcompare X.ext e₂).hom, compextcompare_hom_comp_hom,
          ← Category.assoc _ (compextcompare X.ext _).hom, compextcompare_hom_comp_hom]
      rw [hq, IsPullback.lift_fst_assoc, Category.id_comp, IsPullback.lift_fst_assoc,
        Category.assoc, IsPullback.lift_fst, Category.comp_id]
    · simp only [Category.assoc]
      rw [Z.q_comp_π, compextcompare_comp_proj_assoc X.ext X.π hA, IsPullback.lift_snd_assoc,
        Category.id_comp, ← Category.assoc,
        (Z.isPullback (Z.q f A) (X.ty.map (X.π A).op A)).lift_snd, Category.id_comp]
  · rw [Category.assoc, compextcompare_comp_proj X.ext X.π hA, IsPullback.lift_snd,
       IsPullback.lift_snd]

/-- Exact right-inverse property: passing from a `q`-morphism structure `Z` to
`compatibleTermFromQQ Z` and back yields `Z` on the nose. -/
theorem compatibleQQFromTerm_compatibleTermFromQQ (Z : QQMorphismStructure X) :
    compatibleQQFromTerm (compatibleTermFromQQ Z) = Z :=
  (eq_compatibleQQFromTerm_of_compatible (compatible_compatibleTermFromQQ Z)).symm

end Problem14

section Problem16

variable {C : Type u} [Category.{v} C] {X : ObjExtStructure C}

/-- An isomorphism between two term-structures `Y₁` and `Y₂` over the same object extension
structure `X`, consisting of a natural isomorphism `Y₁.tm ≅ Y₂.tm` compatible with the typing
projections `p` and generic terms `te`. -/
@[ext]
structure TermStructureIso {X : ObjExtStructure C} (Y₁ Y₂ : TermStructure X) :
    Type (max u v) where
  /-- Natural isomorphism between the underlying term presheaves. -/
  iso : Y₁.tm ≅ Y₂.tm
  /-- Compatibility with the typing projections `p`. -/
  p_comm : iso.hom ≫ Y₂.p = Y₁.p
  /-- Compatibility with the generic variable terms `te`. -/
  te_comm : ∀ {Γ : C} (A : X.ty.obj (op Γ)),
    iso.hom.app (op (X.ext Γ A)) (Y₁.te A) = Y₂.te A

/-- Two term-structure isomorphisms are equal whenever their underlying forward natural
transformations coincide. -/
lemma TermStructureIso.ext_hom {Y₁ Y₂ : TermStructure X} {e₁ e₂ : TermStructureIso Y₁ Y₂}
    (h : e₁.iso.hom = e₂.iso.hom) : e₁ = e₂ :=
  TermStructureIso.ext (Iso.ext h)

/-- Identity isomorphism on a term-structure `Y`. -/
@[expose, simps]
def TermStructureIso.refl (Y : TermStructure X) : TermStructureIso Y Y where
  iso := Iso.refl Y.tm
  p_comm := by simp
  te_comm _ := rfl

/-- Inverse of a term-structure isomorphism. -/
@[expose, simps]
def TermStructureIso.symm {Y₁ Y₂ : TermStructure X} (e : TermStructureIso Y₁ Y₂) :
    TermStructureIso Y₂ Y₁ where
  iso := e.iso.symm
  p_comm := by rw [Iso.symm_hom, Iso.inv_comp_eq, e.p_comm]
  te_comm A := by
    have h := congrArg (e.iso.inv.app (op (X.ext _ A))) (e.te_comm A).symm
    simpa [← NatTrans.comp_app] using h

/-- Composition of term-structure isomorphisms. -/
@[expose, simps]
def TermStructureIso.trans {Y₁ Y₂ Y₃ : TermStructure X}
    (e₁ : TermStructureIso Y₁ Y₂) (e₂ : TermStructureIso Y₂ Y₃) :
    TermStructureIso Y₁ Y₃ where
  iso := e₁.iso ≪≫ e₂.iso
  p_comm := by rw [Iso.trans_hom, Category.assoc, e₂.p_comm, e₁.p_comm]
  te_comm A := by
    dsimp
    rw [e₁.te_comm A, e₂.te_comm A]

/-- Every hom-type of term-structure isomorphisms over a fixed `X` is a subsingleton. -/
theorem TermStructureIso.subsingleton (Y₁ Y₂ : TermStructure X) :
    Subsingleton (TermStructureIso Y₁ Y₂) :=
  ⟨fun e₁ e₂ ↦ TermStructureIso.ext_hom (natTrans_from_term_eq_of_app_te Y₁ fun A ↦
    (e₁.te_comm A).trans (e₂.te_comm A).symm)⟩

/-- Subsingleton instance for term-structure isomorphisms over `X`. -/
instance instSubsingletonTermStructureIso (Y₁ Y₂ : TermStructure X) :
    Subsingleton (TermStructureIso Y₁ Y₂) :=
  TermStructureIso.subsingleton Y₁ Y₂

/-- Isomorphic term-structures over `X` are compatible with the exact same `q`-morphism
structures over `X`. -/
lemma TermStructureIso.compatible_iff {Y₁ Y₂ : TermStructure X} (e : TermStructureIso Y₁ Y₂)
    (Z : QQMorphismStructure X) : Compatible Y₁ Z ↔ Compatible Y₂ Z := by
  rw [Papers.arxiv_1705_04310.compatible_iff, Papers.arxiv_1705_04310.compatible_iff]
  constructor
  · intro h Γ' Γ f A
    have hnat := NatTrans.naturality_apply e.iso.hom (Z.q f A).op (Y₁.te A)
    calc
      Y₂.te (X.ty.map f.op A)
        = e.iso.hom.app (op (X.ext Γ' (X.ty.map f.op A))) (Y₁.te (X.ty.map f.op A)) :=
          (e.te_comm _).symm
      _ = e.iso.hom.app _ (Y₁.tm.map (Z.q f A).op (Y₁.te A)) := by rw [h f A]
      _ = Y₂.tm.map (Z.q f A).op (e.iso.hom.app _ (Y₁.te A)) := hnat
      _ = Y₂.tm.map (Z.q f A).op (Y₂.te A) := by rw [e.te_comm A]
  · intro h Γ' Γ f A
    have hnat := NatTrans.naturality_apply e.iso.inv (Z.q f A).op (Y₂.te A)
    calc
      Y₁.te (X.ty.map f.op A)
        = e.iso.inv.app (op (X.ext Γ' (X.ty.map f.op A))) (Y₂.te (X.ty.map f.op A)) :=
          (e.symm.te_comm _).symm
      _ = e.iso.inv.app _ (Y₂.tm.map (Z.q f A).op (Y₂.te A)) := by rw [h f A]
      _ = Y₁.tm.map (Z.q f A).op (e.iso.inv.app _ (Y₂.te A)) := hnat
      _ = Y₁.tm.map (Z.q f A).op (Y₁.te A) := by
        have hte : e.iso.inv.app (op (X.ext Γ A)) (Y₂.te A) = Y₁.te A := e.symm.te_comm A
        rw [hte]

/-- Groupoid wrapper around `TermStructure X` whose morphisms are `TermStructureIso`. -/
@[ext]
structure TermObj {C : Type u} [Category.{v} C] (X : ObjExtStructure C) where
  /-- The underlying term-structure over `X`. -/
  toTerm : TermStructure X

/-- Groupoid structure on `TermObj X` whose morphisms are `TermStructureIso`. -/
instance instGroupoidTermObj (X : ObjExtStructure C) : Groupoid.{max u v} (TermObj X) where
  Hom Y₁ Y₂ := TermStructureIso Y₁.toTerm Y₂.toTerm
  id Y := TermStructureIso.refl Y.toTerm
  comp e₁ e₂ := TermStructureIso.trans e₁ e₂
  inv e := TermStructureIso.symm e
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _
  inv_comp _ := Subsingleton.elim _ _
  comp_inv _ := Subsingleton.elim _ _

/-- Every hom-type in `TermObj X` is a subsingleton. -/
instance instSubsingletonTermObjHom (X : ObjExtStructure C) (Y₁ Y₂ : TermObj X) :
    Subsingleton (Y₁ ⟶ Y₂) :=
  TermStructureIso.subsingleton Y₁.toTerm Y₂.toTerm

/-- Equivalence relation on `TermStructure X` identifying canonically isomorphic term-structures. -/
@[expose] def termSetoid {C : Type u} [Category.{v} C] (X : ObjExtStructure C) :
    Setoid (TermStructure X) where
  r Y₁ Y₂ := Nonempty (TermStructureIso Y₁ Y₂)
  iseqv :=
    ⟨fun Y ↦ ⟨TermStructureIso.refl Y⟩,
      fun ⟨e⟩ ↦ ⟨e.symm⟩,
      fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

@[simp, grind =]
lemma termSetoid_iff {Y₁ Y₂ : TermStructure X} :
    (termSetoid X).r Y₁ Y₂ ↔ Nonempty (TermStructureIso Y₁ Y₂) :=
  Iff.rfl

/-- Canonical isomorphism `compatibleTermFromQQ (compatibleQQFromTerm Y) ≅ Y` of term-structures
over `X`. -/
@[expose]
noncomputable def compatibleTermFromQQCompatibleQQFromTermIso (Y : TermStructure X) :
    TermStructureIso (compatibleTermFromQQ (compatibleQQFromTerm Y)) Y where
  iso := NatIso.ofComponents
    (fun Γ ↦
      { hom := ↾fun x : (compatibleTermFromQQ (compatibleQQFromTerm Y)).tm.obj Γ ↦
          Y.tm.map x.2.1.op (Y.te x.1)
        inv := ↾fun t : Y.tm.obj Γ ↦
          let A := Y.p.app Γ t
          have hsq : yonedaEquiv.symm t ≫ Y.p =
              𝟙 (yoneda.obj Γ.unop) ≫ yonedaEquiv.symm A := by
            rw [yonedaEquiv_symm_naturality_right, Category.id_comp]
          let l := (Y.isPullback A).lift (yonedaEquiv.symm t) (𝟙 _) hsq
          let s : Γ.unop ⟶ X.ext Γ.unop A := Yoneda.fullyFaithful.preimage l
          have hsπ : s ≫ X.π A = 𝟙 Γ.unop := by
            apply Yoneda.fullyFaithful.map_injective
            rw [yoneda.map_comp, Yoneda.fullyFaithful.map_preimage, IsPullback.lift_snd,
              yoneda.map_id]
          (⟨A, ⟨s, hsπ⟩⟩ : (compatibleTermFromQQ (compatibleQQFromTerm Y)).tm.obj Γ)
        hom_inv_id := by
          refine ConcreteCategory.ext (TypeCat.Fun.ext (funext fun x ↦ ?_))
          rcases x with ⟨A, ⟨s, hs⟩⟩
          let t : Y.tm.obj Γ := Y.tm.map s.op (Y.te A)
          have hA : Y.p.app Γ t = A := by
            dsimp [t]
            rw [NatTrans.naturality_apply, Y.p_te, ← Functor.map_comp_apply, ← op_comp, hs,
              op_id, CategoryTheory.Functor.map_id, types_id_apply]
          change (⟨Y.p.app Γ t, _⟩ :
            (compatibleTermFromQQ (compatibleQQFromTerm Y)).tm.obj Γ) = ⟨A, ⟨s, hs⟩⟩
          refine section_sigma_ext hA ?_
          apply Yoneda.fullyFaithful.map_injective
          dsimp only
          have hsq' : yonedaEquiv.symm t ≫ Y.p =
              𝟙 (yoneda.obj Γ.unop) ≫ yonedaEquiv.symm (Y.p.app Γ t) := by
            rw [yonedaEquiv_symm_naturality_right, Category.id_comp]
          let s' := Yoneda.fullyFaithful.preimage
            ((Y.isPullback (Y.p.app Γ t)).lift (yonedaEquiv.symm t) (𝟙 _) hsq')
          have hs'te : yoneda.map s' ≫ yonedaEquiv.symm (Y.te (Y.p.app Γ t)) =
              yonedaEquiv.symm t := by
            dsimp [s']
            rw [Yoneda.fullyFaithful.map_preimage, IsPullback.lift_fst]
          have hs'π : yoneda.map s' ≫ yoneda.map (X.π (Y.p.app Γ t)) = 𝟙 (yoneda.obj Γ.unop) := by
            dsimp [s']
            rw [Yoneda.fullyFaithful.map_preimage, IsPullback.lift_snd]
          refine (Y.isPullback A).hom_ext ?_ ?_
          · rw [yoneda.map_comp, Category.assoc, yonedaEquiv_symm_naturality_left,
              te_compextcompare Y]
            change yoneda.map s' ≫ yonedaEquiv.symm (Y.te (Y.p.app Γ t)) =
              yoneda.map s ≫ yonedaEquiv.symm (Y.te A)
            rw [hs'te]
            dsimp [t]
            rw [yonedaEquiv_symm_naturality_left]
          · rw [yoneda.map_comp, Category.assoc, ← yoneda.map_comp, compextcompare_comp_proj]
            change yoneda.map s' ≫ yoneda.map (X.π (Y.p.app Γ t)) =
              yoneda.map s ≫ yoneda.map (X.π A)
            rw [hs'π, ← yoneda.map_comp, hs, yoneda.map_id]
        inv_hom_id := by
          refine ConcreteCategory.ext (TypeCat.Fun.ext (funext fun t ↦ ?_))
          let A := Y.p.app Γ t
          have hsq : yonedaEquiv.symm t ≫ Y.p = 𝟙 (yoneda.obj Γ.unop) ≫ yonedaEquiv.symm A := by
            rw [yonedaEquiv_symm_naturality_right, Category.id_comp]
          let s := Yoneda.fullyFaithful.preimage
            ((Y.isPullback A).lift (yonedaEquiv.symm t) (𝟙 _) hsq)
          change Y.tm.map s.op (Y.te A) = t
          apply yonedaEquiv.symm.injective
          rw [← yonedaEquiv_symm_naturality_left]
          dsimp [s]
          rw [Yoneda.fullyFaithful.map_preimage, IsPullback.lift_fst] })
    (fun {Γ₁ Γ₂} f ↦ by
      rcases Γ₁ with ⟨Γ₁⟩
      rcases Γ₂ with ⟨Γ₂⟩
      rcases f with ⟨f⟩
      refine ConcreteCategory.ext (TypeCat.Fun.ext (funext fun x ↦ ?_))
      dsimp only
      trans Y.tm.map
          (((compatibleQQFromTerm Y).isPullback f x.1).lift (f ≫ x.2.1) (𝟙 Γ₂)
            (by rw [Category.assoc, x.2.2, Category.comp_id, Category.id_comp])).op
          (Y.te (X.ty.map f.op x.1))
      · rfl
      · rw [compatible_compatibleQQFromTerm Y f x.1, ← Functor.map_comp_apply, ← op_comp,
          IsPullback.lift_fst, op_comp, Functor.map_comp_apply]
        rfl)
  p_comm := by
    refine NatTrans.ext (funext fun Γ ↦ ConcreteCategory.ext (TypeCat.Fun.ext (funext fun x ↦ ?_)))
    dsimp only
    change Y.p.app Γ (Y.tm.map x.2.1.op (Y.te x.1)) = x.1
    rw [NatTrans.naturality_apply, Y.p_te, ← Functor.map_comp_apply, ← op_comp, x.2.2,
      op_id, CategoryTheory.Functor.map_id, types_id_apply]
  te_comm {Γ} A := by
    dsimp only
    trans Y.tm.map
        (((compatibleQQFromTerm Y).isPullback (X.π A) A).lift (𝟙 _) (𝟙 _) rfl).op
        (Y.te (X.ty.map (X.π A).op A))
    · rfl
    · rw [compatible_compatibleQQFromTerm Y (X.π A) A, ← Functor.map_comp_apply, ← op_comp,
        IsPullback.lift_fst, op_id, CategoryTheory.Functor.map_id, types_id_apply]

/-- Two term-structures over `X` induce the same `q`-morphism structure if and only if they are
canonically isomorphic. -/
theorem compatibleQQFromTerm_eq_iff_nonempty_iso {Y₁ Y₂ : TermStructure X} :
    compatibleQQFromTerm Y₁ = compatibleQQFromTerm Y₂ ↔ Nonempty (TermStructureIso Y₁ Y₂) := by
  constructor
  · intro h
    have e₁ := (compatibleTermFromQQCompatibleQQFromTermIso Y₁).symm
    have e₂ := compatibleTermFromQQCompatibleQQFromTermIso Y₂
    rw [← h] at e₂
    exact ⟨e₁.trans e₂⟩
  · rintro ⟨e⟩
    have hcompat : Compatible Y₂ (compatibleQQFromTerm Y₁) :=
      (e.compatible_iff (compatibleQQFromTerm Y₁)).mp (compatible_compatibleQQFromTerm Y₁)
    exact eq_compatibleQQFromTerm_of_compatible hcompat

/-- Problem 3.16 (`problem:weq-term-qmor`) / Construction 3.17
(`construction:weq-term-qmor`, `weq_cwf'_sty'`): groupoid equivalence between the
groupoid of term-structures over `X` and `Discrete (QQMorphismStructure X)`. -/
@[expose]
noncomputable def termGroupoidEquivQQMorphism (X : ObjExtStructure C) :
    TermObj X ≌ Discrete (QQMorphismStructure X) where
  functor :=
    { obj := fun Y ↦ Discrete.mk (compatibleQQFromTerm Y.toTerm)
      map := fun e ↦ Discrete.eqToHom (compatibleQQFromTerm_eq_iff_nonempty_iso.mpr ⟨e⟩)
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  inverse :=
    { obj := fun Z ↦ ⟨compatibleTermFromQQ Z.as⟩
      map := fun g ↦
        eqToHom (congrArg (fun z ↦ (⟨compatibleTermFromQQ z⟩ : TermObj X)) (Discrete.eq_of_hom g))
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  unitIso := NatIso.ofComponents
    (fun Y ↦ (Groupoid.isoEquivHom _ _).symm
      (compatibleTermFromQQCompatibleQQFromTermIso Y.toTerm).symm)
    (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents
    (fun Z ↦ Discrete.eqToIso (compatibleQQFromTerm_compatibleTermFromQQ Z.as))
    (fun _ ↦ Subsingleton.elim _ _)
  functor_unitIso_comp := fun _ ↦ Subsingleton.elim _ _

/-- Problem 3.16 (`problem:weq-term-qmor`) / Construction 3.17
(`construction:weq-term-qmor`, `weq_cwf'_sty'`): quotient bijection between isomorphism
classes of term-structures over `X` and `q`-morphism structures over `X`. -/
@[expose] noncomputable def termQuotientEquivQQMorphism (X : ObjExtStructure C) :
    Quotient (termSetoid X) ≃ QQMorphismStructure X where
  toFun := Quotient.lift compatibleQQFromTerm fun _ _ h ↦
    compatibleQQFromTerm_eq_iff_nonempty_iso.mpr h
  invFun Z := ⟦compatibleTermFromQQ Z⟧
  left_inv := Quotient.ind fun Y ↦ Quotient.sound ⟨compatibleTermFromQQCompatibleQQFromTermIso Y⟩
  right_inv := compatibleQQFromTerm_compatibleTermFromQQ

@[simp]
lemma termQuotientEquivQQMorphism_mk (X : ObjExtStructure C) (Y : TermStructure X) :
    termQuotientEquivQQMorphism X ⟦Y⟧ = compatibleQQFromTerm Y :=
  rfl

@[simp]
lemma termQuotientEquivQQMorphism_symm_apply (X : ObjExtStructure C)
    (Z : QQMorphismStructure X) :
    (termQuotientEquivQQMorphism X).symm Z = ⟦compatibleTermFromQQ Z⟧ :=
  rfl

/-- Problem 3.16 (`problem:weq-term-qmor`) / Construction 3.17
(`construction:weq-term-qmor`, `weq_cwf'_sty'`): total-space quotient equivalence over
`ObjExtStructure C`, acting as the identity on the first component. -/
@[expose] noncomputable def termSigmaQuotientEquivQQMorphism (C : Type u) [Category.{v} C] :
    (Σ X : ObjExtStructure C, Quotient (termSetoid X)) ≃
      Σ X : ObjExtStructure C, QQMorphismStructure X :=
  Equiv.sigmaCongrRight fun X ↦ termQuotientEquivQQMorphism X

@[simp]
lemma termSigmaQuotientEquivQQMorphism_fst (C : Type u) [Category.{v} C]
    (p : Σ X : ObjExtStructure C, Quotient (termSetoid X)) :
    (termSigmaQuotientEquivQQMorphism C p).1 = p.1 :=
  rfl

@[simp]
lemma termSigmaQuotientEquivQQMorphism_mk (X : ObjExtStructure C) (Y : TermStructure X) :
    termSigmaQuotientEquivQQMorphism C ⟨X, ⟦Y⟧⟩ = ⟨X, compatibleQQFromTerm Y⟩ :=
  rfl

@[simp]
lemma termSigmaQuotientEquivQQMorphism_symm_mk (X : ObjExtStructure C)
    (Z : QQMorphismStructure X) :
    (termSigmaQuotientEquivQQMorphism C).symm ⟨X, Z⟩ = ⟨X, ⟦compatibleTermFromQQ Z⟧⟩ :=
  rfl

/-- Bundled pair `(X, Y)` of an object extension structure and a term-structure over `X`. -/
@[ext]
structure ObjExtTermObj (C : Type u) [Category.{v} C] : Type (max u (v + 1)) where
  /-- The underlying object extension structure. -/
  toObjExt : ObjExtStructure C
  /-- The term-structure over `toObjExt`. -/
  toTerm : TermStructure toObjExt

/-- Isomorphism between pairs `(X₁, Y₁)` and `(X₂, Y₂)` in `ObjExtTermObj C`: strict equality
`X₁ = X₂` of object extension structures together with a `TermStructureIso` over `X₂`. -/
@[ext]
structure ObjExtTermIso (P₁ P₂ : ObjExtTermObj C) : Type (max u v) where
  /-- Equality of the underlying object extension structures. -/
  objExtEq : P₁.toObjExt = P₂.toObjExt
  /-- Term-structure isomorphism over the identified object extension structure. -/
  termIso : TermStructureIso (objExtEq ▸ P₁.toTerm) P₂.toTerm

/-- Every hom-type in `ObjExtTermIso P₁ P₂` is a subsingleton. -/
instance instSubsingletonObjExtTermIso (P₁ P₂ : ObjExtTermObj C) :
    Subsingleton (ObjExtTermIso P₁ P₂) :=
  ⟨fun ⟨h₁, t₁⟩ ⟨h₂, t₂⟩ ↦ by
    have hh : h₁ = h₂ := Subsingleton.elim _ _
    subst hh
    exact congrArg (ObjExtTermIso.mk h₁) (Subsingleton.elim t₁ t₂)⟩

/-- Inverse of an `ObjExtTermIso`. -/
@[expose] def ObjExtTermIso.symm {P₁ P₂ : ObjExtTermObj C} (e : ObjExtTermIso P₁ P₂) :
    ObjExtTermIso P₂ P₁ :=
  ⟨e.objExtEq.symm, by
    obtain ⟨X₁, Y₁⟩ := P₁
    obtain ⟨X₂, Y₂⟩ := P₂
    obtain ⟨h, t⟩ := e
    dsimp only at h t
    subst h
    exact t.symm⟩

/-- Composition of `ObjExtTermIso`s. -/
@[expose] def ObjExtTermIso.trans {P₁ P₂ P₃ : ObjExtTermObj C}
    (e₁ : ObjExtTermIso P₁ P₂) (e₂ : ObjExtTermIso P₂ P₃) : ObjExtTermIso P₁ P₃ :=
  ⟨e₁.objExtEq.trans e₂.objExtEq, by
    obtain ⟨X₁, Y₁⟩ := P₁
    obtain ⟨X₂, Y₂⟩ := P₂
    obtain ⟨X₃, Y₃⟩ := P₃
    obtain ⟨h₁, t₁⟩ := e₁
    obtain ⟨h₂, t₂⟩ := e₂
    dsimp only at h₁ h₂ t₁ t₂
    subst h₁ h₂
    exact t₁.trans t₂⟩

/-- Groupoid structure on `ObjExtTermObj C` whose morphisms are `ObjExtTermIso`. -/
instance instGroupoidObjExtTermObj : Groupoid.{max u v} (ObjExtTermObj C) where
  Hom P₁ P₂ := ObjExtTermIso P₁ P₂
  id P := ⟨rfl, TermStructureIso.refl P.toTerm⟩
  comp e₁ e₂ := ObjExtTermIso.trans e₁ e₂
  inv e := ObjExtTermIso.symm e
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _
  inv_comp _ := Subsingleton.elim _ _
  comp_inv _ := Subsingleton.elim _ _

/-- Every hom-type in `ObjExtTermObj C` is a subsingleton. -/
instance instSubsingletonObjExtTermObjHom (P₁ P₂ : ObjExtTermObj C) :
    Subsingleton (P₁ ⟶ P₂) :=
  instSubsingletonObjExtTermIso P₁ P₂

/-- Equivalence relation on `(Σ X : ObjExtStructure C, TermStructure X)` identifying pairs with
equal object extension structure and isomorphic term-structures. -/
@[expose] def objExtTermSetoid (C : Type u) [Category.{v} C] :
    Setoid (Σ X : ObjExtStructure C, TermStructure X) where
  r P₁ P₂ := Nonempty (ObjExtTermIso ⟨P₁.1, P₁.2⟩ ⟨P₂.1, P₂.2⟩)
  iseqv :=
    { refl := fun P ↦ ⟨⟨rfl, TermStructureIso.refl P.2⟩⟩
      symm := fun ⟨e⟩ ↦ ⟨ObjExtTermIso.symm e⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨ObjExtTermIso.trans e₁ e₂⟩ }

@[simp, grind =]
lemma objExtTermSetoid_iff {P₁ P₂ : Σ X : ObjExtStructure C, TermStructure X} :
    (objExtTermSetoid C).r P₁ P₂ ↔ Nonempty (ObjExtTermIso ⟨P₁.1, P₁.2⟩ ⟨P₂.1, P₂.2⟩) :=
  Iff.rfl

/-- Isomorphic `(X, Y)` pairs induce equal `(X, compatibleQQFromTerm Y)` pairs. -/
lemma compatibleQQFromTerm_sigma_eq_of_iso {P₁ P₂ : ObjExtTermObj C}
    (e : ObjExtTermIso P₁ P₂) :
    (⟨P₁.toObjExt, compatibleQQFromTerm P₁.toTerm⟩ :
      Σ X : ObjExtStructure C, QQMorphismStructure X) =
      ⟨P₂.toObjExt, compatibleQQFromTerm P₂.toTerm⟩ := by
  obtain ⟨X₁, Y₁⟩ := P₁
  obtain ⟨X₂, Y₂⟩ := P₂
  obtain ⟨h, t⟩ := e
  dsimp only at h t
  subst h
  rw [compatibleQQFromTerm_eq_iff_nonempty_iso.mpr ⟨t⟩]

/-- Problem 3.16 (`problem:weq-term-qmor`) / Construction 3.17
(`construction:weq-term-qmor`, `weq_cwf'_sty'`): total-space groupoid equivalence between
`ObjExtTermObj C` and `Discrete (Σ X : ObjExtStructure C, QQMorphismStructure X)`, preserving the
first component `ObjExtStructure C` on the nose. -/
@[expose] noncomputable def objExtTermGroupoidEquivObjExtQQ (C : Type u) [Category.{v} C] :
    ObjExtTermObj C ≌ Discrete (Σ X : ObjExtStructure C, QQMorphismStructure X) where
  functor :=
    { obj := fun P ↦ Discrete.mk ⟨P.toObjExt, compatibleQQFromTerm P.toTerm⟩
      map := fun e ↦ Discrete.eqToHom (compatibleQQFromTerm_sigma_eq_of_iso e)
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  inverse :=
    { obj := fun P ↦ ⟨P.as.1, compatibleTermFromQQ P.as.2⟩
      map := fun g ↦ eqToHom (congrArg
        (fun p : Σ X : ObjExtStructure C, QQMorphismStructure X ↦
          (⟨p.1, compatibleTermFromQQ p.2⟩ : ObjExtTermObj C)) (Discrete.eq_of_hom g))
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  unitIso := NatIso.ofComponents
    (fun P ↦ (Groupoid.isoEquivHom _ _).symm
      ⟨rfl, (compatibleTermFromQQCompatibleQQFromTermIso P.toTerm).symm⟩)
    (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents
    (fun P ↦ Discrete.eqToIso (by
      rcases P with ⟨⟨X, Z⟩⟩
      exact congrArg (fun z ↦ (⟨X, z⟩ : Σ X : ObjExtStructure C, QQMorphismStructure X))
        (compatibleQQFromTerm_compatibleTermFromQQ Z)))
    (fun _ ↦ Subsingleton.elim _ _)
  functor_unitIso_comp := fun _ ↦ Subsingleton.elim _ _

/-- Problem 3.16 (`problem:weq-term-qmor`) / Construction 3.17
(`construction:weq-term-qmor`, `weq_cwf'_sty'`): total-space quotient bijection between
isomorphism classes of pairs `(X, Y)` and pairs `(X, Z)`, acting as the identity on `X`. -/
@[expose] noncomputable def objExtTermQuotientEquivObjExtQQ (C : Type u) [Category.{v} C] :
    Quotient (objExtTermSetoid C) ≃ Σ X : ObjExtStructure C, QQMorphismStructure X where
  toFun := Quotient.lift (fun P ↦ ⟨P.1, compatibleQQFromTerm P.2⟩)
    fun _ _ ⟨e⟩ ↦ compatibleQQFromTerm_sigma_eq_of_iso e
  invFun P := ⟦⟨P.1, compatibleTermFromQQ P.2⟩⟧
  left_inv := Quotient.ind fun ⟨_, Y⟩ ↦
    Quotient.sound ⟨⟨rfl, compatibleTermFromQQCompatibleQQFromTermIso Y⟩⟩
  right_inv := fun ⟨X, Z⟩ ↦
    congrArg (fun z ↦ (⟨X, z⟩ : Σ X : ObjExtStructure C, QQMorphismStructure X))
      (compatibleQQFromTerm_compatibleTermFromQQ Z)

@[simp]
lemma objExtTermQuotientEquivObjExtQQ_mk (X : ObjExtStructure C) (Y : TermStructure X) :
    objExtTermQuotientEquivObjExtQQ C ⟦⟨X, Y⟩⟧ = ⟨X, compatibleQQFromTerm Y⟩ :=
  rfl

@[simp]
lemma objExtTermQuotientEquivObjExtQQ_symm_mk (X : ObjExtStructure C)
    (Z : QQMorphismStructure X) :
    (objExtTermQuotientEquivObjExtQQ C).symm ⟨X, Z⟩ = ⟦⟨X, compatibleTermFromQQ Z⟩⟧ :=
  rfl

end Problem16

section TerminalCategoryExample

open CategoryTheory.Limits

/-- Example 3.20 (`ex:no-bijec-in-zf`): the terminal type presheaf on the terminal category
`Discrete PUnit.{v + 1}`. -/
@[expose] def terminalTy : (Discrete PUnit.{v + 1})ᵒᵖ ⥤ Type v :=
  (Functor.const _).obj PUnit.{v + 1}

/-- Example 3.20 (`ex:no-bijec-in-zf`): the canonical object extension structure on
`Discrete PUnit.{v + 1}` with terminal type presheaf `terminalTy`. -/
@[expose] def terminalObjExt : ObjExtStructure (Discrete PUnit.{v + 1}) where
  ty := terminalTy.{v}
  ext _ _ := Discrete.mk PUnit.unit
  π _ := 𝟙 _

/-- Example 3.20 (`ex:no-bijec-in-zf`): there is a unique object extension structure on
`Discrete PUnit.{v + 1}` extending `terminalTy`. -/
theorem terminalObjExt_eq_of_ty_eq (X : ObjExtStructure (Discrete PUnit.{v + 1}))
    (hty : X.ty = terminalTy.{v}) : X = terminalObjExt.{v} := by
  obtain ⟨ty, ext, π⟩ := X
  dsimp only at hty
  subst hty
  have hext : ext = fun _ _ ↦ Discrete.mk PUnit.unit :=
    funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
  subst hext
  have hπ : @π = fun _ _ ↦ 𝟙 _ :=
    funext fun Γ ↦ funext fun _ ↦ by
      rcases Γ with ⟨⟨⟩⟩
      exact Subsingleton.elim _ _
  subst hπ
  rfl

/-- Example 3.20 (`ex:no-bijec-in-zf`): bundled uniqueness of the object extension
structure on `(Discrete PUnit.{v + 1}, terminalTy)`. -/
instance instUniqueObjExtTerminalTy :
    Unique { X : ObjExtStructure (Discrete PUnit.{v + 1}) // X.ty = terminalTy.{v} } where
  default := ⟨terminalObjExt.{v}, rfl⟩
  uniq X := Subtype.ext (terminalObjExt_eq_of_ty_eq X.1 X.2)

/-- Example 3.20 (`ex:no-bijec-in-zf`): there is a unique `q`-morphism structure on
`terminalObjExt`. -/
instance instUniqueQQMorphismTerminalObjExt :
    Unique (QQMorphismStructure terminalObjExt.{v}) where
  default :=
    { q := fun _ _ ↦ 𝟙 _
      isPullback := fun {Γ' Γ} f _ ↦ by
        rcases Γ' with ⟨⟨⟩⟩
        rcases Γ with ⟨⟨⟩⟩
        have hf : f = 𝟙 _ := Subsingleton.elim _ _
        subst hf
        exact IsPullback.of_id_snd
      q_id := fun _ ↦ Subsingleton.elim _ _
      q_comp := fun _ _ _ ↦ Subsingleton.elim _ _ }
  uniq Z := QQMorphismStructure.ext fun _ _ ↦ Subsingleton.elim _ _

/-- In any term-structure over `terminalObjExt`, every element of the term set equals `Y.te`. -/
lemma terminalObjExt_term_eq (Y : TermStructure terminalObjExt.{v})
    (t : Y.tm.obj (op (Discrete.mk PUnit.unit))) :
    t = Y.te (Γ := Discrete.mk PUnit.unit) PUnit.unit := by
  let u0 : Discrete PUnit.{v + 1} := Discrete.mk PUnit.unit
  have hpb := Y.isPullback (Γ := u0) PUnit.unit
  have hw : yonedaEquiv.symm t ≫ Y.p = 𝟙 (yoneda.obj u0) ≫ yonedaEquiv.symm PUnit.unit :=
    yonedaEquiv.injective (Subsingleton.elim (α := PUnit.{v + 1}) _ _)
  let l : yoneda.obj u0 ⟶ yoneda.obj u0 := hpb.lift (yonedaEquiv.symm t) (𝟙 _) hw
  have hl : l = 𝟙 (yoneda.obj u0) :=
    yonedaEquiv.injective (Subsingleton.elim (α := u0 ⟶ u0) _ _)
  have hfst : l ≫ yonedaEquiv.symm (Y.te (Γ := u0) PUnit.unit) = yonedaEquiv.symm t :=
    hpb.lift_fst (yonedaEquiv.symm t) (𝟙 _) hw
  rw [hl, Category.id_comp] at hfst
  exact (yonedaEquiv.symm.injective hfst).symm

/-- Example 3.20 (`ex:no-bijec-in-zf`): term-structures on `terminalObjExt` correspond
precisely to singleton types in `Type v`. -/
@[expose] def termStructureTerminalObjExtEquiv :
    TermStructure terminalObjExt.{v} ≃ Σ T : Type v, Unique T where
  toFun Y :=
    ⟨Y.tm.obj (op (Discrete.mk PUnit.unit)),
      { default := Y.te (Γ := Discrete.mk PUnit.unit) PUnit.unit
        uniq := terminalObjExt_term_eq Y }⟩
  invFun P :=
    let pMap : (Functor.const (Discrete PUnit.{v + 1})ᵒᵖ).obj P.1 ⟶ terminalTy.{v} :=
      { app := fun _ ↦ ↾fun _ ↦ PUnit.unit
        naturality := fun _ _ _ ↦ rfl }
    { tm := (Functor.const _).obj P.1
      p := pMap
      te := fun _ ↦ P.2.default
      p_te := fun _ ↦ rfl
      isPullback := fun {Γ} A ↦ by
        rcases Γ with ⟨⟨⟩⟩
        let u0 : Discrete PUnit.{v + 1} := Discrete.mk PUnit.unit
        let F : (Discrete PUnit.{v + 1})ᵒᵖ ⥤ Type v := (Functor.const _).obj P.1
        have hw : yonedaEquiv.symm (P.2.default : F.obj (op u0)) ≫ pMap =
            yoneda.map (terminalObjExt.π A) ≫ yonedaEquiv.symm A :=
          yonedaEquiv.injective (Subsingleton.elim (α := PUnit.{v + 1}) _ _)
        refine IsPullback.mk ⟨hw⟩ ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.snd) ?_ ?_ ?_⟩
        · intro s
          refine NatTrans.ext (funext fun X ↦
            ConcreteCategory.ext (TypeCat.Fun.ext (funext fun _ ↦ ?_)))
          exact (P.2.uniq _).trans (P.2.uniq _).symm
        · intro s
          change s.snd ≫ yoneda.map (𝟙 u0) = s.snd
          simp
        · intro s m _ hm
          change m ≫ yoneda.map (𝟙 u0) = s.snd at hm
          simpa using hm }
  left_inv Y := by
    let u0 : Discrete PUnit.{v + 1} := Discrete.mk PUnit.unit
    have htm : (Functor.const (Discrete PUnit.{v + 1})ᵒᵖ).obj (Y.tm.obj (op u0)) = Y.tm :=
      CategoryTheory.Functor.ext
        (fun X ↦ by rcases X with ⟨⟨⟨⟩⟩⟩; rfl)
        (fun X₁ X₂ f ↦ by
          rcases X₁ with ⟨⟨⟨⟩⟩⟩
          rcases X₂ with ⟨⟨⟨⟩⟩⟩
          have hf : f = 𝟙 _ := Subsingleton.elim _ _
          subst hf
          simp)
    refine TermStructure.ext_eq_of_eqToHom htm ?_ ?_
    · refine NatTrans.ext (funext fun X ↦
        ConcreteCategory.ext (TypeCat.Fun.ext (funext fun _ ↦
          Subsingleton.elim (α := PUnit.{v + 1}) _ _)))
    · intro Γ A
      rcases Γ with ⟨⟨⟩⟩
      exact (terminalObjExt_term_eq Y _).trans (terminalObjExt_term_eq Y _).symm
  right_inv P := by
    rcases P with ⟨T, hT⟩
    exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))

/-- Example 3.20 (`ex:no-bijec-in-zf`, exact criterion): on `terminalObjExt`, a bijection
between term-structures and `q`-morphism structures exists iff all singleton types in `Type v`
are equal. -/
theorem nonempty_termEquivQQMorphism_terminalObjExt_iff :
    Nonempty (TermStructure terminalObjExt.{v} ≃ QQMorphismStructure terminalObjExt.{v}) ↔
      ∀ (T₁ T₂ : Type v), Unique T₁ → Unique T₂ → T₁ = T₂ := by
  constructor
  · rintro ⟨e⟩ T₁ T₂ h₁ h₂
    let e' : (Σ T : Type v, Unique T) ≃ QQMorphismStructure terminalObjExt.{v} :=
      termStructureTerminalObjExtEquiv.{v}.symm.trans e
    have hSub : Subsingleton (Σ T : Type v, Unique T) :=
      e'.injective.subsingleton
    exact congrArg Sigma.fst (hSub.allEq ⟨T₁, h₁⟩ ⟨T₂, h₂⟩)
  · intro hAll
    have hSub : Subsingleton (Σ T : Type v, Unique T) :=
      ⟨fun ⟨T₁, h₁⟩ ⟨T₂, h₂⟩ ↦ by
        have hT : T₁ = T₂ := hAll T₁ T₂ h₁ h₂
        subst hT
        exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim h₁ h₂))⟩
    have hU : Unique (TermStructure terminalObjExt.{v}) :=
      { default := termStructureTerminalObjExtEquiv.{v}.symm ⟨PUnit.{v + 1}, inferInstance⟩
        uniq := fun Y ↦ termStructureTerminalObjExtEquiv.{v}.injective (hSub.allEq _ _) }
    exact ⟨{ toFun := fun _ ↦ default
             invFun := fun _ ↦ hU.default
             left_inv := fun Y ↦ (hU.uniq Y).symm
             right_inv := fun _ ↦ Subsingleton.elim _ _ }⟩

/-- Example 3.20 (`ex:no-bijec-in-zf`, separation consequence): whenever two distinct
singleton types exist in `Type v` (as in Grothendieck-universe semantics), there is no bijection
between term-structures and `q`-morphism structures on `terminalObjExt`. -/
theorem isEmpty_termEquivQQMorphism_terminalObjExt_of_distinct_singletons
    (h : ∃ T₁ T₂ : Type v, Nonempty (Unique T₁) ∧ Nonempty (Unique T₂) ∧ T₁ ≠ T₂) :
    IsEmpty (TermStructure terminalObjExt.{v} ≃ QQMorphismStructure terminalObjExt.{v}) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨T₁, T₂, ⟨h₁⟩, ⟨h₂⟩, hne⟩ := h
  exact hne (nonempty_termEquivQQMorphism_terminalObjExt_iff.{v}.mp ⟨e⟩ T₁ T₂ h₁ h₂)

end TerminalCategoryExample

end Papers.arxiv_1705_04310
