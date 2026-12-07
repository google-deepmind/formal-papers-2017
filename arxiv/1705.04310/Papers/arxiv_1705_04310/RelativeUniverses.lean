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

public import Papers.arxiv_1705_04310.UnivalentCategories
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Relative Universes and Transfer Constructions

Formalization of Section 4 of Benedikt Ahrens, Peter LeFanu Lumsdaine, and Vladimir Voevodsky,
*Categorical structures for type theory in univalent foundations* (`arXiv:1705.04310v2`,
`ALV1-lmcs.tex`, 2018-09-08): universes and weak universes relative to a functor `J : C ⥤ D`,
functoriality data for faithful and fully faithful `J`, uniqueness properties in both the strict
gaunt setting and the `PathGroupoid`/groupoid setting, and transfer constructions along squares of
functors commuting up to natural isomorphism `α : J ⋙ S ≅ R ⋙ J'`.

## Main declarations

- **J-pullbacks, relative universes, and functoriality**:
  - `FPullback`, `FPullback.w`, `FPullback.ext_eq`, `FPullback.ofIso`, `FPullback.ofArrowIso`.
  - `RelUniverse`, `WeakRelUniverse`, `weakRelUniverse_def`, `weakRelUniverse_iff`,
    `RelUniverse.toWeakRelUniverse`, `weakRelUniverse_of_arrowIso`,
    `weakRelUniverse_iff_of_arrowIso`.
  - `RelUniverseFunctoriality`, `RelUniverseFunctoriality.subsingleton_of_faithful`,
    `RelUniverseFunctoriality.uniqueOfFullyFaithful`.
- **Uniqueness and equivalences**:
  - `FPullbackIso`, `FPullbackIso.refl`, `FPullbackIso.symm`, `FPullbackIso.trans`,
    `FPullbackIso.canonical`, `FPullbackIso.existsUnique`, `FPullback.existsUnique_iso`.
  - Strict gaunt results: `FPullback.subsingleton_of_isGauntCategory`,
    `RelUniverse.subsingleton_of_isGauntCategory`, `relUniverseEquivWeakOfIsGauntCategory`,
    `sigmaRelUniverseEquivWeakOfIsGauntCategory`.
  - Path groupoid and groupoid results: `FPullback.existsUnique_path`, `RelUniverseObj`,
    `RelUniverseIso`, `instGroupoidRelUniverseObj`, `RelUniverseObj.existsUnique_hom`,
    `relUniverseGroupoidEquivWeak`, `RelUniversePathObj`, `RelUniversePathIso`,
    `RelUniversePathObj.existsUnique_hom`, `relUniversePathGroupoidEquivWeak`,
    `ArrowRelUnivObj`, `ArrowRelUnivIso`, `instGroupoidArrowRelUnivObj`, `arrowRelUnivSetoid`,
    `arrowRelUnivForgetToWeak`, `ArrowRelUnivPathObj`, `ArrowRelUnivPathIso`,
    `instGroupoidArrowRelUnivPathObj`, `arrowRelUnivPathSetoid`,
    `arrowRelUnivPathGroupoidEquivWeak`, `arrowRelUnivPathQuotientEquivWeak`.
- **Transfer constructions**:
  - `transferFPullback`, `transferRelUniverseSplit`, `weakRelUniverse_transfer`,
    `weakRelUniverse_iff_map`, `weakRelUniverse_iff_map_of_isEquivalence`,
    `transferRelUniverseOfEssSurj`, `transferRelUniverseOfEssSurj_unique_iso`,
    `transferRelUniverseOfEssSurj_unique_path`,
    `transferRelUniverseOfEssSurj_eq_of_isGauntCategory`.
  - `WeakRelUnivObj`, `WeakRelUnivIso`, `instGroupoidWeakRelUnivObj`, `weakRelUnivSetoid`,
    `isGauntCategory_arrow`, `equivOfIsEquivalenceOfIsGaunt`,
    `weakRelUniverseEquivOfIsGauntCategory`, `weakRelUnivGroupoidEquivOfEquivalence`,
    `weakRelUnivGroupoidEquiv`, `weakRelUnivQuotientEquiv`.

## Source correspondence

- `ALV1-lmcs.tex` (`arXiv:1705.04310v2`, 2018-09-08), Section 4 (*Relative universes and a
  transfer construction*, lines 726–964):
  - Definition 4.1 (`def:rel.univ.comp.struct`, `fpullback`): `FPullback`.
  - Definition 4.2 (`def:rel.univ.struct`, `relative_universe`, `weak_relative_universe`) and
    Remark (`isaprop_functorial_structure_relu`, `iscontr_functorial_structure_relu`):
    `RelUniverse`, `WeakRelUniverse`, `RelUniverse.toWeakRelUniverse`,
    `RelUniverseFunctoriality`, `RelUniverseFunctoriality.subsingleton_of_faithful`,
    `RelUniverseFunctoriality.uniqueOfFullyFaithful`.
  - Lemma 4.3 (`lem:pb.univ.isaprop`, `isaprop_rel_universe_structure`): `FPullbackIso`,
    `FPullbackIso.existsUnique`, `FPullback.subsingleton_of_isGauntCategory`,
    `RelUniverse.subsingleton_of_isGauntCategory`, `FPullback.existsUnique_path`,
    `RelUniversePathObj.existsUnique_hom`.
  - Corollary 4.4 (`cor:weq.relu.relwku`, `weq_relative_universe_weak_relative_universe`):
    `relUniverseEquivWeakOfIsGauntCategory`, `relUniverseGroupoidEquivWeak`,
    `relUniversePathGroupoidEquivWeak`, `sigmaRelUniverseEquivWeakOfIsGauntCategory`,
    `arrowRelUnivPathGroupoidEquivWeak`, `arrowRelUnivPathQuotientEquivWeak`.
  - Problem 4.5 (`problem:universe.transfer.concrete`) and Construction 4.6
    (`constr:universe.transfer.concrete`, `rel_universe_structure_induced_with_ess_split`):
    `transferRelUniverseSplit`.
  - Problem 4.7 (`problem:universe.struct.on`) and Construction 4.8
    (`constr:universe.struct.on`, `rel_universe_structure_induced_with_ess_surj`):
    `transferRelUniverseOfEssSurj`, `transferRelUniverseOfEssSurj_unique_iso`,
    `transferRelUniverseOfEssSurj_unique_path`,
    `transferRelUniverseOfEssSurj_eq_of_isGauntCategory`.
  - Lemma 4.9 (`lemma:transfer_relwku`, `is_universe_transfer`): `weakRelUniverse_transfer`.
  - Lemma 4.10 (`lemma:transfer_relwku_equiv`, `isweq_is_universe_transfer`):
    `weakRelUniverse_iff_map`.
  - Problem 4.11 (`problem:weq.wkrelu.transfer`) and Construction 4.12
    (`constr:weq.wkrelu.transfer`, `weq_weak_relative_universe_transfer`):
    `WeakRelUnivObj`, `WeakRelUnivIso`, `weakRelUnivSetoid`,
    `weakRelUniverseEquivOfIsGauntCategory`, `weakRelUnivGroupoidEquiv`,
    `weakRelUnivQuotientEquiv`.
-/

public section

namespace Papers.arxiv_1705_04310

open CategoryTheory CategoryTheory.Limits

universe w v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

section RelativeUniversesSection

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Definition 4.1 (`def:rel.univ.comp.struct`): a `J`-pullback (`fpullback`) of an arrow
`p : Arrow D` along a morphism `f : J.obj X ⟶ p.right`: an object `dom : C` with `proj : dom ⟶ X`
and `top : J.obj dom ⟶ p.left` forming `IsPullback top (J.map proj) p.hom f`. -/
structure FPullback (J : C ⥤ D) (p : Arrow D) {X : C} (f : J.obj X ⟶ p.right) :
    Type (max u₁ v₁ v₂) where
  /-- The pulled-back domain object in `C`. -/
  dom : C
  /-- The projection morphism `dom ⟶ X` in `C`. -/
  proj : dom ⟶ X
  /-- The top morphism `J.obj dom ⟶ p.left` in `D`. -/
  top : J.obj dom ⟶ p.left
  /-- Proof that the square formed by `top`, `J.map proj`, `p.hom`, and `f` is a pullback. -/
  isPullback : IsPullback top (J.map proj) p.hom f

namespace FPullback

variable {J : C ⥤ D} {p : Arrow D} {X : C} {f : J.obj X ⟶ p.right}

/-- Commutativity of the underlying square of a `J`-pullback. -/
@[reassoc (attr := simp)]
lemma w (F : FPullback J p f) : F.top ≫ p.hom = J.map F.proj ≫ f :=
  F.isPullback.w

/-- Extensionality for `FPullback` using `eqToHom` along an equality of domains. -/
lemma ext_eq {F₁ F₂ : FPullback J p f} (hdom : F₁.dom = F₂.dom)
    (hproj : F₁.proj = eqToHom hdom ≫ F₂.proj)
    (htop : F₁.top = J.map (eqToHom hdom) ≫ F₂.top) : F₁ = F₂ := by
  obtain ⟨d₁, p₁, t₁, _⟩ := F₁
  obtain ⟨d₂, p₂, t₂, _⟩ := F₂
  simp only at hdom
  subst hdom
  simp only [eqToHom_refl, Category.id_comp, CategoryTheory.Functor.map_id] at hproj htop
  subst hproj htop
  rfl

/-- Transport a `J`-pullback along an isomorphism `e : Y ≅ F.dom` in `C`. -/
@[expose, simps]
def ofIso (F : FPullback J p f) {Y : C} (e : Y ≅ F.dom) : FPullback J p f where
  dom := Y
  proj := e.hom ≫ F.proj
  top := J.map e.hom ≫ F.top
  isPullback :=
    F.isPullback.of_iso' (J.mapIso e) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)

/-- Transport a `J`-pullback across an isomorphism `φ : p ≅ q` in `Arrow D`. -/
@[expose, simps]
def ofArrowIso {p q : Arrow D} (φ : p ≅ q) {X : C} {f : J.obj X ⟶ q.right}
    (F : FPullback J p (f ≫ φ.inv.right)) : FPullback J q f where
  dom := F.dom
  proj := F.proj
  top := F.top ≫ φ.hom.left
  isPullback :=
    F.isPullback.of_iso (Iso.refl _) (Arrow.leftFunc.mapIso φ) (Iso.refl _)
      (Arrow.rightFunc.mapIso φ) (by simp) (by simp) (by simp [Arrow.w]) (by simp)

end FPullback

/-- Definition 4.2 (`def:rel.univ.struct`): a `J`-relative universe structure
(`relative_universe`) on `p : Arrow D`, providing a chosen `J`-pullback for every `X : C` and
`f : J.obj X ⟶ p.right`. -/
@[ext]
structure RelUniverse (J : C ⥤ D) (p : Arrow D) : Type (max u₁ v₁ v₂) where
  /-- Chosen `J`-pullback of `p` along every morphism `f : J.obj X ⟶ p.right`. -/
  pullback : ∀ {X : C} (f : J.obj X ⟶ p.right), FPullback J p f

/-- Definition 4.2 (`def:rel.univ.struct`): an arrow `p : Arrow D` is a weak universe
relative to `J : C ⥤ D` (`weak_relative_universe`) if every morphism `f : J.obj X ⟶ p.right`
admits at least one `J`-pullback. -/
@[expose] def WeakRelUniverse (J : C ⥤ D) (p : Arrow D) : Prop :=
  ∀ {X : C} (f : J.obj X ⟶ p.right), Nonempty (FPullback J p f)

lemma weakRelUniverse_def (J : C ⥤ D) (p : Arrow D) :
    WeakRelUniverse J p = ∀ {X : C} (f : J.obj X ⟶ p.right), Nonempty (FPullback J p f) :=
  rfl

@[simp, grind =]
theorem weakRelUniverse_iff (J : C ⥤ D) (p : Arrow D) :
    WeakRelUniverse J p ↔ ∀ {X : C} (f : J.obj X ⟶ p.right), Nonempty (FPullback J p f) :=
  Iff.rfl

/-- Forget the chosen `J`-pullbacks of a `RelUniverse` to obtain `WeakRelUniverse`. -/
theorem RelUniverse.toWeakRelUniverse {J : C ⥤ D} {p : Arrow D} (U : RelUniverse J p) :
    WeakRelUniverse J p :=
  fun f ↦ ⟨U.pullback f⟩

/-- `WeakRelUniverse` is preserved under isomorphism in `Arrow D`. -/
theorem weakRelUniverse_of_arrowIso {J : C ⥤ D} {p q : Arrow D} (φ : p ≅ q)
    (hp : WeakRelUniverse J p) : WeakRelUniverse J q := by
  intro X f
  obtain ⟨F⟩ := hp (f ≫ φ.inv.right)
  exact ⟨FPullback.ofArrowIso φ F⟩

/-- `WeakRelUniverse` is invariant under isomorphism in `Arrow D`. -/
theorem weakRelUniverse_iff_of_arrowIso {J : C ⥤ D} {p q : Arrow D} (φ : p ≅ q) :
    WeakRelUniverse J p ↔ WeakRelUniverse J q :=
  ⟨weakRelUniverse_of_arrowIso φ, weakRelUniverse_of_arrowIso φ.symm⟩

/-- Functoriality data on a `J`-relative universe structure `U : RelUniverse J p` (Remark after
Definition 4.2): lifts of morphisms `g : Y ⟶ X` in `C` to morphisms between pulled-back domains
compatible with projections and top maps. -/
@[ext]
structure RelUniverseFunctoriality {J : C ⥤ D} {p : Arrow D} (U : RelUniverse J p) :
    Type (max u₁ v₁ v₂) where
  /-- Induced morphism between pulled-back domains for `g : Y ⟶ X` and `f : J.obj X ⟶ p.right`. -/
  map : ∀ {Y X : C} (g : Y ⟶ X) (f : J.obj X ⟶ p.right),
    (U.pullback (J.map g ≫ f)).dom ⟶ (U.pullback f).dom
  /-- Naturality of the display projections with respect to `map`. -/
  map_proj : ∀ {Y X : C} (g : Y ⟶ X) (f : J.obj X ⟶ p.right),
    map g f ≫ (U.pullback f).proj = (U.pullback (J.map g ≫ f)).proj ≫ g
  /-- Compatibility of `J.map (map g f)` with the top morphisms into `p.left`. -/
  map_top : ∀ {Y X : C} (g : Y ⟶ X) (f : J.obj X ⟶ p.right),
    J.map (map g f) ≫ (U.pullback f).top = (U.pullback (J.map g ≫ f)).top

namespace RelUniverseFunctoriality

/-- Remark after Definition 4.2 (`isaprop_functorial_structure_relu`): when `J` is faithful,
functoriality data on a `J`-relative universe structure `U` is a subsingleton. -/
theorem subsingleton_of_faithful {J : C ⥤ D} {p : Arrow D} [J.Faithful] (U : RelUniverse J p) :
    Subsingleton (RelUniverseFunctoriality U) where
  allEq F₁ F₂ := by
    ext Y X g f
    apply J.map_injective
    apply (U.pullback f).isPullback.hom_ext
    · rw [F₁.map_top, F₂.map_top]
    · rw [← J.map_comp, ← J.map_comp, F₁.map_proj, F₂.map_proj]

/-- Remark after Definition 4.2 (`iscontr_functorial_structure_relu`): when `J` is fully faithful,
every `J`-relative universe structure `U` carries unique functoriality data. -/
@[expose, instance_reducible]
noncomputable def uniqueOfFullyFaithful {J : C ⥤ D} {p : Arrow D} [J.Full] [J.Faithful]
    (U : RelUniverse J p) : Unique (RelUniverseFunctoriality U) where
  default :=
    let liftD := fun {Y X : C} (g : Y ⟶ X) (f : J.obj X ⟶ p.right) ↦
      (U.pullback f).isPullback.lift
        (U.pullback (J.map g ≫ f)).top
        (J.map ((U.pullback (J.map g ≫ f)).proj ≫ g))
        (by rw [(U.pullback (J.map g ≫ f)).w, J.map_comp, Category.assoc])
    { map := fun g f ↦ J.preimage (liftD g f)
      map_proj := fun g f ↦ J.map_injective (by
        rw [J.map_comp, J.map_preimage]
        exact (U.pullback f).isPullback.lift_snd _ _ _)
      map_top := fun g f ↦ by
        rw [J.map_preimage]
        exact (U.pullback f).isPullback.lift_fst _ _ _ }
  uniq F := (subsingleton_of_faithful U).allEq F _

end RelUniverseFunctoriality

end RelativeUniversesSection

section UniquenessSection

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

section FPullbackIsoSection

variable {J : C ⥤ D} {p : Arrow D} {X : C} {f : J.obj X ⟶ p.right}

/-- An isomorphism between two `J`-pullbacks `F₁, F₂ : FPullback J p f` consists of an
isomorphism `iso : F₁.dom ≅ F₂.dom` in `C` commuting with the projection and top morphisms. -/
@[ext]
structure FPullbackIso (F₁ F₂ : FPullback J p f) : Type v₁ where
  /-- The underlying isomorphism between domains in `C`. -/
  iso : F₁.dom ≅ F₂.dom
  /-- Compatibility with the projection morphisms to `X`. -/
  proj_eq : iso.hom ≫ F₂.proj = F₁.proj
  /-- Compatibility with the top morphisms to `p.left`. -/
  top_eq : J.map iso.hom ≫ F₂.top = F₁.top

namespace FPullbackIso

attribute [reassoc (attr := simp)] proj_eq top_eq

/-- Inverse-projection compatibility of an `FPullbackIso`. -/
@[reassoc (attr := simp)]
lemma inv_proj_eq {F₁ F₂ : FPullback J p f} (φ : FPullbackIso F₁ F₂) :
    φ.iso.inv ≫ F₁.proj = F₂.proj := by
  simp [Iso.inv_comp_eq]

/-- Inverse-top compatibility of an `FPullbackIso`. -/
@[reassoc (attr := simp)]
lemma inv_top_eq {F₁ F₂ : FPullback J p f} (φ : FPullbackIso F₁ F₂) :
    J.map φ.iso.inv ≫ F₁.top = F₂.top := by
  rw [← φ.top_eq, ← Category.assoc, ← J.map_comp, Iso.inv_hom_id, J.map_id, Category.id_comp]

/-- Identity isomorphism of a `J`-pullback. -/
@[expose, simps]
def refl (F : FPullback J p f) : FPullbackIso F F where
  iso := Iso.refl F.dom
  proj_eq := Category.id_comp F.proj
  top_eq := by simp

/-- Symmetry of an isomorphism of `J`-pullbacks. -/
@[expose, simps]
def symm {F₁ F₂ : FPullback J p f} (φ : FPullbackIso F₁ F₂) : FPullbackIso F₂ F₁ where
  iso := φ.iso.symm
  proj_eq := φ.inv_proj_eq
  top_eq := φ.inv_top_eq

/-- Composition of isomorphisms of `J`-pullbacks. -/
@[expose, simps]
def trans {F₁ F₂ F₃ : FPullback J p f} (φ : FPullbackIso F₁ F₂) (ψ : FPullbackIso F₂ F₃) :
    FPullbackIso F₁ F₃ where
  iso := φ.iso ≪≫ ψ.iso
  proj_eq := by simp
  top_eq := by simp

section FullyFaithful

variable [J.Full] [J.Faithful]

/-- When `J` is fully faithful, any two `J`-pullbacks `F₁, F₂ : FPullback J p f` admit a
canonical `FPullbackIso` obtained by lifting the pullback comparison isomorphism along `J`. -/
@[expose]
noncomputable def canonical (F₁ F₂ : FPullback J p f) : FPullbackIso F₁ F₂ :=
  let eD := F₁.isPullback.isoIsPullback _ _ F₂.isPullback
  { iso := J.preimageIso eD
    proj_eq := J.map_injective (by simp [eD])
    top_eq := by simp [eD] }

/-- When `J` is fully faithful, there is at most one `FPullbackIso` between any two
`J`-pullbacks along `f`. -/
instance instSubsingleton (F₁ F₂ : FPullback J p f) : Subsingleton (FPullbackIso F₁ F₂) where
  allEq φ ψ := by
    ext
    apply J.map_injective
    apply F₂.isPullback.hom_ext
    · rw [φ.top_eq, ψ.top_eq]
    · rw [← J.map_comp, ← J.map_comp, φ.proj_eq, ψ.proj_eq]

/-- Lemma 4.3 (`lem:pb.univ.isaprop`): when `J` is fully faithful, any two `J`-pullbacks
`F₁, F₂ : FPullback J p f` admit a unique `FPullbackIso`. -/
theorem existsUnique (F₁ F₂ : FPullback J p f) :
    ∃ φ : FPullbackIso F₁ F₂, ∀ ψ : FPullbackIso F₁ F₂, ψ = φ :=
  ⟨canonical F₁ F₂, fun ψ ↦ Subsingleton.elim ψ _⟩

end FullyFaithful

end FPullbackIso

namespace FPullback

section FullyFaithful

variable [J.Full] [J.Faithful]

/-- Lemma 4.3 (`lem:pb.univ.isaprop`): when `J` is fully faithful, there is a unique
isomorphism `F₁.dom ≅ F₂.dom` in `C` compatible with projections and top morphisms along `f`. -/
theorem existsUnique_iso (F₁ F₂ : FPullback J p f) :
    ∃! e : F₁.dom ≅ F₂.dom, e.hom ≫ F₂.proj = F₁.proj ∧ J.map e.hom ≫ F₂.top = F₁.top := by
  obtain ⟨φ, hφ⟩ := FPullbackIso.existsUnique F₁ F₂
  refine ⟨φ.iso, ⟨φ.proj_eq, φ.top_eq⟩, fun e ⟨hp, ht⟩ ↦ ?_⟩
  exact congrArg FPullbackIso.iso (hφ ⟨e, hp, ht⟩)

private lemma iso_eq_eqToIso_of_isGaunt (hC : IsGauntCategory C) {a b : C} (e : a ≅ b) :
    ∃ h : a = b, e = eqToIso h := by
  have hab : a = b := ((isGauntCategory_iff C).mp hC).1 a b ⟨e⟩
  refine ⟨hab, ?_⟩
  subst hab
  exact (((isGauntCategory_iff C).mp hC).2 a).allEq e (eqToIso rfl)

/-- Lemma 4.3 (`lem:pb.univ.isaprop`): when `J` is fully faithful and `C` is gaunt,
any two `J`-pullbacks along `f` are equal. -/
theorem subsingleton_of_isGauntCategory (hC : IsGauntCategory C) :
    Subsingleton (FPullback J p f) where
  allEq F₁ F₂ := by
    obtain ⟨φ, _⟩ := FPullbackIso.existsUnique F₁ F₂
    obtain ⟨hdom, he⟩ := iso_eq_eqToIso_of_isGaunt hC φ.iso
    have hhom : φ.iso.hom = eqToHom hdom := by
      rw [he]
      rfl
    exact FPullback.ext_eq hdom (by rw [← hhom, φ.proj_eq]) (by rw [← hhom, φ.top_eq])

/-- Lemma 4.3 (`lem:pb.univ.isaprop`, `isaprop_rel_universe_structure`): for any
univalent `PathGroupoid` on `C`, when `J` is fully faithful, two `J`-pullbacks along `f` admit a
unique path in `G.Hom F₁.dom F₂.dom` compatible with projections and top morphisms. -/
theorem existsUnique_path {G : PathGroupoid.{w} C} (hG : G.IsUnivalent)
    (F₁ F₂ : FPullback J p f) :
    ∃! q : G.Hom F₁.dom F₂.dom,
      (G.idToIso q).hom ≫ F₂.proj = F₁.proj ∧ J.map (G.idToIso q).hom ≫ F₂.top = F₁.top := by
  obtain ⟨e, ⟨hp, ht⟩, he⟩ := existsUnique_iso F₁ F₂
  let q := (hG.isoToPathEquiv F₁.dom F₂.dom).symm e
  refine ⟨q, ?_, fun q' ⟨hp', ht'⟩ ↦ ?_⟩
  · simp [q, hp, ht]
  · apply (hG.isoToPathEquiv F₁.dom F₂.dom).injective
    simpa [q] using he (G.idToIso q') ⟨hp', ht'⟩

end FullyFaithful

end FPullback

end FPullbackIsoSection

/-- Lemma 4.3 (`lem:pb.univ.isaprop`, `isaprop_rel_universe_structure`, gaunt
specialization): when `J : C ⥤ D` is fully faithful and `C` is gaunt, `RelUniverse J p` is a
subsingleton. -/
theorem RelUniverse.subsingleton_of_isGauntCategory (J : C ⥤ D) (p : Arrow D)
    [J.Full] [J.Faithful] (hC : IsGauntCategory C) :
    Subsingleton (RelUniverse J p) where
  allEq U₁ U₂ := by
    ext X f
    exact (FPullback.subsingleton_of_isGauntCategory hC).allEq _ _

/-- Corollary 4.4 (`cor:weq.relu.relwku`, `weq_relative_universe_weak_relative_universe`,
gaunt specialization): when `J : C ⥤ D` is fully faithful and `C` is gaunt, `RelUniverse J p` is
equivalent to `PLift (WeakRelUniverse J p)`. -/
noncomputable def relUniverseEquivWeakOfIsGauntCategory (J : C ⥤ D) (p : Arrow D)
    [J.Full] [J.Faithful] (hC : IsGauntCategory C) :
    RelUniverse J p ≃ PLift (WeakRelUniverse J p) where
  toFun U := ⟨U.toWeakRelUniverse⟩
  invFun h := ⟨fun f ↦ (h.down f).some⟩
  left_inv U := by
    have hSub := RelUniverse.subsingleton_of_isGauntCategory J p hC
    exact hSub.allEq _ _
  right_inv _ := rfl

@[simp]
theorem relUniverseEquivWeakOfIsGauntCategory_apply (J : C ⥤ D) (p : Arrow D)
    [J.Full] [J.Faithful] (hC : IsGauntCategory C) (U : RelUniverse J p) :
    relUniverseEquivWeakOfIsGauntCategory J p hC U = ⟨U.toWeakRelUniverse⟩ :=
  rfl

/-- Wrapper type equipping `RelUniverse J p` with the groupoid structure of pointwise
`FPullbackIso`s. -/
@[ext]
structure RelUniverseObj (J : C ⥤ D) (p : Arrow D) : Type (max u₁ v₁ v₂) where
  /-- The underlying `J`-relative universe structure on `p`. -/
  of : RelUniverse J p

/-- An isomorphism between two `J`-relative universe structures `U₁, U₂ : RelUniverseObj J p`
consists of a family of `FPullbackIso`s over all objects `X : C` and `f : J.obj X ⟶ p.right`. -/
@[ext]
structure RelUniverseIso {J : C ⥤ D} {p : Arrow D} (U₁ U₂ : RelUniverseObj J p) :
    Type (max u₁ v₁ v₂) where
  /-- Pointwise `FPullbackIso` at every `X : C` and `f : J.obj X ⟶ p.right`. -/
  pullbackIso : ∀ {X : C} (f : J.obj X ⟶ p.right),
    FPullbackIso (U₁.of.pullback f) (U₂.of.pullback f)

/-- Groupoid structure on `RelUniverseObj J p` with morphisms given by `RelUniverseIso`. -/
instance instGroupoidRelUniverseObj (J : C ⥤ D) (p : Arrow D) :
    Groupoid (RelUniverseObj J p) where
  Hom U₁ U₂ := RelUniverseIso U₁ U₂
  id U := ⟨fun f ↦ FPullbackIso.refl (U.of.pullback f)⟩
  comp φ ψ := ⟨fun f ↦ (φ.pullbackIso f).trans (ψ.pullbackIso f)⟩
  inv φ := ⟨fun f ↦ (φ.pullbackIso f).symm⟩
  id_comp φ := by
    apply RelUniverseIso.ext
    ext X f
    simp
  comp_id φ := by
    apply RelUniverseIso.ext
    ext X f
    simp
  assoc φ ψ χ := by
    apply RelUniverseIso.ext
    ext X f
    simp [Iso.trans_assoc]
  inv_comp φ := by
    apply RelUniverseIso.ext
    ext X f
    simp
  comp_inv φ := by
    apply RelUniverseIso.ext
    ext X f
    simp

@[ext]
lemma RelUniverseObj.hom_ext {J : C ⥤ D} {p : Arrow D} {U₁ U₂ : RelUniverseObj J p}
    {φ ψ : U₁ ⟶ U₂}
    (h : ∀ {X : C} (f : J.obj X ⟶ p.right), φ.pullbackIso f = ψ.pullbackIso f) :
    φ = ψ :=
  RelUniverseIso.ext (funext fun _ ↦ funext fun f ↦ h f)

/-- Lemma 4.3 (`lem:pb.univ.isaprop`, `isaprop_rel_universe_structure`): when `J` is
fully faithful, there is a unique isomorphism in `RelUniverseObj J p` between any two
`J`-relative universe structures on `p`. -/
theorem RelUniverseObj.existsUnique_hom {J : C ⥤ D} {p : Arrow D} [J.Full] [J.Faithful]
    (U₁ U₂ : RelUniverseObj J p) :
    ∃ φ : U₁ ⟶ U₂, ∀ ψ : U₁ ⟶ U₂, ψ = φ :=
  ⟨⟨fun _ ↦ FPullbackIso.canonical _ _⟩,
    fun _ ↦ RelUniverseObj.hom_ext fun _ ↦ Subsingleton.elim _ _⟩

/-- Corollary 4.4 (`cor:weq.relu.relwku`, `weq_relative_universe_weak_relative_universe`,
groupoid equivalence): when `J : C ⥤ D` is fully faithful, `RelUniverseObj J p` is equivalent to
`Discrete (PLift (WeakRelUniverse J p))`. -/
@[expose]
noncomputable def relUniverseGroupoidEquivWeak (J : C ⥤ D) (p : Arrow D)
    [J.Full] [J.Faithful] :
    RelUniverseObj J p ≌ Discrete (PLift (WeakRelUniverse J p)) where
  functor :=
    { obj U := Discrete.mk ⟨U.of.toWeakRelUniverse⟩
      map _ := 𝟙 _ }
  inverse :=
    { obj h := ⟨⟨fun f ↦ (h.as.down f).some⟩⟩
      map {x y} f := eqToHom (by
        have hxy : x = y := Discrete.ext (Discrete.eq_of_hom f)
        subst hxy
        rfl) }
  unitIso := NatIso.ofComponents
    (fun U ↦ Groupoid.isoEquivHom _ _ |>.symm ⟨fun _ ↦ FPullbackIso.canonical _ _⟩)
    (fun {_ _} _ ↦ RelUniverseObj.hom_ext fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents
    (fun h ↦ Discrete.eqToIso rfl)
    (fun _ ↦ Discrete.hom_eq)
  functor_unitIso_comp _ := Discrete.hom_eq

@[simp]
theorem relUniverseGroupoidEquivWeak_functor_obj (J : C ⥤ D) (p : Arrow D)
    [J.Full] [J.Faithful] (U : RelUniverseObj J p) :
    (relUniverseGroupoidEquivWeak J p).functor.obj U = Discrete.mk ⟨U.of.toWeakRelUniverse⟩ :=
  rfl

/-- Wrapper equipping `RelUniverse J p` with `G`-path morphisms over a fixed `PathGroupoid C`. -/
@[ext]
structure RelUniversePathObj {J : C ⥤ D} {p : Arrow D} (G : PathGroupoid.{w} C) :
    Type (max u₁ v₁ v₂) where
  /-- The underlying `J`-relative universe structure on `p`. -/
  of : RelUniverse J p

/-- A path-level isomorphism between two `RelUniversePathObj G` structures consists of a family
of paths in `G` whose induced isomorphisms give `FPullbackIso`s over every `X` and `f`. -/
@[ext]
structure RelUniversePathIso {J : C ⥤ D} {p : Arrow D} {G : PathGroupoid.{w} C}
    (U₁ U₂ : RelUniversePathObj (J := J) (p := p) G) : Type (max u₁ w v₂) where
  /-- Chosen path in `G` between the pulled-back domain objects at every `X` and `f`. -/
  path : ∀ {X : C} (f : J.obj X ⟶ p.right),
    G.Hom (U₁.of.pullback f).dom (U₂.of.pullback f).dom
  /-- The isomorphism induced by `path f` commutes with the projections to `X`. -/
  proj_eq : ∀ {X : C} (f : J.obj X ⟶ p.right),
    (G.idToIso (path f)).hom ≫ (U₂.of.pullback f).proj = (U₁.of.pullback f).proj
  /-- The isomorphism induced by `path f` commutes with the top morphisms to `p.left`. -/
  top_eq : ∀ {X : C} (f : J.obj X ⟶ p.right),
    J.map (G.idToIso (path f)).hom ≫ (U₂.of.pullback f).top = (U₁.of.pullback f).top

/-- Groupoid structure on `RelUniversePathObj G` using `G` paths on pulled-back domains. -/
instance instGroupoidRelUniversePathObj {J : C ⥤ D} {p : Arrow D} (G : PathGroupoid.{w} C) :
    Groupoid.{max u₁ w v₂} (RelUniversePathObj (J := J) (p := p) G) where
  Hom U₁ U₂ := RelUniversePathIso U₁ U₂
  id U :=
    { path := fun f ↦ G.id (U.of.pullback f).dom
      proj_eq := fun f ↦ by simp
      top_eq := fun f ↦ by simp }
  comp φ ψ :=
    { path := fun f ↦ G.comp (φ.path f) (ψ.path f)
      proj_eq := fun f ↦ by simp [φ.proj_eq f, ψ.proj_eq f]
      top_eq := fun f ↦ by simp [φ.top_eq f, ψ.top_eq f] }
  inv φ :=
    { path := fun f ↦ G.inv (φ.path f)
      proj_eq := fun f ↦ by
        rw [G.idToIso_inv, Iso.symm_hom, Iso.inv_comp_eq, φ.proj_eq f]
      top_eq := fun f ↦ by
        rw [G.idToIso_inv, Iso.symm_hom, ← φ.top_eq f, ← Category.assoc, ← J.map_comp,
          Iso.inv_hom_id, J.map_id, Category.id_comp] }
  id_comp φ := by
    ext X f
    exact G.id_comp (φ.path f)
  comp_id φ := by
    ext X f
    exact G.comp_id (φ.path f)
  assoc φ ψ χ := by
    ext X f
    exact G.assoc (φ.path f) (ψ.path f) (χ.path f)
  inv_comp φ := by
    ext X f
    exact G.inv_comp (φ.path f)
  comp_inv φ := by
    ext X f
    exact G.comp_inv (φ.path f)

@[ext]
lemma RelUniversePathObj.hom_ext {J : C ⥤ D} {p : Arrow D} {G : PathGroupoid.{w} C}
    {U₁ U₂ : RelUniversePathObj (J := J) (p := p) G} {φ ψ : U₁ ⟶ U₂}
    (h : ∀ {X : C} (f : J.obj X ⟶ p.right), φ.path f = ψ.path f) : φ = ψ :=
  RelUniversePathIso.ext (funext fun _ ↦ funext fun f ↦ h f)

/-- Lemma 4.3 (`lem:pb.univ.isaprop`, `isaprop_rel_universe_structure`): when `J` is
fully faithful and `G : PathGroupoid C` is univalent, `RelUniversePathIso` between any two
`J`-relative universe structures is a subsingleton and exists uniquely. -/
theorem RelUniversePathObj.existsUnique_hom {J : C ⥤ D} {p : Arrow D} [J.Full] [J.Faithful]
    {G : PathGroupoid.{w} C} (hG : G.IsUnivalent)
    (U₁ U₂ : RelUniversePathObj (J := J) (p := p) G) :
    ∃ φ : U₁ ⟶ U₂, ∀ ψ : U₁ ⟶ U₂, ψ = φ := by
  have hex : ∀ {X : C} (f : J.obj X ⟶ p.right),
      ∃ q : G.Hom (U₁.of.pullback f).dom (U₂.of.pullback f).dom,
        (G.idToIso q).hom ≫ (U₂.of.pullback f).proj = (U₁.of.pullback f).proj ∧
        J.map (G.idToIso q).hom ≫ (U₂.of.pullback f).top = (U₁.of.pullback f).top := fun f ↦
    (FPullback.existsUnique_path hG (U₁.of.pullback f) (U₂.of.pullback f)).exists
  let φ : U₁ ⟶ U₂ :=
    { path := fun f ↦ (hex f).choose
      proj_eq := fun f ↦ (hex f).choose_spec.1
      top_eq := fun f ↦ (hex f).choose_spec.2 }
  refine ⟨φ, fun ψ ↦ ?_⟩
  refine RelUniversePathObj.hom_ext fun f ↦ ?_
  exact (FPullback.existsUnique_path hG (U₁.of.pullback f) (U₂.of.pullback f)).unique
    ⟨ψ.proj_eq f, ψ.top_eq f⟩ ⟨φ.proj_eq f, φ.top_eq f⟩

/-- Corollary 4.4 (`cor:weq.relu.relwku`, `weq_relative_universe_weak_relative_universe`,
path-groupoid equivalence): when `J : C ⥤ D` is fully faithful and `G : PathGroupoid C` is
univalent, `RelUniversePathObj G` is equivalent to `Discrete (PLift (WeakRelUniverse J p))`. -/
@[expose]
noncomputable def relUniversePathGroupoidEquivWeak (J : C ⥤ D) (p : Arrow D)
    [J.Full] [J.Faithful] {G : PathGroupoid.{w} C} (hG : G.IsUnivalent) :
    RelUniversePathObj (J := J) (p := p) G ≌ Discrete (PLift (WeakRelUniverse J p)) where
  functor :=
    { obj U := Discrete.mk ⟨U.of.toWeakRelUniverse⟩
      map _ := 𝟙 _ }
  inverse :=
    { obj h := ⟨⟨fun f ↦ (h.as.down f).some⟩⟩
      map {x y} f := eqToHom (by
        have hxy : x = y := Discrete.ext (Discrete.eq_of_hom f)
        subst hxy
        rfl) }
  unitIso := NatIso.ofComponents
    (fun U ↦ Groupoid.isoEquivHom _ _ |>.symm
      (RelUniversePathObj.existsUnique_hom hG U _).choose)
    (fun {U₁ U₂} _ ↦ by
      have hSub := RelUniversePathObj.existsUnique_hom hG U₁
      have huniq : ∀ ψ₁ ψ₂ : U₁ ⟶ ⟨⟨fun f ↦ (U₂.of.toWeakRelUniverse f).some⟩⟩,
          ψ₁ = ψ₂ := fun ψ₁ ψ₂ ↦ by
        obtain ⟨χ, hχ⟩ := hSub ⟨⟨fun f ↦ (U₂.of.toWeakRelUniverse f).some⟩⟩
        exact (hχ ψ₁).trans (hχ ψ₂).symm
      exact huniq _ _)
  counitIso := NatIso.ofComponents
    (fun _ ↦ Discrete.eqToIso rfl)
    (fun _ ↦ Discrete.hom_eq)
  functor_unitIso_comp _ := Discrete.hom_eq

@[simp]
theorem relUniversePathGroupoidEquivWeak_functor_obj (J : C ⥤ D) (p : Arrow D)
    [J.Full] [J.Faithful] {G : PathGroupoid.{w} C} (hG : G.IsUnivalent)
    (U : RelUniversePathObj (J := J) (p := p) G) :
    (relUniversePathGroupoidEquivWeak J p hG).functor.obj U =
      Discrete.mk ⟨U.of.toWeakRelUniverse⟩ :=
  rfl

end UniquenessSection

section TransferSection

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {C' : Type u₃} [Category.{v₃} C'] {D' : Type u₄} [Category.{v₄} D']
variable {J : C ⥤ D} {J' : C' ⥤ D'} {R : C ⥤ C'} {S : D ⥤ D'}

/-- Problem 4.5 (`problem:universe.transfer.concrete`) / Construction 4.6
(`constr:universe.transfer.concrete`): core pullback-transfer construction along
`α : J ⋙ S ≅ R ⋙ J'`: given `Xbar : C`, `i : R.obj Xbar ≅ X`, a lift `fbar : J.obj Xbar ⟶
p.right` of `α.hom.app Xbar ≫ J'.map i.hom ≫ f` under `S`, and a `J`-pullback `F` along
`fbar`, construct a `J'`-pullback of `S.mapArrow.obj p` along `f`. -/
@[expose, simps]
def transferFPullback [PreservesLimitsOfShape WalkingCospan S]
    (α : J ⋙ S ≅ R ⋙ J') (p : Arrow D) {X : C'}
    (f : J'.obj X ⟶ (S.mapArrow.obj p).right) {Xbar : C} (i : R.obj Xbar ≅ X)
    {fbar : J.obj Xbar ⟶ p.right} (hfbar : S.map fbar = α.hom.app Xbar ≫ J'.map i.hom ≫ f)
    (F : FPullback J p fbar) :
    FPullback J' (S.mapArrow.obj p) f where
  dom := R.obj F.dom
  proj := R.map F.proj ≫ i.hom
  top := α.inv.app F.dom ≫ S.map F.top
  isPullback := by
    have hS : IsPullback (S.map F.top) (S.map (J.map F.proj)) (S.map p.hom) (S.map fbar) :=
      F.isPullback.map S
    refine hS.of_iso (α.app F.dom) (Iso.refl _) (α.app Xbar ≪≫ J'.mapIso i) (Iso.refl _)
      ?_ ?_ ?_ ?_
    · simp
    · dsimp
      have hnat := α.hom.naturality F.proj
      dsimp at hnat
      rw [← Category.assoc, hnat, J'.map_comp, Category.assoc]
    · simp
    · simp [hfbar]

/-- Problem 4.5 (`problem:universe.transfer.concrete`) / Construction 4.6
(`constr:universe.transfer.concrete`, `rel_universe_structure_induced_with_ess_split`):
transfer a `J`-relative universe on `p` to a `J'`-relative universe on `S.mapArrow.obj p` given
split fullness of `S` and split essential surjectivity of `R`. -/
@[expose] def transferRelUniverseSplit [PreservesLimitsOfShape WalkingCospan S]
    (hS : SplitFull S) (hR : SplitEssSurj R) (α : J ⋙ S ≅ R ⋙ J') (p : Arrow D)
    (U : RelUniverse J p) :
    RelUniverse J' (S.mapArrow.obj p) where
  pullback {X} f :=
    let Xbar := hR.objPreimage X
    let i := hR.iso X
    let fbar := hS.preimage (α.hom.app Xbar ≫ J'.map i.hom ≫ f)
    transferFPullback α p f i (hS.map_preimage _) (U.pullback fbar)

@[simp]
theorem transferRelUniverseSplit_pullback [PreservesLimitsOfShape WalkingCospan S]
    (hS : SplitFull S) (hR : SplitEssSurj R) (α : J ⋙ S ≅ R ⋙ J') (p : Arrow D)
    (U : RelUniverse J p) {X : C'} (f : J'.obj X ⟶ (S.mapArrow.obj p).right) :
    (transferRelUniverseSplit hS hR α p U).pullback f =
      transferFPullback α p f (hR.iso X) (hS.map_preimage _)
        (U.pullback (hS.preimage (α.hom.app (hR.objPreimage X) ≫
          J'.map (hR.iso X).hom ≫ f))) :=
  rfl

/-- Lemma 4.9 (`lemma:transfer_relwku`, `is_universe_transfer`): transfer `WeakRelUniverse`
forward along `α : J ⋙ S ≅ R ⋙ J'` when `S` preserves pullbacks and is full, and `R` is
essentially surjective. -/
theorem weakRelUniverse_transfer [PreservesLimitsOfShape WalkingCospan S] [S.Full] [R.EssSurj]
    (α : J ⋙ S ≅ R ⋙ J') (p : Arrow D) (hU : WeakRelUniverse J p) :
    WeakRelUniverse J' (S.mapArrow.obj p) := by
  intro X f
  obtain ⟨Xbar, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage R X
  obtain ⟨fbar, hfbar⟩ := S.map_surjective (α.hom.app Xbar ≫ J'.map i.hom ≫ f)
  obtain ⟨F⟩ := hU fbar
  exact ⟨transferFPullback α p f i hfbar F⟩

/-- Lemma 4.10 (`lemma:transfer_relwku_equiv`, `isweq_is_universe_transfer`): equivalence of
`WeakRelUniverse` along `α : J ⋙ S ≅ R ⋙ J'` when `S` preserves pullbacks and is fully faithful,
and `R` is full and essentially surjective. -/
theorem weakRelUniverse_iff_map [PreservesLimitsOfShape WalkingCospan S]
    [S.Full] [S.Faithful] [R.Full] [R.EssSurj]
    (α : J ⋙ S ≅ R ⋙ J') (p : Arrow D) :
    WeakRelUniverse J p ↔ WeakRelUniverse J' (S.mapArrow.obj p) := by
  refine ⟨weakRelUniverse_transfer α p, fun hU' X f ↦ ?_⟩
  obtain ⟨F'⟩ := hU' (α.inv.app X ≫ S.map f)
  obtain ⟨X'bar, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage R F'.dom
  obtain ⟨pbar, hpbar⟩ := R.map_surjective (i.hom ≫ F'.proj)
  obtain ⟨Qbar, hQbar⟩ := S.map_surjective (α.hom.app X'bar ≫ J'.map i.hom ≫ F'.top)
  refine ⟨{ dom := X'bar, proj := pbar, top := Qbar, isPullback := ?_ }⟩
  refine IsPullback.of_map_of_faithful S ?_
  refine F'.isPullback.of_iso' (α.app X'bar ≪≫ J'.mapIso i) (Iso.refl _) (α.app X) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · simp [hQbar]
  · dsimp
    have hnat := α.hom.naturality pbar
    dsimp at hnat
    rw [Category.assoc, ← J'.map_comp, ← hpbar, ← hnat]
  · simp
  · simp

/-- Problem 4.7 (`problem:universe.struct.on`) / Construction 4.8
(`constr:universe.struct.on`, `rel_universe_structure_induced_with_ess_surj`): transfer
a `RelUniverse J p` structure along `α : J ⋙ S ≅ R ⋙ J'` using fullness of `S`, essential
surjectivity of `R`, and full faithfulness of `J'`. -/
noncomputable def transferRelUniverseOfEssSurj
    [PreservesLimitsOfShape WalkingCospan S] [S.Full] [R.EssSurj] [J'.Full] [J'.Faithful]
    (α : J ⋙ S ≅ R ⋙ J') (p : Arrow D) (U : RelUniverse J p) :
    RelUniverse J' (S.mapArrow.obj p) :=
  ((relUniverseGroupoidEquivWeak J' (S.mapArrow.obj p)).inverse.obj
    (Discrete.mk ⟨weakRelUniverse_transfer α p U.toWeakRelUniverse⟩)).of

/-- Any `J'`-pullback of `S.mapArrow.obj p` along `f` is uniquely isomorphic to the one produced by
`transferRelUniverseOfEssSurj`. -/
theorem transferRelUniverseOfEssSurj_unique_iso
    [PreservesLimitsOfShape WalkingCospan S] [S.Full] [R.EssSurj] [J'.Full] [J'.Faithful]
    (α : J ⋙ S ≅ R ⋙ J') (p : Arrow D) (U : RelUniverse J p)
    {X : C'} (f : J'.obj X ⟶ (S.mapArrow.obj p).right)
    (F : FPullback J' (S.mapArrow.obj p) f) :
    ∃ φ : FPullbackIso ((transferRelUniverseOfEssSurj α p U).pullback f) F,
      ∀ ψ : FPullbackIso ((transferRelUniverseOfEssSurj α p U).pullback f) F, ψ = φ :=
  FPullbackIso.existsUnique _ F

/-- For any univalent path groupoid `G'` on `C'`, any `J'`-pullback of `S.mapArrow.obj p` along
`f` admits a unique `G'`-path from the pullback chosen by `transferRelUniverseOfEssSurj`. -/
theorem transferRelUniverseOfEssSurj_unique_path
    [PreservesLimitsOfShape WalkingCospan S] [S.Full] [R.EssSurj] [J'.Full] [J'.Faithful]
    {G' : PathGroupoid.{w} C'} (hG' : G'.IsUnivalent)
    (α : J ⋙ S ≅ R ⋙ J') (p : Arrow D) (U : RelUniverse J p)
    {X : C'} (f : J'.obj X ⟶ (S.mapArrow.obj p).right)
    (F : FPullback J' (S.mapArrow.obj p) f) :
    ∃! q : G'.Hom ((transferRelUniverseOfEssSurj α p U).pullback f).dom F.dom,
      (G'.idToIso q).hom ≫ F.proj = ((transferRelUniverseOfEssSurj α p U).pullback f).proj ∧
        J'.map (G'.idToIso q).hom ≫ F.top =
          ((transferRelUniverseOfEssSurj α p U).pullback f).top :=
  FPullback.existsUnique_path hG' ((transferRelUniverseOfEssSurj α p U).pullback f) F

/-- When `C'` is gaunt, `transferRelUniverseOfEssSurj α p U` is strictly equal to every
`RelUniverse J' (S.mapArrow.obj p)`. -/
theorem transferRelUniverseOfEssSurj_eq_of_isGauntCategory
    [PreservesLimitsOfShape WalkingCospan S] [S.Full] [R.EssSurj] [J'.Full] [J'.Faithful]
    (hC' : IsGauntCategory C') (α : J ⋙ S ≅ R ⋙ J') (p : Arrow D)
    (U : RelUniverse J p) (U' : RelUniverse J' (S.mapArrow.obj p)) :
    transferRelUniverseOfEssSurj α p U = U' :=
  (RelUniverse.subsingleton_of_isGauntCategory J' (S.mapArrow.obj p) hC').allEq _ _

/-- An arrow `arrow : Arrow D` equipped with a witness that it is a weak `J`-relative universe. -/
@[ext]
structure WeakRelUnivObj (J : C ⥤ D) : Type (max u₂ v₂) where
  /-- The underlying arrow in `D`. -/
  arrow : Arrow D
  /-- Proof that `arrow` is a weak universe relative to `J`. -/
  weak : WeakRelUniverse J arrow

/-- An isomorphism in `WeakRelUnivObj J` is an isomorphism between the underlying arrows in
`Arrow D`. -/
@[ext]
structure WeakRelUnivIso {J : C ⥤ D} (U₁ U₂ : WeakRelUnivObj J) : Type v₂ where
  /-- The underlying isomorphism in `Arrow D`. -/
  iso : U₁.arrow ≅ U₂.arrow

namespace WeakRelUnivIso

/-- Identity isomorphism in `WeakRelUnivObj J`. -/
@[expose, simps]
def refl {J : C ⥤ D} (U : WeakRelUnivObj J) : WeakRelUnivIso U U where
  iso := Iso.refl U.arrow

/-- Inverse of an isomorphism in `WeakRelUnivObj J`. -/
@[expose, simps]
def symm {J : C ⥤ D} {U₁ U₂ : WeakRelUnivObj J} (φ : WeakRelUnivIso U₁ U₂) :
    WeakRelUnivIso U₂ U₁ where
  iso := φ.iso.symm

/-- Composition of isomorphisms in `WeakRelUnivObj J`. -/
@[expose, simps]
def trans {J : C ⥤ D} {U₁ U₂ U₃ : WeakRelUnivObj J}
    (φ : WeakRelUnivIso U₁ U₂) (ψ : WeakRelUnivIso U₂ U₃) : WeakRelUnivIso U₁ U₃ where
  iso := φ.iso ≪≫ ψ.iso

end WeakRelUnivIso

/-- Groupoid structure on `WeakRelUnivObj J` induced by `Arrow D` isomorphisms. -/
instance instGroupoidWeakRelUnivObj (J : C ⥤ D) : Groupoid (WeakRelUnivObj J) where
  Hom U₁ U₂ := WeakRelUnivIso U₁ U₂
  id U := WeakRelUnivIso.refl U
  comp φ ψ := WeakRelUnivIso.trans φ ψ
  inv φ := WeakRelUnivIso.symm φ
  id_comp φ := by
    ext <;> simp
  comp_id φ := by
    ext <;> simp
  assoc φ ψ χ := by
    ext <;> simp
  inv_comp φ := by
    ext <;> simp
  comp_inv φ := by
    ext <;> simp

@[ext]
lemma WeakRelUnivObj.hom_ext {J : C ⥤ D} {U₁ U₂ : WeakRelUnivObj J} {φ ψ : U₁ ⟶ U₂}
    (h : φ.iso = ψ.iso) : φ = ψ :=
  WeakRelUnivIso.ext h

@[simp]
lemma WeakRelUnivObj.id_iso {J : C ⥤ D} (U : WeakRelUnivObj J) :
    (𝟙 U : U ⟶ U).iso = Iso.refl U.arrow :=
  rfl

@[simp]
lemma WeakRelUnivObj.comp_iso {J : C ⥤ D} {U₁ U₂ U₃ : WeakRelUnivObj J}
    (φ : U₁ ⟶ U₂) (ψ : U₂ ⟶ U₃) :
    (φ ≫ ψ).iso = φ.iso ≪≫ ψ.iso :=
  rfl

@[simp]
lemma WeakRelUnivObj.inv_iso {J : C ⥤ D} {U₁ U₂ : WeakRelUnivObj J} (φ : U₁ ⟶ U₂) :
    (Groupoid.inv φ).iso = φ.iso.symm :=
  rfl

/-- Setoid on `WeakRelUnivObj J` identifying weak relative universes whose underlying arrows are
isomorphic in `Arrow D`. -/
@[expose] def weakRelUnivSetoid (J : C ⥤ D) : Setoid (WeakRelUnivObj J) where
  r U₁ U₂ := Nonempty (U₁ ⟶ U₂)
  iseqv :=
    { refl := fun U ↦ ⟨𝟙 U⟩
      symm := fun ⟨φ⟩ ↦ ⟨Groupoid.inv φ⟩
      trans := fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ ≫ ψ⟩ }

private lemma isGaunt_eq_and_iso {A : Type u} [Category.{v} A] (hA : IsGauntCategory A)
    {a b : A} (e : a ≅ b) : ∃ h : a = b, e = eqToIso h := by
  have hab : a = b := ((isGauntCategory_iff A).mp hA).1 a b ⟨e⟩
  refine ⟨hab, ?_⟩
  subst hab
  exact (((isGauntCategory_iff A).mp hA).2 a).allEq e (eqToIso rfl)

/-- If `D` is a gaunt category, then its arrow category `Arrow D` is also gaunt. -/
theorem isGauntCategory_arrow (hD : IsGauntCategory D) : IsGauntCategory (Arrow D) := by
  rw [isGauntCategory_iff]
  refine ⟨fun p q ⟨e⟩ ↦ ?_, fun p ↦ ⟨fun e₁ e₂ ↦ ?_⟩⟩
  · obtain ⟨hL, heL⟩ := isGaunt_eq_and_iso hD (Arrow.leftFunc.mapIso e)
    obtain ⟨hR, heR⟩ := isGaunt_eq_and_iso hD (Arrow.rightFunc.mapIso e)
    have hLhom : e.hom.left = eqToHom hL := congrArg Iso.hom heL
    have hRhom : e.hom.right = eqToHom hR := congrArg Iso.hom heR
    have hw : e.hom.left ≫ q.hom = p.hom ≫ e.hom.right := Arrow.w e.hom
    rw [hLhom, hRhom] at hw
    exact Arrow.ext hL hR
      (by rw [← Category.assoc, hw, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
  · have hSubL := ((isGauntCategory_iff D).mp hD).2 p.left
    have hSubR := ((isGauntCategory_iff D).mp hD).2 p.right
    have heL : Arrow.leftFunc.mapIso e₁ = Arrow.leftFunc.mapIso e₂ := hSubL.allEq _ _
    have heR : Arrow.rightFunc.mapIso e₁ = Arrow.rightFunc.mapIso e₂ := hSubR.allEq _ _
    ext
    · exact congrArg Iso.hom heL
    · exact congrArg Iso.hom heR

/-- An equivalence functor between gaunt categories induces a bijection on objects. -/
@[expose] noncomputable def equivOfIsEquivalenceOfIsGaunt
    {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    (F : A ⥤ B) [F.IsEquivalence] (hA : IsGauntCategory A) (hB : IsGauntCategory B) :
    A ≃ B :=
  Equiv.ofBijective F.obj
    ⟨fun a₁ a₂ h ↦
      ((isGauntCategory_iff A).mp hA).1 a₁ a₂ ⟨F.preimageIso (eqToIso h)⟩,
     fun b ↦ by
      obtain ⟨a, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage F b
      exact ⟨a, ((isGauntCategory_iff B).mp hB).1 _ _ ⟨i⟩⟩⟩

@[simp]
theorem equivOfIsEquivalenceOfIsGaunt_apply
    {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    (F : A ⥤ B) [F.IsEquivalence] (hA : IsGauntCategory A) (hB : IsGauntCategory B) (a : A) :
    equivOfIsEquivalenceOfIsGaunt F hA hB a = F.obj a :=
  rfl

/-- Lemma 4.10 (`lemma:transfer_relwku_equiv`, `isweq_is_universe_transfer`): equivalence
of `WeakRelUniverse` along `α : J ⋙ S ≅ R ⋙ J'` when `S` is an equivalence and `R` is full
and essentially surjective. -/
theorem weakRelUniverse_iff_map_of_isEquivalence [S.IsEquivalence] [R.Full] [R.EssSurj]
    (α : J ⋙ S ≅ R ⋙ J') (p : Arrow D) :
    WeakRelUniverse J p ↔ WeakRelUniverse J' (S.mapArrow.obj p) := by
  have : PreservesLimitsOfShape WalkingCospan S :=
    (Adjunction.isEquivalencePreservesLimits.{0, 0} S).preservesLimitsOfShape
  exact weakRelUniverse_iff_map α p

/-- Problem 4.11 (`problem:weq.wkrelu.transfer`) / Construction 4.12
(`constr:weq.wkrelu.transfer`, gaunt specialization): when `D, D'` are gaunt, `S` is an
equivalence, and `R` is full and essentially surjective, `S.mapArrow` restricts to a bijection
between weak `J`- and `J'`-relative universes. -/
@[expose] noncomputable def weakRelUniverseEquivOfIsGauntCategory
    [S.IsEquivalence] [R.Full] [R.EssSurj]
    (α : J ⋙ S ≅ R ⋙ J') (hD : IsGauntCategory D) (hD' : IsGauntCategory D') :
    WeakRelUnivObj J ≃ WeakRelUnivObj J' :=
  let eArr : Arrow D ≃ Arrow D' :=
    equivOfIsEquivalenceOfIsGaunt S.mapArrow (isGauntCategory_arrow hD) (isGauntCategory_arrow hD')
  { toFun U :=
      ⟨S.mapArrow.obj U.arrow, (weakRelUniverse_iff_map_of_isEquivalence α U.arrow).mp U.weak⟩
    invFun V := ⟨eArr.symm V.arrow,
      (weakRelUniverse_iff_map_of_isEquivalence α (eArr.symm V.arrow)).mpr (by
        rw [show S.mapArrow.obj (eArr.symm V.arrow) = V.arrow from eArr.apply_symm_apply V.arrow]
        exact V.weak)⟩
    left_inv U := by
      ext1
      exact eArr.symm_apply_apply U.arrow
    right_inv V := by
      ext1
      exact eArr.apply_symm_apply V.arrow }

@[simp]
theorem weakRelUniverseEquivOfIsGauntCategory_apply_arrow
    [S.IsEquivalence] [R.Full] [R.EssSurj]
    (α : J ⋙ S ≅ R ⋙ J') (hD : IsGauntCategory D) (hD' : IsGauntCategory D')
    (U : WeakRelUnivObj J) :
    (weakRelUniverseEquivOfIsGauntCategory α hD hD' U).arrow = S.mapArrow.obj U.arrow :=
  rfl

/-- Problem 4.11 (`problem:weq.wkrelu.transfer`) / Construction 4.12
(`constr:weq.wkrelu.transfer`): given an equivalence `eS : D ≌ D'` and a full,
essentially surjective `R : C ⥤ C'` with `α : J ⋙ eS.functor ≅ R ⋙ J'`, the groupoids
`WeakRelUnivObj J` and `WeakRelUnivObj J'` are equivalent. -/
@[expose] def weakRelUnivGroupoidEquivOfEquivalence (eS : D ≌ D') [R.Full] [R.EssSurj]
    (α : J ⋙ eS.functor ≅ R ⋙ J') :
    WeakRelUnivObj J ≌ WeakRelUnivObj J' where
  functor :=
    { obj U :=
        ⟨eS.functor.mapArrow.obj U.arrow,
          (weakRelUniverse_iff_map_of_isEquivalence α U.arrow).mp U.weak⟩
      map φ := ⟨eS.functor.mapArrow.mapIso φ.iso⟩
      map_id _ := by
        ext <;> simp
      map_comp _ _ := by
        ext <;> simp }
  inverse :=
    { obj V :=
        ⟨eS.inverse.mapArrow.obj V.arrow,
          (weakRelUniverse_iff_map_of_isEquivalence α (eS.inverse.mapArrow.obj V.arrow)).mpr
            (weakRelUniverse_of_arrowIso
              ((Functor.mapArrowEquivalence eS).counitIso.app V.arrow).symm V.weak)⟩
      map ψ := ⟨eS.inverse.mapArrow.mapIso ψ.iso⟩
      map_id _ := by
        ext <;> simp
      map_comp _ _ := by
        ext <;> simp }
  unitIso := NatIso.ofComponents
    (fun U ↦ Groupoid.isoEquivHom _ _ |>.symm
      ⟨(Functor.mapArrowEquivalence eS).unitIso.app U.arrow⟩)
    (fun {U₁ U₂} φ ↦ WeakRelUnivObj.hom_ext <| Iso.ext <| by
      dsimp
      exact (Functor.mapArrowEquivalence eS).unitIso.hom.naturality φ.iso.hom)
  counitIso := NatIso.ofComponents
    (fun V ↦ Groupoid.isoEquivHom _ _ |>.symm
      ⟨(Functor.mapArrowEquivalence eS).counitIso.app V.arrow⟩)
    (fun {V₁ V₂} ψ ↦ WeakRelUnivObj.hom_ext <| Iso.ext <| by
      dsimp
      exact (Functor.mapArrowEquivalence eS).counitIso.hom.naturality ψ.iso.hom)
  functor_unitIso_comp U := WeakRelUnivObj.hom_ext <| Iso.ext <| by
    dsimp
    exact (Functor.mapArrowEquivalence eS).functor_unitIso_comp U.arrow

@[simp]
theorem weakRelUnivGroupoidEquivOfEquivalence_functor_obj_arrow
    (eS : D ≌ D') [R.Full] [R.EssSurj] (α : J ⋙ eS.functor ≅ R ⋙ J')
    (U : WeakRelUnivObj J) :
    ((weakRelUnivGroupoidEquivOfEquivalence eS α).functor.obj U).arrow =
      eS.functor.mapArrow.obj U.arrow :=
  rfl

@[simp]
theorem weakRelUnivGroupoidEquivOfEquivalence_inverse_obj_arrow
    (eS : D ≌ D') [R.Full] [R.EssSurj] (α : J ⋙ eS.functor ≅ R ⋙ J')
    (V : WeakRelUnivObj J') :
    ((weakRelUnivGroupoidEquivOfEquivalence eS α).inverse.obj V).arrow =
      eS.inverse.mapArrow.obj V.arrow :=
  rfl

/-- Problem 4.11 (`problem:weq.wkrelu.transfer`) / Construction 4.12
(`constr:weq.wkrelu.transfer`, `weq_weak_relative_universe_transfer`): groupoid
equivalence `WeakRelUnivObj J ≌ WeakRelUnivObj J'` induced by `S : D ⥤ D'` and `R : C ⥤ C'`. -/
@[expose] noncomputable def weakRelUnivGroupoidEquiv [S.IsEquivalence] [R.Full] [R.EssSurj]
    (α : J ⋙ S ≅ R ⋙ J') :
    WeakRelUnivObj J ≌ WeakRelUnivObj J' :=
  weakRelUnivGroupoidEquivOfEquivalence S.asEquivalence α

@[simp]
theorem weakRelUnivGroupoidEquiv_functor_obj_arrow [S.IsEquivalence] [R.Full] [R.EssSurj]
    (α : J ⋙ S ≅ R ⋙ J') (U : WeakRelUnivObj J) :
    ((weakRelUnivGroupoidEquiv α).functor.obj U).arrow = S.mapArrow.obj U.arrow :=
  rfl

@[simp]
theorem weakRelUnivGroupoidEquiv_inverse_obj_arrow [S.IsEquivalence] [R.Full] [R.EssSurj]
    (α : J ⋙ S ≅ R ⋙ J') (V : WeakRelUnivObj J') :
    ((weakRelUnivGroupoidEquiv α).inverse.obj V).arrow =
      S.asEquivalence.inverse.mapArrow.obj V.arrow :=
  rfl

/-- Problem 4.11 (`problem:weq.wkrelu.transfer`) / Construction 4.12
(`constr:weq.wkrelu.transfer`, `weq_weak_relative_universe_transfer`): bijection on
isomorphism classes of weak relative universes induced by `weakRelUnivGroupoidEquiv`. -/
@[expose] noncomputable def weakRelUnivQuotientEquiv [S.IsEquivalence] [R.Full] [R.EssSurj]
    (α : J ⋙ S ≅ R ⋙ J') :
    Quotient (weakRelUnivSetoid J) ≃ Quotient (weakRelUnivSetoid J') where
  toFun := Quotient.lift (fun U ↦ Quotient.mk _ ((weakRelUnivGroupoidEquiv α).functor.obj U))
    (fun _ _ ⟨φ⟩ ↦ Quotient.sound ⟨(weakRelUnivGroupoidEquiv α).functor.map φ⟩)
  invFun := Quotient.lift (fun V ↦ Quotient.mk _ ((weakRelUnivGroupoidEquiv α).inverse.obj V))
    (fun _ _ ⟨ψ⟩ ↦ Quotient.sound ⟨(weakRelUnivGroupoidEquiv α).inverse.map ψ⟩)
  left_inv q := Quotient.inductionOn q fun U ↦ Quotient.sound
    ⟨((weakRelUnivGroupoidEquiv α).unitIso.app U).inv⟩
  right_inv q := Quotient.inductionOn q fun V ↦ Quotient.sound
    ⟨((weakRelUnivGroupoidEquiv α).counitIso.app V).hom⟩

@[simp]
theorem weakRelUnivQuotientEquiv_mk [S.IsEquivalence] [R.Full] [R.EssSurj]
    (α : J ⋙ S ≅ R ⋙ J') (U : WeakRelUnivObj J) :
    weakRelUnivQuotientEquiv α (Quotient.mk _ U) =
      Quotient.mk _ ((weakRelUnivGroupoidEquiv α).functor.obj U) :=
  rfl

@[simp]
theorem weakRelUnivQuotientEquiv_symm_mk [S.IsEquivalence] [R.Full] [R.EssSurj]
    (α : J ⋙ S ≅ R ⋙ J') (V : WeakRelUnivObj J') :
    (weakRelUnivQuotientEquiv α).symm (Quotient.mk _ V) =
      Quotient.mk _ ((weakRelUnivGroupoidEquiv α).inverse.obj V) :=
  rfl

end TransferSection

section TotalSpaceCorollary44

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Bundled `J`-relative universe object `(arrow, univ)` for varying `arrow : Arrow D`. -/
@[ext]
structure ArrowRelUnivObj (J : C ⥤ D) : Type (max u₁ v₁ v₂ u₂) where
  /-- The underlying arrow in `D`. -/
  arrow : Arrow D
  /-- The chosen `J`-relative universe structure on `arrow`. -/
  univ : RelUniverse J arrow

/-- Isomorphism between bundled `J`-relative universes `U₁, U₂ : ArrowRelUnivObj J` (an
isomorphism of arrows in `D`; when `J` is fully faithful this uniquely determines compatible
`FPullbackIso`s). -/
@[ext]
structure ArrowRelUnivIso {J : C ⥤ D} (U₁ U₂ : ArrowRelUnivObj J) : Type v₂ where
  /-- The underlying isomorphism in `Arrow D`. -/
  iso : U₁.arrow ≅ U₂.arrow

/-- Groupoid structure on `ArrowRelUnivObj J`. -/
instance instGroupoidArrowRelUnivObj (J : C ⥤ D) : Groupoid (ArrowRelUnivObj J) where
  Hom U₁ U₂ := ArrowRelUnivIso U₁ U₂
  id U := ⟨Iso.refl U.arrow⟩
  comp φ ψ := ⟨φ.iso ≪≫ ψ.iso⟩
  inv φ := ⟨φ.iso.symm⟩
  id_comp φ := by ext <;> simp
  comp_id φ := by ext <;> simp
  assoc φ ψ χ := by ext <;> simp
  inv_comp φ := by ext <;> simp
  comp_inv φ := by ext <;> simp

/-- Isomorphism equivalence relation on `ArrowRelUnivObj J`. -/
@[expose] def arrowRelUnivSetoid (J : C ⥤ D) : Setoid (ArrowRelUnivObj J) where
  r U₁ U₂ := Nonempty (U₁ ⟶ U₂)
  iseqv :=
    { refl := fun U ↦ ⟨𝟙 U⟩
      symm := fun ⟨φ⟩ ↦ ⟨Groupoid.inv φ⟩
      trans := fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ ≫ ψ⟩ }

/-- Forgetful map from isomorphism classes of `J`-relative universes to isomorphism classes of
weak `J`-relative universes. -/
@[expose] def arrowRelUnivForgetToWeak (J : C ⥤ D) :
    Quotient (arrowRelUnivSetoid J) → Quotient (weakRelUnivSetoid J) :=
  Quotient.lift (fun U ↦ ⟦⟨U.arrow, U.univ.toWeakRelUniverse⟩⟧)
    fun _ _ ⟨φ⟩ ↦ Quotient.sound ⟨⟨φ.iso⟩⟩

@[simp]
lemma arrowRelUnivForgetToWeak_mk (J : C ⥤ D) (U : ArrowRelUnivObj J) :
    arrowRelUnivForgetToWeak J ⟦U⟧ = ⟦⟨U.arrow, U.univ.toWeakRelUniverse⟩⟧ := rfl

/-- Corollary 4.4 (`cor:weq.relu.relwku`, `weq_relative_universe_weak_relative_universe`,
total-space gaunt specialization): when `J : C ⥤ D` is fully faithful and `C` is gaunt, total
`J`-relative universes are strictly equivalent to weak `J`-relative universes. -/
@[expose]
noncomputable def sigmaRelUniverseEquivWeakOfIsGauntCategory (J : C ⥤ D) [J.Full] [J.Faithful]
    (hC : IsGauntCategory C) :
    (Σ p : Arrow D, RelUniverse J p) ≃ WeakRelUnivObj J where
  toFun P := ⟨P.1, P.2.toWeakRelUniverse⟩
  invFun W := ⟨W.arrow, (relUniverseEquivWeakOfIsGauntCategory J W.arrow hC).symm ⟨W.weak⟩⟩
  left_inv P := by
    obtain ⟨p, U⟩ := P
    exact Sigma.ext rfl (heq_of_eq
      ((RelUniverse.subsingleton_of_isGauntCategory J p hC).allEq _ U))
  right_inv W := by
    obtain ⟨p, hw⟩ := W
    rfl

@[simp]
lemma sigmaRelUniverseEquivWeakOfIsGauntCategory_apply (J : C ⥤ D) [J.Full] [J.Faithful]
    (hC : IsGauntCategory C) (P : Σ p : Arrow D, RelUniverse J p) :
    sigmaRelUniverseEquivWeakOfIsGauntCategory J hC P = ⟨P.1, P.2.toWeakRelUniverse⟩ :=
  rfl

@[simp]
lemma sigmaRelUniverseEquivWeakOfIsGauntCategory_apply_arrow (J : C ⥤ D) [J.Full] [J.Faithful]
    (hC : IsGauntCategory C) (P : Σ p : Arrow D, RelUniverse J p) :
    (sigmaRelUniverseEquivWeakOfIsGauntCategory J hC P).arrow = P.1 :=
  rfl

@[simp]
lemma sigmaRelUniverseEquivWeakOfIsGauntCategory_symm_apply_fst (J : C ⥤ D) [J.Full] [J.Faithful]
    (hC : IsGauntCategory C) (W : WeakRelUnivObj J) :
    ((sigmaRelUniverseEquivWeakOfIsGauntCategory J hC).symm W).1 = W.arrow :=
  rfl

/-- Bundled `J`-relative universe object `(arrow, univ)` paired with a univalent path groupoid
`G` on `C` (when `J` is fully faithful), for varying `arrow : Arrow D`. -/
@[ext]
structure ArrowRelUnivPathObj (J : C ⥤ D) [J.Full] [J.Faithful]
    {G : PathGroupoid.{w} C} (hG : G.IsUnivalent) : Type (max u₁ v₁ u₂ v₂) where
  /-- The underlying arrow in `D`. -/
  arrow : Arrow D
  /-- The chosen `J`-relative universe structure on `arrow`. -/
  univ : RelUniverse J arrow

/-- Path-level isomorphism between bundled `J`-relative universes `U₁, U₂ : ArrowRelUnivPathObj`:
an arrow isomorphism `iso : U₁.arrow ≅ U₂.arrow` together with compatible `G`-paths between the
pulled-back domain objects in `C`. -/
structure ArrowRelUnivPathIso {J : C ⥤ D} [J.Full] [J.Faithful]
    {G : PathGroupoid.{w} C} {hG : G.IsUnivalent}
    (U₁ U₂ : ArrowRelUnivPathObj J hG) : Type (max u₁ w v₂) where
  /-- The underlying isomorphism in `Arrow D`. -/
  iso : U₁.arrow ≅ U₂.arrow
  /-- Chosen path in `G` identifying pulled-back domains over corresponding morphisms. -/
  path : ∀ {X : C} (f : J.obj X ⟶ U₁.arrow.right),
    G.Hom (U₁.univ.pullback f).dom (U₂.univ.pullback (f ≫ iso.hom.right)).dom
  /-- Compatibility of `G.idToIso (path f)` with the projections to `X`. -/
  proj_eq : ∀ {X : C} (f : J.obj X ⟶ U₁.arrow.right),
    (G.idToIso (path f)).hom ≫ (U₂.univ.pullback (f ≫ iso.hom.right)).proj =
      (U₁.univ.pullback f).proj
  /-- Compatibility of `G.idToIso (path f)` with the top morphisms and `iso.hom.left`. -/
  top_eq : ∀ {X : C} (f : J.obj X ⟶ U₁.arrow.right),
    J.map (G.idToIso (path f)).hom ≫ (U₂.univ.pullback (f ≫ iso.hom.right)).top =
      (U₁.univ.pullback f).top ≫ iso.hom.left

namespace ArrowRelUnivPathIso

/-- Two `ArrowRelUnivPathIso`s with the same underlying arrow isomorphism are equal, because
`J` is fully faithful and `G` is univalent. -/
theorem ext_iso {J : C ⥤ D} [J.Full] [J.Faithful] {G : PathGroupoid.{w} C} {hG : G.IsUnivalent}
    {U₁ U₂ : ArrowRelUnivPathObj J hG} {φ ψ : ArrowRelUnivPathIso U₁ U₂} (hiso : φ.iso = ψ.iso) :
    φ = ψ := by
  obtain ⟨i₁, p₁, hp₁, ht₁⟩ := φ
  obtain ⟨i₂, p₂, hp₂, ht₂⟩ := ψ
  dsimp only at hiso
  subst hiso
  congr 1
  funext X f
  let F₂ := FPullback.ofArrowIso i₁.symm (U₂.univ.pullback (f ≫ i₁.hom.right))
  refine (FPullback.existsUnique_path hG (U₁.univ.pullback f) F₂).unique ⟨hp₁ f, ?_⟩ ⟨hp₂ f, ?_⟩
  · dsimp [F₂, FPullback.ofArrowIso]
    rw [← Category.assoc, ht₁ f, Category.assoc, ← Arrow.comp_left, i₁.hom_inv_id,
      Arrow.id_left, Category.comp_id]
  · dsimp [F₂, FPullback.ofArrowIso]
    rw [← Category.assoc, ht₂ f, Category.assoc, ← Arrow.comp_left, i₁.hom_inv_id,
      Arrow.id_left, Category.comp_id]

/-- Lift any arrow isomorphism `iso : U₁.arrow ≅ U₂.arrow` to the unique compatible
`ArrowRelUnivPathIso U₁ U₂` using full faithfulness of `J` and univalence of `G`. -/
@[expose] noncomputable def ofArrowIso {J : C ⥤ D} [J.Full] [J.Faithful]
    {G : PathGroupoid.{w} C} {hG : G.IsUnivalent}
    {U₁ U₂ : ArrowRelUnivPathObj J hG} (iso : U₁.arrow ≅ U₂.arrow) :
    ArrowRelUnivPathIso U₁ U₂ :=
  let hex : ∀ {X : C} (f : J.obj X ⟶ U₁.arrow.right),
      ∃ q : G.Hom (U₁.univ.pullback f).dom (U₂.univ.pullback (f ≫ iso.hom.right)).dom,
        (G.idToIso q).hom ≫ (U₂.univ.pullback (f ≫ iso.hom.right)).proj =
          (U₁.univ.pullback f).proj ∧
        J.map (G.idToIso q).hom ≫ ((U₂.univ.pullback (f ≫ iso.hom.right)).top ≫ iso.inv.left) =
          (U₁.univ.pullback f).top := fun {X} f ↦
    (FPullback.existsUnique_path hG (U₁.univ.pullback f)
      (FPullback.ofArrowIso iso.symm (U₂.univ.pullback (f ≫ iso.hom.right)))).exists
  { iso := iso
    path := fun f ↦ (hex f).choose
    proj_eq := fun f ↦ (hex f).choose_spec.1
    top_eq := fun f ↦ by
      have ht := (hex f).choose_spec.2
      have h := congrArg (· ≫ iso.hom.left) ht
      simpa [Category.assoc, ← Arrow.comp_left] using h }

@[simp]
lemma ofArrowIso_iso {J : C ⥤ D} [J.Full] [J.Faithful]
    {G : PathGroupoid.{w} C} {hG : G.IsUnivalent}
    {U₁ U₂ : ArrowRelUnivPathObj J hG} (iso : U₁.arrow ≅ U₂.arrow) :
    (ofArrowIso (U₁ := U₁) (U₂ := U₂) iso).iso = iso :=
  rfl

end ArrowRelUnivPathIso

/-- Groupoid structure on `ArrowRelUnivPathObj J hG`. -/
noncomputable instance instGroupoidArrowRelUnivPathObj (J : C ⥤ D) [J.Full] [J.Faithful]
    {G : PathGroupoid.{w} C} (hG : G.IsUnivalent) :
    Groupoid.{max u₁ w v₂} (ArrowRelUnivPathObj J hG) where
  Hom U₁ U₂ := ArrowRelUnivPathIso U₁ U₂
  id U := ArrowRelUnivPathIso.ofArrowIso (Iso.refl U.arrow)
  comp φ ψ := ArrowRelUnivPathIso.ofArrowIso (φ.iso ≪≫ ψ.iso)
  inv φ := ArrowRelUnivPathIso.ofArrowIso φ.iso.symm
  id_comp φ := ArrowRelUnivPathIso.ext_iso (by simp)
  comp_id φ := ArrowRelUnivPathIso.ext_iso (by simp)
  assoc φ ψ χ := ArrowRelUnivPathIso.ext_iso (by simp)
  inv_comp φ := ArrowRelUnivPathIso.ext_iso (by simp)
  comp_inv φ := ArrowRelUnivPathIso.ext_iso (by simp)

@[simp]
lemma ArrowRelUnivPathObj.id_iso {J : C ⥤ D} [J.Full] [J.Faithful]
    {G : PathGroupoid.{w} C} {hG : G.IsUnivalent} (U : ArrowRelUnivPathObj J hG) :
    (𝟙 U : U ⟶ U).iso = Iso.refl U.arrow :=
  rfl

@[simp]
lemma ArrowRelUnivPathObj.comp_iso {J : C ⥤ D} [J.Full] [J.Faithful]
    {G : PathGroupoid.{w} C} {hG : G.IsUnivalent} {U₁ U₂ U₃ : ArrowRelUnivPathObj J hG}
    (φ : U₁ ⟶ U₂) (ψ : U₂ ⟶ U₃) :
    (φ ≫ ψ).iso = φ.iso ≪≫ ψ.iso :=
  rfl

@[simp]
lemma ArrowRelUnivPathObj.inv_iso {J : C ⥤ D} [J.Full] [J.Faithful]
    {G : PathGroupoid.{w} C} {hG : G.IsUnivalent} {U₁ U₂ : ArrowRelUnivPathObj J hG}
    (φ : U₁ ⟶ U₂) :
    (Groupoid.inv φ).iso = φ.iso.symm :=
  rfl

/-- Isomorphism equivalence relation on `ArrowRelUnivPathObj J hG`. -/
@[expose]
def arrowRelUnivPathSetoid (J : C ⥤ D) [J.Full] [J.Faithful]
    {G : PathGroupoid.{w} C} (hG : G.IsUnivalent) :
    Setoid (ArrowRelUnivPathObj J hG) where
  r U₁ U₂ := Nonempty (ArrowRelUnivPathIso U₁ U₂)
  iseqv :=
    { refl := fun U ↦ ⟨ArrowRelUnivPathIso.ofArrowIso (Iso.refl U.arrow)⟩
      symm := fun ⟨φ⟩ ↦ ⟨ArrowRelUnivPathIso.ofArrowIso φ.iso.symm⟩
      trans := fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨ArrowRelUnivPathIso.ofArrowIso (φ.iso ≪≫ ψ.iso)⟩ }

@[simp]
lemma arrowRelUnivPathSetoid_iff (J : C ⥤ D) [J.Full] [J.Faithful]
    {G : PathGroupoid.{w} C} (hG : G.IsUnivalent) {U₁ U₂ : ArrowRelUnivPathObj J hG} :
    (arrowRelUnivPathSetoid J hG).r U₁ U₂ ↔ Nonempty (ArrowRelUnivPathIso U₁ U₂) := by rfl

/-- Corollary 4.4 (`cor:weq.relu.relwku`, `weq_relative_universe_weak_relative_universe`,
total-space path-groupoid equivalence): for fully faithful `J : C ⥤ D` and univalent `G` on `C`,
`ArrowRelUnivPathObj J hG ⥤ WeakRelUnivObj J` is a groupoid equivalence. -/
@[expose]
noncomputable def arrowRelUnivPathGroupoidEquivWeak (J : C ⥤ D) [J.Full] [J.Faithful]
    {G : PathGroupoid.{w} C} (hG : G.IsUnivalent) :
    ArrowRelUnivPathObj J hG ≌ WeakRelUnivObj J where
  functor :=
    { obj U := ⟨U.arrow, U.univ.toWeakRelUniverse⟩
      map φ := ⟨φ.iso⟩
      map_id _ := WeakRelUnivObj.hom_ext rfl
      map_comp _ _ := WeakRelUnivObj.hom_ext rfl }
  inverse :=
    { obj W := ⟨W.arrow, ⟨fun f ↦ (W.weak f).some⟩⟩
      map ψ := ArrowRelUnivPathIso.ofArrowIso ψ.iso
      map_id _ := ArrowRelUnivPathIso.ext_iso rfl
      map_comp _ _ := ArrowRelUnivPathIso.ext_iso rfl }
  unitIso := NatIso.ofComponents
    (fun U ↦ (Groupoid.isoEquivHom _ _).symm (ArrowRelUnivPathIso.ofArrowIso (Iso.refl U.arrow)))
    (fun φ ↦ ArrowRelUnivPathIso.ext_iso (by simp))
  counitIso := NatIso.ofComponents
    (fun W ↦ (Groupoid.isoEquivHom _ _).symm (WeakRelUnivIso.refl W))
    (fun ψ ↦ WeakRelUnivObj.hom_ext (by simp))
  functor_unitIso_comp U := WeakRelUnivObj.hom_ext (by simp)

@[simp]
lemma arrowRelUnivPathGroupoidEquivWeak_functor_obj (J : C ⥤ D) [J.Full] [J.Faithful]
    {G : PathGroupoid.{w} C} (hG : G.IsUnivalent) (U : ArrowRelUnivPathObj J hG) :
    (arrowRelUnivPathGroupoidEquivWeak J hG).functor.obj U =
      ⟨U.arrow, U.univ.toWeakRelUniverse⟩ := rfl

/-- Corollary 4.4 (`cor:weq.relu.relwku`, `weq_relative_universe_weak_relative_universe`,
total-space quotient bijection): path-isomorphism classes of `J`-relative universes correspond
bijectively to isomorphism classes of weak `J`-relative universes. -/
@[expose]
noncomputable def arrowRelUnivPathQuotientEquivWeak (J : C ⥤ D) [J.Full] [J.Faithful]
    {G : PathGroupoid.{w} C} (hG : G.IsUnivalent) :
    Quotient (arrowRelUnivPathSetoid J hG) ≃ Quotient (weakRelUnivSetoid J) where
  toFun := Quotient.lift (fun U ↦ ⟦⟨U.arrow, U.univ.toWeakRelUniverse⟩⟧)
    fun _ _ ⟨φ⟩ ↦ Quotient.sound ⟨⟨φ.iso⟩⟩
  invFun := Quotient.lift (fun W ↦ ⟦⟨W.arrow, ⟨fun f ↦ (W.weak f).some⟩⟩⟧)
    fun _ _ ⟨ψ⟩ ↦ Quotient.sound ⟨ArrowRelUnivPathIso.ofArrowIso ψ.iso⟩
  left_inv := Quotient.ind fun U ↦
    Quotient.sound ⟨ArrowRelUnivPathIso.ofArrowIso (Iso.refl U.arrow)⟩
  right_inv := Quotient.ind fun W ↦ Quotient.sound ⟨WeakRelUnivIso.refl W⟩

@[simp, grind =]
lemma arrowRelUnivPathQuotientEquivWeak_mk (J : C ⥤ D) [J.Full] [J.Faithful]
    {G : PathGroupoid.{w} C} (hG : G.IsUnivalent) (U : ArrowRelUnivPathObj J hG) :
    arrowRelUnivPathQuotientEquivWeak J hG ⟦U⟧ = ⟦⟨U.arrow, U.univ.toWeakRelUniverse⟩⟧ := rfl

end TotalSpaceCorollary44

end Papers.arxiv_1705_04310
