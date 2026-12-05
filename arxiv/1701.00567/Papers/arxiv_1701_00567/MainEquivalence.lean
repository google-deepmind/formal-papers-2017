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

public import Papers.arxiv_1701_00567.EnrichingFromOplaxEquiv

/-!
# Section 7 (Part 1): Pair Equivalences and $(\mathcal{T} \dslash \mathcal{F}^{\mathcal{V}},
{\mathcal{F}'}^{Z}) \simeq (\mathcal{T}, \mathcal{F}^{Z})$

Formalizes Section 7 (Part 1) of Morrison and Penneys (`arXiv:1701.00567v1`,
`enriched.tex:3397-3638`) under standard Lean axioms: automatic unitality of the oplax braided
lift `oplaxCenterLift adj`, Definition 7.1 of morphisms and equivalences between
pairs $(\mathcal{T}, \mathcal{F}^Z)$, and Theorem 7.3.

## Main declarations

- `Papers.arxiv_1701_00567.isIso_traceAdj_oplax_η` and
  `Papers.arxiv_1701_00567.instIsIsoOplaxCenterLift_η`: automatic invertibility of the oplax
  unit `η F` and `η (oplaxCenterLift adj)` for any monoidal adjunction
  `adj : F ⊣ traceFunctor V C`.
- `Papers.arxiv_1701_00567.PairMorphism`: morphism $(G, \nu, \gamma) :
  (\mathcal{T}', {\mathcal{F}'}^Z) \to (\mathcal{T}, \mathcal{F}^Z)$ (Definition 7.1,
  Equation (7.1), Equation (7.2)), with `PairMorphism.id` and
  `PairMorphism.comp`.
- `Papers.arxiv_1701_00567.PairEquivalence`: equivalence of pairs where $G$ is a strong
  monoidal equivalence (Definition 7.1), with `PairEquivalence.toPairMorphism`,
  `PairEquivalence.refl`, `PairEquivalence.symm`, and `PairEquivalence.trans`.
- `Papers.arxiv_1701_00567.quotToT_map_halfBraidingHom`: on-the-nose agreement of the
  transported half-braiding $G(e_{c, \mathcal{F}'(v)})$ with $e_{c, \mathcal{F}(v)}$.
- `Papers.arxiv_1701_00567.fromFunctorToEnrichedAndBack`: Theorem 7.3, establishing the pair
  equivalence
  `PairEquivalence (oplaxCenterLift (quotTraceAdjunction adj)) FZ`.

## Source correspondence

- `enriched.tex`, Section 7 (`lines 3397–3638`,
  `arXiv:1701.00567v1`).

## Formalization notes

As noted in `EnrichingFromOplaxEquiv.lean`, Theorem 7.3
(`enriched.tex:3476-3493`) inherits the unitality assumption `[IsIso (Functor.OplaxMonoidal.η FZ)]`
from Proposition 6.12 (`enriched.tex:3241-3351`). Conversely,
`instIsIsoOplaxCenterLift_η` proves that every lifted functor `oplaxCenterLift adj` extracted from
a $\mathcal{V}$-monoidal category is automatically unital.
-/

public section

namespace Papers.arxiv_1701_00567

open CategoryTheory MonoidalCategory BraidedCategory

universe w w' w₁ w₂ w₃ v u₁ u₂ u₃

/-! ### 1. Automatic Unitality of `oplaxCenterLift adj` -/

section AutomaticUnitality

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type u₁} [VMonoidalCategory V C]
variable {F : V ⥤ ForgetEnrichment V C}

private lemma comp_postCompHom_eq_unitComp {a b : C}
    (g : 𝟙_ V ⟶ (vUnit V C ⟶[V] a)) (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    g ≫ postCompHom V (vUnit V C) f = unitComp V g f := by
  rw [postCompHom_def, unitComp_def, rightUnitor_inv_naturality_assoc,
    ← tensorHom_def_assoc, unitors_inv_equal]

/-- For any monoidal adjunction `adj : F ⊣ traceFunctor V C`, the oplax unit
`Functor.OplaxMonoidal.η F` is automatically an isomorphism, with explicit inverse
`ForgetEnrichment.homOf V (adj.unit.app (𝟙_ V))`. -/
theorem isIso_traceAdj_oplax_η (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] :
    IsIso (Functor.OplaxMonoidal.η F) := by
  let u₀ : 𝟙_ V ⟶ (vUnit V C ⟶[V] ForgetEnrichment.to V (F.obj (𝟙_ V))) := adj.unit.app (𝟙_ V)
  let invη : 𝟙_ (ForgetEnrichment V C) ⟶ F.obj (𝟙_ V) := ForgetEnrichment.homOf V u₀
  have hinv : ForgetEnrichment.homTo V invη = u₀ := ForgetEnrichment.homTo_homOf V u₀
  refine ⟨invη, ?_, ?_⟩
  · apply (adj.homEquiv (𝟙_ V) (F.obj (𝟙_ V))).injective
    rw [adj.homEquiv_naturality_right, Adjunction.homEquiv_id]
    have hη : adj.homEquiv (𝟙_ V) (𝟙_ (ForgetEnrichment V C)) (Functor.OplaxMonoidal.η F) =
        eId V (vUnit V C) := by
      have h := traceAdj_oplax_η_eq adj
      rw [h]
      exact (adj.homEquiv (𝟙_ V) (ForgetEnrichment.of V (vUnit V C))).apply_symm_apply _
    rw [hη, traceFunctor_map, hinv]
    change eId V (vUnit V C) ≫ postCompHom V (vUnit V C) u₀ = u₀
    rw [comp_postCompHom_eq_unitComp, unitComp_eId_left]
  · rw [← ForgetEnrichment.homOf_homTo V (invη ≫ Functor.OplaxMonoidal.η F),
      ← ForgetEnrichment.homOf_homTo V (𝟙 (𝟙_ (ForgetEnrichment V C)))]
    congr 1
    rw [ForgetEnrichment.homTo_comp, Category.assoc, ← unitComp_def, ForgetEnrichment.homTo_id,
      hinv]
    change unitComp V u₀ (ForgetEnrichment.homTo V (Functor.OplaxMonoidal.η F)) =
      eId V (vUnit V C)
    rw [← comp_postCompHom_eq_unitComp]
    exact adj.unit_app_unit_comp_map_η

/-- The oplax braided lift `oplaxCenterLift adj` of a left adjoint to `traceFunctor V C` is
automatically unital (`IsIso (Functor.OplaxMonoidal.η (oplaxCenterLift adj))`). -/
instance instIsIsoOplaxCenterLift_η [RigidVMonoidal V C] (adj : F ⊣ traceFunctor V C)
    [F.OplaxMonoidal] [adj.IsMonoidal] :
    IsIso (Functor.OplaxMonoidal.η (oplaxCenterLift adj)) := by
  have _ : IsIso (Functor.OplaxMonoidal.η F) := isIso_traceAdj_oplax_η adj
  exact isIso_oplaxCenterLift_η adj

end AutomaticUnitality

/-! ### 2. Morphisms and Equivalences of Pairs (Definition 7.1) -/

section PairMorphisms

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]

/-- Definition 7.1 (`enriched.tex:3408-3458`): a morphism
$(G, \nu, \gamma) : (\mathcal{T}', {\mathcal{F}'}^Z) \to (\mathcal{T}, \mathcal{F}^Z)$ between
pairs consisting of a monoidal category equipped with a braided oplax monoidal functor into its
reversed Drinfeld center. -/
structure PairMorphism
    {T' : Type u₁} [Category.{w₁} T'] [MonoidalCategory T']
    {T : Type u₂} [Category.{w₂} T] [MonoidalCategory T]
    (FZ' : V ⥤ RevCenter T') [FZ'.OplaxMonoidal] [FZ'.OplaxBraided]
    (FZ : V ⥤ RevCenter T) [FZ.OplaxMonoidal] [FZ.OplaxBraided] where
  /-- Underlying functor $G : \mathcal{T}' \to \mathcal{T}$. -/
  G : T' ⥤ T
  /-- Oplax monoidal structure $(G, \nu)$ on $G$. -/
  [G_oplax : G.OplaxMonoidal]
  /-- Action coherence natural isomorphism $\gamma : \mathcal{F}' \circ G \cong \mathcal{F}$. -/
  γ : forgetF FZ' ⋙ G ≅ forgetF FZ
  /-- Oplax monoidal coherence (Equation (7.1), `enriched.tex:3413-3431`). -/
  pair_δ : ∀ u v : V,
    G.map (Functor.OplaxMonoidal.δ (forgetF FZ') u v) ≫
        Functor.OplaxMonoidal.δ G ((forgetF FZ').obj u) ((forgetF FZ').obj v) ≫
        (γ.hom.app u ⊗ₘ γ.hom.app v) =
      γ.hom.app (u ⊗ v) ≫ Functor.OplaxMonoidal.δ (forgetF FZ) u v
  /-- Unitality of the action coherence isomorphism (`enriched.tex:3432`). -/
  pair_η :
    G.map (Functor.OplaxMonoidal.η (forgetF FZ')) ≫ Functor.OplaxMonoidal.η G =
      γ.hom.app (𝟙_ V) ≫ Functor.OplaxMonoidal.η (forgetF FZ)
  /-- Compatibility with half-braidings (Equation (7.2),
  `enriched.tex:3436-3457`). -/
  compat_halfBraiding : ∀ (c : T') (v : V),
    G.map (centerHalfBraiding FZ' c v).hom ≫
        Functor.OplaxMonoidal.δ G ((forgetF FZ').obj v) c ≫
        (γ.hom.app v ▷ G.obj c) =
      Functor.OplaxMonoidal.δ G c ((forgetF FZ').obj v) ≫
        (G.obj c ◁ γ.hom.app v) ≫
        (centerHalfBraiding FZ (G.obj c) v).hom

attribute [scoped instance] PairMorphism.G_oplax

namespace PairMorphism

/-- Identity pair morphism on $(\mathcal{T}, \mathcal{F}^Z)$. -/
def id {T : Type u₁} [Category.{w₁} T] [MonoidalCategory T]
    (FZ : V ⥤ RevCenter T) [FZ.OplaxMonoidal] [FZ.OplaxBraided] : PairMorphism FZ FZ where
  G := 𝟭 T
  γ := Functor.rightUnitor (forgetF FZ)
  pair_δ u v := by
    dsimp only [Functor.rightUnitor_hom_app, Functor.id_map]
    rw [Functor.OplaxMonoidal.id_δ]
    simp only [Functor.id_obj, id_tensorHom_id, Category.comp_id]
    exact (Category.id_comp _).symm
  pair_η := by
    dsimp only [Functor.rightUnitor_hom_app, Functor.id_map]
    rw [Functor.OplaxMonoidal.id_η]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  compat_halfBraiding c v := by
    dsimp only [Functor.rightUnitor_hom_app, Functor.id_obj, Functor.id_map]
    simp [Functor.OplaxMonoidal.id_δ]

/-- Composition of pair morphisms. -/
def comp
    {T₁ : Type u₁} [Category.{w₁} T₁] [MonoidalCategory T₁]
    {T₂ : Type u₂} [Category.{w₂} T₂] [MonoidalCategory T₂]
    {T₃ : Type u₃} [Category.{w₃} T₃] [MonoidalCategory T₃]
    {FZ₁ : V ⥤ RevCenter T₁} [FZ₁.OplaxMonoidal] [FZ₁.OplaxBraided]
    {FZ₂ : V ⥤ RevCenter T₂} [FZ₂.OplaxMonoidal] [FZ₂.OplaxBraided]
    {FZ₃ : V ⥤ RevCenter T₃} [FZ₃.OplaxMonoidal] [FZ₃.OplaxBraided]
    (m₁ : PairMorphism FZ₁ FZ₂) (m₂ : PairMorphism FZ₂ FZ₃) :
    PairMorphism FZ₁ FZ₃ where
  G := m₁.G ⋙ m₂.G
  γ := NatIso.ofComponents
    (fun v ↦
      { hom := m₂.G.map (m₁.γ.hom.app v) ≫ m₂.γ.hom.app v
        inv := m₂.γ.inv.app v ≫ m₂.G.map (m₁.γ.inv.app v)
        hom_inv_id := by
          rw [Category.assoc, Iso.hom_inv_id_app_assoc, ← m₂.G.map_comp, Iso.hom_inv_id_app]
          exact m₂.G.map_id _
        inv_hom_id := by
          rw [Category.assoc, ← m₂.G.map_comp_assoc, Iso.inv_hom_id_app, m₂.G.map_id,
            Category.id_comp, Iso.inv_hom_id_app] })
    fun {u v} f ↦ by
      change m₂.G.map ((forgetF FZ₁ ⋙ m₁.G).map f) ≫
          (m₂.G.map (m₁.γ.hom.app v) ≫ m₂.γ.hom.app v) =
        (m₂.G.map (m₁.γ.hom.app u) ≫ m₂.γ.hom.app u) ≫ (forgetF FZ₃).map f
      rw [← m₂.G.map_comp_assoc, m₁.γ.hom.naturality, m₂.G.map_comp_assoc]
      exact (congrArg (m₂.G.map (m₁.γ.hom.app u) ≫ ·) (m₂.γ.hom.naturality f)).trans
        (Category.assoc _ _ _).symm
  pair_δ u v := by
    dsimp only [NatIso.ofComponents_hom_app, Functor.comp_map]
    rw [Functor.OplaxMonoidal.comp_δ, ← tensorHom_comp_tensorHom, Category.assoc]
    slice_lhs 3 4 => rw [Functor.OplaxMonoidal.δ_natural]
    slice_lhs 1 3 =>
      rw [← m₂.G.map_comp, ← m₂.G.map_comp, m₁.pair_δ u v, m₂.G.map_comp]
    simp only [Category.assoc]
    rw [m₂.pair_δ u v]
  pair_η := by
    dsimp only [NatIso.ofComponents_hom_app, Functor.comp_map]
    rw [Functor.OplaxMonoidal.comp_η, ← Category.assoc, ← m₂.G.map_comp,
      m₁.pair_η, m₂.G.map_comp, Category.assoc, m₂.pair_η, Category.assoc]
  compat_halfBraiding c v := by
    dsimp only [NatIso.ofComponents_hom_app, Functor.comp_obj, Functor.comp_map]
    rw [Functor.OplaxMonoidal.comp_δ, Functor.OplaxMonoidal.comp_δ,
      comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]
    slice_lhs 3 4 => rw [Functor.OplaxMonoidal.δ_natural_left]
    slice_lhs 1 3 =>
      rw [← m₂.G.map_comp, ← m₂.G.map_comp, m₁.compat_halfBraiding c v,
        m₂.G.map_comp, m₂.G.map_comp]
    simp only [Category.assoc]
    slice_lhs 3 5 => rw [m₂.compat_halfBraiding (m₁.G.obj c) v]
    slice_lhs 2 3 => rw [← Functor.OplaxMonoidal.δ_natural_right]
    simp only [Category.assoc]

end PairMorphism

/-- Definition 7.1 (`enriched.tex:3459`): an equivalence of pairs
$(\mathcal{T}', {\mathcal{F}'}^Z) \simeq (\mathcal{T}, \mathcal{F}^Z)$, i.e., a pair morphism
whose underlying functor is a strong monoidal equivalence `e : T' ≌ T`. -/
structure PairEquivalence
    {T' : Type u₁} [Category.{w₁} T'] [MonoidalCategory T']
    {T : Type u₂} [Category.{w₂} T] [MonoidalCategory T]
    (FZ' : V ⥤ RevCenter T') [FZ'.OplaxMonoidal] [FZ'.OplaxBraided]
    (FZ : V ⥤ RevCenter T) [FZ.OplaxMonoidal] [FZ.OplaxBraided] where
  /-- Underlying equivalence of categories $e : \mathcal{T}' \simeq \mathcal{T}$. -/
  e : T' ≌ T
  /-- Strong monoidal structure on the forward functor `e.functor`. -/
  [e_functor_monoidal : e.functor.Monoidal]
  /-- Strong monoidal structure on the inverse functor `e.inverse`. -/
  [e_inverse_monoidal : e.inverse.Monoidal]
  /-- Monoidal equivalence compatibility `e.IsMonoidal`. -/
  [e_isMonoidal : e.IsMonoidal]
  /-- Action coherence natural isomorphism $\gamma : \mathcal{F}' \circ G \cong \mathcal{F}$. -/
  γ : forgetF FZ' ⋙ e.functor ≅ forgetF FZ
  /-- Oplax monoidal coherence (Equation (7.1), `enriched.tex:3413-3431`). -/
  pair_δ : ∀ u v : V,
    e.functor.map (Functor.OplaxMonoidal.δ (forgetF FZ') u v) ≫
        Functor.OplaxMonoidal.δ e.functor ((forgetF FZ').obj u) ((forgetF FZ').obj v) ≫
        (γ.hom.app u ⊗ₘ γ.hom.app v) =
      γ.hom.app (u ⊗ v) ≫ Functor.OplaxMonoidal.δ (forgetF FZ) u v
  /-- Unitality of the action coherence isomorphism (`enriched.tex:3432`). -/
  pair_η :
    e.functor.map (Functor.OplaxMonoidal.η (forgetF FZ')) ≫
        Functor.OplaxMonoidal.η e.functor =
      γ.hom.app (𝟙_ V) ≫ Functor.OplaxMonoidal.η (forgetF FZ)
  /-- Compatibility with half-braidings (Equation (7.2),
  `enriched.tex:3436-3457`). -/
  compat_halfBraiding : ∀ (c : T') (v : V),
    e.functor.map (centerHalfBraiding FZ' c v).hom ≫
        Functor.OplaxMonoidal.δ e.functor ((forgetF FZ').obj v) c ≫
        (γ.hom.app v ▷ e.functor.obj c) =
      Functor.OplaxMonoidal.δ e.functor c ((forgetF FZ').obj v) ≫
        (e.functor.obj c ◁ γ.hom.app v) ≫
        (centerHalfBraiding FZ (e.functor.obj c) v).hom

attribute [scoped instance] PairEquivalence.e_functor_monoidal
attribute [scoped instance] PairEquivalence.e_inverse_monoidal
attribute [scoped instance] PairEquivalence.e_isMonoidal

namespace PairEquivalence

/-- Underlying `PairMorphism` of a `PairEquivalence`. -/
@[expose] def toPairMorphism
    {T' : Type u₁} [Category.{w₁} T'] [MonoidalCategory T']
    {T : Type u₂} [Category.{w₂} T] [MonoidalCategory T]
    {FZ' : V ⥤ RevCenter T'} [FZ'.OplaxMonoidal] [FZ'.OplaxBraided]
    {FZ : V ⥤ RevCenter T} [FZ.OplaxMonoidal] [FZ.OplaxBraided]
    (E : PairEquivalence FZ' FZ) : PairMorphism FZ' FZ where
  G := E.e.functor
  γ := E.γ
  pair_δ := E.pair_δ
  pair_η := E.pair_η
  compat_halfBraiding := E.compat_halfBraiding

@[simp]
theorem toPairMorphism_G
    {T' : Type u₁} [Category.{w₁} T'] [MonoidalCategory T']
    {T : Type u₂} [Category.{w₂} T] [MonoidalCategory T]
    {FZ' : V ⥤ RevCenter T'} [FZ'.OplaxMonoidal] [FZ'.OplaxBraided]
    {FZ : V ⥤ RevCenter T} [FZ.OplaxMonoidal] [FZ.OplaxBraided]
    (E : PairEquivalence FZ' FZ) : E.toPairMorphism.G = E.e.functor := rfl

@[simp]
theorem toPairMorphism_γ
    {T' : Type u₁} [Category.{w₁} T'] [MonoidalCategory T']
    {T : Type u₂} [Category.{w₂} T] [MonoidalCategory T]
    {FZ' : V ⥤ RevCenter T'} [FZ'.OplaxMonoidal] [FZ'.OplaxBraided]
    {FZ : V ⥤ RevCenter T} [FZ.OplaxMonoidal] [FZ.OplaxBraided]
    (E : PairEquivalence FZ' FZ) : E.toPairMorphism.γ = E.γ := rfl

/-- Reflexivity of `PairEquivalence`. -/
def refl {T : Type u₁} [Category.{w₁} T] [MonoidalCategory T]
    (FZ : V ⥤ RevCenter T) [FZ.OplaxMonoidal] [FZ.OplaxBraided] : PairEquivalence FZ FZ where
  e := CategoryTheory.Equivalence.refl
  γ := Functor.rightUnitor (forgetF FZ)
  pair_δ u v := (PairMorphism.id FZ).pair_δ u v
  pair_η := (PairMorphism.id FZ).pair_η
  compat_halfBraiding c v := (PairMorphism.id FZ).compat_halfBraiding c v

/-- Transitivity of `PairEquivalence`. -/
def trans
    {T₁ : Type u₁} [Category.{w₁} T₁] [MonoidalCategory T₁]
    {T₂ : Type u₂} [Category.{w₂} T₂] [MonoidalCategory T₂]
    {T₃ : Type u₃} [Category.{w₃} T₃] [MonoidalCategory T₃]
    {FZ₁ : V ⥤ RevCenter T₁} [FZ₁.OplaxMonoidal] [FZ₁.OplaxBraided]
    {FZ₂ : V ⥤ RevCenter T₂} [FZ₂.OplaxMonoidal] [FZ₂.OplaxBraided]
    {FZ₃ : V ⥤ RevCenter T₃} [FZ₃.OplaxMonoidal] [FZ₃.OplaxBraided]
    (E₁ : PairEquivalence FZ₁ FZ₂) (E₂ : PairEquivalence FZ₂ FZ₃) :
    PairEquivalence FZ₁ FZ₃ where
  e := E₁.e.trans E₂.e
  γ := (E₁.toPairMorphism.comp E₂.toPairMorphism).γ
  pair_δ u v := (E₁.toPairMorphism.comp E₂.toPairMorphism).pair_δ u v
  pair_η := (E₁.toPairMorphism.comp E₂.toPairMorphism).pair_η
  compat_halfBraiding c v := (E₁.toPairMorphism.comp E₂.toPairMorphism).compat_halfBraiding c v

private lemma equiv_unitInv_comp_inverse_δ
    {T' : Type u₁} [Category.{w₁} T'] [MonoidalCategory T']
    {T : Type u₂} [Category.{w₂} T] [MonoidalCategory T]
    (e : T' ≌ T) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal] (X Y : T') :
    e.inverse.map (Functor.OplaxMonoidal.δ e.functor X Y) ≫
        Functor.OplaxMonoidal.δ e.inverse (e.functor.obj X) (e.functor.obj Y) ≫
        (e.unitIso.inv.app X ⊗ₘ e.unitIso.inv.app Y) =
      e.unitIso.inv.app (X ⊗ Y) := by
  rw [← cancel_epi (e.unitIso.hom.app (X ⊗ Y)),
    e.unitIso_hom_app_tensor_comp_inverse_map_δ_functor_assoc X Y,
    Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom,
    Iso.hom_inv_id_app, Iso.hom_inv_id_app, Iso.hom_inv_id_app]
  dsimp only [Functor.id_obj]
  exact id_tensorHom_id X Y

private lemma equiv_unitInv_comp_inverse_η
    {T' : Type u₁} [Category.{w₁} T'] [MonoidalCategory T']
    {T : Type u₂} [Category.{w₂} T] [MonoidalCategory T]
    (e : T' ≌ T) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal] :
    e.inverse.map (Functor.OplaxMonoidal.η e.functor) ≫
        Functor.OplaxMonoidal.η e.inverse =
      e.unitIso.inv.app (𝟙_ T') := by
  rw [← cancel_epi (e.unitIso.hom.app (𝟙_ T')),
    e.unitIso_hom_app_comp_inverse_map_η_functor_assoc,
    Functor.Monoidal.ε_η, Iso.hom_inv_id_app]
  rfl

/-- Symmetry of `PairEquivalence`. -/
def symm
    {T' : Type u₁} [Category.{w₁} T'] [MonoidalCategory T']
    {T : Type u₂} [Category.{w₂} T] [MonoidalCategory T]
    {FZ' : V ⥤ RevCenter T'} [FZ'.OplaxMonoidal] [FZ'.OplaxBraided]
    {FZ : V ⥤ RevCenter T} [FZ.OplaxMonoidal] [FZ.OplaxBraided]
    (E : PairEquivalence FZ' FZ) : PairEquivalence FZ FZ' where
  e := E.e.symm
  γ := NatIso.ofComponents
    (fun v ↦
      { hom := E.e.inverse.map (E.γ.inv.app v) ≫ E.e.unitIso.inv.app ((forgetF FZ').obj v)
        inv := E.e.unitIso.hom.app ((forgetF FZ').obj v) ≫ E.e.inverse.map (E.γ.hom.app v)
        hom_inv_id := by
          rw [Category.assoc, Iso.inv_hom_id_app_assoc, ← E.e.inverse.map_comp,
            Iso.inv_hom_id_app, E.e.inverse.map_id]
          rfl
        inv_hom_id := by
          rw [Category.assoc, ← E.e.inverse.map_comp_assoc, Iso.hom_inv_id_app]
          simp })
    fun f ↦ by
      dsimp only [Equivalence.symm_functor, Functor.comp_obj, Functor.comp_map]
      rw [← E.e.inverse.map_comp_assoc, E.γ.inv.naturality, E.e.inverse.map_comp_assoc,
        Category.assoc]
      exact congrArg (E.e.inverse.map (E.γ.inv.app _) ≫ ·)
        (E.e.unitIso.inv.naturality ((forgetF FZ').map f))
  pair_δ u v := by
    dsimp only [Equivalence.symm_functor, NatIso.ofComponents_hom_app]
    rw [← cancel_epi (E.e.inverse.map (E.γ.hom.app (u ⊗ v)))]
    simp only [Category.assoc]
    rw [← E.e.inverse.map_comp_assoc, ← E.e.inverse.map_comp_assoc, Iso.hom_inv_id_app,
      E.e.inverse.map_id, Category.id_comp, ← E.pair_δ u v,
      E.e.inverse.map_comp, E.e.inverse.map_comp, ← tensorHom_comp_tensorHom]
    simp only [Category.assoc]
    slice_lhs 3 4 => rw [← Functor.OplaxMonoidal.δ_natural]
    have h45 : (E.e.inverse.map (E.γ.hom.app u) ⊗ₘ E.e.inverse.map (E.γ.hom.app v)) ≫
          (E.e.inverse.map (E.γ.inv.app u) ⊗ₘ E.e.inverse.map (E.γ.inv.app v)) =
        𝟙 (E.e.inverse.obj (E.e.functor.obj ((forgetF FZ').obj u)) ⊗
          E.e.inverse.obj (E.e.functor.obj ((forgetF FZ').obj v))) := by
      rw [tensorHom_comp_tensorHom, ← E.e.inverse.map_comp, ← E.e.inverse.map_comp,
        Iso.hom_inv_id_app, Iso.hom_inv_id_app]
      simp
    slice_lhs 4 5 => rw [h45]
    rw [Category.id_comp]
    slice_lhs 2 4 => rw [equiv_unitInv_comp_inverse_δ E.e]
    exact E.e.unitIso.inv.naturality (Functor.OplaxMonoidal.δ (forgetF FZ') u v)
  pair_η := by
    dsimp only [Equivalence.symm_functor, NatIso.ofComponents_hom_app]
    rw [← cancel_epi (E.e.inverse.map (E.γ.hom.app (𝟙_ V)))]
    simp only [Category.assoc]
    rw [← E.e.inverse.map_comp_assoc, ← E.e.inverse.map_comp_assoc, Iso.hom_inv_id_app,
      E.e.inverse.map_id, Category.id_comp, ← E.pair_η, E.e.inverse.map_comp, Category.assoc,
      equiv_unitInv_comp_inverse_η E.e]
    exact E.e.unitIso.inv.naturality (Functor.OplaxMonoidal.η (forgetF FZ'))
  compat_halfBraiding d v := by
    dsimp only [Equivalence.symm_functor, NatIso.ofComponents_hom_app]
    let c := E.e.inverse.obj d
    have hcu : E.e.inverse.map (E.e.counitIso.hom.app d) = E.e.unitIso.inv.app c := by
      have htri := E.e.unit_inverse_comp d
      rw [← cancel_epi (E.e.unitIso.hom.app c)]
      exact htri.trans (Iso.hom_inv_id_app E.e.unitIso c).symm
    have hnat : (E.e.counitIso.hom.app d ▷ (forgetF FZ).obj v) ≫
          (centerHalfBraiding FZ d v).hom =
        (centerHalfBraiding FZ (E.e.functor.obj c) v).hom ≫
          ((forgetF FZ).obj v ◁ E.e.counitIso.hom.app d) :=
      centerHalfBraiding_natural_obj FZ (E.e.counitIso.hom.app d) v
    have hcompat := congrArg E.e.inverse.map (E.compat_halfBraiding c v)
    rw [E.e.inverse.map_comp, E.e.inverse.map_comp, E.e.inverse.map_comp,
      E.e.inverse.map_comp] at hcompat
    have hstep := congrArg (· ≫ Functor.OplaxMonoidal.δ E.e.inverse ((forgetF FZ).obj v)
        (E.e.functor.obj c) ≫
        ((E.e.inverse.map (E.γ.inv.app v) ≫ E.e.unitIso.inv.app ((forgetF FZ').obj v)) ⊗ₘ
          E.e.unitIso.inv.app c)) hcompat
    simp only [Category.assoc] at hstep
    have hL : E.e.inverse.map (E.e.functor.map (centerHalfBraiding FZ' c v).hom) ≫
          E.e.inverse.map (Functor.OplaxMonoidal.δ E.e.functor ((forgetF FZ').obj v) c) ≫
          E.e.inverse.map (E.γ.hom.app v ▷ E.e.functor.obj c) ≫
          Functor.OplaxMonoidal.δ E.e.inverse ((forgetF FZ).obj v) (E.e.functor.obj c) ≫
          ((E.e.inverse.map (E.γ.inv.app v) ≫ E.e.unitIso.inv.app ((forgetF FZ').obj v)) ⊗ₘ
            E.e.unitIso.inv.app c) =
        E.e.unitIso.inv.app (c ⊗ (forgetF FZ').obj v) ≫
          (centerHalfBraiding FZ' c v).hom := by
      have hsplit : ((E.e.inverse.map (E.γ.inv.app v) ≫
              E.e.unitIso.inv.app ((forgetF FZ').obj v)) ⊗ₘ E.e.unitIso.inv.app c) =
          (E.e.inverse.map (E.γ.inv.app v) ▷ E.e.inverse.obj (E.e.functor.obj c)) ≫
            (E.e.unitIso.inv.app ((forgetF FZ').obj v) ⊗ₘ E.e.unitIso.inv.app c) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
      rw [hsplit]
      slice_lhs 3 4 => rw [← Functor.OplaxMonoidal.δ_natural_left]
      slice_lhs 4 5 =>
        rw [← comp_whiskerRight, ← E.e.inverse.map_comp, Iso.hom_inv_id_app,
          E.e.inverse.map_id, id_whiskerRight]
      rw [Category.id_comp]
      dsimp only [Functor.comp_obj]
      slice_lhs 2 4 => rw [equiv_unitInv_comp_inverse_δ E.e]
      exact E.e.unitIso.inv.naturality (centerHalfBraiding FZ' c v).hom
    have hR : E.e.inverse.map (Functor.OplaxMonoidal.δ E.e.functor c ((forgetF FZ').obj v)) ≫
          E.e.inverse.map (E.e.functor.obj c ◁ E.γ.hom.app v) ≫
          E.e.inverse.map (centerHalfBraiding FZ (E.e.functor.obj c) v).hom ≫
          Functor.OplaxMonoidal.δ E.e.inverse ((forgetF FZ).obj v) (E.e.functor.obj c) ≫
          ((E.e.inverse.map (E.γ.inv.app v) ≫ E.e.unitIso.inv.app ((forgetF FZ').obj v)) ⊗ₘ
            E.e.unitIso.inv.app c) =
        E.e.unitIso.inv.app (c ⊗ (forgetF FZ').obj v) ≫
          (c ◁ (E.e.unitIso.hom.app ((forgetF FZ').obj v) ≫
            E.e.inverse.map (E.γ.hom.app v))) ≫
          Functor.LaxMonoidal.μ E.e.inverse d ((forgetF FZ).obj v) ≫
          E.e.inverse.map (centerHalfBraiding FZ d v).hom ≫
          Functor.OplaxMonoidal.δ E.e.inverse ((forgetF FZ).obj v) d ≫
          ((E.e.inverse.map (E.γ.inv.app v) ≫
            E.e.unitIso.inv.app ((forgetF FZ').obj v)) ▷ c) := by
      have hright : ((E.e.inverse.map (E.γ.inv.app v) ≫
              E.e.unitIso.inv.app ((forgetF FZ').obj v)) ⊗ₘ E.e.unitIso.inv.app c) =
          (E.e.inverse.obj ((forgetF FZ).obj v) ◁ E.e.inverse.map (E.e.counitIso.hom.app d)) ≫
            ((E.e.inverse.map (E.γ.inv.app v) ≫
              E.e.unitIso.inv.app ((forgetF FZ').obj v)) ▷ c) := by
        rw [hcu, tensorHom_def']
        rfl
      rw [hright]
      slice_lhs 4 5 => rw [Functor.OplaxMonoidal.δ_natural_right]
      slice_lhs 3 4 => rw [← E.e.inverse.map_comp, ← hnat, E.e.inverse.map_comp]
      simp only [Category.assoc]
      rw [← cancel_epi (E.e.unitIso.hom.app (c ⊗ (forgetF FZ').obj v)),
        Iso.hom_inv_id_app_assoc,
        E.e.unitIso_hom_app_tensor_comp_inverse_map_δ_functor_assoc]
      slice_lhs 2 3 => rw [← Functor.LaxMonoidal.μ_natural_right]
      slice_lhs 3 4 => rw [← Functor.LaxMonoidal.μ_natural_left]
      have hwhisk : (E.e.unitIso.hom.app c ⊗ₘ E.e.unitIso.hom.app ((forgetF FZ').obj v)) ≫
            (E.e.inverse.obj (E.e.functor.obj c) ◁ E.e.inverse.map (E.γ.hom.app v)) ≫
            (E.e.inverse.map (E.e.counitIso.hom.app d) ▷ E.e.inverse.obj ((forgetF FZ).obj v)) =
          c ◁ (E.e.unitIso.hom.app ((forgetF FZ').obj v) ≫ E.e.inverse.map (E.γ.hom.app v)) := by
        rw [tensorHom_def'_assoc]
        dsimp only [Functor.comp_obj]
        slice_lhs 2 3 => rw [← whisker_exchange]
        simp only [Category.assoc, Functor.id_obj]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight, hcu,
          Iso.hom_inv_id_app]
        dsimp only [Functor.id_obj]
        rw [id_whiskerRight, Category.comp_id]
      slice_lhs 1 3 => rw [hwhisk]
      simp only [Category.assoc, Functor.id_obj]
    have hmain := hL.symm.trans (hstep.trans hR)
    have hcancel := (cancel_epi (E.e.unitIso.inv.app (c ⊗ (forgetF FZ').obj v))).mp hmain
    have hmid : (c ◁ (E.e.inverse.map (E.γ.inv.app v) ≫
            E.e.unitIso.inv.app ((forgetF FZ').obj v))) ≫
          (c ◁ (E.e.unitIso.hom.app ((forgetF FZ').obj v) ≫
            E.e.inverse.map (E.γ.hom.app v))) = 𝟙 (c ⊗ E.e.inverse.obj ((forgetF FZ).obj v)) := by
      rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_app_assoc,
        ← E.e.inverse.map_comp, Iso.inv_hom_id_app, E.e.inverse.map_id,
        MonoidalCategory.whiskerLeft_id]
    have hfin := congrArg (Functor.OplaxMonoidal.δ E.e.inverse d ((forgetF FZ).obj v) ≫
      (c ◁ (E.e.inverse.map (E.γ.inv.app v) ≫ E.e.unitIso.inv.app ((forgetF FZ').obj v))) ≫ ·)
      hcancel
    rw [reassoc_of% hmid, Functor.Monoidal.δ_μ_assoc] at hfin
    exact hfin.symm

end PairEquivalence

end PairMorphisms

/-! ### 3. Theorem 7.3 -/

section FromFunctorToEnrichedAndBack

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {T : Type u₁} [Category.{w'} T] [MonoidalCategory T] [IsStrictMonoidal T]
  [RigidCategory T]
variable {R : T ⥤ V} {FZ : V ⥤ RevCenter T} [FZ.OplaxMonoidal] [FZ.OplaxBraided]

private lemma quotEvalMor_eHomCast_dom' (adj : forgetF FZ ⊣ R) {x x' y : QuotCat adj}
    (hx : x' = x) :
    (x.to ◁ (forgetF FZ).map (eHomCast V hx (rfl : y = y))) ≫ quotEvalMor adj x y =
      (eqToHom (congrArg QuotCat.to hx.symm) ▷ (forgetF FZ).obj (x' ⟶[V] y)) ≫
        quotEvalMor adj x' y := by
  subst hx; simp

omit [IsStrictMonoidal T] [RigidCategory T] in
private lemma quotHalfBraid_whisker_right' {A B U V₀ V₁ : T}
    (h : B ⊗ U ⟶ U ⊗ B) (g : V₀ ⟶ V₁) :
    (α_ A B (U ⊗ V₀)).hom ≫ (A ◁ (α_ B U V₀).inv) ≫ (A ◁ (h ▷ V₀)) ≫
        (A ◁ (α_ U B V₀).hom) ≫ (α_ A U (B ⊗ V₀)).inv ≫ ((A ⊗ U) ◁ (B ◁ g)) =
      ((A ⊗ B) ◁ (U ◁ g)) ≫ (α_ A B (U ⊗ V₁)).hom ≫ (A ◁ (α_ B U V₁).inv) ≫
        (A ◁ (h ▷ V₁)) ≫ (A ◁ (α_ U B V₁).hom) ≫ (α_ A U (B ⊗ V₁)).inv := by
  slice_lhs 5 6 => rw [← associator_inv_naturality_right]
  slice_lhs 4 5 => rw [← MonoidalCategory.whiskerLeft_comp, ← associator_naturality_right,
    MonoidalCategory.whiskerLeft_comp]
  slice_lhs 3 4 => rw [← MonoidalCategory.whiskerLeft_comp, ← whisker_exchange,
    MonoidalCategory.whiskerLeft_comp]
  slice_lhs 2 3 => rw [← MonoidalCategory.whiskerLeft_comp, ← associator_inv_naturality_right,
    MonoidalCategory.whiskerLeft_comp]
  slice_lhs 1 2 => rw [← associator_naturality_right]
  simp only [Category.assoc]

omit [IsStrictMonoidal T] [RigidCategory T] in
private lemma quotHalfBraid_whisker_left' {A B U₀ U₁ V₀ : T} {f : U₀ ⟶ U₁}
    (h₁ : B ⊗ U₀ ⟶ U₀ ⊗ B) (h₂ : B ⊗ U₁ ⟶ U₁ ⊗ B) (hf : (B ◁ f) ≫ h₂ = h₁ ≫ (f ▷ B)) :
    ((A ⊗ B) ◁ (f ▷ V₀)) ≫ (α_ A B (U₁ ⊗ V₀)).hom ≫ (A ◁ (α_ B U₁ V₀).inv) ≫
        (A ◁ (h₂ ▷ V₀)) ≫ (A ◁ (α_ U₁ B V₀).hom) ≫ (α_ A U₁ (B ⊗ V₀)).inv =
      (α_ A B (U₀ ⊗ V₀)).hom ≫ (A ◁ (α_ B U₀ V₀).inv) ≫ (A ◁ (h₁ ▷ V₀)) ≫
        (A ◁ (α_ U₀ B V₀).hom) ≫ (α_ A U₀ (B ⊗ V₀)).inv ≫ ((A ◁ f) ▷ (B ⊗ V₀)) := by
  slice_lhs 1 2 => rw [associator_naturality_right]
  slice_lhs 2 3 => rw [← MonoidalCategory.whiskerLeft_comp, associator_inv_naturality_middle,
    MonoidalCategory.whiskerLeft_comp]
  slice_lhs 3 4 => rw [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight, hf,
    comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  slice_lhs 4 5 => rw [← MonoidalCategory.whiskerLeft_comp, associator_naturality_left,
    MonoidalCategory.whiskerLeft_comp]
  slice_lhs 5 6 => rw [associator_inv_naturality_middle]

omit [BraidedCategory V] [IsStrictMonoidal T] [FZ.OplaxBraided] in
private lemma quotTensorHom_mate_tensorHom' (adj : forgetF FZ ⊣ R)
    {a b c d : QuotCat adj} {u v : V} (f : u ⟶ (a ⟶[V] c)) (g : v ⟶ (b ⟶[V] d)) :
    ((a.to ⊗ b.to) ◁ (forgetF FZ).map ((f ⊗ₘ g) ≫ quotTensorHom adj a b c d)) ≫
        quotEvalMor adj (QuotCat.of (a.to ⊗ b.to)) (QuotCat.of (c.to ⊗ d.to)) =
      ((a.to ⊗ b.to) ◁ Functor.OplaxMonoidal.δ (forgetF FZ) u v) ≫
        (α_ a.to b.to ((forgetF FZ).obj u ⊗ (forgetF FZ).obj v)).hom ≫
        (a.to ◁ (α_ b.to ((forgetF FZ).obj u) ((forgetF FZ).obj v)).inv) ≫
        (a.to ◁ ((centerHalfBraiding FZ b.to u).hom ▷ (forgetF FZ).obj v)) ≫
        (a.to ◁ (α_ ((forgetF FZ).obj u) b.to ((forgetF FZ).obj v)).hom) ≫
        (α_ a.to ((forgetF FZ).obj u) (b.to ⊗ (forgetF FZ).obj v)).inv ≫
        (((a.to ◁ (forgetF FZ).map f) ≫ quotEvalMor adj a c) ⊗ₘ
          ((b.to ◁ (forgetF FZ).map g) ≫ quotEvalMor adj b d)) := by
  rw [CategoryTheory.Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    quotTensorHom_eval, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← Functor.OplaxMonoidal.δ_natural, MonoidalCategory.whiskerLeft_comp_assoc]
  congr 1
  rw [tensorHom_def ((forgetF FZ).map f) ((forgetF FZ).map g),
    MonoidalCategory.whiskerLeft_comp_assoc]
  slice_lhs 2 7 => rw [← quotHalfBraid_whisker_right']
  slice_lhs 1 6 =>
    rw [quotHalfBraid_whisker_left' _ _ (centerHalfBraiding_natural_V FZ b.to f)]
  simp only [Category.assoc]
  congr 5
  rw [← tensorHom_def_assoc, tensorHom_comp_tensorHom]

variable [IsIso (Functor.OplaxMonoidal.η FZ)]

/-- On-the-nose agreement of the half-braiding extracted from `QuotCat adj` and transported by
`quotToT adj` with `centerHalfBraiding FZ` (`enriched.tex:3576-3637`). -/
theorem quotToT_map_halfBraidingHom (adj : forgetF FZ ⊣ R) (c : QuotCat adj) (v : V) :
    (quotToT adj).map (halfBraidingHom (quotTraceAdjunction adj) c v) =
      (centerHalfBraiding FZ c.to v).hom := by
  have hmate := quotToT_map_homAdjunction_homEquiv_symm adj c v
    ((quotLeftAdjoint adj).obj v ⊗ ForgetEnrichment.of V c)
    (halfBraidingMate (quotTraceAdjunction adj) c v)
  refine (congrArg (quotToT adj).map (halfBraidingHom_def (quotTraceAdjunction adj) c v)).trans
    (hmate.trans ((quotAdj_homEquiv_symm_eq adj c
      (QuotCat.of ((forgetF FZ).obj v ⊗ c.to))
      (halfBraidingMate (quotTraceAdjunction adj) c v)).trans ?_))
  let u₁ : QuotCat adj := QuotCat.of (𝟙_ T)
  let d : QuotCat adj := QuotCat.of ((forgetF FZ).obj v)
  let ηv : v ⟶ (u₁ ⟶[V] d) := (quotTraceAdjunction adj).unit.app v
  have htv : QuotCat.of (adj := adj) (u₁.to ⊗ c.to) = c := vUnit_tensor V c
  have hmateDef : halfBraidingMate (quotTraceAdjunction adj) c v =
      (ρ_ v).inv ≫ (ηv ⊗ₘ eId V c) ≫ quotTensorHom adj u₁ c d c ≫ eHomCast V htv rfl :=
    halfBraidingMate_def (quotTraceAdjunction adj) c v
  have hmc : (forgetF FZ).map (((ρ_ v).inv ≫ ((ηv ⊗ₘ eId V c) ≫ quotTensorHom adj u₁ c d c) ≫
        eHomCast V htv (rfl : QuotCat.of (d.to ⊗ c.to) = _) :
        v ⟶ (c ⟶[V] QuotCat.of (d.to ⊗ c.to)))) =
      (forgetF FZ).map (ρ_ v).inv ≫
        (forgetF FZ).map ((ηv ⊗ₘ eId V c) ≫ quotTensorHom adj u₁ c d c) ≫
        (forgetF FZ).map (eHomCast V htv (rfl : QuotCat.of (d.to ⊗ c.to) = _)) := by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  have h1 : (c.to ◁ (forgetF FZ).map (halfBraidingMate (quotTraceAdjunction adj) c v)) ≫
        quotEvalMor adj c (QuotCat.of (d.to ⊗ c.to)) =
      (c.to ◁ (forgetF FZ).map (ρ_ v).inv) ≫
        (c.to ◁ (forgetF FZ).map ((ηv ⊗ₘ eId V c) ≫ quotTensorHom adj u₁ c d c)) ≫
        (c.to ◁ (forgetF FZ).map (eHomCast V htv (rfl : QuotCat.of (d.to ⊗ c.to) = _))) ≫
        quotEvalMor adj c (QuotCat.of (d.to ⊗ c.to)) := by
    have hm1 : (forgetF FZ).map (halfBraidingMate (quotTraceAdjunction adj) c v) =
        (forgetF FZ).map (ρ_ v).inv ≫
          (forgetF FZ).map ((ηv ⊗ₘ eId V c) ≫ quotTensorHom adj u₁ c d c) ≫
          (forgetF FZ).map (eHomCast V htv (rfl : QuotCat.of (d.to ⊗ c.to) = _)) :=
      (congrArg (forgetF FZ).map (hmateDef.trans
        (congrArg ((ρ_ v).inv ≫ ·) (Category.assoc _ _ _).symm))).trans hmc
    exact (congrArg (fun k ↦ (c.to ◁ k) ≫ quotEvalMor adj c (QuotCat.of (d.to ⊗ c.to)))
      hm1).trans (by simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc])
  have hcast : (c.to ◁ (forgetF FZ).map (eHomCast V htv
        (rfl : QuotCat.of (d.to ⊗ c.to) = _))) ≫
        quotEvalMor adj c (QuotCat.of (d.to ⊗ c.to)) =
      (eqToHom (congrArg QuotCat.to htv.symm) ▷
          (forgetF FZ).obj (QuotCat.of (u₁.to ⊗ c.to) ⟶[V] QuotCat.of (d.to ⊗ c.to))) ≫
        quotEvalMor adj (QuotCat.of (u₁.to ⊗ c.to)) (QuotCat.of (d.to ⊗ c.to)) :=
    quotEvalMor_eHomCast_dom' adj htv
  have h2 : (c.to ◁ (forgetF FZ).map (ρ_ v).inv) ≫
        (c.to ◁ (forgetF FZ).map ((ηv ⊗ₘ eId V c) ≫ quotTensorHom adj u₁ c d c)) ≫
        (c.to ◁ (forgetF FZ).map (eHomCast V htv (rfl : QuotCat.of (d.to ⊗ c.to) = _))) ≫
        quotEvalMor adj c (QuotCat.of (d.to ⊗ c.to)) =
      (eqToHom (congrArg QuotCat.to htv.symm) ▷ (forgetF FZ).obj v) ≫
        ((𝟙_ T ⊗ c.to) ◁ (forgetF FZ).map (ρ_ v).inv) ≫
        ((u₁.to ⊗ c.to) ◁ (forgetF FZ).map ((ηv ⊗ₘ eId V c) ≫ quotTensorHom adj u₁ c d c)) ≫
        quotEvalMor adj (QuotCat.of (u₁.to ⊗ c.to)) (QuotCat.of (d.to ⊗ c.to)) := by
    rw [hcast, ← whisker_exchange_assoc, ← whisker_exchange_assoc]
  let X := (forgetF FZ).obj v
  let η := Functor.OplaxMonoidal.η (forgetF FZ)
  have h3 : (eqToHom (congrArg QuotCat.to htv.symm) ▷ (forgetF FZ).obj v) ≫
        ((𝟙_ T ⊗ c.to) ◁ (forgetF FZ).map (ρ_ v).inv) ≫
        ((u₁.to ⊗ c.to) ◁ (forgetF FZ).map ((ηv ⊗ₘ eId V c) ≫ quotTensorHom adj u₁ c d c)) ≫
        quotEvalMor adj (QuotCat.of (u₁.to ⊗ c.to)) (QuotCat.of (d.to ⊗ c.to)) =
      ((λ_ c.to).inv ▷ X) ≫ ((𝟙_ T ⊗ c.to) ◁ (forgetF FZ).map (ρ_ v).inv) ≫
        ((𝟙_ T ⊗ c.to) ◁ Functor.OplaxMonoidal.δ (forgetF FZ) v (𝟙_ V)) ≫
        (α_ (𝟙_ T) c.to (X ⊗ (forgetF FZ).obj (𝟙_ V))).hom ≫
        (𝟙_ T ◁ (α_ c.to X ((forgetF FZ).obj (𝟙_ V))).inv) ≫
        (𝟙_ T ◁ ((centerHalfBraiding FZ c.to v).hom ▷ (forgetF FZ).obj (𝟙_ V))) ≫
        (𝟙_ T ◁ (α_ X c.to ((forgetF FZ).obj (𝟙_ V))).hom) ≫
        (α_ (𝟙_ T) X (c.to ⊗ (forgetF FZ).obj (𝟙_ V))).inv ≫
        ((𝟙_ T ⊗ X) ◁ (c.to ◁ η)) ≫
        ((λ_ X).hom ⊗ₘ (ρ_ c.to).hom) := by
    have hu_ev : (u₁.to ◁ (forgetF FZ).map ηv) ≫ quotEvalMor adj u₁ d = (λ_ X).hom :=
      quotEvalMor_quotTraceAdjunction_unit adj v
    have hlu : eqToHom (congrArg QuotCat.to htv.symm) = (λ_ c.to).inv :=
      (IsStrictMonoidal.leftUnitor_inv_eq c.to).symm
    rw [quotTensorHom_mate_tensorHom' adj ηv (eId V c), QuotCat.eId_def,
      quotAdj_homEquiv_symm_quotUnit, hu_ev, hlu]
    have hten : ((λ_ X).hom ⊗ₘ ((c.to ◁ η) ≫ (ρ_ c.to).hom)) =
        ((𝟙_ T ⊗ X) ◁ (c.to ◁ η)) ≫ ((λ_ X).hom ⊗ₘ (ρ_ c.to).hom) := by
      rw [← id_tensorHom (𝟙_ T ⊗ X) (c.to ◁ η), tensorHom_comp_tensorHom, Category.id_comp]
    rw [hten]
  have hmon : ((λ_ c.to).inv ▷ X) ≫ ((𝟙_ T ⊗ c.to) ◁ (forgetF FZ).map (ρ_ v).inv) ≫
        ((𝟙_ T ⊗ c.to) ◁ Functor.OplaxMonoidal.δ (forgetF FZ) v (𝟙_ V)) ≫
        (α_ (𝟙_ T) c.to (X ⊗ (forgetF FZ).obj (𝟙_ V))).hom ≫
        (𝟙_ T ◁ (α_ c.to X ((forgetF FZ).obj (𝟙_ V))).inv) ≫
        (𝟙_ T ◁ ((centerHalfBraiding FZ c.to v).hom ▷ (forgetF FZ).obj (𝟙_ V))) ≫
        (𝟙_ T ◁ (α_ X c.to ((forgetF FZ).obj (𝟙_ V))).hom) ≫
        (α_ (𝟙_ T) X (c.to ⊗ (forgetF FZ).obj (𝟙_ V))).inv ≫
        ((𝟙_ T ⊗ X) ◁ (c.to ◁ η)) ≫
        ((λ_ X).hom ⊗ₘ (ρ_ c.to).hom) =
      (centerHalfBraiding FZ c.to v).hom := by
    slice_lhs 4 9 => rw [quotHalfBraid_whisker_right']
    slice_lhs 2 4 =>
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
        ← Functor.OplaxMonoidal.right_unitality]
    have hpull : (α_ (𝟙_ T) c.to (X ⊗ 𝟙_ T)).hom ≫
          (𝟙_ T ◁ (α_ c.to X (𝟙_ T)).inv) ≫
          (𝟙_ T ◁ ((centerHalfBraiding FZ c.to v).hom ▷ 𝟙_ T)) ≫
          (𝟙_ T ◁ (α_ X c.to (𝟙_ T)).hom) ≫
          (α_ (𝟙_ T) X (c.to ⊗ 𝟙_ T)).inv ≫
          ((λ_ X).hom ⊗ₘ (ρ_ c.to).hom) =
        (α_ (𝟙_ T) c.to (X ⊗ 𝟙_ T)).hom ≫
          (𝟙_ T ◁ (α_ c.to X (𝟙_ T)).inv) ≫
          (𝟙_ T ◁ (ρ_ (c.to ⊗ X)).hom) ≫
          (λ_ (c.to ⊗ X)).hom ≫
          (centerHalfBraiding FZ c.to v).hom := by
      have htail : (𝟙_ T ◁ (α_ X c.to (𝟙_ T)).hom) ≫
            (α_ (𝟙_ T) X (c.to ⊗ 𝟙_ T)).inv ≫
            ((λ_ X).hom ⊗ₘ (ρ_ c.to).hom) =
          (𝟙_ T ◁ (ρ_ (X ⊗ c.to)).hom) ≫ (λ_ (X ⊗ c.to)).hom := by monoidal
      slice_lhs 4 6 => rw [htail]
      slice_lhs 3 4 =>
        rw [← MonoidalCategory.whiskerLeft_comp, rightUnitor_naturality,
          MonoidalCategory.whiskerLeft_comp]
      slice_lhs 4 5 => rw [leftUnitor_naturality]
    rw [Category.assoc, Category.assoc]
    slice_lhs 3 8 => rw [hpull]
    have hpre : ((λ_ c.to).inv ▷ X) ≫ ((𝟙_ T ⊗ c.to) ◁ (ρ_ X).inv) ≫
          (α_ (𝟙_ T) c.to (X ⊗ 𝟙_ T)).hom ≫
          (𝟙_ T ◁ (α_ c.to X (𝟙_ T)).inv) ≫
          (𝟙_ T ◁ (ρ_ (c.to ⊗ X)).hom) ≫
          (λ_ (c.to ⊗ X)).hom = 𝟙 (c.to ⊗ X) := by monoidal
    slice_lhs 1 6 => rw [hpre]
    exact Category.id_comp _
  exact h1.trans (h2.trans (h3.trans hmon))

/-- Theorem 7.3 (`enriched.tex:3476-3638`):
for a rigid strict monoidal category $\mathcal{T}$ and a unital braided oplax monoidal functor
$\mathcal{F}^Z : \mathcal{V} \to Z(\mathcal{T})$ whose underlying functor $\mathcal{F}$ admits a
right adjoint $R$, the pairs $(\mathcal{T} \dslash \mathcal{F}^{\mathcal{V}}, {\mathcal{F}'}^Z)$
and $(\mathcal{T}, \mathcal{F}^Z)$ are equivalent in the sense of Definition 7.1. -/
@[expose] noncomputable def fromFunctorToEnrichedAndBack (adj : forgetF FZ ⊣ R) :
    PairEquivalence (oplaxCenterLift (quotTraceAdjunction adj)) FZ where
  e := quotForgetEquiv adj
  γ := NatIso.ofComponents (fun v ↦ Iso.refl ((forgetF FZ).obj v)) fun {u v} g ↦ by
    change (quotToT adj).map ((quotFromT adj).map ((forgetF FZ).map g)) ≫
        𝟙 ((forgetF FZ).obj v) =
      𝟙 ((forgetF FZ).obj u) ≫ (forgetF FZ).map g
    exact ((Category.comp_id _).trans
      (quotToT_map_homOf_ofTHom adj ((forgetF FZ).map g))).trans (Category.id_comp _).symm
  pair_δ u v := by
    let f : (forgetF FZ).obj (u ⊗ v) ⟶ (forgetF FZ).obj u ⊗ (forgetF FZ).obj v :=
      (quotToT adj).map (Functor.OplaxMonoidal.δ
        (forgetF (oplaxCenterLift (quotTraceAdjunction adj))) u v)
    have hf : f = Functor.OplaxMonoidal.δ (forgetF FZ) u v :=
      (congrArg (quotToT adj).map (forgetF_δ _ u v)).trans (quotToT_map_oplaxCenterLift_δ adj u v)
    change f ≫ (eqToHom (rfl : ((forgetF FZ).obj u ⊗ (forgetF FZ).obj v) = _) :
          (forgetF FZ).obj u ⊗ (forgetF FZ).obj v ⟶ _) ≫
        (𝟙 ((forgetF FZ).obj u) ⊗ₘ 𝟙 ((forgetF FZ).obj v)) =
      𝟙 ((forgetF FZ).obj (u ⊗ v)) ≫ Functor.OplaxMonoidal.δ (forgetF FZ) u v
    rw [eqToHom_refl, id_tensorHom_id, Category.comp_id, Category.comp_id, Category.id_comp, hf]
  pair_η := by
    let f : (forgetF FZ).obj (𝟙_ V) ⟶ 𝟙_ T :=
      (quotToT adj).map (Functor.OplaxMonoidal.η
        (forgetF (oplaxCenterLift (quotTraceAdjunction adj))))
    have hf : f = Functor.OplaxMonoidal.η (forgetF FZ) :=
      (congrArg (quotToT adj).map (forgetF_η _)).trans (quotToT_map_oplaxCenterLift_η adj)
    change f ≫ (eqToHom (rfl : 𝟙_ T = 𝟙_ T) : 𝟙_ T ⟶ 𝟙_ T) =
      𝟙 ((forgetF FZ).obj (𝟙_ V)) ≫ Functor.OplaxMonoidal.η (forgetF FZ)
    rw [eqToHom_refl, Category.comp_id, Category.id_comp, hf]
  compat_halfBraiding X v := by
    have hb : (centerHalfBraiding (oplaxCenterLift (quotTraceAdjunction adj)) X v).hom =
        halfBraidingHom (quotTraceAdjunction adj) (ForgetEnrichment.to V X) v := by
      rw [centerHalfBraiding_hom]
      change ((halfBraiding (quotTraceAdjunction adj) v).β X).inv = _
      rw [halfBraiding_β]
      exact halfBraidingIso_hom (quotTraceAdjunction adj) (ForgetEnrichment.to V X) v
    let f : (ForgetEnrichment.to V X).to ⊗ (forgetF FZ).obj v ⟶
        (forgetF FZ).obj v ⊗ (ForgetEnrichment.to V X).to :=
      (quotToT adj).map (centerHalfBraiding (oplaxCenterLift (quotTraceAdjunction adj)) X v).hom
    have hf : f = (centerHalfBraiding FZ (ForgetEnrichment.to V X).to v).hom :=
      (congrArg (quotToT adj).map hb).trans
        (quotToT_map_halfBraidingHom adj (ForgetEnrichment.to V X) v)
    change f ≫ (eqToHom (rfl : ((forgetF FZ).obj v ⊗ (ForgetEnrichment.to V X).to) = _) :
          (forgetF FZ).obj v ⊗ (ForgetEnrichment.to V X).to ⟶ _) ≫
        (𝟙 ((forgetF FZ).obj v) ▷ (ForgetEnrichment.to V X).to) =
      (eqToHom (rfl : ((ForgetEnrichment.to V X).to ⊗ (forgetF FZ).obj v) = _) :
          (ForgetEnrichment.to V X).to ⊗ (forgetF FZ).obj v ⟶ _) ≫
        ((ForgetEnrichment.to V X).to ◁ 𝟙 ((forgetF FZ).obj v)) ≫
        (centerHalfBraiding FZ (ForgetEnrichment.to V X).to v).hom
    rw [eqToHom_refl, eqToHom_refl, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
      Category.comp_id, Category.id_comp, Category.comp_id, Category.id_comp, hf]

@[simp]
theorem fromFunctorToEnrichedAndBack_e (adj : forgetF FZ ⊣ R) :
    (fromFunctorToEnrichedAndBack adj).e = quotForgetEquiv adj := rfl

@[simp]
theorem fromFunctorToEnrichedAndBack_γ_hom_app (adj : forgetF FZ ⊣ R) (v : V) :
    (fromFunctorToEnrichedAndBack adj).γ.hom.app v = 𝟙 ((forgetF FZ).obj v) := rfl

end FromFunctorToEnrichedAndBack

end Papers.arxiv_1701_00567
