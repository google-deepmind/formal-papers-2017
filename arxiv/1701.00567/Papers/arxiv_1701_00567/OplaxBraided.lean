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

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import PaperLib.CategoryTheory.Monoidal.HopfMonad.Basic
public import TauCeti.CategoryTheory.Monoidal.Braided.Adjunction

/-!
# Braided Oplax Monoidal Functors

Reuses the canonical `CategoryTheory.Functor.OplaxBraided` class
(`PaperLib.CategoryTheory.Monoidal.HopfMonad.Basic`) for braided oplax monoidal functors
between braided monoidal categories (Sections 1, 5, 6, and 7 of Morrison and Penneys,
`arXiv:1701.00567v1`), and establishes additional transport helpers along monoidal natural
isomorphisms, copies of oplax data, and monoidal adjunctions (`Adjunction.IsMonoidal`).

## Main declarations

- `Papers.arxiv_1701_00567.OplaxBraided.ofLeftAdjoint` and
  `Papers.arxiv_1701_00567.OplaxBraided.rightAdjointLaxBraided`: doctrinal adjunction
  correspondence between `Functor.OplaxBraided F` on a left adjoint and `Functor.LaxBraided G` on
  its right adjoint in a monoidal adjunction `F ⊣ G`.
- `Papers.arxiv_1701_00567.OplaxBraided.ofNatIso`: transport of `Functor.OplaxBraided` across
  a monoidal natural isomorphism between oplax monoidal functors.
- `Papers.arxiv_1701_00567.OplaxBraided.copy`: copy of `Functor.OplaxBraided` onto equal `η'`
  and `δ'`.

## Source correspondence

- `enriched.tex`, Section 1 (`lines 111–115`), Section 5
  (Proposition 5.4, `lines 2639–2688`), Section 6 (`lines 2690–2700`), and Section 7
  (`lines 3425–3495`) (`arXiv:1701.00567v1`).

## Formalization notes

Following `enriched.tex:111-113`, `Functor.OplaxBraided` is a mixin
over `Functor.OplaxMonoidal` without assuming `[IsIso (Functor.OplaxMonoidal.η F)]`; unitality
`[IsIso (Functor.OplaxMonoidal.η F)]` is tracked explicitly where needed in Sections 6–7 (see
`Papers/arxiv-1701.00567/README.md`).
-/

public section

namespace Papers.arxiv_1701_00567

open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂

namespace OplaxBraided

section Basic

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

/-- In a monoidal adjunction `adj : F ⊣ G`, if the right adjoint `G` is `Functor.LaxBraided`, then
the left adjoint `F` is `Functor.OplaxBraided`. -/
theorem ofLeftAdjoint {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [F.OplaxMonoidal] [G.LaxBraided] [adj.IsMonoidal] : F.OplaxBraided :=
  ⟨fun X Y ↦ adj.map_braiding_hom_comp_δ X Y⟩

/-- Equipped with `adj.leftAdjointOplaxMonoidal`, the left adjoint of a `Functor.LaxBraided`
functor is directly `Functor.OplaxBraided`. -/
theorem leftAdjoint {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [G.LaxBraided] :
    let _ : F.OplaxMonoidal := adj.leftAdjointOplaxMonoidal
    F.OplaxBraided :=
  let _ : F.OplaxMonoidal := adj.leftAdjointOplaxMonoidal
  ofLeftAdjoint adj

/-- Conversely, in a monoidal adjunction `adj : F ⊣ G`, if the left adjoint `F` is
`Functor.OplaxBraided`, then the right adjoint `G` is `Functor.LaxBraided`. -/
@[implicit_reducible]
def rightAdjointLaxBraided {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [F.OplaxMonoidal] [F.OplaxBraided] [G.LaxMonoidal] [adj.IsMonoidal] : G.LaxBraided where
  toLaxMonoidal := inferInstance
  braided := adj.μ_comp_map_braiding_hom (fun X Y ↦ Functor.OplaxBraided.braided (F := F) X Y)

/-- Transport `Functor.OplaxBraided` along a natural isomorphism `i : F ≅ G` whose components
intertwine the oplax tensorators:
`δ F X Y ≫ (i.hom.app X ⊗ₘ i.hom.app Y) = i.hom.app (X ⊗ Y) ≫ δ G X Y`. -/
theorem ofNatIso {F G : C ⥤ D} [F.OplaxMonoidal] [F.OplaxBraided] [G.OplaxMonoidal] (i : F ≅ G)
    (hδ : ∀ X Y : C, δ F X Y ≫ (i.hom.app X ⊗ₘ i.hom.app Y) = i.hom.app (X ⊗ Y) ≫ δ G X Y) :
    G.OplaxBraided :=
  ⟨fun X Y ↦ by
    rw [← cancel_epi (i.hom.app (X ⊗ Y)), ← i.hom.naturality_assoc (β_ X Y).hom, ← hδ,
      Functor.OplaxBraided.braided_assoc, ← braiding_naturality, ← Category.assoc, hδ,
      Category.assoc]⟩

/-- Copy a `Functor.OplaxBraided` instance onto definitionally or propositionally equal `η'` and
`δ'`. -/
theorem copy {F : C ⥤ D} [hF : F.OplaxMonoidal] [hB : F.OplaxBraided]
    (η' : F.obj (𝟙_ C) ⟶ 𝟙_ D) (δ' : ∀ X Y : C, F.obj (X ⊗ Y) ⟶ F.obj X ⊗ F.obj Y)
    (hη : η' = η F := by cat_disch) (hδ : δ' = δ F := by cat_disch) :
    @Functor.OplaxBraided _ _ _ _ _ _ F _ _ (hF.copy η' δ' hη hδ) :=
  @Functor.OplaxBraided.mk _ _ _ _ _ _ F _ _ (hF.copy η' δ' hη hδ) fun X Y ↦ by
    change F.map (β_ X Y).hom ≫ δ' Y X = δ' X Y ≫ (β_ (F.obj X) (F.obj Y)).hom
    subst hδ
    exact hB.braided X Y

end Basic

end OplaxBraided

end Papers.arxiv_1701_00567
