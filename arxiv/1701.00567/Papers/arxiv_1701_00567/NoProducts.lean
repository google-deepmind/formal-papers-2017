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

public import Mathlib.CategoryTheory.Products.Basic
public import TauCeti.CategoryTheory.Enriched.TensorProduct
public import TauCeti.KnotTheory.Burau.Basic
public import Papers.arxiv_1701_00567.BasicNotions
public import Papers.arxiv_1701_00567.ProdCospanBraid

import Papers.arxiv_1701_00567.EquationsInBraids
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

/-!
# Products of $\mathcal{V}$-Monoidal Categories and Non-Symmetry Obstructions

Formalizes Section 2.5 (Products of $\mathcal{V}$-monoidal categories, `enriched.tex:1074-1352`) of
Morrison and Penneys (`arXiv:1701.00567v1`) under standard Lean axioms:

1. For braided monoidal categories $\mathcal{V}, \mathcal{W}$, the product $\mathcal{C} \times
   \mathcal{D}$ of a $\mathcal{V}$-monoidal category $\mathcal{C}$ and a $\mathcal{W}$-monoidal
   category $\mathcal{D}$ is a $(\mathcal{V} \times \mathcal{W})$-monoidal category extending
   `TauCeti.prodEnrichedCategory`.
2. When $\mathcal{V}$ is symmetric, the tensor product functor $\mathcal{V} \times \mathcal{V} \to
   \mathcal{V}$ is braided strong monoidal, transporting $\mathcal{C} \times \mathcal{D}$ to a
   $\mathcal{V}$-monoidal category $\mathcal{C} \times_{\mathcal{V}} \mathcal{D}$.
3. For general braided $\mathcal{V}$, `MonoidalCategory.tensor V` with its canonical laxitor
   `tensorμ` is braided lax monoidal if and only if $\mathcal{V}$ is symmetric; moreover, any
   braided lax monoidal structure whose `(A, 1_V), (1_V, B)`-laxitor is a monomorphism (in
   particular any braided strong monoidal structure) forces $\mathcal{V}$ to be symmetric. On
   `ProdCospan`, this fails.
4. For the pure-braid ansatz (`p, q ∈ pureSubgroup 4`), the associativity condition in
   `BraidGroup 6` for `-\circ_p -` holds for `p = 1` and `p = (sigma 1)⁻¹ ^ 2` (with
   `literalAssoc_sigmaOneInvSq_ne` detected via `TauCeti.KnotTheory.burau 6`), while the
   8-strand braided interchange equation fails in `BraidGroup 8` for all `p, q ∈ pureSubgroup 4`
   (and in particular all four pairs `p, q ∈ {1, (sigma 1)⁻¹ ^ 2}`), detected by the
   exponent-sum writhe modulo `4` while still matching on `BraidGroup.permHom 8`.

## Main declarations

- `Papers.arxiv_1701_00567.instBraidedCategoryProd`,
  `Papers.arxiv_1701_00567.instSymmetricCategoryProd`,
  `Papers.arxiv_1701_00567.instVMonoidalProd`: product `(V × W)`-monoidal category `C × D`.
- `Papers.arxiv_1701_00567.instTensorBraided`,
  `Papers.arxiv_1701_00567.symProdVMonoidal`: transported `V`-monoidal structure on `C × D`
  when `[SymmetricCategory V]`.
- `Papers.arxiv_1701_00567.symmetric_of_tensor_laxBraided_mono`,
  `Papers.arxiv_1701_00567.symmetric_of_tensor_braided`,
  `Papers.arxiv_1701_00567.tensor_laxBraided_with_tensorμ_iff`,
  `Papers.arxiv_1701_00567.prodCospan_not_symmetric`,
  `Papers.arxiv_1701_00567.prodCospan_tensor_not_braided`,
  `Papers.arxiv_1701_00567.prodCospan_tensor_not_laxBraided_tensorμ`: symmetry obstructions.
- `Papers.arxiv_1701_00567.sigmaOneInvSq`,
  `Papers.arxiv_1701_00567.one_mem_pureSubgroup4`,
  `Papers.arxiv_1701_00567.sigmaOneInvSq_mem_pureSubgroup4`: pure-braid candidates in
  `BraidGroup.pureSubgroup 4`.
- `Papers.arxiv_1701_00567.pureCable`, `Papers.arxiv_1701_00567.cable12`,
  `Papers.arxiv_1701_00567.cable34`, `Papers.arxiv_1701_00567.cable13`,
  `Papers.arxiv_1701_00567.cable24`, `Papers.arxiv_1701_00567.cableAll`: cabling
  homomorphisms.
- `Papers.arxiv_1701_00567.cable13_sigmaOneInvSq`,
  `Papers.arxiv_1701_00567.cable24_sigmaOneInvSq`,
  `Papers.arxiv_1701_00567.cable12_sigmaOneInvSq`,
  `Papers.arxiv_1701_00567.cable34_sigmaOneInvSq`: evaluations at `sigmaOneInvSq`.
- `Papers.arxiv_1701_00567.compAssocLHS`, `Papers.arxiv_1701_00567.compAssocRHS`,
  `Papers.arxiv_1701_00567.compAssoc_one`, `Papers.arxiv_1701_00567.compAssoc_sigmaOneInvSq`,
  `Papers.arxiv_1701_00567.literalAssocLHS`, `Papers.arxiv_1701_00567.literalAssocRHS`,
  `Papers.arxiv_1701_00567.literalAssoc_sigmaOneInvSq_ne`: 6-strand associativity equations.
- `Papers.arxiv_1701_00567.interchangeLHS`, `Papers.arxiv_1701_00567.interchangeRHS`,
  `Papers.arxiv_1701_00567.permHom_interchangeLHS_eq_RHS`,
  `Papers.arxiv_1701_00567.interchange_ne_of_mem_pureSubgroup`,
  `Papers.arxiv_1701_00567.interchange_ne_four_cases`: 8-strand braided interchange obstruction.

## Source correspondence

- `enriched.tex`, Section 2.5 (`lines 1074–1352`,
  `arXiv:1701.00567v1`).

## Formalization notes

- `enriched.tex:1205-1222` states that associativity of $-\circ_p -$ reduces to doubling the
  first two strands (respectively last two strands) of the pure braid $p$ alone, omitting the
  preceding middle crossing $\sigma_2$ in `enriched.tex:1151-1154` (which shifts the doubled
  strands of the outer $p$ to slots $\{1, 3\}$ and $\{2, 4\}$). The literal equation without
  $\sigma_2$ fails for $p = \sigma_2^{-2}$ (`literalAssoc_sigmaOneInvSq_ne`), while the true
  associativity equation for $-\circ_p -$ holds for both $p = \mathrm{id}$ and $p = \sigma_2^{-2}$
  (`compAssoc_one`, `compAssoc_sigmaOneInvSq`).
-/

public section

namespace Papers.arxiv_1701_00567

open CategoryTheory MonoidalCategory BraidedCategory

universe w w' v v' u₁ u₂

/-! ### 1. Product `(V × W)`-Monoidal Category `C × D` -/

section ProductVMonoidal

section ProdBraided

variable (V : Type v) [Category.{w} V] [MonoidalCategory V]
variable (W : Type v') [Category.{w'} W] [MonoidalCategory W]

/-- Componentwise braiding on the product monoidal category `V × W`. -/
scoped instance instBraidedCategoryProd [BraidedCategory V] [BraidedCategory W] :
    BraidedCategory (V × W) where
  braiding X Y := (β_ X.1 Y.1).prod (β_ X.2 Y.2)
  braiding_naturality_right X {_ _} f :=
    Prod.ext (braiding_naturality_right X.1 f.1) (braiding_naturality_right X.2 f.2)
  braiding_naturality_left {_ _} f Z :=
    Prod.ext (braiding_naturality_left f.1 Z.1) (braiding_naturality_left f.2 Z.2)
  hexagon_forward X Y Z :=
    Prod.ext (hexagon_forward X.1 Y.1 Z.1) (hexagon_forward X.2 Y.2 Z.2)
  hexagon_reverse X Y Z :=
    Prod.ext (hexagon_reverse X.1 Y.1 Z.1) (hexagon_reverse X.2 Y.2 Z.2)

/-- Componentwise symmetry on the product monoidal category `V × W`. -/
scoped instance instSymmetricCategoryProd [SymmetricCategory V] [SymmetricCategory W] :
    SymmetricCategory (V × W) where
  symmetry X Y := Prod.ext (SymmetricCategory.symmetry X.1 Y.1)
    (SymmetricCategory.symmetry X.2 Y.2)

@[simp]
theorem prod_braiding_hom [BraidedCategory V] [BraidedCategory W] (X Y : V × W) :
    (β_ X Y).hom = ((β_ X.1 Y.1).hom, (β_ X.2 Y.2).hom) := rfl

@[simp]
theorem prod_braiding_inv [BraidedCategory V] [BraidedCategory W] (X Y : V × W) :
    (β_ X Y).inv = ((β_ X.1 Y.1).inv, (β_ X.2 Y.2).inv) := rfl

@[simp]
theorem prod_tensorμ [BraidedCategory V] [BraidedCategory W] (X₁ X₂ Y₁ Y₂ : V × W) :
    tensorμ X₁ X₂ Y₁ Y₂ = (tensorμ X₁.1 X₂.1 Y₁.1 Y₂.1, tensorμ X₁.2 X₂.2 Y₁.2 Y₂.2) := rfl

end ProdBraided

section ProdVMonoidal

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable (W : Type v') [Category.{w'} W] [MonoidalCategory W] [BraidedCategory W]
variable (C : Type u₁) [VMonoidalCategory V C]
variable (D : Type u₂) [VMonoidalCategory W D]

private lemma prod_eqToHom {V : Type v} [Category.{w} V] {W : Type v'} [Category.{w'} W]
    {X Y : V × W} (h : X = Y) :
    eqToHom h = (eqToHom (congrArg Prod.fst h), eqToHom (congrArg Prod.snd h)) := by
  subst h; rfl

/-- The `(V × W)`-monoidal category `C × D` formed componentwise from a `V`-monoidal category `C`
and a `W`-monoidal category `D`, extending `TauCeti.prodEnrichedCategory`. -/
scoped instance instVMonoidalProd : VMonoidalCategory (V × W) (C × D) where
  toEnrichedCategory := TauCeti.prodEnrichedCategory V W C D
  tensorUnit := (vUnit V C, vUnit W D)
  tensorObj a b := (vTensor V a.1 b.1, vTensor W a.2 b.2)
  tensorHom a b c d := (eTensorHom V a.1 b.1 c.1 d.1, eTensorHom W a.2 b.2 c.2 d.2)
  one_tensor a := Prod.ext (vUnit_tensor V a.1) (vUnit_tensor W a.2)
  tensor_one a := Prod.ext (tensor_vUnit V a.1) (tensor_vUnit W a.2)
  tensor_assoc a b c := Prod.ext (vTensor_assoc V a.1 b.1 c.1) (vTensor_assoc W a.2 b.2 c.2)
  left_unitality a b := by
    refine Prod.ext ?_ ?_
    · exact (e_left_unitality V a.1 b.1).trans (by rw [prod_eqToHom]; rfl)
    · exact (e_left_unitality W a.2 b.2).trans (by rw [prod_eqToHom]; rfl)
  right_unitality a b := by
    refine Prod.ext ?_ ?_
    · exact (e_right_unitality V a.1 b.1).trans (by rw [prod_eqToHom]; rfl)
    · exact (e_right_unitality W a.2 b.2).trans (by rw [prod_eqToHom]; rfl)
  tensor_id a b := Prod.ext (e_tensor_id V a.1 b.1) (e_tensor_id W a.2 b.2)
  tensor_assoc_hom a b c d e f := by
    refine Prod.ext ?_ ?_
    · rw [prod_eqToHom]
      exact e_tensor_assoc_hom V a.1 b.1 c.1 d.1 e.1 f.1
    · rw [prod_eqToHom]
      exact e_tensor_assoc_hom W a.2 b.2 c.2 d.2 e.2 f.2
  braided_interchange a b c d e f := Prod.ext
    (e_braided_interchange V a.1 b.1 c.1 d.1 e.1 f.1)
    (e_braided_interchange W a.2 b.2 c.2 d.2 e.2 f.2)

@[simp]
theorem prodVMonoidal_vUnit :
    vUnit (V × W) (C × D) = (vUnit V C, vUnit W D) := rfl

@[simp]
theorem prodVMonoidal_vTensor (a b : C × D) :
    vTensor (V × W) a b = (vTensor V a.1 b.1, vTensor W a.2 b.2) := rfl

@[simp]
theorem prodVMonoidal_eTensorHom (a b c d : C × D) :
    eTensorHom (V × W) a b c d =
      (eTensorHom V a.1 b.1 c.1 d.1, eTensorHom W a.2 b.2 c.2 d.2) := rfl

end ProdVMonoidal

end ProductVMonoidal

/-! ### 2. Symmetric Enrichment Product `C ×_V D` -/

section SymmetricProduct

section TensorBraided

variable (V : Type v) [Category.{w} V] [MonoidalCategory V]

private lemma associator_naturality_whiskerLeft_assoc {X Y Z Z' W : V} (f : Z ⟶ Z')
    (g : ((X ⊗ Y) ⊗ Z') ⟶ W) :
    (α_ X Y Z).hom ≫ X ◁ Y ◁ f ≫ (α_ X Y Z').inv ≫ g = (X ⊗ Y) ◁ f ≫ g := by
  monoidal

private lemma associator_naturality_whiskerRight_assoc {X X' Y Z W : V} (f : X ⟶ X')
    (g : (X' ⊗ (Y ⊗ Z)) ⟶ W) :
    (α_ X Y Z).inv ≫ (f ▷ Y) ▷ Z ≫ (α_ X' Y Z).hom ≫ g = f ▷ (Y ⊗ Z) ≫ g := by
  monoidal

private lemma associator_naturality_whiskerMiddle_assoc {X Y Y' Z W : V} (f : Y ⟶ Y')
    (g : (X ⊗ (Y' ⊗ Z)) ⟶ W) :
    (α_ X Y Z).inv ≫ (X ◁ f) ▷ Z ≫ (α_ X Y' Z).hom ≫ g = X ◁ f ▷ Z ≫ g := by
  monoidal

private lemma braiding_tensor_comp_tensorμ [BraidedCategory V] (A B C D : V) :
    (β_ (A ⊗ B) (C ⊗ D)).hom ≫ tensorμ C D A B =
      (α_ A B (C ⊗ D)).hom ≫ (A ◁ (α_ B C D).inv) ≫ (A ◁ (β_ B C).hom ▷ D) ≫
        (A ◁ (α_ C B D).hom) ≫ (α_ A C (B ⊗ D)).inv ≫ ((A ⊗ C) ◁ (β_ B D).hom) ≫
        ((β_ A C).hom ▷ (D ⊗ B)) ≫ (α_ C A (D ⊗ B)).hom ≫
        (C ◁ ((α_ A D B).inv ≫ (((β_ A D).hom ≫ (β_ D A).hom) ▷ B) ≫ (α_ A D B).hom)) ≫
        (α_ C A (D ⊗ B)).inv := by
  dsimp only [tensorμ]
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_right_hom]
  have hL : (α_ A B (C ⊗ D)).hom ≫
      A ◁ ((α_ B C D).inv ≫ (β_ B C).hom ▷ D ≫ (α_ C B D).hom ≫
        C ◁ (β_ B D).hom ≫ (α_ C D B).inv) ≫
      (α_ A (C ⊗ D) B).inv ≫
      ((α_ A C D).inv ≫ (β_ A C).hom ▷ D ≫ (α_ C A D).hom ≫
        C ◁ (β_ A D).hom ≫ (α_ C D A).inv) ▷ B ≫
      (α_ (C ⊗ D) A B).hom ≫
      (α_ C D (A ⊗ B)).hom ≫ C ◁ (α_ D A B).inv ≫ C ◁ (β_ D A).hom ▷ B ≫
      C ◁ (α_ A D B).hom ≫ (α_ C A (D ⊗ B)).inv =
    (α_ A B (C ⊗ D)).hom ≫ A ◁ (α_ B C D).inv ≫ A ◁ (β_ B C).hom ▷ D ≫
      A ◁ (α_ C B D).hom ≫ (α_ A C (B ⊗ D)).inv ≫
      ((α_ A C (B ⊗ D)).hom ≫ A ◁ C ◁ (β_ B D).hom ≫ (α_ A C (D ⊗ B)).inv) ≫
      ((α_ (A ⊗ C) D B).inv ≫ ((β_ A C).hom ▷ D) ▷ B ≫ (α_ (C ⊗ A) D B).hom) ≫
      (α_ C A (D ⊗ B)).hom ≫ C ◁ (α_ A D B).inv ≫
      ((α_ C (A ⊗ D) B).inv ≫ (C ◁ (β_ A D).hom) ▷ B ≫ (α_ C (D ⊗ A) B).hom) ≫
      C ◁ (β_ D A).hom ▷ B ≫ C ◁ (α_ A D B).hom ≫ (α_ C A (D ⊗ B)).inv := by
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    monoidal
  simp only [Category.assoc] at hL ⊢
  rw [hL, associator_naturality_whiskerLeft_assoc, associator_naturality_whiskerRight_assoc,
    associator_naturality_whiskerMiddle_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]

/-- When `V` is symmetric, the tensor product functor `MonoidalCategory.tensor V : V × V ⥤ V` is
braided strong monoidal. -/
scoped instance instTensorBraided [SymmetricCategory V] :
    (MonoidalCategory.tensor V).Braided where
  toMonoidal := inferInstance
  braided X Y := by
    dsimp [tensor_μ]
    rw [braiding_tensor_comp_tensorμ, SymmetricCategory.symmetry]
    simp only [id_whiskerRight, Category.id_comp, Iso.inv_hom_id, whiskerLeft_id,
      Iso.hom_inv_id, Category.comp_id]
    dsimp only [tensorμ]
    simp only [Category.assoc]
    congr 5
    exact tensorHom_def' (β_ X.1 Y.1).hom (β_ X.2 Y.2).hom

variable {V}

/-- Transporting `C × D` along `MonoidalCategory.tensor V` when `[SymmetricCategory V]` equips
`TransportEnrichment (MonoidalCategory.tensor V) (C × D)` with a `V`-monoidal category structure
(`C ×_V D`). -/
@[expose, instance_reducible]
noncomputable def symProdVMonoidal [SymmetricCategory V]
    (C : Type u₁) [VMonoidalCategory V C] (D : Type u₂) [VMonoidalCategory V D] :
    VMonoidalCategory V (TransportEnrichment (MonoidalCategory.tensor V) (C × D)) :=
  let _ := instBraidedCategoryProd V V
  let _ := instVMonoidalProd V V C D
  let _ := instTensorBraided V
  instVMonoidalTransportEnrichment (MonoidalCategory.tensor V)

@[simp]
theorem symProdVMonoidal_vUnit [SymmetricCategory V]
    (C : Type u₁) [VMonoidalCategory V C] (D : Type u₂) [VMonoidalCategory V D] :
    @vUnit V _ _ _ (TransportEnrichment (MonoidalCategory.tensor V) (C × D))
      (symProdVMonoidal C D) = (vUnit V C, vUnit V D) :=
  rfl

@[simp]
theorem symProdVMonoidal_vTensor [SymmetricCategory V]
    {C : Type u₁} [VMonoidalCategory V C] {D : Type u₂} [VMonoidalCategory V D]
    (a b : TransportEnrichment (MonoidalCategory.tensor V) (C × D)) :
    @vTensor V _ _ _ (TransportEnrichment (MonoidalCategory.tensor V) (C × D))
      (symProdVMonoidal C D) a b = (vTensor V a.1 b.1, vTensor V a.2 b.2) := rfl

theorem symProdVMonoidal_eHom [SymmetricCategory V]
    {C : Type u₁} [VMonoidalCategory V C] {D : Type u₂} [VMonoidalCategory V D]
    (a b : TransportEnrichment (MonoidalCategory.tensor V) (C × D)) :
    (@EnrichedCategory.Hom V _ _ (TransportEnrichment (MonoidalCategory.tensor V) (C × D))
      (symProdVMonoidal C D).toEnrichedCategory a b) = ((a.1 ⟶[V] b.1) ⊗ (a.2 ⟶[V] b.2)) := rfl

theorem symProdVMonoidal_eId [SymmetricCategory V]
    {C : Type u₁} [VMonoidalCategory V C] {D : Type u₂} [VMonoidalCategory V D]
    (a : TransportEnrichment (MonoidalCategory.tensor V) (C × D)) :
    (@eId V _ _ (TransportEnrichment (MonoidalCategory.tensor V) (C × D))
      (symProdVMonoidal C D).toEnrichedCategory a) =
      (λ_ (𝟙_ V)).inv ≫ (eId V a.1 ⊗ₘ eId V a.2) := rfl

theorem symProdVMonoidal_eComp [SymmetricCategory V]
    {C : Type u₁} [VMonoidalCategory V C] {D : Type u₂} [VMonoidalCategory V D]
    (a b c : TransportEnrichment (MonoidalCategory.tensor V) (C × D)) :
    (@eComp V _ _ (TransportEnrichment (MonoidalCategory.tensor V) (C × D))
      (symProdVMonoidal C D).toEnrichedCategory a b c) =
      tensorμ (a.1 ⟶[V] b.1) (a.2 ⟶[V] b.2) (b.1 ⟶[V] c.1) (b.2 ⟶[V] c.2) ≫
        (eComp V a.1 b.1 c.1 ⊗ₘ eComp V a.2 b.2 c.2) := rfl

theorem symProdVMonoidal_eTensorHom [SymmetricCategory V]
    {C : Type u₁} [VMonoidalCategory V C] {D : Type u₂} [VMonoidalCategory V D]
    (a b c d : TransportEnrichment (MonoidalCategory.tensor V) (C × D)) :
    (@eTensorHom V _ _ _ (TransportEnrichment (MonoidalCategory.tensor V) (C × D))
      (symProdVMonoidal C D) a b c d) =
      tensorμ (a.1 ⟶[V] c.1) (a.2 ⟶[V] c.2) (b.1 ⟶[V] d.1) (b.2 ⟶[V] d.2) ≫
        (eTensorHom V a.1 b.1 c.1 d.1 ⊗ₘ eTensorHom V a.2 b.2 c.2 d.2) := rfl

end TensorBraided

end SymmetricProduct

/-! ### 3. Obstruction to Braided Lax Monoidality of `tensor V` -/

section NonSymmetricObstruction

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]

private lemma braiding_unit_left_right_inv (A B : V) :
    ((ρ_ A).inv ⊗ₘ (λ_ B).inv) ≫ (β_ (A ⊗ 𝟙_ V) (𝟙_ V ⊗ B)).hom ≫
        (β_ (𝟙_ V ⊗ B) (A ⊗ 𝟙_ V)).hom ≫ ((ρ_ A).hom ⊗ₘ (λ_ B).hom) =
      (β_ A B).hom ≫ (β_ B A).hom := by
  rw [braiding_naturality_assoc]
  slice_lhs 2 3 => rw [braiding_naturality]
  simp only [Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id, tensorHom_id,
    id_whiskerRight, Category.comp_id]

private lemma prod_braiding_unit_left_right (A B : V) :
    ((β_ A (𝟙_ V)).hom ⊗ₘ (β_ (𝟙_ V) B).hom) ≫ ((β_ (𝟙_ V) A).hom ⊗ₘ (β_ B (𝟙_ V)).hom) =
      𝟙 ((A ⊗ 𝟙_ V) ⊗ (𝟙_ V ⊗ B)) := by
  have h1 : (β_ A (𝟙_ V)).hom ≫ (β_ (𝟙_ V) A).hom = 𝟙 (A ⊗ 𝟙_ V) := by
    simp [braiding_tensorUnit_right, braiding_tensorUnit_left]
  have h2 : (β_ (𝟙_ V) B).hom ≫ (β_ B (𝟙_ V)).hom = 𝟙 (𝟙_ V ⊗ B) := by
    simp [braiding_tensorUnit_right, braiding_tensorUnit_left]
  rw [tensorHom_comp_tensorHom, h1, h2, tensorHom_id, id_whiskerRight]

/-- Any `LaxBraided` structure on `MonoidalCategory.tensor V` whose `(A, 𝟙_ V), (𝟙_ V, B)`-laxitor
is a monomorphism forces `V` to be symmetric (`(β_ A B).hom ≫ (β_ B A).hom = 𝟙 (A ⊗ B)`). -/
theorem symmetric_of_tensor_laxBraided_mono
    (hB : (MonoidalCategory.tensor V).LaxBraided)
    (hMono : ∀ A B : V,
      Mono (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (MonoidalCategory.tensor V)
        hB.toLaxMonoidal (A, 𝟙_ V) (𝟙_ V, B)))
    (A B : V) : (β_ A B).hom ≫ (β_ B A).hom = 𝟙 (A ⊗ B) := by
  let _ := instBraidedCategoryProd V V
  let _ := hB
  have h1 := Functor.LaxBraided.braided (F := MonoidalCategory.tensor V) (A, 𝟙_ V) (𝟙_ V, B)
  have h2 := Functor.LaxBraided.braided (F := MonoidalCategory.tensor V) (𝟙_ V, B) (A, 𝟙_ V)
  dsimp only [tensor_obj, tensor_map, prod_braiding_hom] at h1 h2
  have h3 : ((β_ (A ⊗ 𝟙_ V) (𝟙_ V ⊗ B)).hom ≫ (β_ (𝟙_ V ⊗ B) (A ⊗ 𝟙_ V)).hom) ≫
        Functor.LaxMonoidal.μ (MonoidalCategory.tensor V) (A, 𝟙_ V) (𝟙_ V, B) =
      Functor.LaxMonoidal.μ (MonoidalCategory.tensor V) (A, 𝟙_ V) (𝟙_ V, B) := by
    calc ((β_ (A ⊗ 𝟙_ V) (𝟙_ V ⊗ B)).hom ≫ (β_ (𝟙_ V ⊗ B) (A ⊗ 𝟙_ V)).hom) ≫
          Functor.LaxMonoidal.μ (MonoidalCategory.tensor V) (A, 𝟙_ V) (𝟙_ V, B)
        = (β_ (A ⊗ 𝟙_ V) (𝟙_ V ⊗ B)).hom ≫
            (Functor.LaxMonoidal.μ (MonoidalCategory.tensor V) (𝟙_ V, B) (A, 𝟙_ V) ≫
              ((β_ (𝟙_ V) A).hom ⊗ₘ (β_ B (𝟙_ V)).hom)) := by
            rw [Category.assoc, ← h2]
      _ = Functor.LaxMonoidal.μ (MonoidalCategory.tensor V) (A, 𝟙_ V) (𝟙_ V, B) ≫
            (((β_ A (𝟙_ V)).hom ⊗ₘ (β_ (𝟙_ V) B).hom) ≫
              ((β_ (𝟙_ V) A).hom ⊗ₘ (β_ B (𝟙_ V)).hom)) := by
            rw [← Category.assoc, ← h1, Category.assoc]
      _ = Functor.LaxMonoidal.μ (MonoidalCategory.tensor V) (A, 𝟙_ V) (𝟙_ V, B) := by
            rw [prod_braiding_unit_left_right]
            exact Category.comp_id _
  have _ : Mono (Functor.LaxMonoidal.μ (MonoidalCategory.tensor V) (A, 𝟙_ V) (𝟙_ V, B)) :=
    hMono A B
  have hcancel : (β_ (A ⊗ 𝟙_ V) (𝟙_ V ⊗ B)).hom ≫ (β_ (𝟙_ V ⊗ B) (A ⊗ 𝟙_ V)).hom =
      𝟙 ((A ⊗ 𝟙_ V) ⊗ (𝟙_ V ⊗ B)) := by
    rw [← cancel_mono (Functor.LaxMonoidal.μ (MonoidalCategory.tensor V) (A, 𝟙_ V) (𝟙_ V, B)),
      Category.id_comp]
    exact h3
  rw [← braiding_unit_left_right_inv]
  slice_lhs 2 3 => rw [hcancel]
  rw [Category.id_comp, tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id,
    tensorHom_id, id_whiskerRight]

/-- Any strong braided monoidal structure (`Functor.Braided`, with arbitrary monoidal structure
data) on `MonoidalCategory.tensor V` forces `V` to be symmetric. -/
theorem symmetric_of_tensor_braided
    (hB : (MonoidalCategory.tensor V).Braided) (A B : V) :
    (β_ A B).hom ≫ (β_ B A).hom = 𝟙 (A ⊗ B) := by
  let _ := hB
  let _ := hB.toMonoidal
  exact symmetric_of_tensor_laxBraided_mono V hB.toLaxBraided (fun _ _ ↦ inferInstance) A B

/-- Equipped with Mathlib's canonical `tensorMonoidal` laxitor `tensorμ`,
`MonoidalCategory.tensor V` is braided lax monoidal if and only if `V` is symmetric. -/
theorem tensor_laxBraided_with_tensorμ_iff :
    (∃ h : (MonoidalCategory.tensor V).LaxBraided,
      h.toLaxMonoidal = (MonoidalCategory.tensorMonoidal).toLaxMonoidal) ↔
      ∀ X Y : V, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  constructor
  · rintro ⟨h, hEq⟩ A B
    exact symmetric_of_tensor_laxBraided_mono V h (fun A B ↦ by
      rw [hEq]
      dsimp [tensor_μ]
      exact ⟨fun f g hfg ↦ by
        have h' := congrArg (· ≫ tensorδ A (𝟙_ V) (𝟙_ V) B) hfg
        simpa only [Category.assoc, tensorμ_tensorδ, Category.comp_id] using h'⟩) A B
  · intro hsym
    let _ : SymmetricCategory V := { symmetry := hsym }
    exact ⟨(instTensorBraided V).toLaxBraided, rfl⟩

/-- `ProdCospan.{v, w}` is not symmetric: `(β_ (of 1) (of 1)).hom ^ 2 ≠ 𝟙 _`. -/
theorem prodCospan_not_symmetric :
    ¬ ∀ X Y : ProdCospan.{v, w}, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  intro hsym
  have h11 : braidEnd.{v, w} (TauCeti.BraidGroup.sigma (n := 2) 0 ^ 2) =
      𝟙 (ProdCospan.of.{v, w} 2) := by
    have h0 := hsym (ProdCospan.of 1) (ProdCospan.of 1)
    rw [braiding_one_one_hom] at h0
    change braidEnd.{v, w} (TauCeti.BraidGroup.sigma (n := 2) 0) ≫
        braidEnd.{v, w} (TauCeti.BraidGroup.sigma (n := 2) 0) = 𝟙 (ProdCospan.of.{v, w} 2) at h0
    rw [← braidEnd_mul, ← sq] at h0
    exact h0
  rw [← braidEnd_one 2] at h11
  have hsq : TauCeti.BraidGroup.sigma (n := 2) 0 ^ 2 = 1 := braidEnd_injective 2 h11
  rw [TauCeti.BraidGroup.sigma_pow_eq_one_iff] at hsq
  norm_num at hsq

/-- `MonoidalCategory.tensor ProdCospan.{v, w}` admits no strong braided monoidal structure at all
(regardless of laxitor), nor any `LaxBraided` structure extending `tensorMonoidal`. -/
theorem prodCospan_tensor_not_braided :
    IsEmpty ((MonoidalCategory.tensor ProdCospan.{v, w}).Braided) :=
  ⟨fun hB ↦ prodCospan_not_symmetric fun X Y ↦ symmetric_of_tensor_braided _ hB X Y⟩

theorem prodCospan_tensor_not_laxBraided_tensorμ :
    ¬ ∃ h : (MonoidalCategory.tensor ProdCospan.{v, w}).LaxBraided,
      h.toLaxMonoidal = (MonoidalCategory.tensorMonoidal).toLaxMonoidal := by
  rw [tensor_laxBraided_with_tensorμ_iff]
  exact prodCospan_not_symmetric

end NonSymmetricObstruction

/-! ### 4. Pure-Braid Ansatz, 6-Strand Associativity, and 8-Strand Interchange Obstruction -/

section PureBraidAnsatz

open TauCeti (BraidGroup)
open TauCeti.KnotTheory

/-- The nontrivial pure braid candidate $\sigma_2^{-2} \in B_4$ (0-indexed `(sigma 1)⁻¹ ^ 2`). -/
def sigmaOneInvSq : BraidGroup 4 :=
  (BraidGroup.sigma (n := 4) 1)⁻¹ ^ 2

theorem one_mem_pureSubgroup4 : (1 : BraidGroup 4) ∈ BraidGroup.pureSubgroup 4 :=
  (BraidGroup.pureSubgroup 4).one_mem

theorem sigmaOneInvSq_mem_pureSubgroup4 : sigmaOneInvSq ∈ BraidGroup.pureSubgroup 4 := by
  simpa [sigmaOneInvSq, inv_pow] using
    (BraidGroup.pureSubgroup 4).inv_mem (BraidGroup.sigma_sq_mem_pureSubgroup (n := 4) 1)

private abbrev s6 (i : Fin 5) : BraidGroup 6 := BraidGroup.sigma (n := 6) i
private abbrev s8 (i : Fin 7) : BraidGroup 8 := BraidGroup.sigma (n := 8) i

private lemma s6_comm_1_3 : s6 1 * s6 3 = s6 3 * s6 1 :=
  BraidGroup.sigma_mul_sigma_comm (n := 6) (Or.inl (by decide))

private lemma s6_comm_1_3_inv : (s6 1)⁻¹ * (s6 3)⁻¹ = (s6 3)⁻¹ * (s6 1)⁻¹ := by
  calc (s6 1)⁻¹ * (s6 3)⁻¹
      = (s6 3 * s6 1)⁻¹ := (mul_inv_rev (s6 3) (s6 1)).symm
    _ = (s6 1 * s6 3)⁻¹ := by rw [s6_comm_1_3]
    _ = (s6 3)⁻¹ * (s6 1)⁻¹ := mul_inv_rev (s6 1) (s6 3)

private def cableWidth : Bool → ℕ
  | false => 1
  | true => 2

private def s6Nat (k : ℕ) : BraidGroup 6 :=
  if h : k < 5 then s6 ⟨k, h⟩ else 1

private lemma s6Nat_eq {k : ℕ} (hk : k < 5) : s6Nat k = s6 ⟨k, hk⟩ := by
  rw [s6Nat]
  split_ifs
  rfl

private lemma s6c {a b : ℕ} (hab : a + 2 ≤ b := by omega) (hb : b < 5 := by omega) :
    s6Nat a * s6Nat b = s6Nat b * s6Nat a := by
  rw [s6Nat_eq (by omega), s6Nat_eq hb]
  exact BraidGroup.sigma_mul_sigma_comm (Or.inl hab)

private lemma s6b {a : ℕ} (ha : a + 1 < 5 := by omega) :
    s6Nat a * s6Nat (a + 1) * s6Nat a = s6Nat (a + 1) * s6Nat a * s6Nat (a + 1) := by
  rw [s6Nat_eq (by omega), s6Nat_eq ha]
  exact BraidGroup.sigma_braid (Or.inl rfl)

private def blockCross (a b : Bool) (off : ℕ) : BraidGroup 6 :=
  match a, b with
  | false, false => s6Nat off
  | true, false => s6Nat (off + 1) * s6Nat off
  | false, true => s6Nat off * s6Nat (off + 1)
  | true, true => s6Nat (off + 1) * s6Nat off * s6Nat (off + 2) * s6Nat (off + 1)

private lemma s6Nat_comm_blockCross_right (k : ℕ) (c d : Bool) {off₂ : ℕ}
    (hk : k + 2 ≤ off₂) (hbound : off₂ + cableWidth c + cableWidth d ≤ 6) :
    Commute (s6Nat k) (blockCross c d off₂) := by
  have h : ∀ {j : ℕ}, k + 2 ≤ j → j < 5 → Commute (s6Nat k) (s6Nat j) :=
    fun hij hj ↦ s6c hij hj
  cases c <;> cases d <;> dsimp only [blockCross, cableWidth] at hbound ⊢
  · exact h (by omega) (by omega)
  · exact (h (by omega) (by omega)).mul_right (h (by omega) (by omega))
  · exact (h (by omega) (by omega)).mul_right (h (by omega) (by omega))
  · exact (((h (by omega) (by omega)).mul_right (h (by omega) (by omega))).mul_right
      (h (by omega) (by omega))).mul_right (h (by omega) (by omega))

private lemma blockCross_comm (a b c d : Bool) {off₁ off₂ : ℕ}
    (hle : off₁ + cableWidth a + cableWidth b ≤ off₂)
    (hbound : off₂ + cableWidth c + cableWidth d ≤ 6) :
    blockCross a b off₁ * blockCross c d off₂ =
      blockCross c d off₂ * blockCross a b off₁ := by
  have hc := fun k (hk : k + 2 ≤ off₂) ↦ s6Nat_comm_blockCross_right k c d hk hbound
  cases a <;> cases b <;> dsimp only [blockCross, cableWidth] at hle ⊢
  · exact (hc off₁ (by omega)).eq
  · exact ((hc off₁ (by omega)).mul_left (hc (off₁ + 1) (by omega))).eq
  · exact ((hc (off₁ + 1) (by omega)).mul_left (hc off₁ (by omega))).eq
  · exact ((((hc (off₁ + 1) (by omega)).mul_left (hc off₁ (by omega))).mul_left
      (hc (off₁ + 2) (by omega))).mul_left (hc (off₁ + 1) (by omega))).eq

private lemma group_braid_222 {G : Type*} [Group G] (a b c d e : G)
    (cab : a * b * a = b * a * b) (cbc : b * c * b = c * b * c)
    (ccd : c * d * c = d * c * d) (cde : d * e * d = e * d * e)
    (ka_c : a * c = c * a) (ka_d : a * d = d * a) (ka_e : a * e = e * a)
    (kb_d : b * d = d * b) (kb_e : b * e = e * b) (kc_e : c * e = e * c) :
    (b * a * c * b) * (d * c * e * d) * (b * a * c * b) =
      (d * c * e * d) * (b * a * c * b) * (d * c * e * d) := by
  let M : G := d * c * b * a * c * b * e * d * e * c * d * b
  have hbacba : b * a * c * b * a = c * b * a * c * b := by
    calc b * a * c * b * a = b * (a * c) * b * a := by simp only [mul_assoc]
      _ = b * c * (a * b * a) := by rw [ka_c]; simp only [mul_assoc]
      _ = (b * c * b) * a * b := by rw [cab]; simp only [mul_assoc]
      _ = c * b * (c * a) * b := by rw [cbc]; simp only [mul_assoc]
      _ = c * b * a * c * b := by rw [← ka_c]; simp only [mul_assoc]
  have hedb : e * d * b = b * e * d := by
    calc e * d * b = e * (d * b) := mul_assoc _ _ _
      _ = (e * b) * d := by rw [← kb_d, mul_assoc]
      _ = b * e * d := by rw [← kb_e]
  have hLHS : (b * a * c * b) * (d * c * e * d) * (b * a * c * b) = M := by
    calc (b * a * c * b) * (d * c * e * d) * (b * a * c * b)
        = b * a * c * (b * d) * c * (e * d * b) * a * c * b := by simp only [mul_assoc]
      _ = b * a * c * d * (b * c * b) * e * (d * a) * c * b := by
          rw [kb_d, hedb]; simp only [mul_assoc]
      _ = b * a * (c * d * c) * b * (c * e) * (a * d) * c * b := by
          rw [cbc, ← ka_d]; simp only [mul_assoc]
      _ = b * (a * d) * c * (d * b) * e * (c * a) * d * c * b := by
          rw [ccd, kc_e]; simp only [mul_assoc]
      _ = (b * d) * a * c * b * d * (e * a) * (c * d * c) * b := by
          rw [ka_d, ← kb_d, ← ka_c]; simp only [mul_assoc]
      _ = d * b * a * c * b * (d * a) * e * d * c * d * b := by
          rw [kb_d, ← ka_e, ccd]; simp only [mul_assoc]
      _ = d * (b * a * c * b * a) * (d * e * d) * c * d * b := by
          rw [← ka_d]; simp only [mul_assoc]
      _ = M := by rw [hbacba, cde]; simp only [M, mul_assoc]
  have hRHS : (d * c * e * d) * (b * a * c * b) * (d * c * e * d) = M := by
    have hecb : c * b * e * d = e * c * d * b := by
      calc c * b * e * d = c * (b * e) * d := by simp only [mul_assoc]
        _ = (c * e) * (b * d) := by rw [kb_e]; simp only [mul_assoc]
        _ = e * c * d * b := by rw [kc_e, kb_d]; simp only [mul_assoc]
    have hfront : (e * d * b) * a = b * a * e * d := by
      calc (e * d * b) * a = b * e * (d * a) := by rw [hedb]; simp only [mul_assoc]
        _ = b * (e * a) * d := by rw [← ka_d]; simp only [mul_assoc]
        _ = b * a * e * d := by rw [← ka_e]; simp only [mul_assoc]
    calc (d * c * e * d) * (b * a * c * b) * (d * c * e * d)
        = d * c * ((e * d * b) * a) * c * (b * d) * c * e * d := by simp only [mul_assoc]
      _ = d * c * b * a * (e * (d * c * d)) * b * c * e * d := by
          rw [hfront, kb_d]; simp only [mul_assoc]
      _ = d * c * b * a * (e * c) * d * (c * b * c) * e * d := by
          rw [← ccd]; simp only [mul_assoc]
      _ = d * c * b * a * c * (e * d * b) * c * b * e * d := by
          rw [← kc_e, ← cbc]; simp only [mul_assoc]
      _ = d * c * b * a * c * b * e * d * (c * b * e * d) := by
          rw [hedb]; simp only [mul_assoc]
      _ = M := by rw [hecb]; simp only [M, mul_assoc]
  exact hLHS.trans hRHS.symm

private lemma group_braid_112 {G : Type*} [Group G] (x y z : G)
    (b01 : x * y * x = y * x * y) (b12 : y * z * y = z * y * z) (c02 : x * z = z * x) :
    x * (y * z) * (x * y) = (y * z) * (x * y) * z := by
  calc x * (y * z) * (x * y)
      = x * y * (z * x) * y := by simp only [mul_assoc]
    _ = (x * y * x) * z * y := by rw [c02.symm]; simp only [mul_assoc]
    _ = y * x * (y * z * y) := by rw [b01]; simp only [mul_assoc]
    _ = y * (x * z) * y * z := by rw [b12]; simp only [mul_assoc]
    _ = (y * z) * (x * y) * z := by rw [c02]; simp only [mul_assoc]

private lemma group_braid_221 {G : Type*} [Group G] (x y z w : G)
    (b01 : x * y * x = y * x * y) (b12 : y * z * y = z * y * z)
    (b23 : z * w * z = w * z * w) (c02 : x * z = z * x)
    (c03 : x * w = w * x) (c13 : y * w = w * y) :
    (y * x * z * y) * (w * z) * (y * x) =
      (w * z) * (y * x) * (z * y * w * z) := by
  have h21021 : y * x * z * y * x = z * y * x * z * y := by
    calc y * x * z * y * x = y * (x * z) * y * x := by simp only [mul_assoc]
      _ = y * z * (x * y * x) := by rw [c02]; simp only [mul_assoc]
      _ = (y * z * y) * x * y := by rw [b01]; simp only [mul_assoc]
      _ = z * y * (z * x) * y := by rw [b12]; simp only [mul_assoc]
      _ = z * y * x * z * y := by rw [c02.symm]; simp only [mul_assoc]
  calc (y * x * z * y) * (w * z) * (y * x)
      = y * x * z * (y * w) * z * y * x := by simp only [mul_assoc]
    _ = y * x * z * w * (y * z * y) * x := by rw [c13]; simp only [mul_assoc]
    _ = y * x * (z * w * z) * y * (z * x) := by rw [b12]; simp only [mul_assoc]
    _ = y * (x * w) * z * w * y * (x * z) := by rw [b23, c02.symm]; simp only [mul_assoc]
    _ = (y * w) * x * z * w * y * x * z := by rw [c03]; simp only [mul_assoc]
    _ = w * (y * x * z) * (w * y) * x * z := by rw [c13]; simp only [mul_assoc]
    _ = w * (y * x * z * y) * (w * x) * z := by rw [c13.symm]; simp only [mul_assoc]
    _ = w * (y * x * z * y * x) * w * z := by rw [c03.symm]; simp only [mul_assoc]
    _ = (w * z) * (y * x) * (z * y * w * z) := by rw [h21021]; simp only [mul_assoc]

private lemma group_braid_212 {G : Type*} [Group G] (a b c d : G)
    (bab : a * b * a = b * a * b) (cbc : b * c * b = c * b * c)
    (ccd : c * d * c = d * c * d) (kac : a * c = c * a)
    (kad : a * d = d * a) (kbd : b * d = d * b) :
    (b * a) * (c * b * d * c) * (a * b) =
      (c * d) * (b * a * c * b) * (d * c) := by
  have hbacba : b * a * c * b * a = c * b * a * c * b := by
    calc b * a * c * b * a = b * (a * c) * b * a := by simp only [mul_assoc]
      _ = b * c * (a * b * a) := by rw [kac]; simp only [mul_assoc]
      _ = (b * c * b) * a * b := by rw [bab]; simp only [mul_assoc]
      _ = c * b * (c * a) * b := by rw [cbc]; simp only [mul_assoc]
      _ = c * b * a * c * b := by rw [kac.symm]; simp only [mul_assoc]
  calc (b * a) * (c * b * d * c) * (a * b)
      = b * a * c * b * d * (c * a) * b := by simp only [mul_assoc]
    _ = b * a * c * b * (d * a) * c * b := by rw [kac.symm]; simp only [mul_assoc]
    _ = (b * a * c * b * a) * d * c * b := by rw [kad.symm]; simp only [mul_assoc]
    _ = c * b * a * c * (b * d) * c * b := by rw [hbacba]; simp only [mul_assoc]
    _ = c * b * a * c * d * (b * c * b) := by rw [kbd]; simp only [mul_assoc]
    _ = c * b * a * (c * d * c) * b * c := by rw [cbc]; simp only [mul_assoc]
    _ = c * b * (a * d) * c * (d * b) * c := by rw [ccd]; simp only [mul_assoc]
    _ = c * (b * d) * a * c * b * d * c := by rw [kad, kbd.symm]; simp only [mul_assoc]
    _ = (c * d) * (b * a * c * b) * (d * c) := by rw [kbd]; simp only [mul_assoc]

private lemma blockCross_braid (a b c : Bool) {m : ℕ}
    (hbound : m + cableWidth a + cableWidth b + cableWidth c ≤ 6) :
    blockCross a b m * blockCross a c (m + cableWidth b) * blockCross b c m =
      blockCross b c (m + cableWidth a) * blockCross a c m *
        blockCross a b (m + cableWidth c) := by
  cases a <;> cases b <;> cases c <;> dsimp only [blockCross, cableWidth] at hbound ⊢
  · exact s6b
  · exact group_braid_112 (s6Nat m) (s6Nat (m + 1)) (s6Nat (m + 2)) s6b s6b s6c
  · have c02 := s6c (a := m) (b := m + 2)
    calc (s6Nat m * s6Nat (m + 1)) * s6Nat (m + 2) * (s6Nat (m + 1) * s6Nat m)
        = s6Nat m * (s6Nat (m + 1) * s6Nat (m + 2) * s6Nat (m + 1)) * s6Nat m := by
          simp only [mul_assoc]
      _ = (s6Nat m * s6Nat (m + 2)) * s6Nat (m + 1) * (s6Nat (m + 2) * s6Nat m) := by
          rw [s6b]; simp only [mul_assoc]
      _ = s6Nat (m + 2) * (s6Nat m * s6Nat (m + 1) * s6Nat m) * s6Nat (m + 2) := by
          rw [c02]; nth_rw 2 [c02.symm]; simp only [mul_assoc]
      _ = (s6Nat (m + 2) * s6Nat (m + 1)) * s6Nat m * (s6Nat (m + 1) * s6Nat (m + 2)) := by
          rw [s6b]; simp only [mul_assoc]
  · let x := MulOpposite.op (s6Nat m)
    let y := MulOpposite.op (s6Nat (m + 1))
    let z := MulOpposite.op (s6Nat (m + 2))
    let w := MulOpposite.op (s6Nat (m + 3))
    have hb01 : s6Nat m * s6Nat (m + 1) * s6Nat m = s6Nat (m + 1) * s6Nat m * s6Nat (m + 1) := s6b
    have hb12 : s6Nat (m + 1) * s6Nat (m + 2) * s6Nat (m + 1) =
        s6Nat (m + 2) * s6Nat (m + 1) * s6Nat (m + 2) := s6b
    have hb23 : s6Nat (m + 2) * s6Nat (m + 3) * s6Nat (m + 2) =
        s6Nat (m + 3) * s6Nat (m + 2) * s6Nat (m + 3) := s6b
    have hc02 : s6Nat m * s6Nat (m + 2) = s6Nat (m + 2) * s6Nat m := s6c
    have hc03 : s6Nat m * s6Nat (m + 3) = s6Nat (m + 3) * s6Nat m := s6c
    have hc13 : s6Nat (m + 1) * s6Nat (m + 3) = s6Nat (m + 3) * s6Nat (m + 1) := s6c
    have h := group_braid_221 x y z w
      (by simp only [x, y, ← MulOpposite.op_mul, ← mul_assoc]; rw [hb01])
      (by simp only [y, z, ← MulOpposite.op_mul, ← mul_assoc]; rw [hb12])
      (by simp only [z, w, ← MulOpposite.op_mul, ← mul_assoc]; rw [hb23])
      (by simp only [x, z, ← MulOpposite.op_mul]; rw [hc02])
      (by simp only [x, w, ← MulOpposite.op_mul]; rw [hc03])
      (by simp only [y, w, ← MulOpposite.op_mul]; rw [hc13])
    have hop := congrArg MulOpposite.unop h
    simp only [x, y, z, w, ← MulOpposite.op_mul, MulOpposite.unop_op, mul_assoc] at hop
    have hgoal : s6Nat m * s6Nat (m + 1) * (s6Nat (m + 2) * s6Nat (m + 3)) *
          (s6Nat (m + 1) * s6Nat m * s6Nat (m + 2) * s6Nat (m + 1)) =
        s6Nat (m + 2) * s6Nat (m + 1) * s6Nat (m + 3) * s6Nat (m + 2) *
          (s6Nat m * s6Nat (m + 1)) * (s6Nat (m + 2) * s6Nat (m + 3)) := by
      simp only [mul_assoc]
      rw [← mul_assoc (s6Nat m) (s6Nat (m + 2)), hc02, mul_assoc (s6Nat (m + 2))]
      rw [← mul_assoc (s6Nat (m + 1)) (s6Nat (m + 3)), hc13, mul_assoc (s6Nat (m + 3))]
      exact hop
    exact hgoal
  · let x := MulOpposite.op (s6Nat m)
    let y := MulOpposite.op (s6Nat (m + 1))
    let z := MulOpposite.op (s6Nat (m + 2))
    have hb01 : s6Nat m * s6Nat (m + 1) * s6Nat m = s6Nat (m + 1) * s6Nat m * s6Nat (m + 1) := s6b
    have hb12 : s6Nat (m + 1) * s6Nat (m + 2) * s6Nat (m + 1) =
        s6Nat (m + 2) * s6Nat (m + 1) * s6Nat (m + 2) := s6b
    have hc02 : s6Nat m * s6Nat (m + 2) = s6Nat (m + 2) * s6Nat m := s6c
    have h := group_braid_112 x y z
      (by simp only [x, y, ← MulOpposite.op_mul, ← mul_assoc]; rw [hb01])
      (by simp only [y, z, ← MulOpposite.op_mul, ← mul_assoc]; rw [hb12])
      (by simp only [x, z, ← MulOpposite.op_mul]; rw [hc02])
    have hop := congrArg MulOpposite.unop h
    simp only [x, y, z, ← MulOpposite.op_mul, MulOpposite.unop_op, mul_assoc] at hop
    have hgoal : (s6Nat (m + 1) * s6Nat m) * (s6Nat (m + 2) * s6Nat (m + 1)) * s6Nat m =
        s6Nat (m + 2) * (s6Nat (m + 1) * s6Nat m) * (s6Nat (m + 2) * s6Nat (m + 1)) := by
      simp only [mul_assoc]; exact hop
    exact hgoal
  · have hgoal : (s6Nat (m + 1) * s6Nat m) *
          (s6Nat (m + 2) * s6Nat (m + 1) * s6Nat (m + 3) * s6Nat (m + 2)) *
          (s6Nat m * s6Nat (m + 1)) =
        (s6Nat (m + 2) * s6Nat (m + 3)) *
          (s6Nat (m + 1) * s6Nat m * s6Nat (m + 2) * s6Nat (m + 1)) *
          (s6Nat (m + 3) * s6Nat (m + 2)) :=
      group_braid_212 (s6Nat m) (s6Nat (m + 1)) (s6Nat (m + 2)) (s6Nat (m + 3))
        s6b s6b s6b s6c s6c s6c
    exact hgoal
  · exact group_braid_221 (s6Nat m) (s6Nat (m + 1)) (s6Nat (m + 2)) (s6Nat (m + 3))
      s6b s6b s6b s6c s6c s6c
  · exact group_braid_222 (s6Nat m) (s6Nat (m + 1)) (s6Nat (m + 2)) (s6Nat (m + 3))
      (s6Nat (m + 4)) s6b s6b s6b s6b s6c s6c s6c s6c s6c s6c

private structure CableCocycle6 where
  perm : Equiv.Perm (Fin 4)
  braid : Equiv.Perm (Fin 4) → BraidGroup 6

@[ext]
private lemma CableCocycle6.ext {a b : CableCocycle6} (hp : a.perm = b.perm)
    (hb : a.braid = b.braid) : a = b := by
  cases a; cases b; simp only at hp hb; subst hp hb; rfl

private instance instGroupCableCocycle6 : Group CableCocycle6 where
  one := ⟨1, fun _ ↦ 1⟩
  mul a b := ⟨a.perm * b.perm, fun π ↦ a.braid π * b.braid (π * a.perm)⟩
  inv a := ⟨a.perm⁻¹, fun π ↦ (a.braid (π * a.perm⁻¹))⁻¹⟩
  mul_assoc a b c := CableCocycle6.ext (mul_assoc a.perm b.perm c.perm) (funext fun π ↦ by
    change (a.braid π * b.braid (π * a.perm)) * c.braid ((π * a.perm) * b.perm) =
      a.braid π * (b.braid (π * a.perm) * c.braid (π * (a.perm * b.perm)))
    rw [mul_assoc π a.perm b.perm, mul_assoc])
  one_mul a := CableCocycle6.ext (one_mul a.perm) (funext fun π ↦ by
    change 1 * a.braid (π * 1) = a.braid π; simp)
  mul_one a := CableCocycle6.ext (mul_one a.perm) (funext fun π ↦ by
    change a.braid π * 1 = a.braid π; simp)
  inv_mul_cancel a := CableCocycle6.ext (inv_mul_cancel a.perm) (funext fun π ↦ by
    change (a.braid (π * a.perm⁻¹))⁻¹ * a.braid (π * a.perm⁻¹) = 1; simp)

private def cableOffset (w : Fin 4 → Bool) (π : Equiv.Perm (Fin 4)) : Fin 3 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => cableWidth (w (π 0))
  | ⟨2, _⟩ => cableWidth (w (π 0)) + cableWidth (w (π 1))

private lemma cableWidth_eq_ite (b : Bool) : cableWidth b = if b then 2 else 1 := by
  cases b <;> rfl

private lemma sum_cableWidth_perm (w : Fin 4 → Bool)
    (hw : (∑ i : Fin 4, if w i then 2 else 1) = 6) (π : Equiv.Perm (Fin 4)) :
    cableWidth (w (π 0)) + cableWidth (w (π 1)) +
      cableWidth (w (π 2)) + cableWidth (w (π 3)) = 6 := by
  have h1 : (∑ i : Fin 4, cableWidth (w (π i))) = ∑ i : Fin 4, cableWidth (w i) :=
    Equiv.sum_comp π (fun i ↦ cableWidth (w i))
  have h2 : (∑ i : Fin 4, cableWidth (w i)) = 6 := by
    simpa only [cableWidth_eq_ite] using hw
  rw [Fin.sum_univ_four] at h1
  simpa [add_assoc] using h1.trans h2

private lemma cableWidth_pos (b : Bool) : 1 ≤ cableWidth b := by
  cases b <;> decide

private def cableGen (w : Fin 4 → Bool) (i : Fin 3) : CableCocycle6 where
  perm := BraidGroup.transposition i
  braid π := blockCross (w (π (BraidGroup.strand i))) (w (π (BraidGroup.strandSucc i)))
    (cableOffset w π i)

private lemma trans_eval :
    BraidGroup.transposition (n := 4) 0 0 = 1 ∧
    BraidGroup.transposition (n := 4) 0 1 = 0 ∧
    BraidGroup.transposition (n := 4) 0 2 = 2 ∧
    BraidGroup.transposition (n := 4) 0 3 = 3 ∧
    BraidGroup.transposition (n := 4) 1 0 = 0 ∧
    BraidGroup.transposition (n := 4) 1 1 = 2 ∧
    BraidGroup.transposition (n := 4) 1 2 = 1 ∧
    BraidGroup.transposition (n := 4) 1 3 = 3 ∧
    BraidGroup.transposition (n := 4) 2 0 = 0 ∧
    BraidGroup.transposition (n := 4) 2 1 = 1 ∧
    BraidGroup.transposition (n := 4) 2 2 = 3 ∧
    BraidGroup.transposition (n := 4) 2 3 = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Fin.ext (by simp [BraidGroup.val_transposition_apply])

private lemma strand_eval :
    BraidGroup.strand (n := 4) 0 = 0 ∧ BraidGroup.strandSucc (n := 4) 0 = 1 ∧
    BraidGroup.strand (n := 4) 1 = 1 ∧ BraidGroup.strandSucc (n := 4) 1 = 2 ∧
    BraidGroup.strand (n := 4) 2 = 2 ∧ BraidGroup.strandSucc (n := 4) 2 = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Fin.ext (by simp [BraidGroup.val_strand, BraidGroup.val_strandSucc])

private lemma cableGen_comm_02 (w : Fin 4 → Bool)
    (hw : (∑ i : Fin 4, if w i then 2 else 1) = 6) :
    cableGen w 0 * cableGen w 2 = cableGen w 2 * cableGen w 0 := by
  refine CableCocycle6.ext
    (BraidGroup.transposition_mul_transposition_comm (n := 4) (i := 0) (j := 2) (by decide))
    (funext fun π ↦ ?_)
  have hsum := sum_cableWidth_perm w hw π
  change (cableGen w 0).braid π * (cableGen w 2).braid (π * BraidGroup.transposition 0) =
    (cableGen w 2).braid π * (cableGen w 0).braid (π * BraidGroup.transposition 2)
  simp only [cableGen, cableOffset, Equiv.Perm.mul_apply, strand_eval, trans_eval]
  rw [Nat.add_comm (cableWidth (w (π 1))) (cableWidth (w (π 0)))]
  exact blockCross_comm (w (π 0)) (w (π 1)) (w (π 2)) (w (π 3)) (by omega) (by omega)

private lemma cableGen_comm (w : Fin 4 → Bool)
    (hw : (∑ i : Fin 4, if w i then 2 else 1) = 6) {i j : Fin 3}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    cableGen w i * cableGen w j = cableGen w j * cableGen w i := by
  fin_cases i <;> fin_cases j <;> simp at h
  · exact cableGen_comm_02 w hw
  · exact (cableGen_comm_02 w hw).symm

private lemma cableGen_braid_01 (w : Fin 4 → Bool)
    (hw : (∑ i : Fin 4, if w i then 2 else 1) = 6) :
    cableGen w 0 * cableGen w 1 * cableGen w 0 =
      cableGen w 1 * cableGen w 0 * cableGen w 1 := by
  refine CableCocycle6.ext
    (BraidGroup.transposition_braid (n := 4) (i := 0) (j := 1) (by decide)) (funext fun π ↦ ?_)
  have hsum := sum_cableWidth_perm w hw π
  have hw3 := cableWidth_pos (w (π 3))
  let t0 : Equiv.Perm (Fin 4) := BraidGroup.transposition 0
  let t1 : Equiv.Perm (Fin 4) := BraidGroup.transposition 1
  change (cableGen w 0).braid π * (cableGen w 1).braid (π * t0) *
      (cableGen w 0).braid ((π * t0) * t1) =
    (cableGen w 1).braid π * (cableGen w 0).braid (π * t1) *
      (cableGen w 1).braid ((π * t1) * t0)
  simp only [cableGen, cableOffset, Equiv.Perm.mul_apply, strand_eval, t0, t1, trans_eval]
  simpa using blockCross_braid (w (π 0)) (w (π 1)) (w (π 2)) (m := 0) (by omega)

private lemma cableGen_braid_12 (w : Fin 4 → Bool)
    (hw : (∑ i : Fin 4, if w i then 2 else 1) = 6) :
    cableGen w 1 * cableGen w 2 * cableGen w 1 =
      cableGen w 2 * cableGen w 1 * cableGen w 2 := by
  refine CableCocycle6.ext
    (BraidGroup.transposition_braid (n := 4) (i := 1) (j := 2) (by decide)) (funext fun π ↦ ?_)
  have hsum := sum_cableWidth_perm w hw π
  let t1 : Equiv.Perm (Fin 4) := BraidGroup.transposition 1
  let t2 : Equiv.Perm (Fin 4) := BraidGroup.transposition 2
  change (cableGen w 1).braid π * (cableGen w 2).braid (π * t1) *
      (cableGen w 1).braid ((π * t1) * t2) =
    (cableGen w 2).braid π * (cableGen w 1).braid (π * t2) *
      (cableGen w 2).braid ((π * t2) * t1)
  simp only [cableGen, cableOffset, Equiv.Perm.mul_apply, strand_eval, t1, t2, trans_eval]
  exact blockCross_braid (w (π 1)) (w (π 2)) (w (π 3))
    (m := cableWidth (w (π 0))) (by omega)

private lemma cableGen_braid (w : Fin 4 → Bool)
    (hw : (∑ i : Fin 4, if w i then 2 else 1) = 6) {i j : Fin 3}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    cableGen w i * cableGen w j * cableGen w i =
      cableGen w j * cableGen w i * cableGen w j := by
  fin_cases i <;> fin_cases j <;> simp at h
  · exact cableGen_braid_01 w hw
  · exact (cableGen_braid_01 w hw).symm
  · exact cableGen_braid_12 w hw
  · exact (cableGen_braid_12 w hw).symm

private def cableLift (w : Fin 4 → Bool) (hw : (∑ i : Fin 4, if w i then 2 else 1) = 6) :
    BraidGroup 4 →* CableCocycle6 :=
  BraidGroup.lift (cableGen w) (cableGen_comm w hw) (cableGen_braid w hw)

private lemma cableLift_perm (w : Fin 4 → Bool)
    (hw : (∑ i : Fin 4, if w i then 2 else 1) = 6) (b : BraidGroup 4) :
    (cableLift w hw b).perm = BraidGroup.permHom 4 b := by
  let permProj : CableCocycle6 →* Equiv.Perm (Fin 4) :=
    { toFun := CableCocycle6.perm, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  refine DFunLike.congr_fun (BraidGroup.hom_ext (f := permProj.comp (cableLift w hw))
    (g := BraidGroup.permHom 4) fun i ↦ ?_) b
  simp only [MonoidHom.comp_apply, permProj, cableLift, BraidGroup.lift_sigma,
    BraidGroup.permHom_sigma]
  rfl

/-- 6-strand cabling homomorphism on `BraidGroup.pureSubgroup 4` replacing each strand `i` by
`if w i then 2 else 1` parallel strands (for total width `6`). -/
def pureCable (w : Fin 4 → Bool) (hw : (∑ i : Fin 4, if w i then 2 else 1) = 6) :
    BraidGroup.pureSubgroup 4 →* BraidGroup 6 where
  toFun p := (cableLift w hw (p : BraidGroup 4)).braid 1
  map_one' := by
    change (cableLift w hw 1).braid 1 = 1
    rw [map_one]
    rfl
  map_mul' p q := by
    change (cableLift w hw ((p : BraidGroup 4) * (q : BraidGroup 4))).braid 1 =
      (cableLift w hw (p : BraidGroup 4)).braid 1 * (cableLift w hw (q : BraidGroup 4)).braid 1
    rw [map_mul]
    change (cableLift w hw (p : BraidGroup 4)).braid 1 *
      (cableLift w hw (q : BraidGroup 4)).braid (1 * (cableLift w hw (p : BraidGroup 4)).perm) = _
    rw [cableLift_perm w hw (p : BraidGroup 4), BraidGroup.mem_pureSubgroup.mp p.2, mul_one]

/-- 6-strand cabling homomorphism doubling strands `1, 2` (`w = ![true, true, false, false]`). -/
def cable12 : BraidGroup.pureSubgroup 4 →* BraidGroup 6 :=
  pureCable ![true, true, false, false] (by simp [Fin.sum_univ_four])

/-- 6-strand cabling homomorphism doubling strands `3, 4` (`w = ![false, false, true, true]`). -/
def cable34 : BraidGroup.pureSubgroup 4 →* BraidGroup 6 :=
  pureCable ![false, false, true, true] (by simp [Fin.sum_univ_four])

/-- 6-strand cabling homomorphism doubling strands `1, 3` (`w = ![true, false, true, false]`). -/
def cable13 : BraidGroup.pureSubgroup 4 →* BraidGroup 6 :=
  pureCable ![true, false, true, false] (by simp [Fin.sum_univ_four])

/-- 6-strand cabling homomorphism doubling strands `2, 4` (`w = ![false, true, false, true]`). -/
def cable24 : BraidGroup.pureSubgroup 4 →* BraidGroup 6 :=
  pureCable ![false, true, false, true] (by simp [Fin.sum_univ_four])

private lemma pureCable_sigmaOneInvSq (w : Fin 4 → Bool)
    (hw : (∑ i : Fin 4, if w i then 2 else 1) = 6) :
    pureCable w hw ⟨sigmaOneInvSq, sigmaOneInvSq_mem_pureSubgroup4⟩ =
      (blockCross (w 2) (w 1) (cableWidth (w 0)))⁻¹ *
        (blockCross (w 1) (w 2) (cableWidth (w 0)))⁻¹ := by
  change (cableLift w hw ((BraidGroup.sigma (n := 4) 1)⁻¹ ^ 2)).braid 1 = _
  rw [pow_two, map_mul, map_inv]
  have hgen : cableLift w hw (BraidGroup.sigma (n := 4) 1) = cableGen w 1 :=
    BraidGroup.lift_sigma (n := 4) (cableGen w) (cableGen_comm w hw) (cableGen_braid w hw) 1
  change (cableLift w hw (BraidGroup.sigma 1))⁻¹.braid 1 *
    (cableLift w hw (BraidGroup.sigma 1))⁻¹.braid
      (1 * (cableLift w hw (BraidGroup.sigma 1))⁻¹.perm) = _
  rw [hgen]
  have ht1inv : (cableGen w 1).perm⁻¹ = BraidGroup.transposition (n := 4) 1 :=
    inv_eq_iff_mul_eq_one.mpr (BraidGroup.transposition_mul_self 1)
  change ((cableGen w 1).braid (1 * (cableGen w 1).perm⁻¹))⁻¹ *
    ((cableGen w 1).braid ((1 * (cableGen w 1).perm⁻¹) * (cableGen w 1).perm⁻¹))⁻¹ = _
  rw [ht1inv, one_mul, BraidGroup.transposition_mul_self]
  simp only [cableGen, cableOffset, Equiv.Perm.one_apply, strand_eval, trans_eval]

theorem cable13_sigmaOneInvSq :
    cable13 ⟨sigmaOneInvSq, sigmaOneInvSq_mem_pureSubgroup4⟩ =
      (BraidGroup.sigma 2)⁻¹ * (BraidGroup.sigma 3)⁻¹ *
        (BraidGroup.sigma 3)⁻¹ * (BraidGroup.sigma 2)⁻¹ := by
  rw [cable13, pureCable_sigmaOneInvSq]
  simp [blockCross, cableWidth, s6Nat_eq, mul_inv_rev, mul_assoc]

theorem cable24_sigmaOneInvSq :
    cable24 ⟨sigmaOneInvSq, sigmaOneInvSq_mem_pureSubgroup4⟩ =
      (BraidGroup.sigma 2)⁻¹ * (BraidGroup.sigma 1)⁻¹ *
        (BraidGroup.sigma 1)⁻¹ * (BraidGroup.sigma 2)⁻¹ := by
  rw [cable24, pureCable_sigmaOneInvSq]
  simp [blockCross, cableWidth, s6Nat_eq, mul_inv_rev, mul_assoc]

theorem cable12_sigmaOneInvSq :
    cable12 ⟨sigmaOneInvSq, sigmaOneInvSq_mem_pureSubgroup4⟩ =
      (BraidGroup.sigma 3)⁻¹ * (BraidGroup.sigma 2)⁻¹ *
        (BraidGroup.sigma 2)⁻¹ * (BraidGroup.sigma 3)⁻¹ := by
  rw [cable12, pureCable_sigmaOneInvSq]
  simp [blockCross, cableWidth, s6Nat_eq, mul_inv_rev, mul_assoc]

theorem cable34_sigmaOneInvSq :
    cable34 ⟨sigmaOneInvSq, sigmaOneInvSq_mem_pureSubgroup4⟩ =
      (BraidGroup.sigma 1)⁻¹ * (BraidGroup.sigma 2)⁻¹ *
        (BraidGroup.sigma 2)⁻¹ * (BraidGroup.sigma 1)⁻¹ := by
  rw [cable34, pureCable_sigmaOneInvSq]
  simp [blockCross, cableWidth, s6Nat_eq, mul_inv_rev, mul_assoc]

/-- 6-strand LHS of associativity for $-\circ_p -$: first compose strands `(0..3)` via
`castAdd 2 (σ₂ p)`, then cross `(2,3)` over `4` (`s6 3 * s6 2`) and apply `cable13 p`. -/
def compAssocLHS (p : BraidGroup.pureSubgroup 4) : BraidGroup 6 :=
  (BraidGroup.castAdd 2 (BraidGroup.sigma 1 * (p : BraidGroup 4)) : BraidGroup 6) *
    (s6 3 * s6 2) * cable13 p

/-- 6-strand RHS of associativity for $-\circ_p -$: first compose strands `(2..5)` via
`natAdd 2 (σ₂ p)`, then cross `1` over `(2,3)` (`s6 1 * s6 2`) and apply `cable24 p`. -/
def compAssocRHS (p : BraidGroup.pureSubgroup 4) : BraidGroup 6 :=
  (BraidGroup.natAdd 2 (BraidGroup.sigma 1 * (p : BraidGroup 4)) : BraidGroup 6) *
    (s6 1 * s6 2) * cable24 p

theorem compAssoc_one : compAssocLHS 1 = compAssocRHS 1 := by
  simp only [compAssocLHS, compAssocRHS, Subgroup.coe_one, mul_one, map_one,
    BraidGroup.castAdd_sigma, BraidGroup.natAdd_sigma, ← mul_assoc]
  exact congrArg (· * s6 2) s6_comm_1_3

theorem compAssoc_sigmaOneInvSq :
    compAssocLHS ⟨sigmaOneInvSq, sigmaOneInvSq_mem_pureSubgroup4⟩ =
      compAssocRHS ⟨sigmaOneInvSq, sigmaOneInvSq_mem_pureSubgroup4⟩ := by
  have hp : BraidGroup.sigma (n := 4) 1 * sigmaOneInvSq = (BraidGroup.sigma (n := 4) 1)⁻¹ := by
    simp [sigmaOneInvSq, pow_two]
  have hcast : (BraidGroup.castAdd 2 (BraidGroup.sigma (n := 4) 1)⁻¹ : BraidGroup 6) =
      (s6 1)⁻¹ := by
    rw [map_inv, BraidGroup.castAdd_sigma]; rfl
  have hnat : (BraidGroup.natAdd 2 (BraidGroup.sigma (n := 4) 1)⁻¹ : BraidGroup 6) =
      (s6 3)⁻¹ := by
    rw [map_inv, BraidGroup.natAdd_sigma]; rfl
  have hL : (s6 3 * s6 2) * ((s6 2)⁻¹ * (s6 3)⁻¹ * (s6 3)⁻¹ * (s6 2)⁻¹) =
      (s6 3)⁻¹ * (s6 2)⁻¹ := by
    calc (s6 3 * s6 2) * ((s6 2)⁻¹ * (s6 3)⁻¹ * (s6 3)⁻¹ * (s6 2)⁻¹)
        = s6 3 * (s6 2 * (s6 2)⁻¹) * (s6 3)⁻¹ * (s6 3)⁻¹ * (s6 2)⁻¹ := by group
      _ = (s6 3 * (s6 3)⁻¹) * (s6 3)⁻¹ * (s6 2)⁻¹ := by simp
      _ = (s6 3)⁻¹ * (s6 2)⁻¹ := by simp
  have hR : (s6 1 * s6 2) * ((s6 2)⁻¹ * (s6 1)⁻¹ * (s6 1)⁻¹ * (s6 2)⁻¹) =
      (s6 1)⁻¹ * (s6 2)⁻¹ := by
    calc (s6 1 * s6 2) * ((s6 2)⁻¹ * (s6 1)⁻¹ * (s6 1)⁻¹ * (s6 2)⁻¹)
        = s6 1 * (s6 2 * (s6 2)⁻¹) * (s6 1)⁻¹ * (s6 1)⁻¹ * (s6 2)⁻¹ := by group
      _ = (s6 1 * (s6 1)⁻¹) * (s6 1)⁻¹ * (s6 2)⁻¹ := by simp
      _ = (s6 1)⁻¹ * (s6 2)⁻¹ := by simp
  dsimp only [compAssocLHS, compAssocRHS]
  change (BraidGroup.castAdd 2 (BraidGroup.sigma 1 * sigmaOneInvSq) : BraidGroup 6) *
      (s6 3 * s6 2) * cable13 ⟨sigmaOneInvSq, sigmaOneInvSq_mem_pureSubgroup4⟩ =
    (BraidGroup.natAdd 2 (BraidGroup.sigma 1 * sigmaOneInvSq) : BraidGroup 6) *
      (s6 1 * s6 2) * cable24 ⟨sigmaOneInvSq, sigmaOneInvSq_mem_pureSubgroup4⟩
  rw [hp, hcast, hnat, cable13_sigmaOneInvSq, cable24_sigmaOneInvSq]
  change (s6 1)⁻¹ * (s6 3 * s6 2) * ((s6 2)⁻¹ * (s6 3)⁻¹ * (s6 3)⁻¹ * (s6 2)⁻¹) =
    (s6 3)⁻¹ * (s6 1 * s6 2) * ((s6 2)⁻¹ * (s6 1)⁻¹ * (s6 1)⁻¹ * (s6 2)⁻¹)
  rw [mul_assoc (s6 1)⁻¹, hL, mul_assoc (s6 3)⁻¹, hR, ← mul_assoc, ← mul_assoc, s6_comm_1_3_inv]

/-- Literal 6-strand LHS written in `enriched.tex:1205-1222` (omitting the middle crossing
$\sigma_2$ of $-\circ_p -$): `castAdd 2 p * cable12 p`. -/
def literalAssocLHS (p : BraidGroup.pureSubgroup 4) : BraidGroup 6 :=
  (BraidGroup.castAdd 2 (p : BraidGroup 4) : BraidGroup 6) * cable12 p

/-- Literal 6-strand RHS written in `enriched.tex:1205-1222`: `natAdd 2 p * cable34 p`. -/
def literalAssocRHS (p : BraidGroup.pureSubgroup 4) : BraidGroup 6 :=
  (BraidGroup.natAdd 2 (p : BraidGroup 4) : BraidGroup 6) * cable34 p

private def qTwo : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)

private lemma burau6_inv_mulVec (i : Fin 5) (v : Fin 6 → ℚ) :
    Matrix.mulVec (burau 6 qTwo (s6 i)⁻¹ : Matrix (Fin 6) (Fin 6) ℚ) v =
      v - ((2⁻¹ : ℚ) * (v (BraidGroup.strand i) - v (BraidGroup.strandSucc i))) •
        burauCol (n := 6) (2 : ℚ) i := by
  have h1 : (burau 6 qTwo (s6 i)⁻¹ : Matrix (Fin 6) (Fin 6) ℚ) =
      1 - ((qTwo⁻¹ : ℚˣ) : ℚ) •
        Matrix.vecMulVec (burauCol (n := 6) (qTwo : ℚ) i) (burauRow (n := 6) ℚ i) := by
    have hdet : IsUnit (burauMatrix (n := 6) (qTwo : ℚ) i).det := by
      rw [det_burauMatrix]
      exact IsUnit.neg qTwo.isUnit
    have hmul_inv : burauMatrix (n := 6) (qTwo : ℚ) i *
        (burauMatrix (n := 6) (qTwo : ℚ) i)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
    have hm : (↑((burauGL (n := 6) qTwo i)⁻¹) : Matrix (Fin 6) (Fin 6) ℚ) *
        burauMatrix (n := 6) (qTwo : ℚ) i = 1 := by
      have h := congrArg (fun g : GL (Fin 6) ℚ ↦ (g : Matrix (Fin 6) (Fin 6) ℚ))
        (inv_mul_cancel (burauGL (n := 6) qTwo i))
      rwa [Units.val_mul, Units.val_one, coe_burauGL (n := 6) qTwo i] at h
    rw [map_inv, burau_sigma]
    calc (↑((burauGL (n := 6) qTwo i)⁻¹) : Matrix (Fin 6) (Fin 6) ℚ)
        = (↑((burauGL (n := 6) qTwo i)⁻¹) : Matrix (Fin 6) (Fin 6) ℚ) *
            (burauMatrix (n := 6) (qTwo : ℚ) i * (burauMatrix (n := 6) (qTwo : ℚ) i)⁻¹) := by
          rw [hmul_inv, Matrix.mul_one]
      _ = (burauMatrix (n := 6) (qTwo : ℚ) i)⁻¹ := by
          rw [← Matrix.mul_assoc, hm, Matrix.one_mul]
      _ = 1 - ((qTwo⁻¹ : ℚˣ) : ℚ) •
            Matrix.vecMulVec (burauCol (n := 6) (qTwo : ℚ) i) (burauRow (n := 6) ℚ i) :=
          inv_burauMatrix (n := 6) qTwo i
  rw [h1]
  ext a
  simp only [qTwo, Units.val_inv_eq_inv_val, Units.val_mk0, Matrix.sub_mulVec,
    Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]
  have hdot : (∑ x : Fin 6, burauRow (n := 6) ℚ i x * v x) =
      burauRow (n := 6) ℚ i ⬝ᵥ v := rfl
  rw [hdot, burauRow_dotProduct (n := 6)]
  ring

private def invStepB6 (i : Fin 5) (v : Fin 6 → ℚ) : Fin 6 → ℚ := fun a ↦
  if (a : ℕ) = (i : ℕ) then v ⟨(i : ℕ) + 1, by omega⟩
  else if (a : ℕ) = (i : ℕ) + 1 then (v ⟨(i : ℕ), by omega⟩ + v a) / 2
  else v a

private lemma burau6_inv_mulVec_eq_invStep (i : Fin 5) (v : Fin 6 → ℚ) :
    Matrix.mulVec (burau 6 qTwo (s6 i)⁻¹ : Matrix (Fin 6) (Fin 6) ℚ) v = invStepB6 i v := by
  ext a
  rw [burau6_inv_mulVec]
  have hsi : BraidGroup.strand (n := 6) i = ⟨(i : ℕ), by omega⟩ :=
    Fin.ext (BraidGroup.val_strand (n := 6) i)
  have hss : BraidGroup.strandSucc (n := 6) i = ⟨(i : ℕ) + 1, by omega⟩ :=
    Fin.ext (BraidGroup.val_strandSucc (n := 6) i)
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, burauCol_apply, invStepB6, hsi, hss]
  by_cases h1 : (a : ℕ) = (i : ℕ)
  · have ha : a = ⟨(i : ℕ), by omega⟩ := Fin.ext h1
    have hne : (⟨(i : ℕ), by omega⟩ : Fin 6) ≠ ⟨(i : ℕ) + 1, by omega⟩ := by
      simp [Fin.ext_iff]
    simp only [ha, ↓reduceIte, hne]
    ring
  · by_cases h2 : (a : ℕ) = (i : ℕ) + 1
    · have ha : a = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext h2
      have hne : (⟨(i : ℕ) + 1, by omega⟩ : Fin 6) ≠ ⟨(i : ℕ), by omega⟩ := by
        simp [Fin.ext_iff]
      have hne' : ¬ ((⟨(i : ℕ) + 1, by omega⟩ : Fin 6) : ℕ) = (i : ℕ) := by
        dsimp only; omega
      simp only [ha, hne, ↓reduceIte, hne']
      ring
    · have hne1 : a ≠ ⟨(i : ℕ), by omega⟩ := fun hc ↦ h1 (congrArg Fin.val hc)
      have hne2 : a ≠ ⟨(i : ℕ) + 1, by omega⟩ := fun hc ↦ h2 (congrArg Fin.val hc)
      simp only [h1, h2, hne1, hne2, ↓reduceIte]
      ring

private lemma burau6_mul_mulVec (b₁ b₂ : BraidGroup 6) (v : Fin 6 → ℚ) :
    Matrix.mulVec (burau 6 qTwo (b₁ * b₂) : Matrix (Fin 6) (Fin 6) ℚ) v =
      Matrix.mulVec (burau 6 qTwo b₁ : Matrix (Fin 6) (Fin 6) ℚ)
        (Matrix.mulVec (burau 6 qTwo b₂ : Matrix (Fin 6) (Fin 6) ℚ) v) := by
  rw [map_mul, Units.val_mul, Matrix.mulVec_mulVec]

/-- The literal equation written in `enriched.tex:1205-1222` fails at $p = \sigma_2^{-2}$,
detected in the $(1, 3)$-entry (0-indexed) of `burau 6 qTwo` (`0 ≠ 1 / 2`). -/
theorem literalAssoc_sigmaOneInvSq_ne :
    literalAssocLHS ⟨sigmaOneInvSq, sigmaOneInvSq_mem_pureSubgroup4⟩ ≠
      literalAssocRHS ⟨sigmaOneInvSq, sigmaOneInvSq_mem_pureSubgroup4⟩ := by
  intro heq
  let p : BraidGroup.pureSubgroup 4 := ⟨sigmaOneInvSq, sigmaOneInvSq_mem_pureSubgroup4⟩
  let e3 : Fin 6 → ℚ := ![0, 0, 0, 1, 0, 0]
  have hbur : (Matrix.mulVec (burau 6 qTwo (literalAssocLHS p) : Matrix (Fin 6) (Fin 6) ℚ) e3) 1 =
      (Matrix.mulVec (burau 6 qTwo (literalAssocRHS p) : Matrix (Fin 6) (Fin 6) ℚ) e3) 1 := by
    rw [heq]
  have hs3 : invStepB6 3 e3 = ![0, 0, 0, 0, 1 / 2, 0] := by
    ext k; fin_cases k <;> simp [invStepB6, e3]
  have hl2 : invStepB6 2 ![0, 0, 0, 0, 1 / 2, 0] = ![0, 0, 0, 0, 1 / 2, 0] := by
    ext k; fin_cases k <;> simp [invStepB6]
  have hl3 : invStepB6 3 ![0, 0, 0, 0, 1 / 2, 0] = ![0, 0, 0, 1 / 2, 1 / 4, 0] := by
    ext k; fin_cases k <;> simp [invStepB6]; norm_num
  have hl4 : invStepB6 1 ![0, 0, 0, 1 / 2, 1 / 4, 0] = ![0, 0, 0, 1 / 2, 1 / 4, 0] := by
    ext k; fin_cases k <;> simp [invStepB6]
  have hs1 : invStepB6 1 e3 = ![0, 0, 0, 1, 0, 0] := by
    ext k; fin_cases k <;> simp [invStepB6, e3]
  have hr2 : invStepB6 2 ![0, 0, 0, 1, 0, 0] = ![0, 0, 1, 1 / 2, 0, 0] := by
    ext k; fin_cases k <;> simp [invStepB6]
  have hr3 : invStepB6 2 ![0, 0, 1, 1 / 2, 0, 0] = ![0, 0, 1 / 2, 3 / 4, 0, 0] := by
    ext k; fin_cases k <;> simp [invStepB6]; norm_num
  have hr4 : invStepB6 1 ![0, 0, 1 / 2, 3 / 4, 0, 0] = ![0, 1 / 2, 1 / 4, 3 / 4, 0, 0] := by
    ext k; fin_cases k <;> simp [invStepB6]; norm_num
  have hr5 : invStepB6 3 ![0, 1 / 2, 1 / 4, 3 / 4, 0, 0] = ![0, 1 / 2, 1 / 4, 0, 3 / 8, 0] := by
    ext k; fin_cases k <;> simp [invStepB6]; norm_num
  have hr6 :
      invStepB6 3 ![0, 1 / 2, 1 / 4, 0, 3 / 8, 0] = ![0, 1 / 2, 1 / 4, 3 / 8, 3 / 16, 0] := by
    ext k; fin_cases k <;> simp [invStepB6]; norm_num
  have hcast : (BraidGroup.castAdd 2 (p : BraidGroup 4) : BraidGroup 6) = (s6 1)⁻¹ ^ 2 := by
    change BraidGroup.castAdd 2 ((BraidGroup.sigma (n := 4) 1)⁻¹ ^ 2) = (s6 1)⁻¹ ^ 2
    rw [map_pow, map_inv, BraidGroup.castAdd_sigma]
    rfl
  have hnat : (BraidGroup.natAdd 2 (p : BraidGroup 4) : BraidGroup 6) = (s6 3)⁻¹ ^ 2 := by
    change BraidGroup.natAdd 2 ((BraidGroup.sigma (n := 4) 1)⁻¹ ^ 2) = (s6 3)⁻¹ ^ 2
    rw [map_pow, map_inv, BraidGroup.natAdd_sigma]
    rfl
  have hLw : literalAssocLHS p =
      (s6 1)⁻¹ ^ 2 * ((s6 3)⁻¹ * (s6 2)⁻¹ * (s6 2)⁻¹ * (s6 3)⁻¹) := by
    rw [literalAssocLHS, hcast, cable12_sigmaOneInvSq]
  have hRw : literalAssocRHS p =
      (s6 3)⁻¹ ^ 2 * ((s6 1)⁻¹ * (s6 2)⁻¹ * (s6 2)⁻¹ * (s6 1)⁻¹) := by
    rw [literalAssocRHS, hnat, cable34_sigmaOneInvSq]
  have hL : (Matrix.mulVec (burau 6 qTwo (literalAssocLHS p) : Matrix (Fin 6) (Fin 6) ℚ) e3) 1 =
      0 := by
    rw [hLw]
    simp only [pow_two, mul_assoc, burau6_mul_mulVec, burau6_inv_mulVec_eq_invStep,
      hs3, hl2, hl3, hl4]
    rfl
  have hR : (Matrix.mulVec (burau 6 qTwo (literalAssocRHS p) : Matrix (Fin 6) (Fin 6) ℚ) e3) 1 =
      1 / 2 := by
    rw [hRw]
    simp only [pow_two, mul_assoc, burau6_mul_mulVec, burau6_inv_mulVec_eq_invStep,
      hs1, hr2, hr3, hr4, hr5, hr6]
    rfl
  rw [hL, hR] at hbur
  norm_num at hbur

/-- Generators for the all-strand 2-cabling homomorphism `cableAll : BraidGroup 4 →* BraidGroup 8`,
sending `sigma i` to `s_{2i+1} * s_{2i} * s_{2i+2} * s_{2i+1}`. -/
private def cableAllGen (i : Fin 3) : BraidGroup 8 :=
  match i with
  | ⟨0, _⟩ => s8 1 * s8 0 * s8 2 * s8 1
  | ⟨1, _⟩ => s8 3 * s8 2 * s8 4 * s8 3
  | ⟨2, _⟩ => s8 5 * s8 4 * s8 6 * s8 5

private lemma cableAllGen_comm :
    cableAllGen 0 * cableAllGen 2 = cableAllGen 2 * cableAllGen 0 := by
  dsimp only [cableAllGen]
  have hc : ∀ (i j : Fin 7), (i : ℕ) + 2 ≤ j → Commute (s8 i) (s8 j) :=
    fun i j h ↦ BraidGroup.sigma_mul_sigma_comm (Or.inl h)
  have hL : ∀ k : Fin 7, (k : ℕ) ≤ 2 →
      Commute (s8 k) (s8 5 * s8 4 * s8 6 * s8 5) := fun k hk ↦
    (((hc k 5 (by omega)).mul_right (hc k 4 (by omega))).mul_right
      (hc k 6 (by omega))).mul_right (hc k 5 (by omega))
  exact ((((hL 1 (by omega)).mul_left (hL 0 (by omega))).mul_left
    (hL 2 (by omega))).mul_left (hL 1 (by omega))).eq

private lemma cableAllGen_braid_aux (a b c d e : Fin 7)
    (hab : (a : ℕ) + 1 = b) (hbc : (b : ℕ) + 1 = c)
    (hcd : (c : ℕ) + 1 = d) (hde : (d : ℕ) + 1 = e) :
    (s8 b * s8 a * s8 c * s8 b) * (s8 d * s8 c * s8 e * s8 d) * (s8 b * s8 a * s8 c * s8 b) =
      (s8 d * s8 c * s8 e * s8 d) * (s8 b * s8 a * s8 c * s8 b) * (s8 d * s8 c * s8 e * s8 d) :=
  group_braid_222 (s8 a) (s8 b) (s8 c) (s8 d) (s8 e)
    (BraidGroup.sigma_braid (Or.inl hab)) (BraidGroup.sigma_braid (Or.inl hbc))
    (BraidGroup.sigma_braid (Or.inl hcd)) (BraidGroup.sigma_braid (Or.inl hde))
    (BraidGroup.sigma_mul_sigma_comm (Or.inl (by omega)))
    (BraidGroup.sigma_mul_sigma_comm (Or.inl (by omega)))
    (BraidGroup.sigma_mul_sigma_comm (Or.inl (by omega)))
    (BraidGroup.sigma_mul_sigma_comm (Or.inl (by omega)))
    (BraidGroup.sigma_mul_sigma_comm (Or.inl (by omega)))
    (BraidGroup.sigma_mul_sigma_comm (Or.inl (by omega)))

/-- The all-strand 2-cabling homomorphism `cableAll : BraidGroup 4 →* BraidGroup 8`, replacing
each strand of $B_4$ by a pair of parallel strands (`enriched.tex:1259, 1302`). -/
def cableAll : BraidGroup 4 →* BraidGroup 8 :=
  BraidGroup.lift cableAllGen
    (by
      intro i j h
      fin_cases i <;> fin_cases j <;> dsimp only
      all_goals
        try (exfalso; revert h; decide)
      · exact cableAllGen_comm
      · exact cableAllGen_comm.symm)
    (by
      intro i j h
      fin_cases i <;> fin_cases j <;> dsimp only
      all_goals
        try (exfalso; revert h; decide)
      · exact cableAllGen_braid_aux 0 1 2 3 4 rfl rfl rfl rfl
      · exact (cableAllGen_braid_aux 0 1 2 3 4 rfl rfl rfl rfl).symm
      · exact cableAllGen_braid_aux 2 3 4 5 6 rfl rfl rfl rfl
      · exact (cableAllGen_braid_aux 2 3 4 5 6 rfl rfl rfl rfl).symm)

theorem cableAll_sigma_zero :
    cableAll (BraidGroup.sigma 0) =
      BraidGroup.sigma 1 * BraidGroup.sigma 0 * BraidGroup.sigma 2 * BraidGroup.sigma 1 :=
  BraidGroup.lift_sigma (n := 4) cableAllGen _ _ 0

theorem cableAll_sigma_one :
    cableAll (BraidGroup.sigma 1) =
      BraidGroup.sigma 3 * BraidGroup.sigma 2 * BraidGroup.sigma 4 * BraidGroup.sigma 3 :=
  BraidGroup.lift_sigma (n := 4) cableAllGen _ _ 1

theorem cableAll_sigma_two :
    cableAll (BraidGroup.sigma 2) =
      BraidGroup.sigma 5 * BraidGroup.sigma 4 * BraidGroup.sigma 6 * BraidGroup.sigma 5 :=
  BraidGroup.lift_sigma (n := 4) cableAllGen _ _ 2

private lemma cableAll_sigma (i : Fin 3) : cableAll (BraidGroup.sigma i) = cableAllGen i :=
  BraidGroup.lift_sigma (n := 4) cableAllGen _ _ i

/-- 8-strand LHS of braided interchange (`enriched.tex:1228-1279`). -/
def interchangeLHS (p q : BraidGroup 4) : BraidGroup 8 :=
  (BraidGroup.castAdd 4 (BraidGroup.sigma 1 * p) *
      BraidGroup.natAdd 4 (BraidGroup.sigma 1 * p)) *
    cableAll (BraidGroup.sigma 1 * q)

/-- 8-strand RHS of braided interchange (`enriched.tex:1281-1348`). -/
def interchangeRHS (p q : BraidGroup 4) : BraidGroup 8 :=
  cableAll (BraidGroup.sigma 1) *
    (BraidGroup.castAdd 4 (BraidGroup.sigma 1 * q) *
      BraidGroup.natAdd 4 (BraidGroup.sigma 1 * q)) *
    cableAll (BraidGroup.sigma 1 * p) *
    ((s8 1)⁻¹ * (s8 5)⁻¹)

private def permLeft : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 8) where
  toFun π :=
    { toFun := fun x ↦ if h : (x : ℕ) < 4 then ⟨(π ⟨x, h⟩ : ℕ), by omega⟩ else x
      invFun := fun x ↦ if h : (x : ℕ) < 4 then ⟨(π⁻¹ ⟨x, h⟩ : ℕ), by omega⟩ else x
      left_inv := fun x ↦ by by_cases h : (x : ℕ) < 4 <;> simp [h]
      right_inv := fun x ↦ by by_cases h : (x : ℕ) < 4 <;> simp [h] }
  map_one' := by
    ext x
    change (if h : (x : ℕ) < 4 then (⟨((1 : Equiv.Perm (Fin 4)) ⟨x, h⟩ : ℕ), _⟩ : Fin 8)
      else x).val = (x : ℕ)
    split_ifs <;> simp
  map_mul' := fun π₁ π₂ ↦ by ext x; by_cases h : (x : ℕ) < 4 <;> simp [h]

private def permRight : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 8) where
  toFun π :=
    { toFun := fun x ↦
        if h : 4 ≤ (x : ℕ) then ⟨4 + (π ⟨x - 4, by omega⟩ : ℕ), by omega⟩ else x
      invFun := fun x ↦
        if h : 4 ≤ (x : ℕ) then ⟨4 + (π⁻¹ ⟨x - 4, by omega⟩ : ℕ), by omega⟩ else x
      left_inv := fun x ↦ by
        by_cases h : 4 ≤ (x : ℕ)
        · simp [h, show 4 ≤ 4 + (π ⟨x - 4, by omega⟩ : ℕ) by omega]
        · simp [h]
      right_inv := fun x ↦ by by_cases h : 4 ≤ (x : ℕ) <;> simp [h] }
  map_one' := by ext x; by_cases h : 4 ≤ (x : ℕ) <;> simp [h]
  map_mul' := fun π₁ π₂ ↦ by
    ext x; by_cases h : 4 ≤ (x : ℕ)
    · simp [h, show 4 ≤ 4 + (π₂ ⟨x - 4, by omega⟩ : ℕ) by omega]
    · simp [h]

private def permCableAll : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 8) where
  toFun π :=
    { toFun := fun x ↦
        ⟨2 * (π ⟨(x : ℕ) / 2, by omega⟩ : ℕ) + (x : ℕ) % 2, by omega⟩
      invFun := fun x ↦
        ⟨2 * (π⁻¹ ⟨(x : ℕ) / 2, by omega⟩ : ℕ) + (x : ℕ) % 2, by omega⟩
      left_inv := fun x ↦ by
        have hx : (2 * (π ⟨(x : ℕ) / 2, by omega⟩ : ℕ) + (x : ℕ) % 2) / 2 =
            (π ⟨(x : ℕ) / 2, by omega⟩ : ℕ) := by omega
        have hy : (2 * (π ⟨(x : ℕ) / 2, by omega⟩ : ℕ) + (x : ℕ) % 2) % 2 =
            (x : ℕ) % 2 := by omega
        ext; simp only [Fin.eta, hx, hy]
        change 2 * (π.symm (π ⟨(x : ℕ) / 2, by omega⟩) : ℕ) + (x : ℕ) % 2 = (x : ℕ)
        rw [π.symm_apply_apply]; dsimp only; omega
      right_inv := fun x ↦ by
        have hx : (2 * (π⁻¹ ⟨(x : ℕ) / 2, by omega⟩ : ℕ) + (x : ℕ) % 2) / 2 =
            (π⁻¹ ⟨(x : ℕ) / 2, by omega⟩ : ℕ) := by omega
        have hy : (2 * (π⁻¹ ⟨(x : ℕ) / 2, by omega⟩ : ℕ) + (x : ℕ) % 2) % 2 =
            (x : ℕ) % 2 := by omega
        ext; simp only [Fin.eta, hx, hy]
        change 2 * (π (π.symm ⟨(x : ℕ) / 2, by omega⟩) : ℕ) + (x : ℕ) % 2 = (x : ℕ)
        rw [π.apply_symm_apply]; dsimp only; omega }
  map_one' := by ext x; simp; omega
  map_mul' := fun π₁ π₂ ↦ by
    ext x
    have hx : (2 * (π₂ ⟨(x : ℕ) / 2, by omega⟩ : ℕ) + (x : ℕ) % 2) / 2 =
        (π₂ ⟨(x : ℕ) / 2, by omega⟩ : ℕ) := by omega
    have hy : (2 * (π₂ ⟨(x : ℕ) / 2, by omega⟩ : ℕ) + (x : ℕ) % 2) % 2 =
        (x : ℕ) % 2 := by omega
    simp [hx, hy]

private lemma transposition_inv {n : ℕ} (i : Fin (n - 1)) :
    (BraidGroup.transposition i)⁻¹ = BraidGroup.transposition i :=
  inv_eq_iff_mul_eq_one.mpr (BraidGroup.transposition_mul_self i)

private lemma permHom_castAdd4_eq :
    (BraidGroup.permHom 8).comp (BraidGroup.castAdd 4) =
      permLeft.comp (BraidGroup.permHom 4) := by
  apply BraidGroup.hom_ext
  intro i
  simp only [MonoidHom.comp_apply, BraidGroup.castAdd_sigma, BraidGroup.permHom_sigma]
  ext x
  fin_cases i <;> fin_cases x <;>
    simp [permLeft, BraidGroup.val_transposition_apply]

private lemma permHom_natAdd4_eq :
    (BraidGroup.permHom 8).comp (BraidGroup.natAdd 4) =
      permRight.comp (BraidGroup.permHom 4) := by
  apply BraidGroup.hom_ext
  intro i
  simp only [MonoidHom.comp_apply, BraidGroup.natAdd_sigma, BraidGroup.permHom_sigma]
  ext x
  fin_cases i <;> fin_cases x <;>
    simp [permRight, BraidGroup.val_transposition_apply]

private lemma permHom_cableAll_eq :
    (BraidGroup.permHom 8).comp cableAll = permCableAll.comp (BraidGroup.permHom 4) := by
  apply BraidGroup.hom_ext
  intro i
  simp only [MonoidHom.comp_apply, cableAll_sigma, BraidGroup.permHom_sigma]
  ext x
  fin_cases i <;> fin_cases x <;>
    simp [cableAllGen, permCableAll, BraidGroup.val_transposition_apply]

/-- Both sides of the 8-strand braided interchange equation induce the exact same underlying
permutation `(0 ↦ 0, 1 ↦ 2, 2 ↦ 4, 3 ↦ 6, 4 ↦ 1, 5 ↦ 3, 6 ↦ 5, 7 ↦ 7)` whenever `p, q` are
pure braids. -/
theorem permHom_interchangeLHS_eq_RHS {p q : BraidGroup 4}
    (hp : p ∈ BraidGroup.pureSubgroup 4) (hq : q ∈ BraidGroup.pureSubgroup 4) :
    BraidGroup.permHom 8 (interchangeLHS p q) = BraidGroup.permHom 8 (interchangeRHS p q) := by
  have hmem : ∀ (f : BraidGroup 4 →* BraidGroup 8)
      (g : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 8)),
      (BraidGroup.permHom 8).comp f = g.comp (BraidGroup.permHom 4) →
      ∀ {b}, b ∈ BraidGroup.pureSubgroup 4 → BraidGroup.permHom 8 (f b) = 1 :=
    fun f g hfg {b} hb ↦ by
      rw [← MonoidHom.comp_apply, hfg, MonoidHom.comp_apply, BraidGroup.mem_pureSubgroup.mp hb,
        map_one]
  have hcp := hmem _ _ permHom_castAdd4_eq hp
  have hnp := hmem _ _ permHom_natAdd4_eq hp
  have hkp := hmem _ _ permHom_cableAll_eq hp
  have hcq := hmem _ _ permHom_castAdd4_eq hq
  have hnq := hmem _ _ permHom_natAdd4_eq hq
  have hkq := hmem _ _ permHom_cableAll_eq hq
  simp only [interchangeLHS, interchangeRHS, map_mul, map_inv, hcp, hnp, hkp, hcq, hnq, hkq,
    mul_one, cableAll_sigma_one, BraidGroup.castAdd_sigma, BraidGroup.natAdd_sigma,
    BraidGroup.permHom_sigma, transposition_inv]
  ext x
  fin_cases x <;> simp [BraidGroup.val_transposition_apply]

private def braidWritheHom (n : ℕ) : BraidGroup n →* Multiplicative ℤ :=
  BraidGroup.lift (fun _ ↦ Multiplicative.ofAdd 1)
    (fun _ ↦ mul_comm _ _)
    (fun _ ↦ rfl)

private def braidWrithe {n : ℕ} (b : BraidGroup n) : ℤ :=
  Multiplicative.toAdd (braidWritheHom n b)

private lemma braidWrithe_mul {n : ℕ} (a b : BraidGroup n) :
    braidWrithe (a * b) = braidWrithe a + braidWrithe b := by
  simp [braidWrithe]

private lemma braidWrithe_inv {n : ℕ} (a : BraidGroup n) :
    braidWrithe a⁻¹ = -braidWrithe a := by
  simp [braidWrithe]

private lemma braidWrithe_sigma {n : ℕ} (i : Fin (n - 1)) :
    braidWrithe (BraidGroup.sigma i) = 1 := by
  simp [braidWrithe, braidWritheHom, BraidGroup.lift_sigma]

private lemma braidWrithe_castAdd4 (b : BraidGroup 4) :
    braidWrithe (BraidGroup.castAdd 4 b) = braidWrithe b := by
  have h : (braidWritheHom 8).comp (BraidGroup.castAdd 4) = braidWritheHom 4 := by
    refine @BraidGroup.hom_ext 4 _ _ _ _ fun i ↦ ?_
    simp [braidWritheHom, BraidGroup.castAdd_sigma (n := 3) 4 i, BraidGroup.lift_sigma]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h b)

private lemma braidWrithe_natAdd4 (b : BraidGroup 4) :
    braidWrithe (BraidGroup.natAdd 4 b) = braidWrithe b := by
  have h : (braidWritheHom 8).comp (BraidGroup.natAdd 4) = braidWritheHom 4 := by
    refine @BraidGroup.hom_ext 4 _ _ _ _ fun i ↦ ?_
    simp [braidWritheHom, BraidGroup.natAdd_sigma (n := 4) (m := 3) i, BraidGroup.lift_sigma]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h b)

private lemma braidWrithe_cableAll (b : BraidGroup 4) :
    braidWrithe (cableAll b) = 4 * braidWrithe b := by
  let f : BraidGroup 4 →* Multiplicative ℤ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (4 * braidWrithe x)
      map_one' := by simp [braidWrithe]
      map_mul' := fun x y ↦ by simp [braidWrithe_mul, mul_add, ofAdd_add] }
  have h : (braidWritheHom 8).comp cableAll = f := by
    refine @BraidGroup.hom_ext 4 _ _ _ _ fun i ↦ ?_
    fin_cases i <;>
      simp [f, cableAll_sigma, cableAllGen, braidWritheHom, braidWrithe_sigma, ← ofAdd_add]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h b)

private lemma even_braidWrithe_of_mem_pureSubgroup {n : ℕ} {b : BraidGroup n}
    (hb : b ∈ BraidGroup.pureSubgroup n) : Even (braidWrithe b) := by
  have hp : BraidGroup.permHom n b = 1 := BraidGroup.mem_pureSubgroup.mp hb
  let signHom : BraidGroup n →* ℤˣ := Equiv.Perm.sign.comp (BraidGroup.permHom n)
  let powNegOne : Multiplicative ℤ →* ℤˣ :=
    { toFun := fun x ↦ (-1 : ℤˣ) ^ Multiplicative.toAdd x
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [zpow_add] }
  have hsign : signHom = powNegOne.comp (braidWritheHom n) := by
    apply BraidGroup.hom_ext
    intro i
    simp [signHom, powNegOne, braidWritheHom, BraidGroup.lift_sigma, BraidGroup.permHom_sigma,
      BraidGroup.transposition_eq_swap, Equiv.Perm.sign_swap (BraidGroup.strand_ne_strandSucc i)]
  have h1 : (-1 : ℤˣ) ^ braidWrithe b = 1 := by
    have h0 : signHom b = 1 := by simp [signHom, hp]
    rw [hsign] at h0
    dsimp only [powNegOne, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk] at h0
    exact h0
  rcases Int.even_or_odd (braidWrithe b) with he | ⟨m, hm⟩
  · exact he
  · exfalso
    rw [hm, zpow_add, zpow_mul] at h1
    norm_num at h1

/-- **No pure-braid ansatz satisfies 8-strand braided interchange**: for every `p, q` in
`BraidGroup.pureSubgroup 4`, `interchangeLHS p q ≠ interchangeRHS p q` (detected by the
exponent-sum writhe modulo `4`: `6 + 2w(p) + 4w(q) ≡ 2 (mod 4)` while
`8 + 4w(p) + 2w(q) ≡ 0 (mod 4)`). -/
theorem interchange_ne_of_mem_pureSubgroup {p q : BraidGroup 4}
    (hp : p ∈ BraidGroup.pureSubgroup 4) (hq : q ∈ BraidGroup.pureSubgroup 4) :
    interchangeLHS p q ≠ interchangeRHS p q := by
  intro heq
  have hw := congrArg braidWrithe heq
  simp only [interchangeLHS, interchangeRHS, braidWrithe_mul, braidWrithe_inv,
    braidWrithe_castAdd4, braidWrithe_natAdd4, braidWrithe_cableAll, braidWrithe_sigma] at hw
  obtain ⟨a, ha⟩ := even_braidWrithe_of_mem_pureSubgroup hp
  obtain ⟨b, hb⟩ := even_braidWrithe_of_mem_pureSubgroup hq
  omega

/-- Explicit verification of the four candidate pairs $p, q \in \{1, \sigma_2^{-2}\}$ from
`enriched.tex:1350`. -/
theorem interchange_ne_four_cases :
    interchangeLHS 1 1 ≠ interchangeRHS 1 1 ∧
      interchangeLHS 1 sigmaOneInvSq ≠ interchangeRHS 1 sigmaOneInvSq ∧
      interchangeLHS sigmaOneInvSq 1 ≠ interchangeRHS sigmaOneInvSq 1 ∧
      interchangeLHS sigmaOneInvSq sigmaOneInvSq ≠ interchangeRHS sigmaOneInvSq sigmaOneInvSq :=
  ⟨interchange_ne_of_mem_pureSubgroup one_mem_pureSubgroup4 one_mem_pureSubgroup4,
    interchange_ne_of_mem_pureSubgroup one_mem_pureSubgroup4 sigmaOneInvSq_mem_pureSubgroup4,
    interchange_ne_of_mem_pureSubgroup sigmaOneInvSq_mem_pureSubgroup4 one_mem_pureSubgroup4,
    interchange_ne_of_mem_pureSubgroup sigmaOneInvSq_mem_pureSubgroup4
      sigmaOneInvSq_mem_pureSubgroup4⟩

end PureBraidAnsatz

end Papers.arxiv_1701_00567
