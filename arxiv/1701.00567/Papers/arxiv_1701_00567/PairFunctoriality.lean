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

public import Papers.arxiv_1701_00567.MainEquivalence
public import Papers.arxiv_1701_00567.VMonoidalFunctor

/-!
# Section 7 (Functoriality): Pair Equivalences Induce $\mathcal{V}$-Monoidal Equivalences

Shows that the quotient $\mathcal{V}$-monoidal category construction
$(\mathcal{T}, \mathcal{F}^Z) \mapsto \mathcal{T} \dslash \mathcal{F}^{\mathcal{V}}$ (`QuotCat`)
respects equivalences of pairs `PairEquivalence` (`MainEquivalence.lean`, Definition
Definition 7.1), under standard Lean axioms. Together with `fromFunctorToEnrichedAndBack`
(`MainEquivalence.lean`) and `fromEnrichedToFunctorAndBack` (`MainEquivalenceFromEnriched.lean`),
this ensures that the main equivalence (Theorem 1.1, `enriched.tex:116-127`) descends to a genuine
bijection on equivalence classes.

## Main declarations

- `Papers.arxiv_1701_00567.pairEquivToQuotFunctor`: given a `PairEquivalence FZ' FZ` between
  rigid strict monoidal categories equipped with braided oplax monoidal functors into their
  reversed Drinfeld centers admitting right adjoints, constructs the induced $\mathcal{V}$-monoidal
  functor `VMonoidalFunctor V (QuotCat adj') (QuotCat adj)`.
- `Papers.arxiv_1701_00567.pairEquivToQuotFunctor_obj_iso`: the canonical isomorphism in
  $\mathcal{T}$ identifying `((pairEquivToQuotFunctor adj' adj pe).obj a).to ≅ pe.e.functor.obj
  a.to`.
- `Papers.arxiv_1701_00567.pairEquivToQuotEquiv`: promotes `pairEquivToQuotFunctor` to a
  $\mathcal{V}$-monoidal equivalence `VMonoidalEquivalence V (QuotCat adj') (QuotCat adj)`.

## Source correspondence

- `enriched.tex`, Section 1 (Theorem 1.1, `lines 116–127`) and
  Section 7 (Definition 7.1, `lines 3397–3466`, `arXiv:1701.00567v1`).
-/

public section

namespace Papers.arxiv_1701_00567

open CategoryTheory MonoidalCategory BraidedCategory

universe w w₁ w₂ v u₁ u₂

/-! ### 1. Mate Formulas for `QuotCat` and Strong Monoidal Functors -/

section Helpers

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
variable {T : Type u₁} [Category.{w₁} T] [MonoidalCategory T] [RigidCategory T]
variable {R : T ⥤ V} {FZ : V ⥤ RevCenter T}

private lemma quotComp_mate_tensorHom_local [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R)
    {a b c : QuotCat adj} {u v : V}
    (f : u ⟶ (a ⟶[V] b)) (g : v ⟶ (b ⟶[V] c)) :
    (a.to ◁ (forgetF FZ).map ((f ⊗ₘ g) ≫ quotComp adj a b c)) ≫ quotEvalMor adj a c =
      (a.to ◁ Functor.OplaxMonoidal.δ (forgetF FZ) u v) ≫
        (α_ a.to ((forgetF FZ).obj u) ((forgetF FZ).obj v)).inv ≫
        (((a.to ◁ (forgetF FZ).map f) ≫ quotEvalMor adj a b) ▷ (forgetF FZ).obj v) ≫
        (b.to ◁ (forgetF FZ).map g) ≫ quotEvalMor adj b c := by
  rw [CategoryTheory.Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    quotComp_eval, ← MonoidalCategory.whiskerLeft_comp_assoc]
  have hnat : (forgetF FZ).map (f ⊗ₘ g) ≫
        Functor.OplaxMonoidal.δ (forgetF FZ) ((quotRightHom R a).obj b.to)
          ((quotRightHom R b).obj c.to) =
      Functor.OplaxMonoidal.δ (forgetF FZ) u v ≫
        ((forgetF FZ).map f ⊗ₘ (forgetF FZ).map g) :=
    (Functor.OplaxMonoidal.δ_natural (forgetF FZ) f g).symm
  rw [hnat, MonoidalCategory.whiskerLeft_comp_assoc]
  congr 1
  rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc]
  change _ ≫ _ ≫ (α_ a.to ((forgetF FZ).obj (a ⟶[V] b)) ((forgetF FZ).obj (b ⟶[V] c))).inv ≫
      (quotEvalMor adj a b ▷ (forgetF FZ).obj (b ⟶[V] c)) ≫ _ = _
  rw [associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc]
  congr 1
  slice_lhs 2 3 => rw [whisker_exchange]
  simp only [Category.assoc, comp_whiskerRight]

omit [RigidCategory T] in
private lemma halfBraid_whisker_right_local {A B U V₀ V₁ : T}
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

omit [RigidCategory T] in
private lemma halfBraid_whisker_left_local {A B U₀ U₁ V₀ : T} {f : U₀ ⟶ U₁}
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

private lemma quotTensorHom_mate_tensorHom_local [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R)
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
  slice_lhs 2 7 => rw [← halfBraid_whisker_right_local]
  slice_lhs 1 6 =>
    rw [halfBraid_whisker_left_local _ _ (centerHalfBraiding_natural_V FZ b.to f)]
  simp only [Category.assoc]
  congr 5
  rw [← tensorHom_def_assoc, tensorHom_comp_tensorHom]

private lemma quot_ePostComp_ofTHom_mate [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R)
    {a b c : QuotCat adj} {v : V} (f : v ⟶ (a ⟶[V] b)) (h : b.to ⟶ c.to) :
    (a.to ◁ (forgetF FZ).map (f ≫ ePostComp V a b (ofTHom adj h))) ≫ quotEvalMor adj a c =
      ((a.to ◁ (forgetF FZ).map f) ≫ quotEvalMor adj a b) ≫ h := by
  have hp : ePostComp V a b (ofTHom adj h) = (quotRightHom R a).map h :=
    postCompHom_ofTHom adj a h
  rw [hp, ← quotAdj_homEquiv_symm_eq]
  have h1 := ((quotAdj adj a).homEquiv v c.to).symm_apply_apply
    (((quotAdj adj a).homEquiv v b.to).symm f ≫ h)
  have h2 := (quotAdj adj a).homEquiv_naturality_right
    (((quotAdj adj a).homEquiv v b.to).symm f) h
  rw [Equiv.apply_symm_apply] at h2
  rw [← h2, h1, quotAdj_homEquiv_symm_eq]
  rfl

private lemma quot_ePreComp_ofTHom_mate [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R)
    {a b c : QuotCat adj} {v : V} (h : a.to ⟶ b.to) (f : v ⟶ (b ⟶[V] c)) :
    (a.to ◁ (forgetF FZ).map (f ≫ ePreComp V (ofTHom adj h) c)) ≫ quotEvalMor adj a c =
      (h ▷ (forgetF FZ).obj v) ≫ (b.to ◁ (forgetF FZ).map f) ≫ quotEvalMor adj b c := by
  have heq : f ≫ ePreComp V (ofTHom adj h) c =
      (λ_ v).inv ≫ (ofTHom adj h ⊗ₘ f) ≫ quotComp adj a b c := by
    change f ≫ (λ_ (b ⟶[V] c)).inv ≫ (ofTHom adj h ▷ (b ⟶[V] c)) ≫ eComp V a b c = _
    rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]; rfl
  rw [heq, CategoryTheory.Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    quotComp_mate_tensorHom_local, ofTHom_eval, comp_whiskerRight_assoc,
    comp_whiskerRight_assoc]
  slice_lhs 3 4 => rw [← associator_inv_naturality_middle]
  slice_lhs 1 3 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← Functor.OplaxMonoidal.left_unitality]
  have htri : (a.to ◁ (λ_ ((forgetF FZ).obj v)).inv) ≫
      (α_ a.to (𝟙_ T) ((forgetF FZ).obj v)).inv ≫ ((ρ_ a.to).hom ▷ (forgetF FZ).obj v) =
      𝟙 (a.to ⊗ (forgetF FZ).obj v) := by monoidal
  slice_lhs 1 3 => rw [htri]
  simp only [Category.id_comp, Category.assoc]

private lemma gradedComp_ofTHom [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R)
    {a b c : QuotCat adj} (f : a.to ⟶ b.to) (g : b.to ⟶ c.to) :
    (λ_ (𝟙_ V)).inv ≫ gradedComp V (ofTHom adj f) (ofTHom adj g) = ofTHom adj (f ≫ g) := by
  rw [ofTHom_comp, unitComp_def]; rfl

private lemma gradedTensor_ofTHom_of [BraidedCategory V] [IsStrictMonoidal T]
    [FZ.OplaxMonoidal] [FZ.OplaxBraided]
    (adj : forgetF FZ ⊣ R) {a b c d : QuotCat adj} (f : a.to ⟶ c.to) (g : b.to ⟶ d.to) :
    (λ_ (𝟙_ V)).inv ≫ gradedTensor V (ofTHom adj f) (ofTHom adj g) =
      ofTHom adj (a := QuotCat.of (a.to ⊗ b.to)) (b := QuotCat.of (c.to ⊗ d.to)) (f ⊗ₘ g) :=
  ((ofTHom_tensor adj f g).trans (unitTensor_def V (ofTHom adj f) (ofTHom adj g))).symm

private noncomputable def unitGradedIsoOfIso [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R)
    {a b : QuotCat adj} (e : a.to ≅ b.to) : UnitGradedIso V a b where
  hom := ofTHom adj e.hom
  inv := ofTHom adj e.inv
  hom_inv_id := (gradedComp_ofTHom adj e.hom e.inv).trans (by rw [e.hom_inv_id, ofTHom_id])
  inv_hom_id := (gradedComp_ofTHom adj e.inv e.hom).trans (by rw [e.inv_hom_id, ofTHom_id])

omit [RigidCategory T] in
private lemma strongMonoidal_halfBraid_assoc
    {T' : Type u₂} [Category.{w₂} T'] [MonoidalCategory T']
    (G : T' ⥤ T) [G.Monoidal] {A B U W : T'} (h : B ⊗ U ⟶ U ⊗ B) :
    (Functor.OplaxMonoidal.δ G A B ▷ G.obj (U ⊗ W)) ≫
        ((G.obj A ⊗ G.obj B) ◁ Functor.OplaxMonoidal.δ G U W) ≫
        (α_ (G.obj A) (G.obj B) (G.obj U ⊗ G.obj W)).hom ≫
        (G.obj A ◁ (α_ (G.obj B) (G.obj U) (G.obj W)).inv) ≫
        (G.obj A ◁ ((Functor.LaxMonoidal.μ G B U ≫ G.map h ≫
          Functor.OplaxMonoidal.δ G U B) ▷ G.obj W)) ≫
        (G.obj A ◁ (α_ (G.obj U) (G.obj B) (G.obj W)).hom) ≫
        (α_ (G.obj A) (G.obj U) (G.obj B ⊗ G.obj W)).inv ≫
        (Functor.LaxMonoidal.μ G A U ⊗ₘ Functor.LaxMonoidal.μ G B W) ≫
        Functor.LaxMonoidal.μ G (A ⊗ U) (B ⊗ W) =
      Functor.LaxMonoidal.μ G (A ⊗ B) (U ⊗ W) ≫
        G.map ((α_ A B (U ⊗ W)).hom ≫ (A ◁ (α_ B U W).inv) ≫ (A ◁ (h ▷ W)) ≫
          (A ◁ (α_ U B W).hom) ≫ (α_ A U (B ⊗ W)).inv) := by
  rw [← cancel_epi (Functor.LaxMonoidal.μ G A B ⊗ₘ Functor.LaxMonoidal.μ G U W)]
  have hL : (Functor.LaxMonoidal.μ G A B ⊗ₘ Functor.LaxMonoidal.μ G U W) ≫
        (Functor.OplaxMonoidal.δ G A B ▷ G.obj (U ⊗ W)) ≫
        ((G.obj A ⊗ G.obj B) ◁ Functor.OplaxMonoidal.δ G U W) =
      𝟙 ((G.obj A ⊗ G.obj B) ⊗ G.obj U ⊗ G.obj W) := by
    rw [tensorHom_def'_assoc, ← comp_whiskerRight_assoc, Functor.Monoidal.μ_δ, id_whiskerRight,
      Category.id_comp, ← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.μ_δ,
      MonoidalCategory.whiskerLeft_id]
  rw [reassoc_of% hL]
  have h1 : (Functor.LaxMonoidal.μ G A B ⊗ₘ Functor.LaxMonoidal.μ G U W) ≫
        Functor.LaxMonoidal.μ G (A ⊗ B) (U ⊗ W) ≫ G.map (α_ A B (U ⊗ W)).hom =
      (α_ (G.obj A) (G.obj B) (G.obj U ⊗ G.obj W)).hom ≫
        (G.obj A ◁ ((G.obj B ◁ Functor.LaxMonoidal.μ G U W) ≫
          Functor.LaxMonoidal.μ G B (U ⊗ W))) ≫
        Functor.LaxMonoidal.μ G A (B ⊗ U ⊗ W) := by
    rw [tensorHom_def'_assoc, Functor.LaxMonoidal.associativity,
      associator_naturality_right_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have h2 : ((G.obj B ◁ Functor.LaxMonoidal.μ G U W) ≫
        Functor.LaxMonoidal.μ G B (U ⊗ W)) ≫ G.map (α_ B U W).inv =
      (α_ (G.obj B) (G.obj U) (G.obj W)).inv ≫
        (Functor.LaxMonoidal.μ G B U ▷ G.obj W) ≫ Functor.LaxMonoidal.μ G (B ⊗ U) W := by
    rw [← cancel_epi (α_ (G.obj B) (G.obj U) (G.obj W)).hom, Iso.hom_inv_id_assoc,
      Category.assoc, ← Functor.LaxMonoidal.associativity_assoc, ← G.map_comp,
      Iso.hom_inv_id, G.map_id, Category.comp_id]
  have h2' : (G.obj A ◁ ((G.obj B ◁ Functor.LaxMonoidal.μ G U W) ≫
        Functor.LaxMonoidal.μ G B (U ⊗ W))) ≫ Functor.LaxMonoidal.μ G A (B ⊗ U ⊗ W) ≫
        G.map (A ◁ (α_ B U W).inv) =
      (G.obj A ◁ (α_ (G.obj B) (G.obj U) (G.obj W)).inv) ≫
        (G.obj A ◁ (Functor.LaxMonoidal.μ G B U ▷ G.obj W)) ≫
        (G.obj A ◁ Functor.LaxMonoidal.μ G (B ⊗ U) W) ≫
        Functor.LaxMonoidal.μ G A ((B ⊗ U) ⊗ W) := by
    rw [← Functor.LaxMonoidal.μ_natural_right, ← MonoidalCategory.whiskerLeft_comp_assoc, h2,
      MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc]
  have hmid : (G.obj A ◁ Functor.LaxMonoidal.μ G (B ⊗ U) W) ≫
        Functor.LaxMonoidal.μ G A ((B ⊗ U) ⊗ W) ≫ G.map (A ◁ (h ▷ W)) =
      (G.obj A ◁ (G.map h ▷ G.obj W)) ≫
        (G.obj A ◁ Functor.LaxMonoidal.μ G (U ⊗ B) W) ≫
        Functor.LaxMonoidal.μ G A ((U ⊗ B) ⊗ W) := by
    rw [← Functor.LaxMonoidal.μ_natural_right, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← Functor.LaxMonoidal.μ_natural_left, MonoidalCategory.whiskerLeft_comp_assoc]
  have h3 : Functor.LaxMonoidal.μ G (U ⊗ B) W ≫ G.map (α_ U B W).hom =
      (Functor.OplaxMonoidal.δ G U B ▷ G.obj W) ≫ (α_ (G.obj U) (G.obj B) (G.obj W)).hom ≫
        ((G.obj U ◁ Functor.LaxMonoidal.μ G B W) ≫ Functor.LaxMonoidal.μ G U (B ⊗ W)) := by
    rw [← cancel_epi (Functor.LaxMonoidal.μ G U B ▷ G.obj W), ← comp_whiskerRight_assoc,
      Functor.Monoidal.μ_δ, id_whiskerRight, Category.id_comp,
      Functor.LaxMonoidal.associativity]
  have h3' : (G.obj A ◁ Functor.LaxMonoidal.μ G (U ⊗ B) W) ≫
        Functor.LaxMonoidal.μ G A ((U ⊗ B) ⊗ W) ≫ G.map (A ◁ (α_ U B W).hom) =
      (G.obj A ◁ (Functor.OplaxMonoidal.δ G U B ▷ G.obj W)) ≫
        (G.obj A ◁ (α_ (G.obj U) (G.obj B) (G.obj W)).hom) ≫
        (G.obj A ◁ ((G.obj U ◁ Functor.LaxMonoidal.μ G B W) ≫
          Functor.LaxMonoidal.μ G U (B ⊗ W))) ≫
        Functor.LaxMonoidal.μ G A (U ⊗ B ⊗ W) := by
    rw [← Functor.LaxMonoidal.μ_natural_right, ← MonoidalCategory.whiskerLeft_comp_assoc, h3,
      MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc]
  have h4 : (G.obj A ◁ ((G.obj U ◁ Functor.LaxMonoidal.μ G B W) ≫
        Functor.LaxMonoidal.μ G U (B ⊗ W))) ≫ Functor.LaxMonoidal.μ G A (U ⊗ B ⊗ W) ≫
        G.map (α_ A U (B ⊗ W)).inv =
      (α_ (G.obj A) (G.obj U) (G.obj B ⊗ G.obj W)).inv ≫
        (Functor.LaxMonoidal.μ G A U ⊗ₘ Functor.LaxMonoidal.μ G B W) ≫
        Functor.LaxMonoidal.μ G (A ⊗ U) (B ⊗ W) := by
    rw [← cancel_epi (α_ (G.obj A) (G.obj U) (G.obj B ⊗ G.obj W)).hom, Iso.hom_inv_id_assoc]
    have hm : (α_ (G.obj A) (G.obj U) (G.obj B ⊗ G.obj W)).hom ≫
          (G.obj A ◁ ((G.obj U ◁ Functor.LaxMonoidal.μ G B W) ≫
            Functor.LaxMonoidal.μ G U (B ⊗ W))) =
        ((G.obj A ⊗ G.obj U) ◁ Functor.LaxMonoidal.μ G B W) ≫
          (α_ (G.obj A) (G.obj U) (G.obj (B ⊗ W))).hom ≫
          (G.obj A ◁ Functor.LaxMonoidal.μ G U (B ⊗ W)) := by
      rw [MonoidalCategory.whiskerLeft_comp, ← associator_naturality_right_assoc]
    rw [reassoc_of% hm, ← Functor.LaxMonoidal.associativity_assoc, ← G.map_comp,
      Iso.hom_inv_id, G.map_id, Category.comp_id, ← tensorHom_def'_assoc]
  symm
  simp only [G.map_comp]
  rw [reassoc_of% h1, reassoc_of% h2', reassoc_of% hmid, reassoc_of% h3', h4]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]

end Helpers

/-! ### 2. Induced $\mathcal{V}$-Monoidal Functor `pairEquivToQuotFunctor` -/

section FunctorConstruction

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {T' : Type u₁} [Category.{w₁} T'] [MonoidalCategory T'] [IsStrictMonoidal T']
  [RigidCategory T']
variable {T : Type u₂} [Category.{w₂} T] [MonoidalCategory T] [IsStrictMonoidal T]
  [RigidCategory T]
variable {R' : T' ⥤ V} {FZ' : V ⥤ RevCenter T'} [FZ'.OplaxMonoidal] [FZ'.OplaxBraided]
variable {R : T ⥤ V} {FZ : V ⥤ RevCenter T} [FZ.OplaxMonoidal] [FZ.OplaxBraided]

private noncomputable def pairObj (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) (a : QuotCat adj') : QuotCat adj := by
  classical
  exact if a = vUnit V (QuotCat adj') then vUnit V (QuotCat adj)
    else QuotCat.of (pe.e.functor.obj a.to)

private lemma pairObj_vUnit (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) :
    pairObj adj' adj pe (vUnit V (QuotCat adj')) = vUnit V (QuotCat adj) := by
  classical simp [pairObj]

private noncomputable def pairObjIso (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) (a : QuotCat adj') :
    (pairObj adj' adj pe a).to ≅ pe.e.functor.obj a.to := by
  classical
  exact if ha : a = vUnit V (QuotCat adj') then
    eqToIso (congrArg QuotCat.to
        (by dsimp only [pairObj]; simp only [ha, ↓reduceIte, quot_vUnit_eq])) ≪≫
      Functor.Monoidal.εIso pe.e.functor ≪≫
      pe.e.functor.mapIso (eqToIso
        ((congrArg QuotCat.to (quot_vUnit_eq adj')).symm.trans (congrArg QuotCat.to ha).symm))
  else
    eqToIso (congrArg QuotCat.to (by dsimp only [pairObj]; simp only [ha, ↓reduceIte]))

private lemma pairObjIso_vUnit_hom (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) :
    eqToHom (congrArg QuotCat.to (pairObj_vUnit adj' adj pe).symm) ≫
        (pairObjIso adj' adj pe (vUnit V (QuotCat adj'))).hom =
      Functor.LaxMonoidal.ε pe.e.functor := by
  dsimp only [pairObjIso]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  simp only [Iso.trans_hom, eqToIso.hom, Functor.Monoidal.εIso_hom, Functor.mapIso_hom,
    eqToHom_trans_assoc]
  change eqToHom rfl ≫ Functor.LaxMonoidal.ε pe.e.functor ≫ pe.e.functor.map (eqToHom rfl) = _
  simp only [eqToHom_refl, pe.e.functor.map_id, Category.comp_id, Category.id_comp]

private lemma pairObjIso_vUnit_inv (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) :
    (pairObjIso adj' adj pe (vUnit V (QuotCat adj'))).inv ≫
        eqToHom (congrArg QuotCat.to (pairObj_vUnit adj' adj pe)) =
      Functor.OplaxMonoidal.η pe.e.functor := by
  dsimp only [pairObjIso]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  simp only [Iso.trans_inv, eqToIso.inv, Functor.Monoidal.εIso_inv, Functor.mapIso_inv,
    Category.assoc, eqToHom_trans]
  change pe.e.functor.map (eqToHom rfl) ≫ Functor.OplaxMonoidal.η pe.e.functor ≫ eqToHom rfl = _
  simp only [eqToHom_refl, pe.e.functor.map_id, Category.comp_id, Category.id_comp]

private noncomputable def pairHomMap (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) (a b : QuotCat adj') :
    (a ⟶[V] b) ⟶ (pairObj adj' adj pe a ⟶[V] pairObj adj' adj pe b) :=
  (quotAdj adj (pairObj adj' adj pe a)).homEquiv (a ⟶[V] b) (pairObj adj' adj pe b).to
    (((pairObjIso adj' adj pe a).hom ▷ (forgetF FZ).obj (a ⟶[V] b)) ≫
      (pe.e.functor.obj a.to ◁ pe.γ.inv.app (a ⟶[V] b)) ≫
      Functor.LaxMonoidal.μ pe.e.functor a.to ((forgetF FZ').obj (a ⟶[V] b)) ≫
      pe.e.functor.map (quotEvalMor adj' a b) ≫
      (pairObjIso adj' adj pe b).inv)

private lemma pairHomMap_eval (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) (a b : QuotCat adj') :
    ((pairObj adj' adj pe a).to ◁ (forgetF FZ).map (pairHomMap adj' adj pe a b)) ≫
        quotEvalMor adj (pairObj adj' adj pe a) (pairObj adj' adj pe b) =
      ((pairObjIso adj' adj pe a).hom ▷ (forgetF FZ).obj (a ⟶[V] b)) ≫
        (pe.e.functor.obj a.to ◁ pe.γ.inv.app (a ⟶[V] b)) ≫
        Functor.LaxMonoidal.μ pe.e.functor a.to ((forgetF FZ').obj (a ⟶[V] b)) ≫
        pe.e.functor.map (quotEvalMor adj' a b) ≫
        (pairObjIso adj' adj pe b).inv := by
  rw [← quotAdj_homEquiv_symm_eq, pairHomMap]
  exact ((quotAdj adj (pairObj adj' adj pe a)).homEquiv _ _).symm_apply_apply _

private lemma pairHomMap_eval_comp (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) {a b : QuotCat adj'} {v : V} (f : v ⟶ (a ⟶[V] b)) :
    ((pairObj adj' adj pe a).to ◁ (forgetF FZ).map (f ≫ pairHomMap adj' adj pe a b)) ≫
        quotEvalMor adj (pairObj adj' adj pe a) (pairObj adj' adj pe b) =
      ((pairObjIso adj' adj pe a).hom ▷ (forgetF FZ).obj v) ≫
        (pe.e.functor.obj a.to ◁ pe.γ.inv.app v) ≫
        Functor.LaxMonoidal.μ pe.e.functor a.to ((forgetF FZ').obj v) ≫
        pe.e.functor.map ((a.to ◁ (forgetF FZ').map f) ≫ quotEvalMor adj' a b) ≫
        (pairObjIso adj' adj pe b).inv := by
  rw [CategoryTheory.Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    pairHomMap_eval, whisker_exchange_assoc]
  congr 1
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, pe.γ.inv.naturality f,
    MonoidalCategory.whiskerLeft_comp_assoc]
  congr 1
  rw [Functor.comp_map, Functor.LaxMonoidal.μ_natural_right_assoc, pe.e.functor.map_comp,
    Category.assoc]

private lemma pairHomMap_ofTHom (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) {a b : QuotCat adj'} (f : a.to ⟶ b.to) :
    ofTHom adj' f ≫ pairHomMap adj' adj pe a b =
      ofTHom adj (a := pairObj adj' adj pe a) (b := pairObj adj' adj pe b)
        ((pairObjIso adj' adj pe a).hom ≫ pe.e.functor.map f ≫
          (pairObjIso adj' adj pe b).inv) := by
  apply quotHom_ext_of_mate adj (pairObj adj' adj pe a) (pairObj adj' adj pe b)
  rw [pairHomMap_eval_comp, ofTHom_eval, ofTHom_eval, pe.e.functor.map_comp,
    pe.e.functor.map_comp]
  have hη : pe.γ.inv.app (𝟙_ V) ≫ pe.e.functor.map (Functor.OplaxMonoidal.η (forgetF FZ')) =
      Functor.OplaxMonoidal.η (forgetF FZ) ≫ Functor.LaxMonoidal.ε pe.e.functor := by
    rw [← cancel_mono (Functor.OplaxMonoidal.η pe.e.functor), Category.assoc, Category.assoc,
      Functor.Monoidal.ε_η, Category.comp_id, pe.pair_η, Iso.inv_hom_id_app_assoc]
  slice_lhs 3 4 => rw [← Functor.LaxMonoidal.μ_natural_right]
  slice_lhs 2 3 => rw [← MonoidalCategory.whiskerLeft_comp, hη, MonoidalCategory.whiskerLeft_comp]
  slice_lhs 3 5 => rw [← Functor.LaxMonoidal.right_unitality]
  simp only [Category.assoc]
  slice_lhs 1 2 => rw [← whisker_exchange]
  slice_lhs 2 3 => rw [rightUnitor_naturality]
  simp only [Category.assoc]

private lemma pairHomMap_map_id (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) (a : QuotCat adj') :
    eId V a ≫ pairHomMap adj' adj pe a a = eId V (pairObj adj' adj pe a) := by
  rw [← ofTHom_id adj' a, pairHomMap_ofTHom, pe.e.functor.map_id, Category.id_comp,
    Iso.hom_inv_id, ofTHom_id]

private lemma pairHomMap_map_comp (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) (a b c : QuotCat adj') :
    eComp V a b c ≫ pairHomMap adj' adj pe a c =
      (pairHomMap adj' adj pe a b ⊗ₘ pairHomMap adj' adj pe b c) ≫
        eComp V (pairObj adj' adj pe a) (pairObj adj' adj pe b) (pairObj adj' adj pe c) := by
  apply quotHom_ext_of_mate adj (pairObj adj' adj pe a) (pairObj adj' adj pe c)
  rw [QuotCat.eComp_def, QuotCat.eComp_def, pairHomMap_eval_comp, quotComp_eval,
    quotComp_mate_tensorHom_local, pairHomMap_eval, pairHomMap_eval]
  have hδ : Functor.OplaxMonoidal.δ (forgetF FZ) (a ⟶[V] b) (b ⟶[V] c) ≫
        (pe.γ.inv.app (a ⟶[V] b) ⊗ₘ pe.γ.inv.app (b ⟶[V] c)) =
      pe.γ.inv.app ((a ⟶[V] b) ⊗ (b ⟶[V] c)) ≫
        pe.e.functor.map (Functor.OplaxMonoidal.δ (forgetF FZ') (a ⟶[V] b) (b ⟶[V] c)) ≫
        Functor.OplaxMonoidal.δ pe.e.functor
          ((forgetF FZ').obj (a ⟶[V] b)) ((forgetF FZ').obj (b ⟶[V] c)) := by
    rw [← cancel_epi (pe.γ.hom.app ((a ⟶[V] b) ⊗ (b ⟶[V] c))), Iso.hom_inv_id_app_assoc,
      ← Category.assoc, ← pe.pair_δ (a ⟶[V] b) (b ⟶[V] c), Category.assoc, Category.assoc,
      tensorHom_comp_tensorHom, Iso.hom_inv_id_app, Iso.hom_inv_id_app]
    dsimp only [Functor.comp_obj]
    rw [id_tensorHom_id, Category.comp_id]
  simp only [pe.e.functor.map_comp, Category.assoc]
  symm
  simp only [comp_whiskerRight, Category.assoc]
  slice_lhs 7 8 => rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
  rw [Category.id_comp]
  slice_lhs 2 3 => rw [← associator_inv_naturality_left]
  simp only [Category.assoc]
  slice_lhs 1 2 => rw [whisker_exchange]
  simp only [Category.assoc]
  slice_lhs 3 4 => rw [← associator_inv_naturality_middle]
  simp only [Category.assoc]
  slice_lhs 6 7 => rw [← whisker_exchange]
  simp only [Category.assoc]
  slice_lhs 5 6 => rw [← whisker_exchange]
  simp only [Category.assoc]
  slice_lhs 4 5 => rw [← associator_inv_naturality_right]
  simp only [Category.assoc]
  slice_lhs 2 4 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← tensorHom_def, hδ, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  congr 2
  have hassoc : (pe.e.functor.obj a.to ◁ Functor.OplaxMonoidal.δ pe.e.functor
        ((forgetF FZ').obj (a ⟶[V] b)) ((forgetF FZ').obj (b ⟶[V] c))) ≫
      (α_ (pe.e.functor.obj a.to) (pe.e.functor.obj ((forgetF FZ').obj (a ⟶[V] b)))
        (pe.e.functor.obj ((forgetF FZ').obj (b ⟶[V] c)))).inv ≫
      (Functor.LaxMonoidal.μ pe.e.functor a.to ((forgetF FZ').obj (a ⟶[V] b)) ▷
        pe.e.functor.obj ((forgetF FZ').obj (b ⟶[V] c))) ≫
      Functor.LaxMonoidal.μ pe.e.functor (a.to ⊗ (forgetF FZ').obj (a ⟶[V] b))
        ((forgetF FZ').obj (b ⟶[V] c)) =
      Functor.LaxMonoidal.μ pe.e.functor a.to
        ((forgetF FZ').obj (a ⟶[V] b) ⊗ (forgetF FZ').obj (b ⟶[V] c)) ≫
      pe.e.functor.map (α_ a.to ((forgetF FZ').obj (a ⟶[V] b))
        ((forgetF FZ').obj (b ⟶[V] c))).inv := by
    rw [← cancel_epi (pe.e.functor.obj a.to ◁ Functor.LaxMonoidal.μ pe.e.functor _ _),
      ← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ,
      MonoidalCategory.whiskerLeft_id, Category.id_comp,
      ← cancel_epi (α_ (pe.e.functor.obj a.to) _ _).hom, Iso.hom_inv_id_assoc,
      ← Functor.LaxMonoidal.associativity_assoc, ← pe.e.functor.map_comp, Iso.hom_inv_id,
      pe.e.functor.map_id, Category.comp_id]
  dsimp only [Functor.comp_obj]
  slice_lhs 5 6 => rw [Functor.LaxMonoidal.μ_natural_left]
  simp only [Category.assoc]
  slice_lhs 2 5 => rw [hassoc]
  simp only [Category.assoc]
  slice_lhs 1 2 => rw [Functor.LaxMonoidal.μ_natural_right]
  simp only [Category.assoc]
  rfl

private noncomputable def pairEnrichedFunctor (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) : EnrichedFunctor V (QuotCat adj') (QuotCat adj) where
  obj := pairObj adj' adj pe
  map := pairHomMap adj' adj pe
  map_id := pairHomMap_map_id adj' adj pe
  map_comp := pairHomMap_map_comp adj' adj pe

private noncomputable def pairTensorIso (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) (a b : QuotCat adj') :
    (pairObj adj' adj pe (vTensor V a b)).to ≅
      (vTensor V (pairObj adj' adj pe a) (pairObj adj' adj pe b)).to :=
  pairObjIso adj' adj pe (vTensor V a b) ≪≫
    (Functor.Monoidal.μIso pe.e.functor a.to b.to).symm ≪≫
    tensorIso (pairObjIso adj' adj pe a).symm (pairObjIso adj' adj pe b).symm

private noncomputable def pairTensorator (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) (a b : QuotCat adj') :
    UnitGradedIso V (pairObj adj' adj pe (vTensor V a b))
      (vTensor V (pairObj adj' adj pe a) (pairObj adj' adj pe b)) :=
  unitGradedIsoOfIso adj (pairTensorIso adj' adj pe a b)

private lemma pairTensorator_hom_of (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) (a b : QuotCat adj') :
    (pairTensorator adj' adj pe a b).hom =
      ofTHom adj (a := pairObj adj' adj pe (QuotCat.of (a.to ⊗ b.to)))
        (b := QuotCat.of ((pairObj adj' adj pe a).to ⊗ (pairObj adj' adj pe b).to))
        ((pairObjIso adj' adj pe (QuotCat.of (a.to ⊗ b.to))).hom ≫
          Functor.OplaxMonoidal.δ pe.e.functor a.to b.to ≫
          ((pairObjIso adj' adj pe a).inv ⊗ₘ (pairObjIso adj' adj pe b).inv)) := rfl

private lemma pairTensorator_unit (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) :
    (pairTensorator adj' adj pe (vUnit V (QuotCat adj')) (vUnit V (QuotCat adj'))).hom ≫
        eHomCast V ((congrArg (pairObj adj' adj pe)
          (vUnit_tensor V (vUnit V (QuotCat adj')))).trans (pairObj_vUnit adj' adj pe))
          ((congrArg₂ (vTensor V) (pairObj_vUnit adj' adj pe) (pairObj_vUnit adj' adj pe)).trans
            (vUnit_tensor V (vUnit V (QuotCat adj)))) =
      eId V (vUnit V (QuotCat adj)) := by
  dsimp only [pairTensorator, unitGradedIsoOfIso]
  rw [ofTHom_comp_eHomCast, ← ofTHom_id adj]
  congr 1
  simp only [pairTensorIso, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    tensorIso_hom, quot_vTensor_eq, quot_vUnit_eq, Category.assoc]
  have hhp : (pairObj adj' adj pe (QuotCat.of (𝟙_ T'))).to = 𝟙_ T :=
    congrArg QuotCat.to (pairObj_vUnit adj' adj pe)
  have hε : eqToHom hhp.symm ≫
      (pairObjIso adj' adj pe (QuotCat.of (𝟙_ T'))).hom = Functor.LaxMonoidal.ε pe.e.functor := by
    simpa only [quot_vUnit_eq] using pairObjIso_vUnit_hom adj' adj pe
  have hη : (pairObjIso adj' adj pe (QuotCat.of (𝟙_ T'))).inv ≫
      eqToHom hhp = Functor.OplaxMonoidal.η pe.e.functor := by
    simpa only [quot_vUnit_eq] using pairObjIso_vUnit_inv adj' adj pe
  have h1 : (QuotCat.of (adj := adj') (𝟙_ T' ⊗ 𝟙_ T')) = QuotCat.of (𝟙_ T') :=
    QuotCat.ext (IsStrictMonoidal.tensorUnit_tensorObj (𝟙_ T'))
  have hnat : eqToHom (congrArg QuotCat.to (congrArg (pairObj adj' adj pe) h1).symm) ≫
        (pairObjIso adj' adj pe (QuotCat.of (𝟙_ T' ⊗ 𝟙_ T'))).hom =
      (pairObjIso adj' adj pe (QuotCat.of (𝟙_ T'))).hom ≫
        pe.e.functor.map (eqToHom (congrArg QuotCat.to h1).symm) := by
    generalize h1 = h; revert h
    generalize QuotCat.of (adj := adj') (𝟙_ T' ⊗ 𝟙_ T') = x
    rintro rfl
    simp only [eqToHom_refl, Category.id_comp, pe.e.functor.map_id, Category.comp_id]
  have hl : eqToHom (hhp.symm.trans
        (congrArg QuotCat.to (congrArg (pairObj adj' adj pe) h1).symm)) ≫
        (pairObjIso adj' adj pe (QuotCat.of (𝟙_ T' ⊗ 𝟙_ T'))).hom =
      Functor.LaxMonoidal.ε pe.e.functor ≫ pe.e.functor.map (λ_ (𝟙_ T')).inv := by
    rw [← eqToHom_trans_assoc hhp.symm
        (congrArg QuotCat.to (congrArg (pairObj adj' adj pe) h1).symm),
      hnat, ← Category.assoc, hε, ← IsStrictMonoidal.leftUnitor_inv_eq (𝟙_ T')]
  have hr : ((pairObjIso adj' adj pe (QuotCat.of (𝟙_ T'))).inv ⊗ₘ
        (pairObjIso adj' adj pe (QuotCat.of (𝟙_ T'))).inv) ≫
      eqToHom ((congrArg₂ (· ⊗ ·) hhp hhp).trans (IsStrictMonoidal.tensorUnit_tensorObj (𝟙_ T))) =
      (Functor.OplaxMonoidal.η pe.e.functor ⊗ₘ Functor.OplaxMonoidal.η pe.e.functor) ≫
        (λ_ (𝟙_ T)).hom := by
    have hsplit : eqToHom ((congrArg₂ (· ⊗ ·) hhp hhp).trans
          (IsStrictMonoidal.tensorUnit_tensorObj (𝟙_ T))) =
        (eqToHom hhp ⊗ₘ eqToHom hhp) ≫ (λ_ (𝟙_ T)).hom := by
      have hten : eqToHom (congrArg₂ (· ⊗ ·) hhp hhp) = eqToHom hhp ⊗ₘ eqToHom hhp := by
        generalize hhp = h; revert h
        generalize (pairObj adj' adj pe (QuotCat.of (𝟙_ T'))).to = x
        rintro rfl; simp only [eqToHom_refl, id_tensorHom_id]
      rw [← hten, IsStrictMonoidal.leftUnitor_hom_eq (𝟙_ T), eqToHom_trans]
    rw [hsplit, tensorHom_comp_tensorHom_assoc, hη]
  rw [reassoc_of% hl, hr, tensorHom_def_assoc]
  slice_lhs 2 4 => rw [← Functor.OplaxMonoidal.left_unitality]
  simp only [Category.assoc]
  rw [← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id,
    Functor.Monoidal.ε_η]

private lemma pairTensorator_assoc (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) :
    AssociativityForVMonoidal V (pairEnrichedFunctor adj' adj pe)
      (fun a b ↦ (pairTensorator adj' adj pe a b).hom) := by
  intro a b c
  have hL1 : (λ_ (𝟙_ V)).inv ≫ gradedTensor V (pairTensorator adj' adj pe a b).hom
        (eId V (pairObj adj' adj pe c)) =
      ofTHom adj
        (a := QuotCat.of ((pairObj adj' adj pe (QuotCat.of (a.to ⊗ b.to))).to ⊗
          (pairObj adj' adj pe c).to))
        (b := QuotCat.of (((pairObj adj' adj pe a).to ⊗ (pairObj adj' adj pe b).to) ⊗
          (pairObj adj' adj pe c).to))
        (((pairObjIso adj' adj pe (QuotCat.of (a.to ⊗ b.to))).hom ≫
          Functor.OplaxMonoidal.δ pe.e.functor a.to b.to ≫
          ((pairObjIso adj' adj pe a).inv ⊗ₘ (pairObjIso adj' adj pe b).inv)) ⊗ₘ
          𝟙 (pairObj adj' adj pe c).to) := by
    rw [← ofTHom_id adj, pairTensorator_hom_of]
    exact gradedTensor_ofTHom_of adj _ _
  have hR1 : (λ_ (𝟙_ V)).inv ≫ gradedTensor V (eId V (pairObj adj' adj pe a))
        (pairTensorator adj' adj pe b c).hom =
      ofTHom adj
        (a := QuotCat.of ((pairObj adj' adj pe a).to ⊗
          (pairObj adj' adj pe (QuotCat.of (b.to ⊗ c.to))).to))
        (b := QuotCat.of ((pairObj adj' adj pe a).to ⊗
          (pairObj adj' adj pe b).to ⊗ (pairObj adj' adj pe c).to))
        (𝟙 (pairObj adj' adj pe a).to ⊗ₘ
          ((pairObjIso adj' adj pe (QuotCat.of (b.to ⊗ c.to))).hom ≫
            Functor.OplaxMonoidal.δ pe.e.functor b.to c.to ≫
            ((pairObjIso adj' adj pe b).inv ⊗ₘ (pairObjIso adj' adj pe c).inv))) := by
    rw [← ofTHom_id adj, pairTensorator_hom_of]
    exact gradedTensor_ofTHom_of adj _ _
  change ((λ_ (𝟙_ V)).inv ≫ gradedComp V (pairTensorator adj' adj pe (vTensor V a b) c).hom
        ((λ_ (𝟙_ V)).inv ≫ gradedTensor V (pairTensorator adj' adj pe a b).hom
          (eId V (pairObj adj' adj pe c)))) ≫
      eHomCast V (congrArg (pairObj adj' adj pe) (vTensor_assoc V a b c))
        (vTensor_assoc V (pairObj adj' adj pe a) (pairObj adj' adj pe b)
          (pairObj adj' adj pe c)) =
    (λ_ (𝟙_ V)).inv ≫ gradedComp V (pairTensorator adj' adj pe a (vTensor V b c)).hom
      ((λ_ (𝟙_ V)).inv ≫ gradedTensor V (eId V (pairObj adj' adj pe a))
        (pairTensorator adj' adj pe b c).hom)
  rw [hL1, hR1]
  change ((λ_ (𝟙_ V)).inv ≫ gradedComp V
      (a := pairObj adj' adj pe (QuotCat.of ((a.to ⊗ b.to) ⊗ c.to)))
      (b := QuotCat.of ((pairObj adj' adj pe (QuotCat.of (a.to ⊗ b.to))).to ⊗
        (pairObj adj' adj pe c).to))
      (c := QuotCat.of (((pairObj adj' adj pe a).to ⊗ (pairObj adj' adj pe b).to) ⊗
        (pairObj adj' adj pe c).to))
      (ofTHom adj ((pairObjIso adj' adj pe (QuotCat.of ((a.to ⊗ b.to) ⊗ c.to))).hom ≫
        Functor.OplaxMonoidal.δ pe.e.functor (a.to ⊗ b.to) c.to ≫
        ((pairObjIso adj' adj pe (QuotCat.of (a.to ⊗ b.to))).inv ⊗ₘ
          (pairObjIso adj' adj pe c).inv))) _) ≫
      eHomCast V (congrArg (pairObj adj' adj pe)
          (QuotCat.ext (IsStrictMonoidal.tensorObj_assoc a.to b.to c.to)))
        (QuotCat.ext (IsStrictMonoidal.tensorObj_assoc (pairObj adj' adj pe a).to
          (pairObj adj' adj pe b).to (pairObj adj' adj pe c).to)) =
    (λ_ (𝟙_ V)).inv ≫ gradedComp V
      (a := pairObj adj' adj pe (QuotCat.of (a.to ⊗ b.to ⊗ c.to)))
      (b := QuotCat.of ((pairObj adj' adj pe a).to ⊗
        (pairObj adj' adj pe (QuotCat.of (b.to ⊗ c.to))).to))
      (c := QuotCat.of ((pairObj adj' adj pe a).to ⊗
        (pairObj adj' adj pe b).to ⊗ (pairObj adj' adj pe c).to))
      (ofTHom adj ((pairObjIso adj' adj pe (QuotCat.of (a.to ⊗ b.to ⊗ c.to))).hom ≫
        Functor.OplaxMonoidal.δ pe.e.functor a.to (b.to ⊗ c.to) ≫
        ((pairObjIso adj' adj pe a).inv ⊗ₘ
          (pairObjIso adj' adj pe (QuotCat.of (b.to ⊗ c.to))).inv))) _
  rw [gradedComp_ofTHom, ofTHom_comp_eHomCast, gradedComp_ofTHom]
  congr 1
  have ha : (QuotCat.of (adj := adj') ((a.to ⊗ b.to) ⊗ c.to)) =
      QuotCat.of (a.to ⊗ b.to ⊗ c.to) :=
    QuotCat.ext (IsStrictMonoidal.tensorObj_assoc a.to b.to c.to)
  have hL : eqToHom (show (pairObj adj' adj pe (QuotCat.of (a.to ⊗ b.to ⊗ c.to))).to =
        (pairObj adj' adj pe (QuotCat.of ((a.to ⊗ b.to) ⊗ c.to))).to from
        congrArg QuotCat.to (congrArg (pairObj adj' adj pe) ha).symm) ≫
      (pairObjIso adj' adj pe (QuotCat.of ((a.to ⊗ b.to) ⊗ c.to))).hom =
      (pairObjIso adj' adj pe (QuotCat.of (a.to ⊗ b.to ⊗ c.to))).hom ≫
        pe.e.functor.map (α_ a.to b.to c.to).inv := by
    have h1 : eqToHom (congrArg QuotCat.to (congrArg (pairObj adj' adj pe) ha).symm) ≫
          (pairObjIso adj' adj pe (QuotCat.of ((a.to ⊗ b.to) ⊗ c.to))).hom =
        (pairObjIso adj' adj pe (QuotCat.of (a.to ⊗ b.to ⊗ c.to))).hom ≫
          pe.e.functor.map (eqToHom (congrArg QuotCat.to ha).symm) := by
      generalize ha = h; revert h
      generalize QuotCat.of (adj := adj') ((a.to ⊗ b.to) ⊗ c.to) = x
      rintro rfl
      simp only [eqToHom_refl, Category.id_comp, pe.e.functor.map_id, Category.comp_id]
    rw [h1, ← IsStrictMonoidal.associator_inv_eq a.to b.to c.to]
  have hR : eqToHom (show ((pairObj adj' adj pe a).to ⊗ (pairObj adj' adj pe b).to) ⊗
        (pairObj adj' adj pe c).to =
      (pairObj adj' adj pe a).to ⊗ (pairObj adj' adj pe b).to ⊗ (pairObj adj' adj pe c).to from
        IsStrictMonoidal.tensorObj_assoc _ _ _) =
      (α_ (pairObj adj' adj pe a).to (pairObj adj' adj pe b).to (pairObj adj' adj pe c).to).hom :=
    (IsStrictMonoidal.associator_hom_eq _ _ _).symm
  rw [hR]
  simp only [Category.assoc]
  rw [reassoc_of% hL]
  congr 1
  rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, Iso.inv_hom_id_assoc]
  rw [tensorHom_comp_tensorHom, Category.comp_id, Iso.inv_hom_id_assoc]
  have hSplitL : (Functor.OplaxMonoidal.δ pe.e.functor a.to b.to ≫
        ((pairObjIso adj' adj pe a).inv ⊗ₘ (pairObjIso adj' adj pe b).inv)) ⊗ₘ
        (pairObjIso adj' adj pe c).inv =
      (Functor.OplaxMonoidal.δ pe.e.functor a.to b.to ▷ pe.e.functor.obj c.to) ≫
        (((pairObjIso adj' adj pe a).inv ⊗ₘ (pairObjIso adj' adj pe b).inv) ⊗ₘ
          (pairObjIso adj' adj pe c).inv) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have hSplitR : (pairObjIso adj' adj pe a).inv ⊗ₘ
        (Functor.OplaxMonoidal.δ pe.e.functor b.to c.to ≫
          ((pairObjIso adj' adj pe b).inv ⊗ₘ (pairObjIso adj' adj pe c).inv)) =
      (pe.e.functor.obj a.to ◁ Functor.OplaxMonoidal.δ pe.e.functor b.to c.to) ≫
        ((pairObjIso adj' adj pe a).inv ⊗ₘ
          ((pairObjIso adj' adj pe b).inv ⊗ₘ (pairObjIso adj' adj pe c).inv)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [hSplitL, hSplitR, Category.assoc, associator_naturality]
  simp only [← Category.assoc]
  congr 1
  rw [← cancel_epi (pe.e.functor.map (α_ a.to b.to c.to).hom)]
  simp only [Category.assoc]
  rw [← pe.e.functor.map_comp_assoc, Iso.hom_inv_id, pe.e.functor.map_id, Category.id_comp]
  exact Functor.OplaxMonoidal.oplax_associativity pe.e.functor a.to b.to c.to

private lemma pairTensorator_naturality (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) :
    NaturalityForVMonoidal V (pairEnrichedFunctor adj' adj pe)
      (fun a b ↦ (pairTensorator adj' adj pe a b).hom) := by
  intro a b c d
  apply quotHom_ext_of_mate adj (pairObj adj' adj pe (vTensor V a b))
    (vTensor V (pairObj adj' adj pe c) (pairObj adj' adj pe d))
  dsimp only [pairEnrichedFunctor, pairTensorator, unitGradedIsoOfIso]
  rw [← Category.assoc (eTensorHom V a b c d), quot_ePostComp_ofTHom_mate,
    pairHomMap_eval_comp, ← Category.assoc (pairHomMap _ _ _ a c ⊗ₘ _),
    quot_ePreComp_ofTHom_mate]
  simp only [pairTensorIso, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    tensorIso_hom, quot_vTensor_eq, quot_eTensorHom_eq]
  rw [quotTensorHom_eval, quotTensorHom_mate_tensorHom_local, pairHomMap_eval, pairHomMap_eval]
  simp only [Category.assoc]
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc]
  congr 1
  let G := pe.e.functor
  let A := a.to; let B := b.to; let C := c.to; let D := d.to
  let u := (a ⟶[V] c); let v := (b ⟶[V] d)
  let e₁ := quotEvalMor adj' a c; let e₂ := quotEvalMor adj' b d
  let φa := pairObjIso adj' adj pe a; let φb := pairObjIso adj' adj pe b
  let φc := pairObjIso adj' adj pe c; let φd := pairObjIso adj' adj pe d
  rw [Iso.inv_hom_id_assoc]
  symm
  rw [← whisker_exchange_assoc]
  have hpush : ((φa.inv ⊗ₘ φb.inv) ▷ ((forgetF FZ).obj u ⊗ (forgetF FZ).obj v)) ≫
        (α_ (pairObj adj' adj pe a).to (pairObj adj' adj pe b).to
          ((forgetF FZ).obj u ⊗ (forgetF FZ).obj v)).hom ≫
        ((pairObj adj' adj pe a).to ◁
          (α_ (pairObj adj' adj pe b).to ((forgetF FZ).obj u) ((forgetF FZ).obj v)).inv) ≫
        ((pairObj adj' adj pe a).to ◁
          ((centerHalfBraiding FZ (pairObj adj' adj pe b).to u).hom ▷ (forgetF FZ).obj v)) ≫
        ((pairObj adj' adj pe a).to ◁
          (α_ ((forgetF FZ).obj u) (pairObj adj' adj pe b).to ((forgetF FZ).obj v)).hom) ≫
        (α_ (pairObj adj' adj pe a).to ((forgetF FZ).obj u)
          ((pairObj adj' adj pe b).to ⊗ (forgetF FZ).obj v)).inv =
      (α_ (G.obj A) (G.obj B) ((forgetF FZ).obj u ⊗ (forgetF FZ).obj v)).hom ≫
        (G.obj A ◁ (α_ (G.obj B) ((forgetF FZ).obj u) ((forgetF FZ).obj v)).inv) ≫
        (G.obj A ◁ ((centerHalfBraiding FZ (G.obj B) u).hom ▷ (forgetF FZ).obj v)) ≫
        (G.obj A ◁ (α_ ((forgetF FZ).obj u) (G.obj B) ((forgetF FZ).obj v)).hom) ≫
        (α_ (G.obj A) ((forgetF FZ).obj u) (G.obj B ⊗ (forgetF FZ).obj v)).inv ≫
        ((φa.inv ▷ (forgetF FZ).obj u) ⊗ₘ (φb.inv ▷ (forgetF FZ).obj v)) := by
    rw [← tensorHom_id, associator_naturality_assoc, tensorHom_id, tensorHom_def'_assoc]
    slice_lhs 3 4 => rw [← whisker_exchange]
    slice_lhs 4 5 => rw [← whisker_exchange]
    slice_lhs 5 6 => rw [← whisker_exchange]
    slice_lhs 6 7 => rw [associator_inv_naturality_left]
    slice_lhs 2 3 =>
      rw [← MonoidalCategory.whiskerLeft_comp, associator_inv_naturality_left,
        MonoidalCategory.whiskerLeft_comp]
    slice_lhs 3 4 =>
      rw [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight,
        centerHalfBraiding_natural_obj, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
    slice_lhs 4 5 =>
      rw [← MonoidalCategory.whiskerLeft_comp, associator_naturality_middle,
        MonoidalCategory.whiskerLeft_comp]
    slice_lhs 5 6 => rw [associator_inv_naturality_right]
    simp only [Category.assoc]
    slice_lhs 6 7 => rw [← tensorHom_def']
  rw [reassoc_of% hpush, tensorHom_comp_tensorHom, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp]
  have hsplit : (((G.obj A ◁ pe.γ.inv.app u) ≫ Functor.LaxMonoidal.μ G A ((forgetF FZ').obj u) ≫
        G.map e₁ ≫ φc.inv) ⊗ₘ
      ((G.obj B ◁ pe.γ.inv.app v) ≫ Functor.LaxMonoidal.μ G B ((forgetF FZ').obj v) ≫
        G.map e₂ ≫ φd.inv)) =
    ((G.obj A ◁ pe.γ.inv.app u) ⊗ₘ (G.obj B ◁ pe.γ.inv.app v)) ≫
      (Functor.LaxMonoidal.μ G A ((forgetF FZ').obj u) ⊗ₘ
        Functor.LaxMonoidal.μ G B ((forgetF FZ').obj v)) ≫
      (G.map e₁ ⊗ₘ G.map e₂) ≫ (φc.inv ⊗ₘ φd.inv) := by
    simp only [tensorHom_comp_tensorHom]
  rw [hsplit]
  have hhb : (G.obj B ◁ pe.γ.inv.app u) ≫
        (Functor.LaxMonoidal.μ G B ((forgetF FZ').obj u) ≫
          G.map (centerHalfBraiding FZ' B u).hom ≫
          Functor.OplaxMonoidal.δ G ((forgetF FZ').obj u) B) =
      (centerHalfBraiding FZ (G.obj B) u).hom ≫ (pe.γ.inv.app u ▷ G.obj B) := by
    rw [← cancel_epi (G.obj B ◁ pe.γ.hom.app u), ← MonoidalCategory.whiskerLeft_comp_assoc,
      Iso.hom_inv_id_app, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      ← cancel_epi (Functor.OplaxMonoidal.δ G B ((forgetF FZ').obj u)),
      Functor.Monoidal.δ_μ_assoc, ← reassoc_of% (pe.compat_halfBraiding B u),
      ← comp_whiskerRight, Iso.hom_inv_id_app]
    dsimp only [Functor.comp_obj]
    rw [id_whiskerRight, Category.comp_id]
  have hten_pull : (α_ (G.obj A) (G.obj B) ((forgetF FZ).obj u ⊗ (forgetF FZ).obj v)).hom ≫
        (G.obj A ◁ (α_ (G.obj B) ((forgetF FZ).obj u) ((forgetF FZ).obj v)).inv) ≫
        (G.obj A ◁ ((centerHalfBraiding FZ (G.obj B) u).hom ▷ (forgetF FZ).obj v)) ≫
        (G.obj A ◁ (α_ ((forgetF FZ).obj u) (G.obj B) ((forgetF FZ).obj v)).hom) ≫
        (α_ (G.obj A) ((forgetF FZ).obj u) (G.obj B ⊗ (forgetF FZ).obj v)).inv ≫
        ((G.obj A ◁ pe.γ.inv.app u) ⊗ₘ (G.obj B ◁ pe.γ.inv.app v)) =
      ((G.obj A ⊗ G.obj B) ◁ (pe.γ.inv.app u ⊗ₘ pe.γ.inv.app v)) ≫
        (α_ (G.obj A) (G.obj B) (G.obj ((forgetF FZ').obj u) ⊗ G.obj ((forgetF FZ').obj v))).hom ≫
        (G.obj A ◁ (α_ (G.obj B) (G.obj ((forgetF FZ').obj u))
          (G.obj ((forgetF FZ').obj v))).inv) ≫
        (G.obj A ◁ ((Functor.LaxMonoidal.μ G B ((forgetF FZ').obj u) ≫
          G.map (centerHalfBraiding FZ' B u).hom ≫
          Functor.OplaxMonoidal.δ G ((forgetF FZ').obj u) B) ▷ G.obj ((forgetF FZ').obj v))) ≫
        (G.obj A ◁ (α_ (G.obj ((forgetF FZ').obj u)) (G.obj B)
          (G.obj ((forgetF FZ').obj v))).hom) ≫
        (α_ (G.obj A) (G.obj ((forgetF FZ').obj u))
          (G.obj B ⊗ G.obj ((forgetF FZ').obj v))).inv := by
    rw [tensorHom_def' (G.obj A ◁ pe.γ.inv.app u) (G.obj B ◁ pe.γ.inv.app v)]
    slice_lhs 1 6 => rw [halfBraid_whisker_right_local]
    slice_lhs 2 7 => rw [← halfBraid_whisker_left_local _ _ hhb]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← tensorHom_def']
    rfl
  slice_lhs 3 8 => rw [hten_pull]
  simp only [Category.assoc]
  have hδ : Functor.OplaxMonoidal.δ (forgetF FZ) u v ≫ (pe.γ.inv.app u ⊗ₘ pe.γ.inv.app v) =
      pe.γ.inv.app (u ⊗ v) ≫ G.map (Functor.OplaxMonoidal.δ (forgetF FZ') u v) ≫
        Functor.OplaxMonoidal.δ G ((forgetF FZ').obj u) ((forgetF FZ').obj v) := by
    rw [← cancel_epi (pe.γ.hom.app (u ⊗ v)), Iso.hom_inv_id_app_assoc, ← Category.assoc,
      ← pe.pair_δ u v, Category.assoc, Category.assoc, tensorHom_comp_tensorHom,
      Iso.hom_inv_id_app, Iso.hom_inv_id_app]
    dsimp only [Functor.comp_obj]
    rw [id_tensorHom_id, Category.comp_id]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hδ,
    MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc]
  rw [← whisker_exchange_assoc]
  dsimp only [Functor.comp_obj]
  rw [← whisker_exchange_assoc]
  have hge : G.map e₁ ⊗ₘ G.map e₂ =
      Functor.LaxMonoidal.μ G (A ⊗ (forgetF FZ').obj u) (B ⊗ (forgetF FZ').obj v) ≫
        G.map (e₁ ⊗ₘ e₂) ≫ Functor.OplaxMonoidal.δ G C D := by
    rw [← Functor.LaxMonoidal.μ_natural_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  rw [hge]
  simp only [Category.assoc]
  rw [reassoc_of% (strongMonoidal_halfBraid_assoc G (centerHalfBraiding FZ' B u).hom),
    Functor.LaxMonoidal.μ_natural_right_assoc]
  dsimp only [G, A, B, C, D, u, v, e₁, e₂, φc, φd]
  simp only [pe.e.functor.map_comp, Category.assoc]

/-- Given a `PairEquivalence FZ' FZ` between rigid strict monoidal categories equipped with
braided oplax monoidal functors into their reversed Drinfeld centers admitting right adjoints,
constructs the induced $\mathcal{V}$-monoidal functor `QuotCat adj' → QuotCat adj`. -/
noncomputable def pairEquivToQuotFunctor (adj' : forgetF FZ' ⊣ R')
    (adj : forgetF FZ ⊣ R) (pe : PairEquivalence FZ' FZ) :
    VMonoidalFunctor V (QuotCat adj') (QuotCat adj) where
  toEnrichedFunctor := pairEnrichedFunctor adj' adj pe
  obj_tensorUnit := pairObj_vUnit adj' adj pe
  tensorator := pairTensorator adj' adj pe
  tensorator_unit := pairTensorator_unit adj' adj pe
  naturality := pairTensorator_naturality adj' adj pe
  assoc := pairTensorator_assoc adj' adj pe

/-- Canonical isomorphism identifying `((pairEquivToQuotFunctor adj' adj pe).obj a).to` with
`pe.e.functor.obj a.to` in `T`. -/
noncomputable def pairEquivToQuotFunctor_obj_iso (adj' : forgetF FZ' ⊣ R')
    (adj : forgetF FZ ⊣ R) (pe : PairEquivalence FZ' FZ) (a : QuotCat adj') :
    ((pairEquivToQuotFunctor adj' adj pe).obj a).to ≅ pe.e.functor.obj a.to :=
  pairObjIso adj' adj pe a

/-! ### 3. Induced $\mathcal{V}$-Monoidal Equivalence `pairEquivToQuotEquiv` -/

private def localSymm (pe : PairEquivalence FZ' FZ) : PairEquivalence FZ FZ' where
  e := pe.e.symm
  γ := NatIso.ofComponents
    (fun v ↦
      { hom := pe.e.inverse.map (pe.γ.inv.app v) ≫ pe.e.unitIso.inv.app ((forgetF FZ').obj v)
        inv := pe.e.unitIso.hom.app ((forgetF FZ').obj v) ≫ pe.e.inverse.map (pe.γ.hom.app v)
        hom_inv_id := by
          rw [Category.assoc, Iso.inv_hom_id_app_assoc, ← pe.e.inverse.map_comp,
            Iso.inv_hom_id_app, pe.e.inverse.map_id]; rfl
        inv_hom_id := by
          rw [Category.assoc, ← pe.e.inverse.map_comp_assoc, Iso.hom_inv_id_app]; simp })
    fun f ↦ by
      dsimp only [Equivalence.symm_functor, Functor.comp_obj, Functor.comp_map]
      rw [← pe.e.inverse.map_comp_assoc, pe.γ.inv.naturality, pe.e.inverse.map_comp_assoc,
        Category.assoc]
      exact congrArg (pe.e.inverse.map (pe.γ.inv.app _) ≫ ·)
        (pe.e.unitIso.inv.naturality ((forgetF FZ').map f))
  pair_δ u v := by
    dsimp only [Equivalence.symm_functor, NatIso.ofComponents_hom_app]
    rw [← cancel_epi (pe.e.inverse.map (pe.γ.hom.app (u ⊗ v)))]
    simp only [Category.assoc]
    rw [← pe.e.inverse.map_comp_assoc, ← pe.e.inverse.map_comp_assoc, Iso.hom_inv_id_app,
      pe.e.inverse.map_id, Category.id_comp, ← pe.pair_δ u v,
      pe.e.inverse.map_comp, pe.e.inverse.map_comp, ← tensorHom_comp_tensorHom]
    simp only [Category.assoc]
    slice_lhs 3 4 => rw [← Functor.OplaxMonoidal.δ_natural]
    have h45 : (pe.e.inverse.map (pe.γ.hom.app u) ⊗ₘ pe.e.inverse.map (pe.γ.hom.app v)) ≫
          (pe.e.inverse.map (pe.γ.inv.app u) ⊗ₘ pe.e.inverse.map (pe.γ.inv.app v)) =
        𝟙 (pe.e.inverse.obj (pe.e.functor.obj ((forgetF FZ').obj u)) ⊗
          pe.e.inverse.obj (pe.e.functor.obj ((forgetF FZ').obj v))) := by
      rw [tensorHom_comp_tensorHom, ← pe.e.inverse.map_comp, ← pe.e.inverse.map_comp,
        Iso.hom_inv_id_app, Iso.hom_inv_id_app]; simp
    slice_lhs 4 5 => rw [h45]
    rw [Category.id_comp]
    have hδ : pe.e.inverse.map (Functor.OplaxMonoidal.δ pe.e.functor
          ((forgetF FZ').obj u) ((forgetF FZ').obj v)) ≫
        Functor.OplaxMonoidal.δ pe.e.inverse (pe.e.functor.obj ((forgetF FZ').obj u))
          (pe.e.functor.obj ((forgetF FZ').obj v)) ≫
        (pe.e.unitIso.inv.app ((forgetF FZ').obj u) ⊗ₘ
          pe.e.unitIso.inv.app ((forgetF FZ').obj v)) =
        pe.e.unitIso.inv.app ((forgetF FZ').obj u ⊗ (forgetF FZ').obj v) := by
      rw [← cancel_epi (pe.e.unitIso.hom.app _),
        pe.e.unitIso_hom_app_tensor_comp_inverse_map_δ_functor_assoc,
        Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id_app,
        Iso.hom_inv_id_app, Iso.hom_inv_id_app]; dsimp only [Functor.id_obj]
      exact id_tensorHom_id _ _
    slice_lhs 2 4 => rw [hδ]
    exact pe.e.unitIso.inv.naturality (Functor.OplaxMonoidal.δ (forgetF FZ') u v)
  pair_η := by
    dsimp only [Equivalence.symm_functor, NatIso.ofComponents_hom_app]
    rw [← cancel_epi (pe.e.inverse.map (pe.γ.hom.app (𝟙_ V)))]
    simp only [Category.assoc]
    rw [← pe.e.inverse.map_comp_assoc, ← pe.e.inverse.map_comp_assoc, Iso.hom_inv_id_app,
      pe.e.inverse.map_id, Category.id_comp, ← pe.pair_η, pe.e.inverse.map_comp, Category.assoc]
    have hη : pe.e.inverse.map (Functor.OplaxMonoidal.η pe.e.functor) ≫
        Functor.OplaxMonoidal.η pe.e.inverse = pe.e.unitIso.inv.app (𝟙_ T') := by
      rw [← cancel_epi (pe.e.unitIso.hom.app (𝟙_ T')),
        pe.e.unitIso_hom_app_comp_inverse_map_η_functor_assoc, Functor.Monoidal.ε_η,
        Iso.hom_inv_id_app]; rfl
    rw [hη]
    exact pe.e.unitIso.inv.naturality (Functor.OplaxMonoidal.η (forgetF FZ'))
  compat_halfBraiding d v := by
    dsimp only [Equivalence.symm_functor, NatIso.ofComponents_hom_app]
    let c := pe.e.inverse.obj d
    have hcu : pe.e.inverse.map (pe.e.counitIso.hom.app d) = pe.e.unitIso.inv.app c := by
      rw [← cancel_epi (pe.e.unitIso.hom.app c)]
      exact (pe.e.unit_inverse_comp d).trans (Iso.hom_inv_id_app pe.e.unitIso c).symm
    have hnat : (pe.e.counitIso.hom.app d ▷ (forgetF FZ).obj v) ≫
          (centerHalfBraiding FZ d v).hom =
        (centerHalfBraiding FZ (pe.e.functor.obj c) v).hom ≫
          ((forgetF FZ).obj v ◁ pe.e.counitIso.hom.app d) :=
      centerHalfBraiding_natural_obj FZ (pe.e.counitIso.hom.app d) v
    have hcompat := congrArg pe.e.inverse.map (pe.compat_halfBraiding c v)
    simp only [pe.e.inverse.map_comp] at hcompat
    have hstep := congrArg (· ≫ Functor.OplaxMonoidal.δ pe.e.inverse ((forgetF FZ).obj v)
        (pe.e.functor.obj c) ≫
        ((pe.e.inverse.map (pe.γ.inv.app v) ≫ pe.e.unitIso.inv.app ((forgetF FZ').obj v)) ⊗ₘ
          pe.e.unitIso.inv.app c)) hcompat
    simp only [Category.assoc] at hstep
    have hδ : pe.e.inverse.map (Functor.OplaxMonoidal.δ pe.e.functor ((forgetF FZ').obj v) c) ≫
        Functor.OplaxMonoidal.δ pe.e.inverse (pe.e.functor.obj ((forgetF FZ').obj v))
          (pe.e.functor.obj c) ≫
        (pe.e.unitIso.inv.app ((forgetF FZ').obj v) ⊗ₘ pe.e.unitIso.inv.app c) =
        pe.e.unitIso.inv.app ((forgetF FZ').obj v ⊗ c) := by
      rw [← cancel_epi (pe.e.unitIso.hom.app _),
        pe.e.unitIso_hom_app_tensor_comp_inverse_map_δ_functor_assoc,
        Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id_app,
        Iso.hom_inv_id_app, Iso.hom_inv_id_app]; dsimp only [Functor.id_obj]
      exact id_tensorHom_id _ _
    have hL : pe.e.inverse.map (pe.e.functor.map (centerHalfBraiding FZ' c v).hom) ≫
          pe.e.inverse.map (Functor.OplaxMonoidal.δ pe.e.functor ((forgetF FZ').obj v) c) ≫
          pe.e.inverse.map (pe.γ.hom.app v ▷ pe.e.functor.obj c) ≫
          Functor.OplaxMonoidal.δ pe.e.inverse ((forgetF FZ).obj v) (pe.e.functor.obj c) ≫
          ((pe.e.inverse.map (pe.γ.inv.app v) ≫ pe.e.unitIso.inv.app ((forgetF FZ').obj v)) ⊗ₘ
            pe.e.unitIso.inv.app c) =
        pe.e.unitIso.inv.app (c ⊗ (forgetF FZ').obj v) ≫ (centerHalfBraiding FZ' c v).hom := by
      have hsplit : ((pe.e.inverse.map (pe.γ.inv.app v) ≫
              pe.e.unitIso.inv.app ((forgetF FZ').obj v)) ⊗ₘ pe.e.unitIso.inv.app c) =
          (pe.e.inverse.map (pe.γ.inv.app v) ▷ pe.e.inverse.obj (pe.e.functor.obj c)) ≫
            (pe.e.unitIso.inv.app ((forgetF FZ').obj v) ⊗ₘ pe.e.unitIso.inv.app c) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
      rw [hsplit]
      slice_lhs 3 4 => rw [← Functor.OplaxMonoidal.δ_natural_left]
      slice_lhs 4 5 =>
        rw [← comp_whiskerRight, ← pe.e.inverse.map_comp, Iso.hom_inv_id_app,
          pe.e.inverse.map_id, id_whiskerRight]
      rw [Category.id_comp]; dsimp only [Functor.comp_obj]
      slice_lhs 2 4 => rw [hδ]
      exact pe.e.unitIso.inv.naturality (centerHalfBraiding FZ' c v).hom
    have hR : pe.e.inverse.map (Functor.OplaxMonoidal.δ pe.e.functor c ((forgetF FZ').obj v)) ≫
          pe.e.inverse.map (pe.e.functor.obj c ◁ pe.γ.hom.app v) ≫
          pe.e.inverse.map (centerHalfBraiding FZ (pe.e.functor.obj c) v).hom ≫
          Functor.OplaxMonoidal.δ pe.e.inverse ((forgetF FZ).obj v) (pe.e.functor.obj c) ≫
          ((pe.e.inverse.map (pe.γ.inv.app v) ≫ pe.e.unitIso.inv.app ((forgetF FZ').obj v)) ⊗ₘ
            pe.e.unitIso.inv.app c) =
        pe.e.unitIso.inv.app (c ⊗ (forgetF FZ').obj v) ≫
          (c ◁ (pe.e.unitIso.hom.app ((forgetF FZ').obj v) ≫
            pe.e.inverse.map (pe.γ.hom.app v))) ≫
          Functor.LaxMonoidal.μ pe.e.inverse d ((forgetF FZ).obj v) ≫
          pe.e.inverse.map (centerHalfBraiding FZ d v).hom ≫
          Functor.OplaxMonoidal.δ pe.e.inverse ((forgetF FZ).obj v) d ≫
          ((pe.e.inverse.map (pe.γ.inv.app v) ≫
            pe.e.unitIso.inv.app ((forgetF FZ').obj v)) ▷ c) := by
      have hright : ((pe.e.inverse.map (pe.γ.inv.app v) ≫
              pe.e.unitIso.inv.app ((forgetF FZ').obj v)) ⊗ₘ pe.e.unitIso.inv.app c) =
          (pe.e.inverse.obj ((forgetF FZ).obj v) ◁ pe.e.inverse.map (pe.e.counitIso.hom.app d)) ≫
            ((pe.e.inverse.map (pe.γ.inv.app v) ≫
              pe.e.unitIso.inv.app ((forgetF FZ').obj v)) ▷ c) := by
        rw [hcu, tensorHom_def']; rfl
      rw [hright]
      slice_lhs 4 5 => rw [Functor.OplaxMonoidal.δ_natural_right]
      slice_lhs 3 4 => rw [← pe.e.inverse.map_comp, ← hnat, pe.e.inverse.map_comp]
      simp only [Category.assoc]
      rw [← cancel_epi (pe.e.unitIso.hom.app (c ⊗ (forgetF FZ').obj v)),
        Iso.hom_inv_id_app_assoc,
        pe.e.unitIso_hom_app_tensor_comp_inverse_map_δ_functor_assoc]
      slice_lhs 2 3 => rw [← Functor.LaxMonoidal.μ_natural_right]
      slice_lhs 3 4 => rw [← Functor.LaxMonoidal.μ_natural_left]
      have hwhisk : (pe.e.unitIso.hom.app c ⊗ₘ pe.e.unitIso.hom.app ((forgetF FZ').obj v)) ≫
            (pe.e.inverse.obj (pe.e.functor.obj c) ◁ pe.e.inverse.map (pe.γ.hom.app v)) ≫
            (pe.e.inverse.map (pe.e.counitIso.hom.app d) ▷
              pe.e.inverse.obj ((forgetF FZ).obj v)) =
          c ◁ (pe.e.unitIso.hom.app ((forgetF FZ').obj v) ≫
            pe.e.inverse.map (pe.γ.hom.app v)) := by
        rw [tensorHom_def'_assoc]; dsimp only [Functor.comp_obj]
        slice_lhs 2 3 => rw [← whisker_exchange]
        simp only [Category.assoc, Functor.id_obj]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight, hcu,
          Iso.hom_inv_id_app]; dsimp only [Functor.id_obj]
        rw [id_whiskerRight, Category.comp_id]
      slice_lhs 1 3 => rw [hwhisk]
      simp only [Category.assoc, Functor.id_obj]
    have hcancel := (cancel_epi (pe.e.unitIso.inv.app (c ⊗ (forgetF FZ').obj v))).mp
      (hL.symm.trans (hstep.trans hR))
    have hmid : (c ◁ (pe.e.inverse.map (pe.γ.inv.app v) ≫
            pe.e.unitIso.inv.app ((forgetF FZ').obj v))) ≫
          (c ◁ (pe.e.unitIso.hom.app ((forgetF FZ').obj v) ≫
            pe.e.inverse.map (pe.γ.hom.app v))) =
        𝟙 (c ⊗ pe.e.inverse.obj ((forgetF FZ).obj v)) := by
      rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_app_assoc,
        ← pe.e.inverse.map_comp, Iso.inv_hom_id_app, pe.e.inverse.map_id,
        MonoidalCategory.whiskerLeft_id]
    have hfin := congrArg (Functor.OplaxMonoidal.δ pe.e.inverse d ((forgetF FZ).obj v) ≫
      (c ◁ (pe.e.inverse.map (pe.γ.inv.app v) ≫
        pe.e.unitIso.inv.app ((forgetF FZ').obj v))) ≫ ·) hcancel
    rw [reassoc_of% hmid, Functor.Monoidal.δ_μ_assoc] at hfin
    exact hfin.symm

private noncomputable def pairObjIsoSymm (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) (b : QuotCat adj) :
    (pairObj adj adj' (localSymm pe) b).to ≅ pe.e.inverse.obj b.to :=
  pairObjIso adj adj' (localSymm pe) b

private lemma pairHomMap_eval_localSymm (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) (a b : QuotCat adj) :
    ((pairObj adj adj' (localSymm pe) a).to ◁
        (forgetF FZ').map (pairHomMap adj adj' (localSymm pe) a b)) ≫
        quotEvalMor adj' (pairObj adj adj' (localSymm pe) a)
          (pairObj adj adj' (localSymm pe) b) =
      ((pairObjIsoSymm adj' adj pe a).hom ▷ (forgetF FZ').obj (a ⟶[V] b)) ≫
        (pe.e.inverse.obj a.to ◁
          (pe.e.unitIso.hom.app ((forgetF FZ').obj (a ⟶[V] b)) ≫
            pe.e.inverse.map (pe.γ.hom.app (a ⟶[V] b)))) ≫
        Functor.LaxMonoidal.μ pe.e.inverse a.to ((forgetF FZ).obj (a ⟶[V] b)) ≫
        pe.e.inverse.map (quotEvalMor adj a b) ≫
        (pairObjIsoSymm adj' adj pe b).inv :=
  pairHomMap_eval adj adj' (localSymm pe) a b

private lemma pairHomMap_eval_comp_localSymm (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) {a b : QuotCat adj} {v : V} (f : v ⟶ (a ⟶[V] b)) :
    ((pairObj adj adj' (localSymm pe) a).to ◁
        (forgetF FZ').map (f ≫ pairHomMap adj adj' (localSymm pe) a b)) ≫
        quotEvalMor adj' (pairObj adj adj' (localSymm pe) a)
          (pairObj adj adj' (localSymm pe) b) =
      ((pairObjIsoSymm adj' adj pe a).hom ▷ (forgetF FZ').obj v) ≫
        (pe.e.inverse.obj a.to ◁
          (pe.e.unitIso.hom.app ((forgetF FZ').obj v) ≫
            pe.e.inverse.map (pe.γ.hom.app v))) ≫
        Functor.LaxMonoidal.μ pe.e.inverse a.to ((forgetF FZ).obj v) ≫
        pe.e.inverse.map ((a.to ◁ (forgetF FZ).map f) ≫ quotEvalMor adj a b) ≫
        (pairObjIsoSymm adj' adj pe b).inv :=
  pairHomMap_eval_comp adj adj' (localSymm pe) f

private lemma pairHomMap_ofTHom_localSymm (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) {a b : QuotCat adj} (f : a.to ⟶ b.to) :
    ofTHom adj f ≫ pairHomMap adj adj' (localSymm pe) a b =
      ofTHom adj' (a := pairObj adj adj' (localSymm pe) a)
        (b := pairObj adj adj' (localSymm pe) b)
        ((pairObjIsoSymm adj' adj pe a).hom ≫ pe.e.inverse.map f ≫
          (pairObjIsoSymm adj' adj pe b).inv) :=
  pairHomMap_ofTHom adj adj' (localSymm pe) f

private lemma pairTensorator_localSymm_hom_of (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) (a b : QuotCat adj) :
    (pairTensorator adj adj' (localSymm pe) a b).hom =
      ofTHom adj' (a := pairObj adj adj' (localSymm pe) (QuotCat.of (a.to ⊗ b.to)))
        (b := QuotCat.of ((pairObj adj adj' (localSymm pe) a).to ⊗
          (pairObj adj adj' (localSymm pe) b).to))
        ((pairObjIsoSymm adj' adj pe (QuotCat.of (a.to ⊗ b.to))).hom ≫
          Functor.OplaxMonoidal.δ pe.e.inverse a.to b.to ≫
          ((pairObjIsoSymm adj' adj pe a).inv ⊗ₘ (pairObjIsoSymm adj' adj pe b).inv)) := rfl

private noncomputable def pairUnitIsoT (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) (a : QuotCat adj') :
    a.to ≅ (pairObj adj adj' (localSymm pe) (pairObj adj' adj pe a)).to :=
  pe.e.unitIso.app a.to ≪≫
    pe.e.inverse.mapIso (pairObjIso adj' adj pe a).symm ≪≫
    (pairObjIsoSymm adj' adj pe (pairObj adj' adj pe a)).symm

private noncomputable def pairCounitIsoT (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) (b : QuotCat adj) :
    (pairObj adj' adj pe (pairObj adj adj' (localSymm pe) b)).to ≅ b.to :=
  pairObjIso adj' adj pe (pairObj adj adj' (localSymm pe) b) ≪≫
    pe.e.functor.mapIso (pairObjIsoSymm adj' adj pe b) ≪≫
    pe.e.counitIso.app b.to

private lemma pairEquiv_unitNat (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) (a b : QuotCat adj') :
    (β_ (𝟙_ V) (a ⟶[V] b)).hom ≫
        (𝟙 (a ⟶[V] b) ⊗ₘ (unitGradedIsoOfIso adj' (pairUnitIsoT adj' adj pe b)).hom) ≫
        eComp V a b (pairObj adj adj' (localSymm pe) (pairObj adj' adj pe b)) =
      ((unitGradedIsoOfIso adj' (pairUnitIsoT adj' adj pe a)).hom ⊗ₘ
          (pairHomMap adj' adj pe a b ≫
            pairHomMap adj adj' (localSymm pe) (pairObj adj' adj pe a)
              (pairObj adj' adj pe b))) ≫
        eComp V a (pairObj adj adj' (localSymm pe) (pairObj adj' adj pe a))
          (pairObj adj adj' (localSymm pe) (pairObj adj' adj pe b)) := by
  refine (unitGradedNat_iff_ePostComp_ePreComp
    (F := EnrichedFunctor.id V (QuotCat adj'))
    (G := EnrichedFunctor.comp V (pairEnrichedFunctor adj' adj pe)
      (pairEnrichedFunctor adj adj' (localSymm pe))) _ _).mpr ?_
  dsimp only [EnrichedFunctor.id, EnrichedFunctor.comp, pairEnrichedFunctor, unitGradedIsoOfIso]
  apply quotHom_ext_of_mate adj' a (pairObj adj adj' (localSymm pe) (pairObj adj' adj pe b))
  rw [quot_ePostComp_ofTHom_mate, quot_ePreComp_ofTHom_mate,
    pairHomMap_eval_comp_localSymm, pairHomMap_eval]
  dsimp only [pairUnitIsoT, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  simp only [CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    pe.e.inverse.map_comp, Category.assoc]
  symm
  simp only [comp_whiskerRight, Category.assoc]
  slice_lhs 3 4 => rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
  rw [Category.id_comp]
  slice_lhs 2 3 => rw [← whisker_exchange]
  simp only [Category.assoc]
  slice_lhs 3 5 =>
    rw [Functor.LaxMonoidal.μ_natural_left_assoc, ← pe.e.inverse.map_comp,
      ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, pe.e.inverse.map_id,
      Category.comp_id]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  dsimp only [Functor.comp_obj]
  slice_lhs 3 5 =>
    rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← pe.e.inverse.map_comp,
      ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_app]
    dsimp only [Functor.comp_obj]
    simp only [MonoidalCategory.whiskerLeft_id, pe.e.inverse.map_id, Category.comp_id]
  simp only [Category.assoc]
  slice_lhs 1 2 => rw [← tensorHom_def]
  have hμ : ((pe.e.unitIso.app a.to).hom ⊗ₘ
          pe.e.unitIso.hom.app ((forgetF FZ').obj (a ⟶[V] b))) ≫
        Functor.LaxMonoidal.μ pe.e.inverse (pe.e.functor.obj a.to)
          (pe.e.functor.obj ((forgetF FZ').obj (a ⟶[V] b))) ≫
        pe.e.inverse.map (Functor.LaxMonoidal.μ pe.e.functor a.to ((forgetF FZ').obj (a ⟶[V] b))) =
      pe.e.unitIso.hom.app (a.to ⊗ (forgetF FZ').obj (a ⟶[V] b)) := by
    change (pe.e.unitIso.hom.app a.to ⊗ₘ _) ≫ _ = _
    rw [← reassoc_of% (pe.e.unitIso_hom_app_tensor_comp_inverse_map_δ_functor a.to
      ((forgetF FZ').obj (a ⟶[V] b))), ← pe.e.inverse.map_comp, Functor.Monoidal.δ_μ,
      pe.e.inverse.map_id, Category.comp_id]
  slice_lhs 1 3 => rw [hμ]
  have hunit : pe.e.unitIso.hom.app (a.to ⊗ (forgetF FZ').obj (a ⟶[V] b)) ≫
        pe.e.inverse.map (pe.e.functor.map (quotEvalMor adj' a b)) =
      quotEvalMor adj' a b ≫ (pe.e.unitIso.app b.to).hom :=
    (pe.e.unitIso.hom.naturality (quotEvalMor adj' a b)).symm
  slice_lhs 1 2 => rw [hunit]
  simp only [Category.assoc]

private lemma pairEquiv_counitNat (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) (a b : QuotCat adj) :
    (β_ (𝟙_ V) (a ⟶[V] b)).hom ≫
        ((pairHomMap adj adj' (localSymm pe) a b ≫
            pairHomMap adj' adj pe (pairObj adj adj' (localSymm pe) a)
              (pairObj adj adj' (localSymm pe) b)) ⊗ₘ
          (unitGradedIsoOfIso adj (pairCounitIsoT adj' adj pe b)).hom) ≫
        eComp V (pairObj adj' adj pe (pairObj adj adj' (localSymm pe) a))
          (pairObj adj' adj pe (pairObj adj adj' (localSymm pe) b)) b =
      ((unitGradedIsoOfIso adj (pairCounitIsoT adj' adj pe a)).hom ⊗ₘ 𝟙 (a ⟶[V] b)) ≫
        eComp V (pairObj adj' adj pe (pairObj adj adj' (localSymm pe) a)) a b := by
  refine (unitGradedNat_iff_ePostComp_ePreComp
    (F := EnrichedFunctor.comp V (pairEnrichedFunctor adj adj' (localSymm pe))
      (pairEnrichedFunctor adj' adj pe))
    (G := EnrichedFunctor.id V (QuotCat adj)) _ _).mpr ?_
  dsimp only [EnrichedFunctor.id, EnrichedFunctor.comp, pairEnrichedFunctor, unitGradedIsoOfIso]
  apply quotHom_ext_of_mate adj (pairObj adj' adj pe (pairObj adj adj' (localSymm pe) a)) b
  rw [quot_ePostComp_ofTHom_mate, quot_ePreComp_ofTHom_mate,
    pairHomMap_eval_comp, pairHomMap_eval_localSymm]
  dsimp only [pairCounitIsoT, Iso.trans_hom, Functor.mapIso_hom]
  simp only [CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    pe.e.functor.map_comp, Category.assoc]
  slice_lhs 9 10 => rw [Iso.inv_hom_id]
  simp only [Category.id_comp]
  slice_lhs 8 9 => rw [← pe.e.functor.map_comp, Iso.inv_hom_id, pe.e.functor.map_id]
  simp only [Category.id_comp, comp_whiskerRight, Category.assoc]
  congr 1
  have h1 : (pe.e.functor.obj (pairObj adj adj' (localSymm pe) a).to ◁ pe.γ.inv.app (a ⟶[V] b)) ≫
        Functor.LaxMonoidal.μ pe.e.functor (pairObj adj adj' (localSymm pe) a).to
          ((forgetF FZ').obj (a ⟶[V] b)) ≫
        pe.e.functor.map ((pairObjIsoSymm adj' adj pe a).hom ▷
          (forgetF FZ').obj (a ⟶[V] b)) =
      (pe.e.functor.map (pairObjIsoSymm adj' adj pe a).hom ▷
          (forgetF FZ).obj (a ⟶[V] b)) ≫
        (pe.e.functor.obj (pe.e.inverse.obj a.to) ◁ pe.γ.inv.app (a ⟶[V] b)) ≫
        Functor.LaxMonoidal.μ pe.e.functor (pe.e.inverse.obj a.to)
          ((forgetF FZ').obj (a ⟶[V] b)) := by
    rw [← Functor.LaxMonoidal.μ_natural_left]
    change (_ ◁ pe.γ.inv.app (a ⟶[V] b)) ≫
      (pe.e.functor.map _ ▷ (forgetF FZ' ⋙ pe.e.functor).obj (a ⟶[V] b)) ≫ _ = _
    rw [whisker_exchange_assoc]
  slice_lhs 1 3 => rw [h1]
  simp only [Category.assoc]
  congr 1
  have htri : pe.γ.inv.app (a ⟶[V] b) ≫
        pe.e.functor.map (pe.e.unitIso.hom.app ((forgetF FZ').obj (a ⟶[V] b))) ≫
        pe.e.functor.map (pe.e.inverse.map (pe.γ.hom.app (a ⟶[V] b))) =
      pe.e.counitIso.inv.app ((forgetF FZ).obj (a ⟶[V] b)) := by
    have hcu : pe.e.functor.map (pe.e.unitIso.hom.app ((forgetF FZ').obj (a ⟶[V] b))) =
        pe.e.counitIso.inv.app (pe.e.functor.obj ((forgetF FZ').obj (a ⟶[V] b))) := by
      rw [← cancel_mono (pe.e.counitIso.hom.app _), Iso.inv_hom_id_app]
      exact pe.e.functor_unit_comp _
    have hnat := pe.e.counitIso.inv.naturality (pe.γ.hom.app (a ⟶[V] b))
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_map] at hnat
    rw [hcu, ← hnat, Iso.inv_hom_id_app_assoc]
  slice_lhs 2 3 => rw [← Functor.LaxMonoidal.μ_natural_right]
  simp only [Category.assoc]
  slice_lhs 1 2 => rw [← MonoidalCategory.whiskerLeft_comp, pe.e.functor.map_comp, htri]
  simp only [Category.assoc]
  have hcounit : pe.e.functor.map (pe.e.inverse.map (quotEvalMor adj a b)) ≫
        (pe.e.counitIso.app b.to).hom =
      pe.e.counitIso.hom.app (a.to ⊗ (forgetF FZ).obj (a ⟶[V] b)) ≫ quotEvalMor adj a b :=
    pe.e.counitIso.hom.naturality (quotEvalMor adj a b)
  slice_lhs 4 5 => rw [hcounit]
  slice_lhs 3 4 => rw [pe.e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor]
  simp only [Category.assoc]
  slice_lhs 2 3 => rw [Functor.Monoidal.μ_δ]
  rw [Category.id_comp, tensorHom_def'_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.inv_hom_id_app]
  simp only [Functor.id_obj, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rfl

private lemma pairEquiv_unitCompat (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) (a b : QuotCat adj') :
    (λ_ (𝟙_ V)).inv ≫ gradedComp V (eId V (vTensor V a b))
        ((λ_ (𝟙_ V)).inv ≫ gradedTensor V
          (unitGradedIsoOfIso adj' (pairUnitIsoT adj' adj pe a)).hom
          (unitGradedIsoOfIso adj' (pairUnitIsoT adj' adj pe b)).hom) =
      (λ_ (𝟙_ V)).inv ≫ gradedComp V
        (unitGradedIsoOfIso adj' (pairUnitIsoT adj' adj pe (vTensor V a b))).hom
        ((λ_ (𝟙_ V)).inv ≫ gradedComp V
          ((pairTensorator adj' adj pe a b).hom ≫
            pairHomMap adj adj' (localSymm pe) _ _)
          (pairTensorator adj adj' (localSymm pe) (pairObj adj' adj pe a)
            (pairObj adj' adj pe b)).hom) := by
  dsimp only [unitGradedIsoOfIso]
  rw [← ofTHom_id adj', gradedTensor_ofTHom_of]
  simp only [quot_vTensor_eq]
  rw [pairTensorator_hom_of, pairTensorator_localSymm_hom_of, pairHomMap_ofTHom_localSymm,
    gradedComp_ofTHom, gradedComp_ofTHom, gradedComp_ofTHom]
  congr 1
  simp only [pairUnitIsoT, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.id_comp, pe.e.inverse.map_comp, Category.assoc]
  symm
  rw [Iso.inv_hom_id_assoc]
  slice_lhs 2 3 => rw [← pe.e.inverse.map_comp, Iso.inv_hom_id, pe.e.inverse.map_id]
  simp only [Category.assoc]
  dsimp only [Functor.comp_obj]
  rw [Category.id_comp, Iso.inv_hom_id_assoc]
  have hunit_δ : (pe.e.unitIso.app (a.to ⊗ b.to)).hom ≫
        pe.e.inverse.map (Functor.OplaxMonoidal.δ pe.e.functor a.to b.to) =
      ((pe.e.unitIso.app a.to).hom ⊗ₘ (pe.e.unitIso.app b.to).hom) ≫
        Functor.LaxMonoidal.μ pe.e.inverse (pe.e.functor.obj a.to) (pe.e.functor.obj b.to) :=
    pe.e.unitIso_hom_app_tensor_comp_inverse_map_δ_functor a.to b.to
  rw [reassoc_of% hunit_δ]
  slice_lhs 3 4 => rw [← Functor.OplaxMonoidal.δ_natural]
  simp only [Category.assoc]
  slice_lhs 2 3 => rw [Functor.Monoidal.μ_δ]
  simp only [Category.id_comp, tensorHom_comp_tensorHom]

private lemma pairEquiv_counitCompat (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) (a b : QuotCat adj) :
    (λ_ (𝟙_ V)).inv ≫ gradedComp V
        ((λ_ (𝟙_ V)).inv ≫ gradedComp V
          ((pairTensorator adj adj' (localSymm pe) a b).hom ≫
            pairHomMap adj' adj pe _ _)
          (pairTensorator adj' adj pe (pairObj adj adj' (localSymm pe) a)
            (pairObj adj adj' (localSymm pe) b)).hom)
        ((λ_ (𝟙_ V)).inv ≫ gradedTensor V
          (unitGradedIsoOfIso adj (pairCounitIsoT adj' adj pe a)).hom
          (unitGradedIsoOfIso adj (pairCounitIsoT adj' adj pe b)).hom) =
      (λ_ (𝟙_ V)).inv ≫ gradedComp V
        (unitGradedIsoOfIso adj (pairCounitIsoT adj' adj pe (vTensor V a b))).hom
        (eId V (vTensor V a b)) := by
  dsimp only [unitGradedIsoOfIso]
  rw [← ofTHom_id adj, gradedTensor_ofTHom_of]
  simp only [quot_vTensor_eq]
  rw [pairTensorator_localSymm_hom_of, pairTensorator_hom_of, pairHomMap_ofTHom,
    gradedComp_ofTHom, gradedComp_ofTHom, gradedComp_ofTHom]
  congr 1
  simp only [pairCounitIsoT, Iso.trans_hom, Functor.mapIso_hom,
    Category.comp_id, pe.e.functor.map_comp, Category.assoc]
  rw [Iso.inv_hom_id_assoc]
  congr 2
  rw [tensorHom_comp_tensorHom, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc,
    ← tensorHom_comp_tensorHom (pe.e.functor.map _) (pe.e.functor.map _)
      (pe.e.counitIso.app a.to).hom (pe.e.counitIso.app b.to).hom,
    ← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom_assoc,
    ← pe.e.functor.map_comp, Iso.inv_hom_id, pe.e.functor.map_id,
    ← pe.e.functor.map_comp, Iso.inv_hom_id, pe.e.functor.map_id,
    id_tensorHom_id, Category.id_comp]
  change _ ≫ _ ≫ (pe.e.counitIso.hom.app a.to ⊗ₘ pe.e.counitIso.hom.app b.to) =
    pe.e.counitIso.hom.app (a.to ⊗ b.to)
  rw [← pe.e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor a.to b.to,
    ← pe.e.functor.map_comp_assoc, Functor.Monoidal.δ_μ, pe.e.functor.map_id, Category.id_comp]

/-- Any `PairEquivalence FZ' FZ` between rigid strict monoidal categories equipped with braided
oplax monoidal functors into their reversed Drinfeld centers admitting right adjoints induces a
$\mathcal{V}$-monoidal equivalence `VMonoidalEquivalence V (QuotCat adj') (QuotCat adj)`. -/
noncomputable def pairEquivToQuotEquiv (adj' : forgetF FZ' ⊣ R')
    (adj : forgetF FZ ⊣ R) (pe : PairEquivalence FZ' FZ) :
    VMonoidalEquivalence V (QuotCat adj') (QuotCat adj) :=
  VMonoidalEquivalence.ofIsoInverse
    (pairEquivToQuotFunctor adj' adj pe)
    (pairEquivToQuotFunctor adj adj' (localSymm pe))
    (fun a ↦ unitGradedIsoOfIso adj' (pairUnitIsoT adj' adj pe a))
    (pairEquiv_unitNat adj' adj pe)
    (pairEquiv_unitCompat adj' adj pe)
    (fun b ↦ unitGradedIsoOfIso adj (pairCounitIsoT adj' adj pe b))
    (pairEquiv_counitNat adj' adj pe)
    (pairEquiv_counitCompat adj' adj pe)

@[simp]
theorem pairEquivToQuotEquiv_functor (adj' : forgetF FZ' ⊣ R') (adj : forgetF FZ ⊣ R)
    (pe : PairEquivalence FZ' FZ) :
    (pairEquivToQuotEquiv adj' adj pe).functor = pairEquivToQuotFunctor adj' adj pe := by
  rfl

end FunctorConstruction

end Papers.arxiv_1701_00567
