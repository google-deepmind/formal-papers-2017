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

public import Papers.arxiv_1701_00567.EnrichingFromOplax

/-!
# Sections 6.3–6.5: $\mathcal{V}$-Monoidal and Rigid Structure on $\mathcal{T} \dslash \mathcal{F}$

Formalizes Sections 6.3–6.4 and Lemma 6.10 of Section 6.5 (`enriched.tex:2997-3202`) of Morrison
and Penneys (`arXiv:1701.00567v1`) under standard Lean axioms, without assuming
`[IsIso (Functor.OplaxMonoidal.η FZ)]`.

## Main declarations

- `Papers.arxiv_1701_00567.quotTensorHom` and `Papers.arxiv_1701_00567.quotTensorHom_eval`:
  the tensor product morphism on hom-objects of `QuotCat adj` and its evaluation formula
  (Lemma 6.8).
- `Papers.arxiv_1701_00567.quot_left_unitality`,
  `Papers.arxiv_1701_00567.quot_right_unitality`, `Papers.arxiv_1701_00567.quot_tensor_id`,
  `Papers.arxiv_1701_00567.quot_tensor_assoc_hom`,
  `Papers.arxiv_1701_00567.quot_braided_interchange`: the $\mathcal{V}$-monoidal axioms and
  braided interchange law for `QuotCat adj`.
- `Papers.arxiv_1701_00567.instVMonoidalCategoryQuotCat`: the `VMonoidalCategory V (QuotCat adj)`
  instance, together with `quot_vUnit_eq`, `quot_vTensor_eq`, and `quot_eTensorHom_eq`.
- `Papers.arxiv_1701_00567.ofTHom` and its functoriality lemmas (`ofTHom_eval`, `ofTHom_id`,
  `ofTHom_comp`, `ofTHom_tensor`, `ofTHom_comp_eHomCast`, `ofTHom_eqToHom`).
- `Papers.arxiv_1701_00567.quotLeftExactPairing`,
  `Papers.arxiv_1701_00567.quotRightExactPairing`,
  `Papers.arxiv_1701_00567.instLeftRigidVMonoidalQuotCat`,
  `Papers.arxiv_1701_00567.instRightRigidVMonoidalQuotCat`,
  `Papers.arxiv_1701_00567.instRigidVMonoidalQuotCat`,
  `Papers.arxiv_1701_00567.quot_leftDual_eq`, `Papers.arxiv_1701_00567.quot_rightDual_eq`,
  `Papers.arxiv_1701_00567.quot_leftDual_vTensor`, and
  `Papers.arxiv_1701_00567.quot_rightDual_vTensor`: rigidity (Lemma 6.10) and tensor
  dual identities for `QuotCat adj`.

## Source correspondence

- `enriched.tex`, Sections 6.3–6.5 through Lemma 6.10
  (`lines 2997–3202`, `arXiv:1701.00567v1`).

## Formalization notes

All constructions and proofs in Sections 6.3–6.5 (through Lemma 6.10) work
without assuming `[IsIso (Functor.OplaxMonoidal.η FZ)]`.
-/

public section

namespace Papers.arxiv_1701_00567

open CategoryTheory MonoidalCategory BraidedCategory

universe w w' v u₁

/-! ### 1. Tensor Product on `QuotCat` Hom-Objects -/

section QuotTensorDef

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
variable {T : Type u₁} [Category.{w'} T] [MonoidalCategory T] [RigidCategory T]
variable {R : T ⥤ V} {FZ : V ⥤ RevCenter T}

/-- Tensor product morphism $(-\otimes_{\mathcal{T}\dslash\mathcal{F}}-)$ on hom-objects of
`QuotCat adj` (`enriched.tex:3019-3042`), defined as the mate under
`quotAdj adj (QuotCat.of (a.to ⊗ b.to))` using `Functor.OplaxMonoidal.δ (forgetF FZ)` and
`centerHalfBraiding FZ b.to _`. -/
noncomputable def quotTensorHom [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R)
    (a b c d : QuotCat adj) :
    (a ⟶[V] c) ⊗ (b ⟶[V] d) ⟶
      (QuotCat.of (adj := adj) (a.to ⊗ b.to) ⟶[V] QuotCat.of (adj := adj) (c.to ⊗ d.to)) :=
  (quotAdj adj (QuotCat.of (a.to ⊗ b.to))).homEquiv ((a ⟶[V] c) ⊗ (b ⟶[V] d)) (c.to ⊗ d.to)
    (((a.to ⊗ b.to) ◁ Functor.OplaxMonoidal.δ (forgetF FZ) (a ⟶[V] c) (b ⟶[V] d)) ≫
      (α_ a.to b.to ((forgetF FZ).obj (a ⟶[V] c) ⊗ (forgetF FZ).obj (b ⟶[V] d))).hom ≫
      (a.to ◁ (α_ b.to ((forgetF FZ).obj (a ⟶[V] c)) ((forgetF FZ).obj (b ⟶[V] d))).inv) ≫
      (a.to ◁ ((centerHalfBraiding FZ b.to (a ⟶[V] c)).hom ▷ (forgetF FZ).obj (b ⟶[V] d))) ≫
      (a.to ◁ (α_ ((forgetF FZ).obj (a ⟶[V] c)) b.to ((forgetF FZ).obj (b ⟶[V] d))).hom) ≫
      (α_ a.to ((forgetF FZ).obj (a ⟶[V] c)) (b.to ⊗ (forgetF FZ).obj (b ⟶[V] d))).inv ≫
      (quotEvalMor adj a c ⊗ₘ quotEvalMor adj b d))

theorem quotTensorHom_def [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R) (a b c d : QuotCat adj) :
    quotTensorHom adj a b c d = (quotAdj adj (QuotCat.of (a.to ⊗ b.to))).homEquiv
      ((a ⟶[V] c) ⊗ (b ⟶[V] d)) (c.to ⊗ d.to)
      (((a.to ⊗ b.to) ◁ Functor.OplaxMonoidal.δ (forgetF FZ) (a ⟶[V] c) (b ⟶[V] d)) ≫
        (α_ a.to b.to ((forgetF FZ).obj (a ⟶[V] c) ⊗ (forgetF FZ).obj (b ⟶[V] d))).hom ≫
        (a.to ◁ (α_ b.to ((forgetF FZ).obj (a ⟶[V] c)) ((forgetF FZ).obj (b ⟶[V] d))).inv) ≫
        (a.to ◁ ((centerHalfBraiding FZ b.to (a ⟶[V] c)).hom ▷ (forgetF FZ).obj (b ⟶[V] d))) ≫
        (a.to ◁ (α_ ((forgetF FZ).obj (a ⟶[V] c)) b.to ((forgetF FZ).obj (b ⟶[V] d))).hom) ≫
        (α_ a.to ((forgetF FZ).obj (a ⟶[V] c)) (b.to ⊗ (forgetF FZ).obj (b ⟶[V] d))).inv ≫
        (quotEvalMor adj a c ⊗ₘ quotEvalMor adj b d)) := by rfl

/-- Lemma 6.8 (`enriched.tex:3047-3049`): compatibility of
`quotTensorHom` with `quotEvalMor`. -/
@[reassoc]
theorem quotTensorHom_eval [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R) (a b c d : QuotCat adj) :
    ((a.to ⊗ b.to) ◁ (forgetF FZ).map (quotTensorHom adj a b c d)) ≫
        quotEvalMor adj (QuotCat.of (a.to ⊗ b.to)) (QuotCat.of (c.to ⊗ d.to)) =
      ((a.to ⊗ b.to) ◁ Functor.OplaxMonoidal.δ (forgetF FZ) (a ⟶[V] c) (b ⟶[V] d)) ≫
        (α_ a.to b.to ((forgetF FZ).obj (a ⟶[V] c) ⊗ (forgetF FZ).obj (b ⟶[V] d))).hom ≫
        (a.to ◁ (α_ b.to ((forgetF FZ).obj (a ⟶[V] c)) ((forgetF FZ).obj (b ⟶[V] d))).inv) ≫
        (a.to ◁ ((centerHalfBraiding FZ b.to (a ⟶[V] c)).hom ▷ (forgetF FZ).obj (b ⟶[V] d))) ≫
        (a.to ◁ (α_ ((forgetF FZ).obj (a ⟶[V] c)) b.to ((forgetF FZ).obj (b ⟶[V] d))).hom) ≫
        (α_ a.to ((forgetF FZ).obj (a ⟶[V] c)) (b.to ⊗ (forgetF FZ).obj (b ⟶[V] d))).inv ≫
        (quotEvalMor adj a c ⊗ₘ quotEvalMor adj b d) := by
  rw [← quotAdj_homEquiv_symm_eq (adj := adj)
      (QuotCat.of (a.to ⊗ b.to)) (QuotCat.of (c.to ⊗ d.to)), quotTensorHom_def]
  exact ((quotAdj adj (QuotCat.of (a.to ⊗ b.to))).homEquiv _ _).symm_apply_apply _

private lemma quotEvalMor_cast [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R)
    {x x' y y' : QuotCat adj} (ha : x = x') (hb : y = y') :
    (x'.to ◁ (forgetF FZ).map
        (eqToHom (congrArg₂ (EnrichedCategory.Hom (V := V)) ha hb))) ≫ quotEvalMor adj x' y' =
      (eqToHom (congrArg QuotCat.to ha.symm) ▷ (forgetF FZ).obj (x ⟶[V] y)) ≫
        quotEvalMor adj x y ≫ eqToHom (congrArg QuotCat.to hb) := by
  subst ha hb
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id,
    id_whiskerRight, Category.id_comp, Category.comp_id]

omit [RigidCategory T] in
private lemma quotHalfBraid_whisker_right {A B U V₀ V₁ : T}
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
private lemma quotHalfBraid_whisker_left {A B U₀ U₁ V : T} {f : U₀ ⟶ U₁}
    (h₁ : B ⊗ U₀ ⟶ U₀ ⊗ B) (h₂ : B ⊗ U₁ ⟶ U₁ ⊗ B) (hf : (B ◁ f) ≫ h₂ = h₁ ≫ (f ▷ B)) :
    ((A ⊗ B) ◁ (f ▷ V)) ≫ (α_ A B (U₁ ⊗ V)).hom ≫ (A ◁ (α_ B U₁ V).inv) ≫
        (A ◁ (h₂ ▷ V)) ≫ (A ◁ (α_ U₁ B V).hom) ≫ (α_ A U₁ (B ⊗ V)).inv =
      (α_ A B (U₀ ⊗ V)).hom ≫ (A ◁ (α_ B U₀ V).inv) ≫ (A ◁ (h₁ ▷ V)) ≫
        (A ◁ (α_ U₀ B V).hom) ≫ (α_ A U₀ (B ⊗ V)).inv ≫ ((A ◁ f) ▷ (B ⊗ V)) := by
  slice_lhs 1 2 => rw [associator_naturality_right]
  slice_lhs 2 3 => rw [← MonoidalCategory.whiskerLeft_comp, associator_inv_naturality_middle,
    MonoidalCategory.whiskerLeft_comp]
  slice_lhs 3 4 => rw [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight, hf,
    comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  slice_lhs 4 5 => rw [← MonoidalCategory.whiskerLeft_comp, associator_naturality_left,
    MonoidalCategory.whiskerLeft_comp]
  slice_lhs 5 6 => rw [associator_inv_naturality_middle]

private lemma quotTensorHom_mate_tensorHom [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R)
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
  rw [Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc, quotTensorHom_eval,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← Functor.OplaxMonoidal.δ_natural,
    MonoidalCategory.whiskerLeft_comp_assoc]
  congr 1; rw [tensorHom_def ((forgetF FZ).map f) ((forgetF FZ).map g),
    MonoidalCategory.whiskerLeft_comp_assoc]
  slice_lhs 2 7 => rw [← quotHalfBraid_whisker_right]
  slice_lhs 1 6 => rw [quotHalfBraid_whisker_left _ _ (centerHalfBraiding_natural_V FZ b.to f)]
  simp only [Category.assoc]; congr 5; rw [← tensorHom_def_assoc, tensorHom_comp_tensorHom]

private lemma quotComp_mate_tensorHom_local [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R)
    {a b c : QuotCat adj} {u v : V} (f : u ⟶ (a ⟶[V] b)) (g : v ⟶ (b ⟶[V] c)) :
    (a.to ◁ (forgetF FZ).map ((f ⊗ₘ g) ≫ eComp V a b c)) ≫ quotEvalMor adj a c =
      (a.to ◁ Functor.OplaxMonoidal.δ (forgetF FZ) u v) ≫
        (α_ a.to ((forgetF FZ).obj u) ((forgetF FZ).obj v)).inv ≫
        (((a.to ◁ (forgetF FZ).map f) ≫ quotEvalMor adj a b) ▷ (forgetF FZ).obj v) ≫
        (b.to ◁ (forgetF FZ).map g) ≫ quotEvalMor adj b c := by
  let f' : u ⟶ (quotRightHom R a).obj b.to := f; let g' : v ⟶ (quotRightHom R b).obj c.to := g
  change (a.to ◁ (forgetF FZ).map ((f' ⊗ₘ g') ≫ quotComp adj a b c)) ≫ quotEvalMor adj a c =
    (a.to ◁ Functor.OplaxMonoidal.δ (forgetF FZ) u v) ≫
      (α_ a.to ((forgetF FZ).obj u) ((forgetF FZ).obj v)).inv ≫
      (((a.to ◁ (forgetF FZ).map f') ≫ quotEvalMor adj a b) ▷ (forgetF FZ).obj v) ≫
      (b.to ◁ (forgetF FZ).map g') ≫ quotEvalMor adj b c
  rw [Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc, quotComp_eval,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← Functor.OplaxMonoidal.δ_natural,
    MonoidalCategory.whiskerLeft_comp_assoc]
  congr 1; rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc]
  congr 1; (slice_lhs 2 3 => rw [whisker_exchange]); simp only [Category.assoc, comp_whiskerRight]

omit [RigidCategory T] in
private lemma quot_tensor_id_mate [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R)
    (a b : QuotCat adj) :
    ((a.to ⊗ b.to) ◁ (forgetF FZ).map (λ_ (𝟙_ V)).inv) ≫
        ((a.to ⊗ b.to) ◁ Functor.OplaxMonoidal.δ (forgetF FZ) (𝟙_ V) (𝟙_ V)) ≫
        (α_ a.to b.to ((forgetF FZ).obj (𝟙_ V) ⊗ (forgetF FZ).obj (𝟙_ V))).hom ≫
        (a.to ◁ (α_ b.to ((forgetF FZ).obj (𝟙_ V)) ((forgetF FZ).obj (𝟙_ V))).inv) ≫
        (a.to ◁ ((centerHalfBraiding FZ b.to (𝟙_ V)).hom ▷ (forgetF FZ).obj (𝟙_ V))) ≫
        (a.to ◁ (α_ ((forgetF FZ).obj (𝟙_ V)) b.to ((forgetF FZ).obj (𝟙_ V))).hom) ≫
        (α_ a.to ((forgetF FZ).obj (𝟙_ V)) (b.to ⊗ (forgetF FZ).obj (𝟙_ V))).inv ≫
        (((a.to ◁ Functor.OplaxMonoidal.η (forgetF FZ)) ≫ (ρ_ a.to).hom) ⊗ₘ
          ((b.to ◁ Functor.OplaxMonoidal.η (forgetF FZ)) ≫ (ρ_ b.to).hom)) =
      ((a.to ⊗ b.to) ◁ Functor.OplaxMonoidal.η (forgetF FZ)) ≫ (ρ_ (a.to ⊗ b.to)).hom := by
  let η := Functor.OplaxMonoidal.η (forgetF FZ); let e := (centerHalfBraiding FZ b.to (𝟙_ V)).hom
  have hη : (((a.to ◁ η) ≫ (ρ_ a.to).hom) ⊗ₘ ((b.to ◁ η) ≫ (ρ_ b.to).hom)) =
      ((a.to ⊗ (forgetF FZ).obj (𝟙_ V)) ◁ (b.to ◁ η)) ≫ ((a.to ◁ η) ▷ (b.to ⊗ 𝟙_ T)) ≫
        ((ρ_ a.to).hom ▷ (b.to ⊗ 𝟙_ T)) ≫ (a.to ◁ (ρ_ b.to).hom) := by
    rw [← tensorHom_comp_tensorHom, tensorHom_def' (a.to ◁ η) (b.to ◁ η),
      tensorHom_def (ρ_ a.to).hom (ρ_ b.to).hom]; simp only [Category.assoc]
  rw [hη]
  slice_lhs 3 8 => rw [quotHalfBraid_whisker_right]
  slice_lhs 1 3 => rw [unitors_inv_equal, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, ← Functor.OplaxMonoidal.right_unitality]
  have hρ : (a.to ◁ (e ▷ 𝟙_ T)) = (a.to ◁ (ρ_ (b.to ⊗ (forgetF FZ).obj (𝟙_ V))).hom) ≫
      (a.to ◁ e) ≫ (a.to ◁ (ρ_ ((forgetF FZ).obj (𝟙_ V) ⊗ b.to)).inv) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
    congr 1; rw [← Category.assoc, Iso.eq_comp_inv, rightUnitor_naturality]
  have ha : ((a.to ⊗ b.to) ◁ (ρ_ ((forgetF FZ).obj (𝟙_ V))).inv) ≫
      (α_ a.to b.to ((forgetF FZ).obj (𝟙_ V) ⊗ 𝟙_ T)).hom ≫
      (a.to ◁ (α_ b.to ((forgetF FZ).obj (𝟙_ V)) (𝟙_ T)).inv) ≫
      (a.to ◁ (ρ_ (b.to ⊗ (forgetF FZ).obj (𝟙_ V))).hom) =
      (α_ a.to b.to ((forgetF FZ).obj (𝟙_ V))).hom := by monoidal
  have hb : (a.to ◁ (ρ_ ((forgetF FZ).obj (𝟙_ V) ⊗ b.to)).inv) ≫
      (a.to ◁ (α_ ((forgetF FZ).obj (𝟙_ V)) b.to (𝟙_ T)).hom) ≫
      (α_ a.to ((forgetF FZ).obj (𝟙_ V)) (b.to ⊗ 𝟙_ T)).inv ≫
      ((a.to ⊗ (forgetF FZ).obj (𝟙_ V)) ◁ (ρ_ b.to).hom) =
      (α_ a.to ((forgetF FZ).obj (𝟙_ V)) b.to).inv := by monoidal
  have hmid : ((a.to ⊗ b.to) ◁ (ρ_ ((forgetF FZ).obj (𝟙_ V))).inv) ≫
      (α_ a.to b.to ((forgetF FZ).obj (𝟙_ V) ⊗ 𝟙_ T)).hom ≫
      (a.to ◁ (α_ b.to ((forgetF FZ).obj (𝟙_ V)) (𝟙_ T)).inv) ≫ (a.to ◁ (e ▷ 𝟙_ T)) ≫
      (a.to ◁ (α_ ((forgetF FZ).obj (𝟙_ V)) b.to (𝟙_ T)).hom) ≫
      (α_ a.to ((forgetF FZ).obj (𝟙_ V)) (b.to ⊗ 𝟙_ T)).inv ≫ ((a.to ◁ η) ▷ (b.to ⊗ 𝟙_ T)) ≫
      ((ρ_ a.to).hom ▷ (b.to ⊗ 𝟙_ T)) ≫ (a.to ◁ (ρ_ b.to).hom) =
      (α_ a.to b.to ((forgetF FZ).obj (𝟙_ V))).hom ≫
        (a.to ◁ (e ≫ (η ▷ b.to) ≫ (λ_ b.to).hom)) := by
    slice_lhs 7 9 => rw [← comp_whiskerRight_assoc, ← whisker_exchange, comp_whiskerRight]
    rw [hρ]; simp only [Category.assoc]; slice_lhs 1 4 => rw [ha]
    (slice_lhs 3 6 => rw [hb]); slice_lhs 3 5 => rw [← associator_inv_naturality_middle_assoc,
      show (α_ a.to (𝟙_ T) b.to).inv ≫ ((ρ_ a.to).hom ▷ b.to) = a.to ◁ (λ_ b.to).hom by monoidal]
    simp only [← MonoidalCategory.whiskerLeft_comp]
  dsimp only [e] at hmid; simp only [Category.assoc]
  rw [hmid, centerHalfBraiding_η, MonoidalCategory.whiskerLeft_comp,
    ← associator_naturality_right_assoc]
  congr 1; monoidal

end QuotTensorDef

/-! ### 2. `VMonoidalCategory` Laws and Instance on `QuotCat` -/

section QuotMonoidalLaws

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
variable {T : Type u₁} [Category.{w'} T] [MonoidalCategory T] [RigidCategory T]
variable {R : T ⥤ V} {FZ : V ⥤ RevCenter T}

/-- Left unitality of `quotTensorHom` with `eId V (QuotCat.of (𝟙_ T))`. -/
@[reassoc]
theorem quot_left_unitality [IsStrictMonoidal T] [FZ.OplaxMonoidal]
    (adj : forgetF FZ ⊣ R) (a b : QuotCat adj) :
    (λ_ (a ⟶[V] b)).inv ≫ (eId V (QuotCat.of (𝟙_ T)) ▷ (a ⟶[V] b)) ≫
        quotTensorHom adj (QuotCat.of (𝟙_ T)) a (QuotCat.of (𝟙_ T)) b =
      eqToHom (by rw [IsStrictMonoidal.tensorUnit_tensorObj a.to,
        IsStrictMonoidal.tensorUnit_tensorObj b.to]) := by
  have ha : a = QuotCat.of (𝟙_ T ⊗ a.to) :=
    (QuotCat.ext (IsStrictMonoidal.tensorUnit_tensorObj a.to)).symm
  have hb : b = QuotCat.of (𝟙_ T ⊗ b.to) :=
    (QuotCat.ext (IsStrictMonoidal.tensorUnit_tensorObj b.to)).symm
  apply quotHom_ext_of_mate adj (QuotCat.of (𝟙_ T ⊗ a.to)) (QuotCat.of (𝟙_ T ⊗ b.to))
  rw [quotEvalMor_cast adj ha hb, ← tensorHom_id, Functor.map_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, QuotCat.eId_def,
    quotTensorHom_mate_tensorHom adj (quotUnit adj (QuotCat.of (𝟙_ T))) (𝟙 (a ⟶[V] b)),
    quotAdj_homEquiv_symm_quotUnit]
  simp only [QuotCat.to_of, CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]
  let η := Functor.OplaxMonoidal.η (forgetF FZ); let X := (forgetF FZ).obj (a ⟶[V] b)
  let eab : a.to ⊗ X ⟶ b.to := quotEvalMor adj a b
  have hη1 : (𝟙_ T ◁ η) ≫ (ρ_ (𝟙_ T)).hom = (λ_ ((forgetF FZ).obj (𝟙_ V))).hom ≫ η := by
    rw [← leftUnitor_naturality, unitors_equal]
  change ((𝟙_ T ⊗ a.to) ◁ (forgetF FZ).map (λ_ (a ⟶[V] b)).inv) ≫
      ((𝟙_ T ⊗ a.to) ◁ Functor.OplaxMonoidal.δ (forgetF FZ) (𝟙_ V) (a ⟶[V] b)) ≫
      (α_ (𝟙_ T) a.to ((forgetF FZ).obj (𝟙_ V) ⊗ X)).hom ≫
      (𝟙_ T ◁ (α_ a.to ((forgetF FZ).obj (𝟙_ V)) X).inv) ≫
      (𝟙_ T ◁ ((centerHalfBraiding FZ a.to (𝟙_ V)).hom ▷ X)) ≫
      (𝟙_ T ◁ (α_ ((forgetF FZ).obj (𝟙_ V)) a.to X).hom) ≫
      (α_ (𝟙_ T) ((forgetF FZ).obj (𝟙_ V)) (a.to ⊗ X)).inv ≫
      (((𝟙_ T ◁ η) ≫ (ρ_ (𝟙_ T)).hom) ⊗ₘ eab) =
    (eqToHom (congrArg QuotCat.to ha.symm) ▷ X) ≫ eab ≫ eqToHom (congrArg QuotCat.to hb)
  rw [hη1, tensorHom_def ((λ_ ((forgetF FZ).obj (𝟙_ V))).hom ≫ η) eab, comp_whiskerRight_assoc]
  have h0 : (α_ (𝟙_ T) ((forgetF FZ).obj (𝟙_ V)) (a.to ⊗ X)).inv ≫
      ((λ_ ((forgetF FZ).obj (𝟙_ V))).hom ▷ (a.to ⊗ X)) =
      (λ_ (((forgetF FZ).obj (𝟙_ V)) ⊗ (a.to ⊗ X))).hom := by monoidal
  have hlam : (α_ (𝟙_ T) ((forgetF FZ).obj (𝟙_ V)) (a.to ⊗ X)).inv ≫
      ((λ_ ((forgetF FZ).obj (𝟙_ V))).hom ▷ (a.to ⊗ X)) ≫ (η ▷ (a.to ⊗ X)) ≫ (𝟙_ T ◁ eab) =
      (𝟙_ T ◁ ((η ▷ (a.to ⊗ X)) ≫ (λ_ (a.to ⊗ X)).hom)) ≫ (𝟙_ T ◁ eab) := by
    (slice_lhs 1 2 => rw [h0]); (slice_lhs 1 2 => rw [← leftUnitor_naturality])
    slice_lhs 2 3 => rw [show (λ_ (𝟙_ T ⊗ (a.to ⊗ X))).hom = 𝟙_ T ◁ (λ_ (a.to ⊗ X)).hom by
      monoidal]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc]
  slice_lhs 7 10 => rw [hlam]
  slice_lhs 6 7 => rw [← MonoidalCategory.whiskerLeft_comp, ← associator_naturality_left_assoc,
    show (α_ (𝟙_ T) a.to X).hom ≫ (λ_ (a.to ⊗ X)).hom = (λ_ a.to).hom ▷ X by monoidal,
    MonoidalCategory.whiskerLeft_comp]
  slice_lhs 5 7 => rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
    ← comp_whiskerRight, ← comp_whiskerRight, centerHalfBraiding_η, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp]
  slice_lhs 4 6 => rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
    ← associator_inv_naturality_middle_assoc,
    show (α_ a.to (𝟙_ T) X).inv ≫ ((ρ_ a.to).hom ▷ X) = a.to ◁ (λ_ X).hom by monoidal,
    MonoidalCategory.whiskerLeft_comp]
  slice_lhs 3 4 => rw [← associator_naturality_right]
  slice_lhs 1 3 => rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
    ← Functor.OplaxMonoidal.left_unitality]
  have hmon : ((𝟙_ T ⊗ a.to) ◁ (λ_ X).inv) ≫ (α_ (𝟙_ T) a.to (𝟙_ T ⊗ X)).hom ≫
      (𝟙_ T ◁ (a.to ◁ (λ_ X).hom)) = ((λ_ a.to).hom ▷ X) ≫ (λ_ (a.to ⊗ X)).inv := by monoidal
  dsimp only [X] at hmon; simp only [Category.assoc]; slice_lhs 1 3 => rw [hmon]
  rw [Category.assoc, ← leftUnitor_inv_naturality eab,
    ← IsStrictMonoidal.leftUnitor_hom_eq, ← IsStrictMonoidal.leftUnitor_inv_eq]

/-- Right unitality of `quotTensorHom` with `eId V (QuotCat.of (𝟙_ T))`. -/
@[reassoc]
theorem quot_right_unitality [IsStrictMonoidal T] [FZ.OplaxMonoidal]
    (adj : forgetF FZ ⊣ R) (a b : QuotCat adj) :
    (ρ_ (a ⟶[V] b)).inv ≫ ((a ⟶[V] b) ◁ eId V (QuotCat.of (𝟙_ T))) ≫
        quotTensorHom adj a (QuotCat.of (𝟙_ T)) b (QuotCat.of (𝟙_ T)) =
      eqToHom (by rw [IsStrictMonoidal.tensorObj_tensorUnit a.to,
        IsStrictMonoidal.tensorObj_tensorUnit b.to]) := by
  have ha : a = QuotCat.of (a.to ⊗ 𝟙_ T) :=
    (QuotCat.ext (IsStrictMonoidal.tensorObj_tensorUnit a.to)).symm
  have hb : b = QuotCat.of (b.to ⊗ 𝟙_ T) :=
    (QuotCat.ext (IsStrictMonoidal.tensorObj_tensorUnit b.to)).symm
  apply quotHom_ext_of_mate adj (QuotCat.of (a.to ⊗ 𝟙_ T)) (QuotCat.of (b.to ⊗ 𝟙_ T))
  rw [quotEvalMor_cast adj ha hb, ← id_tensorHom (a ⟶[V] b) (eId V (QuotCat.of (𝟙_ T))),
    Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc, QuotCat.eId_def,
    quotTensorHom_mate_tensorHom adj (𝟙 (a ⟶[V] b)) (quotUnit adj (QuotCat.of (𝟙_ T))),
    quotAdj_homEquiv_symm_quotUnit]
  simp only [QuotCat.to_of, CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]
  let X := (forgetF FZ).obj (a ⟶[V] b); let eab : a.to ⊗ X ⟶ b.to := quotEvalMor adj a b
  change ((a.to ⊗ 𝟙_ T) ◁ (forgetF FZ).map (ρ_ (a ⟶[V] b)).inv) ≫
      ((a.to ⊗ 𝟙_ T) ◁ Functor.OplaxMonoidal.δ (forgetF FZ) (a ⟶[V] b) (𝟙_ V)) ≫
      (α_ a.to (𝟙_ T) (X ⊗ (forgetF FZ).obj (𝟙_ V))).hom ≫
      (a.to ◁ (α_ (𝟙_ T) X ((forgetF FZ).obj (𝟙_ V))).inv) ≫
      (a.to ◁ ((centerHalfBraiding FZ (𝟙_ T) (a ⟶[V] b)).hom ▷ (forgetF FZ).obj (𝟙_ V))) ≫
      (a.to ◁ (α_ X (𝟙_ T) ((forgetF FZ).obj (𝟙_ V))).hom) ≫
      (α_ a.to X (𝟙_ T ⊗ (forgetF FZ).obj (𝟙_ V))).inv ≫
      (eab ⊗ₘ ((𝟙_ T ◁ Functor.OplaxMonoidal.η (forgetF FZ)) ≫ (ρ_ (𝟙_ T)).hom)) =
    (eqToHom (congrArg QuotCat.to ha.symm) ▷ X) ≫ eab ≫ eqToHom (congrArg QuotCat.to hb)
  rw [tensorHom_def' eab ((𝟙_ T ◁ Functor.OplaxMonoidal.η (forgetF FZ)) ≫ (ρ_ (𝟙_ T)).hom),
    MonoidalCategory.whiskerLeft_comp]
  slice_lhs 3 8 => rw [quotHalfBraid_whisker_right]
  slice_lhs 1 3 => rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
    ← Functor.OplaxMonoidal.right_unitality]
  rw [centerHalfBraiding_tensorUnit]
  have hmon : ((a.to ⊗ 𝟙_ T) ◁ (ρ_ X).inv) ≫ (α_ a.to (𝟙_ T) (X ⊗ 𝟙_ T)).hom ≫
      (a.to ◁ (α_ (𝟙_ T) X (𝟙_ T)).inv) ≫ (a.to ◁ (((λ_ X).hom ≫ (ρ_ X).inv) ▷ 𝟙_ T)) ≫
      (a.to ◁ (α_ X (𝟙_ T) (𝟙_ T)).hom) ≫ (α_ a.to X (𝟙_ T ⊗ 𝟙_ T)).inv ≫
      ((a.to ⊗ X) ◁ (ρ_ (𝟙_ T)).hom) = ((ρ_ a.to).hom ▷ X) ≫ (ρ_ (a.to ⊗ X)).inv := by monoidal
  dsimp only [X] at hmon; simp only [Category.assoc]; slice_lhs 1 7 => rw [hmon]
  rw [Category.assoc, ← rightUnitor_inv_naturality eab,
    ← IsStrictMonoidal.rightUnitor_hom_eq, ← IsStrictMonoidal.rightUnitor_inv_eq]

/-- Tensor product of identity morphisms equals identity of tensor product (`quot_tensor_id`). -/
@[reassoc]
theorem quot_tensor_id [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R) (a b : QuotCat adj) :
    (λ_ (𝟙_ V)).inv ≫ (eId V a ⊗ₘ eId V b) ≫ quotTensorHom adj a b a b =
      eId V (QuotCat.of (a.to ⊗ b.to)) := by
  apply quotHom_ext_of_mate adj (QuotCat.of (a.to ⊗ b.to)) (QuotCat.of (a.to ⊗ b.to))
  simp only [QuotCat.eId_def]
  rw [quotAdj_homEquiv_symm_quotUnit, Functor.map_comp, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, quotTensorHom_mate_tensorHom, quotAdj_homEquiv_symm_quotUnit,
    quotAdj_homEquiv_symm_quotUnit]
  exact quot_tensor_id_mate adj a b

/-- Associativity of `quotTensorHom` (`quot_tensor_assoc_hom`). -/
@[reassoc]
theorem quot_tensor_assoc_hom [IsStrictMonoidal T] [FZ.OplaxMonoidal]
    (adj : forgetF FZ ⊣ R) (a b c d e f : QuotCat adj) :
    (quotTensorHom adj a b d e ▷ (c ⟶[V] f)) ≫
        quotTensorHom adj (QuotCat.of (a.to ⊗ b.to)) c (QuotCat.of (d.to ⊗ e.to)) f ≫
        eqToHom (by rw [IsStrictMonoidal.tensorObj_assoc,
          IsStrictMonoidal.tensorObj_assoc]) =
      (α_ (a ⟶[V] d) (b ⟶[V] e) (c ⟶[V] f)).hom ≫
        ((a ⟶[V] d) ◁ quotTensorHom adj b c e f) ≫
        quotTensorHom adj a (QuotCat.of (b.to ⊗ c.to)) d (QuotCat.of (e.to ⊗ f.to)) := by
  let U := (a ⟶[V] d); let V' := (b ⟶[V] e); let W := (c ⟶[V] f)
  let X := (forgetF FZ).obj U; let Y := (forgetF FZ).obj V'; let Z := (forgetF FZ).obj W
  let h1 := (centerHalfBraiding FZ c.to U).hom; let h2 := (centerHalfBraiding FZ b.to U).hom
  let h3 := (centerHalfBraiding FZ c.to V').hom
  let e1 := quotEvalMor adj a d; let e2 := quotEvalMor adj b e; let e3 := quotEvalMor adj c f
  have ha : QuotCat.of (adj := adj) ((a.to ⊗ b.to) ⊗ c.to) =
      QuotCat.of (a.to ⊗ (b.to ⊗ c.to)) := QuotCat.ext (IsStrictMonoidal.tensorObj_assoc _ _ _)
  have hb : QuotCat.of (adj := adj) ((d.to ⊗ e.to) ⊗ f.to) =
      QuotCat.of (d.to ⊗ (e.to ⊗ f.to)) := QuotCat.ext (IsStrictMonoidal.tensorObj_assoc _ _ _)
  let dPre := (a.to ⊗ (b.to ⊗ c.to)) ◁ (Functor.OplaxMonoidal.δ (forgetF FZ) (U ⊗ V') W ≫
    (Functor.OplaxMonoidal.δ (forgetF FZ) U V' ▷ Z))
  let a0 := ((α_ a.to b.to c.to).inv ▷ ((X ⊗ Y) ⊗ Z)) ≫
    (α_ (a.to ⊗ b.to) c.to ((X ⊗ Y) ⊗ Z)).hom ≫ ((a.to ⊗ b.to) ◁ (α_ c.to (X ⊗ Y) Z).inv) ≫
    ((a.to ⊗ b.to) ◁ ((α_ c.to X Y).inv ▷ Z))
  let a1 := ((a.to ⊗ b.to) ◁ ((α_ X c.to Y).hom ▷ Z)) ≫
    (α_ a.to b.to ((X ⊗ (c.to ⊗ Y)) ⊗ Z)).hom ≫ (a.to ◁ (α_ b.to (X ⊗ (c.to ⊗ Y)) Z).inv) ≫
    (a.to ◁ ((α_ b.to X (c.to ⊗ Y)).inv ▷ Z))
  let a2 := (a.to ◁ ((α_ (X ⊗ b.to) Y c.to).inv ▷ Z)) ≫
    (a.to ◁ (α_ ((X ⊗ b.to) ⊗ Y) c.to Z).hom) ≫ (α_ a.to ((X ⊗ b.to) ⊗ Y) (c.to ⊗ Z)).inv ≫
    ((a.to ◁ (α_ X b.to Y).hom) ▷ (c.to ⊗ Z)) ≫ ((α_ a.to X (b.to ⊗ Y)).inv ▷ (c.to ⊗ Z)) ≫
    (α_ (a.to ⊗ X) (b.to ⊗ Y) (c.to ⊗ Z)).hom
  let mid := a0 ≫ ((a.to ⊗ b.to) ◁ ((h1 ▷ Y) ▷ Z)) ≫ a1 ≫ (a.to ◁ ((h2 ⊗ₘ h3) ▷ Z)) ≫ a2 ≫
    (e1 ⊗ₘ (e2 ⊗ₘ e3))
  apply quotHom_ext_of_mate adj (QuotCat.of (a.to ⊗ (b.to ⊗ c.to))) _
  have hsplitL : ∀ {P Q R' S T' : T} (f₁ : P ⟶ Q) (f₂ : Q ⟶ R') (g : S ⟶ T'),
      (f₁ ≫ f₂) ⊗ₘ g = (f₁ ▷ S) ≫ (f₂ ⊗ₘ g) := fun f₁ f₂ g ↦ by
    rw [tensorHom_def, comp_whiskerRight_assoc, ← tensorHom_def]
  have hsplitR : ∀ {P Q R' S T' : T} (f : P ⟶ Q) (g₁ : R' ⟶ S) (g₂ : S ⟶ T'),
      f ⊗ₘ (g₁ ≫ g₂) = (P ◁ g₁) ≫ (f ⊗ₘ g₂) := fun f g₁ g₂ ↦ by
    rw [tensorHom_def', MonoidalCategory.whiskerLeft_comp_assoc, ← tensorHom_def']
  have hLHS : ((a.to ⊗ (b.to ⊗ c.to)) ◁ (forgetF FZ).map
        ((quotTensorHom adj a b d e ▷ W) ≫
          quotTensorHom adj (QuotCat.of (a.to ⊗ b.to)) c (QuotCat.of (d.to ⊗ e.to)) f ≫
          eqToHom (congrArg₂ (EnrichedCategory.Hom (V := V)) ha hb))) ≫
        quotEvalMor adj (QuotCat.of (a.to ⊗ (b.to ⊗ c.to)))
          (QuotCat.of (d.to ⊗ (e.to ⊗ f.to))) = dPre ≫ mid := by
    rw [← Category.assoc (quotTensorHom adj a b d e ▷ W), CategoryTheory.Functor.map_comp,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, quotEvalMor_cast adj ha hb,
      whisker_exchange_assoc, ← tensorHom_id (quotTensorHom adj a b d e) W]
    have hL_m := quotTensorHom_mate_tensorHom adj (quotTensorHom adj a b d e) (𝟙 W)
    simp only [QuotCat.to_of] at hL_m ⊢; slice_lhs 2 3 => rw [hL_m]
    simp only [CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Category.assoc]; rw [quotTensorHom_eval adj a b d e]
    change (eqToHom (congrArg QuotCat.to ha.symm) ▷ (forgetF FZ).obj ((U ⊗ V') ⊗ W)) ≫
        (((a.to ⊗ b.to) ⊗ c.to) ◁ Functor.OplaxMonoidal.δ (forgetF FZ) (U ⊗ V') W) ≫
        (α_ (a.to ⊗ b.to) c.to ((forgetF FZ).obj (U ⊗ V') ⊗ Z)).hom ≫
        ((a.to ⊗ b.to) ◁ (α_ c.to ((forgetF FZ).obj (U ⊗ V')) Z).inv) ≫
        ((a.to ⊗ b.to) ◁ ((centerHalfBraiding FZ c.to (U ⊗ V')).hom ▷ Z)) ≫
        ((a.to ⊗ b.to) ◁ (α_ ((forgetF FZ).obj (U ⊗ V')) c.to Z).hom) ≫
        (α_ (a.to ⊗ b.to) ((forgetF FZ).obj (U ⊗ V')) (c.to ⊗ Z)).inv ≫
        ((((a.to ⊗ b.to) ◁ Functor.OplaxMonoidal.δ (forgetF FZ) U V') ≫
            (α_ a.to b.to (X ⊗ Y)).hom ≫ (a.to ◁ (α_ b.to X Y).inv) ≫ (a.to ◁ (h2 ▷ Y)) ≫
            (a.to ◁ (α_ X b.to Y).hom) ≫ (α_ a.to X (b.to ⊗ Y)).inv ≫ (e1 ⊗ₘ e2)) ⊗ₘ e3) ≫
        eqToHom (congrArg QuotCat.to hb) = _
    rw [hsplitL, hsplitL, hsplitL, hsplitL, hsplitL, hsplitL,
      ← IsStrictMonoidal.associator_inv_eq, ← IsStrictMonoidal.associator_hom_eq]
    slice_lhs 14 15 => rw [associator_naturality]
    slice_lhs 3 8 =>
      rw [← quotHalfBraid_whisker_left _ _ (centerHalfBraiding_δ FZ c.to U V').symm]
      simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    (slice_lhs 1 2 => rw [← whisker_exchange]); (slice_lhs 2 3 => rw [← whisker_exchange])
    (slice_lhs 1 2 => rw [← MonoidalCategory.whiskerLeft_comp]); simp only [Category.assoc]
    congr 1
    have hp1 : ((a.to ⊗ b.to) ◁ ((X ◁ h3) ▷ Z)) ≫ (α_ a.to b.to ((X ⊗ (Y ⊗ c.to)) ⊗ Z)).hom ≫
        (a.to ◁ (α_ b.to (X ⊗ (Y ⊗ c.to)) Z).inv) ≫ (a.to ◁ ((α_ b.to X (Y ⊗ c.to)).inv ▷ Z)) =
        (α_ a.to b.to ((X ⊗ (c.to ⊗ Y)) ⊗ Z)).hom ≫ (a.to ◁ (α_ b.to (X ⊗ (c.to ⊗ Y)) Z).inv) ≫
          (a.to ◁ ((α_ b.to X (c.to ⊗ Y)).inv ▷ Z)) ≫ (a.to ◁ (((b.to ⊗ X) ◁ h3) ▷ Z)) := by
      rw [associator_naturality_right_assoc]; congr 1
      simp only [← MonoidalCategory.whiskerLeft_comp]; congr 1
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
        associator_inv_naturality_right, comp_whiskerRight]
    have hp2 : (a.to ◁ ((h2 ▷ (Y ⊗ c.to)) ▷ Z)) ≫ (a.to ◁ ((α_ (X ⊗ b.to) Y c.to).inv ▷ Z)) ≫
        (a.to ◁ (α_ ((X ⊗ b.to) ⊗ Y) c.to Z).hom) ≫ (α_ a.to ((X ⊗ b.to) ⊗ Y) (c.to ⊗ Z)).inv =
        (a.to ◁ ((α_ (b.to ⊗ X) Y c.to).inv ▷ Z)) ≫ (a.to ◁ (α_ ((b.to ⊗ X) ⊗ Y) c.to Z).hom) ≫
          (α_ a.to ((b.to ⊗ X) ⊗ Y) (c.to ⊗ Z)).inv ≫ ((a.to ◁ (h2 ▷ Y)) ▷ (c.to ⊗ Z)) := by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight,
        associator_inv_naturality_left, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp_assoc]
      slice_lhs 2 3 => rw [← MonoidalCategory.whiskerLeft_comp, associator_naturality_left,
        MonoidalCategory.whiskerLeft_comp]
      simp only [Category.assoc]; rw [associator_inv_naturality_middle]
    have hmid : ((a.to ⊗ b.to) ◁ ((X ◁ h3) ▷ Z)) ≫ ((a.to ⊗ b.to) ◁ ((α_ X Y c.to).inv ▷ Z)) ≫
        ((a.to ⊗ b.to) ◁ (α_ (X ⊗ Y) c.to Z).hom) ≫
        (α_ (a.to ⊗ b.to) (X ⊗ Y) (c.to ⊗ Z)).inv ≫ ((α_ a.to b.to (X ⊗ Y)).hom ▷ (c.to ⊗ Z)) ≫
        ((a.to ◁ (α_ b.to X Y).inv) ▷ (c.to ⊗ Z)) ≫ ((a.to ◁ (h2 ▷ Y)) ▷ (c.to ⊗ Z)) =
        (α_ a.to b.to ((X ⊗ (c.to ⊗ Y)) ⊗ Z)).hom ≫ (a.to ◁ (α_ b.to (X ⊗ (c.to ⊗ Y)) Z).inv) ≫
          (a.to ◁ ((α_ b.to X (c.to ⊗ Y)).inv ▷ Z)) ≫ (a.to ◁ ((h2 ⊗ₘ h3) ▷ Z)) ≫
          (a.to ◁ ((α_ (X ⊗ b.to) Y c.to).inv ▷ Z)) ≫ (a.to ◁ (α_ ((X ⊗ b.to) ⊗ Y) c.to Z).hom) ≫
          (α_ a.to ((X ⊗ b.to) ⊗ Y) (c.to ⊗ Z)).inv := by
      have hm1 : (α_ a.to b.to ((X ⊗ (Y ⊗ c.to)) ⊗ Z)).hom ≫
          (a.to ◁ (α_ b.to (X ⊗ (Y ⊗ c.to)) Z).inv) ≫
          (a.to ◁ ((α_ b.to X (Y ⊗ c.to)).inv ▷ Z)) ≫
          (a.to ◁ ((α_ (b.to ⊗ X) Y c.to).inv ▷ Z)) ≫ (a.to ◁ (α_ ((b.to ⊗ X) ⊗ Y) c.to Z).hom) ≫
          (α_ a.to ((b.to ⊗ X) ⊗ Y) (c.to ⊗ Z)).inv =
          ((a.to ⊗ b.to) ◁ ((α_ X Y c.to).inv ▷ Z)) ≫
            ((a.to ⊗ b.to) ◁ (α_ (X ⊗ Y) c.to Z).hom) ≫
            (α_ (a.to ⊗ b.to) (X ⊗ Y) (c.to ⊗ Z)).inv ≫
            ((α_ a.to b.to (X ⊗ Y)).hom ▷ (c.to ⊗ Z)) ≫
            ((a.to ◁ (α_ b.to X Y).inv) ▷ (c.to ⊗ Z)) := by monoidal
      rw [tensorHom_def' h2 h3, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
        Category.assoc]
      (slice_rhs 5 8 => rw [hp2]); (slice_rhs 1 4 => rw [← hp1]); simp only [Category.assoc]
      congr 1; (slice_lhs 1 5 => rw [← hm1]); simp only [Category.assoc]
    slice_lhs 7 13 => rw [hmid]
    dsimp only [mid, a0, a1, a2]; simp only [Category.assoc]; rfl
  have hRHS : ((a.to ⊗ (b.to ⊗ c.to)) ◁ (forgetF FZ).map ((α_ U V' W).hom ≫
        (U ◁ quotTensorHom adj b c e f) ≫
        quotTensorHom adj a (QuotCat.of (b.to ⊗ c.to)) d (QuotCat.of (e.to ⊗ f.to)))) ≫
        quotEvalMor adj (QuotCat.of (a.to ⊗ (b.to ⊗ c.to)))
          (QuotCat.of (d.to ⊗ (e.to ⊗ f.to))) = dPre ≫ mid := by
    rw [CategoryTheory.Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← id_tensorHom U (quotTensorHom adj b c e f)]
    have hR_m := quotTensorHom_mate_tensorHom adj (𝟙 U) (quotTensorHom adj b c e f)
    simp only [QuotCat.to_of] at hR_m; rw [hR_m]
    simp only [QuotCat.to_of, CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]; rw [quotTensorHom_eval adj b c e f]
    change ((a.to ⊗ (b.to ⊗ c.to)) ◁ (forgetF FZ).map (α_ U V' W).hom) ≫
        ((a.to ⊗ (b.to ⊗ c.to)) ◁ Functor.OplaxMonoidal.δ (forgetF FZ) U (V' ⊗ W)) ≫
        (α_ a.to (b.to ⊗ c.to) (X ⊗ (forgetF FZ).obj (V' ⊗ W))).hom ≫
        (a.to ◁ (α_ (b.to ⊗ c.to) X ((forgetF FZ).obj (V' ⊗ W))).inv) ≫
        (a.to ◁ ((centerHalfBraiding FZ (b.to ⊗ c.to) U).hom ▷ (forgetF FZ).obj (V' ⊗ W))) ≫
        (a.to ◁ (α_ X (b.to ⊗ c.to) ((forgetF FZ).obj (V' ⊗ W))).hom) ≫
        (α_ a.to X ((b.to ⊗ c.to) ⊗ (forgetF FZ).obj (V' ⊗ W))).inv ≫
        (e1 ⊗ₘ (((b.to ⊗ c.to) ◁ Functor.OplaxMonoidal.δ (forgetF FZ) V' W) ≫
          (α_ b.to c.to (Y ⊗ Z)).hom ≫ (b.to ◁ (α_ c.to Y Z).inv) ≫ (b.to ◁ (h3 ▷ Z)) ≫
          (b.to ◁ (α_ Y c.to Z).hom) ≫ (α_ b.to Y (c.to ⊗ Z)).inv ≫ (e2 ⊗ₘ e3))) = _
    rw [hsplitR, hsplitR, hsplitR, hsplitR, hsplitR, hsplitR]
    slice_lhs 3 8 => rw [quotHalfBraid_whisker_right]
    slice_lhs 1 3 => rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← Functor.OplaxMonoidal.associativity]; simp only [MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]; slice_lhs 1 2 => rw [← MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]; congr 1; rw [centerHalfBraiding_tensor_obj FZ b.to c.to U]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    dsimp only [mid]; rw [tensorHom_def h2 h3]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    let t1 (M : T) := (a.to ◁ (α_ b.to M (Y ⊗ Z)).hom) ≫ (a.to ◁ (b.to ◁ (α_ M Y Z).inv)) ≫
      (α_ a.to b.to ((M ⊗ Y) ⊗ Z)).inv
    let t2 (M : T) := (a.to ◁ (α_ M c.to (Y ⊗ Z)).hom) ≫ (a.to ◁ (M ◁ (α_ c.to Y Z).inv)) ≫
      (a.to ◁ (α_ M (c.to ⊗ Y) Z).inv)
    let p3 (M : T) := (α_ a.to X (b.to ⊗ (M ⊗ Z))).hom ≫ (a.to ◁ (α_ X b.to (M ⊗ Z)).inv) ≫
      (a.to ◁ (α_ (X ⊗ b.to) M Z).inv)
    have ht1 : (a.to ◁ ((b.to ◁ h1) ▷ (Y ⊗ Z))) ≫ t1 (X ⊗ c.to) =
        t1 (c.to ⊗ X) ≫ ((a.to ⊗ b.to) ◁ ((h1 ▷ Y) ▷ Z)) := by
      dsimp only [t1]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, associator_naturality_middle,
        MonoidalCategory.whiskerLeft_comp_assoc]
      slice_lhs 2 3 => rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
        associator_inv_naturality_left, MonoidalCategory.whiskerLeft_comp,
        MonoidalCategory.whiskerLeft_comp]
      simp only [Category.assoc]; slice_lhs 3 4 => rw [associator_inv_naturality_right]
    have ht2 : (a.to ◁ ((h2 ▷ c.to) ▷ (Y ⊗ Z))) ≫ t2 (X ⊗ b.to) =
        t2 (b.to ⊗ X) ≫ (a.to ◁ ((h2 ▷ (c.to ⊗ Y)) ▷ Z)) := by
      dsimp only [t2]; simp only [← MonoidalCategory.whiskerLeft_comp]
      congr 1; simp only [Category.assoc]
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
        ← associator_inv_naturality_left]
    have hp3 : ((a.to ⊗ X) ◁ (b.to ◁ (h3 ▷ Z))) ≫ p3 (Y ⊗ c.to) =
        p3 (c.to ⊗ Y) ≫ (a.to ◁ (((X ⊗ b.to) ◁ h3) ▷ Z)) := by
      dsimp only [p3]; simp only [Category.assoc]
      rw [associator_naturality_right_assoc]; congr 1
      simp only [← MonoidalCategory.whiskerLeft_comp]; congr 1
      rw [associator_inv_naturality_right_assoc, associator_inv_naturality_middle]
    have hb0 : ((a.to ⊗ (b.to ⊗ c.to)) ◁ (α_ X Y Z).hom) ≫
        (α_ a.to (b.to ⊗ c.to) (X ⊗ (Y ⊗ Z))).hom ≫
        (a.to ◁ (α_ (b.to ⊗ c.to) X (Y ⊗ Z)).inv) ≫
        (a.to ◁ ((α_ b.to c.to X).hom ▷ (Y ⊗ Z))) ≫ t1 (c.to ⊗ X) = a0 := by
      dsimp only [t1, a0]; monoidal
    have hb1 : (a.to ◁ ((α_ b.to X c.to).inv ▷ (Y ⊗ Z))) ≫ t2 (b.to ⊗ X) =
        t1 (X ⊗ c.to) ≫ a1 := by dsimp only [t1, t2, a1]; monoidal
    have hb2 : (a.to ◁ ((α_ X b.to c.to).hom ▷ (Y ⊗ Z))) ≫
        (a.to ◁ (α_ X (b.to ⊗ c.to) (Y ⊗ Z)).hom) ≫
        (α_ a.to X ((b.to ⊗ c.to) ⊗ (Y ⊗ Z))).inv ≫
        ((a.to ⊗ X) ◁ (α_ b.to c.to (Y ⊗ Z)).hom) ≫
        ((a.to ⊗ X) ◁ (b.to ◁ (α_ c.to Y Z).inv)) ≫ p3 (c.to ⊗ Y) = t2 (X ⊗ b.to) := by
      dsimp only [p3, t2]; monoidal
    have hb3 : ((a.to ⊗ X) ◁ (b.to ◁ (α_ Y c.to Z).hom)) ≫
        ((a.to ⊗ X) ◁ (α_ b.to Y (c.to ⊗ Z)).inv) = p3 (Y ⊗ c.to) ≫ a2 := by
      dsimp only [p3, a2]; monoidal
    (slice_lhs 14 15 => rw [hb3]); (slice_lhs 13 16 => rw [hp3]); (slice_lhs 8 15 => rw [hb2])
    (slice_lhs 7 10 => rw [ht2]); (slice_lhs 6 9 => rw [hb1]); (slice_lhs 5 8 => rw [ht1])
    slice_lhs 1 7 => rw [hb0]
    dsimp only [mid, a0, a1, a2, X, Y, Z]; simp only [Category.assoc]
  exact hLHS.trans hRHS.symm

/-- Braided interchange law between `quotTensorHom` and `eComp` (`enriched.tex:3058-3190`). -/
@[reassoc]
theorem quot_braided_interchange [BraidedCategory V] [FZ.OplaxMonoidal] [FZ.OplaxBraided]
    (adj : forgetF FZ ⊣ R) (a b c d e f : QuotCat adj) :
    (quotTensorHom adj a d b e ⊗ₘ quotTensorHom adj b e c f) ≫
        eComp V (QuotCat.of (a.to ⊗ d.to)) (QuotCat.of (b.to ⊗ e.to))
          (QuotCat.of (c.to ⊗ f.to)) =
      tensorμ (a ⟶[V] b) (d ⟶[V] e) (b ⟶[V] c) (e ⟶[V] f) ≫
        (eComp V a b c ⊗ₘ eComp V d e f) ≫ quotTensorHom adj a d c f := by
  let W := (a ⟶[V] b); let X := (d ⟶[V] e); let Y := (b ⟶[V] c); let Z := (e ⟶[V] f)
  let W' := (forgetF FZ).obj W; let X' := (forgetF FZ).obj X
  let Y' := (forgetF FZ).obj Y; let Z' := (forgetF FZ).obj Z
  let e1 : a.to ⊗ W' ⟶ b.to := quotEvalMor adj a b
  let e2 : d.to ⊗ X' ⟶ e.to := quotEvalMor adj d e
  let e3 : b.to ⊗ Y' ⟶ c.to := quotEvalMor adj b c
  let e4 : e.to ⊗ Z' ⟶ f.to := quotEvalMor adj e f
  let h_dW := (centerHalfBraiding FZ d.to W).hom; let h_eY := (centerHalfBraiding FZ e.to Y).hom
  let h_dY := (centerHalfBraiding FZ d.to Y).hom; let h_XY := (centerHalfBraiding FZ X' Y).hom
  let assoc1 := (α_ a.to d.to ((W' ⊗ X') ⊗ (Y' ⊗ Z'))).hom ≫
    (a.to ◁ (d.to ◁ (α_ (W' ⊗ X') Y' Z').inv)) ≫ (a.to ◁ (α_ d.to ((W' ⊗ X') ⊗ Y') Z').inv) ≫
    (a.to ◁ ((α_ d.to (W' ⊗ X') Y').inv ▷ Z')) ≫
    (a.to ◁ (((α_ d.to W' X').inv ▷ Y') ▷ Z')) ≫ (a.to ◁ ((α_ (d.to ⊗ W') X' Y').hom ▷ Z'))
  let assoc2 := (a.to ◁ ((α_ (W' ⊗ d.to) Y' X').inv ▷ Z')) ≫
    (a.to ◁ (((α_ W' d.to Y').hom ▷ X') ▷ Z')) ≫ (a.to ◁ (α_ (W' ⊗ (d.to ⊗ Y')) X' Z').hom)
  let assoc3 := (a.to ◁ ((α_ W' Y' d.to).inv ▷ (X' ⊗ Z'))) ≫
    (α_ a.to ((W' ⊗ Y') ⊗ d.to) (X' ⊗ Z')).inv ≫ ((α_ a.to (W' ⊗ Y') d.to).inv ▷ (X' ⊗ Z')) ≫
    (((α_ a.to W' Y').inv ▷ d.to) ▷ (X' ⊗ Z')) ≫
    (α_ ((a.to ⊗ W') ⊗ Y') d.to (X' ⊗ Z')).hom ≫ (((a.to ⊗ W') ⊗ Y') ◁ (α_ d.to X' Z').inv)
  let evalEnd := ((e1 ▷ Y') ≫ e3) ⊗ₘ ((e2 ▷ Z') ≫ e4)
  let mid := assoc1 ≫ (a.to ◁ ((h_dW ⊗ₘ h_XY) ▷ Z')) ≫ assoc2 ≫
    (a.to ◁ ((W' ◁ h_dY) ▷ (X' ⊗ Z'))) ≫ assoc3 ≫ evalEnd
  let dPrefix := (a.to ⊗ d.to) ◁ (Functor.OplaxMonoidal.δ (forgetF FZ) (W ⊗ X) (Y ⊗ Z) ≫
    (Functor.OplaxMonoidal.δ (forgetF FZ) W X ⊗ₘ Functor.OplaxMonoidal.δ (forgetF FZ) Y Z))
  apply quotHom_ext_of_mate adj (QuotCat.of (a.to ⊗ d.to)) (QuotCat.of (c.to ⊗ f.to))
  have hLHS : ((a.to ⊗ d.to) ◁ (forgetF FZ).map
        ((quotTensorHom adj a d b e ⊗ₘ quotTensorHom adj b e c f) ≫
          eComp V (QuotCat.of (a.to ⊗ d.to)) (QuotCat.of (b.to ⊗ e.to))
            (QuotCat.of (c.to ⊗ f.to)))) ≫
        quotEvalMor adj (QuotCat.of (a.to ⊗ d.to)) (QuotCat.of (c.to ⊗ f.to)) = dPrefix ≫ mid := by
    rw [quotComp_mate_tensorHom_local adj (quotTensorHom adj a d b e) (quotTensorHom adj b e c f)]
    simp only [QuotCat.to_of]; rw [quotTensorHom_eval adj a d b e, quotTensorHom_eval adj b e c f]
    change ((a.to ⊗ d.to) ◁ Functor.OplaxMonoidal.δ (forgetF FZ) (W ⊗ X) (Y ⊗ Z)) ≫
        (α_ (a.to ⊗ d.to) ((forgetF FZ).obj (W ⊗ X)) ((forgetF FZ).obj (Y ⊗ Z))).inv ≫
        ((((a.to ⊗ d.to) ◁ Functor.OplaxMonoidal.δ (forgetF FZ) W X) ≫
            (α_ a.to d.to (W' ⊗ X')).hom ≫ (a.to ◁ (α_ d.to W' X').inv) ≫ (a.to ◁ (h_dW ▷ X')) ≫
            (a.to ◁ (α_ W' d.to X').hom) ≫ (α_ a.to W' (d.to ⊗ X')).inv ≫ (e1 ⊗ₘ e2)) ▷
          (forgetF FZ).obj (Y ⊗ Z)) ≫
        ((b.to ⊗ e.to) ◁ Functor.OplaxMonoidal.δ (forgetF FZ) Y Z) ≫
        (α_ b.to e.to (Y' ⊗ Z')).hom ≫ (b.to ◁ (α_ e.to Y' Z').inv) ≫ (b.to ◁ (h_eY ▷ Z')) ≫
        (b.to ◁ (α_ Y' e.to Z').hom) ≫ (α_ b.to Y' (e.to ⊗ Z')).inv ≫ (e3 ⊗ₘ e4) = _
    rw [← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]
    simp only [comp_whiskerRight, Category.assoc]
    slice_lhs 3 4 => rw [← associator_inv_naturality_middle]
    slice_lhs 2 3 => rw [← MonoidalCategory.whiskerLeft_comp, ← tensorHom_def']
    (slice_lhs 1 2 => rw [← MonoidalCategory.whiskerLeft_comp]); simp only [Category.assoc]
    congr 1; (slice_lhs 7 7 => rw [tensorHom_def' e1 e2, comp_whiskerRight])
    simp only [Category.assoc]
    (slice_lhs 8 9 => rw [associator_naturality_left]); (slice_lhs 9 10 => rw [← whisker_exchange])
    (slice_lhs 10 11 => rw [← whisker_exchange]); (slice_lhs 11 12 => rw [← whisker_exchange])
    (slice_lhs 12 13 => rw [associator_inv_naturality_left])
    slice_lhs 7 8 => rw [associator_naturality_middle]
    slice_lhs 8 9 => rw [← MonoidalCategory.whiskerLeft_comp, associator_inv_naturality_left,
      MonoidalCategory.whiskerLeft_comp]
    slice_lhs 9 10 =>
      rw [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight,
        centerHalfBraiding_natural_obj FZ e2 Y, centerHalfBraiding_tensor_obj FZ d.to _ Y]
      simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    slice_lhs 14 15 => rw [← MonoidalCategory.whiskerLeft_comp, associator_naturality_middle,
      MonoidalCategory.whiskerLeft_comp]
    slice_lhs 15 16 => rw [associator_inv_naturality_right]
    (slice_lhs 16 17 => rw [← tensorHom_def']); (slice_lhs 16 17 => rw [tensorHom_comp_tensorHom])
    dsimp only [mid]; rw [tensorHom_def h_dW h_XY]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    let φ1 (U : T) := (α_ a.to (U ⊗ X') (Y' ⊗ Z')).hom ≫ (a.to ◁ (α_ U X' (Y' ⊗ Z')).hom) ≫
      (a.to ◁ (U ◁ (α_ X' Y' Z').inv)) ≫ (a.to ◁ (α_ U (X' ⊗ Y') Z').inv)
    let φ2 (U : T) := (a.to ◁ ((α_ W' d.to U).hom ▷ Z')) ≫
      (a.to ◁ (α_ W' (d.to ⊗ U) Z').hom) ≫ (α_ a.to W' ((d.to ⊗ U) ⊗ Z')).inv
    let φ3' (U : T) := (a.to ◁ (α_ (W' ⊗ U) X' Z').inv) ≫ (a.to ◁ ((α_ W' U X').hom ▷ Z')) ≫
      (a.to ◁ (α_ W' (U ⊗ X') Z').hom) ≫ (α_ a.to W' ((U ⊗ X') ⊗ Z')).inv
    have hφ1 : ((a.to ◁ (h_dW ▷ X')) ▷ (Y' ⊗ Z')) ≫ φ1 (W' ⊗ d.to) =
        φ1 (d.to ⊗ W') ≫ (a.to ◁ ((h_dW ▷ (X' ⊗ Y')) ▷ Z')) := by
      dsimp only [φ1]; simp only [Category.assoc]; rw [associator_naturality_middle_assoc]
      congr 1; simp only [← MonoidalCategory.whiskerLeft_comp]
      congr 1; rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left]
    have hφ2 : (a.to ◁ (((W' ⊗ d.to) ◁ h_XY) ▷ Z')) ≫ φ2 (Y' ⊗ X') =
        φ2 (X' ⊗ Y') ≫ ((a.to ⊗ W') ◁ ((d.to ◁ h_XY) ▷ Z')) := by
      dsimp only [φ2]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight,
        associator_naturality_right, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp_assoc]
      slice_lhs 2 3 => rw [← MonoidalCategory.whiskerLeft_comp, associator_naturality_middle,
        MonoidalCategory.whiskerLeft_comp]
      rw [Category.assoc, Category.assoc, associator_inv_naturality_right]
      simp only [Category.assoc]; rfl
    have hφ3 : φ3' (d.to ⊗ Y') ≫ ((a.to ⊗ W') ◁ ((h_dY ▷ X') ▷ Z')) =
        (a.to ◁ ((W' ◁ h_dY) ▷ (X' ⊗ Z'))) ≫ φ3' (Y' ⊗ d.to) := by
      dsimp only [φ3']
      slice_lhs 4 5 => rw [← associator_inv_naturality_right]
      slice_lhs 3 4 => rw [← MonoidalCategory.whiskerLeft_comp, ← associator_naturality_middle,
        MonoidalCategory.whiskerLeft_comp]
      slice_lhs 2 3 => rw [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight,
        ← associator_naturality_middle, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
      slice_lhs 1 2 => rw [← MonoidalCategory.whiskerLeft_comp, ← associator_inv_naturality_left,
        MonoidalCategory.whiskerLeft_comp]
      simp only [Category.assoc]; rfl
    have hA0 : (α_ (a.to ⊗ d.to) (W' ⊗ X') (Y' ⊗ Z')).inv ≫
        ((α_ a.to d.to (W' ⊗ X')).hom ▷ (Y' ⊗ Z')) ≫
        ((a.to ◁ (α_ d.to W' X').inv) ▷ (Y' ⊗ Z')) ≫ φ1 (d.to ⊗ W') = assoc1 := by
      dsimp only [φ1, assoc1]; monoidal
    have hA1 : ((a.to ◁ (α_ W' d.to X').hom) ▷ (Y' ⊗ Z')) ≫
        ((α_ a.to W' (d.to ⊗ X')).inv ▷ (Y' ⊗ Z')) ≫
        (α_ (a.to ⊗ W') (d.to ⊗ X') (Y' ⊗ Z')).hom ≫
        ((a.to ⊗ W') ◁ (α_ (d.to ⊗ X') Y' Z').inv) ≫
        ((a.to ⊗ W') ◁ ((α_ d.to X' Y').hom ▷ Z')) = φ1 (W' ⊗ d.to) ≫ φ2 (X' ⊗ Y') := by
      dsimp only [φ1, φ2]; monoidal
    have hA2 : φ2 (Y' ⊗ X') ≫ ((a.to ⊗ W') ◁ ((α_ d.to Y' X').inv ▷ Z')) =
        assoc2 ≫ φ3' (d.to ⊗ Y') := by dsimp only [φ2, assoc2, φ3']; monoidal
    have hA3 : φ3' (Y' ⊗ d.to) ≫ ((a.to ⊗ W') ◁ ((α_ Y' d.to X').hom ▷ Z')) ≫
        ((a.to ⊗ W') ◁ (α_ Y' (d.to ⊗ X') Z').hom) ≫
        (α_ (a.to ⊗ W') Y' ((d.to ⊗ X') ⊗ Z')).inv = assoc3 := by
      dsimp only [φ3', assoc3]; monoidal
    dsimp only [φ1, φ2, φ3', W', X', Y', Z'] at hA0 hA1 hφ1 hφ2 hA2 hφ3 hA3
    simp only [Category.assoc] at hA0 hA1 hφ1 hφ2 hA2 hφ3 hA3
    (slice_lhs 5 9 => rw [hA1]); simp only [Category.assoc]
    (slice_lhs 4 8 => rw [hφ1]); simp only [Category.assoc]
    (slice_lhs 1 7 => rw [hA0]); simp only [Category.assoc]
    (slice_lhs 8 11 => rw [← hφ2]); simp only [Category.assoc]
    (slice_lhs 9 12 => rw [hA2]); simp only [Category.assoc]
    (slice_lhs 12 16 => rw [hφ3]); simp only [Category.assoc]
    slice_lhs 13 19 => rw [hA3]
    dsimp only [mid, assoc1, assoc2, assoc3, evalEnd, W', X', Y', Z']; simp only [Category.assoc]
  have hRHS : ((a.to ⊗ d.to) ◁ (forgetF FZ).map (tensorμ W X Y Z ≫
        (eComp V a b c ⊗ₘ eComp V d e f) ≫ quotTensorHom adj a d c f)) ≫
        quotEvalMor adj (QuotCat.of (a.to ⊗ d.to)) (QuotCat.of (c.to ⊗ f.to)) = dPrefix ≫ mid := by
    rw [CategoryTheory.Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      quotTensorHom_mate_tensorHom adj (eComp V a b c) (eComp V d e f)]
    simp only [QuotCat.to_of, QuotCat.eComp_def, quotComp_eval]
    change ((a.to ⊗ d.to) ◁ (forgetF FZ).map (tensorμ W X Y Z)) ≫
        ((a.to ⊗ d.to) ◁ Functor.OplaxMonoidal.δ (forgetF FZ) (W ⊗ Y) (X ⊗ Z)) ≫
        (α_ a.to d.to ((forgetF FZ).obj (W ⊗ Y) ⊗ (forgetF FZ).obj (X ⊗ Z))).hom ≫
        (a.to ◁ (α_ d.to ((forgetF FZ).obj (W ⊗ Y)) ((forgetF FZ).obj (X ⊗ Z))).inv) ≫
        (a.to ◁ ((centerHalfBraiding FZ d.to (W ⊗ Y)).hom ▷ (forgetF FZ).obj (X ⊗ Z))) ≫
        (a.to ◁ (α_ ((forgetF FZ).obj (W ⊗ Y)) d.to ((forgetF FZ).obj (X ⊗ Z))).hom) ≫
        (α_ a.to ((forgetF FZ).obj (W ⊗ Y)) (d.to ⊗ (forgetF FZ).obj (X ⊗ Z))).inv ≫
        (((a.to ◁ Functor.OplaxMonoidal.δ (forgetF FZ) W Y) ≫
            (α_ a.to W' Y').inv ≫ ((e1 ▷ Y') ≫ e3)) ⊗ₘ
          ((d.to ◁ Functor.OplaxMonoidal.δ (forgetF FZ) X Z) ≫
            (α_ d.to X' Z').inv ≫ ((e2 ▷ Z') ≫ e4))) = _
    rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom,
      tensorHom_def' (a.to ◁ Functor.OplaxMonoidal.δ (forgetF FZ) W Y)
        (d.to ◁ Functor.OplaxMonoidal.δ (forgetF FZ) X Z)]
    simp only [Category.assoc]
    slice_lhs 3 8 => rw [quotHalfBraid_whisker_right]
    slice_lhs 4 9 =>
      rw [← quotHalfBraid_whisker_left _ _ (centerHalfBraiding_δ FZ d.to W Y).symm]
      simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    slice_lhs 1 4 =>
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
        ← tensorHom_def', ← MonoidalCategory.whiskerLeft_comp, forgetF_tensorμ FZ W X Y Z]
      simp only [MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]; rw [← MonoidalCategory.whiskerLeft_comp_assoc]; congr 1
    dsimp only [mid]
    rw [tensorHom_def' h_dW h_XY, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      tensorHom_def (α_ a.to W' Y').inv (α_ d.to X' Z').inv]
    simp only [Category.assoc]
    let ψ1 (U : T) := (α_ a.to d.to (W' ⊗ (U ⊗ Z'))).hom ≫
      (a.to ◁ (α_ d.to W' (U ⊗ Z')).inv) ≫ (a.to ◁ (α_ (d.to ⊗ W') U Z').inv)
    let ψ2 (U : T) := (a.to ◁ ((α_ U Y' X').inv ▷ Z')) ≫ (a.to ◁ (α_ (U ⊗ Y') X' Z').hom)
    have hψ1 : ((a.to ⊗ d.to) ◁ (W' ◁ (h_XY ▷ Z'))) ≫ ψ1 (Y' ⊗ X') =
        ψ1 (X' ⊗ Y') ≫ (a.to ◁ (((d.to ⊗ W') ◁ h_XY) ▷ Z')) := by
      dsimp only [ψ1]; simp only [Category.assoc]
      rw [associator_naturality_right_assoc]; congr 1
      simp only [← MonoidalCategory.whiskerLeft_comp]; congr 1
      rw [associator_inv_naturality_right_assoc, associator_inv_naturality_middle]
    have hψ2 : (a.to ◁ ((h_dW ▷ (Y' ⊗ X')) ▷ Z')) ≫ ψ2 (W' ⊗ d.to) =
        ψ2 (d.to ⊗ W') ≫ (a.to ◁ ((h_dW ▷ Y') ▷ (X' ⊗ Z'))) := by
      dsimp only [ψ2]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight,
        associator_inv_naturality_left, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp_assoc,
        ← MonoidalCategory.whiskerLeft_comp, associator_naturality_left,
        MonoidalCategory.whiskerLeft_comp]
      simp only [Category.assoc]; rfl
    have hR0 : ((a.to ⊗ d.to) ◁ (α_ W' X' (Y' ⊗ Z')).hom) ≫
        ((a.to ⊗ d.to) ◁ (W' ◁ (α_ X' Y' Z').inv)) ≫ ψ1 (X' ⊗ Y') = assoc1 := by
      dsimp only [ψ1, assoc1]; monoidal
    have hR1 : ((a.to ⊗ d.to) ◁ (W' ◁ (α_ Y' X' Z').hom)) ≫
        ((a.to ⊗ d.to) ◁ (α_ W' Y' (X' ⊗ Z')).inv) ≫
        (α_ a.to d.to ((W' ⊗ Y') ⊗ (X' ⊗ Z'))).hom ≫
        (a.to ◁ (α_ d.to (W' ⊗ Y') (X' ⊗ Z')).inv) ≫
        (a.to ◁ ((α_ d.to W' Y').inv ▷ (X' ⊗ Z'))) = ψ1 (Y' ⊗ X') ≫ ψ2 (d.to ⊗ W') := by
      dsimp only [ψ1, ψ2]; monoidal
    have hR2 : ψ2 (W' ⊗ d.to) ≫ (a.to ◁ ((α_ W' d.to Y').hom ▷ (X' ⊗ Z'))) = assoc2 := by
      dsimp only [ψ2, assoc2]; monoidal
    have hR3 : (a.to ◁ ((α_ W' Y' d.to).inv ▷ (X' ⊗ Z'))) ≫
        (a.to ◁ (α_ (W' ⊗ Y') d.to (X' ⊗ Z')).hom) ≫
        (α_ a.to (W' ⊗ Y') (d.to ⊗ (X' ⊗ Z'))).inv ≫
        ((α_ a.to W' Y').inv ▷ (d.to ⊗ (X' ⊗ Z'))) ≫
        (((a.to ⊗ W') ⊗ Y') ◁ (α_ d.to X' Z').inv) = assoc3 := by
      dsimp only [assoc3]; monoidal
    (slice_lhs 4 8 => rw [hR1]); simp only [Category.assoc]
    (slice_lhs 3 6 => rw [hψ1]); simp only [Category.assoc]
    (slice_lhs 1 5 => rw [hR0]); simp only [Category.assoc]
    (slice_lhs 8 10 => rw [← Category.assoc, ← hψ2]); simp only [Category.assoc]
    (slice_lhs 9 11 => rw [← Category.assoc, hR2]); simp only [Category.assoc]
    slice_lhs 13 17 => rw [hR3]
    dsimp only [mid, assoc1, assoc2, assoc3, evalEnd, W', X', Y', Z']
    simp only [Category.assoc]; rfl
  exact hLHS.trans hRHS.symm

/-- The `V`-monoidal category structure on `QuotCat adj` ($\mathcal{T} \dslash \mathcal{F}$). -/
noncomputable instance instVMonoidalCategoryQuotCat
    [BraidedCategory V] [IsStrictMonoidal T] [FZ.OplaxMonoidal] [FZ.OplaxBraided]
    (adj : forgetF FZ ⊣ R) :
    VMonoidalCategory V (QuotCat adj) where
  tensorUnit := QuotCat.of (𝟙_ T)
  tensorObj a b := QuotCat.of (a.to ⊗ b.to)
  tensorHom a b c d := quotTensorHom adj a b c d
  one_tensor a := QuotCat.ext (IsStrictMonoidal.tensorUnit_tensorObj a.to)
  tensor_one a := QuotCat.ext (IsStrictMonoidal.tensorObj_tensorUnit a.to)
  tensor_assoc a b c := QuotCat.ext (IsStrictMonoidal.tensorObj_assoc a.to b.to c.to)
  left_unitality a b := quot_left_unitality adj a b
  right_unitality a b := quot_right_unitality adj a b
  tensor_id a b := quot_tensor_id adj a b
  tensor_assoc_hom a b c d e f := quot_tensor_assoc_hom adj a b c d e f
  braided_interchange a b c d e f := quot_braided_interchange adj a b c d e f

@[simp] theorem quot_vUnit_eq [BraidedCategory V] [IsStrictMonoidal T]
    [FZ.OplaxMonoidal] [FZ.OplaxBraided] (adj : forgetF FZ ⊣ R) :
    vUnit V (QuotCat adj) = QuotCat.of (𝟙_ T) := rfl

@[simp] theorem quot_vTensor_eq [BraidedCategory V] [IsStrictMonoidal T]
    [FZ.OplaxMonoidal] [FZ.OplaxBraided] (adj : forgetF FZ ⊣ R) (a b : QuotCat adj) :
    vTensor V a b = QuotCat.of (a.to ⊗ b.to) := rfl

theorem quot_eTensorHom_eq [BraidedCategory V] [IsStrictMonoidal T]
    [FZ.OplaxMonoidal] [FZ.OplaxBraided] (adj : forgetF FZ ⊣ R) (a b c d : QuotCat adj) :
    eTensorHom V a b c d = quotTensorHom adj a b c d := rfl

end QuotMonoidalLaws

/-! ### 3. Functoriality from `T` into `1_V`-Graded Morphisms of `QuotCat` -/

section OfTHom

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
variable {T : Type u₁} [Category.{w'} T] [MonoidalCategory T] [RigidCategory T]
variable {R : T ⥤ V} {FZ : V ⥤ RevCenter T}

/-- Lift a morphism `f : a.to ⟶ b.to` in `T` to a `1_V`-graded morphism `1_V ⟶ (a ⟶[V] b)`
in `QuotCat adj`, without assuming `[IsIso (Functor.OplaxMonoidal.η FZ)]`. -/
noncomputable def ofTHom [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R) {a b : QuotCat adj}
    (f : a.to ⟶ b.to) : 𝟙_ V ⟶ (a ⟶[V] b) :=
  (quotAdj adj a).homEquiv (𝟙_ V) b.to
    ((a.to ◁ Functor.OplaxMonoidal.η (forgetF FZ)) ≫ (ρ_ a.to).hom ≫ f)

theorem ofTHom_def [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R) {a b : QuotCat adj}
    (f : a.to ⟶ b.to) :
    ofTHom adj f = (quotAdj adj a).homEquiv (𝟙_ V) b.to
      ((a.to ◁ Functor.OplaxMonoidal.η (forgetF FZ)) ≫ (ρ_ a.to).hom ≫ f) := by rfl

/-- Evaluation formula for `ofTHom adj f`. -/
@[reassoc] theorem ofTHom_eval [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R)
    {a b : QuotCat adj} (f : a.to ⟶ b.to) :
    (a.to ◁ (forgetF FZ).map (ofTHom adj f)) ≫ quotEvalMor adj a b =
      (a.to ◁ Functor.OplaxMonoidal.η (forgetF FZ)) ≫ (ρ_ a.to).hom ≫ f := by
  rw [← quotAdj_homEquiv_symm_eq, ofTHom_def]
  exact ((quotAdj adj a).homEquiv (𝟙_ V) b.to).symm_apply_apply _

/-- `ofTHom` sends `𝟙 a.to` to `eId V a`. -/
@[simp] theorem ofTHom_id [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R) (a : QuotCat adj) :
    ofTHom adj (𝟙 a.to) = eId V a := by
  rw [ofTHom_def, Category.comp_id, QuotCat.eId_def, quotUnit_def]

/-- `ofTHom` sends composition in `T` to `unitComp` without assuming `IsIso η`. -/
theorem ofTHom_comp [FZ.OplaxMonoidal] (adj : forgetF FZ ⊣ R) {a b c : QuotCat adj}
    (f : a.to ⟶ b.to) (g : b.to ⟶ c.to) :
    ofTHom adj (f ≫ g) = unitComp V (ofTHom adj f) (ofTHom adj g) := by
  apply quotHom_ext_of_mate adj a c
  rw [ofTHom_eval, unitComp_def, Functor.map_comp, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, quotComp_mate_tensorHom_local]
  simp only [ofTHom_eval]
  (slice_rhs 4 6 => rw [← whisker_exchange]); simp only [Category.assoc]
  (slice_rhs 5 7 => rw [rightUnitor_naturality]); simp only [Category.assoc]
  slice_rhs 3 4 => rw [← associator_inv_naturality_right]
  slice_rhs 1 3 =>
    rw [unitors_inv_equal, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, ← Functor.OplaxMonoidal.right_unitality]
  have htri : (a.to ◁ (ρ_ ((forgetF FZ).obj (𝟙_ V))).inv) ≫
      (α_ a.to ((forgetF FZ).obj (𝟙_ V)) (𝟙_ T)).inv ≫
      (ρ_ (a.to ⊗ (forgetF FZ).obj (𝟙_ V))).hom = 𝟙 (a.to ⊗ (forgetF FZ).obj (𝟙_ V)) := by
    monoidal
  (slice_rhs 1 3 => rw [htri]); simp only [Category.id_comp, Category.assoc]

/-- `ofTHom` sends tensor product in `T` to `unitTensor` without assuming `IsIso η`. -/
theorem ofTHom_tensor [BraidedCategory V] [IsStrictMonoidal T]
    [FZ.OplaxMonoidal] [FZ.OplaxBraided]
    (adj : forgetF FZ ⊣ R) {a b c d : QuotCat adj} (f : a.to ⟶ c.to) (g : b.to ⟶ d.to) :
    ofTHom adj (a := QuotCat.of (a.to ⊗ b.to)) (b := QuotCat.of (c.to ⊗ d.to)) (f ⊗ₘ g) =
      unitTensor V (ofTHom adj f) (ofTHom adj g) := by
  apply quotHom_ext_of_mate adj (QuotCat.of (a.to ⊗ b.to)) (QuotCat.of (c.to ⊗ d.to))
  rw [ofTHom_eval]
  change (a.to ⊗ b.to) ◁ Functor.OplaxMonoidal.η (forgetF FZ) ≫
      (ρ_ (a.to ⊗ b.to)).hom ≫ (f ⊗ₘ g) =
    ((a.to ⊗ b.to) ◁ (forgetF FZ).map ((λ_ (𝟙_ V)).inv ≫
        (ofTHom adj f ⊗ₘ ofTHom adj g) ≫ quotTensorHom adj a b c d)) ≫
      quotEvalMor adj (QuotCat.of (a.to ⊗ b.to)) (QuotCat.of (c.to ⊗ d.to))
  rw [Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    quotTensorHom_mate_tensorHom]
  simp only [ofTHom_eval, ← Category.assoc]
  rw [← tensorHom_comp_tensorHom]; simp only [← Category.assoc]; congr 1
  simpa only [Category.assoc] using (quot_tensor_id_mate adj a b).symm

/-- `ofTHom` commutes with `eHomCast` via `eqToHom` on underlying objects in `T`. -/
@[reassoc]
theorem ofTHom_comp_eHomCast [BraidedCategory V] [IsStrictMonoidal T]
    [FZ.OplaxMonoidal] [FZ.OplaxBraided]
    (adj : forgetF FZ ⊣ R) {a a' b b' : QuotCat adj} (ha : a = a') (hb : b = b')
    (f : a.to ⟶ b.to) :
    ofTHom adj f ≫ eHomCast V ha hb = ofTHom adj
      (eqToHom (congrArg QuotCat.to ha.symm) ≫ f ≫ eqToHom (congrArg QuotCat.to hb)) := by
  subst ha hb; simp

/-- `ofTHom` sends `eqToHom h` to `eId V a ≫ eHomCast V rfl (QuotCat.ext h)`. -/
theorem ofTHom_eqToHom [BraidedCategory V] [IsStrictMonoidal T]
    [FZ.OplaxMonoidal] [FZ.OplaxBraided]
    (adj : forgetF FZ ⊣ R) {a b : QuotCat adj} (h : a.to = b.to) :
    ofTHom adj (eqToHom h) = eId V a ≫ eHomCast V rfl (QuotCat.ext h) := by
  have hab : a = b := QuotCat.ext h; subst hab; simp [ofTHom_id]

end OfTHom

/-! ### 4. Rigidity and Strict Duals (Lemma 6.10) -/

section QuotRigid

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
variable {T : Type u₁} [Category.{w'} T] [MonoidalCategory T] [IsStrictMonoidal T]
  [RigidCategory T]
variable {R : T ⥤ V} {FZ : V ⥤ RevCenter T} [FZ.OplaxMonoidal] [FZ.OplaxBraided]

private lemma quot_unitTensor_ofTHom_eHomCast (adj : forgetF FZ ⊣ R) {a b c d a' c' : QuotCat adj}
    (f : a.to ⟶ b.to) (g : c.to ⟶ d.to) (ha : vTensor V a c = a') (hc : vTensor V b d = c') :
    unitTensor V (ofTHom adj f) (ofTHom adj g) ≫ eHomCast V ha hc =
      ofTHom adj (a := QuotCat.of (a.to ⊗ c.to)) (b := QuotCat.of (b.to ⊗ d.to)) (f ⊗ₘ g) ≫
        eHomCast V ((quot_vTensor_eq adj a c).symm.trans ha)
          ((quot_vTensor_eq adj b d).symm.trans hc) := by
  rw [← ofTHom_tensor]; rfl

private lemma quot_unitTensor_eHomCast_right (adj : forgetF FZ ⊣ R) {a b c d a' c' : QuotCat adj}
    (f : a.to ⟶ b.to) (g : c.to ⟶ d.to) (ha : vTensor V a c = a') (hc : vTensor V b d = c') :
    unitTensor V (ofTHom adj f) (ofTHom adj g) ≫ eHomCast V ha hc =
      ofTHom adj (a := a') (b := QuotCat.of (b.to ⊗ d.to))
        (eqToHom (congrArg QuotCat.to ((quot_vTensor_eq adj a c).symm.trans ha).symm) ≫
          (f ⊗ₘ g)) ≫ eHomCast V rfl ((quot_vTensor_eq adj b d).symm.trans hc) := by
  rw [quot_unitTensor_ofTHom_eHomCast adj f g ha hc,
    ← eHomCast_trans V ((quot_vTensor_eq adj a c).symm.trans ha) rfl
      rfl ((quot_vTensor_eq adj b d).symm.trans hc),
    ← Category.assoc, ofTHom_comp_eHomCast]
  simp only [eqToHom_refl, Category.comp_id]

private lemma quot_unitTensor_eHomCast_left (adj : forgetF FZ ⊣ R) {a b c d a' c' : QuotCat adj}
    (f : a.to ⟶ b.to) (g : c.to ⟶ d.to) (ha : vTensor V a c = a') (hc : vTensor V b d = c') :
    unitTensor V (ofTHom adj f) (ofTHom adj g) ≫ eHomCast V ha hc =
      ofTHom adj (a := QuotCat.of (a.to ⊗ c.to)) (b := c')
        ((f ⊗ₘ g) ≫ eqToHom (congrArg QuotCat.to ((quot_vTensor_eq adj b d).symm.trans hc))) ≫
        eHomCast V ((quot_vTensor_eq adj a c).symm.trans ha) rfl := by
  rw [quot_unitTensor_ofTHom_eHomCast adj f g ha hc,
    ← eHomCast_trans V rfl ((quot_vTensor_eq adj a c).symm.trans ha)
      ((quot_vTensor_eq adj b d).symm.trans hc) rfl,
    ← Category.assoc, ofTHom_comp_eHomCast]
  simp only [eqToHom_refl, Category.id_comp]

private lemma unitComp_ofTHom_eHomCast_mid (adj : forgetF FZ ⊣ R) {a b₁ b₂ b' c : QuotCat adj}
    (hb₁ : b₁ = b') (hb₂ : b₂ = b') (f : a.to ⟶ b₁.to) (g : b₂.to ⟶ c.to) :
    unitComp V (ofTHom adj f ≫ eHomCast V rfl hb₁) (ofTHom adj g ≫ eHomCast V hb₂ rfl) =
      ofTHom adj (f ≫ eqToHom (congrArg QuotCat.to (hb₁.trans hb₂.symm)) ≫ g) := by
  subst hb₁ hb₂; simp [ofTHom_comp]

private lemma quot_zigzag_coev_ev (adj : forgetF FZ ⊣ R) (a b : QuotCat adj)
    (c₀ : 𝟙_ T ⟶ a.to ⊗ b.to) (e₀ : b.to ⊗ a.to ⟶ 𝟙_ T)
    (hc : (b.to ◁ c₀) ≫ (α_ b.to a.to b.to).inv ≫ (e₀ ▷ b.to) = (ρ_ b.to).hom ≫ (λ_ b.to).inv) :
    unitComp V (unitTensor V (eId V b) (ofTHom adj (a := QuotCat.of (𝟙_ T))
        (b := QuotCat.of (a.to ⊗ b.to)) c₀) ≫
        eHomCast V (tensor_vUnit V b) (vTensor_assoc V b a b).symm)
      (unitTensor V (ofTHom adj (a := QuotCat.of (b.to ⊗ a.to))
        (b := QuotCat.of (𝟙_ T)) e₀) (eId V b) ≫
        eHomCast V rfl (vUnit_tensor V b)) = eId V b := by
  have ha1 : vTensor V b (QuotCat.of (𝟙_ T)) = b := by simpa using tensor_vUnit V b
  have hc1 : vTensor V b (QuotCat.of (a.to ⊗ b.to)) = vTensor V (QuotCat.of (b.to ⊗ a.to)) b := by
    simpa using (vTensor_assoc V b a b).symm
  have hc2 : vTensor V (QuotCat.of (𝟙_ T)) b = b := by simpa using vUnit_tensor V b
  rw [← ofTHom_id adj b]
  change unitComp V (unitTensor V (ofTHom adj (𝟙 b.to)) (ofTHom adj (a := QuotCat.of (𝟙_ T))
        (b := QuotCat.of (a.to ⊗ b.to)) c₀) ≫ eHomCast V ha1 hc1)
      (unitTensor V (ofTHom adj (a := QuotCat.of (b.to ⊗ a.to))
        (b := QuotCat.of (𝟙_ T)) e₀) (ofTHom adj (𝟙 b.to)) ≫ eHomCast V rfl hc2) =
    ofTHom adj (𝟙 b.to)
  rw [quot_unitTensor_eHomCast_right adj (𝟙 b.to) c₀ ha1 hc1,
    quot_unitTensor_eHomCast_left adj e₀ (𝟙 b.to) rfl hc2, unitComp_ofTHom_eHomCast_mid adj _ _]
  congr 1; simp only [QuotCat.to_of, id_tensorHom, tensorHom_id, Category.assoc]
  rw [← IsStrictMonoidal.rightUnitor_inv_eq, ← IsStrictMonoidal.associator_inv_eq,
    ← IsStrictMonoidal.leftUnitor_hom_eq]
  (slice_lhs 2 4 => rw [hc]); simp

private lemma quot_zigzag_ev_coev (adj : forgetF FZ ⊣ R) (a b : QuotCat adj)
    (c₀ : 𝟙_ T ⟶ a.to ⊗ b.to) (e₀ : b.to ⊗ a.to ⟶ 𝟙_ T)
    (he : (c₀ ▷ a.to) ≫ (α_ a.to b.to a.to).hom ≫ (a.to ◁ e₀) = (λ_ a.to).hom ≫ (ρ_ a.to).inv) :
    unitComp V (unitTensor V (ofTHom adj (a := QuotCat.of (𝟙_ T))
        (b := QuotCat.of (a.to ⊗ b.to)) c₀) (eId V a) ≫
        eHomCast V (vUnit_tensor V a) (vTensor_assoc V a b a))
      (unitTensor V (eId V a) (ofTHom adj (a := QuotCat.of (b.to ⊗ a.to))
        (b := QuotCat.of (𝟙_ T)) e₀) ≫
        eHomCast V rfl (tensor_vUnit V a)) = eId V a := by
  have ha1 : vTensor V (QuotCat.of (𝟙_ T)) a = a := by simpa using vUnit_tensor V a
  have hc1 : vTensor V (QuotCat.of (a.to ⊗ b.to)) a = vTensor V a (QuotCat.of (b.to ⊗ a.to)) := by
    simpa using vTensor_assoc V a b a
  have hc2 : vTensor V a (QuotCat.of (𝟙_ T)) = a := by simpa using tensor_vUnit V a
  rw [← ofTHom_id adj a]
  change unitComp V (unitTensor V (ofTHom adj (a := QuotCat.of (𝟙_ T))
        (b := QuotCat.of (a.to ⊗ b.to)) c₀) (ofTHom adj (𝟙 a.to)) ≫ eHomCast V ha1 hc1)
      (unitTensor V (ofTHom adj (𝟙 a.to)) (ofTHom adj (a := QuotCat.of (b.to ⊗ a.to))
        (b := QuotCat.of (𝟙_ T)) e₀) ≫ eHomCast V rfl hc2) =
    ofTHom adj (𝟙 a.to)
  rw [quot_unitTensor_eHomCast_right adj c₀ (𝟙 a.to) ha1 hc1,
    quot_unitTensor_eHomCast_left adj (𝟙 a.to) e₀ rfl hc2, unitComp_ofTHom_eHomCast_mid adj _ _]
  congr 1; simp only [QuotCat.to_of, tensorHom_id, id_tensorHom, Category.assoc]
  rw [← IsStrictMonoidal.leftUnitor_inv_eq, ← IsStrictMonoidal.associator_hom_eq,
    ← IsStrictMonoidal.rightUnitor_hom_eq]
  (slice_lhs 2 4 => rw [he]); simp

/-- Left exact pairing `(QuotCat.of (ᘁc.to), c)` in `QuotCat adj` (Lemma 6.10,
`enriched.tex:3195-3202`). -/
@[instance_reducible]
noncomputable def quotLeftExactPairing (adj : forgetF FZ ⊣ R) (c : QuotCat adj) :
    VExactPairing V (QuotCat.of (ᘁc.to : T)) c where
  coev := ofTHom adj (a := QuotCat.of (𝟙_ T)) (b := QuotCat.of ((ᘁc.to : T) ⊗ c.to))
    (η_ (ᘁc.to : T) c.to)
  ev := ofTHom adj (a := QuotCat.of (c.to ⊗ (ᘁc.to : T))) (b := QuotCat.of (𝟙_ T))
    (ε_ (ᘁc.to : T) c.to)
  coev_ev := quot_zigzag_coev_ev adj (QuotCat.of (ᘁc.to : T)) c _ _
    (ExactPairing.coevaluation_evaluation (ᘁc.to : T) c.to)
  ev_coev := quot_zigzag_ev_coev adj (QuotCat.of (ᘁc.to : T)) c _ _
    (ExactPairing.evaluation_coevaluation (ᘁc.to : T) c.to)

/-- Right exact pairing `(c, QuotCat.of (c.toᘁ))` in `QuotCat adj` (Lemma 6.10,
`enriched.tex:3195-3202`). -/
@[instance_reducible]
noncomputable def quotRightExactPairing (adj : forgetF FZ ⊣ R) (c : QuotCat adj) :
    VExactPairing V c (QuotCat.of ((c.to)ᘁ : T)) where
  coev := ofTHom adj (a := QuotCat.of (𝟙_ T)) (b := QuotCat.of (c.to ⊗ (c.to)ᘁ))
    (η_ c.to ((c.to)ᘁ : T))
  ev := ofTHom adj (a := QuotCat.of ((c.to)ᘁ ⊗ c.to)) (b := QuotCat.of (𝟙_ T))
    (ε_ c.to ((c.to)ᘁ : T))
  coev_ev := quot_zigzag_coev_ev adj c (QuotCat.of ((c.to)ᘁ : T)) _ _
    (ExactPairing.coevaluation_evaluation c.to ((c.to)ᘁ : T))
  ev_coev := quot_zigzag_ev_coev adj c (QuotCat.of ((c.to)ᘁ : T)) _ _
    (ExactPairing.evaluation_coevaluation c.to ((c.to)ᘁ : T))

@[simp] theorem quotLeftExactPairing_coev (adj : forgetF FZ ⊣ R) (c : QuotCat adj) :
    (quotLeftExactPairing adj c).coev =
      ofTHom adj (a := QuotCat.of (𝟙_ T)) (b := QuotCat.of ((ᘁc.to : T) ⊗ c.to))
        (η_ (ᘁc.to : T) c.to) := by rfl

@[simp] theorem quotLeftExactPairing_ev (adj : forgetF FZ ⊣ R) (c : QuotCat adj) :
    (quotLeftExactPairing adj c).ev =
      ofTHom adj (a := QuotCat.of (c.to ⊗ (ᘁc.to : T))) (b := QuotCat.of (𝟙_ T))
        (ε_ (ᘁc.to : T) c.to) := by rfl

@[simp] theorem quotRightExactPairing_coev (adj : forgetF FZ ⊣ R) (c : QuotCat adj) :
    (quotRightExactPairing adj c).coev =
      ofTHom adj (a := QuotCat.of (𝟙_ T)) (b := QuotCat.of (c.to ⊗ (c.to)ᘁ))
        (η_ c.to ((c.to)ᘁ : T)) := by rfl

@[simp] theorem quotRightExactPairing_ev (adj : forgetF FZ ⊣ R) (c : QuotCat adj) :
    (quotRightExactPairing adj c).ev =
      ofTHom adj (a := QuotCat.of ((c.to)ᘁ ⊗ c.to)) (b := QuotCat.of (𝟙_ T))
        (ε_ c.to ((c.to)ᘁ : T)) := by rfl

/-- Left-rigid `V`-monoidal category structure on `QuotCat adj` (Lemma 6.10). -/
noncomputable instance instLeftRigidVMonoidalQuotCat (adj : forgetF FZ ⊣ R) :
    LeftRigidVMonoidal V (QuotCat adj) where
  leftDual c := QuotCat.of (ᘁc.to : T)
  leftExact c := quotLeftExactPairing adj c

/-- Right-rigid `V`-monoidal category structure on `QuotCat adj` (Lemma 6.10). -/
noncomputable instance instRightRigidVMonoidalQuotCat (adj : forgetF FZ ⊣ R) :
    RightRigidVMonoidal V (QuotCat adj) where
  rightDual c := QuotCat.of ((c.to)ᘁ : T)
  rightExact c := quotRightExactPairing adj c

/-- Rigid `V`-monoidal category structure on `QuotCat adj` (Lemma 6.10). -/
noncomputable instance instRigidVMonoidalQuotCat (adj : forgetF FZ ⊣ R) :
    RigidVMonoidal V (QuotCat adj) where

@[simp] theorem quot_leftDual_eq (adj : forgetF FZ ⊣ R) (c : QuotCat adj) :
    leftDual V c = QuotCat.of (ᘁc.to : T) := rfl

@[simp] theorem quot_rightDual_eq (adj : forgetF FZ ⊣ R) (c : QuotCat adj) :
    rightDual V c = QuotCat.of ((c.to)ᘁ : T) := rfl

theorem quot_leftDual_vTensor [StrictDuals T] (adj : forgetF FZ ⊣ R)
    (a b : QuotCat adj) :
    leftDual V (vTensor V a b) = vTensor V (leftDual V b) (leftDual V a) := by
  change QuotCat.of (ᘁ(a.to ⊗ b.to) : T) = QuotCat.of ((ᘁb.to : T) ⊗ (ᘁa.to : T))
  exact QuotCat.ext (StrictDuals.leftDual_tensor (C := T) a.to b.to)

theorem quot_rightDual_vTensor [StrictDuals T] (adj : forgetF FZ ⊣ R)
    (a b : QuotCat adj) :
    rightDual V (vTensor V a b) = vTensor V (rightDual V b) (rightDual V a) := by
  change QuotCat.of (((a.to ⊗ b.to)ᘁ : T)) = QuotCat.of (((b.to)ᘁ : T) ⊗ ((a.to)ᘁ : T))
  exact QuotCat.ext (StrictDuals.rightDual_tensor (C := T) a.to b.to)

end QuotRigid

end Papers.arxiv_1701_00567
