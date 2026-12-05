module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Forti, "A topological interpretation of three Leibnizian Principles within the Functional
Extensions", Logical Methods in Computer Science 14(3:5) (2018), arXiv:1712.06901v5,
https://arxiv.org/abs/1712.06901v5, DOI: 10.23638/LMCS-14(3:5)2018.
Original paper Copyright (c) 2018 Marco Forti, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1712_06901.Defs
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.Topology.WithTopology

import PaperLib.ModelTheory.Saturation.TupleEquivalence

/-!
# Parametric Extensions and the Full Transfer Principle

This module develops the multivariate parametric extension of functions and relations in a
functional extension (`starFun`, `starRel`), derives elementary transfer properties for unary maps
and the Boolean isomorphism $\mathcal{P}(X) \cong \mathcal{C}\ell({}^*X)$ onto clopen sets of the
$S$-topology, and proves the equivalence between functional extensions and complete elementary
extensions in the complete language `completeLanguage X`.

## Main declarations

- `exists_fin_puritz_factor`, `star_comp_tuple_eq_of_eq`: finite-tuple Puritz factorization and
  well-definedness of multivariate compositions.
- `starFun`, `starFun_eq`, `starFun_comp`, `starFun_unique`: canonical parametric extension of
  $n$-ary functions and its uniqueness.
- `starRel`, `mem_starRel_iff`, `starRel_comp_starFun`: canonical extension of $n$-ary relations
  and Boolean calculus.
- `injective_star_of_injective`, `surjective_star_of_surjective`, `bijective_star_of_bijective`:
  preservation of injectivity, surjectivity, and bijectivity in weak functional extensions.
- `starSetClopensOrderIso`: order isomorphism (hence Boolean algebra isomorphism) between
  $\mathcal{P}(X)$ and clopen subsets of `WithTopology XStar (sTopology ι star)`.
- `completeLanguage`, `completeStructure`, `toElementaryEmbedding`, `transfer_sentence`,
  `transfer_formula`: full first-order transfer principle for functional extensions.
- `starOfCompleteStructure`, `isWeakFunctionalExtension_of_elementaryEmbedding`,
  `isFunctionalExtension_of_elementaryEmbedding`, `starSet_of_elementaryEmbedding`: construction of
  a (weak) functional extension from any elementary embedding in the complete language.

## Source correspondence

- Section 1 (arXiv:1712.06901v5, LMCS 14(3:5) (2018)): `exists_fin_puritz_factor`,
  `star_comp_tuple_eq_of_eq`, `starFun`, `starFun_unique`, `starRel`,
  `injective_star_of_injective`, `surjective_star_of_surjective`, `bijective_star_of_bijective`,
  `starSetClopensOrderIso`.
- Theorem 1.2 (Section 1): `completeLanguage`, `completeStructure`, `toElementaryEmbedding`,
  `transfer_sentence`, `transfer_formula`, `starOfCompleteStructure`,
  `isWeakFunctionalExtension_of_elementaryEmbedding`,
  `isFunctionalExtension_of_elementaryEmbedding`, `starSet_of_elementaryEmbedding`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1712_06901

section MultivariateExtensions

variable {X XStar : Type*}

/-- Multivariate Puritz directedness: any finite tuple `ξ : Fin n → XStar` in a weak functional
extension factors as `ξ i = star (p i) ζ` through a single point `ζ : XStar` and unary maps
`p : Fin n → X → X`. -/
theorem exists_fin_puritz_factor [Nontrivial X] {ι : X → XStar}
    {star : (X → X) → (XStar → XStar)} [IsWeakFunctionalExtension ι star]
    {n : ℕ} (ξ : Fin n → XStar) :
    ∃ (p : Fin n → X → X) (ζ : XStar), ∀ i : Fin n, star (p i) ζ = ξ i := by
  induction n with
  | zero =>
    obtain ⟨x₀, _⟩ := exists_pair_ne X
    exact ⟨Fin.elim0, ι x₀, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨p', ζ', hp'⟩ := ih (ξ ∘ Fin.castSucc)
    obtain ⟨q₁, q₂, ζ, hq₁, hq₂⟩ :=
      IsWeakFunctionalExtension.puritz_directed (ι := ι) (star := star) ζ' (ξ (Fin.last n))
    refine ⟨Fin.snoc (fun i ↦ p' i ∘ q₁) q₂, ζ, Fin.lastCases ?_ ?_⟩
    · simpa [Fin.snoc_last] using hq₂
    · intro i
      simp only [Fin.snoc_castSucc, IsWeakFunctionalExtension.star_comp (ι := ι) (star := star),
        Function.comp_apply, hq₁]
      exact hp' i

/-- Well-definedness of parametric multivariate composition in a functional extension: if
`star (p i) ξ = star (q i) η` for all `i : Fin n`, then `star` commutes with composition with any
`F : (Fin n → X) → X`. -/
theorem star_comp_tuple_eq_of_eq [Nontrivial X] {ι : X → XStar}
    {star : (X → X) → (XStar → XStar)} [IsFunctionalExtension ι star]
    {n : ℕ} {p q : Fin n → X → X} {ξ η : XStar}
    (h : ∀ i : Fin n, star (p i) ξ = star (q i) η) (F : (Fin n → X) → X) :
    star (fun x ↦ F (fun i ↦ p i x)) ξ = star (fun x ↦ F (fun i ↦ q i x)) η := by
  obtain ⟨r₁, r₂, ζ, hr₁, hr₂⟩ :=
    IsWeakFunctionalExtension.puritz_directed (ι := ι) (star := star) ξ η
  let p' : Fin n → X → X := fun i ↦ p i ∘ r₁
  let q' : Fin n → X → X := fun i ↦ q i ∘ r₂
  have hcomp_eq : ∀ i : Fin n, star (p' i) ζ = star (q' i) ζ := by
    intro i
    dsimp only [p', q']
    rw [IsWeakFunctionalExtension.star_comp (ι := ι) (star := star),
      IsWeakFunctionalExtension.star_comp (ι := ι) (star := star), Function.comp_apply,
      Function.comp_apply, hr₁, hr₂]
    exact h i
  have hmem_i : ∀ i : Fin n,
      {x : X | p' i x = q' i x} ∈ (pointUltrafilter ι star ζ : Filter X) := by
    intro i
    change {x : X | p' i x = q' i x} ∈ pointUltrafilter ι star ζ
    rw [mem_pointUltrafilter_iff, mem_starSet_eq_iff]
    exact hcomp_eq i
  have hinter : (⋂ i : Fin n, {x : X | p' i x = q' i x}) ∈
      (pointUltrafilter ι star ζ : Filter X) :=
    Filter.iInter_mem.mpr hmem_i
  have hFmem : {x : X | F (fun i ↦ p' i x) = F (fun i ↦ q' i x)} ∈
      pointUltrafilter ι star ζ := by
    refine Filter.mem_of_superset hinter ?_
    intro x hx
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hx ⊢
    exact congrArg F (funext hx)
  rw [mem_pointUltrafilter_iff, mem_starSet_eq_iff] at hFmem
  have hp_comp : (fun x ↦ F (fun i ↦ p' i x)) = (fun x ↦ F (fun i ↦ p i x)) ∘ r₁ := rfl
  have hq_comp : (fun x ↦ F (fun i ↦ q' i x)) = (fun x ↦ F (fun i ↦ q i x)) ∘ r₂ := rfl
  rw [hp_comp, hq_comp, IsWeakFunctionalExtension.star_comp (ι := ι) (star := star),
    IsWeakFunctionalExtension.star_comp (ι := ι) (star := star), Function.comp_apply,
    Function.comp_apply, hr₁, hr₂] at hFmem
  exact hFmem

/-- Canonical parametric extension of an $n$-ary function `F : (Fin n → X) → X` to
`Fin n → XStar`, defined by choosing a Puritz factorization of the argument tuple. -/
noncomputable def starFun [Nontrivial X] (ι : X → XStar) (star : (X → X) → (XStar → XStar))
    [IsFunctionalExtension ι star] {n : ℕ} (F : (Fin n → X) → X) (ξ : Fin n → XStar) :
    XStar :=
  let h := exists_fin_puritz_factor (ι := ι) (star := star) ξ
  let p := Classical.choose h
  let ζ := Classical.choose (Classical.choose_spec h)
  star (fun x ↦ F (fun i ↦ p i x)) ζ

/-- Evaluation of `starFun ι star F ξ` via any Puritz factorization `∀ i, star (p i) ζ = ξ i`. -/
theorem starFun_eq [Nontrivial X] {ι : X → XStar} {star : (X → X) → (XStar → XStar)}
    [IsFunctionalExtension ι star] {n : ℕ} (F : (Fin n → X) → X) {ξ : Fin n → XStar}
    {p : Fin n → X → X} {ζ : XStar} (hp : ∀ i : Fin n, star (p i) ζ = ξ i) :
    starFun ι star F ξ = star (fun x ↦ F (fun i ↦ p i x)) ζ := by
  let h := exists_fin_puritz_factor (ι := ι) (star := star) ξ
  let p₀ := Classical.choose h
  let ζ₀ := Classical.choose (Classical.choose_spec h)
  have hp₀ : ∀ i : Fin n, star (p₀ i) ζ₀ = ξ i :=
    Classical.choose_spec (Classical.choose_spec h)
  exact star_comp_tuple_eq_of_eq (ι := ι) (fun i ↦ (hp₀ i).trans (hp i).symm) F

@[simp]
theorem starFun_iota [Nontrivial X] {ι : X → XStar} {star : (X → X) → (XStar → XStar)}
    [IsFunctionalExtension ι star] {n : ℕ} (F : (Fin n → X) → X) (x : Fin n → X) :
    starFun ι star F (ι ∘ x) = ι (F x) := by
  obtain ⟨a, _⟩ := exists_pair_ne X
  have hp : ∀ i : Fin n, star (fun _ ↦ x i) (ι a) = (ι ∘ x) i := fun i ↦
    IsWeakFunctionalExtension.star_iota (ι := ι) (star := star) (fun _ ↦ x i) a
  rw [starFun_eq F hp, IsWeakFunctionalExtension.star_iota (ι := ι) (star := star)]

@[simp]
theorem starFun_unary [Nontrivial X] {ι : X → XStar} {star : (X → X) → (XStar → XStar)}
    [IsFunctionalExtension ι star] (f : X → X) (ξ : XStar) :
    starFun ι star (fun v : Fin 1 → X ↦ f (v 0)) (fun _ ↦ ξ) = star f ξ := by
  have hp : ∀ _ : Fin 1, star id ξ = ξ := fun _ ↦ star_id_apply (ι := ι) (star := star) ξ
  exact starFun_eq (fun v : Fin 1 → X ↦ f (v 0)) hp

/-- `starFun` preserves arbitrary multivariate function compositions. -/
theorem starFun_comp [Nontrivial X] {ι : X → XStar} {star : (X → X) → (XStar → XStar)}
    [IsFunctionalExtension ι star] {m n : ℕ} (F : (Fin m → X) → X)
    (G : Fin m → (Fin n → X) → X) (ξ : Fin n → XStar) :
    starFun ι star F (fun i ↦ starFun ι star (G i) ξ) =
      starFun ι star (fun x ↦ F (fun i ↦ G i x)) ξ := by
  obtain ⟨p, ζ, hp⟩ := exists_fin_puritz_factor (ι := ι) (star := star) ξ
  have hG : ∀ i : Fin m, star (fun x ↦ G i (fun j ↦ p j x)) ζ = starFun ι star (G i) ξ :=
    fun i ↦ (starFun_eq (G i) hp).symm
  rw [starFun_eq F hG, starFun_eq (fun x ↦ F (fun i ↦ G i x)) hp]

/-- Uniqueness of multivariate extensions extending unary `star` and preserving compositions with
tuples of unary functions. -/
theorem starFun_unique [Nontrivial X] {ι : X → XStar} {star : (X → X) → (XStar → XStar)}
    [IsFunctionalExtension ι star]
    (ext : ∀ {m : ℕ}, ((Fin m → X) → X) → (Fin m → XStar) → XStar)
    (hunary : ∀ (f : X → X) (ξ : XStar),
      ext (fun v : Fin 1 → X ↦ f (v 0)) (fun _ ↦ ξ) = star f ξ)
    (hcomp : ∀ {m : ℕ} (F : (Fin m → X) → X) (p : Fin m → X → X) (ζ : XStar),
      ext (fun v : Fin 1 → X ↦ F (fun i ↦ p i (v 0))) (fun _ ↦ ζ) =
        ext F (fun i ↦ ext (fun v : Fin 1 → X ↦ p i (v 0)) (fun _ ↦ ζ)))
    {n : ℕ} (F : (Fin n → X) → X) (ξ : Fin n → XStar) :
    ext F ξ = starFun ι star F ξ := by
  obtain ⟨p, ζ, hp⟩ := exists_fin_puritz_factor (ι := ι) (star := star) ξ
  have hxi : ξ = fun i ↦ ext (fun v : Fin 1 → X ↦ p i (v 0)) (fun _ ↦ ζ) := by
    funext i
    rw [hunary (p i) ζ, hp i]
  calc
    ext F ξ = ext F (fun i ↦ ext (fun v : Fin 1 → X ↦ p i (v 0)) (fun _ ↦ ζ)) := by
      nth_rw 1 [hxi]
    _ = ext (fun v : Fin 1 → X ↦ F (fun i ↦ p i (v 0))) (fun _ ↦ ζ) := (hcomp F p ζ).symm
    _ = star (fun x ↦ F (fun i ↦ p i x)) ζ := hunary (fun x ↦ F (fun i ↦ p i x)) ζ
    _ = starFun ι star F ξ := (starFun_eq F hp).symm

/-- Canonical parametric extension of an $n$-ary relation `R : (Fin n → X) → Prop` to
`Fin n → XStar`. -/
def starRel (ι : X → XStar) (star : (X → X) → (XStar → XStar))
    {n : ℕ} (R : (Fin n → X) → Prop) : Set (Fin n → XStar) :=
  {ξ | ∀ (p : Fin n → X → X) (ζ : XStar),
    (∀ i : Fin n, star (p i) ζ = ξ i) → ζ ∈ starSet ι star {x | R (fun i ↦ p i x)}}

/-- Definitional unfolding of `starRel`. -/
lemma starRel_def (ι : X → XStar) (star : (X → X) → (XStar → XStar))
    {n : ℕ} (R : (Fin n → X) → Prop) :
    starRel ι star R =
      {ξ | ∀ (p : Fin n → X → X) (ζ : XStar),
        (∀ i : Fin n, star (p i) ζ = ξ i) → ζ ∈ starSet ι star {x | R (fun i ↦ p i x)}} :=
  rfl

/-- Membership in `starRel ι star R` can be checked using any Puritz factorization
`∀ i, star (p i) ζ = ξ i`. -/
theorem mem_starRel_iff [Nontrivial X] {ι : X → XStar} {star : (X → X) → (XStar → XStar)}
    [IsFunctionalExtension ι star] {n : ℕ} {R : (Fin n → X) → Prop} {ξ : Fin n → XStar}
    {p : Fin n → X → X} {ζ : XStar} (hp : ∀ i : Fin n, star (p i) ζ = ξ i) :
    ξ ∈ starRel ι star R ↔ ζ ∈ starSet ι star {x | R (fun i ↦ p i x)} := by
  classical
  constructor
  · intro h
    exact h p ζ hp
  · intro hζ q η hq
    obtain ⟨z₀, z₁, hz⟩ := exists_pair_ne X
    rw [mem_starSet_iff hz] at hζ ⊢
    let F : (Fin n → X) → X := fun v ↦ if R v then z₁ else z₀
    have hcomp_eq : star (fun x ↦ F (fun i ↦ p i x)) ζ =
        star (fun x ↦ F (fun i ↦ q i x)) η :=
      star_comp_tuple_eq_of_eq (ι := ι) (fun i ↦ (hp i).trans (hq i).symm) F
    exact hcomp_eq.symm.trans hζ

@[simp]
theorem iota_comp_mem_starRel_iff [Nontrivial X] {ι : X → XStar}
    {star : (X → X) → (XStar → XStar)} [IsFunctionalExtension ι star]
    {n : ℕ} (R : (Fin n → X) → Prop) (x : Fin n → X) :
    (ι ∘ x) ∈ starRel ι star R ↔ R x := by
  obtain ⟨a, _⟩ := exists_pair_ne X
  have hp : ∀ i : Fin n, star (fun _ ↦ x i) (ι a) = (ι ∘ x) i := fun i ↦
    IsWeakFunctionalExtension.star_iota (ι := ι) (star := star) (fun _ ↦ x i) a
  rw [mem_starRel_iff hp, iota_mem_starSet_iff]
  rfl

/-- Unary specialization of `starRel`: `(fun _ ↦ ξ) ∈ starRel ι star (fun v ↦ v 0 ∈ A)` if and
only if `ξ ∈ starSet ι star A`. -/
theorem mem_starRel_unary_iff [Nontrivial X] {ι : X → XStar}
    {star : (X → X) → (XStar → XStar)} [IsFunctionalExtension ι star]
    (A : Set X) (ξ : XStar) :
    (fun _ : Fin 1 ↦ ξ) ∈ starRel ι star (fun v : Fin 1 → X ↦ v 0 ∈ A) ↔
      ξ ∈ starSet ι star A := by
  have hp : ∀ _ : Fin 1, star id ξ = ξ := fun _ ↦ star_id_apply (ι := ι) (star := star) ξ
  rw [mem_starRel_iff hp]
  rfl

/-- Substitutions of `starFun` inside `starRel` correspond to pulling back relations along
function tuples. -/
theorem starRel_comp_starFun [Nontrivial X] {ι : X → XStar}
    {star : (X → X) → (XStar → XStar)} [IsFunctionalExtension ι star]
    {m n : ℕ} (R : (Fin m → X) → Prop) (G : Fin m → (Fin n → X) → X)
    (ξ : Fin n → XStar) :
    (fun i ↦ starFun ι star (G i) ξ) ∈ starRel ι star R ↔
      ξ ∈ starRel ι star (fun x ↦ R (fun i ↦ G i x)) := by
  obtain ⟨p, ζ, hp⟩ := exists_fin_puritz_factor (ι := ι) (star := star) ξ
  have hG : ∀ i : Fin m, star (fun x ↦ G i (fun j ↦ p j x)) ζ = starFun ι star (G i) ξ :=
    fun i ↦ (starFun_eq (G i) hp).symm
  rw [mem_starRel_iff hG, mem_starRel_iff hp]

/-- Characterization of `starRel ι star R` via the `starFun` extension of the characteristic
function of `R`. -/
theorem mem_starRel_iff_starFun_eq [Nontrivial X] {ι : X → XStar}
    {star : (X → X) → (XStar → XStar)} [IsFunctionalExtension ι star]
    {n : ℕ} {R : (Fin n → X) → Prop} {z₀ z₁ : X} (hz : z₀ ≠ z₁) (ξ : Fin n → XStar) :
    ξ ∈ starRel ι star R ↔
      starFun ι star (fun v ↦ by classical exact if R v then z₁ else z₀) ξ = ι z₁ := by
  obtain ⟨p, ζ, hp⟩ := exists_fin_puritz_factor (ι := ι) (star := star) ξ
  rw [mem_starRel_iff hp, mem_starSet_iff hz, starFun_eq _ hp]
  rfl

@[simp]
theorem starRel_empty [Nontrivial X] {ι : X → XStar} {star : (X → X) → (XStar → XStar)}
    [IsFunctionalExtension ι star] {n : ℕ} :
    starRel ι star (fun _ : Fin n → X ↦ False) = ∅ := by
  ext ξ
  obtain ⟨p, ζ, hp⟩ := exists_fin_puritz_factor (ι := ι) (star := star) ξ
  simp only [Set.mem_empty_iff_false, mem_starRel_iff hp]
  change ζ ∈ starSet ι star ∅ ↔ False
  simp

@[simp]
theorem starRel_univ [Nontrivial X] {ι : X → XStar} {star : (X → X) → (XStar → XStar)}
    [IsFunctionalExtension ι star] {n : ℕ} :
    starRel ι star (fun _ : Fin n → X ↦ True) = Set.univ := by
  ext ξ
  obtain ⟨p, ζ, hp⟩ := exists_fin_puritz_factor (ι := ι) (star := star) ξ
  simp only [Set.mem_univ, mem_starRel_iff hp]
  change ζ ∈ starSet ι star Set.univ ↔ True
  simp

@[simp]
theorem starRel_compl [Nontrivial X] {ι : X → XStar} {star : (X → X) → (XStar → XStar)}
    [IsFunctionalExtension ι star] {n : ℕ} (R : (Fin n → X) → Prop) :
    starRel ι star (fun x ↦ ¬ R x) = (starRel ι star R)ᶜ := by
  ext ξ
  obtain ⟨p, ζ, hp⟩ := exists_fin_puritz_factor (ι := ι) (star := star) ξ
  simp only [Set.mem_compl_iff, mem_starRel_iff hp]
  change ζ ∈ starSet ι star ({x | R (fun i ↦ p i x)}ᶜ) ↔ _
  simp

@[simp]
theorem starRel_inter [Nontrivial X] {ι : X → XStar} {star : (X → X) → (XStar → XStar)}
    [IsFunctionalExtension ι star] {n : ℕ} (R S : (Fin n → X) → Prop) :
    starRel ι star (fun x ↦ R x ∧ S x) = starRel ι star R ∩ starRel ι star S := by
  ext ξ
  obtain ⟨p, ζ, hp⟩ := exists_fin_puritz_factor (ι := ι) (star := star) ξ
  simp only [Set.mem_inter_iff, mem_starRel_iff hp]
  change ζ ∈ starSet ι star ({x | R (fun i ↦ p i x)} ∩ {x | S (fun i ↦ p i x)}) ↔ _
  simp

@[simp]
theorem starRel_union [Nontrivial X] {ι : X → XStar} {star : (X → X) → (XStar → XStar)}
    [IsFunctionalExtension ι star] {n : ℕ} (R S : (Fin n → X) → Prop) :
    starRel ι star (fun x ↦ R x ∨ S x) = starRel ι star R ∪ starRel ι star S := by
  ext ξ
  obtain ⟨p, ζ, hp⟩ := exists_fin_puritz_factor (ι := ι) (star := star) ξ
  simp only [Set.mem_union, mem_starRel_iff hp]
  change ζ ∈ starSet ι star ({x | R (fun i ↦ p i x)} ∪ {x | S (fun i ↦ p i x)}) ↔ _
  simp

/-- `starRel ι star` is monotone with respect to pointwise implication of predicates. -/
theorem starRel_mono [Nontrivial X] {ι : X → XStar} {star : (X → X) → (XStar → XStar)}
    [IsFunctionalExtension ι star] {n : ℕ} :
    Monotone (starRel ι star (n := n)) := by
  intro R S hRS ξ hξ
  obtain ⟨p, ζ, hp⟩ := exists_fin_puritz_factor (ι := ι) (star := star) ξ
  rw [mem_starRel_iff hp] at hξ ⊢
  exact starSet_mono (fun x hx ↦ hRS (fun i ↦ p i x) hx) hξ

end MultivariateExtensions

section EasyTransferAndBooleanIso

variable {X XStar : Type*}

/-- In any weak functional extension, `star f` is injective whenever `f` is injective. -/
theorem injective_star_of_injective [Nontrivial X] {ι : X → XStar}
    {star : (X → X) → (XStar → XStar)} [IsWeakFunctionalExtension ι star]
    {f : X → X} (hf : Function.Injective f) : Function.Injective (star f) := by
  classical
  have hleft : Function.invFun f ∘ f = id := funext (Function.leftInverse_invFun hf)
  refine Function.LeftInverse.injective (g := star (Function.invFun f)) ?_
  intro ξ
  calc
    star (Function.invFun f) (star f ξ) = (star (Function.invFun f) ∘ star f) ξ := rfl
    _ = star (Function.invFun f ∘ f) ξ := by
      rw [← IsWeakFunctionalExtension.star_comp (ι := ι) (star := star)]
    _ = star id ξ := by rw [hleft]
    _ = ξ := star_id_apply (ι := ι) (star := star) ξ

/-- In any weak functional extension, `star f` is surjective whenever `f` is surjective. -/
theorem surjective_star_of_surjective [Nontrivial X] {ι : X → XStar}
    {star : (X → X) → (XStar → XStar)} [IsWeakFunctionalExtension ι star]
    {f : X → X} (hf : Function.Surjective f) : Function.Surjective (star f) := by
  have hright : f ∘ Function.surjInv hf = id := funext (Function.surjInv_eq hf)
  refine Function.RightInverse.surjective (g := star (Function.surjInv hf)) ?_
  intro ξ
  calc
    star f (star (Function.surjInv hf) ξ) = (star f ∘ star (Function.surjInv hf)) ξ := rfl
    _ = star (f ∘ Function.surjInv hf) ξ := by
      rw [← IsWeakFunctionalExtension.star_comp (ι := ι) (star := star)]
    _ = star id ξ := by rw [hright]
    _ = ξ := star_id_apply (ι := ι) (star := star) ξ

/-- In any weak functional extension, `star f` is bijective whenever `f` is bijective. -/
theorem bijective_star_of_bijective [Nontrivial X] {ι : X → XStar}
    {star : (X → X) → (XStar → XStar)} [IsWeakFunctionalExtension ι star]
    {f : X → X} (hf : Function.Bijective f) : Function.Bijective (star f) :=
  ⟨injective_star_of_injective (ι := ι) (star := star) hf.1,
    surjective_star_of_surjective (ι := ι) (star := star) hf.2⟩

/-- Order isomorphism (and hence Boolean algebra isomorphism) between `Set X` and the clopen
subsets of `XStar` equipped with the $S$-topology, sending `A` to `starSet ι star A`. -/
def starSetClopensOrderIso [Nontrivial X] (ι : X → XStar)
    (star : (X → X) → (XStar → XStar)) [IsWeakFunctionalExtension ι star] :
    Set X ≃o TopologicalSpace.Clopens (WithTopology XStar (sTopology ι star)) where
  toFun A :=
    let hcl : IsClopen (WithTopology.ofTopology ⁻¹' starSet ι star A) :=
      ⟨(WithTopology.isClosed_iff (sTopology ι star)).mpr (isClosed_starSet A),
        (WithTopology.isOpen_iff (sTopology ι star)).mpr (isOpen_starSet A)⟩
    ⟨WithTopology.ofTopology ⁻¹' starSet ι star A, hcl⟩
  invFun W :=
    ι ⁻¹' (WithTopology.toTopology (sTopology ι star) ⁻¹'
      (W : Set (WithTopology XStar (sTopology ι star))))
  left_inv A := by
    ext x
    exact iota_mem_starSet_iff A x
  right_inv W := by
    apply TopologicalSpace.Clopens.ext
    have hclopen : @IsClopen XStar (sTopology ι star)
        (WithTopology.toTopology (sTopology ι star) ⁻¹' (W : Set _)) :=
      ⟨(WithTopology.isClosed_iff (sTopology ι star)).mp W.isClosed,
        (WithTopology.isOpen_iff (sTopology ι star)).mp W.isOpen⟩
    have hEq := (isClopen_iff_eq_starSet_preimage (ι := ι) (star := star) _).mp hclopen
    ext ξ
    change ξ.ofTopology ∈ starSet ι star _ ↔ ξ ∈ (W : Set _)
    rw [← hEq]
    rfl
  map_rel_iff' {A B} := by
    change WithTopology.ofTopology ⁻¹' starSet ι star A ⊆
        WithTopology.ofTopology ⁻¹' starSet ι star B ↔ A ⊆ B
    constructor
    · intro hsub
      refine (starSet_subset_starSet_iff (ι := ι) (star := star)).mp fun ξ hξ ↦ ?_
      exact @hsub (WithTopology.toTopology (sTopology ι star) ξ) hξ
    · intro hAB
      exact Set.preimage_mono (starSet_mono hAB)

@[simp]
theorem mem_starSetClopensOrderIso_iff [Nontrivial X] {ι : X → XStar}
    {star : (X → X) → (XStar → XStar)} [IsWeakFunctionalExtension ι star]
    (A : Set X) (ξ : WithTopology XStar (sTopology ι star)) :
    ξ ∈ starSetClopensOrderIso ι star A ↔ ξ.ofTopology ∈ starSet ι star A :=
  Iff.rfl

@[simp]
theorem coe_starSetClopensOrderIso [Nontrivial X] {ι : X → XStar}
    {star : (X → X) → (XStar → XStar)} [IsWeakFunctionalExtension ι star] (A : Set X) :
    (starSetClopensOrderIso ι star A : Set (WithTopology XStar (sTopology ι star))) =
      WithTopology.ofTopology ⁻¹' starSet ι star A :=
  rfl

@[simp]
theorem starSetClopensOrderIso_symm_apply [Nontrivial X] {ι : X → XStar}
    {star : (X → X) → (XStar → XStar)} [IsWeakFunctionalExtension ι star]
    (W : TopologicalSpace.Clopens (WithTopology XStar (sTopology ι star))) :
    (starSetClopensOrderIso ι star).symm W =
      ι ⁻¹' (WithTopology.toTopology (sTopology ι star) ⁻¹' (W : Set _)) :=
  rfl

/-- `starSetClopensOrderIso` maps `⊤` (`Set.univ`) to `⊤`. -/
theorem starSetClopensOrderIso_top [Nontrivial X] (ι : X → XStar)
    (star : (X → X) → (XStar → XStar)) [IsWeakFunctionalExtension ι star] :
    starSetClopensOrderIso ι star ⊤ = ⊤ :=
  OrderIso.map_top (starSetClopensOrderIso ι star)

/-- `starSetClopensOrderIso` maps `⊥` (`∅`) to `⊥`. -/
theorem starSetClopensOrderIso_bot [Nontrivial X] (ι : X → XStar)
    (star : (X → X) → (XStar → XStar)) [IsWeakFunctionalExtension ι star] :
    starSetClopensOrderIso ι star ⊥ = ⊥ :=
  OrderIso.map_bot (starSetClopensOrderIso ι star)

/-- `starSetClopensOrderIso` preserves binary unions (`⊔`). -/
theorem starSetClopensOrderIso_sup [Nontrivial X] (ι : X → XStar)
    (star : (X → X) → (XStar → XStar)) [IsWeakFunctionalExtension ι star] (A B : Set X) :
    starSetClopensOrderIso ι star (A ⊔ B) =
      starSetClopensOrderIso ι star A ⊔ starSetClopensOrderIso ι star B :=
  OrderIso.map_sup (starSetClopensOrderIso ι star) A B

/-- `starSetClopensOrderIso` preserves binary intersections (`⊓`). -/
theorem starSetClopensOrderIso_inf [Nontrivial X] (ι : X → XStar)
    (star : (X → X) → (XStar → XStar)) [IsWeakFunctionalExtension ι star] (A B : Set X) :
    starSetClopensOrderIso ι star (A ⊓ B) =
      starSetClopensOrderIso ι star A ⊓ starSetClopensOrderIso ι star B :=
  OrderIso.map_inf (starSetClopensOrderIso ι star) A B

/-- `starSetClopensOrderIso` preserves set complements (`ᶜ`). -/
theorem starSetClopensOrderIso_compl [Nontrivial X] (ι : X → XStar)
    (star : (X → X) → (XStar → XStar)) [IsWeakFunctionalExtension ι star] (A : Set X) :
    starSetClopensOrderIso ι star Aᶜ = (starSetClopensOrderIso ι star A)ᶜ := by
  ext ξ
  simp [starSet_compl]

/-- `starSetClopensOrderIso` preserves set differences (`\`). -/
theorem starSetClopensOrderIso_sdiff [Nontrivial X] (ι : X → XStar)
    (star : (X → X) → (XStar → XStar)) [IsWeakFunctionalExtension ι star] (A B : Set X) :
    starSetClopensOrderIso ι star (A \ B) =
      starSetClopensOrderIso ι star A \ starSetClopensOrderIso ι star B := by
  ext ξ
  simp [starSet_sdiff]

end EasyTransferAndBooleanIso

section CompleteLanguageAndTransfer

open FirstOrder.Language
open scoped FirstOrder Cardinal

universe u v

/-- The complete first-order language of a type `X`: function symbols of arity `n` are all maps
`(Fin n → X) → X`, and relation symbols of arity `n` are all predicates `(Fin n → X) → Prop`. -/
def completeLanguage (X : Type u) : FirstOrder.Language.{u, u} where
  Functions n := (Fin n → X) → X
  Relations n := (Fin n → X) → Prop

/-- Canonical `(completeLanguage X)`-structure on `X` itself, interpreting every function and
relation symbol by itself. -/
instance instStructureCompleteLanguageSelf (X : Type u) : (completeLanguage X).Structure X where
  funMap F := F
  RelMap R := R

@[simp]
lemma instStructureCompleteLanguageSelf_funMap {X : Type u} {n : ℕ}
    (F : (completeLanguage X).Functions n) (x : Fin n → X) :
    Structure.funMap (L := completeLanguage X) F x = (F : (Fin n → X) → X) x :=
  rfl

@[simp]
lemma instStructureCompleteLanguageSelf_relMap {X : Type u} {n : ℕ}
    (R : (completeLanguage X).Relations n) (x : Fin n → X) :
    Structure.RelMap (L := completeLanguage X) R x ↔ (R : (Fin n → X) → Prop) x :=
  Iff.rfl

/-- Canonical `(completeLanguage X)`-structure on a functional extension `XStar`, interpreting
`n`-ary function symbols by `starFun ι star` and `n`-ary relation symbols by `starRel ι star`. -/
@[instance_reducible]
noncomputable def completeStructure {X : Type u} {XStar : Type v} [Nontrivial X]
    (ι : X → XStar) (star : (X → X) → (XStar → XStar)) [IsFunctionalExtension ι star] :
    (completeLanguage X).Structure XStar where
  funMap F := starFun ι star (fun x ↦ F x)
  RelMap R ξ := ξ ∈ starRel ι star (fun x ↦ R x)

@[simp]
lemma completeStructure_funMap {X : Type u} {XStar : Type v} [Nontrivial X]
    (ι : X → XStar) (star : (X → X) → (XStar → XStar)) [IsFunctionalExtension ι star]
    {n : ℕ} (F : (completeLanguage X).Functions n) (ξ : Fin n → XStar) :
    @Structure.funMap (completeLanguage X) XStar (completeStructure ι star) n F ξ =
      starFun ι star (fun x : Fin n → X ↦ F x) ξ :=
  rfl

@[simp]
lemma completeStructure_relMap {X : Type u} {XStar : Type v} [Nontrivial X]
    (ι : X → XStar) (star : (X → X) → (XStar → XStar)) [IsFunctionalExtension ι star]
    {n : ℕ} (R : (completeLanguage X).Relations n) (ξ : Fin n → XStar) :
    @Structure.RelMap (completeLanguage X) XStar (completeStructure ι star) n R ξ ↔
      ξ ∈ starRel ι star (fun x : Fin n → X ↦ R x) :=
  Iff.rfl

/-- Term realization in `completeStructure ι star` agrees with `starFun ι star` applied to the
term evaluation function on `X`. -/
theorem realize_term_completeStructure {X : Type u} {XStar : Type v} [Nontrivial X]
    (ι : X → XStar) (star : (X → X) → (XStar → XStar)) [IsFunctionalExtension ι star]
    {n : ℕ} (t : (completeLanguage X).Term (Fin n)) (ξ : Fin n → XStar) :
    @Term.realize (completeLanguage X) XStar (completeStructure ι star) (Fin n) ξ t =
      starFun ι star (fun x ↦ t.realize x) ξ := by
  let _ : (completeLanguage X).Structure XStar := completeStructure ι star
  induction t with
  | var k =>
    obtain ⟨p, ζ, hp⟩ := exists_fin_puritz_factor (ι := ι) (star := star) ξ
    rw [Term.realize_var, starFun_eq _ hp]
    simpa using (hp k).symm
  | func F ts ih =>
    simp only [Term.realize_func, completeStructure_funMap,
      instStructureCompleteLanguageSelf_funMap]
    have hts : (fun i ↦ @Term.realize (completeLanguage X) XStar
        (completeStructure ι star) (Fin n) ξ (ts i)) =
        fun i ↦ starFun ι star (fun x ↦ (ts i).realize x) ξ :=
      funext ih
    rw [hts, starFun_comp]

private lemma starFun_eq_starFun_iff {X : Type u} {XStar : Type v} [Nontrivial X]
    {ι : X → XStar} {star : (X → X) → (XStar → XStar)} [IsFunctionalExtension ι star]
    {n : ℕ} (F₁ F₂ : (Fin n → X) → X) (ξ : Fin n → XStar) :
    starFun ι star F₁ ξ = starFun ι star F₂ ξ ↔
      ξ ∈ starRel ι star (fun u ↦ F₁ u = F₂ u) := by
  obtain ⟨p, ζ, hp⟩ := exists_fin_puritz_factor (ι := ι) (star := star) ξ
  rw [starFun_eq F₁ hp, starFun_eq F₂ hp, mem_starRel_iff hp, mem_starSet_eq_iff]

private lemma fin_snoc_comp_castAdd {α : Type*} {k n : ℕ} (u : Fin (k + n) → α) (x : α) :
    Fin.snoc u x ∘ Fin.castAdd (n + 1) = u ∘ Fin.castAdd n := by
  funext i
  have hcast : Fin.castAdd (n + 1) i = Fin.castSucc (Fin.castAdd n i) := by ext; simp
  rw [Function.comp_apply, hcast, Fin.snoc_castSucc, Function.comp_apply]

private lemma fin_snoc_comp_natAdd {α : Type*} {k n : ℕ} (u : Fin (k + n) → α) (x : α) :
    Fin.snoc u x ∘ Fin.natAdd k = Fin.snoc (u ∘ Fin.natAdd k) x := by
  funext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · have hlast : Fin.natAdd k (Fin.last n) = Fin.last (k + n) := by ext; simp
    rw [Function.comp_apply, hlast, Fin.snoc_last, Fin.snoc_last]
  · have hsucc : Fin.natAdd k i.castSucc = Fin.castSucc (Fin.natAdd k i) := by ext; simp
    rw [Function.comp_apply, hsucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Function.comp_apply]

/-- Bounded-formula realization in `completeStructure ι star` is characterized by membership in
the corresponding `starRel` set. -/
theorem realize_boundedFormula_completeStructure {X : Type u} {XStar : Type v} [Nontrivial X]
    (ι : X → XStar) (star : (X → X) → (XStar → XStar)) [IsFunctionalExtension ι star]
    {k n : ℕ} (φ : (completeLanguage X).BoundedFormula (Fin k) n)
    (w : Fin k → XStar) (ξ : Fin n → XStar) :
    @BoundedFormula.Realize (completeLanguage X) XStar
      (completeStructure ι star) (Fin k) n φ w ξ ↔
      Fin.append w ξ ∈ starRel ι star
        (fun u : Fin (k + n) → X ↦ φ.Realize (u ∘ Fin.castAdd n) (u ∘ Fin.natAdd k)) := by
  let _ : (completeLanguage X).Structure XStar := completeStructure ι star
  have hrelabel : ∀ {m : ℕ} (t : (completeLanguage X).Term (Fin k ⊕ Fin m))
      (a : Fin k → XStar) (b : Fin m → XStar),
      @Term.realize (completeLanguage X) XStar
        (completeStructure ι star) (Fin k ⊕ Fin m) (Sum.elim a b) t =
        starFun ι star (fun u : Fin (k + m) → X ↦
          t.realize (Sum.elim (u ∘ Fin.castAdd m) (u ∘ Fin.natAdd k))) (Fin.append a b) := by
    intro m t a b
    have heq1 : Sum.elim a b = Fin.append a b ∘ finSumFinEquiv := by
      ext (i | j) <;> simp
    rw [heq1, ← Term.realize_relabel, realize_term_completeStructure]
    congr 1; funext u; rw [Term.realize_relabel]; congr 1; ext (i | j) <;> simp
  induction φ with
  | falsum =>
    change False ↔ Fin.append w ξ ∈ starRel ι star (fun _ : Fin (k + _) → X ↦ False)
    simp
  | @equal m t₁ t₂ =>
    simp only [BoundedFormula.Realize, hrelabel _ w ξ]
    exact starFun_eq_starFun_iff _ _ _
  | @rel m l R ts =>
    simp only [BoundedFormula.Realize, completeStructure_relMap,
      instStructureCompleteLanguageSelf_relMap, hrelabel _ w ξ]
    exact starRel_comp_starFun R _ (Fin.append w ξ)
  | @imp m f₁ f₂ ih₁ ih₂ =>
    simp only [BoundedFormula.Realize, ih₁ ξ, ih₂ ξ]
    let P₁ : (Fin (k + m) → X) → Prop :=
      fun u ↦ f₁.Realize (u ∘ Fin.castAdd m) (u ∘ Fin.natAdd k)
    let P₂ : (Fin (k + m) → X) → Prop :=
      fun u ↦ f₂.Realize (u ∘ Fin.castAdd m) (u ∘ Fin.natAdd k)
    have himp : (fun u : Fin (k + m) → X ↦ P₁ u → P₂ u) = (fun u ↦ ¬ P₁ u ∨ P₂ u) := by
      funext u; exact propext imp_iff_not_or
    rw [show (fun u : Fin (k + m) → X ↦
        f₁.Realize (u ∘ Fin.castAdd m) (u ∘ Fin.natAdd k) →
          f₂.Realize (u ∘ Fin.castAdd m) (u ∘ Fin.natAdd k)) = fun u ↦ P₁ u → P₂ u from rfl,
      himp, starRel_union, starRel_compl]
    simp only [Set.mem_union, Set.mem_compl_iff, P₁, P₂, imp_iff_not_or]
  | @all m f ih =>
    let S : (Fin (k + (m + 1)) → X) → Prop :=
      fun v ↦ f.Realize (v ∘ Fin.castAdd (m + 1)) (v ∘ Fin.natAdd k)
    have hsnoc : ∀ u : Fin (k + m) → X, ∀ x : X,
        f.Realize (u ∘ Fin.castAdd m) (Fin.snoc (u ∘ Fin.natAdd k) x) ↔ S (Fin.snoc u x) := by
      intro u x; dsimp only [S]; rw [fin_snoc_comp_castAdd, fin_snoc_comp_natAdd]
    simp only [BoundedFormula.Realize]
    have hiff_all : (∀ a : XStar,
        @BoundedFormula.Realize (completeLanguage X) XStar
          (completeStructure ι star) (Fin k) (m + 1) f w (Fin.snoc ξ a)) ↔
        (∀ a : XStar, Fin.snoc (Fin.append w ξ) a ∈ starRel ι star S) := by
      refine forall_congr' fun a ↦ ?_
      have ha := ih (Fin.snoc ξ a)
      rw [Fin.append_snoc] at ha
      exact ha
    rw [hiff_all]
    have hset : (fun u : Fin (k + m) → X ↦
        ∀ x : X, f.Realize (u ∘ Fin.castAdd m) (Fin.snoc (u ∘ Fin.natAdd k) x)) =
        fun u ↦ ∀ x : X, S (Fin.snoc u x) := by
      funext u; exact propext (forall_congr' (hsnoc u))
    rw [hset]
    constructor
    · intro h
      obtain ⟨p, ζ, hp⟩ := exists_fin_puritz_factor (ι := ι) (star := star) (Fin.append w ξ)
      rw [mem_starRel_iff hp]
      classical
      let g : X → X := fun y ↦
        if hy : ∃ x : X, ¬ S (Fin.snoc (fun i ↦ p i y) x) then Classical.choose hy
        else Classical.arbitrary X
      have hsnoc_mem := h (star g ζ)
      let pg : Fin (k + m + 1) → X → X := Fin.snoc p g
      let target : Fin (k + m + 1) → XStar := Fin.snoc (Fin.append w ξ) (star g ζ)
      have hpg : ∀ j : Fin (k + m + 1), star (pg j) ζ = target j := by
        refine Fin.lastCases ?_ (fun i ↦ ?_)
        · simp [pg, target, Fin.snoc_last]
        · simp [pg, target, Fin.snoc_castSucc, hp i]
      rw [mem_starRel_iff hpg] at hsnoc_mem
      refine starSet_mono (fun y hy ↦ ?_) hsnoc_mem
      simp only [Set.mem_ofPred_eq] at hy ⊢
      by_contra hnot
      push Not at hnot
      have hg : ¬ S (Fin.snoc (fun i ↦ p i y) (g y)) := by
        dsimp only [g]
        split_ifs with hcond
        · exact Classical.choose_spec hcond
        · exact (hcond hnot).elim
      have hsnoc_val : (fun j : Fin (k + m + 1) ↦ pg j y) =
          Fin.snoc (fun i ↦ p i y) (g y) := by
        refine funext (Fin.lastCases ?_ (fun i ↦ ?_))
        · simp [pg, Fin.snoc_last]
        · simp [pg, Fin.snoc_castSucc]
      rw [hsnoc_val] at hy
      exact hg hy
    · intro h a
      obtain ⟨p, ζ, hp⟩ :=
        exists_fin_puritz_factor (ι := ι) (star := star) (Fin.snoc (Fin.append w ξ) a)
      have hp_cast : ∀ i : Fin (k + m), star (p i.castSucc) ζ = Fin.append w ξ i := by
        intro i; simpa [Fin.snoc_castSucc] using hp i.castSucc
      rw [mem_starRel_iff hp_cast] at h
      rw [mem_starRel_iff hp]
      refine starSet_mono (fun y hy ↦ ?_) h
      simp only [Set.mem_ofPred_eq] at hy ⊢
      have hval : Fin.snoc (fun i ↦ p i.castSucc y) (p (Fin.last (k + m)) y) =
          fun j ↦ p j y := by
        refine funext (Fin.lastCases ?_ (fun i ↦ ?_)) <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
      simpa [hval] using hy (p (Fin.last (k + m)) y)

/-- The canonical elementary embedding `X ↪ₑ[completeLanguage X] XStar` from `X` into a
functional extension `XStar` equipped with `completeStructure ι star`. -/
noncomputable def toElementaryEmbedding {X : Type u} {XStar : Type v} [Nontrivial X]
    (ι : X → XStar) (star : (X → X) → (XStar → XStar)) [IsFunctionalExtension ι star] :
    @ElementaryEmbedding (completeLanguage X) X XStar
      (instStructureCompleteLanguageSelf X) (completeStructure ι star) := by
  let _ : (completeLanguage X).Structure XStar := completeStructure ι star
  refine
    { toFun := ι
      map_formula' := fun n φ x ↦ ?_ }
  change @BoundedFormula.Realize (completeLanguage X) XStar
      (completeStructure ι star) (Fin n) 0 φ (ι ∘ x) default ↔
    BoundedFormula.Realize φ x default
  rw [realize_boundedFormula_completeStructure]
  have happ : Fin.append (ι ∘ x) (default : Fin 0 → XStar) = ι ∘ x := by
    funext j; simpa using Fin.append_left (ι ∘ x) (default : Fin 0 → XStar) j
  have hset : (fun u : Fin (n + 0) → X ↦
      BoundedFormula.Realize φ (u ∘ Fin.castAdd 0) (u ∘ Fin.natAdd n)) =
      fun u : Fin n → X ↦ BoundedFormula.Realize φ u default := by
    funext u
    have h1 : u ∘ Fin.castAdd 0 = u := funext fun i ↦ rfl
    have h2 : u ∘ Fin.natAdd n = default := Subsingleton.elim _ _
    rw [h1, h2]
  rw [happ, hset, iota_comp_mem_starRel_iff]

@[simp]
theorem toElementaryEmbedding_apply {X : Type u} {XStar : Type v} [Nontrivial X]
    (ι : X → XStar) (star : (X → X) → (XStar → XStar)) [IsFunctionalExtension ι star]
    (x : X) :
    toElementaryEmbedding ι star x = ι x :=
  rfl

/-- Full Transfer Principle for sentences in the complete language: a functional extension `XStar`
satisfies a `(completeLanguage X)`-sentence if and only if `X` does. -/
theorem transfer_sentence {X : Type u} {XStar : Type v} [Nontrivial X]
    (ι : X → XStar) (star : (X → X) → (XStar → XStar)) [IsFunctionalExtension ι star]
    (σ : (completeLanguage X).Sentence) :
    X ⊨ σ ↔ @Sentence.Realize (completeLanguage X) XStar (completeStructure ι star) σ :=
  @ElementaryEmbedding.map_sentence (completeLanguage X) X XStar
    (instStructureCompleteLanguageSelf X) (completeStructure ι star)
    (toElementaryEmbedding ι star) σ

/-- Full Transfer Principle for formulas in the complete language: `X` satisfies a formula at
`x : α → X` if and only if `XStar` satisfies it at `ι ∘ x`. -/
theorem transfer_formula {X : Type u} {XStar : Type v} [Nontrivial X]
    (ι : X → XStar) (star : (X → X) → (XStar → XStar)) [IsFunctionalExtension ι star]
    {α : Type*} (φ : (completeLanguage X).Formula α) (x : α → X) :
    φ.Realize x ↔
      @Formula.Realize (completeLanguage X) XStar (completeStructure ι star) α φ (ι ∘ x) :=
  (@ElementaryEmbedding.map_formula (completeLanguage X) X XStar
    (instStructureCompleteLanguageSelf X) (completeStructure ι star)
    (toElementaryEmbedding ι star) α φ x).symm

/-- Unary extension operator induced on `XStar` by a `(completeLanguage X)`-structure on `XStar`.
-/
def starOfCompleteStructure {X : Type u} {XStar : Type v} [(completeLanguage X).Structure XStar]
    (f : X → X) (ξ : XStar) : XStar :=
  Structure.funMap (L := completeLanguage X) (n := 1) (fun v ↦ f (v 0)) (fun _ ↦ ξ)

private lemma starOfCompleteStructure_iota {X : Type u} {XStar : Type v}
    [(completeLanguage X).Structure XStar] (e : X ↪ₑ[completeLanguage X] XStar)
    (f : X → X) (x : X) :
    starOfCompleteStructure (X := X) (XStar := XStar) f (e x) = e (f x) := by
  have hcomp : (fun _ : Fin 1 ↦ e x) = e ∘ (fun _ : Fin 1 ↦ x) := rfl
  dsimp only [starOfCompleteStructure]
  rw [hcomp, ← e.map_fun (n := 1) (fun v ↦ f (v 0)) (fun _ ↦ x)]
  rfl

private lemma fin_snoc_one_zero {α : Type*} (x : α) :
    Fin.snoc (α := fun _ ↦ α) (default : Fin 0 → α) x 0 = x := by
  rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]

private lemma fin_snoc_three_zero {α : Type*} (a b c : α) :
    Fin.snoc (α := fun _ ↦ α)
      (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) (default : Fin 0 → α) a) b) c 0 =
      a := by
  rw [show (0 : Fin 3) = (Fin.last 0).castSucc.castSucc from rfl,
    Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private lemma fin_snoc_three_one {α : Type*} (a b c : α) :
    Fin.snoc (α := fun _ ↦ α)
      (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) (default : Fin 0 → α) a) b) c 1 =
      b := by
  rw [show (1 : Fin 3) = (Fin.last 1).castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_last]

private lemma fin_snoc_three_two {α : Type*} (a b c : α) :
    Fin.snoc (α := fun _ ↦ α)
      (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) (default : Fin 0 → α) a) b) c 2 =
      c := by
  rw [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]

private lemma starOfCompleteStructure_comp {X : Type u} {XStar : Type v}
    [(completeLanguage X).Structure XStar] (e : X ↪ₑ[completeLanguage X] XStar)
    (f g : X → X) :
    starOfCompleteStructure (X := X) (XStar := XStar) (g ∘ f) =
      starOfCompleteStructure (X := X) (XStar := XStar) g ∘
        starOfCompleteStructure (X := X) (XStar := XStar) f := by
  let Ff : (completeLanguage X).Functions 1 := fun v ↦ f (v 0)
  let Fg : (completeLanguage X).Functions 1 := fun v ↦ g (v 0)
  let Fgf : (completeLanguage X).Functions 1 := fun v ↦ g (f (v 0))
  let x₀ : (completeLanguage X).Term (Empty ⊕ Fin 1) := Term.var (Sum.inr 0)
  let σ : (completeLanguage X).Sentence :=
    ((Fgf.apply₁ x₀).bdEqual (Fg.apply₁ (Ff.apply₁ x₀))).all
  have hX : X ⊨ σ := by
    simp only [Sentence.Realize, Formula.Realize, σ, x₀, BoundedFormula.realize_all,
      BoundedFormula.realize_bdEqual, Term.realize_functions_apply₁, Term.realize_var,
      Sum.elim_inr, fin_snoc_one_zero, instStructureCompleteLanguageSelf_funMap]
    intro x; rfl
  have hStar : XStar ⊨ σ := (e.map_sentence σ).mp hX
  simp only [Sentence.Realize, Formula.Realize, σ, x₀, BoundedFormula.realize_all,
    BoundedFormula.realize_bdEqual, Term.realize_functions_apply₁, Term.realize_var,
    Sum.elim_inr, fin_snoc_one_zero] at hStar
  funext ξ
  have h1 : ![ξ] = (fun _ : Fin 1 ↦ ξ) := funext fun i ↦ by fin_cases i; rfl
  have h2 : ![Structure.funMap Ff (fun _ : Fin 1 ↦ ξ)] =
      (fun _ : Fin 1 ↦ starOfCompleteStructure (X := X) (XStar := XStar) f ξ) := by
    funext i; fin_cases i; rfl
  have hξ := hStar ξ
  rw [h1, h2] at hξ
  exact hξ

private lemma starOfCompleteStructure_equ {X : Type u} {XStar : Type v}
    [(completeLanguage X).Structure XStar] (e : X ↪ₑ[completeLanguage X] XStar)
    (z₀ z₁ : X) (f g : X → X) :
    starOfCompleteStructure (X := X) (XStar := XStar) (charEq z₀ z₁ f g) =
      charEq (e z₀) (e z₁)
        (starOfCompleteStructure (X := X) (XStar := XStar) f)
        (starOfCompleteStructure (X := X) (XStar := XStar) g) := by
  let Ff : (completeLanguage X).Functions 1 := fun v ↦ f (v 0)
  let Fg : (completeLanguage X).Functions 1 := fun v ↦ g (v 0)
  let Fchi : (completeLanguage X).Functions 1 := fun v ↦ charEq z₀ z₁ f g (v 0)
  let v₀ : (completeLanguage X).Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inl 0)
  let v₁ : (completeLanguage X).Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inl 1)
  let x₀ : (completeLanguage X).Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inr 0)
  let eqfg : (completeLanguage X).BoundedFormula (Fin 2) 1 :=
    (Ff.apply₁ x₀).bdEqual (Fg.apply₁ x₀)
  let φ : (completeLanguage X).Formula (Fin 2) :=
    ((eqfg.imp ((Fchi.apply₁ x₀).bdEqual v₁)) ⊓
      (eqfg.not.imp ((Fchi.apply₁ x₀).bdEqual v₀))).all
  have hX : φ.Realize ![z₀, z₁] := by
    simp only [Formula.Realize, φ, eqfg, v₀, v₁, x₀, BoundedFormula.realize_all,
      BoundedFormula.realize_inf, BoundedFormula.realize_imp, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, Term.realize_functions_apply₁, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, fin_snoc_one_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, instStructureCompleteLanguageSelf_funMap]
    intro x
    exact ⟨fun hfg ↦ charEq_of_eq hfg, fun hfg ↦ charEq_of_ne hfg⟩
  have hStar : φ.Realize (e ∘ ![z₀, z₁]) := (e.map_formula φ ![z₀, z₁]).mpr hX
  simp only [Formula.Realize, φ, eqfg, v₀, v₁, x₀, BoundedFormula.realize_all,
    BoundedFormula.realize_inf, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, Term.realize_functions_apply₁, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, fin_snoc_one_zero, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hStar
  funext ξ
  have h1 : ![ξ] = (fun _ : Fin 1 ↦ ξ) := funext fun i ↦ by fin_cases i; rfl
  obtain ⟨hpos, hneg⟩ := hStar ξ
  rw [h1] at hpos hneg
  by_cases hfg : starOfCompleteStructure (X := X) (XStar := XStar) f ξ =
      starOfCompleteStructure (X := X) (XStar := XStar) g ξ
  · rw [charEq_of_eq hfg]; exact hpos hfg
  · rw [charEq_of_ne hfg]; exact hneg hfg

private lemma starOfCompleteStructure_dir_of_infinite {X : Type u} {XStar : Type v}
    [Infinite X] [(completeLanguage X).Structure XStar] (e : X ↪ₑ[completeLanguage X] XStar)
    (ξ η : XStar) :
    ∃ p₁ p₂ : X → X, ∃ ζ : XStar,
      starOfCompleteStructure (X := X) (XStar := XStar) p₁ ζ = ξ ∧
        starOfCompleteStructure (X := X) (XStar := XStar) p₂ ζ = η := by
  have hcard : #(X × X) = #X := by simp [Cardinal.mk_prod]
  obtain ⟨δ⟩ := Cardinal.eq.mp hcard.symm
  let p₁ : X → X := Prod.fst ∘ δ
  let p₂ : X → X := Prod.snd ∘ δ
  let F₁ : (completeLanguage X).Functions 1 := fun v ↦ p₁ (v 0)
  let F₂ : (completeLanguage X).Functions 1 := fun v ↦ p₂ (v 0)
  let x₀ : (completeLanguage X).Term (Empty ⊕ Fin 3) := Term.var (Sum.inr 0)
  let x₁ : (completeLanguage X).Term (Empty ⊕ Fin 3) := Term.var (Sum.inr 1)
  let x₂ : (completeLanguage X).Term (Empty ⊕ Fin 3) := Term.var (Sum.inr 2)
  let body : (completeLanguage X).BoundedFormula Empty 3 :=
    ((F₁.apply₁ x₂).bdEqual x₀) ⊓ ((F₂.apply₁ x₂).bdEqual x₁)
  let σ : (completeLanguage X).Sentence := body.ex.all.all
  have hX : X ⊨ σ := by
    simp only [Sentence.Realize, Formula.Realize, σ, body, x₀, x₁, x₂,
      BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, Term.realize_functions_apply₁, Term.realize_var,
      Sum.elim_inr, fin_snoc_three_zero, fin_snoc_three_one, fin_snoc_three_two,
      instStructureCompleteLanguageSelf_funMap]
    intro a b
    refine ⟨δ.symm (a, b), ?_⟩
    simp [F₁, F₂, p₁, p₂]
  have hStar : XStar ⊨ σ := (e.map_sentence σ).mp hX
  simp only [Sentence.Realize, Formula.Realize, σ, body, x₀, x₁, x₂,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, Term.realize_functions_apply₁, Term.realize_var,
    Sum.elim_inr, fin_snoc_three_zero, fin_snoc_three_one, fin_snoc_three_two] at hStar
  obtain ⟨ζ, h1, h2⟩ := hStar ξ η
  have hvec : ![ζ] = (fun _ : Fin 1 ↦ ζ) := funext fun i ↦ by fin_cases i; rfl
  refine ⟨p₁, p₂, ζ, ?_, ?_⟩
  · simpa [starOfCompleteStructure, F₁, hvec] using h1
  · simpa [starOfCompleteStructure, F₂, hvec] using h2

/-- Any elementary embedding `e : X ↪ₑ[completeLanguage X] XStar` induces a weak functional
extension `(e, starOfCompleteStructure)` (even without assuming properness). -/
theorem isWeakFunctionalExtension_of_elementaryEmbedding {X : Type u} {XStar : Type v}
    [Nontrivial X] [(completeLanguage X).Structure XStar]
    (e : X ↪ₑ[completeLanguage X] XStar) :
    IsWeakFunctionalExtension (e : X → XStar)
      (starOfCompleteStructure (X := X) (XStar := XStar)) where
  inj_iota := e.injective
  star_iota := starOfCompleteStructure_iota e
  star_comp := starOfCompleteStructure_comp e
  star_wequ z₀ z₁ _ f g _ := starOfCompleteStructure_equ e z₀ z₁ f g
  puritz_directed ξ η := by
    by_cases hfin : Finite X
    · have hsurj := ElementaryEmbedding.surjective_of_finite e
      obtain ⟨x, hx⟩ := hsurj ξ
      obtain ⟨y, hy⟩ := hsurj η
      refine ⟨fun _ ↦ x, fun _ ↦ y, e x, ?_, ?_⟩
      · rw [starOfCompleteStructure_iota, hx]
      · rw [starOfCompleteStructure_iota, hy]
    · have hinf : Infinite X := not_finite_iff_infinite.mp hfin
      exact starOfCompleteStructure_dir_of_infinite e ξ η

/-- Any proper elementary embedding `e : X ↪ₑ[completeLanguage X] XStar` induces a full
functional extension `(e, starOfCompleteStructure)`. -/
theorem isFunctionalExtension_of_elementaryEmbedding {X : Type u} {XStar : Type v}
    [Nontrivial X] [(completeLanguage X).Structure XStar]
    (e : X ↪ₑ[completeLanguage X] XStar) (hproper : ∃ ξ : XStar, ξ ∉ Set.range e) :
    IsFunctionalExtension (e : X → XStar)
      (starOfCompleteStructure (X := X) (XStar := XStar)) :=
  let hweak := isWeakFunctionalExtension_of_elementaryEmbedding (X := X) (XStar := XStar) e
  { toIsWeakFunctionalExtension := hweak
    proper := hproper
    star_equ := fun z₀ z₁ _ f g ↦ starOfCompleteStructure_equ e z₀ z₁ f g }

/-- In the weak functional extension induced by `e : X ↪ₑ[completeLanguage X] XStar`, the
canonical subset extension `starSet` agrees with the interpretation of the unary relation
symbol `fun v ↦ v 0 ∈ A`. -/
theorem starSet_of_elementaryEmbedding {X : Type u} {XStar : Type v}
    [Nontrivial X] [(completeLanguage X).Structure XStar]
    (e : X ↪ₑ[completeLanguage X] XStar) (A : Set X) :
    starSet (e : X → XStar) (starOfCompleteStructure (X := X) (XStar := XStar)) A =
      {ξ : XStar | Structure.RelMap (L := completeLanguage X) (n := 1)
        (fun v ↦ v 0 ∈ A) (fun _ ↦ ξ)} := by
  classical
  let _ := isWeakFunctionalExtension_of_elementaryEmbedding (X := X) (XStar := XStar) e
  obtain ⟨z₀, z₁, hz⟩ := exists_pair_ne X
  let RA : (completeLanguage X).Relations 1 := fun v ↦ v 0 ∈ A
  let Find : (completeLanguage X).Functions 1 := fun v ↦ if v 0 ∈ A then z₁ else z₀
  let v₀ : (completeLanguage X).Term (Fin 1 ⊕ Fin 1) := Term.var (Sum.inl 0)
  let x₀ : (completeLanguage X).Term (Fin 1 ⊕ Fin 1) := Term.var (Sum.inr 0)
  let φ : (completeLanguage X).Formula (Fin 1) :=
    ((RA.boundedFormula₁ x₀).iff ((Find.apply₁ x₀).bdEqual v₀)).all
  have hX : φ.Realize (fun _ ↦ z₁) := by
    simp only [Formula.Realize, φ, v₀, x₀, BoundedFormula.realize_all,
      BoundedFormula.realize_iff, BoundedFormula.realize_rel₁, BoundedFormula.realize_bdEqual,
      Term.realize_functions_apply₁, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      fin_snoc_one_zero, instStructureCompleteLanguageSelf_relMap,
      instStructureCompleteLanguageSelf_funMap]
    intro x
    simp [RA, Find, hz]
  have hStar : φ.Realize (e ∘ fun _ ↦ z₁) := (e.map_formula φ (fun _ ↦ z₁)).mpr hX
  simp only [Formula.Realize, φ, v₀, x₀, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_rel₁, BoundedFormula.realize_bdEqual,
    Term.realize_functions_apply₁, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    fin_snoc_one_zero, Function.comp_apply] at hStar
  ext ξ
  rw [mem_starSet_iff hz]
  have hvec : ![ξ] = (fun _ : Fin 1 ↦ ξ) := funext fun i ↦ by fin_cases i; rfl
  have hξ := (hStar ξ).symm
  rw [hvec] at hξ
  exact hξ

end CompleteLanguageAndTransfer

end Papers.arxiv_1712_06901
