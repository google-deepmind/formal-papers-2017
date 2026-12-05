module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongle Jiang, "Continuous cocycle
   superrigidity for coinduced actions and relative ends", arXiv:1711.02251v3,
   https://arxiv.org/abs/1711.02251. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1711_02251.Defs
public import PaperLib.Dynamics.Ergodic.GroupSystem
public import Mathlib.Probability.ProductMeasure

import Mathlib.GroupTheory.Index
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Probability.Independence.InfinitePi

/-!
# Invariant Product Measure and Weak Mixing for Coinduced Actions

Formalization of Proposition 2.4 of Yongle Jiang's *Continuous cocycle superrigidity for coinduced
actions and relative ends* (`arXiv:1711.02251v3`):

1. **Product probability measure (`coinducedProductMeasure`)**: the infinite product measure
   `ν := μ^{G/K}` on `CoinducedSpace L X` induced by a probability measure `μ` on `X`, together
   with its definitional equation and `IsProbabilityMeasure` instance.
2. **Measurability (`measurable_coinduced_smul`)**: for any measurable `K`-action on `X`, each
   `g : G` acts measurably on `CoinducedSpace L X`.
3. **Measure preservation (Proposition 2.4 (1))**:
   `isFamilyMeasurePreserving_coinducedProductMeasure` proves that if `K` preserves `μ`, then the
   coinduced `G`-action preserves `coinducedProductMeasure L μ`.
4. **Weak mixing (Proposition 2.4 (2))**:
   `isFamilyWeaklyMixing_coinducedProductMeasure` proves that if `[G : K] = ∞` (equivalently
   `Infinite (G ⧸ K)`), then the coinduced `G`-action on `(CoinducedSpace L X, ν)` is weakly
   mixing (`MeasureTheory.IsFamilyWeaklyMixing`), by finite-cylinder approximation on
   `(G ⧸ K) ⊕ (G ⧸ K) → X` and B. H. Neumann's double-coset covering lemma (Proposition 2.3).

## Source correspondence

* Section 2, Proposition 2.4 (L141–L154):
  `coinducedProductMeasure`, `coinducedProductMeasure_def`,
  `instIsProbabilityMeasureCoinducedProductMeasure`, `measurable_coinduced_smul`,
  `isFamilyMeasurePreserving_coinducedProductMeasure`,
  `isFamilyWeaklyMixing_coinducedProductMeasure`,
  `isFamilyWeaklyMixing_coinducedProductMeasure_of_not_finiteIndex`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal symmDiff

namespace Papers.arxiv_1711_02251

/-! ### 1. Coinduced Product Measure and Measurability -/

section ProductMeasure

/-- The product probability measure `ν := μ^{G/K}` on `CoinducedSpace L X`. -/
@[expose] noncomputable def coinducedProductMeasure {G : Type*} [Group G] {K : Subgroup G}
    (L : CosetSection K) {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Measure (CoinducedSpace L X) :=
  Measure.infinitePi (fun _ : G ⧸ K ↦ μ)

/-- Definitional equality unfolding `coinducedProductMeasure`. -/
lemma coinducedProductMeasure_def {G : Type*} [Group G] {K : Subgroup G}
    (L : CosetSection K) {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    coinducedProductMeasure L μ = Measure.infinitePi (fun _ : G ⧸ K ↦ μ) :=
  rfl

/-- `coinducedProductMeasure L μ` is a probability measure whenever `μ` is. -/
instance instIsProbabilityMeasureCoinducedProductMeasure {G : Type*} [Group G] {K : Subgroup G}
    (L : CosetSection K) {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (coinducedProductMeasure L μ) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : G ⧸ K ↦ μ)))

/-- Cylinder box formula for `coinducedProductMeasure`. -/
lemma coinducedProductMeasure_pi {G : Type*} [Group G] {K : Subgroup G}
    (L : CosetSection K) {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {s : Finset (G ⧸ K)} {t : G ⧸ K → Set X}
    (ht : ∀ q ∈ s, MeasurableSet (t q)) :
    coinducedProductMeasure L μ ((s : Set (G ⧸ K)).pi t) = ∏ q ∈ s, μ (t q) :=
  Measure.infinitePi_pi (fun _ : G ⧸ K ↦ μ) ht

namespace CoinducedSpace

/-- Coordinate evaluation on `CoinducedSpace L X` is measurable. -/
lemma measurable_eval {G : Type*} [Group G] {K : Subgroup G} {L : CosetSection K}
    {X : Type*} [MeasurableSpace X] (q : G ⧸ K) :
    Measurable (fun y : CoinducedSpace L X ↦ y q) :=
  measurable_pi_apply q

/-- A map into `CoinducedSpace L X` is measurable iff every coordinate evaluation is measurable. -/
lemma measurable_iff {G : Type*} [Group G] {K : Subgroup G} {L : CosetSection K}
    {α X : Type*} [MeasurableSpace α] [MeasurableSpace X] {f : α → CoinducedSpace L X} :
    Measurable f ↔ ∀ q : G ⧸ K, Measurable (fun a ↦ f a q) :=
  measurable_pi_iff

end CoinducedSpace

/-- Left translation by any `g : G` on `CoinducedSpace L X` is measurable whenever each `k : K`
acts measurably on `X`. -/
theorem measurable_coinduced_smul {G : Type*} [Group G] {K : Subgroup G} (L : CosetSection K)
    {X : Type*} [MeasurableSpace X] [MulAction K X] [MeasurableConstSMul K X] (g : G) :
    Measurable (fun y : CoinducedSpace L X ↦ g • y) := by
  rw [CoinducedSpace.measurable_iff]
  intro q
  have heq : (fun y : CoinducedSpace L X ↦ (g • y) q) =
      (fun x : X ↦ schreierCocycle L g (g⁻¹ • q) • x) ∘
        (fun y : CoinducedSpace L X ↦ y (g⁻¹ • q)) := by
    ext y
    exact CoinducedSpace.smul_apply g y q
  rw [heq]
  exact (measurable_const_smul (schreierCocycle L g (g⁻¹ • q))).comp
    (CoinducedSpace.measurable_eval (g⁻¹ • q))

/-- The coinduced `G`-action on `CoinducedSpace L X` has measurable left translations whenever `K`
acts measurably on `X`. -/
instance CoinducedSpace.instMeasurableConstSMul {G : Type*} [Group G] {K : Subgroup G}
    {L : CosetSection K} {X : Type*} [MeasurableSpace X] [MulAction K X]
    [MeasurableConstSMul K X] :
    MeasurableConstSMul G (CoinducedSpace L X) where
  measurable_const_smul g := measurable_coinduced_smul L g

end ProductMeasure

/-! ### 2. Measure Preservation (Proposition 2.4 (1)) -/

section MeasurePreserving

private lemma eq_coinducedProductMeasure {G : Type*} [Group G] {K : Subgroup G}
    (L : CosetSection K) {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {ν : Measure (CoinducedSpace L X)}
    (hν : ∀ (s : Finset (G ⧸ K)) (t : (G ⧸ K) → Set X),
      (∀ q, MeasurableSet (t q)) → ν ((s : Set (G ⧸ K)).pi t) = ∏ q ∈ s, μ (t q)) :
    ν = coinducedProductMeasure L μ := by
  have heq : (ν : Measure (G ⧸ K → X)) = Measure.infinitePi (fun _ : G ⧸ K ↦ μ) :=
    Measure.eq_infinitePi (fun _ : G ⧸ K ↦ μ) hν
  exact heq

/-- **Proposition 2.4 (1)**: If `μ` is a `K`-invariant probability measure on `X`, then the
product measure `coinducedProductMeasure L μ` on `CoinducedSpace L X` is invariant under the
coinduced `G`-action. -/
theorem isFamilyMeasurePreserving_coinducedProductMeasure {G : Type*} [Group G] {K : Subgroup G}
    (L : CosetSection K) {X : Type*} [MeasurableSpace X] [MulAction K X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : ∀ k : K, MeasurePreserving (fun x : X ↦ k • x) μ μ) :
    MeasureTheory.IsFamilyMeasurePreserving (fun (g : G) (y : CoinducedSpace L X) ↦ g • y)
      (coinducedProductMeasure L μ) := by
  classical
  let _ : MeasurableConstSMul K X := ⟨fun k ↦ (hμ k).measurable⟩
  intro g
  refine ⟨measurable_coinduced_smul L g, ?_⟩
  refine eq_coinducedProductMeasure L fun s t ht ↦ ?_
  let s' : Finset (G ⧸ K) := s.image (g⁻¹ • ·)
  let t' : (G ⧸ K) → Set X := fun q' ↦
    (fun x : X ↦ schreierCocycle L g q' • x) ⁻¹' t (g • q')
  have ht' : ∀ q', MeasurableSet (t' q') := fun q' ↦ (hμ _).measurable (ht _)
  have hpre : (fun y : CoinducedSpace L X ↦ g • y) ⁻¹' ((s : Set (G ⧸ K)).pi t) =
      (s' : Set (G ⧸ K)).pi t' := by
    refine Set.ext fun y ↦ ?_
    change (∀ q ∈ s, (g • y) q ∈ t q) ↔ ∀ q' ∈ s', y q' ∈ t' q'
    constructor
    · intro hy q' hq'
      rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
      change schreierCocycle L g (g⁻¹ • q) • y (g⁻¹ • q) ∈ t (g • (g⁻¹ • q))
      rw [smul_inv_smul, ← CoinducedSpace.smul_apply]
      exact hy q hq
    · intro hy q hq
      have hmem := hy (g⁻¹ • q) (Finset.mem_image_of_mem _ hq)
      change schreierCocycle L g (g⁻¹ • q) • y (g⁻¹ • q) ∈ t (g • (g⁻¹ • q)) at hmem
      rw [smul_inv_smul, ← CoinducedSpace.smul_apply] at hmem
      exact hmem
  have hmeas_pi : MeasurableSet ((s : Set (G ⧸ K)).pi t) :=
    MeasurableSet.pi s.countable_toSet fun q _ ↦ ht q
  rw [Measure.map_apply (measurable_coinduced_smul L g) hmeas_pi, hpre,
    coinducedProductMeasure_pi L μ fun q' _ ↦ ht' q']
  have hterm : ∀ q' : G ⧸ K, μ (t' q') = μ (t (g • q')) := fun q' ↦
    (hμ (schreierCocycle L g q')).measure_preimage (ht _).nullMeasurableSet
  simp_rw [hterm, s']
  rw [Finset.prod_image fun a _ b _ hab ↦ MulAction.injective g⁻¹ hab]
  exact Finset.prod_congr rfl fun q _ ↦ by simp

end MeasurePreserving

/-! ### 3. Weak Mixing for Infinite-Index Subgroups (Proposition 2.4 (2)) -/

section WeaklyMixing

private lemma infinite_quotient_iff_not_finiteIndex {G : Type*} [Group G] (K : Subgroup G) :
    Infinite (G ⧸ K) ↔ ¬ K.FiniteIndex := by
  rw [Subgroup.finiteIndex_iff_finite_quotient, not_finite_iff_infinite]

private lemma infinitePi_map_sumPiEquivProdPi_symm {ι ι' X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    ((Measure.infinitePi (fun _ : ι ↦ μ)).prod (Measure.infinitePi (fun _ : ι' ↦ μ))).map
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι' ↦ X)).symm =
      Measure.infinitePi (fun _ : ι ⊕ ι' ↦ μ) := by
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  classical
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι' ↦ X)
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.pi s.countable_toSet fun _ _ ↦ ht _)]
  let s₁ : Finset ι := s.preimage Sum.inl Sum.inl_injective.injOn
  let s₂ : Finset ι' := s.preimage Sum.inr Sum.inr_injective.injOn
  have hpre : e.symm ⁻¹' ((s : Set (ι ⊕ ι')).pi t) =
      ((s₁ : Set ι).pi fun i ↦ t (.inl i)) ×ˢ ((s₂ : Set ι').pi fun j ↦ t (.inr j)) := by
    ext ⟨f₁, f₂⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, s₁, s₂,
      Finset.mem_preimage]
    constructor
    · intro h
      exact ⟨fun i hi ↦ h (.inl i) hi, fun j hj ↦ h (.inr j) hj⟩
    · rintro ⟨h₁, h₂⟩ (_ | _) hx
      · exact h₁ _ hx
      · exact h₂ _ hx
  rw [hpre, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun i _ ↦ ht (.inl i)),
    Measure.infinitePi_pi _ (fun j _ ↦ ht (.inr j))]
  let sL : Finset (ι ⊕ ι') := s₁.map ⟨Sum.inl, Sum.inl_injective⟩
  let sR : Finset (ι ⊕ ι') := s₂.map ⟨Sum.inr, Sum.inr_injective⟩
  have hdisj : Disjoint sL sR := by
    rw [Finset.disjoint_left]
    rintro x hxL hxR
    rw [Finset.mem_map] at hxL hxR
    rcases hxL with ⟨i, _, rfl⟩
    rcases hxR with ⟨j, _, hji⟩
    exact Sum.inr_ne_inl hji
  have hunion : sL ∪ sR = s := by
    ext x
    rcases x with i | j <;> simp [sL, sR, s₁, s₂]
  rw [← hunion, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
  rfl

private lemma measurePreserving_sumPiEquivProdPi_coinduced {G : Type*} [Group G]
    {K : Subgroup G} (L : CosetSection K) {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] :
    MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : (G ⧸ K) ⊕ (G ⧸ K) ↦ X) :
        ((G ⧸ K) ⊕ (G ⧸ K) → X) ≃ᵐ (CoinducedSpace L X × CoinducedSpace L X))
      (Measure.infinitePi (fun _ : (G ⧸ K) ⊕ (G ⧸ K) ↦ μ))
      ((coinducedProductMeasure L μ).prod (coinducedProductMeasure L μ)) := by
  let e : ((G ⧸ K) ⊕ (G ⧸ K) → X) ≃ᵐ (CoinducedSpace L X × CoinducedSpace L X) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : (G ⧸ K) ⊕ (G ⧸ K) ↦ X)
  exact MeasurePreserving.symm e.symm
    ⟨e.symm.measurable, infinitePi_map_sumPiEquivProdPi_symm μ⟩

private lemma infinitePi_inter_cylinder_of_disjoint {ι X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂)
    {B₁ : Set (s₁ → X)} {B₂ : Set (s₂ → X)} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) :
    Measure.infinitePi (fun _ : ι ↦ μ) (cylinder s₁ B₁ ∩ cylinder s₂ B₂) =
      Measure.infinitePi (fun _ : ι ↦ μ) (cylinder s₁ B₁) *
        Measure.infinitePi (fun _ : ι ↦ μ) (cylinder s₂ B₂) := by
  have hind : ProbabilityTheory.iIndepFun (fun (i : ι) (x : ι → X) ↦ x i)
      (Measure.infinitePi (fun _ : ι ↦ μ)) :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  exact (hind.indepFun_finset s₁ s₂ hdisj (fun i ↦ measurable_pi_apply i))
    |>.measure_inter_preimage_eq_mul B₁ B₂ hB₁ hB₂

private lemma exists_disjoint_smul_finset_of_infinite {G : Type*} [Group G] (K : Subgroup G)
    [Infinite (G ⧸ K)] (F : Finset (G ⧸ K)) :
    ∃ g : G, Disjoint F (F.map (MulAction.toPerm g⁻¹).toEmbedding) := by
  classical
  by_contra h
  push Not at h
  let F₀ : Finset G := F.image Quotient.out
  let F' : Finset G := F₀ ∪ F₀.image (·⁻¹)
  have hfin : K.FiniteIndex := by
    refine finiteIndex_of_eq_biUnion_left_right K F' fun g ↦ ?_
    have hnd : ¬ Disjoint F (F.map (MulAction.toPerm g⁻¹).toEmbedding) := h g
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨q₂, hq₂, hq₂'⟩ := hnd
    rw [Finset.mem_map] at hq₂'
    obtain ⟨q₁, hq₁, hq⟩ := hq₂'
    have hact : g • q₂ = q₁ := by
      change g⁻¹ • q₁ = q₂ at hq
      rw [← hq, smul_inv_smul]
    let s₁ : G := Quotient.out q₁
    let s₂ : G := Quotient.out q₂
    have hs₁ : s₁ ∈ F' := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq₁)
    have hs₂_inv : s₂⁻¹ ∈ F' :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq₂))
    have hs₁_out : (s₁ : G ⧸ K) = q₁ := Quotient.out_eq' q₁
    have hs₂_out : (s₂ : G ⧸ K) = q₂ := Quotient.out_eq' q₂
    have hcos : ((g * s₂ : G) : G ⧸ K) = (s₁ : G ⧸ K) := by
      change g • (s₂ : G ⧸ K) = (s₁ : G ⧸ K)
      rw [hs₂_out, hs₁_out, hact]
    have hk : s₁⁻¹ * (g * s₂) ∈ K := QuotientGroup.eq.mp hcos.symm
    refine ⟨s₁, hs₁, s₂⁻¹, hs₂_inv, s₁⁻¹ * (g * s₂), hk, ?_⟩
    group
  exact (infinite_quotient_iff_not_finiteIndex K).mp ‹_› hfin

private lemma abs_measureReal_sub_le_measureReal_symmDiff {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (A B : Set α) :
    |μ.real A - μ.real B| ≤ μ.real (A ∆ B) := by
  have hle : ∀ X Y : Set α, μ.real X - μ.real Y ≤ μ.real (X ∆ Y) := fun X Y ↦ by
    have hμ : μ X ≤ μ Y + μ (X ∆ Y) :=
      (measure_mono (fun x hx ↦ by
        by_cases hy : x ∈ Y
        · exact Or.inl hy
        · exact Or.inr (Or.inl ⟨hx, hy⟩))).trans (measure_union_le _ _)
    have hne : μ Y + μ (X ∆ Y) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top μ Y, measure_ne_top μ _⟩
    have hr := ENNReal.toReal_mono hne hμ
    rw [ENNReal.toReal_add (measure_ne_top μ Y) (measure_ne_top μ _)] at hr
    linarith [show μ.real X = (μ X).toReal from rfl, show μ.real Y = (μ Y).toReal from rfl,
      show μ.real (X ∆ Y) = (μ (X ∆ Y)).toReal from rfl]
  rw [abs_sub_le_iff]
  exact ⟨hle A B, by rw [symmDiff_comm]; exact hle B A⟩

/-- **Proposition 2.4 (2)**: If `K` has infinite index in `G` (`[Infinite (G ⧸ K)]`) and `μ` is a
`K`-invariant probability measure on `X`, then the coinduced `G`-action on
`(CoinducedSpace L X, coinducedProductMeasure L μ)` is weakly mixing. -/
theorem isFamilyWeaklyMixing_coinducedProductMeasure {G : Type*} [Group G] {K : Subgroup G}
    (L : CosetSection K) {X : Type*} [MeasurableSpace X] [MulAction K X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : ∀ k : K, MeasurePreserving (fun x : X ↦ k • x) μ μ) [Infinite (G ⧸ K)] :
    MeasureTheory.IsFamilyWeaklyMixing (fun (g : G) (y : CoinducedSpace L X) ↦ g • y)
      (coinducedProductMeasure L μ) := by
  classical
  let _ : MeasurableConstSMul K X := ⟨fun k ↦ (hμ k).measurable⟩
  let ν : Measure (CoinducedSpace L X) := coinducedProductMeasure L μ
  let P : Measure (CoinducedSpace L X × CoinducedSpace L X) := ν.prod ν
  let T : G → CoinducedSpace L X × CoinducedSpace L X → CoinducedSpace L X × CoinducedSpace L X :=
    fun g p ↦ (g • p.1, g • p.2)
  have hν_mp : MeasureTheory.IsFamilyMeasurePreserving
      (fun (g : G) (y : CoinducedSpace L X) ↦ g • y) ν :=
    isFamilyMeasurePreserving_coinducedProductMeasure L hμ
  have hP_mp : MeasureTheory.IsFamilyMeasurePreserving T P := hν_mp.prod hν_mp
  rw [MeasureTheory.isFamilyWeaklyMixing_iff, MeasureTheory.isFamilyErgodic_iff]
  refine ⟨hP_mp, fun S hS hS_inv ↦ ?_⟩
  let e : ((G ⧸ K) ⊕ (G ⧸ K) → X) ≃ᵐ (CoinducedSpace L X × CoinducedSpace L X) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : (G ⧸ K) ⊕ (G ⧸ K) ↦ X)
  let π₂ : Measure ((G ⧸ K) ⊕ (G ⧸ K) → X) := Measure.infinitePi (fun _ : (G ⧸ K) ⊕ (G ⧸ K) ↦ μ)
  have he_mp : MeasurePreserving e π₂ P :=
    measurePreserving_sumPiEquivProdPi_coinduced L μ
  have hcov : ∃ D : Set (Set ((G ⧸ K) ⊕ (G ⧸ K) → X)), D.Countable ∧
      D ⊆ measurableCylinders (fun _ : (G ⧸ K) ⊕ (G ⧸ K) ↦ X) ∧ π₂ (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.mpr (univ_mem_measurableCylinders _), by simp⟩
  have hsq : P.real S = P.real S * P.real S := by
    refine sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_))
    rw [zero_add]
    have hδ : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.mpr (by linarith)
    obtain ⟨C, hC, hπC⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := π₂) isSetRing_measurableCylinders hcov generateFrom_measurableCylinders.symm
      (e.measurable hS) hδ
    rcases (mem_measurableCylinders C).mp hC with ⟨I, B, hB, rfl⟩
    let D : Set (CoinducedSpace L X × CoinducedSpace L X) := e.symm ⁻¹' cylinder I B
    have hD_meas : MeasurableSet D := e.symm.measurable hB.cylinder
    have hDS_lt : P.real (D ∆ S) < ε / 4 := by
      have hsymm : e ⁻¹' (D ∆ S) = cylinder I B ∆ (e ⁻¹' S) := by
        ext z
        simp [D, mem_symmDiff]
      have hP_symm : P (D ∆ S) = π₂ (cylinder I B ∆ (e ⁻¹' S)) := by
        rw [← hsymm, he_mp.measure_preimage (hD_meas.symmDiff hS).nullMeasurableSet]
      have hlt : P (D ∆ S) < ENNReal.ofReal (ε / 4) := hP_symm ▸ hπC
      exact ENNReal.toReal_lt_of_lt_ofReal hlt
    let F : Finset (G ⧸ K) := I.image (Sum.elim id id)
    obtain ⟨g, hdisjF⟩ := exists_disjoint_smul_finset_of_infinite K F
    let shiftQ2 : G → ((G ⧸ K) ⊕ (G ⧸ K)) ≃ ((G ⧸ K) ⊕ (G ⧸ K)) := fun g' ↦
      Equiv.sumCongr (MulAction.toPerm g') (MulAction.toPerm g')
    let I' : Finset ((G ⧸ K) ⊕ (G ⧸ K)) := I.map (shiftQ2 g⁻¹).toEmbedding
    have hdisjI : Disjoint I I' := by
      rw [Finset.disjoint_left]
      intro i hiI hiI'
      rw [Finset.mem_map] at hiI'
      rcases hiI' with ⟨j, hjI, hji⟩
      have hiF : Sum.elim id id i ∈ F := Finset.mem_image_of_mem _ hiI
      have hjF : Sum.elim id id j ∈ F := Finset.mem_image_of_mem _ hjI
      have hmem : Sum.elim id id i ∈ F.map (MulAction.toPerm g⁻¹).toEmbedding := by
        refine Finset.mem_map.mpr ⟨Sum.elim id id j, hjF, ?_⟩
        rw [← hji]
        cases j <;> rfl
      exact (Finset.disjoint_left.mp hdisjF) hiF hmem
    let diagK : (G ⧸ K) ⊕ (G ⧸ K) → K :=
      Sum.elim (schreierCocycle L g) (schreierCocycle L g)
    let ψ : (I' → X) → (I → X) := fun w i ↦
      diagK (shiftQ2 g⁻¹ i.1) • w ⟨shiftQ2 g⁻¹ i.1, Finset.mem_map_equiv.mpr (by
        rw [Equiv.symm_apply_apply]
        exact i.2)⟩
    have hψ_meas : Measurable ψ := measurable_pi_iff.mpr fun i ↦
      (measurable_const_smul _).comp (measurable_pi_apply _)
    have hpre_D : e ⁻¹' (T g ⁻¹' D) = cylinder I' (ψ ⁻¹' B) := by
      ext z
      have hres : I.restrict (e.symm (T g (e z))) = ψ (I'.restrict z) := by
        funext ⟨i, hi⟩
        cases i with
        | inl q =>
          change (g • (e z).1) q = _
          rw [CoinducedSpace.smul_apply]
          rfl
        | inr q =>
          change (g • (e z).2) q = _
          rw [CoinducedSpace.smul_apply]
          rfl
      change I.restrict (e.symm (T g (e z))) ∈ B ↔ I'.restrict z ∈ ψ ⁻¹' B
      rw [hres, Set.mem_preimage]
    have hD_inter : P (D ∩ T g ⁻¹' D) = P D * P D := by
      have hpre_eq : e ⁻¹' (D ∩ T g ⁻¹' D) = cylinder I B ∩ cylinder I' (ψ ⁻¹' B) := by
        rw [Set.preimage_inter, hpre_D]
        ext z
        simp [D]
      have hD_meas_pre : MeasurableSet (T g ⁻¹' D) := (hP_mp g).measurable hD_meas
      rw [← he_mp.measure_preimage (hD_meas.inter hD_meas_pre).nullMeasurableSet, hpre_eq,
        infinitePi_inter_cylinder_of_disjoint μ hdisjI hB (hψ_meas hB)]
      have hPD : P D = π₂ (cylinder I B) := by
        have h1 : e ⁻¹' D = cylinder I B := by ext z; simp [D]
        rw [← h1, he_mp.measure_preimage hD_meas.nullMeasurableSet]
      have hPTD : P (T g ⁻¹' D) = π₂ (cylinder I' (ψ ⁻¹' B)) := by
        rw [← hpre_D, he_mp.measure_preimage hD_meas_pre.nullMeasurableSet]
      rw [← hPD, ← hPTD, (hP_mp g).measure_preimage hD_meas.nullMeasurableSet]
    have hD_inter_real : P.real (D ∩ T g ⁻¹' D) = P.real D * P.real D := by
      change (P (D ∩ T g ⁻¹' D)).toReal = (P D).toReal * (P D).toReal
      rw [hD_inter, ENNReal.toReal_mul]
    have hS_inter : P (S ∩ T g ⁻¹' S) = P S := by
      have hae : S ∩ T g ⁻¹' S =ᵐ[P] S := by
        filter_upwards [hS_inv g] with p hp
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hp.mpr h⟩⟩
      exact measure_congr hae
    have hS_inter_real : P.real (S ∩ T g ⁻¹' S) = P.real S := by
      change (P (S ∩ T g ⁻¹' S)).toReal = (P S).toReal
      rw [hS_inter]
    have hdiff₁ : |P.real S - P.real D * P.real D| ≤ 2 * P.real (D ∆ S) := by
      rw [← hS_inter_real, ← hD_inter_real, abs_sub_comm]
      refine (abs_measureReal_sub_le_measureReal_symmDiff P _ _).trans ?_
      have hsub : (D ∩ T g ⁻¹' D) ∆ (S ∩ T g ⁻¹' S) ⊆ (D ∆ S) ∪ T g ⁻¹' (D ∆ S) := by
        intro p hp
        simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union, Set.mem_preimage] at hp ⊢
        tauto
      have hle : P ((D ∩ T g ⁻¹' D) ∆ (S ∩ T g ⁻¹' S)) ≤ P (D ∆ S) + P (D ∆ S) := by
        calc P ((D ∩ T g ⁻¹' D) ∆ (S ∩ T g ⁻¹' S))
            ≤ P ((D ∆ S) ∪ T g ⁻¹' (D ∆ S)) := measure_mono hsub
          _ ≤ P (D ∆ S) + P (T g ⁻¹' (D ∆ S)) := measure_union_le _ _
          _ = P (D ∆ S) + P (D ∆ S) := by
            rw [(hP_mp g).measure_preimage (hD_meas.symmDiff hS).nullMeasurableSet]
      have htoReal := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩) hle
      rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at htoReal
      linarith [show P.real (D ∆ S) = (P (D ∆ S)).toReal from rfl,
        show P.real ((D ∩ T g ⁻¹' D) ∆ (S ∩ T g ⁻¹' S)) =
          (P ((D ∩ T g ⁻¹' D) ∆ (S ∩ T g ⁻¹' S))).toReal from rfl]
    have hdiff₂ : |P.real D * P.real D - P.real S * P.real S| ≤ 2 * P.real (D ∆ S) := by
      have h1 : |P.real D - P.real S| ≤ P.real (D ∆ S) :=
        abs_measureReal_sub_le_measureReal_symmDiff P D S
      have hD_nonneg : 0 ≤ P.real D := measureReal_nonneg
      have hS_nonneg : 0 ≤ P.real S := measureReal_nonneg
      have hD_le : P.real D ≤ 1 := measureReal_le_one
      have hS_le : P.real S ≤ 1 := measureReal_le_one
      calc |P.real D * P.real D - P.real S * P.real S|
          = |(P.real D - P.real S) * (P.real D + P.real S)| := by ring_nf
        _ = |P.real D - P.real S| * |P.real D + P.real S| := abs_mul _ _
        _ = |P.real D - P.real S| * (P.real D + P.real S) := by
            rw [abs_of_nonneg (add_nonneg hD_nonneg hS_nonneg)]
        _ ≤ P.real (D ∆ S) * (1 + 1) := by gcongr
        _ = 2 * P.real (D ∆ S) := by ring
    calc |P.real S - P.real S * P.real S|
        = |(P.real S - P.real D * P.real D) +
            (P.real D * P.real D - P.real S * P.real S)| := by ring_nf
      _ ≤ |P.real S - P.real D * P.real D| +
            |P.real D * P.real D - P.real S * P.real S| := abs_add_le _ _
      _ ≤ 2 * P.real (D ∆ S) + 2 * P.real (D ∆ S) := add_le_add hdiff₁ hdiff₂
      _ ≤ ε := by linarith
  have h01 : P.real S = 0 ∨ P.real S = 1 := by
    have hfac : P.real S * (1 - P.real S) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1).symm
  rcases h01 with h0 | h1
  · exact Or.inl ((measureReal_eq_zero_iff (measure_ne_top P S)).mp h0)
  · right
    have hsum : P S + P Sᶜ = 1 := by
      rw [measure_add_measure_compl hS, measure_univ]
    have hsum_real : P.real S + P.real Sᶜ = 1 := by
      have hr := congrArg ENNReal.toReal hsum
      rwa [ENNReal.toReal_add (measure_ne_top P S) (measure_ne_top P Sᶜ),
        ENNReal.toReal_one] at hr
    have hc0 : P.real Sᶜ = 0 := by linarith
    exact (measureReal_eq_zero_iff (measure_ne_top P Sᶜ)).mp hc0

/-- Equivalent formulation of Proposition 2.4 (2) using `¬ K.FiniteIndex`. -/
theorem isFamilyWeaklyMixing_coinducedProductMeasure_of_not_finiteIndex {G : Type*} [Group G]
    {K : Subgroup G} (L : CosetSection K) {X : Type*} [MeasurableSpace X] [MulAction K X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : ∀ k : K, MeasurePreserving (fun x : X ↦ k • x) μ μ)
    (hK : ¬ K.FiniteIndex) :
    MeasureTheory.IsFamilyWeaklyMixing (fun (g : G) (y : CoinducedSpace L X) ↦ g • y)
      (coinducedProductMeasure L μ) := by
  have : Infinite (G ⧸ K) := (infinite_quotient_iff_not_finiteIndex K).mpr hK
  exact isFamilyWeaklyMixing_coinducedProductMeasure L hμ

end WeaklyMixing

end Papers.arxiv_1711_02251

end
