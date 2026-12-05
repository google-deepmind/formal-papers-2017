module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriko Pitones, Enrique Reyes, Jonathan
   Toledo, "Monomial ideals of weighted oriented graphs", arXiv:1710.03785v1,
   https://arxiv.org/abs/1710.03785v1, DOI: https://doi.org/10.37236/8479. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_03785.ExampleCharDepBasic

import PaperLib.RingTheory.CohenMacaulay.MiracleFlatness.Hironaka
import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-!
# Example 5.8: Universal Unimodular Linear System of Parameters and Hironaka Flatness

This module constructs the universal unimodular linear system of parameters
`θ₀, θ₁, θ₂` for the 11-vertex simple graph `charDepSimpleGraph` of Example 5.8 in Pitones,
Reyes, and Toledo, *Monomial ideals of weighted oriented graphs* (`arXiv:1710.03785v1`, Section 5):

- `θ₀ = x₁ + x₄ + x₇ + x₈`,
- `θ₁ = x₂ + x₅ + x₇ + x₁₀ + x₁₁`,
- `θ₂ = x₃ + x₆ + x₇ + x₉ + x₁₁`.

On every one of the 20 facets of `charDepSimpleGraph`, the restriction matrix of `(θ₀, θ₁, θ₂)`
has determinant `±1` over `ℤ`, making the edge ring `K[x₁..x₁₁] / I(G)` a finite torsion-free
algebra over `K[y₀, y₁, y₂]` for every field `K`. Applying global Hironaka miracle flatness
yields `isCohenMacaulay_edgeRing_iff_flat`.

## Main declarations

- `Papers.arxiv_1710_03785.thetaCoeff`, `Papers.arxiv_1710_03785.thetaPoly`
- `Papers.arxiv_1710_03785.lsopLift`, `Papers.arxiv_1710_03785.lsopHom`
- `Papers.arxiv_1710_03785.restrictFacet`
- `Papers.arxiv_1710_03785.isCohenMacaulay_edgeRing_iff_flat`

## Source correspondence

- `main.tex` (Section 5, Example 5.8, lines 809–890).
-/

public section

namespace Papers.arxiv_1710_03785

open Finset MvPolynomial TauCeti.GradedAlgebra

section UnimodularLSOP

/-- Integer coefficient matrix for the three linear forms `θ₀, θ₁, θ₂` of the universal
unimodular linear system of parameters on `charDepSimpleGraph`. -/
def thetaCoeff : Fin 3 → Fin 11 → ℤ :=
  ![![1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0],
    ![0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1],
    ![0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1]]

/-- Definitional unfolding of `thetaCoeff`. -/
lemma thetaCoeff_def :
    thetaCoeff =
      ![![1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0],
        ![0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1],
        ![0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1]] := by rfl

private def facetMat (j : Fin 20) (r c : Fin 3) : ℤ := thetaCoeff r (charDepFacetVert j c)

private def det3 (M : Fin 3 → Fin 3 → ℤ) : ℤ :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
  M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
  M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

private def adj3 (M : Fin 3 → Fin 3 → ℤ) : Fin 3 → Fin 3 → ℤ :=
  ![![M 1 1 * M 2 2 - M 1 2 * M 2 1, -(M 0 1 * M 2 2 - M 0 2 * M 2 1),
      M 0 1 * M 1 2 - M 0 2 * M 1 1],
    ![-(M 1 0 * M 2 2 - M 1 2 * M 2 0), M 0 0 * M 2 2 - M 0 2 * M 2 0,
      -(M 0 0 * M 1 2 - M 0 2 * M 1 0)],
    ![M 1 0 * M 2 1 - M 1 1 * M 2 0, -(M 0 0 * M 2 1 - M 0 1 * M 2 0),
      M 0 0 * M 1 1 - M 0 1 * M 1 0]]

private def facetInvMat (j : Fin 20) (r c : Fin 3) : ℤ :=
  det3 (facetMat j) * adj3 (facetMat j) r c

private lemma facetMat_mul_inv (j : Fin 20) (r s : Fin 3) :
    (∑ c : Fin 3, facetMat j r c * facetInvMat j c s) = if r = s then 1 else 0 := by
  have h : ∀ j : Fin 20, ∀ r s : Fin 3,
      (∑ c : Fin 3, facetMat j r c * facetInvMat j c s) = if r = s then 1 else 0 := by decide
  exact h j r s

private lemma facetInvMat_mul (j : Fin 20) (r s : Fin 3) :
    (∑ c : Fin 3, facetInvMat j r c * facetMat j c s) = if r = s then 1 else 0 := by
  have h : ∀ j : Fin 20, ∀ r s : Fin 3,
      (∑ c : Fin 3, facetInvMat j r c * facetMat j c s) = if r = s then 1 else 0 := by decide
  exact h j r s

/-- The `r`-th linear form `θᵣ` of the universal unimodular LSOP over `K`. -/
noncomputable def thetaPoly (K : Type*) [CommRing K] (r : Fin 3) :
    MvPolynomial (Fin 11) K :=
  ∑ v : Fin 11, C (thetaCoeff r v : K) * X v

/-- Definitional unfolding of `thetaPoly`. -/
lemma thetaPoly_def (K : Type*) [CommRing K] (r : Fin 3) :
    thetaPoly K r = ∑ v : Fin 11, C (thetaCoeff r v : K) * X v := by rfl

/-- Explicit expansion of `θ₀ = x₁ + x₄ + x₇ + x₈`. -/
theorem thetaPoly_zero (K : Type*) [CommRing K] :
    thetaPoly K 0 = X 0 + X 3 + X 6 + X 7 := by
  simp only [thetaPoly, Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Finset.univ_eq_empty, Finset.sum_empty, thetaCoeff]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Explicit expansion of `θ₁ = x₂ + x₅ + x₇ + x₁₀ + x₁₁`. -/
theorem thetaPoly_one (K : Type*) [CommRing K] :
    thetaPoly K 1 = X 1 + X 4 + X 6 + X 9 + X 10 := by
  simp only [thetaPoly, Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Finset.univ_eq_empty, Finset.sum_empty, thetaCoeff]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Explicit expansion of `θ₂ = x₃ + x₆ + x₇ + x₉ + x₁₁`. -/
theorem thetaPoly_two (K : Type*) [CommRing K] :
    thetaPoly K 2 = X 2 + X 5 + X 6 + X 8 + X 10 := by
  simp only [thetaPoly, Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Finset.univ_eq_empty, Finset.sum_empty, thetaCoeff]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Each LSOP form `θᵣ` is homogeneous of degree `1`. -/
theorem thetaPoly_mem_homogeneousSubmodule (K : Type*) [CommRing K] (r : Fin 3) :
    thetaPoly K r ∈ homogeneousSubmodule (Fin 11) K 1 := by
  rw [thetaPoly]
  refine Submodule.sum_mem _ fun v _ ↦ ?_
  rw [mem_homogeneousSubmodule, show (1 : ℕ) = 0 + 1 from rfl]
  exact (isHomogeneous_C _ _).mul (isHomogeneous_X K v)

/-- The `K`-algebra homomorphism `K[y₀, y₁, y₂] → K[x₁..x₁₁]` sending `yᵣ ↦ θᵣ`. -/
noncomputable def lsopLift (K : Type*) [CommRing K] :
    MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 11) K :=
  aeval (thetaPoly K)

/-- Definitional unfolding of `lsopLift`. -/
lemma lsopLift_def (K : Type*) [CommRing K] :
    lsopLift K = aeval (thetaPoly K) := by rfl

/-- Evaluation of `lsopLift` on a variable `X r`. -/
@[simp, grind =] theorem lsopLift_X (K : Type*) [CommRing K] (r : Fin 3) :
    lsopLift K (X r) = thetaPoly K r := by
  simp [lsopLift]

/-- The `K`-algebra homomorphism `K[y₀, y₁, y₂] → K[x₁..x₁₁] / I(G)` sending `yᵣ ↦ θᵣ mod I(G)`. -/
noncomputable def lsopHom (K : Type*) [CommRing K] :
    MvPolynomial (Fin 3) K →ₐ[K] (MvPolynomial (Fin 11) K ⧸ charDepSimpleGraph.edgeIdeal K) :=
  (Ideal.Quotient.mkₐ K (charDepSimpleGraph.edgeIdeal K)).comp (lsopLift K)

/-- Definitional unfolding of `lsopHom`. -/
lemma lsopHom_def (K : Type*) [CommRing K] :
    lsopHom K = (Ideal.Quotient.mkₐ K (charDepSimpleGraph.edgeIdeal K)).comp (lsopLift K) := by
  rfl

/-- Evaluation of `lsopHom` on any polynomial `p`. -/
@[simp, grind =] theorem lsopHom_apply (K : Type*) [CommRing K] (p : MvPolynomial (Fin 3) K) :
    lsopHom K p = Ideal.Quotient.mk (charDepSimpleGraph.edgeIdeal K) (lsopLift K p) := by rfl

/-- Evaluation of `lsopHom` on a variable `X r`. -/
@[grind =] theorem lsopHom_X (K : Type*) [CommRing K] (r : Fin 3) :
    lsopHom K (X r) = Ideal.Quotient.mk (charDepSimpleGraph.edgeIdeal K) (thetaPoly K r) := by
  simp [lsopHom_apply]

private lemma weight_one_eq_degree {ι : Type*} (m : ι →₀ ℕ) :
    Finsupp.weight (1 : ι → ℕ) m = m.degree := by
  simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]

/-- `lsopLift` preserves homogeneous degree. -/
theorem lsopLift_mem_homogeneousSubmodule (K : Type*) [CommRing K] {d : ℕ}
    {p : MvPolynomial (Fin 3) K} (hp : p ∈ homogeneousSubmodule (Fin 3) K d) :
    lsopLift K p ∈ homogeneousSubmodule (Fin 11) K d := by
  have hp_deg : p.IsHomogeneous d := (mem_homogeneousSubmodule d p).mp hp
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun α hα ↦ ?_
  have hαd : α.degree = d := by
    rw [← weight_one_eq_degree]; exact hp_deg (mem_support_iff.mp hα)
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq, Finsupp.prod, map_prod]
  have hprod : (∏ r ∈ α.support, (lsopLift K) (X r ^ α r)) ∈
      homogeneousSubmodule (Fin 11) K (∑ r ∈ α.support, α r) := by
    induction α.support using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact (mem_homogeneousSubmodule 0 1).mpr (isHomogeneous_one (Fin 11) K)
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hpow : (lsopLift K) (X a ^ α a) ∈ homogeneousSubmodule (Fin 11) K (α a) := by
        rw [map_pow, lsopLift, aeval_X, mem_homogeneousSubmodule]
        have h1 : (thetaPoly K a).IsHomogeneous 1 :=
          (mem_homogeneousSubmodule 1 _).mp (thetaPoly_mem_homogeneousSubmodule K a)
        simpa using h1.pow (α a)
      exact SetLike.mul_mem_graded hpow ih
  have hC : C (p.coeff α) ∈ homogeneousSubmodule (Fin 11) K 0 :=
    (mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C (Fin 11) _)
  have hmul := SetLike.mul_mem_graded hC hprod
  have hdeg : ∑ a ∈ α.support, α a = d := hαd
  rwa [zero_add, hdeg] at hmul

/-- Coordinate restriction of `K[x₁..x₁₁]` onto the `j`-th facet of `charDepSimpleGraph`. -/
noncomputable def restrictFacet (K : Type*) [CommRing K] (j : Fin 20) :
    MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 3) K :=
  aeval fun v ↦ ∑ c : Fin 3, if charDepFacetVert j c = v then X c else 0

/-- Definitional unfolding of `restrictFacet`. -/
lemma restrictFacet_def (K : Type*) [CommRing K] (j : Fin 20) :
    restrictFacet K j =
      aeval fun v ↦ ∑ c : Fin 3, if charDepFacetVert j c = v then X c else 0 := by rfl

private lemma restrictFacet_X_facetVert (K : Type*) [CommRing K] (j : Fin 20) (c : Fin 3) :
    restrictFacet K j (X (charDepFacetVert j c)) = X c := by
  rw [restrictFacet, aeval_X, Finset.sum_eq_single c]
  · simp
  · intro b _ hbc
    exact ite_eq_right_iff.mpr fun h ↦ (hbc (charDepFacetVert_injective j h)).elim
  · intro hc; exact (hc (Finset.mem_univ c)).elim

private lemma restrictFacet_X_notMem (K : Type*) [CommRing K] (j : Fin 20) {v : Fin 11}
    (hv : v ∉ charDepFacetFinset j) : restrictFacet K j (X v) = 0 := by
  rw [restrictFacet, aeval_X]
  refine Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun h ↦ (hv ?_).elim
  exact (mem_charDepFacetFinset_iff j v).mpr ⟨c, h⟩

private lemma restrictFacet_eq_zero_of_mem_edgeIdeal (K : Type*) [CommRing K] (j : Fin 20)
    {f : MvPolynomial (Fin 11) K} (hf : f ∈ charDepSimpleGraph.edgeIdeal K) :
    restrictFacet K j f = 0 := by
  have hle : charDepSimpleGraph.edgeIdeal K ≤ RingHom.ker (restrictFacet K j) := by
    rw [SimpleGraph.edgeIdeal_def, Ideal.span_le]
    rintro _ ⟨u, v, huv, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_mul]
    by_cases hu : u ∈ charDepFacetFinset j
    · have hv : v ∉ charDepFacetFinset j := fun hv ↦
        charDepFacetFinset_indep j hu hv (charDepSimpleGraph.ne_of_adj huv) huv
      rw [restrictFacet_X_notMem K j hv, mul_zero]
    · rw [restrictFacet_X_notMem K j hu, zero_mul]
  exact RingHom.mem_ker.mp (hle hf)

private noncomputable def invMatHom (K : Type*) [CommRing K] (j : Fin 20) :
    MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
  aeval fun c ↦ ∑ s : Fin 3, C (facetInvMat j c s : K) * X s

private lemma charDepFacetFinset_eq_image (j : Fin 20) :
    charDepFacetFinset j = Finset.univ.image (charDepFacetVert j) := by
  ext x
  simp only [mem_charDepFacetFinset_iff, Finset.mem_image, Finset.mem_univ, true_and]

private lemma invMatHom_comp_restrict_lsop (K : Type*) [CommRing K] (j : Fin 20) :
    ((invMatHom K j).comp (restrictFacet K j)).comp (lsopLift K) =
      AlgHom.id K (MvPolynomial (Fin 3) K) := by
  apply MvPolynomial.algHom_ext
  intro r
  simp only [AlgHom.comp_apply, AlgHom.id_apply, lsopLift, aeval_X, thetaPoly, map_sum, map_mul]
  have hC_rf : ∀ a : K, restrictFacet K j (C a) = C a := fun a ↦ by
    rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
  have hC_inv : ∀ a : K, invMatHom K j (C a) = C a := fun a ↦ by
    rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
  have hsum : (∑ v : Fin 11, C (thetaCoeff r v : K) * restrictFacet K j (X v)) =
      ∑ c : Fin 3, C (facetMat j r c : K) * X c := by
    rw [← Finset.sum_subset (Finset.subset_univ (charDepFacetFinset j))]
    · rw [charDepFacetFinset_eq_image,
        Finset.sum_image (fun _ _ _ _ h ↦ charDepFacetVert_injective j h)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [restrictFacet_X_facetVert, facetMat]
    · intro v _ hv
      rw [restrictFacet_X_notMem K j hv, mul_zero]
  simp_rw [hC_rf, ← map_mul, ← map_sum]
  rw [hsum, map_sum]
  simp_rw [map_mul, hC_inv, invMatHom, aeval_X, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ s : Fin 3,
      (∑ c : Fin 3, C (facetMat j r c : K) * (C (facetInvMat j c s : K) * X s)) =
        if r = s then X s else 0 := fun s ↦ by
    have hmul : (∑ c : Fin 3, C (facetMat j r c : K) * (C (facetInvMat j c s : K) * X s)) =
        C ((∑ c : Fin 3, facetMat j r c * facetInvMat j c s : ℤ) : K) * X s := by
      simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, Int.cast_sum, Int.cast_mul]
    rw [hmul, facetMat_mul_inv j r s]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

private lemma restrict_lsop_comp_invMatHom (K : Type*) [CommRing K] (j : Fin 20) :
    ((restrictFacet K j).comp (lsopLift K)).comp (invMatHom K j) =
      AlgHom.id K (MvPolynomial (Fin 3) K) := by
  apply MvPolynomial.algHom_ext
  intro c
  simp only [AlgHom.comp_apply, AlgHom.id_apply, invMatHom, aeval_X, map_sum, map_mul]
  have hC_rf : ∀ a : K, restrictFacet K j (C a) = C a := fun a ↦ by
    rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
  have hC_ls : ∀ a : K, lsopLift K (C a) = C a := fun a ↦ by
    rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
  have hrf : ∀ s : Fin 3, restrictFacet K j (lsopLift K (X s)) =
      ∑ k : Fin 3, C (facetMat j s k : K) * X k := fun s ↦ by
    simp only [lsopLift, aeval_X, thetaPoly, map_sum, map_mul, hC_rf]
    rw [← Finset.sum_subset (Finset.subset_univ (charDepFacetFinset j))]
    · rw [charDepFacetFinset_eq_image,
        Finset.sum_image (fun _ _ _ _ h ↦ charDepFacetVert_injective j h)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [restrictFacet_X_facetVert, facetMat]
    · intro v _ hv
      rw [restrictFacet_X_notMem K j hv, mul_zero]
  simp_rw [hC_ls, hC_rf, hrf, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ k : Fin 3,
      (∑ s : Fin 3, C (facetInvMat j c s : K) * (C (facetMat j s k : K) * X k)) =
        if c = k then X k else 0 := fun k ↦ by
    have hmul : (∑ s : Fin 3, C (facetInvMat j c s : K) * (C (facetMat j s k : K) * X k)) =
        C ((∑ s : Fin 3, facetInvMat j c s * facetMat j s k : ℤ) : K) * X k := by
      simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, Int.cast_sum, Int.cast_mul]
    rw [hmul, facetInvMat_mul j c k]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

private lemma coeff_restrictFacet_of_support_subset (K : Type*) [CommRing K] (j : Fin 20)
    (f : MvPolynomial (Fin 11) K) {m : Fin 11 →₀ ℕ} (hm : m.support ⊆ charDepFacetFinset j) :
    (restrictFacet K j f).coeff
        (Finsupp.equivFunOnFinite.symm (fun c : Fin 3 ↦ m (charDepFacetVert j c))) =
      f.coeff m := by
  classical
  let e_j : (Fin 11 →₀ ℕ) → (Fin 3 →₀ ℕ) :=
    fun n ↦ Finsupp.equivFunOnFinite.symm (fun c : Fin 3 ↦ n (charDepFacetVert j c))
  have hmon : ∀ (n : Fin 11 →₀ ℕ) (a : K),
      restrictFacet K j (monomial n a) =
        if n.support ⊆ charDepFacetFinset j then monomial (e_j n) a else 0 := fun n a ↦ by
    rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq,
      Finsupp.prod, map_prod]
    split_ifs with hsub
    · have hprod : (∏ v ∈ n.support, restrictFacet K j (X v ^ n v)) =
          ∏ c : Fin 3, (X c : MvPolynomial (Fin 3) K) ^ n (charDepFacetVert j c) := by
        rw [Finset.prod_subset hsub]
        · rw [charDepFacetFinset_eq_image,
            Finset.prod_image (fun _ _ _ _ h ↦ charDepFacetVert_injective j h)]
          refine Finset.prod_congr rfl fun c _ ↦ ?_
          rw [map_pow, restrictFacet_X_facetVert]
        · intro v _ hv
          rw [Finsupp.notMem_support_iff.mp hv, pow_zero, map_one]
      rw [hprod]
      have hprod2 : (∏ c : Fin 3, (X c : MvPolynomial (Fin 3) K) ^ n (charDepFacetVert j c)) =
          monomial (e_j n) 1 := by
        rw [monomial_eq, map_one, one_mul, Finsupp.prod]
        rw [← Finset.prod_subset (Finset.subset_univ (e_j n).support)]
        · refine Finset.prod_congr rfl fun c _ ↦ rfl
        · intro c _ hc
          have hc0 : e_j n c = 0 := Finsupp.notMem_support_iff.mp hc
          change (X c : MvPolynomial (Fin 3) K) ^ (e_j n c) = 1
          rw [hc0, pow_zero]
      rw [hprod2, C_mul_monomial, mul_one]
    · obtain ⟨v, hvn, hvnot⟩ := Finset.not_subset.mp hsub
      have hpos : n v ≠ 0 := Finsupp.mem_support_iff.mp hvn
      have hz : restrictFacet K j (X v ^ n v) = 0 := by
        rw [map_pow, restrictFacet_X_notMem K j hvnot, zero_pow hpos]
      rw [Finset.prod_eq_zero hvn hz, mul_zero]
  conv_lhs => rw [f.as_sum, map_sum]
  rw [coeff_sum]
  have hsingle : ∀ n ∈ f.support,
      (restrictFacet K j (monomial n (f.coeff n))).coeff (e_j m) =
        if n = m then f.coeff m else 0 := fun n _ ↦ by
    rw [hmon]
    by_cases hsub : n.support ⊆ charDepFacetFinset j
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hsub).elim)]
      by_cases hnm : n = m
      · subst hnm; simp [coeff_monomial]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hnm h).elim), coeff_monomial, ite_eq_right_iff]
        intro heq
        exfalso
        apply hnm
        ext v
        by_cases hv : v ∈ charDepFacetFinset j
        · obtain ⟨c, rfl⟩ := (mem_charDepFacetFinset_iff j v).mp hv
          exact congrFun (congrArg DFunLike.coe heq) c
        · rw [Finsupp.notMem_support_iff.mp (fun h ↦ hv (hsub h)),
            Finsupp.notMem_support_iff.mp (fun h ↦ hv (hm h))]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hsub h).elim)]
      by_cases hnm : n = m
      · subst hnm; exact (hsub hm).elim
      · simp [hnm]
  rw [Finset.sum_congr rfl hsingle]
  by_cases hmf : m ∈ f.support
  · simp [hmf]
  · simp [notMem_support_iff.mp hmf]

/-- Global Hironaka miracle flatness equivalence: `K[x₁..x₁₁] / I(G)` is Cohen–Macaulay if and
only if it is flat over `K[y₀, y₁, y₂]` via the universal unimodular LSOP `lsopHom K`. -/
theorem isCohenMacaulay_edgeRing_iff_flat (K : Type*) [Field K] :
    let _ : Algebra (MvPolynomial (Fin 3) K)
        (MvPolynomial (Fin 11) K ⧸ charDepSimpleGraph.edgeIdeal K) :=
      (lsopHom K).toRingHom.toAlgebra
    TauCeti.Ring.IsCohenMacaulay
        (MvPolynomial (Fin 11) K ⧸ charDepSimpleGraph.edgeIdeal K) ↔
      Module.Flat (MvPolynomial (Fin 3) K)
        (MvPolynomial (Fin 11) K ⧸ charDepSimpleGraph.edgeIdeal K) := by
  let P := MvPolynomial (Fin 3) K
  let S := MvPolynomial (Fin 11) K
  let I := charDepSimpleGraph.edgeIdeal K
  let A := S ⧸ I
  let _ : Algebra P A := (lsopHom K).toRingHom.toAlgebra
  let facetQuot : Fin 20 → A →ₐ[K] P := fun j ↦
    Ideal.Quotient.liftₐ I ((invMatHom K j).comp (restrictFacet K j))
      fun f hf ↦ by simp [restrictFacet_eq_zero_of_mem_edgeIdeal K j hf]
  have hcomp_id : ∀ j : Fin 20, ∀ p : P, facetQuot j (lsopHom K p) = p := fun j p ↦ by
    change ((invMatHom K j).comp (restrictFacet K j)).comp (lsopLift K) p = p
    rw [invMatHom_comp_restrict_lsop K j, AlgHom.id_apply]
  let embed : A →ₗ[P] (Fin 20 → P) :=
    { toFun := fun a j ↦ facetQuot j a
      map_add' := fun a b ↦ funext fun j ↦ map_add (facetQuot j) a b
      map_smul' := fun p a ↦ funext fun j ↦ by
        change facetQuot j (lsopHom K p * a) = p * facetQuot j a
        rw [map_mul, hcomp_id j p] }
  have hinj : Function.Injective embed := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, SimpleGraph.mem_edgeIdeal_iff]
    intro m hm hind
    obtain ⟨j, hj⟩ := exists_charDepFacet_subset_of_isIndepSet hind
    have h0 : invMatHom K j (restrictFacet K j f) = 0 := congrFun ha j
    have hrf0 : restrictFacet K j f = 0 := by
      have h1 := congrArg ((restrictFacet K j).comp (lsopLift K)) h0
      rw [map_zero] at h1
      change (((restrictFacet K j).comp (lsopLift K)).comp (invMatHom K j))
        (restrictFacet K j f) = 0 at h1
      rwa [restrict_lsop_comp_invMatHom K j, AlgHom.id_apply] at h1
    have hcoeff := coeff_restrictFacet_of_support_subset K j f hj
    rw [hrf0] at hcoeff
    exact (mem_support_iff.mp hm) (by simpa using hcoeff.symm)
  have : IsNoetherianRing P := MvPolynomial.isNoetherianRing
  have : Module.Finite P A := Module.Finite.of_injective embed hinj
  have : Module.IsTorsionFree P A := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro p a hpa
    have hemb : ∀ j : Fin 20, p * embed a j = 0 := fun j ↦ by
      have := congrFun (congrArg embed hpa) j
      simpa [map_smul] using this
    by_cases hp : p = 0
    · exact .inl hp
    · refine .inr (hinj ?_)
      funext j
      exact (mul_eq_zero.mp (hemb j)).resolve_left hp
  have : IsRegularRing P := MvPolynomial.isRegularRing_of_isRegularRing K
  exact IsRegularRing.isCohenMacaulay_iff_flat_of_isTorsionFree (A := P) (B := A)

end UnimodularLSOP

end Papers.arxiv_1710_03785
