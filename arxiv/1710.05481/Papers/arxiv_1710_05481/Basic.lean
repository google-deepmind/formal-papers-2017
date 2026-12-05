module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suryajith Chillara, Nutan Limaye, Srikanth
   Srinivasan, "Small-depth Multilinear Formula Lower Bounds for Iterated Matrix Multiplication,
   with Applications", arXiv:1710.05481, https://arxiv.org/abs/1710.05481. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.WordPolynomial
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.Finset.Card
import CslibFrontier.Foundations.LinearAlgebra.Matrix.ListProd
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Degree.Domain

/-!
# Basic Setup: Multilinear Polynomials, Iterated Matrix Multiplication, and Decompositions

This module formalizes Section 2.1 (`sec:basic`) and the decomposition definitions of Section 4
(`sec:mainpf`, Step 1) of Chillara, Limaye, and Srinivasan (`arXiv:1710.05481`):

## Main definitions

* `Papers.arxiv_1710_05481.IsMultilinear`: multilinear polynomials (`degreeOf x ≤ 1` in each
  variable).
* `Papers.arxiv_1710_05481.imm2VarEquiv`: canonical bijection between `Fin (4 * d)` and
  `Fin d × Fin 2 × Fin 2`.
* `Papers.arxiv_1710_05481.imm2Matrix`, `Papers.arxiv_1710_05481.imm2MatProd`,
  `Papers.arxiv_1710_05481.imm2`, `Papers.arxiv_1710_05481.imm2Fin`: the `2 × 2` iterated
  matrix multiplication polynomial `IMM_d = M(0, 0) + M(0, 1)`.
* `Papers.arxiv_1710_05481.IsTProduct`: `t`-product polynomials over a variable set `S`.
* `Papers.arxiv_1710_05481.IsRSimple`: `r`-simple polynomials over a variable set `S`.

## Main results

* `Papers.arxiv_1710_05481.isMultilinear_iff_degreeOf_le_one`: characterization via `degreeOf`.
* `Papers.arxiv_1710_05481.degreeOf_mul_eq_add`: additivity of individual degrees over integral
  domains, yielding `Papers.arxiv_1710_05481.disjoint_vars_of_isMultilinear_mul`.
* `Papers.arxiv_1710_05481.imm2_eq_sum_paths`: Equation (1) (`eq:imm-def`), graph path
  expansion of `IMM_d`.
* `Papers.arxiv_1710_05481.imm2BlockProd_partition`: block self-reduction identity behind
  Equation (2) (`eqn:imm-selfreduction`).
-/

public section

namespace Papers.arxiv_1710_05481

open Function MvPolynomial

/-! ### Multilinear polynomials -/

section Multilinear

variable {σ K : Type*}

/-- Every variable polynomial `X i` has variables contained in `{i}` (without `[Nontrivial K]`). -/
theorem vars_X_subset_singleton [CommSemiring K] (i : σ) :
    (X i : MvPolynomial σ K).vars ⊆ {i} := by
  classical
  intro x hx
  rw [vars_def, Multiset.mem_toFinset] at hx
  exact Finset.mem_singleton.mpr (Multiset.mem_singleton.mp (Multiset.mem_of_le (degrees_X' i) hx))

/-- A multivariate polynomial is *multilinear* if every monomial in its support has degree at most
`1` in every variable. -/
def IsMultilinear [CommSemiring K] (f : MvPolynomial σ K) : Prop :=
  ∀ m ∈ f.support, ∀ x : σ, m x ≤ 1

/-- A polynomial is multilinear if and only if its individual degree in every variable is at most
`1`. -/
theorem isMultilinear_iff_degreeOf_le_one [CommSemiring K] (f : MvPolynomial σ K) :
    IsMultilinear f ↔ ∀ x : σ, f.degreeOf x ≤ 1 := by
  constructor
  · intro hf x
    rw [degreeOf_eq_sup, Finset.sup_le_iff]
    exact fun m hm => hf m hm x
  · intro h m hm x
    have hle : m x ≤ f.degreeOf x := by
      rw [degreeOf_eq_sup]
      exact Finset.le_sup (f := fun d : σ →₀ ℕ => d x) hm
    exact hle.trans (h x)

/-- The zero polynomial is multilinear. -/
@[simp] theorem isMultilinear_zero [CommSemiring K] :
    IsMultilinear (0 : MvPolynomial σ K) := by
  intro m hm
  simp at hm

/-- Every constant polynomial is multilinear. -/
@[simp] theorem isMultilinear_C [CommSemiring K] (a : K) :
    IsMultilinear (C a : MvPolynomial σ K) := by
  classical
  intro m hm x
  rw [MvPolynomial.support_C] at hm
  split_ifs at hm with ha
  · simp at hm
  · rw [Finset.mem_singleton.mp hm]; simp

/-- The constant polynomial `1` is multilinear. -/
@[simp] theorem isMultilinear_one [CommSemiring K] :
    IsMultilinear (1 : MvPolynomial σ K) := by
  simpa using isMultilinear_C (σ := σ) (1 : K)

/-- Every variable polynomial `X i` is multilinear. -/
@[simp] theorem isMultilinear_X [CommSemiring K] (i : σ) :
    IsMultilinear (X i : MvPolynomial σ K) := by
  classical
  intro m hm x
  rw [mem_support_iff, coeff_X] at hm
  have hm' : Finsupp.single i 1 = m := by
    by_contra hne
    exact hm (ite_eq_right hne)
  subst hm'
  rw [Finsupp.single_apply]
  split_ifs <;> omega

/-- Sum of two multilinear polynomials is multilinear. -/
theorem IsMultilinear.add [CommSemiring K] {f g : MvPolynomial σ K}
    (hf : IsMultilinear f) (hg : IsMultilinear g) : IsMultilinear (f + g) := by
  classical
  intro m hm x
  rcases Finset.mem_union.mp (support_add hm) with h | h
  · exact hf m h x
  · exact hg m h x

/-- Scalar multiple of a multilinear polynomial is multilinear. -/
theorem IsMultilinear.smul [CommSemiring K] (c : K) {f : MvPolynomial σ K}
    (hf : IsMultilinear f) : IsMultilinear (c • f) := by
  intro m hm x
  exact hf m (support_smul hm) x

/-- Product of a constant polynomial and a multilinear polynomial is multilinear. -/
theorem IsMultilinear.C_mul [CommSemiring K] (c : K) {f : MvPolynomial σ K}
    (hf : IsMultilinear f) : IsMultilinear (C c * f) := by
  rw [← smul_eq_C_mul]
  exact hf.smul c

/-- Negation of a multilinear polynomial is multilinear. -/
theorem IsMultilinear.neg [CommRing K] {f : MvPolynomial σ K}
    (hf : IsMultilinear f) : IsMultilinear (-f) := by
  rw [← neg_one_smul K f]
  exact hf.smul (-1)

/-- Finite sum of multilinear polynomials is multilinear. -/
theorem IsMultilinear.sum [CommSemiring K] {ι : Type*} (s : Finset ι)
    {f : ι → MvPolynomial σ K} (hf : ∀ i ∈ s, IsMultilinear (f i)) :
    IsMultilinear (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Any polynomial of total degree at most `1` is multilinear. -/
theorem isMultilinear_of_totalDegree_le_one [CommSemiring K] {f : MvPolynomial σ K}
    (hf : f.totalDegree ≤ 1) : IsMultilinear f := by
  intro m hm x
  have hle : m x ≤ m.sum (fun _ e => e) := by
    by_cases hmx : m x = 0
    · rw [hmx]; exact Nat.zero_le _
    · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hmx)
  exact hle.trans ((le_totalDegree hm).trans hf)

/-- A monomial in the support of `f` has all its active variables inside `f.vars`. -/
theorem mem_vars_of_mem_support_apply_ne_zero [CommSemiring K] {f : MvPolynomial σ K}
    {m : σ →₀ ℕ} (hm : m ∈ f.support) {x : σ} (hx : m x ≠ 0) : x ∈ f.vars :=
  (mem_vars_iff_mem_support x).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hx⟩

/-- Product of two multilinear polynomials on disjoint variable sets is multilinear. -/
theorem IsMultilinear.mul_of_disjoint_vars [CommSemiring K] {f g : MvPolynomial σ K}
    (hf : IsMultilinear f) (hg : IsMultilinear g) (hdisj : Disjoint f.vars g.vars) :
    IsMultilinear (f * g) := by
  classical
  intro m hm x
  have hm' := support_mul f g hm
  rw [Finset.mem_add] at hm'
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := hm'
  rw [Finsupp.add_apply]
  by_cases h1 : m₁ x = 0
  · rw [h1, zero_add]; exact hg m₂ hm₂ x
  · have hx1 : x ∈ f.vars := mem_vars_of_mem_support_apply_ne_zero hm₁ h1
    have h2 : m₂ x = 0 := by
      by_contra h2
      exact Finset.disjoint_left.mp hdisj hx1 (mem_vars_of_mem_support_apply_ne_zero hm₂ h2)
    rw [h2, add_zero]
    exact hf m₁ hm₁ x

/-- Finite product of multilinear polynomials with pairwise disjoint variable sets is
multilinear. -/
theorem IsMultilinear.prod_of_pairwise_disjoint_vars [CommSemiring K] {ι : Type*}
    (s : Finset ι) {f : ι → MvPolynomial σ K} (hf : ∀ i ∈ s, IsMultilinear (f i))
    (hdisj : (s : Set ι).Pairwise (Disjoint on fun i => (f i).vars)) :
    IsMultilinear (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine (hf a (Finset.mem_insert_self a s)).mul_of_disjoint_vars
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (hdisj.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))) ?_
    refine Disjoint.mono_right (vars_prod f) ?_
    rw [Finset.disjoint_biUnion_right]
    intro i hi
    exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
      (fun h => ha (h ▸ hi))

/-- Renaming variables along an injective map preserves multilinearity. -/
theorem IsMultilinear.rename [CommSemiring K] {τ : Type*} {e : σ → τ}
    (he : Function.Injective e) {f : MvPolynomial σ K} (hf : IsMultilinear f) :
    IsMultilinear (MvPolynomial.rename e f) := by
  classical
  intro m hm y
  have hm' : m ∈ Set.range (Finsupp.mapDomain e) := by
    by_contra hnot
    have hc : (MvPolynomial.rename e f).coeff m = 0 := by
      apply coeff_rename_eq_zero
      intro d hd
      exact absurd ⟨d, hd⟩ hnot
    exact (mem_support_iff.mp hm) hc
  obtain ⟨d, rfl⟩ := hm'
  have hd : d ∈ f.support := by
    rw [mem_support_iff] at hm ⊢
    rwa [coeff_rename_mapDomain e he] at hm
  by_cases hy : ∃ x, e x = y
  · obtain ⟨x, rfl⟩ := hy
    rw [Finsupp.mapDomain_apply_of_injective he]
    exact hf d hd x
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hy]
    exact Nat.zero_le 1

/-- Substituting variables by distinct new variables or constants preserves multilinearity. -/
theorem IsMultilinear.aeval_sum_elim [CommSemiring K] {τ : Type*}
    {ρ : σ → τ ⊕ K} (hinj : ∀ x₁ x₂ y, ρ x₁ = .inl y → ρ x₂ = .inl y → x₁ = x₂)
    {f : MvPolynomial σ K} (hf : IsMultilinear f) :
    IsMultilinear (aeval (fun x => Sum.elim X C (ρ x)) f) := by
  classical
  rw [f.as_sum, map_sum]
  refine IsMultilinear.sum f.support fun m hm => ?_
  rw [aeval_monomial, algebraMap_eq]
  refine IsMultilinear.C_mul _ ?_
  rw [Finsupp.prod]
  have hterm : ∀ x ∈ m.support, IsMultilinear (Sum.elim X C (ρ x) ^ m x) := by
    intro x hx
    have hle : m x ≤ 1 := hf m hm x
    have hpos : 0 < m x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
    have heq : m x = 1 := by omega
    rw [heq, pow_one]
    cases ρ x with
    | inl y => exact isMultilinear_X y
    | inr c => exact isMultilinear_C c
  refine IsMultilinear.prod_of_pairwise_disjoint_vars m.support hterm ?_
  intro x₁ hx₁ x₂ hx₂ hne
  have h1 : m x₁ = 1 := by
    have := hf m hm x₁
    have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx₁)
    omega
  have h2 : m x₂ = 1 := by
    have := hf m hm x₂
    have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx₂)
    omega
  dsimp only [Function.onFun]
  rw [h1, h2, pow_one, pow_one]
  cases hρ1 : ρ x₁ with
  | inr c => simp [vars_C]
  | inl y₁ =>
    cases hρ2 : ρ x₂ with
    | inr c => simp [vars_C]
    | inl y₂ =>
      simp only [Sum.elim_inl]
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      have hzy1 : z = y₁ := Finset.mem_singleton.mp (vars_X_subset_singleton _ hz1)
      have hzy2 : z = y₂ := Finset.mem_singleton.mp (vars_X_subset_singleton _ hz2)
      subst hzy1
      subst hzy2
      exact hne (hinj x₁ x₂ z hρ1 hρ2)

/-- For a polynomial `f` and variable `x`, separating `x` via `optionEquivLeft` identifies
`f.degreeOf x` with the univariate `natDegree` in the separated variable. -/
private theorem natDegree_optionEquivLeft_rename_eq_degreeOf [CommSemiring K]
    [DecidableEq σ] (x : σ) (f : MvPolynomial σ K) :
    (optionEquivLeft K { y : σ // y ≠ x }
      (MvPolynomial.rename (Equiv.optionSubtypeNe x).symm f)).natDegree = f.degreeOf x := by
  classical
  let e : σ ≃ Option { y : σ // y ≠ x } := (Equiv.optionSubtypeNe x).symm
  have hex : e x = none := Equiv.optionSubtypeNe_symm_self x
  set P := optionEquivLeft K { y : σ // y ≠ x } (MvPolynomial.rename e f)
  have hcoeff_ne : ∀ d : ℕ, P.coeff d ≠ 0 ↔ ∃ m ∈ f.support, m x = d := by
    intro d
    constructor
    · intro hd
      have hne_supp : (P.coeff d).support.Nonempty :=
        MvPolynomial.support_nonempty.mpr hd
      obtain ⟨s, hs⟩ := hne_supp
      rw [mem_support_iff, optionEquivLeft_coeff_coeff] at hs
      have hmap : Finsupp.mapDomain e.symm (s.optionElim d) ∈ f.support := by
        rw [mem_support_iff]
        have hEq := coeff_rename_mapDomain e e.injective f
          (Finsupp.mapDomain e.symm (s.optionElim d))
        rw [← Finsupp.mapDomain_comp, e.self_comp_symm, Finsupp.mapDomain_id] at hEq
        rwa [← hEq]
      refine ⟨Finsupp.mapDomain e.symm (s.optionElim d), hmap, ?_⟩
      have hx_apply :
          Finsupp.mapDomain e.symm (s.optionElim d) (e.symm none) = s.optionElim d none :=
        Finsupp.mapDomain_apply_of_injective e.symm.injective _ none
      have hes : e.symm none = x := by
        rw [← hex, Equiv.symm_apply_apply]
      rw [hes] at hx_apply
      simpa using hx_apply
    · rintro ⟨m, hm, rfl⟩
      let s : { y : σ // y ≠ x } →₀ ℕ := m.comapDomain Subtype.val Subtype.val_injective.injOn
      intro hzero
      have hcs : (P.coeff (m x)).coeff s = 0 := by rw [hzero]; simp
      rw [optionEquivLeft_coeff_coeff] at hcs
      have hmeq : s.optionElim (m x) = Finsupp.mapDomain e m := by
        ext u
        cases u with
        | none =>
          rw [Finsupp.optionElim_apply_none, ← hex,
            Finsupp.mapDomain_apply_of_injective e.injective]
        | some z =>
          rw [Finsupp.optionElim_apply_some]
          have hez : e z.1 = some z := Equiv.optionSubtypeNe_symm_of_ne z.2
          rw [← hez, Finsupp.mapDomain_apply_of_injective e.injective]
          simp [s]
      rw [hmeq, coeff_rename_mapDomain e e.injective] at hcs
      exact (mem_support_iff.mp hm) hcs
  rw [degreeOf_eq_sup]
  by_cases hP0 : P = 0
  · have hf0 : f = 0 := by
      have h1 : (optionEquivLeft K { y : σ // y ≠ x }) (MvPolynomial.rename e f) = 0 := hP0
      have h2 : MvPolynomial.rename e f = 0 := (optionEquivLeft K _).injective (by simpa using h1)
      exact (renameEquiv K e).injective (by simpa using h2)
    simp [hP0, hf0]
  · refine le_antisymm ?_ ?_
    · have hne_top : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
      obtain ⟨m, hm, hmx⟩ := (hcoeff_ne P.natDegree).mp hne_top
      exact hmx ▸ Finset.le_sup (f := fun m : σ →₀ ℕ => m x) hm
    · refine Finset.sup_le fun m hm => ?_
      exact Polynomial.le_natDegree_of_ne_zero ((hcoeff_ne (m x)).mpr ⟨m, hm, rfl⟩)

/-- Over an integral domain, the individual degree `degreeOf x` is additive on products of nonzero
polynomials. -/
theorem degreeOf_mul_eq_add [CommRing K] [IsDomain K] {f g : MvPolynomial σ K}
    (hf : f ≠ 0) (hg : g ≠ 0) (x : σ) :
    (f * g).degreeOf x = f.degreeOf x + g.degreeOf x := by
  classical
  let e : σ ≃ Option { y : σ // y ≠ x } := (Equiv.optionSubtypeNe x).symm
  let φ : MvPolynomial σ K ≃ₐ[K] Polynomial (MvPolynomial { y : σ // y ≠ x } K) :=
    (renameEquiv K e).trans (optionEquivLeft K { y : σ // y ≠ x })
  have hφ : ∀ p, (φ p).natDegree = p.degreeOf x := fun p =>
    natDegree_optionEquivLeft_rename_eq_degreeOf x p
  rw [← hφ (f * g), ← hφ f, ← hφ g, map_mul]
  exact Polynomial.natDegree_mul (fun h => hf (φ.injective (by simpa using h)))
    (fun h => hg (φ.injective (by simpa using h)))

/-- Over an integral domain, if `f * g` is multilinear and `f ≠ 0`, `g ≠ 0`, then `f` and `g`
have disjoint variable sets. -/
theorem disjoint_vars_of_isMultilinear_mul [CommRing K] [IsDomain K] {f g : MvPolynomial σ K}
    (hf : f ≠ 0) (hg : g ≠ 0) (hfg : IsMultilinear (f * g)) : Disjoint f.vars g.vars := by
  classical
  rw [Finset.disjoint_left]
  intro x hxf hxg
  have h1 : f.degreeOf x ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hxf
  have h2 : g.degreeOf x ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hxg
  have hle : (f * g).degreeOf x ≤ 1 := (isMultilinear_iff_degreeOf_le_one (f * g)).mp hfg x
  rw [degreeOf_mul_eq_add hf hg x] at hle
  omega

/-- Over an integral domain, the variable set of a product of nonzero polynomials is the union of
their variable sets. -/
theorem vars_mul_of_ne_zero [CommRing K] [IsDomain K] [DecidableEq σ] {f g : MvPolynomial σ K}
    (hf : f ≠ 0) (hg : g ≠ 0) : (f * g).vars = f.vars ∪ g.vars := by
  ext x
  rw [Finset.mem_union, mem_vars_iff_degreeOf_ne_zero, mem_vars_iff_degreeOf_ne_zero,
    mem_vars_iff_degreeOf_ne_zero, degreeOf_mul_eq_add hf hg x]
  omega

/-- Over an integral domain, if a finite product of nonzero polynomials is multilinear, then the
factors have pairwise disjoint variable sets, and the product's variables equal their union. -/
theorem pairwise_disjoint_vars_of_isMultilinear_prod [CommRing K] [IsDomain K] [DecidableEq σ]
    {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial σ K} (hne : ∀ i ∈ s, f i ≠ 0)
    (hprod : IsMultilinear (∏ i ∈ s, f i)) :
    (s : Set ι).Pairwise (Disjoint on fun i => (f i).vars) ∧
      (∏ i ∈ s, f i).vars = s.biUnion (fun i => (f i).vars) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hprod' : IsMultilinear (f a * ∏ i ∈ s, f i) := by
      rwa [Finset.prod_insert ha] at hprod
    have hfa : f a ≠ 0 := hne a (Finset.mem_insert_self a s)
    have hps : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
      hne i (Finset.mem_insert_of_mem hi)
    have hdisj_a : Disjoint (f a).vars (∏ i ∈ s, f i).vars :=
      disjoint_vars_of_isMultilinear_mul hfa hps hprod'
    have hml_s : IsMultilinear (∏ i ∈ s, f i) := by
      rw [isMultilinear_iff_degreeOf_le_one] at hprod' ⊢
      intro x
      have hle := hprod' x
      rw [degreeOf_mul_eq_add hfa hps x] at hle
      omega
    obtain ⟨hpair_s, hvars_s⟩ :=
      ih (fun i hi => hne i (Finset.mem_insert_of_mem hi)) hml_s
    rw [hvars_s, Finset.disjoint_biUnion_right] at hdisj_a
    refine ⟨?_, ?_⟩
    · intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl | hi' <;>
        rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact absurd rfl hij
      · exact hdisj_a j hj'
      · exact (hdisj_a i hi').symm
      · exact hpair_s hi' hj' hij
    · rw [Finset.prod_insert ha, vars_mul_of_ne_zero hfa hps, hvars_s, Finset.biUnion_insert]

end Multilinear

/-! ### Iterated Matrix Multiplication `IMM_d` (2 × 2 matrices) -/

section IMM

variable (K : Type*) [CommSemiring K]

/-- Canonical bijection between `Fin (4 * d)` and `Fin d × Fin 2 × Fin 2`, indexing the `4d`
entries of `d` generic `2 × 2` matrices. -/
def imm2VarEquiv (d : ℕ) : Fin (4 * d) ≃ Fin d × Fin 2 × Fin 2 :=
  ((finCongr (Nat.mul_comm 4 d)).trans finProdFinEquiv.symm).trans
    (Equiv.prodCongrRight fun _ => (finCongr (by decide : 4 = 2 * 2)).trans finProdFinEquiv.symm)

/-- The `i`-th generic `2 × 2` matrix `M^{(i)}` of `IMM_d`, reusing
`Cslib.Circuits.Arithmetic.immMatrix`. -/
noncomputable abbrev imm2Matrix (d : ℕ) (i : Fin d) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin d × Fin 2 × Fin 2) K) :=
  Cslib.Circuits.Arithmetic.immMatrix K 2 d i

/-- Entry `(u, v)` of the `i`-th generic `2 × 2` matrix `imm2Matrix K d i` is `X (i, u, v)`. -/
theorem imm2Matrix_apply (d : ℕ) (i : Fin d) (u v : Fin 2) :
    imm2Matrix K d i u v = X (i, u, v) := rfl

/-- The matrix product `M = M^{(1)} ⋯ M^{(d)}` of `d` generic `2 × 2` matrices. -/
noncomputable def imm2MatProd (d : ℕ) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin d × Fin 2 × Fin 2) K) :=
  (List.ofFn (imm2Matrix K d)).prod

/-- The `2 × 2` iterated matrix multiplication polynomial `IMM_d = M(0, 0) + M(0, 1)` of
Section 2.1 (`sec:basic`). -/
noncomputable def imm2 (d : ℕ) : MvPolynomial (Fin d × Fin 2 × Fin 2) K :=
  imm2MatProd K d 0 0 + imm2MatProd K d 0 1

/-- The polynomial `IMM_d` transferred to `Fin (4 * d)` via `imm2VarEquiv`. -/
noncomputable def imm2Fin (d : ℕ) : MvPolynomial (Fin (4 * d)) K :=
  MvPolynomial.rename (imm2VarEquiv d).symm (imm2 K d)

/-- `imm2Fin K d` equals the sum of the `(0, 0)` and `(0, 1)` entries of `imm2MatProd K d`
transferred to `Fin (4 * d)` variables. -/
theorem imm2Fin_eq_add (d : ℕ) :
    imm2Fin K d =
      MvPolynomial.rename (imm2VarEquiv d).symm (imm2MatProd K d 0 0) +
        MvPolynomial.rename (imm2VarEquiv d).symm (imm2MatProd K d 0 1) := by
  simp [imm2Fin, imm2]

/-- Unfolding `imm2MatProd` as a list product of the `d` generic `2 × 2` matrices. -/
theorem imm2MatProd_eq_listProd (d : ℕ) :
    imm2MatProd K d = (List.ofFn (imm2Matrix K d)).prod := by
  rw [imm2MatProd]

/-- Relation between `imm2` and `Cslib.Circuits.Arithmetic.imm K 2 d`: `imm2` adds the `(0, 1)`
entry to the `(0, 0)` entry `imm K 2 d`. -/
theorem imm2_eq_imm_add (d : ℕ) :
    imm2 K d = Cslib.Circuits.Arithmetic.imm K 2 d + imm2MatProd K d 0 1 := by
  rfl

/-- Path expansion of any entry `(a, b)` of `imm2MatProd K d`. -/
theorem imm2MatProd_apply (d : ℕ) (a b : Fin 2) :
    imm2MatProd K d a b = ∑ p : Fin (d + 1) → Fin 2,
      if p 0 = a ∧ p (Fin.last d) = b then
        ∏ i : Fin d, X (i, p i.castSucc, p i.succ)
      else 0 := by
  simpa [imm2MatProd, imm2Matrix, Cslib.Circuits.Arithmetic.immMatrix] using
    Matrix.list_prod_ofFn_apply (imm2Matrix K d) a b

/-- **Equation (1) (`eq:imm-def`)**: path expansion of `IMM_d` as the sum over all vertex sequences
`π : Fin d → Fin 2` (with starting vertex `0`) of the product of edge variables along the path. -/
theorem imm2_eq_sum_paths (d : ℕ) :
    imm2 K d = ∑ π : Fin d → Fin 2,
      ∏ i : Fin d, (X (i, Fin.cons (α := fun _ => Fin 2) 0 π i.castSucc, π i) :
        MvPolynomial (Fin d × Fin 2 × Fin 2) K) := by
  rw [imm2, imm2MatProd_apply, imm2MatProd_apply, ← Finset.sum_add_distrib]
  have hcombine :
      (∑ p : Fin (d + 1) → Fin 2,
        ((if p 0 = 0 ∧ p (Fin.last d) = 0 then
            ∏ i : Fin d, (X (i, p i.castSucc, p i.succ) : MvPolynomial _ K) else 0) +
         (if p 0 = 0 ∧ p (Fin.last d) = 1 then
            ∏ i : Fin d, (X (i, p i.castSucc, p i.succ) : MvPolynomial _ K) else 0))) =
      ∑ p : Fin (d + 1) → Fin 2,
        if p 0 = 0 then ∏ i : Fin d, (X (i, p i.castSucc, p i.succ) : MvPolynomial _ K) else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp0 : p 0 = 0
    · have hlast : p (Fin.last d) = 0 ∨ p (Fin.last d) = 1 := by
        generalize p (Fin.last d) = b
        fin_cases b <;> simp
      rcases hlast with hlast | hlast <;> simp [hp0, hlast]
    · simp [hp0]
  rw [hcombine, ← (Fin.consEquiv (n := d) fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : Fin 2)]
  · refine Finset.sum_congr rfl fun π _ => ?_
    simp only [Fin.consEquiv_apply, Fin.cons_zero, ↓reduceIte]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Fin.cons_succ]
  · intro c _ hc
    refine Finset.sum_eq_zero fun π _ => ?_
    simp [hc]
  · simp

/-- Each entry of `imm2MatProd K d` is a multilinear polynomial. -/
theorem isMultilinear_imm2MatProd (d : ℕ) (a b : Fin 2) :
    IsMultilinear (imm2MatProd K d a b) := by
  classical
  rw [imm2MatProd_apply]
  refine IsMultilinear.sum Finset.univ fun p _ => ?_
  split_ifs
  · refine IsMultilinear.prod_of_pairwise_disjoint_vars Finset.univ
      (fun i _ => isMultilinear_X _) ?_
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
    have h1 := Finset.mem_singleton.mp (vars_X_subset_singleton _ hv1)
    have h2 := Finset.mem_singleton.mp (vars_X_subset_singleton _ hv2)
    rw [h1] at h2
    exact hij (Prod.mk.inj h2).1
  · exact isMultilinear_zero

/-- `IMM_d` is a multilinear polynomial. -/
theorem isMultilinear_imm2 (d : ℕ) : IsMultilinear (imm2 K d) :=
  (isMultilinear_imm2MatProd K d 0 0).add (isMultilinear_imm2MatProd K d 0 1)

/-- `imm2Fin K d` is a multilinear polynomial. -/
theorem isMultilinear_imm2Fin (d : ℕ) : IsMultilinear (imm2Fin K d) :=
  (isMultilinear_imm2 K d).rename (imm2VarEquiv d).symm.injective

/-- `imm2 K d` is nonzero over any nontrivial commutative semiring. -/
theorem imm2_ne_zero [Nontrivial K] (d : ℕ) : imm2 K d ≠ 0 := by
  classical
  intro h
  have h0 := congrArg (MvPolynomial.eval
    (fun v : Fin d × Fin 2 × Fin 2 => if v.2 = (0, 0) then (1 : K) else 0)) h
  rw [map_zero, imm2_eq_sum_paths, map_sum] at h0
  have hsingle : (∑ π : Fin d → Fin 2,
      ∏ i : Fin d, (if (Fin.cons (α := fun _ => Fin 2) 0 π i.castSucc, π i) = (0, 0)
        then (1 : K) else 0)) = 1 := by
    rw [Finset.sum_eq_single (fun _ => (0 : Fin 2))]
    · refine Finset.prod_eq_one fun i _ => ?_
      have hcons :
          Fin.cons (α := fun _ => Fin 2) 0 (fun _ : Fin d => (0 : Fin 2)) i.castSucc = 0 := by
        cases h0i : i.castSucc using Fin.cases with
        | zero => simp
        | succ j => simp
      simp [hcons]
    · intro π _ hπ
      obtain ⟨i, hi⟩ : ∃ i, π i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hπ (funext hall)
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi]
    · simp
  simp only [map_prod, eval_X] at h0
  rw [hsingle] at h0
  exact one_ne_zero h0

/-- Block product of consecutive `2 × 2` matrices on index slice `[offset, offset + len)`. -/
noncomputable def imm2BlockProd {d : ℕ} (offset len : ℕ) (hlen : offset + len ≤ d) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin d × Fin 2 × Fin 2) K) :=
  (List.ofFn fun j : Fin len => imm2Matrix K d ⟨offset + j.val, by omega⟩).prod

/-- Proof-irrelevance congruence for `imm2BlockProd`. -/
theorem imm2BlockProd_congr {d o₁ o₂ l₁ l₂ : ℕ} (ho : o₁ = o₂) (hl : l₁ = l₂)
    (h₁ : o₁ + l₁ ≤ d) (h₂ : o₂ + l₂ ≤ d) :
    imm2BlockProd K o₁ l₁ h₁ = imm2BlockProd K o₂ l₂ h₂ := by
  subst ho; subst hl; rfl

/-- A block of length `0` evaluates to the identity matrix. -/
theorem imm2BlockProd_zero {d : ℕ} (offset : ℕ) (h : offset + 0 ≤ d) :
    imm2BlockProd K offset 0 h = 1 := by
  simp [imm2BlockProd]

/-- Splitting a block of length `a + b` into two adjacent blocks multiplies their matrix
products. -/
theorem imm2BlockProd_add {d : ℕ} (offset a b : ℕ) (hab : offset + (a + b) ≤ d) :
    imm2BlockProd K offset (a + b) hab =
      imm2BlockProd K offset a (by omega) * imm2BlockProd K (offset + a) b (by omega) := by
  simp only [imm2BlockProd, ← List.prod_append]
  congr 1
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
  split_ifs with hia
  · rfl
  · congr 1
    ext
    dsimp
    omega

/-- The full block `[0, d)` equals `imm2MatProd K d`. -/
theorem imm2BlockProd_full (d : ℕ) :
    imm2BlockProd K 0 d (by omega) = imm2MatProd K d := by
  simp only [imm2BlockProd, imm2MatProd]
  congr 1
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp

/-- Unfolding `imm2BlockProd` as a list product of `len` consecutive generic `2 × 2` matrices. -/
theorem imm2BlockProd_eq_listProd {d : ℕ} (offset len : ℕ) (hlen : offset + len ≤ d) :
    imm2BlockProd K offset len hlen =
      (List.ofFn fun j : Fin len => imm2Matrix K d ⟨offset + j.val, by omega⟩).prod := by
  rw [imm2BlockProd]

/-- A single-matrix block `[a, a + 1)` has `(u, v)` entry `X (⟨a, _⟩, u, v)`. -/
theorem imm2BlockProd_one_apply {d : ℕ} (a : ℕ) (ha : a + 1 ≤ d) (u v : Fin 2) :
    imm2BlockProd K a 1 ha u v = MvPolynomial.X (⟨a, by omega⟩, u, v) := by
  simp [imm2BlockProd, imm2Matrix, Cslib.Circuits.Arithmetic.immMatrix]

/-- **Block self-reduction (Equation 2, `eqn:imm-selfreduction`)**: partitioning
`[offset, offset + len)` into `r` contiguous blocks expresses the product as the product of block
matrices. -/
theorem imm2BlockProd_partition {d r : ℕ} (offset : ℕ) (lens : Fin r → ℕ)
    (hlen : offset + ∑ k : Fin r, lens k ≤ d) :
    imm2BlockProd K offset (∑ k : Fin r, lens k) hlen =
      (List.ofFn fun k : Fin r =>
        imm2BlockProd K (offset + ∑ j : Fin r with j < k, lens j) (lens k) (by
          have hsub : (∑ j : Fin r with j < k, lens j) + lens k ≤ ∑ j : Fin r, lens j := by
            have hmem : k ∉ Finset.univ.filter (fun j : Fin r => j < k) := by simp
            rw [add_comm, ← Finset.sum_insert hmem]
            exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          omega)).prod := by
  induction r generalizing offset with
  | zero =>
    have hoff : offset + 0 ≤ d := by simpa using hlen
    calc imm2BlockProd K offset (∑ k : Fin 0, lens k) hlen
        = imm2BlockProd K offset 0 hoff := imm2BlockProd_congr K rfl (by simp) _ _
      _ = 1 := imm2BlockProd_zero K offset hoff
      _ = _ := by simp
  | succ r ih =>
    have hsplit : ∑ k : Fin (r + 1), lens k = lens 0 + ∑ k : Fin r, lens k.succ :=
      Fin.sum_univ_succ lens
    calc imm2BlockProd K offset (∑ k : Fin (r + 1), lens k) hlen
        = imm2BlockProd K offset (lens 0 + ∑ k : Fin r, lens k.succ) (by omega) :=
          imm2BlockProd_congr K rfl hsplit _ _
      _ = imm2BlockProd K offset (lens 0) (by omega) *
            imm2BlockProd K (offset + lens 0) (∑ k : Fin r, lens k.succ) (by omega) :=
          imm2BlockProd_add K offset (lens 0) _ _
      _ = _ := by
        rw [List.ofFn_succ, List.prod_cons, ih (offset + lens 0) (fun k => lens k.succ) (by omega)]
        congr 1
        · apply imm2BlockProd_congr K _ rfl
          simp
        · congr 1
          refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
          simp only [List.getElem_ofFn]
          apply imm2BlockProd_congr K _ rfl
          have hi : i < r := by simpa using hi1
          have hflt : (Finset.univ.filter fun j : Fin (r + 1) => j < (⟨i, hi⟩ : Fin r).succ) =
              insert 0 ((Finset.univ.filter fun j : Fin r => j < ⟨i, hi⟩).map
                ⟨Fin.succ, Fin.succ_injective r⟩) := by
            ext j
            cases j using Fin.cases with
            | zero => simp [Fin.lt_def]
            | succ k => simp [Fin.lt_def]
          rw [hflt, Finset.sum_insert (by simp), Finset.sum_map]
          dsimp [Function.Embedding.coeFn_mk]
          omega

end IMM

/-! ### `t`-product and `r`-simple polynomials (Section 4, Step 1) -/

section ProductAndSimple

variable {σ K : Type*} [CommSemiring K] [DecidableEq σ]

/-- A polynomial `f ∈ K[X]` is a *`t`-product polynomial* over variable set `S` if `S` can be
partitioned into `t` non-empty pairwise disjoint subsets `X_1, …, X_t` such that `f = f_1 ⋯ f_t`
where each `f_i` is multilinear and supported on `X_i`. -/
@[expose] def IsTProduct (t : ℕ) (S : Finset σ) (f : MvPolynomial σ K) : Prop :=
  ∃ (X : Fin t → Finset σ) (fs : Fin t → MvPolynomial σ K),
    Pairwise (Disjoint on X) ∧
    Finset.univ.biUnion X = S ∧
    (∀ i, (X i).Nonempty) ∧
    (∀ i, IsMultilinear (fs i)) ∧
    (∀ i, (fs i).vars ⊆ X i) ∧
    f = ∏ i, fs i

/-- A polynomial `f ∈ K[X]` is *`r`-simple* over variable set `S` if `f = (∏_{i < r'} L_i) * G`
with `r' ≤ r`, pairwise disjoint sets `X_1, …, X_{r'}` and `Xg` whose union is `S`,
`400 * r ≤ |⋃_{i < r'} X_i|`, each `L_i` of degree at most `1` supported on `X_i`, and `G`
multilinear supported on `Xg`. -/
@[expose] def IsRSimple (r : ℕ) (S : Finset σ) (f : MvPolynomial σ K) : Prop :=
  ∃ (r' : ℕ) (X : Fin r' → Finset σ) (Xg : Finset σ)
    (L : Fin r' → MvPolynomial σ K) (G : MvPolynomial σ K),
    r' ≤ r ∧
    Pairwise (Disjoint on X) ∧
    (∀ i, Disjoint (X i) Xg) ∧
    Finset.univ.biUnion X ∪ Xg = S ∧
    400 * r ≤ (Finset.univ.biUnion X).card ∧
    (∀ i, (L i).totalDegree ≤ 1) ∧
    (∀ i, (L i).vars ⊆ X i) ∧
    IsMultilinear G ∧
    G.vars ⊆ Xg ∧
    f = (∏ i, L i) * G

/-- Every `t`-product polynomial is multilinear. -/
theorem IsTProduct.isMultilinear {t : ℕ} {S : Finset σ} {f : MvPolynomial σ K}
    (hf : IsTProduct t S f) : IsMultilinear f := by
  obtain ⟨X, fs, hdisj, -, -, hml, hvars, rfl⟩ := hf
  refine IsMultilinear.prod_of_pairwise_disjoint_vars Finset.univ (fun i _ => hml i) ?_
  intro i _ j _ hij
  exact Disjoint.mono (hvars i) (hvars j) (hdisj hij)

/-- Every `t`-product polynomial over `S` has its variables contained in `S`. -/
theorem IsTProduct.vars_subset {t : ℕ} {S : Finset σ} {f : MvPolynomial σ K}
    (hf : IsTProduct t S f) : f.vars ⊆ S := by
  obtain ⟨X, fs, -, hU, -, -, hvars, rfl⟩ := hf
  refine (vars_prod fs).trans ?_
  rw [← hU]
  exact Finset.biUnion_mono (fun i _ => hvars i)

/-- Merging the trailing parts turns any `t`-product polynomial into a `t'`-product polynomial for
every `1 ≤ t' ≤ t`. -/
theorem IsTProduct.mono {t t' : ℕ} {S : Finset σ} {f : MvPolynomial σ K}
    (ht' : 1 ≤ t') (hle : t' ≤ t) (hf : IsTProduct t S f) : IsTProduct t' S f := by
  obtain ⟨X, fs, hdisj, hU, hne, hml, hvars, rfl⟩ := hf
  let lastIdx : Fin t' := ⟨t' - 1, by omega⟩
  let tail : Finset (Fin t) := Finset.univ.filter fun i => t' - 1 ≤ i.val
  let X' : Fin t' → Finset σ := fun j =>
    if hj : j.val < t' - 1 then X ⟨j.val, by omega⟩ else tail.biUnion X
  let fs' : Fin t' → MvPolynomial σ K := fun j =>
    if hj : j.val < t' - 1 then fs ⟨j.val, by omega⟩ else ∏ i ∈ tail, fs i
  refine ⟨X', fs', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j₁ j₂ hne'
    dsimp only [Function.onFun, X']
    split_ifs with h1 h2 h2
    · exact hdisj (fun heq => hne' (Fin.ext (by simpa using congrArg Fin.val heq)))
    · rw [Finset.disjoint_biUnion_right]
      intro i hi
      have hi' : t' - 1 ≤ i.val := (Finset.mem_filter.mp hi).2
      exact hdisj (fun heq => by have hval : j₁.val = i.val := congrArg Fin.val heq; omega)
    · rw [Finset.disjoint_biUnion_left]
      intro i hi
      have hi' : t' - 1 ≤ i.val := (Finset.mem_filter.mp hi).2
      exact hdisj (fun heq => by have hval : i.val = j₂.val := congrArg Fin.val heq; omega)
    · exact absurd (Fin.ext (by omega)) hne'
  · rw [← hU]
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, X']
    constructor
    · rintro ⟨j, hj⟩
      split_ifs at hj with hlt
      · exact ⟨⟨j.val, by omega⟩, hj⟩
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hj
        exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      by_cases hlt : i.val < t' - 1
      · refine ⟨⟨i.val, by omega⟩, ?_⟩
        simp [hlt, hi]
      · refine ⟨lastIdx, ?_⟩
        have hnot : ¬ lastIdx.val < t' - 1 := by simp [lastIdx]
        rw [dite_eq_right hnot]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hi⟩
  · intro j
    dsimp only [X']
    split_ifs with hlt
    · exact hne _
    · obtain ⟨v, hv⟩ := hne ⟨t' - 1, by omega⟩
      exact ⟨v, Finset.mem_biUnion.mpr
        ⟨⟨t' - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, hv⟩⟩
  · intro j
    dsimp only [fs']
    split_ifs with hlt
    · exact hml _
    · refine IsMultilinear.prod_of_pairwise_disjoint_vars tail (fun i _ => hml i) ?_
      intro i₁ _ i₂ _ hij
      exact Disjoint.mono (hvars i₁) (hvars i₂) (hdisj hij)
  · intro j
    dsimp only [X', fs']
    split_ifs with hlt
    · exact hvars _
    · exact (vars_prod fs).trans (Finset.biUnion_mono fun i _ => hvars i)
  · have hsplit : (Finset.univ : Finset (Fin t)) =
        (Finset.univ.filter fun i : Fin t => i.val < t' - 1) ∪ tail := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, tail]
      exact ⟨fun _ => lt_or_ge i.val (t' - 1), fun _ => trivial⟩
    have hdisj_t : Disjoint (Finset.univ.filter fun i : Fin t => i.val < t' - 1) tail := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, tail] at h1 h2
      omega
    have hsplit' : (Finset.univ : Finset (Fin t')) =
        insert lastIdx (Finset.univ.filter fun j : Fin t' => j.val < t' - 1) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, lastIdx,
        Fin.ext_iff]
      have hj := j.isLt
      exact ⟨fun _ => by omega, fun _ => trivial⟩
    have hnotmem : lastIdx ∉ Finset.univ.filter (fun j : Fin t' => j.val < t' - 1) := by
      simp [lastIdx]
    rw [hsplit, Finset.prod_union hdisj_t, hsplit', Finset.prod_insert hnotmem, mul_comm]
    congr 1
    · have hnot : ¬ lastIdx.val < t' - 1 := by simp [lastIdx]
      simp [fs', hnot]
    · refine Finset.prod_bij (fun (i : Fin t) hi =>
          (⟨i.val, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin t')) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro i₁ _ i₂ _ heq
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro j hj
        have hlt := (Finset.mem_filter.mp hj).2
        refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Fin.ext rfl⟩
      · intro i hi
        have hlt := (Finset.mem_filter.mp hi).2
        simp [fs', hlt]

/-- Any multilinear polynomial supported on a nonempty set `S` is a `1`-product polynomial over
`S`. -/
theorem isTProduct_one {S : Finset σ} (hS : S.Nonempty) {f : MvPolynomial σ K}
    (hf : IsMultilinear f) (hvars : f.vars ⊆ S) : IsTProduct 1 S f :=
  ⟨fun _ => S, fun _ => f, fun i j hij => absurd (Subsingleton.elim i j) hij,
    by simp, fun _ => hS, fun _ => hf, fun _ => hvars, by simp⟩

/-- The zero polynomial is a `t`-product polynomial over any variable set `S` with `1 ≤ t ≤ #S`. -/
theorem isTProduct_zero {t : ℕ} {S : Finset σ} (ht : 1 ≤ t) (hle : t ≤ S.card) :
    IsTProduct t S (0 : MvPolynomial σ K) := by
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hfull : IsTProduct S.card S (0 : MvPolynomial σ K) := by
    refine ⟨fun i => {(e i).1}, fun i => if i.val = 0 then 0 else 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      rw [Function.onFun, Finset.disjoint_singleton]
      intro h
      exact hij (e.injective (Subtype.ext h))
    · ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hv => ⟨e.symm ⟨v, hv⟩, by simp⟩⟩
    · intro i; exact Finset.singleton_nonempty _
    · intro i; dsimp only; split_ifs <;> simp
    · intro i; dsimp only; split_ifs <;> simp
    · have h0 : (⟨0, by omega⟩ : Fin S.card) ∈ Finset.univ := Finset.mem_univ _
      rw [Finset.prod_eq_zero h0 (by simp)]
  exact hfull.mono ht hle

/-- Multiplying a `t₁`-product polynomial on `S₁` and a `t₂`-product polynomial on a disjoint set
`S₂` yields a `(t₁ + t₂)`-product polynomial on `S₁ ∪ S₂`. -/
theorem IsTProduct.mul_disjoint {t₁ t₂ : ℕ} {S₁ S₂ : Finset σ} {f₁ f₂ : MvPolynomial σ K}
    (hdisj : Disjoint S₁ S₂) (h1 : IsTProduct t₁ S₁ f₁) (h2 : IsTProduct t₂ S₂ f₂) :
    IsTProduct (t₁ + t₂) (S₁ ∪ S₂) (f₁ * f₂) := by
  obtain ⟨X₁, fs₁, hd₁, hU₁, hne₁, hml₁, hv₁, rfl⟩ := h1
  obtain ⟨X₂, fs₂, hd₂, hU₂, hne₂, hml₂, hv₂, rfl⟩ := h2
  let X : Fin (t₁ + t₂) → Finset σ := Fin.addCases X₁ X₂
  let fs : Fin (t₁ + t₂) → MvPolynomial σ K := Fin.addCases fs₁ fs₂
  have hsub₁ : ∀ i, X₁ i ⊆ S₁ := fun i => hU₁ ▸ Finset.subset_biUnion_of_mem X₁ (Finset.mem_univ i)
  have hsub₂ : ∀ j, X₂ j ⊆ S₂ := fun j => hU₂ ▸ Finset.subset_biUnion_of_mem X₂ (Finset.mem_univ j)
  refine ⟨X, fs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    refine Fin.addCases (fun i₁ => Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) b)
      (fun j₁ => Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) b) a hab
    · intro hne'; simp only [Function.onFun, X, Fin.addCases_left]
      exact hd₁ (fun h => hne' (by subst h; rfl))
    · intro _; simp only [Function.onFun, X, Fin.addCases_left, Fin.addCases_right]
      exact Disjoint.mono (hsub₁ i₁) (hsub₂ j₂) hdisj
    · intro _; simp only [Function.onFun, X, Fin.addCases_left, Fin.addCases_right]
      exact (Disjoint.mono (hsub₁ i₂) (hsub₂ j₁) hdisj).symm
    · intro hne'; simp only [Function.onFun, X, Fin.addCases_right]
      exact hd₂ (fun h => hne' (by subst h; rfl))
  · rw [← hU₁, ← hU₂]
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨k, hk⟩
      refine Fin.addCases (fun i hi => Or.inl ⟨i, by simpa [X] using hi⟩)
        (fun j hj => Or.inr ⟨j, by simpa [X] using hj⟩) k hk
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · exact ⟨Fin.castAdd t₂ i, by simpa [X] using hi⟩
      · exact ⟨Fin.natAdd t₁ j, by simpa [X] using hj⟩
  · intro k
    exact Fin.addCases (fun i => by simpa [X] using hne₁ i)
      (fun j => by simpa [X] using hne₂ j) k
  · intro k
    exact Fin.addCases (fun i => by simpa [fs] using hml₁ i)
      (fun j => by simpa [fs] using hml₂ j) k
  · intro k
    exact Fin.addCases (fun i => by simpa [X, fs] using hv₁ i)
      (fun j => by simpa [X, fs] using hv₂ j) k
  · rw [Fin.prod_univ_add]
    congr 1 <;> refine Finset.prod_congr rfl fun i _ => by simp [fs]

/-- Scaling a `t`-product polynomial preserves `IsTProduct` (for `t ≥ 1`). -/
theorem IsTProduct.C_mul {t : ℕ} {S : Finset σ} {f : MvPolynomial σ K}
    (ht : 1 ≤ t) (c : K) (hf : IsTProduct t S f) : IsTProduct t S (C c * f) := by
  obtain ⟨X, fs, hd, hU, hne, hml, hv, rfl⟩ := hf
  let i₀ : Fin t := ⟨0, by omega⟩
  refine ⟨X, fun i => if i = i₀ then C c * fs i else fs i, hd, hU, hne, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs
    · exact (hml i).C_mul c
    · exact hml i
  · intro i
    dsimp only
    split_ifs
    · exact (vars_mul _ _).trans (by simpa [vars_C] using hv i)
    · exact hv i
  · rw [← Finset.mul_prod_erase Finset.univ (fun i => if i = i₀ then C c * fs i else fs i)
        (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ fs (Finset.mem_univ i₀), ← mul_assoc]
    simp only [↓reduceIte]
    congr 1
    exact Finset.prod_congr rfl fun i hi => (ite_eq_right (Finset.ne_of_mem_erase hi)).symm

/-- Scaling an `r`-simple polynomial preserves `IsRSimple`. -/
theorem IsRSimple.C_mul {r : ℕ} {S : Finset σ} {f : MvPolynomial σ K}
    (c : K) (hf : IsRSimple r S f) : IsRSimple r S (C c * f) := by
  obtain ⟨r', X, Xg, L, G, hr', hd, hdg, hU, hcard, hdeg, hvL, hmlG, hvG, rfl⟩ := hf
  refine ⟨r', X, Xg, L, C c * G, hr', hd, hdg, hU, hcard, hdeg, hvL, hmlG.C_mul c, ?_, ?_⟩
  · exact (vars_mul _ _).trans (by simpa [vars_C] using hvG)
  · ring

end ProductAndSimple

end Papers.arxiv_1710_05481
