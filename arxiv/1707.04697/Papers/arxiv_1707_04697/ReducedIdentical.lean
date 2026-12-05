module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Nikmehr, S. M. Hosseini, "More on the
   Annihilator-Ideal Graph of a Commutative Ring", arXiv:1707.04697v1,
   https://arxiv.org/abs/1707.04697. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_1707_04697.Defs

import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Polynomial.Basic
import Papers.arxiv_1707_04697.GirthFour

/-!
# Reduced Rings, Minimal Primes, and Identical Graphs

This module formalizes the reduced-ring results of Nikmehr and Hosseini,
*More on the Annihilator-Ideal Graph of a Commutative Ring* (`arXiv:1707.04697v1`), in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_1707_04697.inf_annihilator_ne_bot_of_annihilatorIdealGraph_adj` and
  `Papers.arxiv_1707_04697.annihilatorIdealGraph_adj_iff_inf_annihilator_ne_bot`:
  characterization of adjacency in $A_I(R)$ via $I \cap \mathrm{Ann}_R(J) \neq (0)$ and
  $J \cap \mathrm{Ann}_R(I) \neq (0)$ for reduced rings.
- `Papers.arxiv_1707_04697.example3RelIdeal`, `Papers.arxiv_1707_04697.Example3Ring`,
  `Papers.arxiv_1707_04697.example3X`, `Papers.arxiv_1707_04697.example3Y`,
  `Papers.arxiv_1707_04697.example3W`, and `Papers.arxiv_1707_04697.example3_witness`:
  non-reduced counterexample on $(\mathbb{Z}/2\mathbb{Z})[X, Y, W] / (X^2, Y^2, XY, XW)$.
- `Papers.arxiv_1707_04697.annihilatorIdealGraph_adj_iff_not_le_of_isReduced`:
  incomparability of annihilators for adjacent vertices in a reduced ring.
- `Papers.arxiv_1707_04697.annihilatingIdealGraph_eq_top_iff_exists_ringEquiv_prod_fields` and
  `Papers.arxiv_1707_04697.annihilatingIdealGraph_ediam_eq_three_of_minimalPrimes`:
  completeness of $\mathbb{AG}(R)$ for products of two fields and diameter three for reduced rings
  with at least three minimal primes.
- `Papers.arxiv_1707_04697.annihilatorIdealGraph_eq_top_tfae_of_isReduced`:
  equivalence of completeness of $A_I(R)$, completeness of $\mathbb{AG}(R)$, and $R \cong F_1
  \times F_2$ for reduced rings.
- `Papers.arxiv_1707_04697.annihilatorIdealGraph_ne_and_egirth_eq_three_of_minimalPrimes`:
  distinctness of $A_I(R)$ and $\mathbb{AG}(R)$ and girth three when $|\mathrm{Min}(R)| \geq 3$.
- `Papers.arxiv_1707_04697`
  `.annihilatorIdealGraph_eq_annihilatingIdealGraph_iff_card_minimalPrimes_eq_two`:
  characterization of $A_I(R) = \mathbb{AG}(R)$ for reduced rings via $|\mathrm{Min}(R)| = 2$.

## Source correspondence

- Section 3, first part (`arXiv:1707.04697v1`): reduced-ring adjacency, minimal primes, and
  characterizations of $A_I(R) = \mathbb{AG}(R)$ and completeness (Lemma 10 through Theorem 16).
-/

@[expose] public section

universe u

namespace Papers.arxiv_1707_04697

section PrivateHelpers

private lemma inf_annihilator_eq_bot_of_isReduced {R : Type*} [CommRing R] [IsReduced R]
    (I : Ideal R) : I ⊓ I.annihilator = ⊥ := by
  rw [eq_bot_iff]
  intro x ⟨hxI, hxann⟩
  rw [SetLike.mem_coe, Submodule.mem_annihilator] at hxann
  have hsq : x ^ 2 = 0 := by
    rw [sq, ← smul_eq_mul]
    exact hxann x hxI
  rw [Ideal.mem_bot]
  exact IsReduced.eq_zero x ⟨2, hsq⟩

private lemma annihilator_le_or_le_of_union_eq {R : Type*} [CommRing R] (I J : Ideal R)
    (heq : ((I * J).annihilator : Set R) = (I.annihilator : Set R) ∪ (J.annihilator : Set R)) :
    I.annihilator ≤ J.annihilator ∨ J.annihilator ≤ I.annihilator := by
  by_contra! hnot
  obtain ⟨hIJ, hJI⟩ := hnot
  obtain ⟨x, hxI, hxJ⟩ := IsConcreteLE.not_le_iff_exists.mp hIJ
  obtain ⟨y, hyJ, hyI⟩ := IsConcreteLE.not_le_iff_exists.mp hJI
  have hxIJ : x ∈ (I * J).annihilator := Submodule.annihilator_mono Ideal.mul_le_left hxI
  have hyIJ : y ∈ (I * J).annihilator := Submodule.annihilator_mono Ideal.mul_le_right hyJ
  have hxy : x + y ∈ ((I * J).annihilator : Set R) := (I * J).annihilator.add_mem hxIJ hyIJ
  rw [heq, Set.mem_union, SetLike.mem_coe, SetLike.mem_coe] at hxy
  rcases hxy with hxyI | hxyJ
  · have hyI' : y ∈ I.annihilator := by
      have : (x + y) - x ∈ I.annihilator := I.annihilator.sub_mem hxyI hxI
      simpa using this
    exact hyI hyI'
  · have hxJ' : x ∈ J.annihilator := by
      have : (x + y) - y ∈ J.annihilator := J.annihilator.sub_mem hxyJ hyJ
      simpa using this
    exact hxJ hxJ'

private lemma ringEquiv_eq_top_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G = ⊤ ↔ H = ⊤ := by
  constructor <;> intro h
  · subst h
    ext u v
    rw [← e.symm.map_rel_iff]
    simp [e.symm.injective.ne_iff]
  · subst h
    ext u v
    rw [← e.map_rel_iff]
    simp [e.injective.ne_iff]

private lemma isCompleteBipartiteTwoGe_of_iso {V : Type u} {W : Type u}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (h : IsCompleteBipartiteTwoGe H) : IsCompleteBipartiteTwoGe G := by
  obtain ⟨A, B, hA, hB, ⟨e'⟩⟩ := h
  exact ⟨A, B, hA, hB, ⟨e.trans e'⟩⟩

private lemma egirth_eq_three_of_triangle {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) : G.egirth = 3 := by
  let w : G.Walk x x := .cons hxy (.cons hyz (.cons hzx .nil))
  have h1 : x ≠ y := hxy.ne
  have h2 : y ≠ z := hyz.ne
  have h3 : z ≠ x := hzx.ne
  have e_ne : ∀ (a b c d : V), a ≠ c → a ≠ d → s(a, b) ≠ s(c, d) :=
    fun a b c d hac had hmem ↦ (Sym2.mem_iff.mp (hmem ▸ Sym2.mem_mk_left a b)).elim hac had
  have hw : w.IsCycle :=
    { edges_nodup := by
        dsimp [w]
        rw [List.nodup_cons, List.nodup_cons]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_singleton,
          and_true]
        refine ⟨⟨e_ne x y y z h1 h3.symm, fun h ↦ ?_⟩, e_ne y z z x h2 h1.symm⟩
        exact e_ne y x z x h2 h1.symm (Sym2.eq_swap.trans h)
      ne_nil := by simp [w]
      support_nodup := by simp [w, h2, h1.symm, h3] }
  exact le_antisymm (hw.egirth_le_length.trans_eq (by simp [w])) SimpleGraph.three_le_egirth

end PrivateHelpers

section ReducedAdjacency

/-- If `I` and `J` are adjacent in `A_I(R)`, then `I ⊓ J.annihilator ≠ ⊥` and
`J ⊓ I.annihilator ≠ ⊥`. -/
theorem inf_annihilator_ne_bot_of_annihilatorIdealGraph_adj
    {R : Type u} [CommRing R] {I J : AnnihilatingIdealVertex R}
    (hadj : (annihilatorIdealGraph R).Adj I J) :
    I.1 ⊓ J.1.annihilator ≠ ⊥ ∧ J.1 ⊓ I.1.annihilator ≠ ⊥ := by
  rw [annihilatorIdealGraph_adj] at hadj
  obtain ⟨_, hne⟩ := hadj
  have hsub : ((I.1.annihilator : Set R) ∪ (J.1.annihilator : Set R)) ⊆
      ((I.1 * J.1).annihilator : Set R) := by
    intro k hk
    rcases hk with hk | hk
    · exact Submodule.annihilator_mono Ideal.mul_le_left hk
    · exact Submodule.annihilator_mono Ideal.mul_le_right hk
  have hssub : ((I.1.annihilator : Set R) ∪ (J.1.annihilator : Set R)) ⊂
      ((I.1 * J.1).annihilator : Set R) :=
    ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩
  obtain ⟨k, hkIJ, hkU⟩ := Set.exists_of_ssubset hssub
  rw [Set.mem_union, not_or, SetLike.mem_coe, SetLike.mem_coe] at hkU
  obtain ⟨hkI, hkJ⟩ := hkU
  rw [Submodule.mem_annihilator] at hkI hkJ
  rw [SetLike.mem_coe, Submodule.mem_annihilator] at hkIJ
  push Not at hkI hkJ
  obtain ⟨a, haI, hka⟩ := hkI
  obtain ⟨b, hbJ, hkb⟩ := hkJ
  rw [smul_eq_mul] at hka hkb
  constructor
  · rw [Submodule.ne_bot_iff]
    refine ⟨k * a, ⟨I.1.mul_mem_left k haI, ?_⟩, hka⟩
    rw [SetLike.mem_coe, Submodule.mem_annihilator]
    intro y hy
    rw [smul_eq_mul, mul_assoc]
    have hay : a * y ∈ I.1 * J.1 := Ideal.mul_mem_mul haI hy
    simpa [smul_eq_mul] using hkIJ (a * y) hay
  · rw [Submodule.ne_bot_iff]
    refine ⟨k * b, ⟨J.1.mul_mem_left k hbJ, ?_⟩, hkb⟩
    rw [SetLike.mem_coe, Submodule.mem_annihilator]
    intro x hx
    rw [smul_eq_mul, mul_assoc]
    have hxb : b * x ∈ I.1 * J.1 := mul_comm x b ▸ Ideal.mul_mem_mul hx hbJ
    simpa [smul_eq_mul] using hkIJ (b * x) hxb

/-- In a reduced ring `R`, vertices `I, J ∈ 𝔸(R)*` are adjacent in `A_I(R)` if and only if
`I ⊓ J.annihilator ≠ ⊥` and `J ⊓ I.annihilator ≠ ⊥`. -/
theorem annihilatorIdealGraph_adj_iff_inf_annihilator_ne_bot
    {R : Type u} [CommRing R] [IsReduced R] {I J : AnnihilatingIdealVertex R} :
    (annihilatorIdealGraph R).Adj I J ↔
      I.1 ⊓ J.1.annihilator ≠ ⊥ ∧ J.1 ⊓ I.1.annihilator ≠ ⊥ := by
  refine ⟨inf_annihilator_ne_bot_of_annihilatorIdealGraph_adj, fun ⟨hIJ, hJI⟩ ↦ ?_⟩
  have hne : I ≠ J := fun h ↦ hIJ (h ▸ inf_annihilator_eq_bot_of_isReduced I.1)
  rw [annihilatorIdealGraph_adj]
  refine ⟨hne, fun heq ↦ ?_⟩
  rcases annihilator_le_or_le_of_union_eq I.1 J.1 heq with hle | hle
  · apply hJI
    rw [eq_bot_iff]
    exact (inf_le_inf_left J.1 hle).trans (inf_annihilator_eq_bot_of_isReduced J.1).le
  · apply hIJ
    rw [eq_bot_iff]
    exact (inf_le_inf_left I.1 hle).trans (inf_annihilator_eq_bot_of_isReduced I.1).le

/-- In a reduced ring `R`, vertices `I, J ∈ 𝔸(R)*` are adjacent in `A_I(R)` if and only if
their annihilators are incomparable: `¬ (I.1.annihilator ≤ J.1.annihilator)` and
`¬ (J.1.annihilator ≤ I.1.annihilator)`. -/
theorem annihilatorIdealGraph_adj_iff_not_le_of_isReduced
    {R : Type u} [CommRing R] [IsReduced R] {I J : AnnihilatingIdealVertex R} :
    (annihilatorIdealGraph R).Adj I J ↔
      ¬ (I.1.annihilator ≤ J.1.annihilator) ∧ ¬ (J.1.annihilator ≤ I.1.annihilator) := by
  constructor
  · intro hadj
    obtain ⟨hIJ, hJI⟩ := inf_annihilator_ne_bot_of_annihilatorIdealGraph_adj hadj
    refine ⟨fun hle ↦ hJI ?_, fun hle ↦ hIJ ?_⟩
    · rw [eq_bot_iff]
      exact (inf_le_inf_left J.1 hle).trans (inf_annihilator_eq_bot_of_isReduced J.1).le
    · rw [eq_bot_iff]
      exact (inf_le_inf_left I.1 hle).trans (inf_annihilator_eq_bot_of_isReduced I.1).le
  · rintro ⟨hIJ, hJI⟩
    rw [annihilatorIdealGraph_adj]
    refine ⟨fun heq ↦ hIJ (by rw [heq]), fun heq ↦ ?_⟩
    rcases annihilator_le_or_le_of_union_eq I.1 J.1 heq with hle | hle
    · exact hIJ hle
    · exact hJI hle

/-- Defining ideal `(X^2, Y^2, X * Y, X * W)` of `Example3Ring`. -/
noncomputable def example3RelIdeal : Ideal (MvPolynomial (Fin 3) (ZMod 2)) :=
  Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2,
    MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 2}

/-- The non-reduced quotient ring `(ZMod 2)[X, Y, W] / (X^2, Y^2, X * Y, X * W)`. -/
abbrev Example3Ring : Type :=
  MvPolynomial (Fin 3) (ZMod 2) ⧸ example3RelIdeal

/-- Image `x = X + I` of `X_0` in `Example3Ring`. -/
noncomputable def example3X : Example3Ring :=
  Ideal.Quotient.mk example3RelIdeal (MvPolynomial.X 0)

/-- Image `y = Y + I` of `X_1` in `Example3Ring`. -/
noncomputable def example3Y : Example3Ring :=
  Ideal.Quotient.mk example3RelIdeal (MvPolynomial.X 1)

/-- Image `w = W + I` of `X_2` in `Example3Ring`. -/
noncomputable def example3W : Example3Ring :=
  Ideal.Quotient.mk example3RelIdeal (MvPolynomial.X 2)

private noncomputable def example3EvW : Polynomial (ZMod 2) →+* Example3Ring :=
  Polynomial.eval₂RingHom (algebraMap (ZMod 2) Example3Ring) example3W

private lemma example3X_sq : example3X ^ 2 = 0 := by
  change (Ideal.Quotient.mk example3RelIdeal (MvPolynomial.X 0)) ^ 2 = 0
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

private lemma example3Y_sq : example3Y ^ 2 = 0 := by
  change (Ideal.Quotient.mk example3RelIdeal (MvPolynomial.X 1)) ^ 2 = 0
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

private lemma example3XY : example3X * example3Y = 0 := by
  change Ideal.Quotient.mk example3RelIdeal (MvPolynomial.X 0) *
    Ideal.Quotient.mk example3RelIdeal (MvPolynomial.X 1) = 0
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

private lemma example3XW : example3X * example3W = 0 := by
  change Ideal.Quotient.mk example3RelIdeal (MvPolynomial.X 0) *
    Ideal.Quotient.mk example3RelIdeal (MvPolynomial.X 2) = 0
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

private lemma example3EvW_mul_X (p : Polynomial (ZMod 2)) :
    example3EvW p * example3X = algebraMap (ZMod 2) Example3Ring (p.coeff 0) * example3X := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, add_mul, ih₁, ih₂, Polynomial.coeff_add, map_add, add_mul]
  | monomial n a =>
    rcases n with _ | k
    · rw [Polynomial.monomial_zero_left, Polynomial.coeff_C_zero]
      simp [example3EvW]
    · rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right (Nat.zero_ne_add_one k), mul_zero, map_zero, zero_mul, pow_succ, map_mul,
        map_mul]
      have hW : example3EvW Polynomial.X = example3W := by simp [example3EvW]
      rw [hW, mul_assoc, mul_assoc, mul_comm example3W example3X, example3XW, mul_zero, mul_zero]

private lemma example3_normal_form (r : Example3Ring) :
    ∃ (c : ZMod 2) (p q : Polynomial (ZMod 2)),
      r = algebraMap (ZMod 2) Example3Ring c * example3X + example3EvW p +
        example3EvW q * example3Y := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, Polynomial.C a, 0, ?_⟩
    simp [example3EvW]
    rfl
  | add f₁ f₂ ih₁ ih₂ =>
    obtain ⟨c₁, p₁, q₁, h₁⟩ := ih₁
    obtain ⟨c₂, p₂, q₂, h₂⟩ := ih₂
    refine ⟨c₁ + c₂, p₁ + p₂, q₁ + q₂, ?_⟩
    rw [map_add, h₁, h₂, map_add, map_add, map_add]
    ring
  | mul_X g i ih =>
    obtain ⟨c, p, q, hg⟩ := ih
    rw [map_mul, hg]
    fin_cases i
    · refine ⟨p.coeff 0, 0, 0, ?_⟩
      change (algebraMap (ZMod 2) Example3Ring c * example3X + example3EvW p +
        example3EvW q * example3Y) * example3X = _
      have h1 : (algebraMap (ZMod 2) Example3Ring c * example3X) * example3X = 0 := by
        rw [mul_assoc, ← sq, example3X_sq, mul_zero]
      have h2 : (example3EvW q * example3Y) * example3X = 0 := by
        rw [mul_assoc, mul_comm example3Y example3X, example3XY, mul_zero]
      rw [add_mul, add_mul, h1, h2, example3EvW_mul_X, example3EvW.map_zero]
      ring
    · refine ⟨0, 0, p, ?_⟩
      change (algebraMap (ZMod 2) Example3Ring c * example3X + example3EvW p +
        example3EvW q * example3Y) * example3Y = _
      have h1 : (algebraMap (ZMod 2) Example3Ring c * example3X) * example3Y = 0 := by
        rw [mul_assoc, example3XY, mul_zero]
      have h2 : (example3EvW q * example3Y) * example3Y = 0 := by
        rw [mul_assoc, ← sq, example3Y_sq, mul_zero]
      rw [add_mul, add_mul, h1, h2, example3EvW.map_zero,
        (algebraMap (ZMod 2) Example3Ring).map_zero]
      ring
    · refine ⟨0, p * Polynomial.X, q * Polynomial.X, ?_⟩
      change (algebraMap (ZMod 2) Example3Ring c * example3X + example3EvW p +
        example3EvW q * example3Y) * example3W = _
      have h1 : (algebraMap (ZMod 2) Example3Ring c * example3X) * example3W = 0 := by
        rw [mul_assoc, example3XW, mul_zero]
      have hW : example3EvW Polynomial.X = example3W := by simp [example3EvW]
      rw [add_mul, add_mul, h1, map_mul, map_mul, hW,
        (algebraMap (ZMod 2) Example3Ring).map_zero]
      ring

private noncomputable def example3PhiHom :
    Example3Ring →+* DualNumber (Polynomial (ZMod 2)) :=
  Ideal.Quotient.lift example3RelIdeal
    (MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom _ _).comp Polynomial.C)
      (fun i : Fin 3 ↦ if i.1 = 1 then TrivSqZeroExt.inr (1 : Polynomial (ZMod 2)) else
        if i.1 = 2 then TrivSqZeroExt.inl Polynomial.X else 0))
    (fun f hf ↦ by
      have hker : example3RelIdeal ≤ RingHom.ker
          (MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom (Polynomial (ZMod 2))
            (Polynomial (ZMod 2))).comp Polynomial.C)
            (fun i : Fin 3 ↦ if i.1 = 1 then TrivSqZeroExt.inr (1 : Polynomial (ZMod 2)) else
              if i.1 = 2 then TrivSqZeroExt.inl Polynomial.X else 0)) := by
        rw [example3RelIdeal, Ideal.span_le]
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rw [SetLike.mem_coe, RingHom.mem_ker]
        rcases hq with rfl | rfl | rfl | rfl
        · rw [map_pow, MvPolynomial.eval₂Hom_X']; simp
        · rw [map_pow, MvPolynomial.eval₂Hom_X', sq]; dsimp; rw [TrivSqZeroExt.inr_mul_inr]
        · rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']; simp
        · rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']; simp
      exact RingHom.mem_ker.mp (hker hf))

private noncomputable def example3PsiHom :
    Example3Ring →+* DualNumber (ZMod 2) :=
  Ideal.Quotient.lift example3RelIdeal
    (MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom (ZMod 2) (ZMod 2))
      (fun i : Fin 3 ↦ if i.1 = 0 then TrivSqZeroExt.inr (1 : ZMod 2) else 0))
    (fun f hf ↦ by
      have hker : example3RelIdeal ≤ RingHom.ker
          (MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom (ZMod 2) (ZMod 2))
            (fun i : Fin 3 ↦ if i.1 = 0 then TrivSqZeroExt.inr (1 : ZMod 2) else 0)) := by
        rw [example3RelIdeal, Ideal.span_le]
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rw [SetLike.mem_coe, RingHom.mem_ker]
        rcases hq with rfl | rfl | rfl | rfl
        · rw [map_pow, MvPolynomial.eval₂Hom_X', sq]; dsimp; rw [TrivSqZeroExt.inr_mul_inr]
        · rw [map_pow, MvPolynomial.eval₂Hom_X']; simp
        · rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']; simp
        · rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']; simp
      exact RingHom.mem_ker.mp (hker hf))

private lemma example3PhiHom_X : example3PhiHom example3X = 0 := by
  dsimp [example3PhiHom, example3X]
  rw [MvPolynomial.eval₂_X]
  rfl

private lemma example3PhiHom_Y :
    example3PhiHom example3Y = TrivSqZeroExt.inr (1 : Polynomial (ZMod 2)) := by
  dsimp [example3PhiHom, example3Y]
  rw [MvPolynomial.eval₂_X]
  rfl

private lemma example3PhiHom_W :
    example3PhiHom example3W = TrivSqZeroExt.inl Polynomial.X := by
  dsimp [example3PhiHom, example3W]
  rw [MvPolynomial.eval₂_X]
  rfl

private lemma example3PhiHom_algebraMap (c : ZMod 2) :
    example3PhiHom (algebraMap (ZMod 2) Example3Ring c) =
      TrivSqZeroExt.inl (Polynomial.C c) := by
  change example3PhiHom (Ideal.Quotient.mk example3RelIdeal (MvPolynomial.C c)) = _
  dsimp [example3PhiHom]
  rw [MvPolynomial.eval₂_C]
  rfl

private lemma example3PsiHom_X :
    example3PsiHom example3X = TrivSqZeroExt.inr (1 : ZMod 2) := by
  dsimp [example3PsiHom, example3X]
  rw [MvPolynomial.eval₂_X]
  rfl

private lemma example3PsiHom_Y : example3PsiHom example3Y = 0 := by
  dsimp [example3PsiHom, example3Y]
  rw [MvPolynomial.eval₂_X]
  rfl

private lemma example3PsiHom_W : example3PsiHom example3W = 0 := by
  dsimp [example3PsiHom, example3W]
  rw [MvPolynomial.eval₂_X]
  rfl

private lemma example3PsiHom_algebraMap (c : ZMod 2) :
    example3PsiHom (algebraMap (ZMod 2) Example3Ring c) = TrivSqZeroExt.inl c := by
  change example3PsiHom (Ideal.Quotient.mk example3RelIdeal (MvPolynomial.C c)) = _
  dsimp [example3PsiHom]
  rw [MvPolynomial.eval₂_C]
  rfl

private lemma example3PhiHom_normal (c : ZMod 2) (p q : Polynomial (ZMod 2)) :
    example3PhiHom (algebraMap (ZMod 2) Example3Ring c * example3X + example3EvW p +
      example3EvW q * example3Y) = TrivSqZeroExt.inl p + TrivSqZeroExt.inr q := by
  have hcomp : example3PhiHom.comp example3EvW =
      TrivSqZeroExt.inlHom (Polynomial (ZMod 2)) (Polynomial (ZMod 2)) := by
    apply Polynomial.ringHom_ext'
    · refine RingHom.ext fun a ↦ ?_
      simp [RingHom.comp_apply, example3EvW, example3PhiHom_algebraMap]
    · simp [RingHom.comp_apply, example3EvW, example3PhiHom_W]
  have hp : example3PhiHom (example3EvW p) = TrivSqZeroExt.inl p := RingHom.congr_fun hcomp p
  have hq : example3PhiHom (example3EvW q) = TrivSqZeroExt.inl q := RingHom.congr_fun hcomp q
  rw [map_add, map_add, map_mul, map_mul, example3PhiHom_X, mul_zero, zero_add, hp, hq,
    example3PhiHom_Y, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]

private lemma example3PsiHom_normal (c : ZMod 2) (p q : Polynomial (ZMod 2)) :
    example3PsiHom (algebraMap (ZMod 2) Example3Ring c * example3X + example3EvW p +
      example3EvW q * example3Y) = TrivSqZeroExt.inl (p.coeff 0) + TrivSqZeroExt.inr c := by
  have hcomp : example3PsiHom.comp example3EvW =
      (TrivSqZeroExt.inlHom (ZMod 2) (ZMod 2)).comp Polynomial.constantCoeff := by
    apply Polynomial.ringHom_ext'
    · refine RingHom.ext fun a ↦ ?_
      simp [RingHom.comp_apply, example3EvW, example3PsiHom_algebraMap]
    · simp [RingHom.comp_apply, example3EvW, example3PsiHom_W]
  have hp : example3PsiHom (example3EvW p) = TrivSqZeroExt.inl (p.coeff 0) :=
    RingHom.congr_fun hcomp p
  rw [map_add, map_add, map_mul, map_mul, example3PsiHom_algebraMap, example3PsiHom_X, hp,
    example3PsiHom_Y, mul_zero, add_zero, add_comm, TrivSqZeroExt.inl_mul_inr,
    smul_eq_mul, mul_one]

/-- Concrete non-reduced witness showing that the reducedness hypothesis cannot be omitted:
in `R = (ZMod 2)[X, Y, W] / (X^2, Y^2, X*Y, X*W)`, `Nil(R) = (x, y)` and `Z(R) = (x, y, w)`
satisfy `Ann_R(Z(R)) = (x)` and `Ann_R(Nil(R)) = Nil(R)`, and the ideals `I = Nil(R)` and
`J = Z(R)` are distinct vertices of `A_I(R)` satisfying `I ⊓ J.annihilator ≠ ⊥` and
`J ⊓ I.annihilator ≠ ⊥`, yet `¬ (annihilatorIdealGraph R).Adj I J`. -/
theorem example3_witness :
    ¬ IsReduced Example3Ring ∧
      nilradical Example3Ring = Ideal.span {example3X, example3Y} ∧
      zeroDivisors Example3Ring =
        ((Ideal.span {example3X, example3Y, example3W} : Ideal Example3Ring) :
          Set Example3Ring) ∧
      (Ideal.span {example3X, example3Y, example3W} : Ideal Example3Ring).annihilator =
        Ideal.span {example3X} ∧
      (nilradical Example3Ring).annihilator = nilradical Example3Ring ∧
      ∃ I J : AnnihilatingIdealVertex Example3Ring,
        I.1 = nilradical Example3Ring ∧
        (J.1 : Set Example3Ring) = zeroDivisors Example3Ring ∧
        I ≠ J ∧ I.1 ⊓ J.1.annihilator ≠ ⊥ ∧ J.1 ⊓ I.1.annihilator ≠ ⊥ ∧
        ¬ (annihilatorIdealGraph Example3Ring).Adj I J := by
  let I : Ideal Example3Ring := Ideal.span {example3X, example3Y}
  let J : Ideal Example3Ring := Ideal.span {example3X, example3Y, example3W}
  let fstPhi : Example3Ring →+* Polynomial (ZMod 2) :=
    (TrivSqZeroExt.fstHom (Polynomial (ZMod 2)) (Polynomial (ZMod 2))
      (Polynomial (ZMod 2))).toRingHom.comp example3PhiHom
  let fstPsi : Example3Ring →+* ZMod 2 :=
    (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)).toRingHom.comp example3PsiHom
  have hx_ne : example3X ≠ 0 := fun h ↦ by
    have h1 : example3PsiHom example3X = 0 := by rw [h, map_zero]
    exact one_ne_zero (congrArg TrivSqZeroExt.snd (example3PsiHom_X.symm.trans h1))
  have hnr : ¬ IsReduced Example3Ring := fun hred ↦
    hx_ne (IsReduced.eq_zero example3X ⟨2, example3X_sq⟩)
  have hxI : example3X ∈ I := Ideal.subset_span (by simp)
  have hyI : example3Y ∈ I := Ideal.subset_span (by simp)
  have hxJ : example3X ∈ J := Ideal.subset_span (by simp)
  have hyJ : example3Y ∈ J := Ideal.subset_span (by simp)
  have hwJ : example3W ∈ J := Ideal.subset_span (by simp)
  have hmemI_iff : ∀ r : Example3Ring, r ∈ I ↔ (example3PhiHom r).fst = 0 := by
    intro r
    constructor
    · intro hr
      have hle : I ≤ RingHom.ker fstPhi := by
        rw [Ideal.span_le]
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl <;>
          simp [fstPhi, RingHom.mem_ker, example3PhiHom_X, example3PhiHom_Y]
      exact hle hr
    · intro hp0
      obtain ⟨c, p, q, hr⟩ := example3_normal_form r
      have hp : p = 0 := by
        have hfst : (example3PhiHom r).fst = p := by
          rw [hr, example3PhiHom_normal]; simp
        exact hfst.symm.trans hp0
      rw [hr, hp, map_zero, add_zero]
      exact I.add_mem (I.mul_mem_left _ hxI) (I.mul_mem_left _ hyI)
  have hnil : nilradical Example3Ring = I := by
    apply le_antisymm
    · intro r ⟨n, hn⟩
      rw [hmemI_iff]
      have hpow : (fstPhi r) ^ n = 0 := by rw [← map_pow, hn, map_zero]
      exact IsReduced.eq_zero (fstPhi r) ⟨n, hpow⟩
    · rw [Ideal.span_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨2, example3X_sq⟩
      · exact ⟨2, example3Y_sq⟩
  have hevW_memJ : ∀ p : Polynomial (ZMod 2), p.coeff 0 = 0 → example3EvW p ∈ J := by
    intro p hp0
    have hW : example3EvW Polynomial.X = example3W := by simp [example3EvW]
    have hp_sub : p - Polynomial.C (p.coeff 0) = p := by rw [hp0, map_zero, sub_zero]
    rw [← hp_sub]
    clear hp0 hp_sub
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      have hadd : p₁ + p₂ - Polynomial.C ((p₁ + p₂).coeff 0) =
          (p₁ - Polynomial.C (p₁.coeff 0)) + (p₂ - Polynomial.C (p₂.coeff 0)) := by
        rw [Polynomial.coeff_add, map_add]; ring
      rw [hadd, map_add]
      exact J.add_mem ih₁ ih₂
    | monomial n a =>
      rcases n with _ | k
      · simp
      · have hcoeff : (Polynomial.monomial (k + 1) a).coeff 0 = 0 := by
          simp [Polynomial.coeff_monomial]
        rw [hcoeff, map_zero, sub_zero,
          ← Polynomial.C_mul_X_pow_eq_monomial, pow_succ, ← mul_assoc, map_mul, hW]
        exact J.mul_mem_left _ hwJ
  have hmemJ_iff : ∀ r : Example3Ring, r ∈ J ↔ (example3PsiHom r).fst = 0 := by
    intro r
    constructor
    · intro hr
      have hle : J ≤ RingHom.ker fstPsi := by
        rw [Ideal.span_le]
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl <;>
          simp [fstPsi, RingHom.mem_ker, example3PsiHom_X, example3PsiHom_Y, example3PsiHom_W]
      exact hle hr
    · intro hc0
      obtain ⟨c, p, q, hr⟩ := example3_normal_form r
      have hp0 : p.coeff 0 = 0 := by
        have hfst : (example3PsiHom r).fst = p.coeff 0 := by
          rw [hr, example3PsiHom_normal]; simp
        exact hfst.symm.trans hc0
      rw [hr]
      exact J.add_mem (J.add_mem (J.mul_mem_left _ hxJ) (hevW_memJ p hp0))
        (J.mul_mem_left _ hyJ)
  have hannJ : J.annihilator = Ideal.span {example3X} := by
    apply le_antisymm
    · intro s hs
      have hsw : s * example3W = 0 := by
        simpa [smul_eq_mul] using Submodule.mem_annihilator.mp hs example3W hwJ
      obtain ⟨c, p, q, hs_eq⟩ := example3_normal_form s
      have hphi : example3PhiHom (s * example3W) = 0 := by rw [hsw, map_zero]
      rw [map_mul, hs_eq, example3PhiHom_normal, example3PhiHom_W, add_mul,
        ← TrivSqZeroExt.inl_mul, TrivSqZeroExt.inr_mul_inl, op_smul_eq_mul] at hphi
      have hpX : p * Polynomial.X = 0 := by
        simpa using congrArg TrivSqZeroExt.fst hphi
      have hqX : q * Polynomial.X = 0 := by
        simpa using congrArg TrivSqZeroExt.snd hphi
      have hp0 : p = 0 := (mul_eq_zero.mp hpX).resolve_right Polynomial.X_ne_zero
      have hq0 : q = 0 := (mul_eq_zero.mp hqX).resolve_right Polynomial.X_ne_zero
      rw [hs_eq, hp0, hq0, map_zero, add_zero, zero_mul, add_zero]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_annihilator]
      intro r hr
      have hle : J ≤ (Ideal.span {example3X}).annihilator := by
        rw [Ideal.span_le]
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl <;>
          rw [SetLike.mem_coe, Submodule.mem_annihilator_span_singleton, smul_eq_mul]
        · simpa [sq] using example3X_sq
        · rw [mul_comm]; exact example3XY
        · rw [mul_comm]; exact example3XW
      have hr' := hle hr
      rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm] at hr'
      simpa [smul_eq_mul] using hr'
  have hannI : I.annihilator = I := by
    apply le_antisymm
    · intro s hs
      have hsy : s * example3Y = 0 := by
        simpa [smul_eq_mul] using Submodule.mem_annihilator.mp hs example3Y hyI
      obtain ⟨c, p, q, hs_eq⟩ := example3_normal_form s
      have hphi : example3PhiHom (s * example3Y) = 0 := by rw [hsy, map_zero]
      rw [map_mul, hs_eq, example3PhiHom_normal, example3PhiHom_Y, add_mul,
        TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.inr_mul_inr, add_zero, smul_eq_mul,
        mul_one] at hphi
      have hp0 : p = 0 := by simpa using congrArg TrivSqZeroExt.snd hphi
      rw [hmemI_iff, hs_eq, example3PhiHom_normal, hp0]
      simp
    · rw [Ideal.span_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rw [SetLike.mem_coe, Submodule.mem_annihilator]
      rcases hz with rfl | rfl <;> intro r hr <;> rw [Ideal.mem_span_pair] at hr <;>
        rcases hr with ⟨a, b, rfl⟩ <;> rw [smul_eq_mul]
      · calc example3X * (a * example3X + b * example3Y) =
            a * example3X ^ 2 + b * (example3X * example3Y) := by ring
          _ = 0 := by rw [example3X_sq, example3XY, mul_zero, mul_zero, add_zero]
      · calc example3Y * (a * example3X + b * example3Y) =
            a * (example3X * example3Y) + b * example3Y ^ 2 := by ring
          _ = 0 := by rw [example3XY, example3Y_sq, mul_zero, mul_zero, add_zero]
  have hx_annJ : example3X ∈ J.annihilator := hannJ ▸ Ideal.mem_span_singleton_self example3X
  have hx_annI : example3X ∈ I.annihilator := hannI.symm ▸ hxI
  have hIv : I ∈ nonzeroAnnihilatingIdeals Example3Ring :=
    ⟨(Submodule.ne_bot_iff _).mpr ⟨example3X, hxI, hx_ne⟩,
      (Submodule.ne_bot_iff _).mpr ⟨example3X, hx_annI, hx_ne⟩⟩
  have hJv : J ∈ nonzeroAnnihilatingIdeals Example3Ring :=
    ⟨(Submodule.ne_bot_iff _).mpr ⟨example3X, hxJ, hx_ne⟩,
      (Submodule.ne_bot_iff _).mpr ⟨example3X, hx_annJ, hx_ne⟩⟩
  have hZJ : zeroDivisors Example3Ring = (J : Set Example3Ring) := by
    refine Set.Subset.antisymm ?_
      (fun r hr ↦ mem_zeroDivisors_of_mem_nonzeroAnnihilatingIdeals hJv hr)
    rintro r ⟨s, hs0, hrs⟩
    rw [SetLike.mem_coe, hmemJ_iff]
    by_contra hfst
    obtain ⟨c₁, p₁, q₁, hr_eq⟩ := example3_normal_form r
    obtain ⟨c₂, p₂, q₂, hs_eq⟩ := example3_normal_form s
    have hp1_0 : p₁.coeff 0 ≠ 0 := by
      have hfst_eq : (example3PsiHom r).fst = p₁.coeff 0 := by
        rw [hr_eq, example3PsiHom_normal]; simp
      exact hfst_eq ▸ hfst
    have hp1_ne : p₁ ≠ 0 := fun h ↦ hp1_0 (by simp [h])
    have hphi : example3PhiHom (r * s) = 0 := by rw [hrs, map_zero]
    rw [map_mul, hr_eq, hs_eq, example3PhiHom_normal, example3PhiHom_normal] at hphi
    have hp12 : p₁ * p₂ = 0 := by
      have h := congrArg TrivSqZeroExt.fst hphi
      rwa [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.fst_zero] at h
    have hp2_0 : p₂ = 0 := (mul_eq_zero.mp hp12).resolve_left hp1_ne
    have hq12 : p₁ * q₂ = 0 := by
      have h := congrArg TrivSqZeroExt.snd hphi
      rw [hp2_0, TrivSqZeroExt.inl_zero, zero_add] at h
      rwa [add_mul, TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.inr_mul_inr,
        add_zero, smul_eq_mul, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] at h
    have hq2_0 : q₂ = 0 := (mul_eq_zero.mp hq12).resolve_left hp1_ne
    have hpsi : example3PsiHom (r * s) = 0 := by rw [hrs, map_zero]
    rw [map_mul, hr_eq, hs_eq, example3PsiHom_normal, example3PsiHom_normal, hp2_0] at hpsi
    have hc12 : p₁.coeff 0 * c₂ = 0 := by
      have h := congrArg TrivSqZeroExt.snd hpsi
      rw [Polynomial.coeff_zero, TrivSqZeroExt.inl_zero, zero_add] at h
      rwa [add_mul, TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.inr_mul_inr,
        add_zero, smul_eq_mul, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] at h
    have hc2_0 : c₂ = 0 := (mul_eq_zero.mp hc12).resolve_left hp1_0
    exact hs0 (by rw [hs_eq, hc2_0, hp2_0, hq2_0]; simp)
  have hIJ_ne : (⟨I, hIv⟩ : AnnihilatingIdealVertex Example3Ring) ≠ ⟨J, hJv⟩ := fun heq ↦ by
    have heqI : I = J := congrArg Subtype.val heq
    have hwI : example3W ∈ I := heqI.symm ▸ hwJ
    have h := (hmemI_iff example3W).mp hwI
    have hw_fst : (example3PhiHom example3W).fst = Polynomial.X := by
      rw [example3PhiHom_W, TrivSqZeroExt.fst_inl]
    exact Polynomial.X_ne_zero (hw_fst.symm.trans h)
  have hnadj : ¬ (annihilatorIdealGraph Example3Ring).Adj ⟨I, hIv⟩ ⟨J, hJv⟩ := by
    rw [annihilatorIdealGraph_adj, not_and, not_not]
    intro _
    apply Set.Subset.antisymm
    · intro s hs
      rw [SetLike.mem_coe] at hs
      have hyw : example3Y * example3W ∈ I * J := Ideal.mul_mem_mul hyI hwJ
      have hsyw : s * (example3Y * example3W) = 0 := by
        simpa [smul_eq_mul] using Submodule.mem_annihilator.mp hs (example3Y * example3W) hyw
      obtain ⟨c, p, q, hs_eq⟩ := example3_normal_form s
      have hphi : example3PhiHom (s * (example3Y * example3W)) = 0 := by rw [hsyw, map_zero]
      rw [map_mul, map_mul, hs_eq, example3PhiHom_normal, example3PhiHom_Y, example3PhiHom_W,
        TrivSqZeroExt.inr_mul_inl, op_smul_eq_mul, one_mul, add_mul,
        TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.inr_mul_inr, add_zero, smul_eq_mul] at hphi
      have hpX : p * Polynomial.X = 0 := by
        simpa using congrArg TrivSqZeroExt.snd hphi
      have hp0 : p = 0 := (mul_eq_zero.mp hpX).resolve_right Polynomial.X_ne_zero
      refine Or.inl ?_
      rw [SetLike.mem_coe, hannI, hmemI_iff, hs_eq, example3PhiHom_normal, hp0]
      simp
    · intro r hr
      rcases hr with hr | hr
      · exact Submodule.annihilator_mono Ideal.mul_le_left hr
      · exact Submodule.annihilator_mono Ideal.mul_le_right hr
  exact ⟨hnr, hnil, hZJ, hannJ, hnil ▸ hannI,
    ⟨I, hIv⟩, ⟨J, hJv⟩, hnil.symm, hZJ.symm, hIJ_ne,
    (Submodule.ne_bot_iff _).mpr ⟨example3X, ⟨hxI, hx_annJ⟩, hx_ne⟩,
    (Submodule.ne_bot_iff _).mpr ⟨example3X, ⟨hxJ, hx_annI⟩, hx_ne⟩,
    hnadj⟩

end ReducedAdjacency

section MinimalPrimesAndIdentical

/-- In a reduced ring `R`, every nonzero ideal `I` satisfies `I * I ≠ ⊥`. -/
theorem mul_self_ne_bot_of_isReduced {R : Type*} [CommRing R] [IsReduced R]
    {I : Ideal R} (hI : I ≠ ⊥) : I * I ≠ ⊥ := by
  intro hII
  apply hI
  rw [eq_bot_iff]
  intro x hx
  rw [Ideal.mem_bot]
  have hx2 : x * x ∈ I * I := Ideal.mul_mem_mul hx hx
  rw [hII, Ideal.mem_bot, ← sq] at hx2
  exact IsReduced.eq_zero x ⟨2, hx2⟩

private lemma ideal_mul_annihilator_eq_bot {R : Type*} [CommRing R] (I : Ideal R) :
    I * I.annihilator = ⊥ :=
  eq_bot_iff.mpr (Ideal.mul_le.mpr fun r hr s hs ↦
    Ideal.mem_bot.mpr (mul_comm r s ▸ (Submodule.mem_annihilator.mp hs r hr)))

private lemma ideal_annihilator_mul_eq_bot {R : Type*} [CommRing R] (I : Ideal R) :
    I.annihilator * I = ⊥ :=
  mul_comm I I.annihilator ▸ ideal_mul_annihilator_eq_bot I

private lemma prod_mul_ideal {R S : Type*} [CommRing R] [CommRing S] (I₁ I₂ : Ideal R)
    (J₁ J₂ : Ideal S) :
    Ideal.prod I₁ J₁ * Ideal.prod I₂ J₂ = Ideal.prod (I₁ * I₂) (J₁ * J₂) := by
  rw [Ideal.ideal_prod_eq (Ideal.prod I₁ J₁ * Ideal.prod I₂ J₂), Ideal.map_mul, Ideal.map_mul,
    Ideal.map_fst_prod, Ideal.map_fst_prod, Ideal.map_snd_prod, Ideal.map_snd_prod]

private lemma annihilator_prod_ideal {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R)
    (J : Ideal S) :
    (Ideal.prod I J).annihilator = Ideal.prod I.annihilator J.annihilator := by
  ext ⟨x, y⟩
  simp only [Submodule.mem_annihilator, Ideal.mem_prod, smul_eq_mul, Prod.forall, Prod.mk_mul_mk,
    Prod.mk_eq_zero]
  exact ⟨fun h ↦ ⟨fun a ha ↦ (h a 0 ⟨ha, J.zero_mem⟩).1, fun b hb ↦ (h 0 b ⟨I.zero_mem, hb⟩).2⟩,
    fun ⟨hx, hy⟩ a b ⟨ha, hb⟩ ↦ ⟨hx a ha, hy b hb⟩⟩

private lemma field_ideal_cases {F : Type*} [CommRing F] (hF : IsField F) (J : Ideal F) :
    J = ⊥ ∨ J = ⊤ := by
  by_cases hJ : J = ⊥
  · exact Or.inl hJ
  · right
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hJ
    obtain ⟨y, hy⟩ := hF.mul_inv_cancel hx0
    rw [Ideal.eq_top_iff_one]
    exact hy ▸ J.mul_mem_right y hx

/-- If `3 ≤ |Min(R)|`, then `R` contains three nonzero pairwise orthogonal elements. -/
theorem exists_three_orthogonal_of_three_le_card_minimalPrimes {R : Type*} [CommRing R]
    (h3 : 3 ≤ ENat.card (minimalPrimes R)) :
    ∃ x y z : R, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x * y = 0 ∧ y * z = 0 ∧ x * z = 0 := by
  have hne_mp : (minimalPrimes R).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hem : IsEmpty (minimalPrimes R) := by rw [hemp]; infer_instance
    rw [ENat.card_eq_coe_natCard, Nat.card_of_isEmpty] at h3
    exact absurd h3 (by decide)
  obtain ⟨p₀, hp₀⟩ := hne_mp
  have hnt : Nontrivial R :=
    ⟨⟨0, 1, fun h ↦ hp₀.isPrime.ne_top (by rw [Ideal.eq_top_iff_one]; exact h ▸ p₀.zero_mem)⟩⟩
  have hnd : ¬ IsDomain R := by
    intro hdom
    have hmp : minimalPrimes R = {⊥} := IsDomain.minimalPrimes_eq_singleton_bot R
    have h1 : ENat.card (minimalPrimes R) = 1 := by
      rw [hmp, ENat.card_eq_coe_fintype_card]
      rfl
    rw [h1] at h3
    exact absurd h3 (by decide)
  obtain ⟨I⟩ := nonempty_nonzeroAnnihilatingIdeals_of_not_isDomain hnd
  obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff _).mp I.2.1
  obtain ⟨b, hbI, hb0⟩ := (Submodule.ne_bot_iff _).mp I.2.2
  rw [Submodule.mem_annihilator] at hbI
  have hbI' := hbI a haI
  rw [smul_eq_mul] at hbI'
  have hab : a * b = 0 := mul_comm a b ▸ hbI'
  by_contra! hno3
  let A : Ideal R := (Ideal.span {a}).annihilator
  let B : Ideal R := (Ideal.span {b}).annihilator
  have hA_prime : A.IsPrime := by
    refine ⟨fun htop ↦ ?_, fun {u v} huv ↦ ?_⟩
    · have h1 : (1 : R) ∈ A := htop ▸ Submodule.mem_top
      rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, one_mul] at h1
      exact ha0 h1
    · by_contra! hnot
      obtain ⟨hu, hv⟩ := hnot
      rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul] at huv hu hv
      exact hno3 (u * a) (v * a) b hu hv hb0
        (by calc (u * a) * (v * a) = (u * v * a) * a := by ring
          _ = 0 := by rw [huv, zero_mul])
        (by calc (v * a) * b = v * (a * b) := by ring
          _ = 0 := by rw [hab, mul_zero])
        (by calc (u * a) * b = u * (a * b) := by ring
          _ = 0 := by rw [hab, mul_zero])
  have hB_prime : B.IsPrime := by
    refine ⟨fun htop ↦ ?_, fun {u v} huv ↦ ?_⟩
    · have h1 : (1 : R) ∈ B := htop ▸ Submodule.mem_top
      rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, one_mul] at h1
      exact hb0 h1
    · by_contra! hnot
      obtain ⟨hu, hv⟩ := hnot
      rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul] at huv hu hv
      exact hno3 (u * b) (v * b) a hu hv ha0
        (by calc (u * b) * (v * b) = (u * v * b) * b := by ring
          _ = 0 := by rw [huv, zero_mul])
        (by calc (v * b) * a = v * (a * b) := by ring
          _ = 0 := by rw [hab, mul_zero])
        (by calc (u * b) * a = u * (a * b) := by ring
          _ = 0 := by rw [hab, mul_zero])
  have hAB_inf : A ⊓ B = ⊥ := by
    rw [eq_bot_iff]
    intro c ⟨hcA, hcB⟩
    rw [Ideal.mem_bot]
    by_contra hc0
    rw [SetLike.mem_coe, Submodule.mem_annihilator_span_singleton, smul_eq_mul] at hcA hcB
    exact hno3 a b c ha0 hb0 hc0 hab (mul_comm c b ▸ hcB) (mul_comm c a ▸ hcA)
  have hsub : minimalPrimes R ⊆ ({A, B} : Set (Ideal R)) := by
    intro q hq
    have hmul : A * B ≤ q := Ideal.mul_le_inf.trans (hAB_inf ▸ bot_le)
    rcases hq.isPrime.mul_le.mp hmul with hAq | hBq
    · exact Or.inl (le_antisymm (hq.2 ⟨hA_prime, bot_le⟩ hAq) hAq)
    · exact Or.inr (le_antisymm (hq.2 ⟨hB_prime, bot_le⟩ hBq) hBq)
  classical
  let f : minimalPrimes R → Bool := fun q ↦ decide (q.1 = A)
  have hf : Function.Injective f := by
    rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq
    rcases hsub hq₁ with rfl | rfl <;> rcases hsub hq₂ with rfl | rfl <;> simp_all [f]
  have hle : ENat.card (minimalPrimes R) ≤ 2 := by
    have h1 := ENat.card_le_card_of_injective hf
    have h2 : ENat.card Bool = 2 := by rw [ENat.card_eq_coe_fintype_card]; rfl
    exact h1.trans_eq h2
  exact absurd (h3.trans hle) (by decide)

private lemma sInf_minimalPrimes_eq_bot_of_isReduced {R : Type*} [CommRing R] [IsReduced R] :
    sInf (minimalPrimes R) = ⊥ := by
  rw [Ideal.sInf_minimalPrimes]
  apply le_antisymm _ bot_le
  intro x hx
  rw [Ideal.mem_radical_iff] at hx
  obtain ⟨n, hn⟩ := hx
  rw [Ideal.mem_bot] at hn ⊢
  exact IsReduced.eq_zero x ⟨n, hn⟩

/-- Every reduced ring `R` that is not an integral domain has at least two minimal primes. -/
theorem two_le_card_minimalPrimes_of_isReduced {R : Type*} [CommRing R] [Nontrivial R]
    (hnd : ¬ IsDomain R) [IsReduced R] : 2 ≤ ENat.card (minimalPrimes R) := by
  obtain ⟨p₁, hp₁⟩ := Ideal.nonempty_minimalPrimes (bot_ne_top : (⊥ : Ideal R) ≠ ⊤)
  have hp₁_ne_bot : p₁ ≠ ⊥ := by
    intro hbot
    have hprime : (⊥ : Ideal R).IsPrime := hbot ▸ hp₁.isPrime
    have hmul0 : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0 := fun a b hab ↦ by
      simpa only [Ideal.mem_bot] using hprime.mem_or_mem (by rw [Ideal.mem_bot]; exact hab)
    have hdom : IsDomain R :=
      { exists_pair_ne := exists_pair_ne R
        mul_left_cancel_of_ne_zero := @fun a ha b c hab ↦ by
          have hab' : a * b = a * c := hab
          rcases hmul0 a (b - c) (by rw [mul_sub, hab', sub_self]) with rfl | hbc
          · exact absurd rfl ha
          · exact sub_eq_zero.mp hbc
        mul_right_cancel_of_ne_zero := @fun a ha b c hab ↦ by
          have hab' : b * a = c * a := hab
          rcases hmul0 (b - c) a (by rw [sub_mul, hab', sub_self]) with hbc | rfl
          · exact sub_eq_zero.mp hbc
          · exact absurd rfl ha }
    exact hnd hdom
  have hex : ∃ p₂ ∈ minimalPrimes R, p₂ ≠ p₁ := by
    by_contra! hall
    apply hp₁_ne_bot
    rw [eq_bot_iff, ← sInf_minimalPrimes_eq_bot_of_isReduced (R := R), le_sInf_iff]
    intro q hq
    rw [hall q hq]
  obtain ⟨p₂, hp₂, hpne⟩ := hex
  let f : Bool → minimalPrimes R := fun b ↦ if b then ⟨p₁, hp₁⟩ else ⟨p₂, hp₂⟩
  have hf : Function.Injective f := by
    rintro ⟨⟩ ⟨⟩ h <;> simp [f, hpne, hpne.symm] at h ⊢
  have h2 : ENat.card Bool = 2 := by rw [ENat.card_eq_coe_fintype_card]; rfl
  exact h2.symm.trans_le (ENat.card_le_card_of_injective hf)

/-- For a reduced ring `R` that is not an integral domain, `𝔸𝔾(R)` is a complete graph iff `R`
is ring-isomorphic to a direct product of two fields. -/
theorem annihilatingIdealGraph_eq_top_iff_exists_ringEquiv_prod_fields
    {R : Type u} [CommRing R] [Nontrivial R] (hnd : ¬ IsDomain R) [IsReduced R] :
    annihilatingIdealGraph R = ⊤ ↔
      ∃ (F₁ F₂ : Type u) (_ : CommRing F₁) (_ : CommRing F₂),
        IsField F₁ ∧ IsField F₂ ∧ Nonempty (R ≃+* F₁ × F₂) := by
  constructor
  · intro htop
    obtain ⟨I⟩ := nonempty_nonzeroAnnihilatingIdeals_of_not_isDomain hnd
    let J : AnnihilatingIdealVertex R :=
      ⟨I.1.annihilator, annihilator_mem_nonzeroAnnihilatingIdeals I.2⟩
    have hI_min : ∀ K : Ideal R, K ≤ I.1 → K = ⊥ ∨ K = I.1 := by
      intro K hKI
      by_cases hK0 : K = ⊥
      · exact Or.inl hK0
      · right
        let Kv : AnnihilatingIdealVertex R :=
          ⟨K, mem_nonzeroAnnihilatingIdeals_of_le hK0 hKI I.2⟩
        by_contra hne
        have hadj : (annihilatingIdealGraph R).Adj Kv I := by
          rw [htop, SimpleGraph.top_adj]
          exact fun h ↦ hne (congrArg Subtype.val h)
        have hKK : K * K = ⊥ := eq_bot_iff.mpr
          ((Ideal.mul_mono_right hKI).trans (annihilatingIdealGraph_adj.mp hadj).2.le)
        exact mul_self_ne_bot_of_isReduced hK0 hKK
    have hJ_min : ∀ L : Ideal R, L ≤ J.1 → L = ⊥ ∨ L = J.1 := by
      intro L hLJ
      by_cases hL0 : L = ⊥
      · exact Or.inl hL0
      · right
        let Lv : AnnihilatingIdealVertex R :=
          ⟨L, mem_nonzeroAnnihilatingIdeals_of_le hL0 hLJ J.2⟩
        by_contra hne
        have hadj : (annihilatingIdealGraph R).Adj Lv J := by
          rw [htop, SimpleGraph.top_adj]
          exact fun h ↦ hne (congrArg Subtype.val h)
        have hLL : L * L = ⊥ := eq_bot_iff.mpr
          ((Ideal.mul_mono_right hLJ).trans (annihilatingIdealGraph_adj.mp hadj).2.le)
        exact mul_self_ne_bot_of_isReduced hL0 hLL
    have hII : I.1 * I.1 = I.1 :=
      (hI_min (I.1 * I.1) Ideal.mul_le_left).resolve_left (mul_self_ne_bot_of_isReduced I.2.1)
    obtain ⟨a₀, ha₀, ha₀0⟩ := (Submodule.ne_bot_iff _).mp I.2.1
    have ha₀_span : Ideal.span {a₀} = I.1 :=
      (hI_min (Ideal.span {a₀}) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha₀))).resolve_left
        (by simpa using ha₀0)
    have ha₀_sq : a₀ ∈ Ideal.span {a₀ * a₀} := by
      rw [← Ideal.span_singleton_mul_span_singleton, ha₀_span, hII, ← ha₀_span]
      exact Ideal.mem_span_singleton_self a₀
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ha₀_sq
    let e : R := r * a₀
    have he : IsIdempotentElem e := by
      rw [IsIdempotentElem]
      calc (r * a₀) * (r * a₀) = r * (a₀ * a₀ * r) := by ring
        _ = r * a₀ := by rw [← hr]
    have he_span : Ideal.span {e} = I.1 := by
      rw [← ha₀_span]
      exact le_antisymm
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr
          ⟨r, mul_comm r a₀⟩)))
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr
          ⟨a₀, by calc a₀ = a₀ * a₀ * r := hr
            _ = (r * a₀) * a₀ := by ring⟩)))
    have he0 : e ≠ 0 := fun h ↦ I.2.1 (by rw [← he_span, h, Ideal.span_singleton_zero])
    let F₁ := R ⧸ Ideal.span {1 - e}
    let F₂ := R ⧸ Ideal.span {e}
    let e_ring : R ≃+* F₁ × F₂ := ringEquivProdOfIsIdempotentElem he
    have hmap_inj : ∀ P Q : Ideal (F₁ × F₂),
        P.map (e_ring.symm : F₁ × F₂ →+* R) = Q.map (e_ring.symm : F₁ × F₂ →+* R) → P = Q :=
      fun P Q h ↦ by simpa [Ideal.map_map] using congrArg (Ideal.map (e_ring : R →+* F₁ × F₂)) h
    have he_img : (e_ring : R →+* F₁ × F₂) e = (1, 0) := by
      apply Prod.ext
      · change Ideal.Quotient.mk (Ideal.span {1 - e}) e = 1
        rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {1 - e})), ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem, ← neg_mem_iff, neg_sub]
        exact Ideal.mem_span_singleton_self (1 - e)
      · change Ideal.Quotient.mk (Ideal.span {e}) e = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton_self e
    have hI_map : I.1.map (e_ring : R →+* F₁ × F₂) = Ideal.prod (⊤ : Ideal F₁) (⊥ : Ideal F₂) := by
      rw [← he_span, Ideal.map_span, Set.image_singleton, he_img]
      apply le_antisymm
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        exact (Ideal.mem_prod (I := (⊤ : Ideal F₁)) (J := (⊥ : Ideal F₂))
          (x := ((1 : F₁), (0 : F₂)))).mpr ⟨Submodule.mem_top, Ideal.zero_mem ⊥⟩
      · rintro ⟨x, y⟩ hxy
        rw [Ideal.mem_prod, Ideal.mem_bot] at hxy
        rcases hxy with ⟨_, rfl⟩
        exact Ideal.mem_span_singleton.mpr ⟨(x, 0), by ext <;> simp⟩
    have hJ_map : J.1.map (e_ring : R →+* F₁ × F₂) = Ideal.prod (⊥ : Ideal F₁) (⊤ : Ideal F₂) := by
      change I.1.annihilator.map (e_ring : R →+* F₁ × F₂) = Ideal.prod (⊥ : Ideal F₁) (⊤ : Ideal F₂)
      have hann_top : (⊤ : Ideal F₁).annihilator = ⊥ := eq_bot_iff.mpr fun x hx ↦
        Ideal.mem_bot.mpr (by simpa using Submodule.mem_annihilator.mp hx 1 Submodule.mem_top)
      rw [← map_annihilator_eq e_ring I.1, hI_map, annihilator_prod_ideal, hann_top,
        Submodule.annihilator_bot]
    have hnt1 : Nontrivial F₁ := quotient_span_one_sub_nontrivial_of_isIdempotentElem he he0
    have he1 : e ≠ 1 := fun h ↦ ne_top_of_mem_nonzeroAnnihilatingIdeals I.2
      (by rw [← he_span, h, Ideal.span_singleton_one])
    have hnt2 : Nontrivial F₂ := quotient_span_nontrivial_of_isIdempotentElem he he1
    have hF₁ : IsField F₁ := by
      refine isField_of_no_nonzero_proper_ideals fun L ↦ ?_
      let L' : Ideal R := (Ideal.prod L (⊥ : Ideal F₂)).map (e_ring.symm : F₁ × F₂ →+* R)
      have hL'I : L' ≤ I.1 := by
        calc L' ≤ (Ideal.prod (⊤ : Ideal F₁) (⊥ : Ideal F₂)).map (e_ring.symm : F₁ × F₂ →+* R) :=
            Ideal.map_mono (Ideal.prod_mono_left le_top)
          _ = I.1 := by rw [← hI_map, Ideal.map_map]; simp
      rcases hI_min L' hL'I with hbot | htop'
      · exact Or.inl (Ideal.prod_eq_bot_iff.mp (hmap_inj _ ⊥ (by simpa [L'] using hbot))).1
      · exact Or.inr (Ideal.prod_inj.mp (hmap_inj _ (Ideal.prod ⊤ ⊥)
          (by simpa [L', ← hI_map, Ideal.map_map] using htop'))).1
    have hF₂ : IsField F₂ := by
      refine isField_of_no_nonzero_proper_ideals fun L ↦ ?_
      let L' : Ideal R := (Ideal.prod (⊥ : Ideal F₁) L).map (e_ring.symm : F₁ × F₂ →+* R)
      have hL'J : L' ≤ J.1 := by
        calc L' ≤ (Ideal.prod (⊥ : Ideal F₁) (⊤ : Ideal F₂)).map (e_ring.symm : F₁ × F₂ →+* R) :=
            Ideal.map_mono (Ideal.prod_mono_right le_top)
          _ = J.1 := by rw [← hJ_map, Ideal.map_map]; simp
      rcases hJ_min L' hL'J with hbot | htop'
      · exact Or.inl (Ideal.prod_eq_bot_iff.mp (hmap_inj _ ⊥ (by simpa [L'] using hbot))).2
      · exact Or.inr (Ideal.prod_inj.mp (hmap_inj _ (Ideal.prod ⊥ ⊤)
          (by simpa [L', ← hJ_map, Ideal.map_map] using htop'))).2
    exact ⟨F₁, F₂, inferInstance, inferInstance, hF₁, hF₂, ⟨e_ring⟩⟩
  · rintro ⟨F₁, F₂, _, _, hF₁, hF₂, ⟨e⟩⟩
    rw [ringEquiv_eq_top_iff (ringEquivAnnihilatingIdealGraphIso e)]
    ext I J
    rw [SimpleGraph.top_adj, annihilatingIdealGraph_adj]
    refine ⟨fun h ↦ h.1, fun hIJ ↦ ⟨hIJ, ?_⟩⟩
    have huniv : ∀ K : AnnihilatingIdealVertex (F₁ × F₂),
        K.1 = Ideal.prod (⊤ : Ideal F₁) (⊥ : Ideal F₂) ∨
        K.1 = Ideal.prod (⊥ : Ideal F₁) (⊤ : Ideal F₂) := by
      intro K
      have hK_prod := Ideal.ideal_prod_eq K.1
      rcases field_ideal_cases hF₁ (K.1.map (RingHom.fst F₁ F₂)) with hA | hA <;>
        rcases field_ideal_cases hF₂ (K.1.map (RingHom.snd F₁ F₂)) with hB | hB
      · exact absurd (by rw [hK_prod, hA, hB, Ideal.prod_bot_bot]) K.2.1
      · exact Or.inr (by rw [hK_prod, hA, hB])
      · exact Or.inl (by rw [hK_prod, hA, hB])
      · exact absurd (by rw [hK_prod, hA, hB, Ideal.prod_top_top])
          (ne_top_of_mem_nonzeroAnnihilatingIdeals K.2)
    rcases huniv I with hI | hI <;> rcases huniv J with hJ | hJ
    · exact absurd (Subtype.ext (hI.trans hJ.symm)) hIJ
    · rw [hI, hJ, prod_mul_ideal, Ideal.top_mul, Ideal.bot_mul, Ideal.prod_bot_bot]
    · rw [hI, hJ, prod_mul_ideal, Ideal.bot_mul, Ideal.top_mul, Ideal.prod_bot_bot]
    · exact absurd (Subtype.ext (hI.trans hJ.symm)) hIJ

private lemma annihilatingIdealGraph_ediam_le_three_of_isReduced {R : Type u} [CommRing R]
    [IsReduced R] : (annihilatingIdealGraph R).ediam ≤ 3 := by
  rw [SimpleGraph.ediam_le_iff]
  intro I J
  by_cases hIJ : I = J
  · subst hIJ; simp
  · by_cases hmul : I.1 * J.1 = ⊥
    · exact (annihilatingIdealGraph_adj.mpr ⟨hIJ, hmul⟩).toWalk.edist_le.trans (by simp)
    · let K₁ : AnnihilatingIdealVertex R :=
        ⟨I.1.annihilator, annihilator_mem_nonzeroAnnihilatingIdeals I.2⟩
      let K₂ : AnnihilatingIdealVertex R :=
        ⟨J.1.annihilator, annihilator_mem_nonzeroAnnihilatingIdeals J.2⟩
      have hne1 : I ≠ K₁ := fun h ↦ I.2.1 (eq_bot_iff.mpr (by
        calc I.1 ≤ I.1 ⊓ K₁.1 := le_inf le_rfl (congrArg Subtype.val h).le
          _ = ⊥ := inf_annihilator_eq_bot_of_isReduced I.1))
      have hne2 : K₂ ≠ J := fun h ↦ J.2.1 (eq_bot_iff.mpr (by
        calc J.1 ≤ J.1 ⊓ K₂.1 := le_inf le_rfl (congrArg Subtype.val h.symm).le
          _ = ⊥ := inf_annihilator_eq_bot_of_isReduced J.1))
      have hadj1 : (annihilatingIdealGraph R).Adj I K₁ :=
        annihilatingIdealGraph_adj.mpr ⟨hne1, ideal_mul_annihilator_eq_bot I.1⟩
      have hadj2 : (annihilatingIdealGraph R).Adj K₂ J :=
        annihilatingIdealGraph_adj.mpr ⟨hne2, ideal_annihilator_mul_eq_bot J.1⟩
      by_cases hK12 : K₁.1 * K₂.1 = ⊥
      · by_cases hne12 : K₁ = K₂
        · have hadj1' : (annihilatingIdealGraph R).Adj I K₂ := hne12 ▸ hadj1
          exact (SimpleGraph.Walk.cons hadj1' (.cons hadj2 .nil)).edist_le.trans (by norm_num)
        · have hadj12 : (annihilatingIdealGraph R).Adj K₁ K₂ :=
            annihilatingIdealGraph_adj.mpr ⟨hne12, hK12⟩
          exact (SimpleGraph.Walk.cons hadj1 (.cons hadj12 (.cons hadj2 .nil))).edist_le.trans
            (by norm_num)
      · have hKann : (K₁.1 * K₂.1).annihilator ≠ ⊥ := by
          intro hbot
          apply I.2.1
          rw [eq_bot_iff]
          intro x hx
          rw [Ideal.mem_bot, ← Ideal.mem_bot, ← hbot, Submodule.mem_annihilator]
          intro y hy
          rw [smul_eq_mul, ← Ideal.mem_bot, ← ideal_mul_annihilator_eq_bot I.1]
          exact Ideal.mul_mem_mul hx (Ideal.mul_le_left hy)
        let K : AnnihilatingIdealVertex R := ⟨K₁.1 * K₂.1, hK12, hKann⟩
        have hIK : I.1 * K.1 = ⊥ := eq_bot_iff.mpr (by
          change I.1 * (I.1.annihilator * J.1.annihilator) ≤ ⊥
          rw [← mul_assoc, ideal_mul_annihilator_eq_bot, Submodule.bot_mul])
        have hKJ : K.1 * J.1 = ⊥ := eq_bot_iff.mpr (by
          change (I.1.annihilator * J.1.annihilator) * J.1 ≤ ⊥
          rw [mul_assoc, ideal_annihilator_mul_eq_bot, Submodule.mul_bot])
        have hneIK : I ≠ K := fun h ↦ mul_self_ne_bot_of_isReduced I.2.1 (by
          have h1 := congrArg Subtype.val h
          dsimp [K] at h1
          conv_lhs => rhs; rw [h1]
          exact hIK)
        have hneKJ : K ≠ J := fun h ↦ mul_self_ne_bot_of_isReduced J.2.1 (by
          have h1 := congrArg Subtype.val h
          dsimp [K] at h1
          conv_lhs => lhs; rw [← h1]
          exact hKJ)
        exact (SimpleGraph.Walk.cons (annihilatingIdealGraph_adj.mpr ⟨hneIK, hIK⟩)
          (.cons (annihilatingIdealGraph_adj.mpr ⟨hneKJ, hKJ⟩) .nil)).edist_le.trans (by norm_num)

/-- If `R` is a reduced ring with at least three minimal prime ideals, then
`diam(𝔸𝔾(R)) = 3`. -/
theorem annihilatingIdealGraph_ediam_eq_three_of_minimalPrimes {R : Type u} [CommRing R]
    [IsReduced R] (h3 : 3 ≤ ENat.card (minimalPrimes R)) :
    (annihilatingIdealGraph R).ediam = 3 := by
  obtain ⟨x, y, z, hx0, hy0, hz0, hxy, hyz, hxz⟩ :=
    exists_three_orthogonal_of_three_le_card_minimalPrimes h3
  let I : Ideal R := (Ideal.span {x}).annihilator
  let J : Ideal R := (Ideal.span {y}).annihilator
  have hyI : y ∈ I := by
    rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm]
    exact hxy
  have hxI : x ∈ I.annihilator := by
    rw [Submodule.mem_annihilator]
    intro r hr
    rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm] at hr
    rw [smul_eq_mul]
    exact mul_comm r x ▸ hr
  have hxJ : x ∈ J := by
    rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul]
    exact hxy
  have hyJ : y ∈ J.annihilator := by
    rw [Submodule.mem_annihilator]
    intro r hr
    rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm] at hr
    rw [smul_eq_mul]
    exact mul_comm r y ▸ hr
  let Iv : AnnihilatingIdealVertex R :=
    ⟨I, (Submodule.ne_bot_iff _).mpr ⟨y, hyI, hy0⟩, (Submodule.ne_bot_iff _).mpr ⟨x, hxI, hx0⟩⟩
  let Jv : AnnihilatingIdealVertex R :=
    ⟨J, (Submodule.ne_bot_iff _).mpr ⟨x, hxJ, hx0⟩, (Submodule.ne_bot_iff _).mpr ⟨y, hyJ, hy0⟩⟩
  have hle : (annihilatingIdealGraph R).ediam ≤ 3 :=
    annihilatingIdealGraph_ediam_le_three_of_isReduced
  refine le_antisymm hle (le_trans ?_
    (SimpleGraph.edist_le_ediam (G := annihilatingIdealGraph R) (u := Iv) (v := Jv)))
  by_contra! hlt
  rcases eq_or_ne ((annihilatingIdealGraph R).edist Iv Jv) ⊤ with htop | hne
  · rw [htop] at hlt; exact absurd hlt (by decide)
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
    have hlt' : (n : ℕ∞) < 3 := lt_of_eq_of_lt hn hlt
    have hn3 : n < 3 := ENat.natCast_lt_natCast.mp hlt'
    have hne_top' : (n : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top n
    obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top (by rw [← hn]; exact hne_top')
    have hle_n : (w.length : ℕ∞) ≤ n := le_of_eq (hw.trans hn.symm)
    have hlen2 : w.length ≤ 2 := by
      have := ENat.natCast_le_natCast.mp hle_n
      omega
    have hsq_ne : ∀ u : R, u ≠ 0 → u * u ≠ 0 := fun u hu0 huu ↦
      hu0 (IsReduced.eq_zero u ⟨2, by rw [sq]; exact huu⟩)
    have hneIJ : Iv ≠ Jv := by
      intro h
      have hIJ' : I = J := congrArg Subtype.val h
      have hyJ' : y ∈ J := hIJ' ▸ hyI
      rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul] at hyJ'
      exact hsq_ne y hy0 hyJ'
    have hIJ_mul : I * J ≠ ⊥ := by
      intro hbot
      have hzI : z ∈ I := by
        rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm]
        exact hxz
      have hzJ : z ∈ J := by
        rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm]
        exact hyz
      have hzz : z * z ∈ I * J := Ideal.mul_mem_mul hzI hzJ
      rw [hbot, Ideal.mem_bot] at hzz
      exact hsq_ne z hz0 hzz
    have hexw : ∃ v, v = Jv ∧ ∃ w' : (annihilatingIdealGraph R).Walk Iv v, w'.length ≤ 2 :=
      ⟨Jv, rfl, w, hlen2⟩
    obtain ⟨v, hv, w', hlen2'⟩ := hexw
    cases w' with
    | nil => exact absurd hv hneIJ
    | @cons _ Kv _ h1 w1 =>
      cases w1 with
      | nil =>
        subst hv
        exact hIJ_mul (annihilatingIdealGraph_adj.mp h1).2
      | cons h2 w2 =>
        cases w2 with
        | nil =>
          subst hv
          have hIK : I * Kv.1 = ⊥ := (annihilatingIdealGraph_adj.mp h1).2
          have hKJ : Kv.1 * J = ⊥ := (annihilatingIdealGraph_adj.mp h2).2
          apply Kv.2.1
          rw [eq_bot_iff]
          intro k hk
          rw [Ideal.mem_bot]
          have hyk : y * k = 0 := by
            rw [← Ideal.mem_bot, ← hIK]
            exact Ideal.mul_mem_mul hyI hk
          have hkJ : k ∈ J := by
            rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul]
            exact mul_comm y k ▸ hyk
          have hkk : k * k ∈ Kv.1 * J := Ideal.mul_mem_mul hk hkJ
          rw [hKJ, Ideal.mem_bot] at hkk
          exact IsReduced.eq_zero k ⟨2, by rw [sq]; exact hkk⟩
        | cons _ _ =>
          simp only [SimpleGraph.Walk.length_cons] at hlen2'
          omega

/-- For a reduced ring `R` that is not an integral domain, completeness of `A_I(R)`, completeness
of `𝔸𝔾(R)`, and decomposability as a product of two fields are equivalent. -/
theorem annihilatorIdealGraph_eq_top_tfae_of_isReduced
    {R : Type u} [CommRing R] [Nontrivial R] (hnd : ¬ IsDomain R) [IsReduced R] :
    List.TFAE [
      annihilatorIdealGraph R = ⊤,
      annihilatingIdealGraph R = ⊤,
      ∃ (F₁ F₂ : Type u) (_ : CommRing F₁) (_ : CommRing F₂),
        IsField F₁ ∧ IsField F₂ ∧ Nonempty (R ≃+* F₁ × F₂)
    ] := by
  tfae_have 1 → 2 := by
    intro htop
    ext I J
    rw [SimpleGraph.top_adj, annihilatingIdealGraph_adj]
    refine ⟨fun h ↦ h.1, fun hIJ ↦ ⟨hIJ, ?_⟩⟩
    by_contra hmul
    have hadj := (annihilatorIdealGraph_adj_iff_not_le_of_isReduced (I := I) (J := J)).mp
      (htop ▸ (SimpleGraph.top_adj I J).mpr hIJ)
    have hKann : (I.1 * J.1).annihilator ≠ ⊥ := by
      intro hbot
      apply I.2.2
      rw [eq_bot_iff, ← hbot]
      exact Submodule.annihilator_mono Ideal.mul_le_left
    let K : AnnihilatingIdealVertex R := ⟨I.1 * J.1, hmul, hKann⟩
    have hKI : K ≠ I := fun h ↦ hadj.2 (Submodule.annihilator_mono (by
      have h1 : I.1 * J.1 = I.1 := congrArg Subtype.val h
      rw [← h1]
      exact Ideal.mul_le_right))
    have hadjKI := (annihilatorIdealGraph_adj_iff_not_le_of_isReduced (I := K) (J := I)).mp
      (htop ▸ (SimpleGraph.top_adj K I).mpr hKI)
    exact hadjKI.2 (Submodule.annihilator_mono Ideal.mul_le_left)
  tfae_have 2 → 1 := by
    intro htop
    apply top_unique
    rw [← htop]
    exact annihilatingIdealGraph_le_annihilatorIdealGraph
  tfae_have 2 ↔ 3 :=
    annihilatingIdealGraph_eq_top_iff_exists_ringEquiv_prod_fields hnd
  tfae_finish

/-- If `R` is a reduced ring with `3 ≤ |Min(R)|`, then `A_I(R) ≠ 𝔸𝔾(R)` and `gr(A_I(R)) = 3`. -/
theorem annihilatorIdealGraph_ne_and_egirth_eq_three_of_minimalPrimes
    {R : Type u} [CommRing R] [IsReduced R] (h3 : 3 ≤ ENat.card (minimalPrimes R)) :
    annihilatorIdealGraph R ≠ annihilatingIdealGraph R ∧
      (annihilatorIdealGraph R).egirth = 3 := by
  have hdiam : (annihilatingIdealGraph R).ediam = 3 :=
    annihilatingIdealGraph_ediam_eq_three_of_minimalPrimes h3
  have hne : annihilatorIdealGraph R ≠ annihilatingIdealGraph R := by
    intro heq
    have hnt : Nontrivial (AnnihilatingIdealVertex R) := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have h0 : (annihilatingIdealGraph R).ediam = 0 := SimpleGraph.ediam_eq_zero_of_subsingleton
      rw [h0] at hdiam
      exact absurd hdiam (by decide)
    have hcard : 2 ≤ ENat.card (AnnihilatingIdealVertex R) := by
      obtain ⟨u, v, huv⟩ := exists_pair_ne (AnnihilatingIdealVertex R)
      let f : Bool → AnnihilatingIdealVertex R := fun b ↦ if b then u else v
      have hf : Function.Injective f := by rintro ⟨⟩ ⟨⟩ h <;> simp [f, huv, huv.symm] at h ⊢
      have h2 : ENat.card Bool = 2 := by rw [ENat.card_eq_coe_fintype_card]; rfl
      exact h2.symm.trans_le (ENat.card_le_card_of_injective hf)
    have hle2 : (annihilatorIdealGraph R).ediam ≤ 2 := annihilatorIdealGraph_ediam_le_two hcard
    rw [heq, hdiam] at hle2
    exact absurd hle2 (by decide)
  exact ⟨hne, (annihilatorIdealGraph_egirth_eq_three_of_isReduced hne).1⟩

/-- In a reduced ring `R` with `|Min(R)| = 2`, the two minimal primes `p₁ ≠ p₂` satisfy
`p₁ ⊓ p₂ = ⊥`, `Ann_R(p₁) = p₂`, `Ann_R(p₂) = p₁`, and `p₁ ≠ ⊥`, `p₂ ≠ ⊥`. -/
theorem minimalPrimes_pair_structure {R : Type*} [CommRing R] [IsReduced R]
    (h2 : ENat.card (minimalPrimes R) = 2) :
    ∃ p₁ p₂ : Ideal R,
      p₁ ∈ minimalPrimes R ∧ p₂ ∈ minimalPrimes R ∧ p₁ ≠ p₂ ∧
      (∀ q ∈ minimalPrimes R, q = p₁ ∨ q = p₂) ∧
      p₁ ⊓ p₂ = ⊥ ∧ p₁.annihilator = p₂ ∧ p₂.annihilator = p₁ ∧
      p₁ ≠ ⊥ ∧ p₂ ≠ ⊥ := by
  have hfin : Finite (minimalPrimes R) := by
    rw [← ENat.card_lt_top, h2]
    exact Batteries.compareOfLessAndEq_eq_lt.mp rfl
  let : Fintype (minimalPrimes R) := Fintype.ofFinite (minimalPrimes R)
  have hncard : Fintype.card (minimalPrimes R) = 2 :=
    Nat.cast_injective (R := ℕ∞) (by rw [← ENat.card_eq_coe_fintype_card, h2]; rfl)
  have h1lt : 1 < Fintype.card (minimalPrimes R) := by rw [hncard]; decide
  obtain ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, hpne'⟩ := Fintype.one_lt_card_iff.mp h1lt
  have huniv' : ∀ x : minimalPrimes R, x = ⟨p₁, hp₁⟩ ∨ x = ⟨p₂, hp₂⟩ := by
    intro x
    by_contra! hne
    have h3 : 3 ≤ ({x, ⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩} : Finset (minimalPrimes R)).card := by
      rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_pair hpne']
    exact absurd (h3.trans (Finset.card_le_univ _)) (by omega)
  have hpne : p₁ ≠ p₂ := fun h ↦ hpne' (Subtype.ext h)
  have huniv : ∀ q ∈ minimalPrimes R, q = p₁ ∨ q = p₂ := fun q hq ↦ by
    rcases huniv' ⟨q, hq⟩ with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  have hinf : p₁ ⊓ p₂ = ⊥ := by
    apply le_antisymm _ bot_le
    rw [← sInf_minimalPrimes_eq_bot_of_isReduced (R := R), le_sInf_iff]
    intro q hq
    rcases huniv q hq with rfl | rfl
    · exact inf_le_left
    · exact inf_le_right
  have hann12 : p₁.annihilator = p₂ := by
    apply le_antisymm
    · intro x hx
      have hnle : ¬ (p₁ ≤ p₂) := fun hle ↦ hpne (le_antisymm hle (hp₂.2 hp₁.1 hle))
      rw [IsConcreteLE.not_le_iff_exists] at hnle
      obtain ⟨a, ha1, ha2⟩ := hnle
      rw [Submodule.mem_annihilator] at hx
      have hxa := hx a ha1
      rw [smul_eq_mul] at hxa
      have hmul : x * a ∈ p₂ := by rw [hxa]; exact p₂.zero_mem
      exact (hp₂.isPrime.mem_or_mem hmul).resolve_right ha2
    · intro x hx
      rw [Submodule.mem_annihilator]
      intro y hy
      rw [smul_eq_mul, ← Ideal.mem_bot, ← hinf, Ideal.mem_inf]
      exact ⟨p₁.mul_mem_left x hy, p₂.mul_mem_right y hx⟩
  have hann21 : p₂.annihilator = p₁ := by
    apply le_antisymm
    · intro x hx
      have hnle : ¬ (p₂ ≤ p₁) := fun hle ↦ hpne.symm (le_antisymm hle (hp₁.2 hp₂.1 hle))
      rw [IsConcreteLE.not_le_iff_exists] at hnle
      obtain ⟨a, ha2, ha1⟩ := hnle
      rw [Submodule.mem_annihilator] at hx
      have hxa := hx a ha2
      rw [smul_eq_mul] at hxa
      have hmul : x * a ∈ p₁ := by rw [hxa]; exact p₁.zero_mem
      exact (hp₁.isPrime.mem_or_mem hmul).resolve_right ha1
    · intro x hx
      rw [Submodule.mem_annihilator]
      intro y hy
      rw [smul_eq_mul, ← Ideal.mem_bot, ← hinf, Ideal.mem_inf]
      exact ⟨p₁.mul_mem_right y hx, p₂.mul_mem_left x hy⟩
  have hp1_0 : p₁ ≠ ⊥ := fun hbot ↦ by
    have htop : p₂ = ⊤ := by rw [← hann12, hbot, Submodule.annihilator_bot]
    exact hp₂.isPrime.ne_top htop
  have hp2_0 : p₂ ≠ ⊥ := fun hbot ↦ by
    have htop : p₁ = ⊤ := by rw [← hann21, hbot, Submodule.annihilator_bot]
    exact hp₁.isPrime.ne_top htop
  exact ⟨p₁, p₂, hp₁, hp₂, hpne, huniv, hinf, hann12, hann21, hp1_0, hp2_0⟩

/-- Partition of `𝔸(R)*` into two parts for minimal primes `p₁ ≠ p₂` with `p₁ ⊓ p₂ = ⊥` and
mutual annihilators `Ann_R(p₁) = p₂`, `Ann_R(p₂) = p₁`. -/
theorem vertex_trichotomy_of_pair {R : Type*} [CommRing R]
    {p₁ p₂ : Ideal R} (hp₁ : p₁ ∈ minimalPrimes R) (hp₂ : p₂ ∈ minimalPrimes R)
    (hinf : p₁ ⊓ p₂ = ⊥) (hann12 : p₁.annihilator = p₂) (hann21 : p₂.annihilator = p₁)
    (I : AnnihilatingIdealVertex R) :
    (I.1 ≤ p₁ ∧ ¬ I.1 ≤ p₂ ∧ I.1.annihilator = p₂) ∨
    (I.1 ≤ p₂ ∧ ¬ I.1 ≤ p₁ ∧ I.1.annihilator = p₁) := by
  have hmul_le : I.1 * I.1.annihilator ≤ p₁ :=
    (le_of_eq (ideal_mul_annihilator_eq_bot I.1)).trans bot_le
  rcases hp₁.isPrime.mul_le.mp hmul_le with hIp1 | hannp1
  · left
    have hnIp2 : ¬ I.1 ≤ p₂ := fun hle ↦ I.2.1 (eq_bot_iff.mpr (hinf ▸ le_inf hIp1 hle))
    refine ⟨hIp1, hnIp2, le_antisymm (fun x hx ↦ ?_) (hann12 ▸ Submodule.annihilator_mono hIp1)⟩
    obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff _).mp I.2.1
    have hap2 : a ∉ p₂ := fun hap2 ↦
      ha0 (Ideal.mem_bot.mp (hinf ▸ Ideal.mem_inf.mpr ⟨hIp1 haI, hap2⟩))
    rw [Submodule.mem_annihilator] at hx
    have hxa := hx a haI
    rw [smul_eq_mul] at hxa
    exact (hp₂.isPrime.mem_or_mem (by rw [hxa]; exact p₂.zero_mem)).resolve_right hap2
  · right
    have hIp2 : I.1 ≤ p₂ := by
      intro z hz
      obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp I.2.2
      have hyp2 : y ∉ p₂ := fun hyp2 ↦
        hy0 (Ideal.mem_bot.mp (hinf ▸ Ideal.mem_inf.mpr ⟨hannp1 hy, hyp2⟩))
      rw [Submodule.mem_annihilator] at hy
      have hyz := hy z hz
      rw [smul_eq_mul] at hyz
      exact (hp₂.isPrime.mem_or_mem (by rw [mul_comm, hyz]; exact p₂.zero_mem)).resolve_right hyp2
    have hnIp1 : ¬ I.1 ≤ p₁ := fun hle ↦ I.2.1 (eq_bot_iff.mpr (hinf ▸ le_inf hle hIp2))
    refine ⟨hIp2, hnIp1, le_antisymm (fun x hx ↦ ?_) (hann21 ▸ Submodule.annihilator_mono hIp2)⟩
    obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff _).mp I.2.1
    have hap1 : a ∉ p₁ := fun hap1 ↦
      ha0 (Ideal.mem_bot.mp (hinf ▸ Ideal.mem_inf.mpr ⟨hap1, hIp2 haI⟩))
    rw [Submodule.mem_annihilator] at hx
    have hxa := hx a haI
    rw [smul_eq_mul] at hxa
    exact (hp₁.isPrime.mem_or_mem (by rw [hxa]; exact p₁.zero_mem)).resolve_right hap1

private lemma graphs_eq_of_card_minimalPrimes_eq_two {R : Type u} [CommRing R] [IsReduced R]
    (h2 : ENat.card (minimalPrimes R) = 2) :
    annihilatorIdealGraph R = annihilatingIdealGraph R := by
  obtain ⟨p₁, p₂, hp₁, hp₂, _, _, hinf, hann12, hann21, _, _⟩ := minimalPrimes_pair_structure h2
  ext I J
  refine ⟨fun hadj ↦ ?_, fun hadj ↦ annihilatorIdealGraph_adj_of_annihilatingIdealGraph_adj hadj⟩
  have hne := hadj.ne
  have hadj' := (annihilatorIdealGraph_adj_iff_not_le_of_isReduced (I := I) (J := J)).mp hadj
  refine annihilatingIdealGraph_adj.mpr ⟨hne, ?_⟩
  have hinf' : p₂ ⊓ p₁ = ⊥ := (inf_comm p₂ p₁).trans hinf
  rcases vertex_trichotomy_of_pair hp₁ hp₂ hinf hann12 hann21 I with
    ⟨hIp1, _, hIann⟩ | ⟨hIp2, _, hIann⟩ <;>
    rcases vertex_trichotomy_of_pair hp₁ hp₂ hinf hann12 hann21 J with
    ⟨hJp1, _, hJann⟩ | ⟨hJp2, _, hJann⟩
  · exact absurd (by rw [hIann, hJann]) hadj'.1
  · exact eq_bot_iff.mpr (Ideal.mul_le_inf.trans (hinf ▸ inf_le_inf hIp1 hJp2))
  · exact eq_bot_iff.mpr (Ideal.mul_le_inf.trans (hinf' ▸ inf_le_inf hIp2 hJp1))
  · exact absurd (by rw [hIann, hJann]) hadj'.1

/-- For a reduced ring `R` that is not an integral domain, `A_I(R) = 𝔸𝔾(R)` iff `|Min(R)| = 2`. -/
theorem annihilatorIdealGraph_eq_annihilatingIdealGraph_iff_card_minimalPrimes_eq_two
    {R : Type u} [CommRing R] [Nontrivial R] (hnd : ¬ IsDomain R) [IsReduced R] :
    annihilatorIdealGraph R = annihilatingIdealGraph R ↔ ENat.card (minimalPrimes R) = 2 := by
  constructor
  · intro heq
    by_contra hne2
    have hge2 : 2 ≤ ENat.card (minimalPrimes R) := two_le_card_minimalPrimes_of_isReduced hnd
    have hge3 : 3 ≤ ENat.card (minimalPrimes R) := by
      rcases eq_or_ne (ENat.card (minimalPrimes R)) ⊤ with htop | hntop
      · rw [htop]; decide
      · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hntop
        rw [← hn] at hge2 hne2 ⊢
        have hn2 : 2 ≤ n := ENat.natCast_le_natCast.mp hge2
        have hnne : n ≠ 2 := fun h ↦ hne2 (by rw [h]; rfl)
        have hn3 : 3 ≤ n := by omega
        exact ENat.natCast_le_natCast.mpr hn3
    exact (annihilatorIdealGraph_ne_and_egirth_eq_three_of_minimalPrimes hge3).1 heq
  · exact graphs_eq_of_card_minimalPrimes_eq_two

end MinimalPrimesAndIdentical

end Papers.arxiv_1707_04697
