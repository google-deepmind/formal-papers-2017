module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Carlet, Sihem Mesnager,
   "Characterizations of o-polynomials by the Walsh transform", arXiv:1709.03765 (v1),
   https://arxiv.org/abs/1709.03765. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Projectivization.Subspace

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Projective Plane Arcs, Hyperovals, and o-Polynomials

Formalization of the finite projective geometry definitions and characterizations of
o-polynomials over $\mathbb{F}_{2^n}$ used in Carlet and Mesnager,
*Characterizations of o-polynomials by the Walsh transform* (`arXiv:1709.03765v1`).

## Main declarations

- `Papers.arxiv_1709_03765.Collinear` and `collinear_iff_det_eq_zero`: collinearity of three
  points in $PG(2, F)$ and its determinant criterion.
- `Papers.arxiv_1709_03765.IsArc`, `IsOval`, `IsHyperoval`, and `arc_ncard_le_two_pow_add_two`:
  $k$-arcs, ovals, hyperovals in $PG(2, \mathbb{F}_{2^n})$, and the upper bound $k \le 2^n + 2$.
- `Papers.arxiv_1709_03765.fundamentalQuadrangle`, `oPolynomialSet`, `oPolynomialSet_ncard`,
  and `fundamentalQuadrangle_subset_oPolynomialSet_iff`: canonical hyperoval point sets.
- `Papers.arxiv_1709_03765.IsOPolynomial`, `IsOPolynomialPoly`, and `diffQuotientZero`:
  o-polynomials and their difference quotients $G_s$.
- `Papers.arxiv_1709_03765.hirschfeld_oPolynomial_iff` and `hirschfeld_oPolynomialPoly_iff`:
  Hirschfeld's permutation characterization of o-polynomials.
- `Papers.arxiv_1709_03765.oPolynomial_iff_forall_two_or_zero_solutions`: equivalence between
  o-polynomials and equations $G(x) + b x = a$ having $0$ or $2$ solutions for all $b \ne 0$.
- `Papers.arxiv_1709_03765.isOPolynomial_sq`, `isOPolynomial_sq_galoisField`, and
  `not_isOPolynomial_zero`: canonical Frobenius example and non-example.

## Source correspondence

- Section 1 (Theorem 1.1): collinearity, $k$-arcs, ovals, hyperovals,
  fundamental quadrangle, hyperoval representation $\mathcal{O}$, and Hirschfeld's theorem.
- Section 3: characterization via $0$ or $2$ solutions of $F(x) + b x = a$ ($b \ne 0$).
-/

public section

namespace Papers.arxiv_1709_03765

open Polynomial
open scoped CharTwo LinearAlgebra.Projectivization

section Collinearity

variable {F : Type*} [Field F]

/-- Three points in the projective plane $PG(2, F)$ are collinear if there exists a
$2$-dimensional vector subspace of $F^3$ whose projectivization contains all three points. -/
@[expose] def Collinear (p₁ p₂ p₃ : Projectivization F (Fin 3 → F)) : Prop :=
  ∃ L : Submodule F (Fin 3 → F), Module.finrank F L = 2 ∧
    p₁ ∈ L.projectivization ∧ p₂ ∈ L.projectivization ∧ p₃ ∈ L.projectivization

/-- Unfolding lemma for `Collinear`. -/
theorem collinear_def (p₁ p₂ p₃ : Projectivization F (Fin 3 → F)) :
    Collinear p₁ p₂ p₃ ↔
      ∃ L : Submodule F (Fin 3 → F), Module.finrank F L = 2 ∧
        p₁ ∈ L.projectivization ∧ p₂ ∈ L.projectivization ∧ p₃ ∈ L.projectivization :=
  Iff.rfl

/-- Collinearity is symmetric in its first two arguments. -/
theorem collinear_comm_left (p₁ p₂ p₃ : Projectivization F (Fin 3 → F)) :
    Collinear p₁ p₂ p₃ ↔ Collinear p₂ p₁ p₃ := by
  simp only [collinear_def]
  tauto

/-- Collinearity is symmetric in its last two arguments. -/
theorem collinear_comm_right (p₁ p₂ p₃ : Projectivization F (Fin 3 → F)) :
    Collinear p₁ p₂ p₃ ↔ Collinear p₁ p₃ p₂ := by
  simp only [collinear_def]
  tauto

/-- Three points in $PG(2, F)$ represented by nonzero vectors $v_1, v_2, v_3 \in F^3$ are
collinear if and only if the $3 \times 3$ matrix with rows $v_1, v_2, v_3$ has determinant $0$. -/
theorem collinear_iff_det_eq_zero {v₁ v₂ v₃ : Fin 3 → F}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hv₃ : v₃ ≠ 0) :
    Collinear (Projectivization.mk F v₁ hv₁) (Projectivization.mk F v₂ hv₂)
      (Projectivization.mk F v₃ hv₃) ↔ Matrix.det ![v₁, v₂, v₃] = 0 := by
  rw [collinear_def]
  constructor
  · rintro ⟨L, hL, hp₁, hp₂, hp₃⟩
    rw [Submodule.mk_mem_projectivization_iff] at hp₁ hp₂ hp₃
    apply Matrix.det_eq_zero_of_not_linearIndependent_rows
    intro hli
    have hspan : Submodule.span F (Set.range ![v₁, v₂, v₃]) ≤ L := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> assumption
    have hfin := Submodule.finrank_mono hspan
    change LinearIndependent F ![v₁, v₂, v₃] at hli
    rw [finrank_span_eq_card hli, Fintype.card_fin, hL] at hfin
    omega
  · intro hdet
    let S := Submodule.span F (Set.range ![v₁, v₂, v₃])
    have hv₁S : v₁ ∈ S := Submodule.subset_span ⟨0, rfl⟩
    have hv₂S : v₂ ∈ S := Submodule.subset_span ⟨1, rfl⟩
    have hv₃S : v₃ ∈ S := Submodule.subset_span ⟨2, rfl⟩
    have hSlt3 : Module.finrank F S < 3 := by
      by_contra hge
      have hle : Module.finrank F S ≤ 3 := by simpa using Submodule.finrank_le S
      have htop : S = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using (by omega : _ = 3))
      have hli : LinearIndependent F ![v₁, v₂, v₃] :=
        linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge (by simp)
      have hunit : IsUnit ((Pi.basisFun F (Fin 3)).det ![v₁, v₂, v₃]) :=
        (Pi.basisFun F (Fin 3)).is_basis_iff_det.mp ⟨hli, htop⟩
      rw [Pi.basisFun_det_apply] at hunit
      exact hunit.ne_zero hdet
    have hSpos : 0 < Module.finrank F S := by
      have : Nontrivial S := ⟨⟨⟨v₁, hv₁S⟩, 0, Subtype.coe_ne_coe.mp hv₁⟩⟩
      exact Module.finrank_pos
    rcases Nat.lt_succ_iff_lt_or_eq.mp hSlt3 with hS1 | hS2
    · have hS1' : Module.finrank F S = 1 := by omega
      have hne_top : S ≠ ⊤ := fun htop ↦ by
        have htop_fin := finrank_top F (Fin 3 → F)
        rw [← htop, hS1', Module.finrank_pi, Fintype.card_fin] at htop_fin
        omega
      obtain ⟨w, hw⟩ : ∃ w : Fin 3 → F, w ∉ S := by
        by_contra hall; push Not at hall; exact hne_top (Submodule.eq_top_iff'.mpr hall)
      refine ⟨S ⊔ (F ∙ w), ?_, ?_, ?_, ?_⟩
      · have hdisj : Disjoint S (F ∙ w) :=
          Submodule.disjoint_span_singleton.mpr fun hwS ↦ absurd hwS hw
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq S (F ∙ w)
        rw [hdisj.eq_bot, finrank_bot F (Fin 3 → F), add_zero, hS1',
          finrank_span_singleton (fun hw0 : w = 0 ↦ hw (hw0 ▸ S.zero_mem))] at hsum
        exact hsum
      all_goals rw [Submodule.mk_mem_projectivization_iff]; exact Submodule.mem_sup_left ‹_›
    · refine ⟨S, hS2, ?_, ?_, ?_⟩
      all_goals rwa [Submodule.mk_mem_projectivization_iff]

end Collinearity

section ArcsAndHyperovals

/-- A $k$-arc in $PG(2, F)$ is a set of $k$ points such that no three distinct points in the set
are collinear. -/
@[expose] def IsArc {F : Type*} [Field F] (k : ℕ)
    (S : Set (Projectivization F (Fin 3 → F))) : Prop :=
  S.ncard = k ∧
    ∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ p₃ ∈ S,
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → ¬ Collinear p₁ p₂ p₃

/-- Unfolding lemma for `IsArc`. -/
theorem isArc_def {F : Type*} [Field F] (k : ℕ)
    (S : Set (Projectivization F (Fin 3 → F))) :
    IsArc k S ↔
      S.ncard = k ∧
        ∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ p₃ ∈ S,
          p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → ¬ Collinear p₁ p₂ p₃ :=
  Iff.rfl

/-- An oval in $PG(2, \mathbb{F}_{2^n})$ is a $(2^n + 1)$-arc. -/
@[expose] def IsOval {F : Type*} [Field F] (n : ℕ)
    (S : Set (Projectivization F (Fin 3 → F))) : Prop :=
  IsArc (2 ^ n + 1) S

/-- Unfolding lemma for `IsOval`. -/
theorem isOval_def {F : Type*} [Field F] (n : ℕ)
    (S : Set (Projectivization F (Fin 3 → F))) :
    IsOval n S ↔ IsArc (2 ^ n + 1) S :=
  Iff.rfl

/-- A hyperoval in $PG(2, \mathbb{F}_{2^n})$ is a $(2^n + 2)$-arc. -/
@[expose] def IsHyperoval {F : Type*} [Field F] (n : ℕ)
    (S : Set (Projectivization F (Fin 3 → F))) : Prop :=
  IsArc (2 ^ n + 2) S

/-- Unfolding lemma for `IsHyperoval`. -/
theorem isHyperoval_def {F : Type*} [Field F] (n : ℕ)
    (S : Set (Projectivization F (Fin 3 → F))) :
    IsHyperoval n S ↔ IsArc (2 ^ n + 2) S :=
  Iff.rfl

private lemma finrank_sup_eq_two_of_ne {F : Type*} [Field F]
    {p q : Projectivization F (Fin 3 → F)} (hpq : p ≠ q) :
    Module.finrank F ↥(p.submodule ⊔ q.submodule) = 2 := by
  let sp : Submodule F (Fin 3 → F) := p.submodule
  let sq : Submodule F (Fin 3 → F) := q.submodule
  have hdisj : Disjoint sp sq := by
    rw [Submodule.disjoint_def]
    intro v hvp hvq
    by_contra hv0
    have heqp : Projectivization.mk F v hv0 = p := Projectivization.submodule_injective
      (by rw [Projectivization.submodule_mk]
          exact Submodule.eq_of_le_of_finrank_eq
            ((Submodule.span_singleton_le_iff_mem v sp).mpr hvp)
            (by rw [finrank_span_singleton hv0, p.finrank_submodule]))
    have heqq : Projectivization.mk F v hv0 = q := Projectivization.submodule_injective
      (by rw [Projectivization.submodule_mk]
          exact Submodule.eq_of_le_of_finrank_eq
            ((Submodule.span_singleton_le_iff_mem v sq).mpr hvq)
            (by rw [finrank_span_singleton hv0, q.finrank_submodule]))
    exact hpq (heqp.symm.trans heqq)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq sp sq
  rw [hdisj.eq_bot, finrank_bot F (Fin 3 → F), add_zero,
    p.finrank_submodule, q.finrank_submodule] at hsum
  exact hsum

/-- Any $k$-arc in $PG(2, F)$ over a finite field $F$ with $|F| = 2^n$ satisfies
$k \le 2^n + 2$. -/
theorem arc_ncard_le_two_pow_add_two {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hF : Fintype.card F = 2 ^ n)
    {S : Set (Projectivization F (Fin 3 → F))} (hS : IsArc k S) :
    k ≤ 2 ^ n + 2 := by
  classical
  rcases eq_or_ne k 0 with rfl | hk0
  · omega
  obtain ⟨p₀, hp₀⟩ := Set.nonempty_of_ncard_ne_zero (hS.1.symm ▸ hk0)
  let sp₀ : Submodule F (Fin 3 → F) := p₀.submodule
  let Q := (Fin 3 → F) ⧸ sp₀
  have hQfin : Module.finrank F Q = 2 := by
    have hq := Submodule.finrank_quotient_add_finrank sp₀
    rw [p₀.finrank_submodule, Module.finrank_pi F, Fintype.card_fin] at hq
    change Module.finrank F ((Fin 3 → F) ⧸ sp₀) = 2
    omega
  have hline_dim : ∀ p : Projectivization F (Fin 3 → F), p ≠ p₀ →
      Module.finrank F ↥((sp₀ ⊔ p.submodule).map (Submodule.mkQ sp₀)) = 1 := by
    intro p hp
    let sp : Submodule F (Fin 3 → F) := p.submodule
    have hsup2 : Module.finrank F ↥(sp₀ ⊔ sp) = 2 := finrank_sup_eq_two_of_ne hp.symm
    have hker : LinearMap.ker (Submodule.mkQ sp₀) ⊓ (sp₀ ⊔ sp) = sp₀ := by
      rw [Submodule.ker_mkQ]; exact inf_of_le_left le_sup_left
    have hrange := LinearMap.finrank_range_add_finrank_ker
      ((Submodule.mkQ sp₀).domRestrict (sp₀ ⊔ sp))
    have hker2 : LinearMap.ker ((Submodule.mkQ sp₀).domRestrict (sp₀ ⊔ sp)) =
        (LinearMap.ker (Submodule.mkQ sp₀) ⊓ (sp₀ ⊔ sp)).comap (sp₀ ⊔ sp).subtype := by
      ext ⟨x, hx⟩; simp
    rw [hker2, hker, (Submodule.comapSubtypeEquivOfLe le_sup_left).finrank_eq,
      p₀.finrank_submodule] at hrange
    have hr_eq : LinearMap.range ((Submodule.mkQ sp₀).domRestrict (sp₀ ⊔ sp)) =
        (sp₀ ⊔ sp).map (Submodule.mkQ sp₀) := by ext y; simp
    rw [hr_eq, hsup2] at hrange
    change Module.finrank F ↥((sp₀ ⊔ sp).map (Submodule.mkQ sp₀)) = 1
    omega
  let φ : {p : Projectivization F (Fin 3 → F) // p ∈ S \ {p₀}} → Projectivization F Q :=
    fun p ↦ Projectivization.mk''
      ((sp₀ ⊔ p.1.submodule).map (Submodule.mkQ sp₀)) (hline_dim p.1 p.2.2)
  have hφ_inj : Function.Injective φ := by
    intro ⟨p, hpS, hpne⟩ ⟨q, hqS, hqne⟩ hpq
    ext
    have hsub_eq := congrArg Projectivization.submodule hpq
    simp only [φ, Projectivization.submodule_mk''] at hsub_eq
    have hcomap := congrArg (Submodule.comap (Submodule.mkQ sp₀)) hsub_eq
    rw [Submodule.comap_map_eq, Submodule.comap_map_eq, Submodule.ker_mkQ,
      sup_of_le_left le_sup_left, sup_of_le_left le_sup_left] at hcomap
    by_contra hpq_ne
    have hcol : Collinear p₀ p q := by
      refine ⟨sp₀ ⊔ p.submodule, finrank_sup_eq_two_of_ne (Ne.symm hpne), ?_, ?_, ?_⟩
      · exact (Submodule.mem_projectivization_iff_submodule_le _ _).mpr le_sup_left
      · exact (Submodule.mem_projectivization_iff_submodule_le _ _).mpr le_sup_right
      · rw [Submodule.mem_projectivization_iff_submodule_le, hcomap]; exact le_sup_right
    exact hS.2 p₀ hp₀ p hpS q hqS (Ne.symm hpne) (Ne.symm hqne) hpq_ne hcol
  have hcard_diff : (S \ {p₀}).ncard ≤ Fintype.card F + 1 := by
    have hle := Nat.card_le_card_of_injective φ hφ_inj
    rw [Projectivization.card_of_finrank_two F Q hQfin, Nat.card_eq_fintype_card (α := F)] at hle
    rwa [Set.ncard_def]
  have hS_eq : S = insert p₀ (S \ {p₀}) :=
    (Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hp₀)).symm
  rw [← hS.1, hS_eq, Set.ncard_insert_of_notMem (fun h : p₀ ∈ S \ {p₀} ↦ h.2 rfl)]
  omega

end ArcsAndHyperovals

section HyperovalSet

variable (F : Type*) [Field F]

/-- The projective point $[1 : 0 : 0] \in PG(2, F)$. -/
@[expose] def pt100 : Projectivization F (Fin 3 → F) :=
  Projectivization.mk F ![1, 0, 0] (by simp)

/-- The projective point $[0 : 1 : 0] \in PG(2, F)$. -/
@[expose] def pt010 : Projectivization F (Fin 3 → F) :=
  Projectivization.mk F ![0, 1, 0] (by simp)

/-- The projective point $[0 : 0 : 1] \in PG(2, F)$. -/
@[expose] def pt001 : Projectivization F (Fin 3 → F) :=
  Projectivization.mk F ![0, 0, 1] (by simp)

/-- The projective point $[1 : 1 : 1] \in PG(2, F)$. -/
@[expose] def pt111 : Projectivization F (Fin 3 → F) :=
  Projectivization.mk F ![1, 1, 1] (by simp)

/-- The fundamental quadrangle $\{[1,0,0], [0,1,0], [0,0,1], [1,1,1]\}$ in $PG(2, F)$. -/
@[expose] def fundamentalQuadrangle : Set (Projectivization F (Fin 3 → F)) :=
  {pt100 F, pt010 F, pt001 F, pt111 F}

/-- Unfolding lemma for `fundamentalQuadrangle`. -/
theorem fundamentalQuadrangle_def :
    fundamentalQuadrangle F = {pt100 F, pt010 F, pt001 F, pt111 F} :=
  rfl

variable {F}

/-- The affine projective point $[1 : t : G(t)] \in PG(2, F)$ associated to $t \in F$. -/
@[expose] def affinePt (G : F → F) (t : F) : Projectivization F (Fin 3 → F) :=
  Projectivization.mk F ![1, t, G t] (by simp)

/-- Unfolding lemma for `affinePt`. -/
theorem affinePt_def (G : F → F) (t : F) :
    affinePt G t = Projectivization.mk F ![1, t, G t] (by simp) :=
  rfl

/-- The point set $\mathcal{O}(G) = \{[1, t, G(t)] : t \in F\} \cup \{[0, 1, 0], [0, 0, 1]\}$
in $PG(2, F)$ associated to a function $G : F \to F$. -/
@[expose] def oPolynomialSet (G : F → F) : Set (Projectivization F (Fin 3 → F)) :=
  Set.range (affinePt G) ∪ {pt010 F, pt001 F}

/-- Unfolding lemma for `oPolynomialSet`. -/
theorem oPolynomialSet_def (G : F → F) :
    oPolynomialSet G = Set.range (affinePt G) ∪ {pt010 F, pt001 F} :=
  rfl

/-- Membership characterization for `oPolynomialSet`. -/
@[simp]
theorem mem_oPolynomialSet_iff (G : F → F) (p : Projectivization F (Fin 3 → F)) :
    p ∈ oPolynomialSet G ↔ (∃ t : F, affinePt G t = p) ∨ p = pt010 F ∨ p = pt001 F := by
  rw [oPolynomialSet_def, Set.mem_union, Set.mem_range, Set.mem_insert_iff,
    Set.mem_singleton_iff]

private lemma affinePt_injective (G : F → F) : Function.Injective (affinePt G) := by
  intro t₁ t₂ h
  simp only [affinePt_def, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have h0 : a * 1 = 1 := congrFun ha 0
  have h1 : a * t₂ = t₁ := congrFun ha 1
  rw [mul_one] at h0; subst h0; simpa using h1.symm

private lemma affinePt_ne_pt010 (G : F → F) (t : F) : affinePt G t ≠ pt010 F := by
  simp only [affinePt_def, pt010, ne_eq, Projectivization.mk_eq_mk_iff']
  rintro ⟨a, ha⟩; have h0 : a * 0 = 1 := congrFun ha 0; simp at h0

private lemma affinePt_ne_pt001 (G : F → F) (t : F) : affinePt G t ≠ pt001 F := by
  simp only [affinePt_def, pt001, ne_eq, Projectivization.mk_eq_mk_iff']
  rintro ⟨a, ha⟩; have h0 : a * 0 = 1 := congrFun ha 0; simp at h0

private lemma pt010_ne_pt001 : pt010 F ≠ pt001 F := by
  simp only [pt010, pt001, ne_eq, Projectivization.mk_eq_mk_iff']
  rintro ⟨a, ha⟩; have h1 : a * 0 = 1 := congrFun ha 1; simp at h1

private lemma pt100_ne_pt010 : pt100 F ≠ pt010 F := by
  simpa [affinePt_def, pt100] using affinePt_ne_pt010 (fun _ : F ↦ (0 : F)) 0

private lemma pt100_ne_pt001 : pt100 F ≠ pt001 F := by
  simpa [affinePt_def, pt100] using affinePt_ne_pt001 (fun _ : F ↦ (0 : F)) 0

private lemma pt111_ne_pt010 : pt111 F ≠ pt010 F := by
  simpa [affinePt_def, pt111] using affinePt_ne_pt010 (fun _ : F ↦ (1 : F)) 1

private lemma pt111_ne_pt001 : pt111 F ≠ pt001 F := by
  simpa [affinePt_def, pt111] using affinePt_ne_pt001 (fun _ : F ↦ (1 : F)) 1

/-- When $|F| = 2^n$, the point set $\mathcal{O}(G)$ has cardinality $2^n + 2$. -/
theorem oPolynomialSet_ncard [Fintype F] {n : ℕ} (hF : Fintype.card F = 2 ^ n) (G : F → F) :
    (oPolynomialSet G).ncard = 2 ^ n + 2 := by
  have hdisj : Disjoint (Set.range (affinePt G)) {pt010 F, pt001 F} := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ (h | h)
    · exact affinePt_ne_pt010 G t h
    · exact affinePt_ne_pt001 G t h
  rw [oPolynomialSet_def, Set.ncard_union_eq hdisj,
    Set.ncard_range_of_injective (affinePt_injective G), Nat.card_eq_fintype_card, hF,
    Set.ncard_pair (pt010_ne_pt001 (F := F))]

/-- The point set $\mathcal{O}(G)$ contains the fundamental quadrangle if and only if
$G(0) = 0$ and $G(1) = 1$. -/
theorem fundamentalQuadrangle_subset_oPolynomialSet_iff (G : F → F) :
    fundamentalQuadrangle F ⊆ oPolynomialSet G ↔ G 0 = 0 ∧ G 1 = 1 := by
  rw [fundamentalQuadrangle_def]
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff, mem_oPolynomialSet_iff,
    pt100_ne_pt010, pt100_ne_pt001, pt111_ne_pt010, pt111_ne_pt001, or_false, true_or,
    or_true]
  constructor
  · rintro ⟨⟨t₀, ht₀⟩, -, -, ⟨t₁, ht₁⟩⟩
    simp only [affinePt_def, pt100, pt111, Projectivization.mk_eq_mk_iff'] at ht₀ ht₁
    obtain ⟨a₀, ha₀⟩ := ht₀
    obtain ⟨a₁, ha₁⟩ := ht₁
    have ha₀0 : a₀ * 1 = 1 := congrFun ha₀ 0
    have ha₀1 : a₀ * 0 = t₀ := congrFun ha₀ 1
    have ha₀2 : a₀ * 0 = G t₀ := congrFun ha₀ 2
    have ha₁0 : a₁ * 1 = 1 := congrFun ha₁ 0
    have ha₁1 : a₁ * 1 = t₁ := congrFun ha₁ 1
    have ha₁2 : a₁ * 1 = G t₁ := congrFun ha₁ 2
    simp only [mul_one, mul_zero] at ha₀0 ha₀1 ha₀2 ha₁0 ha₁1 ha₁2
    subst a₀ a₁ t₀ t₁
    exact ⟨ha₀2.symm, ha₁2.symm⟩
  · rintro ⟨hG0, hG1⟩
    refine ⟨⟨0, ?_⟩, trivial, trivial, ⟨1, ?_⟩⟩
    · simp [affinePt_def, pt100, hG0]
    · simp [affinePt_def, pt111, hG1]

end HyperovalSet

section OPolynomials

/-- A function $G : F \to F$ over a finite field $F$ with $|F| = 2^n$ is an o-polynomial if
$\mathcal{O}(G)$ is a hyperoval in $PG(2, F)$. -/
@[expose] def IsOPolynomial {F : Type*} [Field F] [Fintype F]
    (n : ℕ) (G : F → F) : Prop :=
  Fintype.card F = 2 ^ n ∧ IsHyperoval n (oPolynomialSet G)

/-- Unfolding lemma for `IsOPolynomial`. -/
theorem isOPolynomial_def {F : Type*} [Field F] [Fintype F]
    (n : ℕ) (G : F → F) :
    IsOPolynomial n G ↔ Fintype.card F = 2 ^ n ∧ IsHyperoval n (oPolynomialSet G) :=
  Iff.rfl

/-- A polynomial $G \in F[X]$ over a finite field $F$ with $|F| = 2^n$ is an o-polynomial if
its evaluation function $t \mapsto G(t)$ satisfies `IsOPolynomial n`. -/
@[expose] def IsOPolynomialPoly {F : Type*} [Field F] [Fintype F]
    (n : ℕ) (G : F[X]) : Prop :=
  IsOPolynomial n (fun t ↦ G.eval t)

/-- Unfolding lemma for `IsOPolynomialPoly`. -/
theorem isOPolynomialPoly_def {F : Type*} [Field F] [Fintype F]
    (n : ℕ) (G : F[X]) :
    IsOPolynomialPoly n G ↔ IsOPolynomial n (fun t ↦ G.eval t) :=
  Iff.rfl

/-- The difference quotient $G_s(t)$ of $G : F \to F$ at $s \in F$, defined by
$G_s(t) = (G(t + s) + G(s)) / t$ for $t \ne 0$ and $G_s(0) = 0$. -/
@[expose] def diffQuotientZero {F : Type*} [Field F] [DecidableEq F]
    (G : F → F) (s t : F) : F :=
  if t = 0 then 0 else (G (t + s) + G s) / t

/-- Unfolding lemma for `diffQuotientZero`. -/
theorem diffQuotientZero_def {F : Type*} [Field F] [DecidableEq F]
    (G : F → F) (s t : F) :
    diffQuotientZero G s t = if t = 0 then 0 else (G (t + s) + G s) / t :=
  rfl

/-- Evaluation of `diffQuotientZero` at $0$. -/
@[simp]
theorem diffQuotientZero_zero {F : Type*} [Field F] [DecidableEq F]
    (G : F → F) (s : F) :
    diffQuotientZero G s 0 = 0 :=
  ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

/-- Evaluation of `diffQuotientZero` at a nonzero argument $t \ne 0$. -/
theorem diffQuotientZero_of_ne_zero {F : Type*} [Field F] [DecidableEq F]
    (G : F → F) (s : F) {t : F} (ht : t ≠ 0) :
    diffQuotientZero G s t = (G (t + s) + G s) / t :=
  ite_eq_right_iff.mpr fun h ↦ (ht h).elim

private lemma det_fin_three_rows {F : Type*} [CommRing F] (r₀ r₁ r₂ : Fin 3 → F) :
    Matrix.det ![r₀, r₁, r₂] =
      r₀ 0 * r₁ 1 * r₂ 2 - r₀ 0 * r₁ 2 * r₂ 1 - r₀ 1 * r₁ 0 * r₂ 2 +
      r₀ 1 * r₁ 2 * r₂ 0 + r₀ 2 * r₁ 0 * r₂ 1 - r₀ 2 * r₁ 1 * r₂ 0 :=
  Matrix.det_fin_three (Matrix.of ![r₀, r₁, r₂])

private lemma not_collinear_affine_pt010_pt001 {F : Type*} [Field F] (G : F → F) (t : F) :
    ¬ Collinear (affinePt G t) (pt010 F) (pt001 F) := by
  rw [affinePt_def, pt010, pt001, collinear_iff_det_eq_zero, det_fin_three_rows]
  simp

private lemma not_collinear_affine_affine_pt001 {F : Type*} [Field F] [CharP F 2]
    (G : F → F) {t₁ t₂ : F} (ht : t₁ ≠ t₂) :
    ¬ Collinear (affinePt G t₁) (affinePt G t₂) (pt001 F) := by
  rw [affinePt_def, affinePt_def, pt001, collinear_iff_det_eq_zero, det_fin_three_rows]
  simp [CharTwo.sub_eq_add, CharTwo.add_eq_zero, eq_comm, ht]

private lemma collinear_affine_affine_pt010_iff {F : Type*} [Field F] [CharP F 2]
    (G : F → F) (t₁ t₂ : F) :
    Collinear (affinePt G t₁) (affinePt G t₂) (pt010 F) ↔ G t₁ = G t₂ := by
  rw [affinePt_def, affinePt_def, pt010, collinear_iff_det_eq_zero, det_fin_three_rows]
  simp [CharTwo.sub_eq_add, CharTwo.add_eq_zero, eq_comm]

private lemma collinear_affine_triple_iff {F : Type*} [Field F] [CharP F 2]
    (G : F → F) (t₁ t₂ t₃ : F) :
    Collinear (affinePt G t₁) (affinePt G t₂) (affinePt G t₃) ↔
      (G t₂ + G t₁) * (t₃ + t₁) = (G t₃ + G t₁) * (t₂ + t₁) := by
  rw [affinePt_def, affinePt_def, affinePt_def, collinear_iff_det_eq_zero, det_fin_three_rows]
  have hdet : ![1, t₁, G t₁] 0 * ![1, t₂, G t₂] 1 * ![1, t₃, G t₃] 2 -
      ![1, t₁, G t₁] 0 * ![1, t₂, G t₂] 2 * ![1, t₃, G t₃] 1 -
      ![1, t₁, G t₁] 1 * ![1, t₂, G t₂] 0 * ![1, t₃, G t₃] 2 +
      ![1, t₁, G t₁] 1 * ![1, t₂, G t₂] 2 * ![1, t₃, G t₃] 0 +
      ![1, t₁, G t₁] 2 * ![1, t₂, G t₂] 0 * ![1, t₃, G t₃] 1 -
      ![1, t₁, G t₁] 2 * ![1, t₂, G t₂] 1 * ![1, t₃, G t₃] 0 =
      (G t₂ + G t₁) * (t₃ + t₁) + (G t₃ + G t₁) * (t₂ + t₁) := by
    simp [CharTwo.sub_eq_add]
    ring_nf
    simp
  rw [hdet, CharTwo.add_eq_zero]

/-- Hirschfeld's characterization of o-polynomials: a function $G : F \to F$ over a finite
field $F$ of characteristic $2$ with $|F| = 2^n$ is an o-polynomial if and only if $G$ is
bijective and for every $s \in F$, the difference quotient $G_s$ is bijective. -/
theorem hirschfeld_oPolynomial_iff {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [DecidableEq F] {n : ℕ} (hF : Fintype.card F = 2 ^ n) (G : F → F) :
    IsOPolynomial n G ↔
      Function.Bijective G ∧ ∀ s : F, Function.Bijective (diffQuotientZero G s) := by
  rw [isOPolynomial_def, isHyperoval_def, isArc_def, oPolynomialSet_ncard hF G,
    ← Finite.injective_iff_bijective]
  simp_rw [← Finite.injective_iff_bijective]
  simp only [hF, true_and]
  constructor
  · intro harc
    have hGinj : Function.Injective G := by
      intro t₁ t₂ hGt
      by_contra htne
      exact harc _ ((mem_oPolynomialSet_iff G _).mpr (.inl ⟨t₁, rfl⟩))
        _ ((mem_oPolynomialSet_iff G _).mpr (.inl ⟨t₂, rfl⟩))
        _ ((mem_oPolynomialSet_iff G _).mpr (.inr (.inl rfl)))
        ((affinePt_injective G).ne htne) (affinePt_ne_pt010 G t₁) (affinePt_ne_pt010 G t₂)
        ((collinear_affine_affine_pt010_iff G t₁ t₂).mpr hGt)
    refine ⟨hGinj, fun s u₁ u₂ hu ↦ ?_⟩
    by_contra hune
    rcases eq_or_ne u₁ 0 with rfl | hu₁0
    · rw [diffQuotientZero_zero, diffQuotientZero_of_ne_zero G s (Ne.symm hune),
        eq_comm, div_eq_zero_iff, CharTwo.add_eq_zero] at hu
      rcases hu with hGeq | hu₂0
      · exact Ne.symm hune (add_eq_right.mp (hGinj hGeq))
      · exact Ne.symm hune hu₂0
    · rcases eq_or_ne u₂ 0 with rfl | hu₂0
      · rw [diffQuotientZero_of_ne_zero G s hu₁0, diffQuotientZero_zero,
          div_eq_zero_iff, CharTwo.add_eq_zero] at hu
        rcases hu with hGeq | hu₁0'
        · exact hu₁0 (add_eq_right.mp (hGinj hGeq))
        · exact hu₁0 hu₁0'
      · rw [diffQuotientZero_of_ne_zero G s hu₁0, diffQuotientZero_of_ne_zero G s hu₂0,
          div_eq_div_iff hu₁0 hu₂0] at hu
        have h12 : s ≠ u₁ + s := fun h ↦ hu₁0 (add_eq_right.mp h.symm)
        have h13 : s ≠ u₂ + s := fun h ↦ hu₂0 (add_eq_right.mp h.symm)
        have h23 : u₁ + s ≠ u₂ + s := fun h ↦ hune (add_right_cancel h)
        have hcol : Collinear (affinePt G s) (affinePt G (u₁ + s)) (affinePt G (u₂ + s)) := by
          rw [collinear_affine_triple_iff]
          simpa [add_assoc, CharTwo.add_self_eq_zero] using hu
        refine harc (affinePt G s) ((mem_oPolynomialSet_iff G _).mpr (.inl ⟨s, rfl⟩))
          (affinePt G (u₁ + s)) ((mem_oPolynomialSet_iff G _).mpr (.inl ⟨u₁ + s, rfl⟩))
          (affinePt G (u₂ + s)) ((mem_oPolynomialSet_iff G _).mpr (.inl ⟨u₂ + s, rfl⟩))
          ((affinePt_injective G).ne h12) ((affinePt_injective G).ne h13)
          ((affinePt_injective G).ne h23) hcol
  · rintro ⟨hGinj, hGsinj⟩ p₁ hp₁ p₂ hp₂ p₃ hp₃ hp12 hp13 hp23 hcol
    rw [mem_oPolynomialSet_iff] at hp₁ hp₂ hp₃
    have hpt010_001 : ∀ t : F, ¬ Collinear (affinePt G t) (pt010 F) (pt001 F) :=
      not_collinear_affine_pt010_pt001 G
    have haff_010 : ∀ t₁ t₂ : F, t₁ ≠ t₂ →
        ¬ Collinear (affinePt G t₁) (affinePt G t₂) (pt010 F) :=
      fun t₁ t₂ ht h ↦ ht (hGinj ((collinear_affine_affine_pt010_iff G t₁ t₂).mp h))
    have haff_001 : ∀ t₁ t₂ : F, t₁ ≠ t₂ →
        ¬ Collinear (affinePt G t₁) (affinePt G t₂) (pt001 F) :=
      fun t₁ t₂ ht ↦ not_collinear_affine_affine_pt001 G ht
    have haff_3 : ∀ t₁ t₂ t₃ : F, t₁ ≠ t₂ → t₁ ≠ t₃ → t₂ ≠ t₃ →
        ¬ Collinear (affinePt G t₁) (affinePt G t₂) (affinePt G t₃) := by
      intro t₁ t₂ t₃ h12 h13 h23 h
      rw [collinear_affine_triple_iff] at h
      have hu₁ : t₂ + t₁ ≠ 0 := fun h0 ↦ h12 (CharTwo.add_eq_zero.mp h0).symm
      have hu₂ : t₃ + t₁ ≠ 0 := fun h0 ↦ h13 (CharTwo.add_eq_zero.mp h0).symm
      have hu12 : t₂ + t₁ ≠ t₃ + t₁ := fun heq ↦ h23 (add_right_cancel heq)
      have heq : diffQuotientZero G t₁ (t₂ + t₁) = diffQuotientZero G t₁ (t₃ + t₁) := by
        rw [diffQuotientZero_of_ne_zero G t₁ hu₁, diffQuotientZero_of_ne_zero G t₁ hu₂,
          div_eq_div_iff hu₁ hu₂]
        simpa [add_assoc, CharTwo.add_self_eq_zero] using h
      exact hu12 (hGsinj t₁ heq)
    rcases hp₁ with ⟨t₁, rfl⟩ | rfl | rfl <;>
      rcases hp₂ with ⟨t₂, rfl⟩ | rfl | rfl <;>
      rcases hp₃ with ⟨t₃, rfl⟩ | rfl | rfl
    · exact haff_3 t₁ t₂ t₃ ((affinePt_injective G).ne_iff.mp hp12)
        ((affinePt_injective G).ne_iff.mp hp13) ((affinePt_injective G).ne_iff.mp hp23) hcol
    · exact haff_010 t₁ t₂ ((affinePt_injective G).ne_iff.mp hp12) hcol
    · exact haff_001 t₁ t₂ ((affinePt_injective G).ne_iff.mp hp12) hcol
    · exact haff_010 t₁ t₃ ((affinePt_injective G).ne_iff.mp hp13)
        ((collinear_comm_right _ _ _).mp hcol)
    · exact hp23 rfl
    · exact hpt010_001 t₁ hcol
    · exact haff_001 t₁ t₃ ((affinePt_injective G).ne_iff.mp hp13)
        ((collinear_comm_right _ _ _).mp hcol)
    · exact hpt010_001 t₁ ((collinear_comm_right _ _ _).mp hcol)
    · exact hp23 rfl
    · exact haff_010 t₂ t₃ ((affinePt_injective G).ne_iff.mp hp23)
        ((collinear_comm_right _ _ _).mp ((collinear_comm_left _ _ _).mp hcol))
    · exact hp13 rfl
    · exact hpt010_001 t₂ ((collinear_comm_left _ _ _).mp hcol)
    · exact hp12 rfl
    · exact hp12 rfl
    · exact hp12 rfl
    · exact hpt010_001 t₃
        ((collinear_comm_left _ _ _).mp ((collinear_comm_right _ _ _).mp hcol))
    · exact hp13 rfl
    · exact hp23 rfl
    · exact haff_001 t₂ t₃ ((affinePt_injective G).ne_iff.mp hp23)
        ((collinear_comm_right _ _ _).mp ((collinear_comm_left _ _ _).mp hcol))
    · exact hpt010_001 t₂ ((collinear_comm_right _ _ _).mp ((collinear_comm_left _ _ _).mp hcol))
    · exact hp13 rfl
    · exact hpt010_001 t₃ ((collinear_comm_left _ _ _).mp
        ((collinear_comm_right _ _ _).mp ((collinear_comm_left _ _ _).mp hcol)))
    · exact hp23 rfl
    · exact hp13 rfl
    · exact hp12 rfl
    · exact hp12 rfl
    · exact hp12 rfl

/-- Polynomial version of Hirschfeld's characterization for $G \in F[X]$. -/
theorem hirschfeld_oPolynomialPoly_iff {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [DecidableEq F] {n : ℕ} (hF : Fintype.card F = 2 ^ n) (G : F[X]) :
    IsOPolynomialPoly n G ↔
      Function.Bijective (fun t ↦ G.eval t) ∧
        ∀ s : F, Function.Bijective (diffQuotientZero (fun t ↦ G.eval t) s) :=
  (isOPolynomialPoly_def n G).trans (hirschfeld_oPolynomial_iff hF (fun t ↦ G.eval t))

/-- Every o-polynomial defines a bijection $F \to F$. -/
theorem IsOPolynomial.bijective {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {n : ℕ} {G : F → F} (hG : IsOPolynomial n G) :
    Function.Bijective G := by
  classical
  exact ((hirschfeld_oPolynomial_iff hG.1 G).mp hG).1

/-- For every o-polynomial $G$ and every $s \in F$, the difference quotient $G_s$ is bijective. -/
theorem IsOPolynomial.bijective_diffQuotientZero {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [DecidableEq F] {n : ℕ} {G : F → F} (hG : IsOPolynomial n G) (s : F) :
    Function.Bijective (diffQuotientZero G s) :=
  ((hirschfeld_oPolynomial_iff hG.1 G).mp hG).2 s

end OPolynomials

section TwoOrZeroSolutions

private lemma solutionSet_eq_insert_image {F : Type*} [Field F] [CharP F 2] [DecidableEq F]
    (G : F → F) (s b : F) (hb : b ≠ 0) :
    {x : F | G x + b * x = G s + b * s} =
      insert s ((· + s) '' {u : F | diffQuotientZero G s u = b}) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image]
  constructor
  · intro hx
    rcases eq_or_ne x s with rfl | hxs
    · exact .inl rfl
    · refine .inr ⟨x + s, ?_, by simp⟩
      have hu : x + s ≠ 0 := by rwa [ne_eq, CharTwo.add_eq_zero]
      rw [diffQuotientZero_of_ne_zero G s hu, div_eq_iff hu]
      have hxs_id : x + s + s = x := by simp
      rw [hxs_id]
      calc G x + G s = (G x + b * x) + (b * x + G s) := by simp [add_assoc]
        _ = (G s + b * s) + (b * x + G s) := by rw [hx]
        _ = b * x + b * s := by abel_nf; simp
        _ = b * (x + s) := by ring
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · rfl
    · have hu0 : u ≠ 0 := by
        rintro rfl; rw [diffQuotientZero_zero] at hu; exact hb hu.symm
      rw [diffQuotientZero_of_ne_zero G s hu0, div_eq_iff hu0] at hu
      calc G (u + s) + b * (u + s)
          = (G (u + s) + G s) + G s + b * u + b * s := by rw [mul_add]; abel_nf; simp
        _ = b * u + G s + b * u + b * s := by rw [hu]
        _ = G s + b * s := by abel_nf; simp

private lemma ncard_solutionSet_eq_succ {F : Type*} [Field F] [Finite F] [CharP F 2]
    [DecidableEq F] (G : F → F) (s b : F) (hb : b ≠ 0) :
    {x : F | G x + b * x = G s + b * s}.ncard =
      {u : F | diffQuotientZero G s u = b}.ncard + 1 := by
  rw [solutionSet_eq_insert_image G s b hb, Set.ncard_insert_of_notMem,
    Set.ncard_image_of_injective _ (add_left_injective s)]
  rintro ⟨u, hu, hus⟩
  have hu0 : u = 0 := add_eq_right.mp hus
  subst hu0
  simp only [Set.mem_ofPred_eq, diffQuotientZero_zero] at hu
  exact hb hu.symm

/-- A function $G : F \to F$ over a finite field $F$ of characteristic $2$ with $|F| = 2^n$ is an
o-polynomial if and only if for every $a \in F$ and every $b \in F \setminus \{0\}$, the equation
$G(x) + b x = a$ has either $0$ or $2$ solutions in $F$. -/
theorem oPolynomial_iff_forall_two_or_zero_solutions {F : Type*} [Field F] [Fintype F]
    [CharP F 2] {n : ℕ} (hF : Fintype.card F = 2 ^ n) (G : F → F) :
    IsOPolynomial n G ↔
      ∀ a : F, ∀ b : F, b ≠ 0 →
        ({x : F | G x + b * x = a}.ncard = 0 ∨ {x : F | G x + b * x = a}.ncard = 2) := by
  classical
  constructor
  · intro hG a b hb
    rcases Set.eq_empty_or_nonempty {x : F | G x + b * x = a} with hemp | ⟨s, hs⟩
    · left; simp [hemp]
    · right
      have ha : a = G s + b * s := hs.symm
      subst ha
      rw [ncard_solutionSet_eq_succ G s b hb]
      have hbij := ((hirschfeld_oPolynomial_iff hF G).mp hG).2 s
      have hfib : {u : F | diffQuotientZero G s u = b}.ncard = 1 := by
        obtain ⟨u₀, hu₀⟩ := hbij.2 b
        have hset : {u : F | diffQuotientZero G s u = b} = {u₀} := by
          ext u
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact ⟨fun h ↦ hbij.1 (h.trans hu₀.symm), fun h ↦ h ▸ hu₀⟩
        rw [hset, Set.ncard_singleton]
      omega
  · intro hsol
    rw [hirschfeld_oPolynomial_iff hF G]
    have hdiff_bij : ∀ s : F, Function.Bijective (diffQuotientZero G s) := by
      intro s
      have hnonzero_fib : ∀ b : F, b ≠ 0 →
          {u : F | diffQuotientZero G s u = b}.ncard = 1 := by
        intro b hb
        have hne0 : {x : F | G x + b * x = G s + b * s}.ncard ≠ 0 :=
          ((Set.ncard_pos (hs := Set.toFinite _)).mpr ⟨s, rfl⟩).ne'
        have h2 : {x : F | G x + b * x = G s + b * s}.ncard = 2 :=
          (hsol (G s + b * s) b hb).resolve_left hne0
        rw [ncard_solutionSet_eq_succ G s b hb] at h2
        omega
      refine (Finite.surjective_iff_bijective).mp fun y ↦ ?_
      rcases eq_or_ne y 0 with rfl | hy
      · exact ⟨0, diffQuotientZero_zero G s⟩
      · obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hnonzero_fib y hy]; omega)
        exact ⟨u, hu⟩
    refine ⟨?_, hdiff_bij⟩
    rw [← Finite.injective_iff_bijective]
    intro t₁ t₂ hGt
    by_contra htne
    have hu0 : t₁ + t₂ ≠ 0 := by rwa [ne_eq, CharTwo.add_eq_zero]
    have h0 : diffQuotientZero G t₂ (t₁ + t₂) = diffQuotientZero G t₂ 0 := by
      rw [diffQuotientZero_of_ne_zero G t₂ hu0, diffQuotientZero_zero, div_eq_zero_iff,
        CharTwo.add_eq_zero]
      left
      simpa [add_assoc] using hGt
    exact hu0 ((hdiff_bij t₂).1 h0)

/-- If for every $a \in F$ and $b \in F \setminus \{0\}$ the equation $G(x) + b x = a$ has $0$ or
$2$ solutions in a finite field $F$ of characteristic $2$ with $|F| = 2^n$, then $G$ is
bijective. -/
theorem bijective_of_forall_two_or_zero_solutions {F : Type*} [Field F] [Fintype F]
    [CharP F 2] {n : ℕ} (hF : Fintype.card F = 2 ^ n) (G : F → F)
    (hsol : ∀ a : F, ∀ b : F, b ≠ 0 →
      ({x : F | G x + b * x = a}.ncard = 0 ∨ {x : F | G x + b * x = a}.ncard = 2)) :
    Function.Bijective G :=
  ((oPolynomial_iff_forall_two_or_zero_solutions hF G).mpr hsol).bijective

end TwoOrZeroSolutions

section Examples

/-- The Frobenius squaring map $t \mapsto t^2$ is an o-polynomial on any finite field $F$ of
characteristic $2$ with $|F| = 2^n$. -/
theorem isOPolynomial_sq {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {n : ℕ} (hF : Fintype.card F = 2 ^ n) :
    IsOPolynomial n (fun t : F ↦ t ^ 2) := by
  classical
  rw [hirschfeld_oPolynomial_iff hF]
  refine ⟨?_, fun s ↦ ?_⟩
  · rw [← Finite.injective_iff_bijective]
    intro t₁ t₂ h
    dsimp only at h
    have hsq : (t₁ + t₂) ^ 2 = 0 := by
      rw [CharTwo.add_sq, h, CharTwo.add_self_eq_zero]
    exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · have hdiff : diffQuotientZero (fun t : F ↦ t ^ 2) s = id := by
      ext t
      rcases eq_or_ne t 0 with rfl | ht
      · simp
      · rw [diffQuotientZero_of_ne_zero _ s ht, CharTwo.add_sq, add_assoc,
          CharTwo.add_self_eq_zero, add_zero, sq, mul_div_cancel_right₀ _ ht, id_eq]
    rw [hdiff]
    exact Function.bijective_id

/-- The hyperoval associated to $t \mapsto t^2$ contains the fundamental quadrangle. -/
theorem fundamentalQuadrangle_subset_oPolynomialSet_sq (F : Type*) [Field F] :
    fundamentalQuadrangle F ⊆ oPolynomialSet (fun t : F ↦ t ^ 2) :=
  (fundamentalQuadrangle_subset_oPolynomialSet_iff (fun t : F ↦ t ^ 2)).mpr
    ⟨zero_pow (by decide), one_pow 2⟩

/-- The Frobenius squaring map $t \mapsto t^2$ is an o-polynomial on `GaloisField 2 n` for every
positive integer $n \ne 0$. -/
theorem isOPolynomial_sq_galoisField (n : ℕ) [Fintype (GaloisField 2 n)] (hn : n ≠ 0) :
    IsOPolynomial n (fun t : GaloisField 2 n ↦ t ^ 2) := by
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn]
  exact isOPolynomial_sq hcard

/-- The constant zero function $t \mapsto 0$ is not an o-polynomial. -/
theorem not_isOPolynomial_zero {F : Type*} [Field F] [Fintype F] [CharP F 2] (n : ℕ) :
    ¬ IsOPolynomial n (fun _ : F ↦ (0 : F)) := by
  intro h0
  have hinj := h0.bijective.1
  exact zero_ne_one (hinj (rfl : (fun _ : F ↦ (0 : F)) 0 = (fun _ : F ↦ (0 : F)) 1))

end Examples

end Papers.arxiv_1709_03765
