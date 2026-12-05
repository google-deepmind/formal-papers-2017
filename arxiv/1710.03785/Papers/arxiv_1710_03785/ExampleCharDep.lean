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

public import Mathlib.Algebra.CharP.Defs
public import Papers.arxiv_1710_03785.ExampleCharDepBasic
public import Papers.arxiv_1710_03785.ExampleCharDepCharNeTwo
public import Papers.arxiv_1710_03785.Unmixed

import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Regular.RegularSequence
import Papers.arxiv_1710_03785.ExampleCharDepLSOP
import Papers.arxiv_1710_03785.UnmixedCycles
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Characteristic-Dependent Cohen–Macaulayness (Example 5.8)

This module completes Example 5.8 of Pitones, Reyes, and Toledo,
*Monomial ideals of weighted oriented graphs* (`arXiv:1710.03785v1`, Section 5), combining the
graph setup (`ExampleCharDepBasic`), universal unimodular LSOP (`ExampleCharDepLSOP`), and
characteristic-`≠ 2` Cohen–Macaulayness proof (`ExampleCharDepCharNeTwo`) with:

1. **Unmixedness and minimal-strong property**: `I(G)` is unmixed (since `G` is well-covered),
   `D` has the minimal-strong property by Lemma 4.18 (every heavy vertex is a sink), and hence
   `I(D)` is unmixed over every field `K`.
2. **Characteristic `2` obstruction**: flatness of `A = K[x₁..x₁₁]/I(G)` over `K[y₀, y₁, y₂]`
   would force `(θ₀, θ₁, θ₂)` to be weakly regular on `A` and hence `B₃ = 0` by the Hilbert series
   `91 - 3 · 41 + 3 · 11 - 1 = 0`, contradicting an explicit degree-3 linear functional supported
   on 28 monomials that vanishes on `I(G) + (θ₀, θ₁, θ₂)` when `(2 : K) = 0` and evaluates to `1`
   on `x₄ x₅ x₆`.
3. **Main characteristic criteria**: over any field `K`, both `K[x₁..x₁₁]/I(G)` and
   `K[x₁..x₁₁]/I(D)` are Cohen–Macaulay if and only if `(2 : K) ≠ 0`, hence Cohen–Macaulay in
   characteristic `0` and not Cohen–Macaulay in characteristic `2`.

## Main declarations

- `Papers.arxiv_1710_03785.isUnmixedIdeal_edgeIdeal_charDepSimpleGraph`
- `Papers.arxiv_1710_03785.hasMinimalStrongProperty_charDepDigraph`
- `Papers.arxiv_1710_03785.isUnmixedIdeal_weightedEdgeIdeal_charDepDigraph`
- `Papers.arxiv_1710_03785.isCohenMacaulay_charDepSimpleGraph_iff_two_ne_zero`
- `Papers.arxiv_1710_03785.isCohenMacaulay_charDepDigraph_iff_two_ne_zero`
- `Papers.arxiv_1710_03785.isCohenMacaulay_charDepSimpleGraph_of_charZero`
- `Papers.arxiv_1710_03785.not_isCohenMacaulay_charDepSimpleGraph_of_charTwo`
- `Papers.arxiv_1710_03785.isCohenMacaulay_charDepDigraph_of_charZero`
- `Papers.arxiv_1710_03785.not_isCohenMacaulay_charDepDigraph_of_charTwo`

## Source correspondence

- `main.tex` (Section 5, Example 5.8, lines 809–890).
-/

public section

namespace Papers.arxiv_1710_03785

open Finset MvPolynomial RingTheory.Sequence TauCeti.GradedAlgebra

section UnmixedAndCharTwo

/-- In Example 5.8, the edge ideal `I(G)` of the underlying simple graph `G` is unmixed over
every field `K`. -/
theorem isUnmixedIdeal_edgeIdeal_charDepSimpleGraph (K : Type*) [Field K] :
    IsUnmixedIdeal (charDepSimpleGraph.edgeIdeal K) :=
  (isUnmixedIdeal_edgeIdeal_iff_isWellCovered K charDepSimpleGraph).mpr
    isWellCovered_charDepSimpleGraph

/-- In Example 5.8, `charDepDigraph` has the minimal-strong property by Lemma 4.18, because every
heavy vertex (`x₁, x₂, x₃`) is a sink. -/
theorem hasMinimalStrongProperty_charDepDigraph :
    HasMinimalStrongProperty charDepDigraph charDepWeights :=
  hasMinimalStrongProperty_of_heavyVertices_isSink charDepDigraph_isOriented.isLoopless
    charDepDigraph_heavyVertices_isSink

/-- In Example 5.8, the weighted edge ideal `I(D)` is unmixed over every field `K`. -/
theorem isUnmixedIdeal_weightedEdgeIdeal_charDepDigraph (K : Type*) [Field K] :
    IsUnmixedIdeal (MvPolynomial.weightedEdgeIdeal K charDepDigraph charDepWeights) :=
  (isUnmixedIdeal_weightedEdgeIdeal_iff K charDepDigraph_isOriented.isLoopless
    charDepWeights_isPosWeight).mpr
      ⟨by simpa [charDepSimpleGraph_def] using isWellCovered_charDepSimpleGraph,
        hasMinimalStrongProperty_charDepDigraph⟩

private def s28List : List (Fin 8 × Fin 8 × Fin 8) :=
  [(0, 1, 2), (0, 2, 6), (0, 5, 6), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 1, 4),
   (1, 2, 2), (1, 2, 3), (1, 3, 3), (1, 3, 4), (1, 4, 4), (2, 2, 2), (2, 2, 3),
   (2, 3, 3), (3, 3, 4), (3, 3, 5), (3, 4, 4), (3, 4, 5), (3, 5, 5), (4, 4, 4),
   (4, 4, 5), (4, 5, 5), (4, 5, 6), (4, 6, 6), (4, 6, 7), (4, 7, 7), (5, 5, 5)]

private def sort3 (a b c : Fin 8) : Fin 8 × Fin 8 × Fin 8 :=
  let (x, y) := if a ≤ b then (a, b) else (b, a)
  let (y', z) := if y ≤ c then (y, c) else (c, y)
  let (x', y'') := if x ≤ y' then (x, y') else (y', x)
  (x', y'', z)

private noncomputable def tripleFinsupp (t : Fin 8 × Fin 8 × Fin 8) : Fin 8 →₀ ℕ :=
  Finsupp.single t.1 1 + Finsupp.single t.2.1 1 + Finsupp.single t.2.2 1

private lemma tripleFinsupp_degree (t : Fin 8 × Fin 8 × Fin 8) :
    (tripleFinsupp t).degree = 3 := by
  rw [tripleFinsupp, map_add, map_add, Finsupp.degree_single, Finsupp.degree_single,
    Finsupp.degree_single]

private lemma tripleFinsupp_sort3 (a b c : Fin 8) :
    tripleFinsupp (sort3 a b c) =
      Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1 := by
  dsimp only [sort3, tripleFinsupp]
  split_ifs <;> abel

private lemma sort3_ordered (a b c : Fin 8) :
    (sort3 a b c).1 ≤ (sort3 a b c).2.1 ∧ (sort3 a b c).2.1 ≤ (sort3 a b c).2.2 := by
  dsimp only [sort3]
  split_ifs <;> dsimp only at * <;> refine ⟨?_, ?_⟩ <;> omega

private lemma s28List_ordered : ∀ t ∈ s28List, t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 := by
  have hall : s28List.all (fun t ↦ decide (t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2)) = true := rfl
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp hall t ht)

private lemma tripleFinsupp_inj_of_ordered {t₁ t₂ : Fin 8 × Fin 8 × Fin 8}
    (h1 : t₁.1 ≤ t₁.2.1 ∧ t₁.2.1 ≤ t₁.2.2) (h2 : t₂.1 ≤ t₂.2.1 ∧ t₂.2.1 ≤ t₂.2.2)
    (heq : tripleFinsupp t₁ = tripleFinsupp t₂) : t₁ = t₂ := by
  rcases t₁ with ⟨a₁, b₁, c₁⟩
  rcases t₂ with ⟨a₂, b₂, c₂⟩
  have h1a : a₁.1 ≤ b₁.1 := h1.1
  have h1b : b₁.1 ≤ c₁.1 := h1.2
  have h2a : a₂.1 ≤ b₂.1 := h2.1
  have h2b : b₂.1 ≤ c₂.1 := h2.2
  have hval : ∀ i : Fin 8,
      (if a₁ = i then 1 else 0) + (if b₁ = i then 1 else 0) + (if c₁ = i then 1 else 0) =
      (if a₂ = i then 1 else 0) + (if b₂ = i then 1 else 0) + (if c₂ = i then 1 else 0) :=
    fun i ↦ by
      have h := congrFun (congrArg DFunLike.coe heq) i
      simpa [tripleFinsupp, Finsupp.single_apply] using h
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' : a₁.1 < a₂.1 := hlt
      have h := hval a₁
      simp only [ite_true, show a₂ ≠ a₁ by intro he; rw [Fin.ext_iff] at he; omega,
        show b₂ ≠ a₁ by intro he; rw [Fin.ext_iff] at he; omega,
        show c₂ ≠ a₁ by intro he; rw [Fin.ext_iff] at he; omega, ite_false] at h
      omega
    · have hgt' : a₂.1 < a₁.1 := hgt
      have h := hval a₂
      simp only [ite_true, show a₁ ≠ a₂ by intro he; rw [Fin.ext_iff] at he; omega,
        show b₁ ≠ a₂ by intro he; rw [Fin.ext_iff] at he; omega,
        show c₁ ≠ a₂ by intro he; rw [Fin.ext_iff] at he; omega, ite_false] at h
      omega
  subst ha
  have hval2 : ∀ i : Fin 8,
      (if b₁ = i then 1 else 0) + (if c₁ = i then 1 else 0) =
      (if b₂ = i then 1 else 0) + (if c₂ = i then 1 else 0) := fun i ↦ by
    have h := hval i; omega
  have hb : b₁ = b₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' : b₁.1 < b₂.1 := hlt
      have h := hval2 b₁
      simp only [ite_true, show b₂ ≠ b₁ by intro he; rw [Fin.ext_iff] at he; omega,
        show c₂ ≠ b₁ by intro he; rw [Fin.ext_iff] at he; omega, ite_false] at h
      omega
    · have hgt' : b₂.1 < b₁.1 := hgt
      have h := hval2 b₂
      simp only [ite_true, show b₁ ≠ b₂ by intro he; rw [Fin.ext_iff] at he; omega,
        show c₁ ≠ b₂ by intro he; rw [Fin.ext_iff] at he; omega, ite_false] at h
      omega
  subst hb
  have hc : c₁ = c₂ := by
    have h := hval2 c₁
    by_contra hne
    simp only [ite_true, show c₂ ≠ c₁ by exact Ne.symm hne, ite_false] at h
    omega
  subst hc
  rfl

private def elimTerms : Fin 11 → List (Fin 8)
  | 0 => [0, 3, 4]
  | 1 => [1, 3, 6, 7]
  | 2 => [2, 3, 5, 7]
  | ⟨n + 3, h⟩ => [⟨n, by omega⟩]

private def elimSign : Fin 11 → ℤ
  | 0 => -1
  | 1 => -1
  | 2 => -1
  | ⟨_ + 3, _⟩ => 1

private noncomputable def elimAlgHom (K : Type*) [CommRing K] :
    MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 8) K :=
  aeval fun v ↦ (elimSign v : K) • ((elimTerms v).map (X (R := K))).sum

private lemma elimAlgHom_thetaPoly (K : Type*) [CommRing K] (r : Fin 3) :
    elimAlgHom K (thetaPoly K r) = 0 := by
  match r with
  | 0 =>
    rw [thetaPoly_zero]
    simp [elimAlgHom, elimTerms, elimSign]
  | 1 =>
    rw [thetaPoly_one]
    simp [elimAlgHom, elimTerms, elimSign]
  | 2 =>
    rw [thetaPoly_two]
    simp [elimAlgHom, elimTerms, elimSign]

private lemma elimAlgHom_X_mul_X_homog (K : Type*) [CommRing K] (u v : Fin 11) :
    (elimAlgHom K (X u * X v)).IsHomogeneous 2 := by
  have hX (w : Fin 11) : (elimAlgHom K (X w)).IsHomogeneous 1 := by
    rw [elimAlgHom, aeval_X, smul_eq_C_mul]
    have hsum : ∀ l : List (Fin 8), (l.map (X (R := K))).sum.IsHomogeneous 1 := fun l ↦ by
      induction l with
      | nil => simp [isHomogeneous_zero]
      | cons a tl ih =>
        rw [List.map_cons, List.sum_cons]
        exact (isHomogeneous_X K a).add ih
    simpa only [zero_add] using (isHomogeneous_C (Fin 8) (elimSign w : K)).mul (hsum (elimTerms w))
  rw [map_mul]
  exact (hX u).mul (hX v)

private def inS28 (t : Fin 8 × Fin 8 × Fin 8) : Bool :=
  match t.1.1, t.2.1.1, t.2.2.1 with
  | 0, 1, 2 | 0, 2, 6 | 0, 5, 6 | 1, 1, 1 | 1, 1, 2 | 1, 1, 3 | 1, 1, 4
  | 1, 2, 2 | 1, 2, 3 | 1, 3, 3 | 1, 3, 4 | 1, 4, 4 | 2, 2, 2 | 2, 2, 3
  | 2, 3, 3 | 3, 3, 4 | 3, 3, 5 | 3, 4, 4 | 3, 4, 5 | 3, 5, 5 | 4, 4, 4
  | 4, 4, 5 | 4, 5, 5 | 4, 5, 6 | 4, 6, 6 | 4, 6, 7 | 4, 7, 7 | 5, 5, 5 => true
  | _, _, _ => false

private lemma mem_s28List_iff_inS28 (t : Fin 8 × Fin 8 × Fin 8) :
    t ∈ s28List ↔ inS28 t = true := by
  constructor
  · intro ht
    have hall : s28List.all inS28 = true := rfl
    exact List.all_eq_true.mp hall t ht
  · rcases t with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    intro hin
    dsimp only [inS28] at hin
    split at hin
    all_goals first | contradiction | simp [s28List]

private lemma decide_mem_s28List_eq_inS28 (a b c : Fin 8) :
    decide (sort3 a b c ∈ s28List) = inS28 (sort3 a b c) := by
  cases h : inS28 (sort3 a b c)
  · exact decide_eq_false (fun hm ↦ by
      have := (mem_s28List_iff_inS28 _).mp hm
      rw [h] at this; contradiction)
  · exact decide_eq_true ((mem_s28List_iff_inS28 _).mpr h)

private lemma elimTerms_parity (p : Fin 11 × Fin 11) (hp : p ∈ charDepArcs) (k : Fin 8) :
    Even ((elimTerms p.1).flatMap fun a ↦
      (elimTerms p.2).filter fun b ↦ decide (sort3 k a b ∈ s28List)).length := by
  have heq :
      ((elimTerms p.1).flatMap fun a ↦
        (elimTerms p.2).filter fun b ↦ decide (sort3 k a b ∈ s28List)) =
      ((elimTerms p.1).flatMap fun a ↦
        (elimTerms p.2).filter fun b ↦ inS28 (sort3 k a b)) := by
    congr 1; funext a; congr 1; funext b; exact decide_mem_s28List_eq_inS28 k a b
  rw [heq]
  have hall :
      charDepArcs.all (fun p ↦ (List.finRange 8).all (fun k ↦
        ((elimTerms p.1).flatMap fun a ↦
          (elimTerms p.2).filter fun b ↦ inS28 (sort3 k a b)).length % 2 == 0)) = true := rfl
  have hk := List.all_eq_true.mp (List.all_eq_true.mp hall p hp) k (List.mem_finRange k)
  exact Nat.even_iff.mpr (beq_iff_eq.mp hk)

private noncomputable def charTwoLam (K : Type*) [Field K] : MvPolynomial (Fin 8) K →ₗ[K] K :=
  ∑ t ∈ s28List.toFinset, MvPolynomial.lcoeff K (tripleFinsupp t)

private lemma charTwoLam_apply (K : Type*) [Field K] (f : MvPolynomial (Fin 8) K) :
    charTwoLam K f = ∑ t ∈ s28List.toFinset, f.coeff (tripleFinsupp t) := by
  simp [charTwoLam]

private lemma charTwoLam_X_mul_X_mul_X (K : Type*) [Field K] (k a b : Fin 8) :
    charTwoLam K (X k * (X a * X b)) = if sort3 k a b ∈ s28List then (1 : K) else 0 := by
  rw [charTwoLam_apply]
  have hmon : (X k * (X a * X b) : MvPolynomial (Fin 8) K) =
      monomial (tripleFinsupp (sort3 k a b)) 1 := by
    rw [tripleFinsupp_sort3, X, X, X, monomial_mul_monomial, monomial_mul_monomial,
      one_mul, one_mul, add_assoc]
  rw [hmon]
  have hterm : ∀ t ∈ s28List.toFinset,
      (monomial (tripleFinsupp (sort3 k a b)) (1 : K)).coeff (tripleFinsupp t) =
        if t = sort3 k a b then 1 else 0 := fun t ht ↦ by
    rw [coeff_monomial]
    split_ifs with heq hteq hteq
    · rfl
    · exfalso
      have ht_mem : t ∈ s28List := List.mem_toFinset.mp ht
      exact hteq (tripleFinsupp_inj_of_ordered (s28List_ordered t ht_mem)
        (sort3_ordered k a b) heq.symm)
    · subst hteq; exact (heq rfl).elim
    · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hs : sort3 k a b ∈ s28List
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h (List.mem_toFinset.mpr hs)).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hs).elim)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hs (List.mem_toFinset.mp h)).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hs h).elim)]

private lemma charTwoLam_X_arc (K : Type*) [Field K] (h2 : (2 : K) = 0)
    (p : Fin 11 × Fin 11) (hp : p ∈ charDepArcs) (k : Fin 8) :
    charTwoLam K (X k * elimAlgHom K (X p.1 * X p.2)) = 0 := by
  rw [map_mul (elimAlgHom K), elimAlgHom, aeval_X, aeval_X]
  have hsmul : X k * ((elimSign p.1 : K) • ((elimTerms p.1).map (X (R := K))).sum *
      ((elimSign p.2 : K) • ((elimTerms p.2).map (X (R := K))).sum)) =
      ((elimSign p.1 : K) * (elimSign p.2 : K)) •
        ((elimTerms p.1).map fun a ↦
          ((elimTerms p.2).map fun b ↦ (X k : MvPolynomial (Fin 8) K) * (X a * X b)).sum).sum := by
    have hlist_mul : ∀ (l₁ l₂ : List (Fin 8)),
        (X k : MvPolynomial (Fin 8) K) * ((l₁.map X).sum * (l₂.map X).sum) =
          (l₁.map fun a ↦
            (l₂.map fun b ↦ (X k : MvPolynomial (Fin 8) K) * (X a * X b)).sum).sum := by
      intro l₁ l₂
      induction l₁ with
      | nil => simp
      | cons a tl ih =>
        rw [List.map_cons, List.sum_cons, add_mul, mul_add, List.map_cons, List.sum_cons, ← ih]
        congr 1
        clear ih
        induction l₂ with
        | nil => simp
        | cons b tl2 ih2 =>
          rw [List.map_cons, List.sum_cons, mul_add, mul_add, List.map_cons, List.sum_cons, ih2]
    rw [smul_mul_smul_comm, mul_smul_comm, hlist_mul]
  rw [hsmul, map_smul]
  suffices hsum0 :
      charTwoLam K ((elimTerms p.1).map fun a ↦
        ((elimTerms p.2).map fun b ↦ (X k : MvPolynomial (Fin 8) K) * (X a * X b)).sum).sum = 0 by
    rw [hsum0, smul_zero]
  have hmap_sum : ∀ {α : Type} (l : List α) (f : α → MvPolynomial (Fin 8) K),
      charTwoLam K (l.map f).sum = (l.map fun x ↦ charTwoLam K (f x)).sum := fun l f ↦ by
    induction l with
    | nil => simp
    | cons a tl ih => rw [List.map_cons, List.sum_cons, map_add, List.map_cons, List.sum_cons, ih]
  rw [hmap_sum]
  have hinner : ∀ a : Fin 8,
      charTwoLam K ((elimTerms p.2).map fun b ↦ (X k : MvPolynomial (Fin 8) K) * (X a * X b)).sum =
        (((elimTerms p.2).filter fun b ↦ decide (sort3 k a b ∈ s28List)).length : K) := fun a ↦ by
    rw [hmap_sum]
    induction (elimTerms p.2) with
    | nil => simp
    | cons b tl ih =>
      rw [List.map_cons, List.sum_cons, charTwoLam_X_mul_X_mul_X, List.filter_cons, ih]
      by_cases hmem : sort3 k a b ∈ s28List
      · simp [hmem, add_comm]
      · simp [hmem]
  simp_rw [hinner]
  have hflat_len :
      ((elimTerms p.1).map fun a ↦
        (((elimTerms p.2).filter fun b ↦ decide (sort3 k a b ∈ s28List)).length : K)).sum =
      ((((elimTerms p.1).flatMap fun a ↦
        (elimTerms p.2).filter fun b ↦ decide (sort3 k a b ∈ s28List)).length : ℕ) : K) := by
    induction (elimTerms p.1) with
    | nil => simp
    | cons a tl ih =>
      rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, Nat.cast_add, ih]
  rw [hflat_len]
  obtain ⟨m, hm⟩ := elimTerms_parity p hp k
  rw [hm, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul]

private lemma charTwoLam_mul_arc (K : Type*) [Field K] (h2 : (2 : K) = 0)
    (p : Fin 11 × Fin 11) (hp : p ∈ charDepArcs) (f : MvPolynomial (Fin 8) K) :
    charTwoLam K (f * elimAlgHom K (X p.1 * X p.2)) = 0 := by
  classical
  rw [f.as_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases hmd : m.degree = 1
  · have hne : m ≠ 0 := fun h ↦ by simp [h] at hmd
    obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hmk : m k = 1 := by
      have hpos : 0 < m k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
      have hle : m k ≤ m.degree := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk
      omega
    have hm_eq : m = Finsupp.single k 1 := by
      ext j
      by_cases hjk : j = k
      · subst hjk; simp [hmk]
      · rw [Finsupp.single_eq_of_ne hjk]
        by_contra hj0
        have hj_supp : j ∈ m.support := Finsupp.mem_support_iff.mpr hj0
        have hpair : {j, k} ⊆ m.support := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hj_supp
          · exact hk
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i ↦ m i) hpair
          (fun _ _ _ ↦ Nat.zero_le _)
        rw [Finset.sum_pair hjk] at hsum
        change m j + m k ≤ m.degree at hsum
        omega
    have hmon : monomial m (f.coeff m) = f.coeff m • (X k : MvPolynomial (Fin 8) K) := by
      rw [hm_eq, X, smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, smul_mul_assoc, map_smul, charTwoLam_X_arc K h2 p hp k, smul_zero]
  · rw [charTwoLam_apply]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hhom : (monomial m (f.coeff m) * elimAlgHom K (X p.1 * X p.2)).IsHomogeneous
        (m.degree + 2) :=
      (isHomogeneous_monomial (f.coeff m) rfl).mul (elimAlgHom_X_mul_X_homog K p.1 p.2)
    exact hhom.coeff_eq_zero (by rw [tripleFinsupp_degree]; omega)

private lemma charTwo_functional_obstruction (K : Type*) [Field K] (h2 : (2 : K) = 0) :
    (X 3 * X 4 * X 5 : MvPolynomial (Fin 11) K) ∉
      charDepSimpleGraph.edgeIdeal K ⊔
        Ideal.span
          ({thetaPoly K 0, thetaPoly K 1, thetaPoly K 2} : Set (MvPolynomial (Fin 11) K)) := by
  let S := MvPolynomial (Fin 11) K
  let I := charDepSimpleGraph.edgeIdeal K
  intro ht_in_sup
  have hlam_sup_zero : ∀ h ∈ I ⊔ Ideal.span ({thetaPoly K 0, thetaPoly K 1, thetaPoly K 2} : Set S),
      charTwoLam K (elimAlgHom K h) = 0 := by
    let kerLam : Ideal S :=
      { carrier := {h : S | ∀ q : S, charTwoLam K (elimAlgHom K (q * h)) = 0}
        add_mem' := fun ha hb q ↦ by rw [mul_add, map_add, map_add, ha q, hb q, add_zero]
        zero_mem' := fun q ↦ by simp
        smul_mem' := fun r {h} hh q ↦ by
          change charTwoLam K (elimAlgHom K (q * (r * h))) = 0
          rw [← mul_assoc]
          exact hh (q * r) }
    have hle : I ⊔ Ideal.span ({thetaPoly K 0, thetaPoly K 1, thetaPoly K 2} : Set S) ≤ kerLam := by
      refine sup_le ?_ ?_
      · dsimp only [I]
        rw [SimpleGraph.edgeIdeal_def, Ideal.span_le]
        rintro _ ⟨u, v, huv, rfl⟩ q
        rw [charDepSimpleGraph_adj] at huv
        rcases huv.2 with huv' | hvu'
        · rw [map_mul (elimAlgHom K) q (X u * X v)]
          exact charTwoLam_mul_arc K h2 (u, v) huv' (elimAlgHom K q)
        · rw [mul_comm (X u) (X v), map_mul (elimAlgHom K) q (X v * X u)]
          exact charTwoLam_mul_arc K h2 (v, u) hvu' (elimAlgHom K q)
      · rw [Ideal.span_le]
        rintro _ (rfl | rfl | rfl) q
        · rw [map_mul, elimAlgHom_thetaPoly K 0, mul_zero, map_zero]
        · rw [map_mul, elimAlgHom_thetaPoly K 1, mul_zero, map_zero]
        · rw [map_mul, elimAlgHom_thetaPoly K 2, mul_zero, map_zero]
    intro h hh
    have := hle hh 1
    rwa [one_mul] at this
  have hzero := hlam_sup_zero _ ht_in_sup
  have hone : charTwoLam K (elimAlgHom K (X 3 * X 4 * X 5 : S)) = 1 := by
    have helim : elimAlgHom K (X 3 * X 4 * X 5 : S) =
        (X 0 : MvPolynomial (Fin 8) K) * (X 1 * X 2) := by
      simp [elimAlgHom, elimTerms, elimSign, mul_assoc]
    rw [helim, charTwoLam_X_mul_X_mul_X,
      ite_eq_left_iff.mpr (fun h ↦ (h (by decide : sort3 0 1 2 ∈ s28List)).elim)]
  rw [hone] at hzero
  exact one_ne_zero hzero

private lemma not_isCohenMacaulay_charDepSimpleGraph_of_two_eq_zero (K : Type*) [Field K]
    (h2 : (2 : K) = 0) :
    ¬ TauCeti.Ring.IsCohenMacaulay
        (MvPolynomial (Fin 11) K ⧸ charDepSimpleGraph.edgeIdeal K) := by
  classical
  intro hCM
  let P := MvPolynomial (Fin 3) K
  let S := MvPolynomial (Fin 11) K
  let I := charDepSimpleGraph.edgeIdeal K
  let A := S ⧸ I
  let 𝒜 := homogeneousSubmodule (Fin 11) K
  let 𝒜A := quotientPiece 𝒜 I
  let _ : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
  have hI_hom : I.IsHomogeneous 𝒜 := by
    dsimp only [I, 𝒜]
    rw [SimpleGraph.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet]
    exact isHomogeneous_stanleyReisnerIdeal K _
  let _ : GradedAlgebra 𝒜A := gradedAlgebraQuotientPiece 𝒜 I hI_hom
  let _ : Algebra P A := (lsopHom K).toRingHom.toAlgebra
  have hflat : Module.Flat P A := (isCohenMacaulay_edgeRing_iff_flat K).mp hCM
  -- Step 1: `[θ 0, θ 1, θ 2]` is weakly regular on `A`.
  let θ : Fin 3 → A := fun r ↦ Ideal.Quotient.mk I (thetaPoly K r)
  have hregP : IsWeaklyRegular P ([X 0, X 1, X 2] : List P) :=
    MvPolynomial.isWeaklyRegular_map_X [0, 1, 2] (by decide)
  have hregAP : IsWeaklyRegular A ([X 0, X 1, X 2] : List P) :=
    ((TensorProduct.rid P A).isWeaklyRegular_congr [X 0, X 1, X 2]).mp hregP.isWeaklyRegular_lTensor
  have hregA : IsWeaklyRegular A [θ 0, θ 1, θ 2] := by
    have hmap := (isWeaklyRegular_map_algebraMap_iff (R := P) A A [X 0, X 1, X 2]).mpr hregAP
    have hlist : ([X 0, X 1, X 2] : List P).map (algebraMap P A) = [θ 0, θ 1, θ 2] := by
      simp only [List.map_cons, List.map_nil]
      change [lsopHom K (X 0), lsopHom K (X 1), lsopHom K (X 2)] = [θ 0, θ 1, θ 2]
      simp [θ, I]
    rwa [hlist] at hmap
  -- Step 2: Hilbert series yields `B_3 = ⊥` since `91 - 3 * 41 + 3 * 11 - 1 = 0`.
  have hfinA : ∀ n : ℕ, Module.Finite K (𝒜A n) := fun n ↦
    Module.finite_of_finrank_pos (by rw [finrank_quotientPiece_edgeIdeal K n]; omega)
  let L : Ideal A := Ideal.ofList [θ 0, θ 1, θ 2]
  have hhilb := TauCeti.GradedAlgebra.mk_finrank_quotientPiece_of_isWeaklyRegular (S := ℤ)
    𝒜A [(θ 0, 1), (θ 1, 1), (θ 2, 1)]
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
        exact mk_mem_quotientPiece 𝒜 I (thetaPoly_mem_homogeneousSubmodule K _))
    hregA
  have hcoeff3 := congrArg (PowerSeries.coeff 3) hhilb
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_one, mul_one,
    PowerSeries.coeff_mk] at hcoeff3
  have hpoly :
      (1 - PowerSeries.X : PowerSeries ℤ) * ((1 - PowerSeries.X) * (1 - PowerSeries.X)) =
        1 - 3 * PowerSeries.X + 3 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3 := by ring
  rw [hpoly, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    PowerSeries.coeff_mk, map_sub, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_X_pow] at hcoeff3
  have hf0 : Module.finrank K (𝒜A 0) = 1 := by simpa using finrank_quotientPiece_edgeIdeal K 0
  have hf1 : Module.finrank K (𝒜A 1) = 11 := by simpa using finrank_quotientPiece_edgeIdeal K 1
  have hf2 : Module.finrank K (𝒜A 2) = 41 := by simpa using finrank_quotientPiece_edgeIdeal K 2
  have hf3 : Module.finrank K (𝒜A 3) = 91 := by simpa using finrank_quotientPiece_edgeIdeal K 3
  have hfinB3 : Module.Finite K (quotientPiece 𝒜A L 3) := by
    rw [quotientPiece_def]
    exact Module.Finite.map (𝒜A 3) _
  have hB3_bot : quotientPiece 𝒜A L 3 = ⊥ := by
    have h3c : (PowerSeries.coeff 0) (3 * PowerSeries.X : PowerSeries ℤ) = 0 := by
      rw [show (3 : PowerSeries ℤ) = PowerSeries.C 3 from rfl, PowerSeries.coeff_C_mul]
      simp [PowerSeries.coeff_X]
    have h3c1 : (PowerSeries.coeff 1) (3 * PowerSeries.X : PowerSeries ℤ) = 3 := by
      rw [show (3 : PowerSeries ℤ) = PowerSeries.C 3 from rfl, PowerSeries.coeff_C_mul]
      simp [PowerSeries.coeff_X]
    have h3c2 : (PowerSeries.coeff 2) (3 * PowerSeries.X : PowerSeries ℤ) = 0 := by
      rw [show (3 : PowerSeries ℤ) = PowerSeries.C 3 from rfl, PowerSeries.coeff_C_mul]
      simp [PowerSeries.coeff_X]
    have h3c3 : (PowerSeries.coeff 3) (3 * PowerSeries.X : PowerSeries ℤ) = 0 := by
      rw [show (3 : PowerSeries ℤ) = PowerSeries.C 3 from rfl, PowerSeries.coeff_C_mul]
      simp [PowerSeries.coeff_X]
    have h3sq0 : (PowerSeries.coeff 0) (3 * PowerSeries.X ^ 2 : PowerSeries ℤ) = 0 := by
      rw [show (3 : PowerSeries ℤ) = PowerSeries.C 3 from rfl, PowerSeries.coeff_C_mul]; simp
    have h3sq1 : (PowerSeries.coeff 1) (3 * PowerSeries.X ^ 2 : PowerSeries ℤ) = 0 := by
      rw [show (3 : PowerSeries ℤ) = PowerSeries.C 3 from rfl, PowerSeries.coeff_C_mul]; simp
    have h3sq2 : (PowerSeries.coeff 2) (3 * PowerSeries.X ^ 2 : PowerSeries ℤ) = 3 := by
      rw [show (3 : PowerSeries ℤ) = PowerSeries.C 3 from rfl, PowerSeries.coeff_C_mul]; simp
    have h3sq3 : (PowerSeries.coeff 3) (3 * PowerSeries.X ^ 2 : PowerSeries ℤ) = 0 := by
      rw [show (3 : PowerSeries ℤ) = PowerSeries.C 3 from rfl, PowerSeries.coeff_C_mul]; simp
    simp only [h3c, h3c1, h3c2, h3c3, h3sq0, h3sq1, h3sq2, h3sq3, hf0, hf1, hf2, hf3] at hcoeff3
    norm_num at hcoeff3
    exact hcoeff3
  have ht_mem_A3 : Ideal.Quotient.mk I (X 3 * X 4 * X 5 : S) ∈ 𝒜A 3 :=
    mk_mem_quotientPiece 𝒜 I ((mem_homogeneousSubmodule 3 _).mpr
      (((isHomogeneous_X K 3).mul (isHomogeneous_X K 4)).mul (isHomogeneous_X K 5)))
  have ht_in_L : Ideal.Quotient.mk I (X 3 * X 4 * X 5 : S) ∈ L := by
    have hz : Ideal.Quotient.mk L (Ideal.Quotient.mk I (X 3 * X 4 * X 5 : S)) = 0 := by
      have hmem := mk_mem_quotientPiece 𝒜A L ht_mem_A3
      rw [hB3_bot] at hmem
      exact (Submodule.mem_bot K).mp hmem
    exact Ideal.Quotient.eq_zero_iff_mem.mp hz
  have ht_in_sup : (X 3 * X 4 * X 5 : S) ∈
      I ⊔ Ideal.span ({thetaPoly K 0, thetaPoly K 1, thetaPoly K 2} : Set S) := by
    have hL_eq : L = Ideal.span ({θ 0, θ 1, θ 2} : Set A) := by
      dsimp [L, Ideal.ofList]
      congr 1
      ext r
      simp
    rw [hL_eq, Ideal.mem_span_insert] at ht_in_L
    obtain ⟨c0, b1, hb1, hsub1⟩ := ht_in_L
    rw [Ideal.mem_span_insert] at hb1
    obtain ⟨c1, b2, hb2, hsub2⟩ := hb1
    rw [Ideal.mem_span_singleton] at hb2
    obtain ⟨c2, rfl⟩ := hb2
    obtain ⟨f0, rfl⟩ := Ideal.Quotient.mk_surjective c0
    obtain ⟨f1, rfl⟩ := Ideal.Quotient.mk_surjective c1
    obtain ⟨f2, rfl⟩ := Ideal.Quotient.mk_surjective c2
    have hdiff : (X 3 * X 4 * X 5 : S) -
        (f0 * thetaPoly K 0 + f1 * thetaPoly K 1 + f2 * thetaPoly K 2) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, hsub1, hsub2,
        map_add, map_add, map_mul, map_mul, map_mul]
      dsimp only [θ]
      ring
    have hsum_eq : (X 3 * X 4 * X 5 : S) =
        ((X 3 * X 4 * X 5 : S) -
          (f0 * thetaPoly K 0 + f1 * thetaPoly K 1 + f2 * thetaPoly K 2)) +
        (f0 * thetaPoly K 0 + f1 * thetaPoly K 1 + f2 * thetaPoly K 2) := by ring
    rw [hsum_eq]
    refine Ideal.add_mem _ (Ideal.mem_sup_left hdiff) (Ideal.mem_sup_right ?_)
    exact Ideal.add_mem _
      (Ideal.add_mem _
        (Ideal.mul_mem_left _ f0 (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ f1 (Ideal.subset_span (by simp))))
      (Ideal.mul_mem_left _ f2 (Ideal.subset_span (by simp)))
  exact charTwo_functional_obstruction K h2 ht_in_sup

/-- **Main characteristic criterion for the underlying simple graph `G` (Example 5.8)**:
over any field `K`, `K[x₁..x₁₁] / I(G)` is Cohen–Macaulay if and only if `(2 : K) ≠ 0`. -/
theorem isCohenMacaulay_charDepSimpleGraph_iff_two_ne_zero (K : Type*) [Field K] :
    TauCeti.Ring.IsCohenMacaulay
        (MvPolynomial (Fin 11) K ⧸ charDepSimpleGraph.edgeIdeal K) ↔
      (2 : K) ≠ 0 := by
  constructor
  · intro hCM h2
    exact not_isCohenMacaulay_charDepSimpleGraph_of_two_eq_zero K h2 hCM
  · exact isCohenMacaulay_charDepSimpleGraph_of_two_ne_zero K

/-- **Main characteristic criterion for the weighted oriented graph `D` (Example 5.8)**:
over any field `K`, `K[x₁..x₁₁] / I(D)` is Cohen–Macaulay if and only if `(2 : K) ≠ 0`. -/
theorem isCohenMacaulay_charDepDigraph_iff_two_ne_zero (K : Type*) [Field K] :
    TauCeti.Ring.IsCohenMacaulay
        (MvPolynomial (Fin 11) K ⧸
          MvPolynomial.weightedEdgeIdeal K charDepDigraph charDepWeights) ↔
      (2 : K) ≠ 0 :=
  (isCohenMacaulay_charDepDigraph_iff_charDepSimpleGraph K).trans
    (isCohenMacaulay_charDepSimpleGraph_iff_two_ne_zero K)

/-- Over any field `K` of characteristic `0`, `K[x₁..x₁₁] / I(G)` is Cohen–Macaulay. -/
theorem isCohenMacaulay_charDepSimpleGraph_of_charZero (K : Type*) [Field K] [CharZero K] :
    TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial (Fin 11) K ⧸ charDepSimpleGraph.edgeIdeal K) :=
  (isCohenMacaulay_charDepSimpleGraph_iff_two_ne_zero K).mpr two_ne_zero

/-- Over any field `K` of characteristic `2`, `K[x₁..x₁₁] / I(G)` is not Cohen–Macaulay. -/
theorem not_isCohenMacaulay_charDepSimpleGraph_of_charTwo (K : Type*) [Field K] [CharP K 2] :
    ¬ TauCeti.Ring.IsCohenMacaulay
        (MvPolynomial (Fin 11) K ⧸ charDepSimpleGraph.edgeIdeal K) :=
  fun hCM ↦ (isCohenMacaulay_charDepSimpleGraph_iff_two_ne_zero K).mp hCM (CharP.cast_eq_zero K 2)

/-- Over any field `K` of characteristic `0`, `K[x₁..x₁₁] / I(D)` is Cohen–Macaulay. -/
theorem isCohenMacaulay_charDepDigraph_of_charZero (K : Type*) [Field K] [CharZero K] :
    TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial (Fin 11) K ⧸
        MvPolynomial.weightedEdgeIdeal K charDepDigraph charDepWeights) :=
  (isCohenMacaulay_charDepDigraph_iff_two_ne_zero K).mpr two_ne_zero

/-- Over any field `K` of characteristic `2`, `K[x₁..x₁₁] / I(D)` is not Cohen–Macaulay. -/
theorem not_isCohenMacaulay_charDepDigraph_of_charTwo (K : Type*) [Field K] [CharP K 2] :
    ¬ TauCeti.Ring.IsCohenMacaulay
        (MvPolynomial (Fin 11) K ⧸
          MvPolynomial.weightedEdgeIdeal K charDepDigraph charDepWeights) :=
  fun hCM ↦ (isCohenMacaulay_charDepDigraph_iff_two_ne_zero K).mp hCM (CharP.cast_eq_zero K 2)

end UnmixedAndCharTwo

end Papers.arxiv_1710_03785
