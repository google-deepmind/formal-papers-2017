module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J J H Bashingwa, A H Kara, "A basis of
   hierarchy of generalized symmetries and their conservation laws for the (3+1)-dimensional
   diffusion equation", arXiv:1712.02117v1, https://arxiv.org/abs/1712.02117. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_1712_02117.HierarchyRelations
public import Papers.arxiv_1712_02117.OperatorSymbolAtZero

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimension Theorem and Semistandard Basis for the Heat Symmetry Hierarchy

This module completes the classification and dimension theory of the polynomial-coefficient spatial
generalized symmetry hierarchy of the $(3+1)$-dimensional diffusion equation. Combining affine
Plücker straightening in `MvPolynomial (Fin 6) ℝ`, an `sl₂` representation decomposition via the
Fischer inner product `fischerInner` and lowering/raising derivations `e12Deriv`/`e21Deriv`, a `2×3`
Capelli identity on `ker e21Deriv`, and top-degree symbol descent via `evalAtZero`, it proves that
the semistandard tableau operators `ssytOp : SSYT2 n → spatialOp` form a basis of `heatSymmSpace n`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `affineProdSpan`, `affineProd_mem_affineProdSpan_of_le`,
  `affineProdSpan_eq_span_ssytAffineProd`: affine `[I₂ | Q]` minor products and Plücker
  straightening onto `ssytAffineProd`.
- `e12Deriv`, `IsBihomog`, `fischerInner`, `fischerInner_e12Deriv`, `bihomog_le_of_ker_e21`,
  `bihomog_nilpotent_mem_span_ssytAffineProd`: Fischer inner product, `sl₂` weight bound,
  `2×3` Capelli spanning of `ker e21Deriv`, and spanning of nilpotent bihomogeneous symbols.
- `span_ssytOp_eq_heatSymmSpace`, `ssytOpBasis`, `finrank_heatSymmSpace_eq_card_ssyt2`,
  `finrank_heatSymmSpace`, `finrank_heatSymmSpace_small`: spanning, basis, and exact dimension
  formula `N(n) = (n + 4)(n + 3)²(n + 2)²(n + 1) / 144` for `heatSymmSpace n` (`1, 10, 50, 175,
  490` for `n = 0..4`).
- `recOpWordSpan_eq_heatSymmSpace`, `recOpOrderedSpan_eq_heatSymmSpace`,
  `heatSymm_iff_mem_recOpSubalgebra`: equivalence with recursion-operator word spans and generation
  of all polynomial-coefficient spatial symmetries by `recOp 0 .. recOp 8`.
- `invariantJetPolySpace`, `invariantJetPolySpace_eq_span_ssytOp`,
  `finrank_invariantJetPolySpace`, `invariantJetPolyBasis`: jet-characteristic basis and dimension.

## Source correspondence

- `main.tex`, Section 2.4–2.5 (lines 474–687): hierarchy basis,
  general dimension formula `N(n) = (n + 4)(n + 3)²(n + 2)²(n + 1) / 144`, explicit dimensions for
  `n = 1..4`, and generation of every spatial generalized symmetry by the nine recursion operators.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1712_02117

private lemma monDeg6_apply (m : Fin 6 →₀ ℕ) : monDeg6 m = m.sum fun _ k ↦ k := by rfl
private lemma qDeg6_apply (m : Fin 6 →₀ ℕ) : qDeg6 m = m 0 + m 1 + m 2 := by rfl
private lemma pDeg6_apply (m : Fin 6 →₀ ℕ) : pDeg6 m = m 3 + m 4 + m 5 := by rfl
private lemma qIdx_eq : qIdx 0 = 0 ∧ qIdx 1 = 1 ∧ qIdx 2 = 2 := ⟨rfl, rfl, rfl⟩
private lemma pIdx_eq : pIdx 0 = 3 ∧ pIdx 1 = 4 ∧ pIdx 2 = 5 := ⟨rfl, rfl, rfl⟩

private lemma qDeg6_add (m₁ m₂ : Fin 6 →₀ ℕ) : qDeg6 (m₁ + m₂) = qDeg6 m₁ + qDeg6 m₂ := by
  simp only [qDeg6_apply, Finsupp.add_apply]; omega

private lemma pDeg6_add (m₁ m₂ : Fin 6 →₀ ℕ) : pDeg6 (m₁ + m₂) = pDeg6 m₁ + pDeg6 m₂ := by
  simp only [pDeg6_apply, Finsupp.add_apply]; omega

private lemma monDeg6_eq_qDeg6_add_pDeg6 (m : Fin 6 →₀ ℕ) :
    monDeg6 m = qDeg6 m + pDeg6 m := by
  rw [monDeg6_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_six,
    qDeg6_apply, pDeg6_apply]
  omega

private lemma coeff_homogPart_eq (D : ℕ) (P : MvPolynomial (Fin 6) ℝ) (μ : Fin 6 →₀ ℕ) :
    (homogPart D P).coeff μ = if monDeg6 μ = D then P.coeff μ else 0 := by
  change (∑ ν ∈ P.support, if monDeg6 ν = D then MvPolynomial.monomial ν (P.coeff ν) else 0).coeff
      μ = _
  rw [MvPolynomial.coeff_sum]
  by_cases hmem : μ ∈ P.support
  · rw [Finset.sum_eq_single μ]
    · split_ifs <;> simp
    · intro ν _ hne; split_ifs <;> simp [MvPolynomial.coeff_monomial, hne]
    · intro hnm; exact absurd hmem hnm
  · rw [MvPolynomial.notMem_support_iff.mp hmem, ite_self]
    exact Finset.sum_eq_zero fun ν hν ↦ by
      split_ifs <;> simp [MvPolynomial.coeff_monomial, show ν ≠ μ from fun h ↦ hmem (h ▸ hν)]

/-! ### 1. Affine Plücker Straightening in `MvPolynomial (Fin 6) ℝ` -/

/-- `ℝ`-submodule of `MvPolynomial (Fin 6) ℝ` spanned by products of `n` affine `[I₂ | Q]`
Plücker minors `affineMinor`. -/
@[expose]
noncomputable def affineProdSpan (n : ℕ) : Submodule ℝ (MvPolynomial (Fin 6) ℝ) :=
  Submodule.span ℝ
    { P : MvPolynomial (Fin 6) ℝ | ∃ l : List PluckerPair,
        l.length = n ∧ (l.map (affineMinor (K := ℝ))).prod = P }

/-- Any product of at most `n` affine Plücker minors lies in `affineProdSpan n` (by padding with
`affineMinor (0, 1) = 1`). -/
theorem affineProd_mem_affineProdSpan_of_le {n : ℕ} {l : List PluckerPair}
    (hl : l.length ≤ n) : (l.map (affineMinor (K := ℝ))).prod ∈ affineProdSpan n := by
  let p01 : PluckerPair := ⟨(0, 1), by decide⟩
  let l' := l ++ List.replicate (n - l.length) p01
  have hlen : l'.length = n := by simp [l', hl]
  have hprod : (l'.map (affineMinor (K := ℝ))).prod = (l.map (affineMinor (K := ℝ))).prod := by
    simp only [l', List.map_append, List.map_replicate, List.prod_append, List.prod_replicate]
    rw [(affineMinor_apply (K := ℝ)).1, one_pow, mul_one]
  exact hprod ▸ Submodule.subset_span ⟨l', hlen, rfl⟩

private lemma affineProdSpan_mono {m n : ℕ} (hmn : m ≤ n) :
    affineProdSpan m ≤ affineProdSpan n :=
  Submodule.span_le.mpr fun _ ⟨l, hl, hP⟩ ↦
    hP ▸ affineProd_mem_affineProdSpan_of_le (l := l) (hl ▸ hmn)

private def pluckerRank (p : PluckerPair) : ℕ := 5 * p.1.1.val + p.1.2.val
private def pluckerWeight (l : List PluckerPair) : ℕ := (l.map fun p ↦ pluckerRank p ^ 2).sum

private lemma pluckerWeight_le (l : List PluckerPair) : pluckerWeight l ≤ 361 * l.length := by
  have hsq : ∀ q : PluckerPair, pluckerRank q ^ 2 ≤ 361 := by decide
  induction l with
  | nil => simp [pluckerWeight]
  | cons p ps ih =>
    simp only [pluckerWeight, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have := hsq p; omega

private lemma plucker_crossing_cases :
    ∀ p q : PluckerPair, p.1.1 < q.1.1 → q.1.2 < p.1.2 →
      (p = ⟨(0, 3), by decide⟩ ∧ q = ⟨(1, 2), by decide⟩) ∨
      (p = ⟨(0, 4), by decide⟩ ∧ q = ⟨(1, 2), by decide⟩) ∨
      (p = ⟨(0, 4), by decide⟩ ∧ q = ⟨(1, 3), by decide⟩) ∨
      (p = ⟨(0, 4), by decide⟩ ∧ q = ⟨(2, 3), by decide⟩) ∨
      (p = ⟨(1, 4), by decide⟩ ∧ q = ⟨(2, 3), by decide⟩) := by
  rintro ⟨⟨a, b⟩, _⟩ ⟨⟨c, d⟩, hcd⟩ hpq hcross
  have ha : a.val < c.val := hpq
  have hd : d.val < b.val := hcross
  have hcd' : c.val < d.val := hcd
  rcases (by omega : b.val = 3 ∨ b.val = 4) with hb | hb
  · have ha0 : a.val = 0 := by omega
    have hc1 : c.val = 1 := by omega
    have hd2 : d.val = 2 := by omega
    exact Or.inl ⟨PluckerPair.ext (Fin.ext ha0) (Fin.ext hb),
      PluckerPair.ext (Fin.ext hc1) (Fin.ext hd2)⟩
  · rcases (by omega : a.val = 0 ∨ a.val = 1) with ha0 | ha1
    · rcases (by omega : (c.val = 1 ∧ d.val = 2) ∨ (c.val = 1 ∧ d.val = 3) ∨
          (c.val = 2 ∧ d.val = 3)) with ⟨hc, hd'⟩ | ⟨hc, hd'⟩ | ⟨hc, hd'⟩
      · exact Or.inr (Or.inl ⟨PluckerPair.ext (Fin.ext ha0) (Fin.ext hb),
          PluckerPair.ext (Fin.ext hc) (Fin.ext hd')⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨PluckerPair.ext (Fin.ext ha0) (Fin.ext hb),
          PluckerPair.ext (Fin.ext hc) (Fin.ext hd')⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨PluckerPair.ext (Fin.ext ha0) (Fin.ext hb),
          PluckerPair.ext (Fin.ext hc) (Fin.ext hd')⟩)))
    · have hc2 : c.val = 2 := by omega
      have hd3 : d.val = 3 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨PluckerPair.ext (Fin.ext ha1) (Fin.ext hb),
        PluckerPair.ext (Fin.ext hc2) (Fin.ext hd3)⟩)))

private lemma affineMinor_crossing (p q : PluckerPair) (hpq : p.1.1 < q.1.1)
    (hcross : q.1.2 < p.1.2) :
    ∃ r₁ s₁ r₂ s₂ : PluckerPair,
      pluckerRank p ^ 2 + pluckerRank q ^ 2 < pluckerRank r₁ ^ 2 + pluckerRank s₁ ^ 2 ∧
      pluckerRank p ^ 2 + pluckerRank q ^ 2 < pluckerRank r₂ ^ 2 + pluckerRank s₂ ^ 2 ∧
      affineMinor (K := ℝ) p * affineMinor q =
        affineMinor r₁ * affineMinor s₁ - affineMinor r₂ * affineMinor s₂ := by
  have haff := affineMinor_apply (K := ℝ)
  rcases plucker_crossing_cases p q hpq hcross with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨(0, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(2, 3), by decide⟩,
      by decide, by decide, by simp [haff]; ring⟩
  · exact ⟨⟨(0, 2), by decide⟩, ⟨(1, 4), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(2, 4), by decide⟩,
      by decide, by decide, by simp [haff]; ring⟩
  · exact ⟨⟨(0, 3), by decide⟩, ⟨(1, 4), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(3, 4), by decide⟩,
      by decide, by decide, by simp [haff]; ring⟩
  · exact ⟨⟨(0, 3), by decide⟩, ⟨(2, 4), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(3, 4), by decide⟩,
      by decide, by decide, by simp [haff]; ring⟩
  · exact ⟨⟨(1, 3), by decide⟩, ⟨(2, 4), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(3, 4), by decide⟩,
      by decide, by decide, by simp [haff]; ring⟩

private lemma exists_adjacent_inv_of_not_monotone {n : ℕ} (f : Fin n → Fin 5)
    (h : ¬ Monotone f) : ∃ (i : ℕ) (hi : i + 1 < n), f ⟨i + 1, hi⟩ < f ⟨i, by omega⟩ := by
  by_contra hno; push Not at hno; apply h
  have hstep : ∀ k (a b : ℕ) (ha : a < n) (hb : b < n), b = a + k → f ⟨a, ha⟩ ≤ f ⟨b, hb⟩ := by
    intro k; induction k with
    | zero => intro a b ha hb hab; subst hab; exact le_rfl
    | succ k ih =>
      intro a b ha hb hab; subst hab
      exact (ih a (a + k) ha (by omega) rfl).trans (hno (a + k) hb)
  exact fun i j hij ↦ hstep (j.val - i.val) i.val j.val i.isLt j.isLt (by omega)

private lemma affineProd_mem_span_ssytAffineProd (n : ℕ) :
    ∀ (k : ℕ) (l : List PluckerPair), l.length = n → 361 * n - pluckerWeight l ≤ k →
      (l.map (affineMinor (K := ℝ))).prod ∈
        Submodule.span ℝ (Set.range (ssytAffineProd (K := ℝ) (n := n))) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro l hl hwt
    let s := l.insertionSort (· ≤ ·)
    have hperm : s.Perm l := List.perm_insertionSort (· ≤ ·) l
    have hslen : s.length = n := by rw [List.length_insertionSort, hl]
    have hprod_eq : (s.map (affineMinor (K := ℝ))).prod = (l.map (affineMinor (K := ℝ))).prod :=
      (hperm.map (affineMinor (K := ℝ))).prod_eq
    have hwt_eq : pluckerWeight s = pluckerWeight l := (hperm.map fun p ↦ pluckerRank p ^ 2).sum_eq
    have hpair := List.pairwise_iff_getElem.mp (List.sortedLE_insertionSort (l := l)).pairwise
    let f : Fin n → PluckerPair := fun i ↦ s[i.val]'(hslen ▸ i.isLt)
    have hmono1 : Monotone (fun i ↦ (f i).1.1) := fun i j hij ↦ by
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · rcases (pluckerPair_le_iff).mp
          (hpair i.val j.val (hslen ▸ i.isLt) (hslen ▸ j.isLt) (Fin.lt_def.mp hlt)) with
            h1 | ⟨h1, _⟩
        · exact le_of_lt h1
        · exact le_of_eq h1
    rw [← hprod_eq]
    by_cases hmono2 : Monotone (fun i ↦ (f i).1.2)
    · let T : SSYT2 n := ⟨f, hmono1, hmono2⟩
      refine Submodule.subset_span ⟨T, ?_⟩
      have hlist : List.ofFn (fun i : Fin n ↦ affineMinor (K := ℝ) (T.1 i)) =
          s.map (affineMinor (K := ℝ)) :=
        List.ext_getElem (by simp [hslen]) (fun i _ _ ↦ by simp [T, f])
      rw [ssytAffineProd_def, ← List.prod_ofFn, hlist]
    · obtain ⟨i, hi, hinv⟩ := exists_adjacent_inv_of_not_monotone (fun i ↦ (f i).1.2) hmono2
      have hi0 : i < s.length := hslen ▸ (by omega : i < n)
      have hi1 : i + 1 < s.length := hslen ▸ hi
      have hle_sij : s[i] ≤ s[i + 1] := hpair i (i + 1) hi0 hi1 (Nat.lt_succ_self i)
      have hp1 : (s[i]).1.1 < (s[i + 1]).1.1 := by
        rcases (pluckerPair_le_iff).mp hle_sij with h1 | ⟨_, h2⟩
        · exact h1
        · exact absurd hinv (not_lt_of_ge h2)
      obtain ⟨r₁, s₁, r₂, s₂, hinc1, hinc2, hrel⟩ :=
        affineMinor_crossing s[i] s[i + 1] hp1 hinv
      have hsplit : s = s.take i ++ s[i] :: s[i + 1] :: s.drop (i + 2) := by
        rw [← List.drop_eq_getElem_cons hi1, ← List.drop_eq_getElem_cons hi0,
          List.take_append_drop]
      let l₁ := s.take i ++ r₁ :: s₁ :: s.drop (i + 2)
      let l₂ := s.take i ++ r₂ :: s₂ :: s.drop (i + 2)
      have hlen1 : l₁.length = n := by simp [l₁, hslen]; omega
      have hlen2 : l₂.length = n := by simp [l₂, hslen]; omega
      have hsub_prod : (s.map (affineMinor (K := ℝ))).prod =
          (l₁.map (affineMinor (K := ℝ))).prod - (l₂.map (affineMinor (K := ℝ))).prod := by
        conv_lhs => rw [hsplit]
        simp only [l₁, l₂, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
        rw [← mul_assoc (affineMinor (K := ℝ) s[i]), hrel]; ring
      have hwt_sum : ∀ a b : PluckerPair, pluckerWeight (s.take i ++ a :: b :: s.drop (i + 2)) =
          pluckerWeight (s.take i) + (pluckerRank a ^ 2 + pluckerRank b ^ 2) +
            pluckerWeight (s.drop (i + 2)) := fun a b ↦ by
        simp only [pluckerWeight, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        omega
      have hwt_s : pluckerWeight s =
          pluckerWeight (s.take i) + (pluckerRank s[i] ^ 2 +
            pluckerRank s[i + 1] ^ 2) + pluckerWeight (s.drop (i + 2)) := by
        conv_lhs => rw [hsplit]; exact hwt_sum _ _
      have hle1 : pluckerWeight l₁ ≤ 361 * n := hlen1 ▸ pluckerWeight_le l₁
      have hle2 : pluckerWeight l₂ ≤ 361 * n := hlen2 ▸ pluckerWeight_le l₂
      have hwt1 : pluckerWeight l₁ > pluckerWeight s := by rw [hwt_sum, hwt_s]; omega
      have hwt2 : pluckerWeight l₂ > pluckerWeight s := by rw [hwt_sum, hwt_s]; omega
      rw [hsub_prod]
      exact Submodule.sub_mem _ (ih _ (by omega) l₁ hlen1 le_rfl)
        (ih _ (by omega) l₂ hlen2 le_rfl)

/-- The span `affineProdSpan n` of all `n`-fold products of affine `[I₂ | Q]` minors coincides with
the `ℝ`-span of the semistandard basis polynomials `ssytAffineProd T` (`T : SSYT2 n`). -/
theorem affineProdSpan_eq_span_ssytAffineProd (n : ℕ) :
    affineProdSpan n = Submodule.span ℝ (Set.range (ssytAffineProd (K := ℝ) (n := n))) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨l, hl, rfl⟩
    exact affineProd_mem_span_ssytAffineProd n (361 * n - pluckerWeight l) l hl le_rfl
  · rintro _ ⟨T, rfl⟩
    refine Submodule.subset_span ⟨List.ofFn T.1, List.length_ofFn, ?_⟩
    rw [List.map_ofFn, List.prod_ofFn, ssytAffineProd_def]; rfl

/-! ### 2. Fischer Inner Product and `sl₂` Weight Bound -/

/-- Lowering derivation `E_{12} = q₀ ∂_{p₀} + q₁ ∂_{p₁} + q₂ ∂_{p₂}` on `MvPolynomial (Fin 6) ℝ`,
adjoint to `e21Deriv` with respect to `fischerInner`. -/
@[expose]
noncomputable def e12Deriv (P : MvPolynomial (Fin 6) ℝ) : MvPolynomial (Fin 6) ℝ :=
  MvPolynomial.X 0 * MvPolynomial.pderiv 3 P +
    MvPolynomial.X 1 * MvPolynomial.pderiv 4 P +
    MvPolynomial.X 2 * MvPolynomial.pderiv 5 P

theorem e12Deriv_def (P : MvPolynomial (Fin 6) ℝ) :
    e12Deriv P = MvPolynomial.X 0 * MvPolynomial.pderiv 3 P +
      MvPolynomial.X 1 * MvPolynomial.pderiv 4 P +
      MvPolynomial.X 2 * MvPolynomial.pderiv 5 P := by rfl

private noncomputable def e12LM : Module.End ℝ (MvPolynomial (Fin 6) ℝ) where
  toFun := e12Deriv
  map_add' P Q := by simp only [e12Deriv, map_add, mul_add]; abel
  map_smul' r P := by simp only [e12Deriv, Derivation.map_smul, mul_smul_comm, smul_add]; rfl

private noncomputable def e21LM : Module.End ℝ (MvPolynomial (Fin 6) ℝ) where
  toFun := e21Deriv
  map_add' P Q := by simp only [e21Deriv_def, map_add, mul_add]; abel
  map_smul' r P := by simp only [e21Deriv_def, Derivation.map_smul, mul_smul_comm, smul_add]; rfl

private lemma e12LM_pow (k : ℕ) (P : MvPolynomial (Fin 6) ℝ) : (e12LM ^ k) P = e12Deriv^[k] P := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Function.iterate_succ_apply', ← ih]; rfl

private lemma e21LM_pow (k : ℕ) (P : MvPolynomial (Fin 6) ℝ) : (e21LM ^ k) P = e21Deriv^[k] P := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Function.iterate_succ_apply', ← ih]; rfl

private lemma e12Deriv_mul (P Q : MvPolynomial (Fin 6) ℝ) :
    e12Deriv (P * Q) = e12Deriv P * Q + P * e12Deriv Q := by
  simp only [e12Deriv, Derivation.leibniz, smul_eq_mul]; ring

/-- Predicate asserting that `P : MvPolynomial (Fin 6) ℝ` is `(a, b)`-bihomogeneous in the `q`
and `p` variables. -/
@[expose]
def IsBihomog (a b : ℕ) (P : MvPolynomial (Fin 6) ℝ) : Prop :=
  ∀ μ ∈ P.support, qDeg6 μ = a ∧ pDeg6 μ = b

private lemma isBihomog_add {a b : ℕ} {P Q : MvPolynomial (Fin 6) ℝ}
    (hP : IsBihomog a b P) (hQ : IsBihomog a b Q) : IsBihomog a b (P + Q) := fun μ hμ ↦
  (Finset.mem_union.mp (MvPolynomial.support_add hμ)).elim (hP μ) (hQ μ)

private lemma isBihomog_sub {a b : ℕ} {P Q : MvPolynomial (Fin 6) ℝ}
    (hP : IsBihomog a b P) (hQ : IsBihomog a b Q) : IsBihomog a b (P - Q) := by
  rw [sub_eq_add_neg]
  exact isBihomog_add hP (fun μ hμ ↦ hQ μ (by rwa [MvPolynomial.support_neg] at hμ))

private lemma support_pderiv_mem {j : Fin 6} {P : MvPolynomial (Fin 6) ℝ} {μ : Fin 6 →₀ ℕ}
    (hμ : μ ∈ (MvPolynomial.pderiv j P).support) : μ + Finsupp.single j 1 ∈ P.support := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hμ
  exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hμ)

private lemma support_X_mul_mem {i : Fin 6} {Q : MvPolynomial (Fin 6) ℝ} {μ : Fin 6 →₀ ℕ}
    (hμ : μ ∈ (MvPolynomial.X i * Q).support) :
    Finsupp.single i 1 ≤ μ ∧ μ - Finsupp.single i 1 ∈ Q.support := by
  classical
  rw [MvPolynomial.mem_support_iff, MvPolynomial.X, MvPolynomial.coeff_monomial_mul', one_mul] at hμ
  by_cases hle : Finsupp.single i 1 ≤ μ
  · exact ⟨hle, MvPolynomial.mem_support_iff.mpr (by simpa [hle] using hμ)⟩
  · exfalso; simp [hle] at hμ

private lemma isBihomog_X_mul_pderiv {a b : ℕ} {P : MvPolynomial (Fin 6) ℝ}
    (hP : IsBihomog a b P) (i j : Fin 6) :
    IsBihomog (a + qDeg6 (Finsupp.single i 1) - qDeg6 (Finsupp.single j 1))
      (b + pDeg6 (Finsupp.single i 1) - pDeg6 (Finsupp.single j 1))
      (MvPolynomial.X i * MvPolynomial.pderiv j P) := by
  intro μ hμ
  obtain ⟨hle, hν⟩ := support_X_mul_mem hμ
  obtain ⟨hq, hp⟩ := hP _ (support_pderiv_mem hν)
  have heq : (μ - Finsupp.single i 1 + Finsupp.single j 1) + Finsupp.single i 1 =
      μ + Finsupp.single j 1 := by rw [add_right_comm, tsub_add_cancel_of_le hle]
  have hq' := congrArg qDeg6 heq
  have hp' := congrArg pDeg6 heq
  simp only [qDeg6_add, pDeg6_add, hq, hp] at hq' hp'
  omega

private lemma qDeg6_single_q (r : Fin 3) : qDeg6 (Finsupp.single (qIdx r) 1) = 1 := by
  have h := qIdx_eq; fin_cases r <;> simp [qDeg6_apply, h.1, h.2.1, h.2.2]
private lemma pDeg6_single_q (r : Fin 3) : pDeg6 (Finsupp.single (qIdx r) 1) = 0 := by
  have h := qIdx_eq; fin_cases r <;> simp [pDeg6_apply, h.1, h.2.1, h.2.2]
private lemma qDeg6_single_p (r : Fin 3) : qDeg6 (Finsupp.single (pIdx r) 1) = 0 := by
  have h := pIdx_eq; fin_cases r <;> simp [qDeg6_apply, h.1, h.2.1, h.2.2]
private lemma pDeg6_single_p (r : Fin 3) : pDeg6 (Finsupp.single (pIdx r) 1) = 1 := by
  have h := pIdx_eq; fin_cases r <;> simp [pDeg6_apply, h.1, h.2.1, h.2.2]

private lemma isBihomog_e12Deriv {a b : ℕ} {P : MvPolynomial (Fin 6) ℝ} (hP : IsBihomog a b P) :
    IsBihomog (a + 1) (b - 1) (e12Deriv P) := by
  have ht (r : Fin 3) : IsBihomog (a + 1) (b - 1)
      (MvPolynomial.X (qIdx r) * MvPolynomial.pderiv (pIdx r) P) := by
    simpa [qDeg6_single_q, pDeg6_single_q, qDeg6_single_p, pDeg6_single_p] using
      isBihomog_X_mul_pderiv hP (qIdx r) (pIdx r)
  exact isBihomog_add (isBihomog_add (ht 0) (ht 1)) (ht 2)

private lemma isBihomog_e21Deriv {a b : ℕ} {P : MvPolynomial (Fin 6) ℝ} (hP : IsBihomog a b P) :
    IsBihomog (a - 1) (b + 1) (e21Deriv P) := by
  have ht (r : Fin 3) : IsBihomog (a - 1) (b + 1)
      (MvPolynomial.X (pIdx r) * MvPolynomial.pderiv (qIdx r) P) := by
    simpa [qDeg6_single_q, pDeg6_single_q, qDeg6_single_p, pDeg6_single_p] using
      isBihomog_X_mul_pderiv hP (pIdx r) (qIdx r)
  rw [e21Deriv_def]
  exact isBihomog_add (isBihomog_add (ht 0) (ht 1)) (ht 2)

private lemma isBihomog_iterate_e12Deriv {a b : ℕ} {P : MvPolynomial (Fin 6) ℝ}
    (hP : IsBihomog a b P) (k : ℕ) : IsBihomog (a + k) (b - k) (e12Deriv^[k] P) := by
  induction k with
  | zero => simpa using hP
  | succ k ih =>
    rw [Function.iterate_succ_apply', show a + (k + 1) = a + k + 1 by omega,
      show b - (k + 1) = b - k - 1 by omega]
    exact isBihomog_e12Deriv ih

private lemma iterate_e12Deriv_eq_zero_of_gt {a b k : ℕ} {P : MvPolynomial (Fin 6) ℝ}
    (hP : IsBihomog a b P) (hk : b < k) : e12Deriv^[k] P = 0 := by
  have hzero : ∀ c (Q : MvPolynomial (Fin 6) ℝ), IsBihomog c 0 Q → e12Deriv Q = 0 := by
    intro c Q hQ
    have hz (r : Fin 3) : MvPolynomial.pderiv (pIdx r) Q = 0 := by
      ext μ; rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      by_contra hnz
      have hp := (hQ _ (support_pderiv_mem (MvPolynomial.mem_support_iff.mpr hnz))).2
      rw [pDeg6_add, pDeg6_single_p] at hp; omega
    rw [e12Deriv_def, show (3 : Fin 6) = pIdx 0 from rfl, show (4 : Fin 6) = pIdx 1 from rfl,
      show (5 : Fin 6) = pIdx 2 from rfl, hz 0, hz 1, hz 2]
    simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
  induction m with
  | zero =>
    rw [add_zero, Function.iterate_succ_apply']
    exact hzero _ _ (by simpa using isBihomog_iterate_e12Deriv hP b)
  | succ m ih =>
    rw [← add_assoc, Function.iterate_succ_apply', ih (by omega),
      show e12Deriv 0 = e12LM 0 from rfl, map_zero]

private noncomputable def eulerQ (P : MvPolynomial (Fin 6) ℝ) : MvPolynomial (Fin 6) ℝ :=
  MvPolynomial.X 0 * MvPolynomial.pderiv 0 P +
    MvPolynomial.X 1 * MvPolynomial.pderiv 1 P +
    MvPolynomial.X 2 * MvPolynomial.pderiv 2 P

private noncomputable def eulerP (P : MvPolynomial (Fin 6) ℝ) : MvPolynomial (Fin 6) ℝ :=
  MvPolynomial.X 3 * MvPolynomial.pderiv 3 P +
    MvPolynomial.X 4 * MvPolynomial.pderiv 4 P +
    MvPolynomial.X 5 * MvPolynomial.pderiv 5 P

private lemma X_mul_pderiv_monomial (i : Fin 6) (μ : Fin 6 →₀ ℕ) (c : ℝ) :
    MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.monomial μ c) =
      (μ i : ℝ) • MvPolynomial.monomial μ c := by
  rw [MvPolynomial.pderiv_monomial]
  by_cases h0 : μ i = 0
  · simp [h0]
  · have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h0)
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      add_tsub_cancel_of_le hle, mul_comm c, ← smul_eq_mul, ← MvPolynomial.smul_monomial]

private lemma eulerQ_of_isBihomog {a b : ℕ} {P : MvPolynomial (Fin 6) ℝ} (hP : IsBihomog a b P) :
    eulerQ P = (a : ℝ) • P := by
  conv_lhs => rw [P.as_sum]
  simp only [eulerQ, map_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  conv_rhs => rw [P.as_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  simp only [X_mul_pderiv_monomial, ← add_smul, ← Nat.cast_add]
  rw [show μ 0 + μ 1 + μ 2 = qDeg6 μ from rfl, (hP μ hμ).1]

private lemma eulerP_of_isBihomog {a b : ℕ} {P : MvPolynomial (Fin 6) ℝ} (hP : IsBihomog a b P) :
    eulerP P = (b : ℝ) • P := by
  conv_lhs => rw [P.as_sum]
  simp only [eulerP, map_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  conv_rhs => rw [P.as_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  simp only [X_mul_pderiv_monomial, ← add_smul, ← Nat.cast_add]
  rw [show μ 3 + μ 4 + μ 5 = pDeg6 μ from rfl, (hP μ hμ).2]

private lemma e21Deriv_e12Deriv_sub_of_isBihomog {a b : ℕ} {P : MvPolynomial (Fin 6) ℝ}
    (hP : IsBihomog a b P) :
    e21Deriv (e12Deriv P) - e12Deriv (e21Deriv P) = ((b : ℝ) - (a : ℝ)) • P := by
  have hcomm : e21Deriv (e12Deriv P) - e12Deriv (e21Deriv P) = eulerP P - eulerQ P := by
    simp only [e21Deriv_def, e12Deriv_def, eulerP, eulerQ, map_add, Derivation.leibniz, smul_eq_mul,
      MvPolynomial.pderiv_X, Pi.single_apply, Fin.reduceEq, ↓reduceIte]
    rw [MvPolynomial.pderiv_comm 0 3, MvPolynomial.pderiv_comm 0 4, MvPolynomial.pderiv_comm 0 5,
      MvPolynomial.pderiv_comm 1 3, MvPolynomial.pderiv_comm 1 4, MvPolynomial.pderiv_comm 1 5,
      MvPolynomial.pderiv_comm 2 3, MvPolynomial.pderiv_comm 2 4, MvPolynomial.pderiv_comm 2 5]
    ring
  rw [hcomm, eulerP_of_isBihomog hP, eulerQ_of_isBihomog hP, sub_smul]

private noncomputable def sl2Coeff (a b k : ℕ) : ℝ :=
  (k : ℝ) * ((b : ℝ) - (a : ℝ) - ((k - 1 : ℕ) : ℝ))

private lemma e21Deriv_iterate_e12Deriv_one {a b k : ℕ} {Q : MvPolynomial (Fin 6) ℝ}
    (hQ : IsBihomog a b Q) (he : e21Deriv Q = 0) (hk : 1 ≤ k) :
    e21Deriv (e12Deriv^[k] Q) = sl2Coeff a b k • e12Deriv^[k - 1] Q := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [Nat.zero_add, Function.iterate_one, Function.iterate_zero_apply]
      simp only [sl2Coeff, Nat.cast_one, Nat.sub_self, Nat.cast_zero, sub_zero, one_mul]
      have h := e21Deriv_e12Deriv_sub_of_isBihomog hQ
      rwa [he, show e12Deriv 0 = e12LM 0 from rfl, map_zero, sub_zero] at h
    | succ k =>
      by_cases hle : k + 1 ≤ b
      · have hsub := e21Deriv_e12Deriv_sub_of_isBihomog (isBihomog_iterate_e12Deriv hQ (k + 1))
        have hih := ih (Nat.succ_pos k)
        simp only [Nat.add_sub_cancel] at hih
        rw [Function.iterate_succ_apply', eq_add_of_sub_eq' hsub, hih,
          show ∀ r X, e12Deriv (r • X) = r • e12Deriv X from fun r X ↦ e12LM.map_smul r X,
          ← Function.iterate_succ_apply' e12Deriv k Q, Nat.succ_eq_add_one, ← add_smul,
          Nat.add_sub_cancel]
        congr 1
        have hcast : ((b - (k + 1) : ℕ) : ℝ) = (b : ℝ) - ((k + 1 : ℕ) : ℝ) := Nat.cast_sub hle
        simp only [sl2Coeff, Nat.add_sub_cancel, hcast]; push_cast; ring
      · have h0 : e12Deriv^[k + 1] Q = 0 :=
          iterate_e12Deriv_eq_zero_of_gt hQ (Nat.lt_of_not_le hle)
        rw [Function.iterate_succ_apply' e12Deriv (k + 1) Q, Nat.add_sub_cancel, h0,
          show e12Deriv 0 = e12LM 0 from rfl, map_zero,
          show e21Deriv 0 = e21LM 0 from rfl, map_zero, smul_zero]

/-- Positive-definite Fock/Fischer inner product on `MvPolynomial (Fin 6) ℝ`, making `X i`
adjoint to `pderiv i` and `e12Deriv` adjoint to `e21Deriv`. -/
@[expose]
noncomputable def fischerInner (f g : MvPolynomial (Fin 6) ℝ) : ℝ :=
  ∑ μ ∈ f.support ∪ g.support,
    (∏ i : Fin 6, (Nat.factorial (μ i) : ℝ)) * f.coeff μ * g.coeff μ

private lemma fischerInner_eq_sum_of_subset {f g : MvPolynomial (Fin 6) ℝ}
    {S : Finset (Fin 6 →₀ ℕ)} (hS : f.support ∪ g.support ⊆ S) :
    fischerInner f g =
      ∑ μ ∈ S, (∏ i : Fin 6, (Nat.factorial (μ i) : ℝ)) * f.coeff μ * g.coeff μ :=
  Finset.sum_subset hS fun μ _ hmem ↦ by
    simp [MvPolynomial.notMem_support_iff.mp fun h ↦ hmem (Finset.mem_union_left _ h)]

private lemma fischerInner_comm (f g : MvPolynomial (Fin 6) ℝ) :
    fischerInner f g = fischerInner g f := by
  simp only [fischerInner, Finset.union_comm]
  exact Finset.sum_congr rfl fun μ _ ↦ by ring

private lemma fischerInner_add_left (f₁ f₂ g : MvPolynomial (Fin 6) ℝ) :
    fischerInner (f₁ + f₂) g = fischerInner f₁ g + fischerInner f₂ g := by
  classical
  let S := f₁.support ∪ f₂.support ∪ g.support
  have h12 : (f₁ + f₂).support ∪ g.support ⊆ S :=
    Finset.union_subset (MvPolynomial.support_add.trans (Finset.union_subset
      (Finset.subset_union_left.trans Finset.subset_union_left)
      (Finset.subset_union_right.trans Finset.subset_union_left))) Finset.subset_union_right
  rw [fischerInner_eq_sum_of_subset h12,
    fischerInner_eq_sum_of_subset (Finset.union_subset
      (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right),
    fischerInner_eq_sum_of_subset (Finset.union_subset
      (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun μ _ ↦ by
    rw [DFunLike.congr_fun (AddMonoidAlgebra.coeff_add f₁ f₂) μ, Finsupp.add_apply]; ring

private lemma fischerInner_smul_left (r : ℝ) (f g : MvPolynomial (Fin 6) ℝ) :
    fischerInner (r • f) g = r * fischerInner f g := by
  rw [fischerInner_eq_sum_of_subset
      (Finset.union_subset (MvPolynomial.support_smul.trans Finset.subset_union_left)
        Finset.subset_union_right), fischerInner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul]; ring

private lemma fischerInner_zero_left (g : MvPolynomial (Fin 6) ℝ) : fischerInner 0 g = 0 := by
  have h := fischerInner_smul_left 0 0 g; rwa [zero_smul, zero_mul] at h

private lemma fischerInner_zero_right (f : MvPolynomial (Fin 6) ℝ) : fischerInner f 0 = 0 := by
  rw [fischerInner_comm, fischerInner_zero_left]

private lemma fischerInner_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 6) ℝ) (g : MvPolynomial (Fin 6) ℝ) :
    fischerInner (∑ i ∈ s, f i) g = ∑ i ∈ s, fischerInner (f i) g := by
  classical
  induction s using Finset.induction with
  | empty => simp [fischerInner_zero_left]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, fischerInner_add_left, ih]

private lemma fischerInner_self_nonneg (f : MvPolynomial (Fin 6) ℝ) : 0 ≤ fischerInner f f := by
  rw [fischerInner, Finset.union_idempotent]
  refine Finset.sum_nonneg fun μ _ ↦ ?_
  rw [mul_assoc, ← sq]
  exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (sq_nonneg _)

private lemma fischerInner_self_pos {f : MvPolynomial (Fin 6) ℝ} (hf : f ≠ 0) :
    0 < fischerInner f f := by
  rw [fischerInner, Finset.union_idempotent]
  obtain ⟨μ₀, hμ₀⟩ := MvPolynomial.support_nonempty.mpr hf
  refine Finset.sum_pos' (fun μ _ ↦ ?_) ⟨μ₀, hμ₀, ?_⟩
  · rw [mul_assoc, ← sq]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (sq_nonneg _)
  · rw [mul_assoc, ← sq]
    exact mul_pos (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))
      (sq_pos_of_ne_zero (MvPolynomial.mem_support_iff.mp hμ₀))

private lemma prod_factorial_add_single (α : Fin 6 →₀ ℕ) (j : Fin 6) :
    (∏ i : Fin 6, (Nat.factorial ((α + Finsupp.single j (1 : ℕ)) i) : ℝ)) =
      ((α j + 1 : ℕ) : ℝ) * ∏ i : Fin 6, (Nat.factorial (α i) : ℝ) := by
  rw [← Finset.mul_prod_erase Finset.univ
      (fun i ↦ (Nat.factorial ((α + Finsupp.single j (1 : ℕ)) i) : ℝ)) (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ
      (fun i ↦ (Nat.factorial (α i) : ℝ)) (Finset.mem_univ j)]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul]
  rw [mul_assoc]; congr 2
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]

private lemma fischerInner_X_mul (j : Fin 6) (f g : MvPolynomial (Fin 6) ℝ) :
    fischerInner (MvPolynomial.X j * f) g = fischerInner f (MvPolynomial.pderiv j g) := by
  classical
  have hmon (α β : Fin 6 →₀ ℕ) (c d : ℝ) :
      fischerInner (MvPolynomial.monomial α c) (MvPolynomial.monomial β d) =
        if α = β then (∏ i : Fin 6, (Nat.factorial (α i) : ℝ)) * c * d else 0 := by
    have hsub : (MvPolynomial.monomial α c).support ∪ (MvPolynomial.monomial β d).support ⊆
        ({α, β} : Finset (Fin 6 →₀ ℕ)) :=
      Finset.union_subset
        (MvPolynomial.support_monomial_subset.trans (Finset.singleton_subset_iff.mpr (by simp)))
        (MvPolynomial.support_monomial_subset.trans (Finset.singleton_subset_iff.mpr (by simp)))
    rw [fischerInner_eq_sum_of_subset hsub]
    by_cases hab : α = β
    · subst hab; simp [MvPolynomial.coeff_monomial]
    · rw [ite_eq_right hab, Finset.sum_pair hab]
      simp [MvPolynomial.coeff_monomial, hab, Ne.symm hab]
  have hstep (α β : Fin 6 →₀ ℕ) (c d : ℝ) :
      fischerInner (MvPolynomial.X j * MvPolynomial.monomial α c) (MvPolynomial.monomial β d) =
        fischerInner (MvPolynomial.monomial α c)
          (MvPolynomial.pderiv j (MvPolynomial.monomial β d)) := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm (Finsupp.single j 1),
      MvPolynomial.pderiv_monomial, hmon, hmon]
    by_cases hβ0 : β j = 0
    · have hne : α + Finsupp.single j 1 ≠ β := fun h ↦ by
        have := congrArg (fun u : Fin 6 →₀ ℕ ↦ u j) h; simp [hβ0] at this
      simp [hne, hβ0]
    · have hle : Finsupp.single j 1 ≤ β := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hβ0)
      have hiff : α + Finsupp.single j 1 = β ↔ α = β - Finsupp.single j 1 :=
        ⟨fun h ↦ by rw [← h, add_tsub_cancel_right], fun h ↦ by rw [h, tsub_add_cancel_of_le hle]⟩
      by_cases heq : α + Finsupp.single j 1 = β
      · rw [ite_eq_left heq, ite_eq_left (hiff.mp heq), ← heq]
        rw [prod_factorial_add_single]
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]
        ring
      · rw [ite_eq_right heq, ite_eq_right (mt hiff.mpr heq)]
  conv_lhs => rw [f.as_sum, g.as_sum, Finset.mul_sum, fischerInner_sum_left]
  conv_rhs => rw [f.as_sum, g.as_sum, map_sum, fischerInner_sum_left]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [fischerInner_comm, fischerInner_sum_left, fischerInner_comm (MvPolynomial.monomial α _),
    fischerInner_sum_left]
  exact Finset.sum_congr rfl fun β _ ↦ by rw [fischerInner_comm, hstep, fischerInner_comm]

/-- `e12Deriv` and `e21Deriv` are formal adjoints under `fischerInner`. -/
theorem fischerInner_e12Deriv (f g : MvPolynomial (Fin 6) ℝ) :
    fischerInner (e12Deriv f) g = fischerInner f (e21Deriv g) := by
  have hterm (q p : Fin 6) :
      fischerInner (MvPolynomial.X q * MvPolynomial.pderiv p f) g =
        fischerInner f (MvPolynomial.X p * MvPolynomial.pderiv q g) := by
    rw [fischerInner_X_mul, fischerInner_comm, ← fischerInner_X_mul, fischerInner_comm]
  rw [e12Deriv_def, e21Deriv_def, fischerInner_add_left, fischerInner_add_left,
    fischerInner_comm f, fischerInner_add_left, fischerInner_add_left,
    fischerInner_comm _ f, fischerInner_comm _ f, fischerInner_comm _ f,
    hterm 0 3, hterm 1 4, hterm 2 5]

private lemma fischerInner_iterate_e12Deriv (k : ℕ) (f g : MvPolynomial (Fin 6) ℝ) :
    fischerInner (e12Deriv^[k] f) g = fischerInner f (e21Deriv^[k] g) := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, fischerInner_e12Deriv, ih]

/-- Weight bound for `ker e21Deriv`: if `Q` is `(a, b)`-bihomogeneous with `e21Deriv Q = 0` and
`e12Deriv^[k] Q ≠ 0`, then `a + k ≤ b`. -/
theorem bihomog_le_of_ker_e21 {a b k : ℕ} {Q : MvPolynomial (Fin 6) ℝ}
    (hQ : IsBihomog a b Q) (he : e21Deriv Q = 0) (hne : e12Deriv^[k] Q ≠ 0) : a + k ≤ b := by
  cases k with
  | zero =>
    have h0 := fischerInner_self_nonneg (e12Deriv Q)
    rw [fischerInner_e12Deriv] at h0
    have hcom := e21Deriv_e12Deriv_sub_of_isBihomog hQ
    rw [he, show e12Deriv 0 = e12LM 0 from rfl, map_zero, sub_zero] at hcom
    rw [hcom, fischerInner_comm, fischerInner_smul_left] at h0
    have hdiff := nonneg_of_mul_nonneg_left h0 (fischerInner_self_pos (by simpa using hne))
    have hle : (a : ℝ) ≤ (b : ℝ) := by linarith
    exact_mod_cast hle
  | succ k =>
    have hprev : e12Deriv^[k] Q ≠ 0 := fun hz ↦
      hne (by rw [Function.iterate_succ_apply', hz, show e12Deriv 0 = e12LM 0 from rfl, map_zero])
    have hpos := fischerInner_self_pos hne
    rw [Function.iterate_succ_apply', fischerInner_e12Deriv,
      ← Function.iterate_succ_apply' e12Deriv k Q,
      e21Deriv_iterate_e12Deriv_one hQ he (Nat.succ_pos k), fischerInner_comm,
      fischerInner_smul_left, Nat.succ_sub_one] at hpos
    have hc := pos_of_mul_pos_left hpos (fischerInner_self_pos hprev).le
    rw [sl2Coeff, Nat.succ_sub_one] at hc
    have hdiff : 0 < (b : ℝ) - (a : ℝ) - (k : ℝ) :=
      pos_of_mul_pos_right hc (Nat.cast_pos.mpr (Nat.succ_pos k)).le
    have hltR : ((a + k : ℕ) : ℝ) < (b : ℝ) := by push_cast; linarith
    have hlt : a + k < b := by exact_mod_cast hltR
    omega

private lemma e21Deriv_iterate_e12Deriv_sub {a b k s : ℕ} {Q : MvPolynomial (Fin 6) ℝ}
    (hQ : IsBihomog a b Q) (he : e21Deriv Q = 0) (hsk : s ≤ k) :
    ∃ c : ℝ, (e12Deriv^[k] Q ≠ 0 → 0 < c) ∧
      e21Deriv^[s] (e12Deriv^[k] Q) = c • e12Deriv^[k - s] Q := by
  induction s with
  | zero => exact ⟨1, fun _ ↦ zero_lt_one, by simp⟩
  | succ s ih =>
    obtain ⟨c, hcpos, hceq⟩ := ih (Nat.le_of_succ_le hsk)
    rw [Function.iterate_succ_apply', hceq, show ∀ r X, e21Deriv (r • X) = r • e21Deriv X from
      fun r X ↦ e21LM.map_smul r X, e21Deriv_iterate_e12Deriv_one hQ he (by omega), smul_smul,
      show k - s - 1 = k - (s + 1) by omega]
    refine ⟨c * sl2Coeff a b (k - s), fun hne ↦ ?_, rfl⟩
    have hbd := bihomog_le_of_ker_e21 hQ he hne
    have hcast : ((k - s - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (show k - s - 1 < k by omega)
    have hba : (a : ℝ) + (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbd
    exact mul_pos (hcpos hne) (mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith))

private lemma fischerInner_iter_e12_eq_zero_of_lt {j k : ℕ} (hjk : j < k)
    {Q₁ Q₂ : MvPolynomial (Fin 6) ℝ} {a₂ b₂ : ℕ}
    (hQ₂ : IsBihomog a₂ b₂ Q₂) (he₁ : e21Deriv Q₁ = 0) (he₂ : e21Deriv Q₂ = 0) :
    fischerInner (e12Deriv^[j] Q₁) (e12Deriv^[k] Q₂) = 0 := by
  obtain ⟨c, _, hceq⟩ := e21Deriv_iterate_e12Deriv_sub hQ₂ he₂ hjk.le
  rw [fischerInner_iterate_e12Deriv, hceq, fischerInner_comm, fischerInner_smul_left,
    show k - j = (k - j - 1) + 1 by omega, Function.iterate_succ_apply',
    fischerInner_e12Deriv, he₁, fischerInner_zero_right, mul_zero]

private noncomputable def bihomogSubmodule (a b : ℕ) : Submodule ℝ (MvPolynomial (Fin 6) ℝ) where
  carrier := { P | IsBihomog a b P }
  zero_mem' _ h := by simp at h
  add_mem' hP hQ := isBihomog_add hP hQ
  smul_mem' _ _ hP μ hμ := hP μ (MvPolynomial.support_smul hμ)

private lemma finiteDimensional_bihomogSubmodule (a b : ℕ) :
    FiniteDimensional ℝ (bihomogSubmodule a b) := by
  let idxOf : (Fin 6 → Fin (a + b + 1)) → (Fin 6 →₀ ℕ) := fun f ↦
    Finsupp.equivFunOnFinite.symm fun i ↦ (f i).val
  let S : Finset (MvPolynomial (Fin 6) ℝ) :=
    (Finset.univ : Finset (Fin 6 → Fin (a + b + 1))).image fun f ↦
      MvPolynomial.monomial (idxOf f) (1 : ℝ)
  let U : Submodule ℝ (MvPolynomial (Fin 6) ℝ) :=
    Submodule.span ℝ (S : Set (MvPolynomial (Fin 6) ℝ))
  have hle : bihomogSubmodule a b ≤ U := by
    intro P hP; rw [P.as_sum]
    refine Submodule.sum_mem U fun μ hμ ↦ ?_
    rw [show MvPolynomial.monomial μ (P.coeff μ) = P.coeff μ • MvPolynomial.monomial μ (1 : ℝ) by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
    refine Submodule.smul_mem U (P.coeff μ) (Submodule.subset_span (Finset.mem_image.mpr ?_))
    have hlt (i : Fin 6) : μ i < a + b + 1 := by
      have h1 : μ i ≤ ∑ j : Fin 6, μ j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have h2 : ∑ j : Fin 6, μ j = a + b := by
        have hq := (hP μ hμ).1; have hp := (hP μ hμ).2
        rw [qDeg6_apply] at hq; rw [pDeg6_apply] at hp
        rw [Fin.sum_univ_six]; omega
      omega
    exact ⟨fun i ↦ ⟨μ i, hlt i⟩, Finset.mem_univ _, by congr 1; ext i; simp [idxOf]⟩
  have hfinU : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ S.finite_toSet
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private lemma bihomog_ker_sup_range (d m : ℕ) :
    ∀ P ∈ bihomogSubmodule (d + 1) m,
      ∃ Q R : MvPolynomial (Fin 6) ℝ,
        IsBihomog (d + 1) m Q ∧ e21Deriv Q = 0 ∧ IsBihomog d (m + 1) R ∧ P = Q + e12Deriv R := by
  have hfin1 : FiniteDimensional ℝ (bihomogSubmodule (d + 1) m) :=
    finiteDimensional_bihomogSubmodule (d + 1) m
  have hfin2 : FiniteDimensional ℝ (bihomogSubmodule d (m + 1)) :=
    finiteDimensional_bihomogSubmodule d (m + 1)
  let e21V : bihomogSubmodule (d + 1) m →ₗ[ℝ] bihomogSubmodule d (m + 1) :=
    { toFun := fun P ↦ ⟨e21Deriv P.1, isBihomog_e21Deriv P.2⟩
      map_add' := fun P Q ↦ Subtype.ext (e21LM.map_add P.1 Q.1)
      map_smul' := fun r P ↦ Subtype.ext (e21LM.map_smul r P.1) }
  let e12V : bihomogSubmodule d (m + 1) →ₗ[ℝ] bihomogSubmodule (d + 1) m :=
    { toFun := fun R ↦ ⟨e12Deriv R.1, isBihomog_e12Deriv R.2⟩
      map_add' := fun P Q ↦ Subtype.ext (e12LM.map_add P.1 Q.1)
      map_smul' := fun r P ↦ Subtype.ext (e12LM.map_smul r P.1) }
  have hdisj : Disjoint (LinearMap.ker e21V) (LinearMap.range e12V) := by
    rw [Submodule.disjoint_def]
    rintro u hker ⟨v, rfl⟩
    have hz : fischerInner (e12Deriv v.1) (e12Deriv v.1) = 0 := by
      rw [fischerInner_e12Deriv]
      have h0 : e21Deriv (e12Deriv v.1) = 0 := congrArg Subtype.val hker
      rw [h0, fischerInner_zero_right]
    exact Subtype.ext (by by_contra hne; exact ne_of_gt (fischerInner_self_pos hne) hz)
  have hle1 :
      Module.finrank ℝ (LinearMap.range e12V) ≤ Module.finrank ℝ (LinearMap.range e21V) := by
    let φ := e21V.comp (LinearMap.range e12V).subtype
    have hker : LinearMap.ker φ = ⊥ := by
      rw [eq_bot_iff]; intro u hu
      exact Subtype.ext (hdisj.le_bot ⟨hu, u.2⟩)
    rw [← LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker)]
    exact Submodule.finrank_mono (by rintro w ⟨u, rfl⟩; exact ⟨u.1, rfl⟩)
  have hle2 :
      Module.finrank ℝ (LinearMap.range e21V) ≤ Module.finrank ℝ (LinearMap.range e12V) := by
    let ψ := e12V.comp (LinearMap.range e21V).subtype
    have hker : LinearMap.ker ψ = ⊥ := by
      rw [eq_bot_iff]; intro w hw
      rcases w with ⟨w0, ⟨u, rfl⟩⟩
      have hz : fischerInner (e21Deriv u.1) (e21Deriv u.1) = 0 := by
        rw [fischerInner_comm, ← fischerInner_e12Deriv]
        have h0 : e12Deriv (e21Deriv u.1) = 0 := congrArg Subtype.val hw
        rw [h0, fischerInner_zero_left]
      exact Subtype.ext (Subtype.ext
        (by by_contra hne; exact ne_of_gt (fischerInner_self_pos hne) hz))
    rw [← LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker)]
    exact Submodule.finrank_mono (by rintro u ⟨w, rfl⟩; exact ⟨w.1, rfl⟩)
  have htop : LinearMap.ker e21V ⊔ LinearMap.range e12V = ⊤ :=
    Submodule.eq_top_of_disjoint _ _ (by
      have h := LinearMap.finrank_range_add_finrank_ker e21V
      omega) hdisj
  intro P hP
  obtain ⟨q, hq, r, ⟨R, rfl⟩, hqr⟩ := Submodule.mem_sup.mp (htop.symm ▸ Submodule.mem_top :
    (⟨P, hP⟩ : bihomogSubmodule (d + 1) m) ∈ LinearMap.ker e21V ⊔ LinearMap.range e12V)
  exact ⟨q.1, R.1, q.2, congrArg Subtype.val hq, R.2, (congrArg Subtype.val hqr).symm⟩

private lemma sl2_nilpotent_decomp {d m n : ℕ} {P : MvPolynomial (Fin 6) ℝ}
    (hP : IsBihomog d m P) (hnil : e21Deriv^[n - m + 1] P = 0) :
    ∃ Q : ℕ → MvPolynomial (Fin 6) ℝ,
      (∀ k ≤ min d (n - m), IsBihomog (d - k) (m + k) (Q k) ∧ e21Deriv (Q k) = 0) ∧
      P = ∑ k ∈ Finset.range (min d (n - m) + 1), e12Deriv^[k] (Q k) := by
  have hdec : ∀ (d' m' : ℕ) (P' : MvPolynomial (Fin 6) ℝ), IsBihomog d' m' P' →
      ∃ Q : ℕ → MvPolynomial (Fin 6) ℝ,
        (∀ k ≤ d', IsBihomog (d' - k) (m' + k) (Q k) ∧ e21Deriv (Q k) = 0) ∧
        P' = ∑ k ∈ Finset.range (d' + 1), e12Deriv^[k] (Q k) := by
    intro d'; induction d' with
    | zero =>
      intro m' P' hP'
      refine ⟨fun _ ↦ P', fun k hk ↦ by
        obtain rfl : k = 0 := by omega
        refine ⟨hP', ?_⟩
        have hz (r : Fin 3) : MvPolynomial.pderiv (qIdx r) P' = 0 := by
          ext μ; rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
          by_contra hnz
          have hq := (hP' _ (support_pderiv_mem (MvPolynomial.mem_support_iff.mpr hnz))).1
          rw [qDeg6_add, qDeg6_single_q] at hq; omega
        rw [e21Deriv_def, show (0 : Fin 6) = qIdx 0 from rfl, show (1 : Fin 6) = qIdx 1 from rfl,
          show (2 : Fin 6) = qIdx 2 from rfl, hz 0, hz 1, hz 2]; simp, by simp⟩
    | succ d' ih =>
      intro m' P' hP'
      obtain ⟨Q₀, R, hQ₀, heQ₀, hR, hPR⟩ := bihomog_ker_sup_range d' m' P' hP'
      obtain ⟨Q', hQ', hRQ'⟩ := ih (m' + 1) R hR
      let Q : ℕ → MvPolynomial (Fin 6) ℝ | 0 => Q₀ | k + 1 => Q' k
      refine ⟨Q, fun k hk ↦ ?_, ?_⟩
      · cases k with
        | zero => exact ⟨hQ₀, heQ₀⟩
        | succ k =>
          simpa [Q, show d' + 1 - (k + 1) = d' - k by omega,
            show m' + (k + 1) = m' + 1 + k by omega] using hQ' k (Nat.le_of_succ_le_succ hk)
      · rw [Finset.sum_range_succ', hPR, hRQ',
          show ∀ s (f : ℕ → MvPolynomial (Fin 6) ℝ), e12Deriv (∑ i ∈ s, f i) =
            ∑ i ∈ s, e12Deriv (f i) from fun s f ↦ map_sum e12LM f s]
        simp only [Q, Function.iterate_zero, id_eq, Function.iterate_succ_apply']
        rw [add_comm]
  obtain ⟨Q, hQ, hsum⟩ := hdec d m P hP
  set s := n - m + 1
  have hzero : ∀ k ≤ d, s ≤ k → e12Deriv^[k] (Q k) = 0 := by
    intro k hkd hsk; by_contra hne
    have hsum_s : ∑ j ∈ Finset.range (d + 1), e21Deriv^[s] (e12Deriv^[j] (Q j)) = 0 := by
      simp_rw [← e21LM_pow]; rw [← map_sum, e21LM_pow, ← hsum, hnil]
    have he12_nz : e12Deriv^[k - s] (Q k) ≠ 0 := fun hz ↦ hne (by
      rw [show e12Deriv^[k] (Q k) = e12Deriv^[s] (e12Deriv^[k - s] (Q k)) by
        rw [← Function.iterate_add_apply, show s + (k - s) = k by omega], hz,
        ← e12LM_pow, map_zero])
    have hfi := congrArg (fun X ↦ fischerInner X (e12Deriv^[k - s] (Q k))) hsum_s
    rw [fischerInner_sum_left, fischerInner_zero_left] at hfi
    have hsingle : (∑ j ∈ Finset.range (d + 1),
        fischerInner (e21Deriv^[s] (e12Deriv^[j] (Q j))) (e12Deriv^[k - s] (Q k))) =
        fischerInner (e21Deriv^[s] (e12Deriv^[k] (Q k))) (e12Deriv^[k - s] (Q k)) := by
      refine Finset.sum_eq_single k (fun j hj hjk ↦ ?_)
        (fun hnk ↦ absurd (Finset.mem_range.mpr (by omega)) hnk)
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hjs : s ≤ j
      · obtain ⟨cj, _, hcj⟩ := e21Deriv_iterate_e12Deriv_sub (hQ j hjd).1 (hQ j hjd).2 hjs
        rw [hcj, fischerInner_smul_left]
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · rw [fischerInner_iter_e12_eq_zero_of_lt (by omega) (hQ k hkd).1 (hQ j hjd).2
            (hQ k hkd).2, mul_zero]
        · rw [fischerInner_comm, fischerInner_iter_e12_eq_zero_of_lt (by omega) (hQ j hjd).1
            (hQ k hkd).2 (hQ j hjd).2, mul_zero]
      · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_not_le hjs)
        obtain ⟨cj, _, hcj⟩ := e21Deriv_iterate_e12Deriv_sub (hQ j hjd).1 (hQ j hjd).2 le_rfl
        have heq0 : e21Deriv^[s] (e12Deriv^[j] (Q j)) = 0 := by
          rw [hr, show j + r + 1 = r + 1 + j by omega, Function.iterate_add_apply, hcj,
            Nat.sub_self, Function.iterate_zero_apply, ← e21LM_pow, map_smul, e21LM_pow,
            Function.iterate_succ_apply, (hQ j hjd).2, ← e21LM_pow, map_zero, smul_zero]
        rw [heq0, fischerInner_zero_left]
    rw [hsingle] at hfi
    obtain ⟨ck, hck_pos, hck_eq⟩ := e21Deriv_iterate_e12Deriv_sub (hQ k hkd).1 (hQ k hkd).2 hsk
    rw [hck_eq, fischerInner_smul_left] at hfi
    linarith [mul_pos (hck_pos hne) (fischerInner_self_pos he12_nz)]
  refine ⟨Q, fun k hk ↦ hQ k (hk.trans (min_le_left _ _)), ?_⟩
  rw [hsum]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left _ _))) ?_).symm
  intro k hk hnk
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact hzero k hkd (by by_contra hlt; exact hnk (Finset.mem_range.mpr (by omega)))

/-! ### 3. `ker e21Deriv` Capelli Identity and Minor Span -/

private lemma affineMinor_mul_mem_affineProdSpan {p : PluckerPair} {k : ℕ}
    {P : MvPolynomial (Fin 6) ℝ} (hP : P ∈ affineProdSpan k) :
    affineMinor (K := ℝ) p * P ∈ affineProdSpan (k + 1) := by
  induction hP using Submodule.span_induction with
  | mem _ hx => rcases hx with ⟨l, rfl, rfl⟩; exact Submodule.subset_span ⟨p :: l, by simp, rfl⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ihx ihy => rw [mul_add]; exact Submodule.add_mem _ ihx ihy
  | smul r _ _ ihx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ihx

private lemma affineMinor_pow_mem_affineProdSpan (p : PluckerPair) (k : ℕ) :
    affineMinor (K := ℝ) p ^ k ∈ affineProdSpan k := by
  induction k with
  | zero => simpa using affineProd_mem_affineProdSpan_of_le (n := 0) (l := []) le_rfl
  | succ k ih => rw [pow_succ']; exact affineMinor_mul_mem_affineProdSpan ih

private lemma affineProdSpan_mul_mem {a b : ℕ} {P Q : MvPolynomial (Fin 6) ℝ}
    (hP : P ∈ affineProdSpan a) (hQ : Q ∈ affineProdSpan b) :
    P * Q ∈ affineProdSpan (a + b) := by
  induction hP using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨l₁, hl₁, rfl⟩
    induction hQ using Submodule.span_induction with
    | mem _ hy =>
      rcases hy with ⟨l₂, hl₂, rfl⟩
      exact Submodule.subset_span ⟨l₁ ++ l₂, by simp [hl₁, hl₂], by simp⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ iha ihb => rw [mul_add]; exact Submodule.add_mem _ iha ihb
    | smul r _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ iha ihb => rw [add_mul]; exact Submodule.add_mem _ iha ihb
  | smul r _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih

private lemma iterate_e12Deriv_mem_affineProdSpan (j : ℕ) {k : ℕ} {P : MvPolynomial (Fin 6) ℝ}
    (hP : P ∈ affineProdSpan k) : e12Deriv^[j] P ∈ affineProdSpan k := by
  have he12_gen (p : PluckerPair) : e12Deriv (affineMinor (K := ℝ) p) = 0 ∨
      ∃ q : PluckerPair, e12Deriv (affineMinor (K := ℝ) p) = -affineMinor (K := ℝ) q := by
    have haff := affineMinor_apply (K := ℝ)
    rcases p with ⟨⟨a, b⟩, hab⟩
    fin_cases a
    · fin_cases b
      · exact absurd hab (by decide)
      · left; simp [e12Deriv, haff]
      · exact Or.inr ⟨⟨(1, 2), by decide⟩, by simp [e12Deriv, haff]⟩
      · exact Or.inr ⟨⟨(1, 3), by decide⟩, by simp [e12Deriv, haff]⟩
      · exact Or.inr ⟨⟨(1, 4), by decide⟩, by simp [e12Deriv, haff]⟩
    · fin_cases b <;> first | exact absurd hab (by decide) | (left; simp [e12Deriv, haff])
    · fin_cases b <;> first | exact absurd hab (by decide) | (left; simp [e12Deriv, haff]; ring)
    · fin_cases b <;> first | exact absurd hab (by decide) | (left; simp [e12Deriv, haff]; ring)
    · fin_cases b <;> exact absurd hab (by decide)
  have he12_step {Q : MvPolynomial (Fin 6) ℝ} (hQ : Q ∈ affineProdSpan k) :
      e12Deriv Q ∈ affineProdSpan k := by
    have hl : ∀ l : List PluckerPair,
        e12Deriv ((l.map (affineMinor (K := ℝ))).prod) ∈ affineProdSpan l.length := fun l ↦ by
      induction l with
      | nil => simp [e12Deriv]
      | cons p ps ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, e12Deriv_mul]
        refine Submodule.add_mem _ ?_ (affineMinor_mul_mem_affineProdSpan ih)
        rcases he12_gen p with hz | ⟨q, hq⟩
        · rw [hz, zero_mul]; exact Submodule.zero_mem _
        · rw [hq, neg_mul]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨q :: ps, rfl, rfl⟩)
    induction hQ using Submodule.span_induction with
    | mem _ hx => rcases hx with ⟨l, rfl, rfl⟩; exact hl l
    | zero => rw [show e12Deriv 0 = e12LM 0 from rfl, map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ihx ihy =>
      rw [show ∀ A B, e12Deriv (A + B) = e12LM (A + B) from fun _ _ ↦ rfl, map_add]
      exact Submodule.add_mem _ ihx ihy
    | smul r _ _ ihx =>
      rw [show ∀ (c : ℝ) A, e12Deriv (c • A) = e12LM (c • A) from fun _ _ ↦ rfl, map_smul]
      exact Submodule.smul_mem _ r ihx
  induction j with
  | zero => exact hP
  | succ j ih => rw [Function.iterate_succ_apply']; exact he12_step ih

private noncomputable def capelliDelta (r s : Fin 3) (P : MvPolynomial (Fin 6) ℝ) :
    MvPolynomial (Fin 6) ℝ :=
  MvPolynomial.pderiv (qIdx r) (MvPolynomial.pderiv (pIdx s) P) -
    MvPolynomial.pderiv (qIdx s) (MvPolynomial.pderiv (pIdx r) P)

private lemma isBihomog_capelliDelta {a b : ℕ} {P : MvPolynomial (Fin 6) ℝ}
    (hP : IsBihomog (a + 1) b P) (r s : Fin 3) : IsBihomog a (b - 1) (capelliDelta r s P) := by
  have hpq (u v : Fin 3) :
      IsBihomog a (b - 1) (MvPolynomial.pderiv (qIdx u) (MvPolynomial.pderiv (pIdx v) P)) := by
    intro μ hμ
    obtain ⟨hq, hp⟩ := hP _ (support_pderiv_mem (support_pderiv_mem hμ))
    rw [qDeg6_add, qDeg6_add, qDeg6_single_q, qDeg6_single_p] at hq
    rw [pDeg6_add, pDeg6_add, pDeg6_single_q, pDeg6_single_p] at hp
    omega
  exact isBihomog_sub (hpq r s) (hpq s r)

private lemma e21Deriv_sub (A B : MvPolynomial (Fin 6) ℝ) :
    e21Deriv (A - B) = e21Deriv A - e21Deriv B :=
  e21LM.map_sub A B

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

private lemma pderiv_qIdx_e21Deriv (r : Fin 3) (P : MvPolynomial (Fin 6) ℝ) :
    MvPolynomial.pderiv (qIdx r) (e21Deriv P) =
      e21Deriv (MvPolynomial.pderiv (qIdx r) P) := by
  have hq := qIdx_eq
  rcases fin3_cases r with rfl | rfl | rfl
  · rw [hq.1]
    simp only [e21Deriv_def, map_add, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X,
      Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
    rw [MvPolynomial.pderiv_comm 0 1, MvPolynomial.pderiv_comm 0 2]
  · rw [hq.2.1]
    simp only [e21Deriv_def, map_add, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X,
      Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
    rw [MvPolynomial.pderiv_comm 1 0, MvPolynomial.pderiv_comm 1 2]
  · rw [hq.2.2]
    simp only [e21Deriv_def, map_add, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X,
      Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
    rw [MvPolynomial.pderiv_comm 2 0, MvPolynomial.pderiv_comm 2 1]

private lemma pderiv_pIdx_e21Deriv (s : Fin 3) (P : MvPolynomial (Fin 6) ℝ) :
    MvPolynomial.pderiv (pIdx s) (e21Deriv P) =
      e21Deriv (MvPolynomial.pderiv (pIdx s) P) + MvPolynomial.pderiv (qIdx s) P := by
  have hq := qIdx_eq; have hp := pIdx_eq
  rcases fin3_cases s with rfl | rfl | rfl
  · rw [hq.1, hp.1]
    simp only [e21Deriv_def, map_add, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X,
      Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, add_zero]
    rw [MvPolynomial.pderiv_comm 3 0, MvPolynomial.pderiv_comm 3 1,
      MvPolynomial.pderiv_comm 3 2]; ring
  · rw [hq.2.1, hp.2.1]
    simp only [e21Deriv_def, map_add, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X,
      Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, add_zero]
    rw [MvPolynomial.pderiv_comm 4 0, MvPolynomial.pderiv_comm 4 1,
      MvPolynomial.pderiv_comm 4 2]; ring
  · rw [hq.2.2, hp.2.2]
    simp only [e21Deriv_def, map_add, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X,
      Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, add_zero]
    rw [MvPolynomial.pderiv_comm 5 0, MvPolynomial.pderiv_comm 5 1,
      MvPolynomial.pderiv_comm 5 2]; ring

private lemma e21Deriv_capelliDelta (r s : Fin 3) (P : MvPolynomial (Fin 6) ℝ) :
    e21Deriv (capelliDelta r s P) = capelliDelta r s (e21Deriv P) := by
  simp only [capelliDelta, pderiv_pIdx_e21Deriv, pderiv_qIdx_e21Deriv, map_add]
  rw [e21Deriv_sub, MvPolynomial.pderiv_comm (qIdx r) (qIdx s) P]
  ring

private lemma capelli_identity (P : MvPolynomial (Fin 6) ℝ) :
    affineMinor (K := ℝ) ⟨(2, 3), by decide⟩ * capelliDelta 0 1 P +
      affineMinor (K := ℝ) ⟨(2, 4), by decide⟩ * capelliDelta 0 2 P +
      affineMinor (K := ℝ) ⟨(3, 4), by decide⟩ * capelliDelta 1 2 P +
      e12Deriv (e21Deriv P) = eulerQ P + eulerP (eulerQ P) := by
  have haff := affineMinor_apply (K := ℝ)
  have hq := qIdx_eq; have hp := pIdx_eq
  simp only [haff, capelliDelta, hq.1, hq.2.1, hq.2.2, hp.1, hp.2.1, hp.2.2,
    e12Deriv_def, e21Deriv_def, eulerP, eulerQ, map_add, Derivation.leibniz, smul_eq_mul,
    MvPolynomial.pderiv_X, Pi.single_apply, Fin.reduceEq, ↓reduceIte]
  rw [MvPolynomial.pderiv_comm 0 4, MvPolynomial.pderiv_comm 1 3, MvPolynomial.pderiv_comm 0 5,
    MvPolynomial.pderiv_comm 2 3, MvPolynomial.pderiv_comm 1 5, MvPolynomial.pderiv_comm 2 4]
  ring

private lemma ker_e21Deriv_mem_affineProdSpan :
    ∀ (a b : ℕ) (Q : MvPolynomial (Fin 6) ℝ),
      IsBihomog a b Q → e21Deriv Q = 0 → Q ∈ affineProdSpan b := by
  intro a; induction a with
  | zero =>
    intro b Q hQ _; rw [Q.as_sum]
    refine Submodule.sum_mem _ fun μ hμ ↦ ?_
    rw [show MvPolynomial.monomial μ (Q.coeff μ) = Q.coeff μ • MvPolynomial.monomial μ (1 : ℝ) by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨hq, hp⟩ := hQ μ hμ
    have hm0 : μ 0 = 0 := by rw [qDeg6_apply] at hq; omega
    have hm1 : μ 1 = 0 := by rw [qDeg6_apply] at hq; omega
    have hm2 : μ 2 = 0 := by rw [qDeg6_apply] at hq; omega
    have haff := affineMinor_apply (K := ℝ)
    have hprod : MvPolynomial.monomial μ (1 : ℝ) =
        affineMinor (K := ℝ) ⟨(0, 2), by decide⟩ ^ μ 3 *
          (affineMinor (K := ℝ) ⟨(0, 3), by decide⟩ ^ μ 4 *
            affineMinor (K := ℝ) ⟨(0, 4), by decide⟩ ^ μ 5) := by
      rw [haff.2.1, haff.2.2.1, haff.2.2.2.1, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul]
      refine congrArg (fun ν ↦ MvPolynomial.monomial ν (1 : ℝ)) (Finsupp.ext fun i ↦ ?_)
      fin_cases i
      · simp [hm0]
      · simp [hm1]
      · simp [hm2]
      · simp
      · simp
      · simp
    rw [hprod, show b = μ 3 + (μ 4 + μ 5) by rw [pDeg6_apply] at hp; omega]
    exact affineProdSpan_mul_mem (affineMinor_pow_mem_affineProdSpan _ _)
      (affineProdSpan_mul_mem (affineMinor_pow_mem_affineProdSpan _ _)
        (affineMinor_pow_mem_affineProdSpan _ _))
  | succ a ih =>
    intro b Q hQ he
    by_cases hQ0 : Q = 0
    · rw [hQ0]; exact Submodule.zero_mem _
    · have hle : a + 1 ≤ b := bihomog_le_of_ker_e21 (k := 0) hQ he (by simpa using hQ0)
      have hb0 : 0 < b := by omega
      have hcap := capelli_identity Q
      rw [he, show e12Deriv 0 = e12LM 0 from rfl, map_zero, add_zero, eulerQ_of_isBihomog hQ,
        eulerP_of_isBihomog (fun μ hμ ↦ hQ μ (MvPolynomial.support_smul hμ)), smul_smul] at hcap
      have hd (r s : Fin 3) : e21Deriv (capelliDelta r s Q) = 0 := by
        rw [e21Deriv_capelliDelta, he]; simp [capelliDelta]
      have hsum_mem :
          affineMinor (K := ℝ) ⟨(2, 3), by decide⟩ * capelliDelta 0 1 Q +
            affineMinor (K := ℝ) ⟨(2, 4), by decide⟩ * capelliDelta 0 2 Q +
            affineMinor (K := ℝ) ⟨(3, 4), by decide⟩ * capelliDelta 1 2 Q ∈
              affineProdSpan b := by
        rw [show b = (b - 1) + 1 by omega]
        exact Submodule.add_mem _ (Submodule.add_mem _
          (affineMinor_mul_mem_affineProdSpan (ih _ _ (isBihomog_capelliDelta hQ 0 1) (hd 0 1)))
          (affineMinor_mul_mem_affineProdSpan (ih _ _ (isBihomog_capelliDelta hQ 0 2) (hd 0 2))))
          (affineMinor_mul_mem_affineProdSpan (ih _ _ (isBihomog_capelliDelta hQ 1 2) (hd 1 2)))
      rw [hcap, show ((a + 1 : ℕ) : ℝ) • Q + ((b : ℝ) * ((a + 1 : ℕ) : ℝ)) • Q =
          (((b : ℝ) + 1) * ((a + 1 : ℕ) : ℝ)) • Q by
        rw [← add_smul]; congr 1; ring] at hsum_mem
      have hc : ((b : ℝ) + 1) * ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hinv := Submodule.smul_mem (affineProdSpan b) (((b : ℝ) + 1) * ((a + 1 : ℕ) : ℝ))⁻¹
        hsum_mem
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hinv

/-- Every `(d, m)`-bihomogeneous polynomial with `m ≤ n` annihilated by `e21Deriv^[n - m + 1]`
lies in the `ℝ`-span of `ssytAffineProd T` (`T : SSYT2 n`). -/
theorem bihomog_nilpotent_mem_span_ssytAffineProd {d m n : ℕ} {P : MvPolynomial (Fin 6) ℝ}
    (hP : IsBihomog d m P) (hmn : m ≤ n) (hnil : e21Deriv^[n - m + 1] P = 0) :
    P ∈ Submodule.span ℝ (Set.range (ssytAffineProd (K := ℝ) (n := n))) := by
  rw [← affineProdSpan_eq_span_ssytAffineProd n]
  obtain ⟨Q, hQ, hsum⟩ := sl2_nilpotent_decomp hP hnil
  rw [hsum]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  have hkm : k ≤ min d (n - m) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact affineProdSpan_mono (by omega) (iterate_e12Deriv_mem_affineProdSpan k
    (ker_e21Deriv_mem_affineProdSpan (d - k) (m + k) (Q k) (hQ k hkm).1 (hQ k hkm).2))

/-! ### 4. Descent to `heatSymmSpace n` and Main Dimension Theorems -/

private lemma coeff_add_apply (P Q : MvPolynomial (Fin 6) ℝ) (μ : Fin 6 →₀ ℕ) :
    (P + Q).coeff μ = P.coeff μ + Q.coeff μ := by
  rw [DFunLike.congr_fun (AddMonoidAlgebra.coeff_add P Q) μ, Finsupp.add_apply]

private noncomputable def homogPartLM (D : ℕ) : Module.End ℝ (MvPolynomial (Fin 6) ℝ) where
  toFun := homogPart D
  map_add' P Q := by
    ext μ
    rw [coeff_homogPart_eq, coeff_add_apply, coeff_add_apply,
      coeff_homogPart_eq, coeff_homogPart_eq]
    split_ifs <;> simp
  map_smul' r P := by
    ext μ; simp only [coeff_homogPart_eq, MvPolynomial.coeff_smul, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

private lemma homogPart_sum {ι : Type*} (D : ℕ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin 6) ℝ) :
    homogPart D (∑ i ∈ s, f i) = ∑ i ∈ s, homogPart D (f i) :=
  map_sum (homogPartLM D) f s

private lemma homogPart_smul (D : ℕ) (r : ℝ) (P : MvPolynomial (Fin 6) ℝ) :
    homogPart D (r • P) = r • homogPart D P :=
  (homogPartLM D).map_smul r P

private lemma homogPart_eq_sum_bihomogPart (D : ℕ) (P : MvPolynomial (Fin 6) ℝ) :
    homogPart D P = ∑ m ∈ Finset.range (D + 1), bihomogPart (D - m) m P := by
  ext μ
  rw [coeff_homogPart_eq, MvPolynomial.coeff_sum]
  simp_rw [coeff_bihomogPart]
  by_cases hD : monDeg6 μ = D
  · rw [ite_eq_left hD, Finset.sum_eq_single (pDeg6 μ)]
    · have hq : qDeg6 μ = D - pDeg6 μ := by have := monDeg6_eq_qDeg6_add_pDeg6 μ; omega
      simp [hq]
    · intro m _ hm; rw [ite_eq_right (fun ⟨_, hp⟩ ↦ hm hp.symm)]
    · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]
      have := monDeg6_eq_qDeg6_add_pDeg6 μ; omega
  · rw [ite_eq_right hD]; symm
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmD : m ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact ite_eq_right fun ⟨hq, hp⟩ ↦ hD (by rw [monDeg6_eq_qDeg6_add_pDeg6, hq, hp]; omega)

private lemma mem_span_ssytOp_of_deg_le (n : ℕ) :
    ∀ (D : ℕ) (R : spatialOp), R ∈ heatSymmSpace n →
      (∀ μ ∈ (evalAtZero R).support, monDeg6 μ ≤ D) →
      R ∈ Submodule.span ℝ (Set.range (ssytOp (n := n))) := by
  intro D; induction D using Nat.strongRecOn with
  | ind D ih =>
    intro R hR hdeg
    let Ptop := homogPart D (evalAtZero R)
    have hPtop_mem : Ptop ∈ Submodule.span ℝ (Set.range (ssytAffineProd (K := ℝ) (n := n))) := by
      rw [show Ptop = homogPart D (evalAtZero R) from rfl, homogPart_eq_sum_bihomogPart]
      refine Submodule.sum_mem _ fun m hm ↦ ?_
      have hmD : m ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have he21 := e21_pow_bihomog_top_eq_zero hR hdeg (D - m) m (by omega)
      by_cases hmn : m ≤ n
      · refine bihomog_nilpotent_mem_span_ssytAffineProd (d := D - m) ?_ hmn (he21.2 hmn)
        intro μ hμ; rw [MvPolynomial.mem_support_iff, coeff_bihomogPart] at hμ
        by_contra hnot; exact hμ (ite_eq_right hnot)
      · rw [he21.1 (Nat.lt_of_not_le hmn)]; exact Submodule.zero_mem _
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hPtop_mem
    let cTop : SSYT2 n → ℝ := fun T ↦ if ssytDeg T = D then c T else 0
    have hPtop_top : Ptop = ∑ T : SSYT2 n, cTop T • ssytAffineProd (K := ℝ) T := by
      have hidem : homogPart D Ptop = Ptop := by
        ext μ; rw [coeff_homogPart_eq, coeff_homogPart_eq]; split_ifs <;> simp
      have hssyt (T : SSYT2 n) : homogPart D (ssytAffineProd (K := ℝ) T) =
          if ssytDeg T = D then ssytAffineProd (K := ℝ) T else 0 := by
        have hhom := (isHomogLead_evalAtZero_ssytOp T).1
        ext μ; rw [coeff_homogPart_eq]
        by_cases hT : ssytDeg T = D
        · rw [ite_eq_left hT]
          by_cases hm : μ ∈ (ssytAffineProd (K := ℝ) T).support
          · rw [ite_eq_left ((hhom μ hm).trans hT)]
          · rw [MvPolynomial.notMem_support_iff.mp hm, ite_self]
        · rw [ite_eq_right hT, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
          by_cases hm : μ ∈ (ssytAffineProd (K := ℝ) T).support
          · exact ite_eq_right fun heq ↦ hT ((hhom μ hm).symm.trans heq)
          · rw [MvPolynomial.notMem_support_iff.mp hm, ite_self]
      rw [← hidem, ← hc, homogPart_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [homogPart_smul, hssyt]
      by_cases hT : ssytDeg T = D <;> simp [cTop, hT]
    let S : spatialOp := ∑ T : SSYT2 n, cTop T • ssytOp T
    have hS_span : S ∈ Submodule.span ℝ (Set.range (ssytOp (n := n))) :=
      Submodule.sum_mem _ fun T _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, rfl⟩)
    have hRS_heat : R - S ∈ heatSymmSpace n :=
      Submodule.sub_mem _ hR (Submodule.sum_mem _ fun T _ ↦
        Submodule.smul_mem _ _ (ssytOp_mem_heatSymmSpace T))
    have hev_lt : ∀ μ ∈ (evalAtZero (R - S)).support, monDeg6 μ < D := by
      have hdiff : evalAtZero (R - S) = (evalAtZero R - Ptop) -
          ∑ T : SSYT2 n, cTop T • (evalAtZero (ssytOp T) - ssytAffineProd (K := ℝ) T) := by
        rw [map_sub, map_sum, hPtop_top]
        simp only [map_smul, smul_sub, Finset.sum_sub_distrib]; abel
      intro μ hμ; rw [hdiff] at hμ
      rcases Finset.mem_union.mp (MvPolynomial.support_sub (Fin 6) _ _ hμ) with h1 | h2
      · rcases Finset.mem_union.mp (MvPolynomial.support_sub (Fin 6) _ _ h1) with hRμ | hPμ
        · have hle := hdeg μ hRμ
          have hne : monDeg6 μ ≠ D := fun heq ↦ by
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, coeff_homogPart_eq,
              ite_eq_left heq, sub_self] at h1
            exact h1 rfl
          omega
        · rw [MvPolynomial.mem_support_iff, coeff_homogPart_eq] at hPμ
          by_contra hge
          have hne : monDeg6 μ ≠ D := fun heq ↦ by
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, coeff_homogPart_eq,
              ite_eq_left heq, sub_self] at h1
            exact h1 rfl
          exact hPμ (ite_eq_right hne)
      · obtain ⟨T, _, hTμ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h2)
        by_cases hcT : cTop T = 0
        · simp [hcT] at hTμ
        · have hdegT : ssytDeg T = D := by
            by_contra hne; exact hcT (by simp [cTop, hne])
          exact hdegT ▸ (isHomogLead_evalAtZero_ssytOp T).2 μ (MvPolynomial.support_smul hTμ)
    cases D with
    | zero =>
      have hsupp : (evalAtZero (R - S)).support = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ Nat.not_lt_zero _ (hev_lt μ hμ)
      have hRS0 := evalAtZero_injective_on_heatKernel hRS_heat.1
        (MvPolynomial.support_eq_empty.mp hsupp)
      rwa [sub_eq_zero.mp hRS0]
    | succ D' =>
      have hRS_span := ih D' (Nat.lt_succ_self D') (R - S) hRS_heat
        (fun μ hμ ↦ Nat.lt_succ_iff.mp (hev_lt μ hμ))
      have hadd := Submodule.add_mem _ hRS_span hS_span
      rwa [sub_add_cancel] at hadd

/-- **Hierarchy basis spanning theorem**: the semistandard tableau operators `ssytOp T`
(`T : SSYT2 n`) span the full symmetry subspace `heatSymmSpace n` over `ℝ`. -/
theorem span_ssytOp_eq_heatSymmSpace (n : ℕ) :
    Submodule.span ℝ (Set.range (ssytOp (n := n))) = heatSymmSpace n := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨T, rfl⟩; exact ssytOp_mem_heatSymmSpace T
  · intro R hR
    exact mem_span_ssytOp_of_deg_le n ((evalAtZero R).support.sup monDeg6) R hR
      (fun μ hμ ↦ Finset.le_sup hμ)

/-- Explicit `SSYT2 n`-indexed `ℝ`-basis of `heatSymmSpace n` given by `ssytOp`. -/
@[expose]
noncomputable def ssytOpBasis (n : ℕ) : Module.Basis (SSYT2 n) ℝ (heatSymmSpace n) :=
  let v : SSYT2 n → heatSymmSpace n := fun T ↦ ⟨ssytOp T, ssytOp_mem_heatSymmSpace T⟩
  have hli : LinearIndependent ℝ v :=
    LinearIndependent.of_comp (heatSymmSpace n).subtype (linearIndependent_ssytOp n)
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    have hmap : Submodule.map (heatSymmSpace n).subtype (Submodule.span ℝ (Set.range v)) =
        Submodule.map (heatSymmSpace n).subtype (⊤ : Submodule ℝ (heatSymmSpace n)) := by
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
      exact span_ssytOp_eq_heatSymmSpace n
    exact le_of_eq
      (Submodule.map_injective_of_injective (heatSymmSpace n).injective_subtype hmap).symm
  Module.Basis.mk hli hspan

@[simp] theorem ssytOpBasis_apply (n : ℕ) (T : SSYT2 n) :
    (ssytOpBasis n T : spatialOp) = ssytOp T := by simp [ssytOpBasis]

/-- The dimension of `heatSymmSpace n` equals `Fintype.card (SSYT2 n)`. -/
theorem finrank_heatSymmSpace_eq_card_ssyt2 (n : ℕ) :
    Module.finrank ℝ (heatSymmSpace n) = Fintype.card (SSYT2 n) := by
  rw [← span_ssytOp_eq_heatSymmSpace n, finrank_span_eq_card (linearIndependent_ssytOp n)]

/-- **Main dimension theorem**: for every order `n : ℕ`, the space `heatSymmSpace n` of spatial
generalized symmetries of the `(3+1)`-dimensional diffusion equation has exact `ℝ`-dimension
`N(n) = (n + 4)(n + 3)²(n + 2)²(n + 1) / 144`. -/
theorem finrank_heatSymmSpace (n : ℕ) :
    Module.finrank ℝ (heatSymmSpace n) =
      (n + 4) * (n + 3) ^ 2 * (n + 2) ^ 2 * (n + 1) / 144 := by
  rw [finrank_heatSymmSpace_eq_card_ssyt2, card_ssyt2_eq_poly]

/-- Explicit dimensions of `heatSymmSpace n` for `n = 0, 1, 2, 3, 4` (`1, 10, 50, 175, 490`). -/
theorem finrank_heatSymmSpace_small :
    Module.finrank ℝ (heatSymmSpace 0) = 1 ∧
      Module.finrank ℝ (heatSymmSpace 1) = 10 ∧
      Module.finrank ℝ (heatSymmSpace 2) = 50 ∧
      Module.finrank ℝ (heatSymmSpace 3) = 175 ∧
      Module.finrank ℝ (heatSymmSpace 4) = 490 := by
  simp only [finrank_heatSymmSpace_eq_card_ssyt2, card_ssyt2_small, and_self]

private lemma prod_recOp_mem_recOpSubalgebra (l : List (Fin 9)) :
    (l.map recOp).prod ∈ recOpSubalgebra := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil]; exact recOpSubalgebra.one_mem
  | cons i tl ih =>
    simp only [List.map_cons, List.prod_cons]
    exact recOpSubalgebra.mul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) ih

private lemma pluckerOp_prod_mem_recOpWordSpan (l : List PluckerPair) :
    (l.map pluckerOp).prod ∈ recOpWordSpan l.length := by
  have hcases (p : PluckerPair) :
      pluckerOp p = 1 ∨ ∃ i : Fin 9, pluckerOp p = recOp i ∨ pluckerOp p = -recOp i := by
    rcases p with ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide) | exact Or.inl rfl
      | exact Or.inr ⟨5, Or.inl rfl⟩ | exact Or.inr ⟨7, Or.inl rfl⟩
      | exact Or.inr ⟨8, Or.inl rfl⟩ | exact Or.inr ⟨0, Or.inr rfl⟩
      | exact Or.inr ⟨1, Or.inr rfl⟩ | exact Or.inr ⟨2, Or.inr rfl⟩
      | exact Or.inr ⟨3, Or.inr rfl⟩ | exact Or.inr ⟨4, Or.inr rfl⟩
      | exact Or.inr ⟨6, Or.inr rfl⟩
  have hmono : ∀ {a b : ℕ}, a ≤ b → recOpWordSpan a ≤ recOpWordSpan b := fun hab ↦
    Submodule.span_mono fun _ ⟨u, hu, hR⟩ ↦ ⟨u, hu.trans hab, hR⟩
  have hmul (i : Fin 9) {d : ℕ} {x : spatialOp} (hx : x ∈ recOpWordSpan d) :
      recOp i * x ∈ recOpWordSpan (d + 1) := by
    induction hx using Submodule.span_induction with
    | mem _ hy => rcases hy with ⟨u, hu, rfl⟩; exact Submodule.subset_span ⟨i :: u, by simpa, rfl⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ihy ihz => rw [mul_add]; exact Submodule.add_mem _ ihy ihz
    | smul r _ _ ihy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ihy
  induction l with
  | nil => exact Submodule.subset_span ⟨[], le_rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rcases hcases p with hp | ⟨i, hi | hi⟩
    · rw [hp, one_mul]; exact hmono (Nat.le_succ _) ih
    · rw [hi]; exact hmul i ih
    · rw [hi, neg_mul]; exact Submodule.neg_mem _ (hmul i ih)

/-- The unordered `recOp` word span of length at most `n` equals `heatSymmSpace n`. -/
theorem recOpWordSpan_eq_heatSymmSpace (n : ℕ) : recOpWordSpan n = heatSymmSpace n := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨l, hl, rfl⟩
    have hord : symOrder (l.map recOp).prod ≤ l.length := by
      induction l with
      | nil => simp
      | cons i tl ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons] at hl ⊢
        have := symOrder_recOp_le_one i
        have ih' := ih (by omega)
        exact (symOrder_mul_le _ _).trans (by omega)
    exact ⟨heatCommutator_eq_zero_of_mem_recOpSubalgebra (prod_recOp_mem_recOpSubalgebra l),
      hord.trans hl⟩
  · rw [← span_ssytOp_eq_heatSymmSpace n, Submodule.span_le]
    rintro _ ⟨T, rfl⟩
    rw [ssytOp_def, show (List.ofFn fun i : Fin n ↦ pluckerOp (T.1 i)) =
      (List.ofFn T.1).map pluckerOp by rw [List.map_ofFn]; rfl]
    simpa using pluckerOp_prod_mem_recOpWordSpan (List.ofFn T.1)

/-- The nondecreasingly ordered `recOp` word span of length at most `n` equals `heatSymmSpace n`. -/
theorem recOpOrderedSpan_eq_heatSymmSpace (n : ℕ) : recOpOrderedSpan n = heatSymmSpace n :=
  (recOpWordSpan_eq_orderedSpan n).symm.trans (recOpWordSpan_eq_heatSymmSpace n)

/-- Every polynomial-coefficient spatial generalized symmetry of the `(3+1)`-dimensional diffusion
equation belongs to `recOpSubalgebra`, the `ℝ`-subalgebra generated by `recOp 0 .. recOp 8`. -/
theorem heatSymm_iff_mem_recOpSubalgebra (R : spatialOp) :
    heatCommutator R = 0 ↔ R ∈ recOpSubalgebra := by
  constructor
  · intro hcomm
    have hmem : R ∈ recOpWordSpan (symOrder R) :=
      (recOpWordSpan_eq_heatSymmSpace (symOrder R)).symm ▸ ⟨hcomm, le_rfl⟩
    exact (Submodule.span_le (p := recOpSubalgebra.toSubmodule)).mpr
      (by rintro _ ⟨l, _, rfl⟩; exact prod_recOp_mem_recOpSubalgebra l) hmem
  · exact heatCommutator_eq_zero_of_mem_recOpSubalgebra

/-- `ℝ`-submodule of `JetPoly` consisting of invariant evolutionary jet characteristics of spatial
differential order at most `n`. -/
@[expose]
noncomputable def invariantJetPolySpace (n : ℕ) : Submodule ℝ JetPoly :=
  (heatSymmSpace n).map opToJetChar

/-- The semistandard jet characteristics `opToJetChar (ssytOp T)` (`T : SSYT2 n`) span
`invariantJetPolySpace n`. -/
theorem invariantJetPolySpace_eq_span_ssytOp (n : ℕ) :
    invariantJetPolySpace n =
      Submodule.span ℝ (Set.range fun T : SSYT2 n ↦ opToJetChar (ssytOp T)) := by
  rw [invariantJetPolySpace, ← span_ssytOp_eq_heatSymmSpace n, Submodule.map_span, ← Set.range_comp]
  rfl

/-- Explicit `SSYT2 n`-indexed `ℝ`-basis of `invariantJetPolySpace n` given by
`opToJetChar (ssytOp T)`. -/
@[expose]
noncomputable def invariantJetPolyBasis (n : ℕ) :
    Module.Basis (SSYT2 n) ℝ (invariantJetPolySpace n) :=
  (ssytOpBasis n).map
    (Submodule.equivMapOfInjective opToJetChar opToJetChar_injective (heatSymmSpace n))

/-- The space `invariantJetPolySpace n` of invariant spatial jet characteristics of order at most
`n` has exact `ℝ`-dimension `N(n) = (n + 4)(n + 3)²(n + 2)²(n + 1) / 144`. -/
theorem finrank_invariantJetPolySpace (n : ℕ) :
    Module.finrank ℝ (invariantJetPolySpace n) =
      (n + 4) * (n + 3) ^ 2 * (n + 2) ^ 2 * (n + 1) / 144 := by
  rw [invariantJetPolySpace,
    (Submodule.equivMapOfInjective opToJetChar opToJetChar_injective
      (heatSymmSpace n)).finrank_eq.symm,
    finrank_heatSymmSpace]

end Papers.arxiv_1712_02117
