module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Makowsky, R. X. Zhang, "On P-unique
   hypergraphs", arXiv:1712.07357, https://arxiv.org/abs/1712.07357. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1712_07357.ChromaticStructure

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Sunflower Hypergraphs, Chromatic Polynomials, and Sperner Coefficient Recovery

This module constructs the canonical $r$-uniform sunflower hypergraph $SH(n, p, r)$ on both the
structured sum-product vertex carrier `SunflowerVert r p k` (`sunflowerUniform`) and `Fin n`
(`sunflowerFin`), establishes its closed-form and binomial-expanded chromatic polynomial
$\chi(SH(n, p, r); X)$, and proves Sperner chromatic-degree, minimum-edge-size, and core-petal
recovery lemmas supporting Proposition 2(iii)–(iv) of J. A. Makowsky and R. X. Zhang, *On
$P$-unique hypergraphs* (`arXiv:1712.07357v1`, Section 1.2) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1712_07357.SunflowerVert`, `sunflowerPetal`, `sunflowerUniform`, `sunflowerFin`,
  `isoSunflowerFinUniform`, `sunflowerFin_isIso_sunflowerUniform`: canonical $k$-petal $r$-uniform
  sunflower hypergraph $SH(n, p, r)$ ($n = r + (k - 1)p$) and order/size/degree API.
- `Papers.arxiv_1712_07357.chromaticCount_sunflowerUniform`, `chromaticPoly_sunflowerUniform`,
  `chromaticPoly_sunflowerFin`, `chromaticPoly_sunflowerUniform_sum`: proper-coloring count and
  closed-form / binomial-expanded chromatic polynomial of $SH(n, p, r)$, together with exact
  coefficient formulas (`coeff_chromaticPoly_sunflowerUniform_top`,
  `coeff_chromaticPoly_sunflowerUniform_mid`, `coeff_chromaticPoly_sunflowerUniform_one`,
  `coeff_chromaticPoly_sunflowerUniform_sub`, `coeff_chromaticPoly_sunflowerUniform_sub_sub`).
- `Papers.arxiv_1712_07357.natDegree_chromaticPoly_of_sperner`,
  `coeff_chromaticPoly_order_sub_pred_of_sperner`,
  `ge_and_ncard_eq_of_sperner_coeff_chromaticPoly`,
  `exists_core_of_sperner_coeff_pred_eq_choose_two`,
  `pair_componentCount_le_of_coeff_vanishing`, `pair_componentCount_eq_of_coeff_choose_two`,
  `componentCount_spanningSub_pair_of_nonempty`, `componentCount_spanningSub_pair_of_disjoint`:
  recovery of vertex count, minimum edge size, size-$r$ hyperedge count, common $(r - 1)$-element
  core, and pairwise component-count identities from chromatic coefficients.

## Source correspondence

- `Zhang-paper.tex` (`arXiv:1712.07357v1`):
  - Section 1.2, Proposition 2(iii)–(iv) (lines 216–221): `sunflowerUniform`, `sunflowerFin`,
    `chromaticPoly_sunflowerUniform`, `chromaticPoly_sunflowerUniform_sum`,
    `ge_and_ncard_eq_of_sperner_coeff_chromaticPoly`,
    `exists_core_of_sperner_coeff_pred_eq_choose_two`,
    `pair_componentCount_le_of_coeff_vanishing`, `pair_componentCount_eq_of_coeff_choose_two`.
-/

public section

open scoped Finset Hypergraph Polynomial
open Polynomial

namespace Papers.arxiv_1712_07357

universe u

/-! ### 1. Canonical Sunflower Hypergraph $SH(n, p, r)$ -/

section SunflowerConstruction

/-- Ground vertex type `Fin (r - p) ⊕ (Fin k × Fin p)` for the canonical `k`-petal sunflower
with core size `r - p` and petal complement size `p`. -/
abbrev SunflowerVert (r p k : ℕ) : Type := Fin (r - p) ⊕ (Fin k × Fin p)

/-- The `j`-th hyperedge (petal `j` union the core `Fin (r - p)`) of the canonical sunflower
hypergraph on `SunflowerVert r p k`. -/
def sunflowerPetal (r p k : ℕ) (j : Fin k) : Finset (SunflowerVert r p k) :=
  (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
    (Finset.univ.map ⟨fun x : Fin p ↦ Sum.inr (j, x),
      fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩)

/-- Definitional unfolding of `sunflowerPetal`. -/
lemma sunflowerPetal_def (r p k : ℕ) (j : Fin k) :
    sunflowerPetal r p k j =
      (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
        (Finset.univ.map ⟨fun x : Fin p ↦ Sum.inr (j, x),
          fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩) := by rfl

/-- Membership characterization for `sunflowerPetal r p k j`. -/
@[simp, grind =]
theorem mem_sunflowerPetal_iff {r p k : ℕ} {j : Fin k} {v : SunflowerVert r p k} :
    v ∈ sunflowerPetal r p k j ↔ (∃ i, v = Sum.inl i) ∨ ∃ x, v = Sum.inr (j, x) := by
  simp only [sunflowerPetal_def, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  exact or_congr ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩
    ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩⟩

/-- Every `sunflowerPetal r p k j` has cardinality `r` when `p ≤ r`. -/
@[simp, grind =]
theorem card_sunflowerPetal {r p k : ℕ} (hpr : p ≤ r) (j : Fin k) :
    #(sunflowerPetal r p k j) = r := by
  rw [sunflowerPetal_def, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  · omega
  · rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_map.mp hv₁ with ⟨_, -, rfl⟩
    rcases Finset.mem_map.mp hv₂ with ⟨_, -, h⟩
    cases h

/-- Distinct indices yield distinct petals whenever `1 ≤ p`. -/
theorem sunflowerPetal_injective {r p k : ℕ} (hp1 : 1 ≤ p) :
    Function.Injective (sunflowerPetal r p k) := by
  intro j₁ j₂ heq
  let x₀ : Fin p := ⟨0, hp1⟩
  have hmem : (Sum.inr (j₁, x₀) : SunflowerVert r p k) ∈ sunflowerPetal r p k j₂ := by
    rw [← heq, mem_sunflowerPetal_iff]
    exact Or.inr ⟨x₀, rfl⟩
  rw [mem_sunflowerPetal_iff] at hmem
  rcases hmem with ⟨_, hi⟩ | ⟨_, hx⟩
  · cases hi
  · exact (Prod.ext_iff.mp (Sum.inr.inj hx)).1

/-- The canonical `k`-petal `r`-uniform sunflower hypergraph $SH(r + (k - 1) p, p, r)$ on
`Fin (r - p) ⊕ (Fin k × Fin p)`. -/
def sunflowerUniform (r p k : ℕ) (hpr : p ≤ r) :
    TauCeti.UniformHypergraph r (SunflowerVert r p k) where
  edges := Finset.univ.image (sunflowerPetal r p k)
  edge_card _ he := by
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
    exact card_sunflowerPetal hpr j

/-- Definitional unfolding of `(sunflowerUniform r p k hpr).edges`. -/
lemma sunflowerUniform_def (r p k : ℕ) (hpr : p ≤ r) :
    (sunflowerUniform r p k hpr).edges = Finset.univ.image (sunflowerPetal r p k) := by rfl

/-- Membership characterization for `(sunflowerUniform r p k hpr).edges`. -/
@[simp, grind =]
theorem mem_edges_sunflowerUniform_iff {r p k : ℕ} {hpr : p ≤ r}
    {e : Finset (SunflowerVert r p k)} :
    e ∈ (sunflowerUniform r p k hpr).edges ↔ ∃ j : Fin k, sunflowerPetal r p k j = e := by
  simp [sunflowerUniform_def]

/-- `sunflowerUniform r p k hpr` has `k` hyperedges when `1 ≤ p ≤ r`. -/
@[simp, grind =]
theorem card_edges_sunflowerUniform {r p k : ℕ} (hp1 : 1 ≤ p) (hpr : p ≤ r) :
    #(sunflowerUniform r p k hpr).edges = k := by
  rw [sunflowerUniform_def, Finset.card_image_of_injective _ (sunflowerPetal_injective hp1),
    Finset.card_univ, Fintype.card_fin]

/-- Size of `(sunflowerUniform r p k hpr).toHypergraph` equals `k` when `1 ≤ p ≤ r`. -/
theorem size_sunflowerUniform {r p k : ℕ} (hp1 : 1 ≤ p) (hpr : p ≤ r) :
    (sunflowerUniform r p k hpr).toHypergraph.size = k := by
  rw [TauCeti.UniformHypergraph.toHypergraph_size, card_edges_sunflowerUniform hp1 hpr]

/-- Every core vertex `Sum.inl i` has degree `k` in `sunflowerUniform r p k hpr` when `1 ≤ p`. -/
theorem degree_sunflowerUniform_inl {r p k : ℕ} (hp1 : 1 ≤ p) (hpr : p ≤ r) (i : Fin (r - p)) :
    (sunflowerUniform r p k hpr).degree (Sum.inl i) = k := by
  rw [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.incEdges_def,
    sunflowerUniform_def]
  have hfilt : ((Finset.univ.image (sunflowerPetal r p k)).filter (Sum.inl i ∈ ·)) =
      Finset.univ.image (sunflowerPetal r p k) := by
    refine Finset.filter_true_of_mem fun e he ↦ ?_
    rcases Finset.mem_image.mp he with ⟨_, -, rfl⟩
    exact mem_sunflowerPetal_iff.mpr (Or.inl ⟨i, rfl⟩)
  rw [hfilt, Finset.card_image_of_injective _ (sunflowerPetal_injective hp1),
    Finset.card_univ, Fintype.card_fin]

/-- Every core vertex `Sum.inl i` has degree `k` in `(sunflowerUniform r p k hpr).toHypergraph`
when `1 ≤ p`. -/
theorem toHypergraph_degree_sunflowerUniform_inl {r p k : ℕ} (hp1 : 1 ≤ p) (hpr : p ≤ r)
    (i : Fin (r - p)) :
    (sunflowerUniform r p k hpr).toHypergraph.degree (Sum.inl i) = k := by
  rw [TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter,
    ← TauCeti.UniformHypergraph.incEdges_def, ← TauCeti.UniformHypergraph.degree_def]
  exact degree_sunflowerUniform_inl hp1 hpr i

/-- Arithmetic identity `r - p + k * p = r + (k - 1) * p` when `p ≤ r` and `1 ≤ k`. -/
theorem sub_add_mul_eq_add_pred_mul {r p k : ℕ} (hpr : p ≤ r) (hk : 1 ≤ k) :
    r - p + k * p = r + (k - 1) * p := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have h1 : (t + 1) * p = p + t * p := by ring
  omega

/-- Cardinality of `SunflowerVert r p k` equals `r + (k - 1) * p` when `1 ≤ k` and `p ≤ r`. -/
theorem card_sunflowerVert {r p k : ℕ} (hk : 1 ≤ k) (hpr : p ≤ r) :
    Fintype.card (SunflowerVert r p k) = r + (k - 1) * p := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  exact sub_add_mul_eq_add_pred_mul hpr hk

/-- Order of `(sunflowerUniform r p k hpr).toHypergraph` equals `r - p + k * p`. -/
theorem order_sunflowerUniform (r p k : ℕ) (hpr : p ≤ r) :
    V((sunflowerUniform r p k hpr).toHypergraph).ncard = r - p + k * p := by
  rw [TauCeti.UniformHypergraph.toHypergraph_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card]
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

/-- Canonical equivalence `Fin (r - p) ⊕ (Fin k × Fin p) ≃ Fin n` whenever
`n = r + (k - 1) * p` with `1 ≤ k` and `p ≤ r`. -/
noncomputable def sunflowerVertEquivFin {n r p k : ℕ} (hk : 1 ≤ k) (hpr : p ≤ r)
    (hn : n = r + (k - 1) * p) : SunflowerVert r p k ≃ Fin n :=
  Fintype.equivOfCardEq (by rw [card_sunflowerVert hk hpr, Fintype.card_fin, hn])

/-- The canonical $r$-uniform sunflower hypergraph $SH(n, p, r)$ on `Fin n`, where
$n = r + (k - 1) p$ (`k = (n - r) / p + 1`, `p ≤ r ≤ n`, `p ∣ n - r`). -/
noncomputable def sunflowerFin (n p r : ℕ) (hpr : p ≤ r) (hrn : r ≤ n)
    (hdvd : p ∣ n - r) : TauCeti.UniformHypergraph r (Fin n) :=
  (sunflowerUniform r p ((n - r) / p + 1) hpr).mapEquiv
    (sunflowerVertEquivFin (Nat.succ_le_succ (Nat.zero_le _)) hpr
      (by rw [Nat.succ_sub_one, Nat.div_mul_cancel hdvd]; omega))

/-- Definitional unfolding of `sunflowerFin`. -/
lemma sunflowerFin_def (n p r : ℕ) (hpr : p ≤ r) (hrn : r ≤ n) (hdvd : p ∣ n - r) :
    sunflowerFin n p r hpr hrn hdvd =
      (sunflowerUniform r p ((n - r) / p + 1) hpr).mapEquiv
        (sunflowerVertEquivFin (Nat.succ_le_succ (Nat.zero_le _)) hpr
          (by rw [Nat.succ_sub_one, Nat.div_mul_cancel hdvd]; omega)) := by rfl

private def sunflowerUniformIsoCast {r p k₁ k₂ : ℕ} (hpr : p ≤ r) (hk : k₁ = k₂) :
    (sunflowerUniform r p k₁ hpr).Iso (sunflowerUniform r p k₂ hpr) :=
  hk ▸ TauCeti.UniformHypergraph.Iso.refl (sunflowerUniform r p k₁ hpr)

/-- Explicit uniform-hypergraph isomorphism between `sunflowerFin n p r hpr hrn hdvd` and
`sunflowerUniform r p k hpr` whenever `1 ≤ p ≤ r`, `1 ≤ k`, and `n = r + (k - 1) * p`. -/
noncomputable def isoSunflowerFinUniform {n p r k : ℕ} (hp : 1 ≤ p) (hpr : p ≤ r)
    (hk : 1 ≤ k) (hn : n = r + (k - 1) * p) (hrn : r ≤ n) (hdvd : p ∣ n - r) :
    (sunflowerFin n p r hpr hrn hdvd).Iso (sunflowerUniform r p k hpr) := by
  have hsub : n - r = (k - 1) * p := by omega
  have hk_eq : (n - r) / p + 1 = k := by
    rw [hsub, Nat.mul_div_cancel _ hp]; omega
  rw [sunflowerFin_def]
  exact (TauCeti.UniformHypergraph.isoMapEquiv _ _).symm.trans
    (sunflowerUniformIsoCast hpr hk_eq)

/-- Existence of arithmetic witnesses `r ≤ n` and `p ∣ n - r` making `sunflowerFin n p r`
isomorphic to `sunflowerUniform r p k hpr` when `1 ≤ p ≤ r`, `1 ≤ k`, and `n = r + (k - 1) * p`. -/
theorem sunflowerFin_isIso_sunflowerUniform {n p r k : ℕ} (hp : 1 ≤ p) (hpr : p ≤ r)
    (hk : 1 ≤ k) (hn : n = r + (k - 1) * p) :
    ∃ (hrn : r ≤ n) (hdvd : p ∣ n - r),
      (sunflowerFin n p r hpr hrn hdvd).IsIso (sunflowerUniform r p k hpr) :=
  ⟨by omega, ⟨k - 1, by rw [mul_comm]; omega⟩,
    TauCeti.UniformHypergraph.isIso_iff.mpr ⟨isoSunflowerFinUniform hp hpr hk hn _ _⟩⟩

end SunflowerConstruction

/-! ### 2. Closed-Form Chromatic Polynomial of $SH(n, p, r)$ -/

section SunflowerChromaticPoly

private lemma isProperColoring_sunflowerUniform_iff {r p k c : ℕ} (hpr : p < r)
    (f : SunflowerVert r p k → Fin c) :
    (sunflowerUniform r p k hpr.le).toHypergraph.IsProperColoring f ↔
      (∃ i₁ i₂ : Fin (r - p), f (Sum.inl i₁) ≠ f (Sum.inl i₂)) ∨
        (∃ a : Fin c, (∀ i : Fin (r - p), f (Sum.inl i) = a) ∧
          ∀ j : Fin k, ∃ x : Fin p, f (Sum.inr (j, x)) ≠ a) := by
  rw [Hypergraph.isProperColoring_def]
  have hcp : 0 < r - p := by omega
  let i₀ : Fin (r - p) := ⟨0, hcp⟩
  constructor
  · intro hf
    by_cases hcore : ∃ i₁ i₂ : Fin (r - p), f (Sum.inl i₁) ≠ f (Sum.inl i₂)
    · exact Or.inl hcore
    · push Not at hcore
      refine Or.inr ⟨f (Sum.inl i₀), fun i ↦ hcore i i₀, fun j ↦ ?_⟩
      obtain ⟨u, hu, v, hv, hne⟩ := hf _
        (TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr
          (mem_edges_sunflowerUniform_iff.mpr ⟨j, rfl⟩))
      rw [Finset.mem_coe, mem_sunflowerPetal_iff] at hu hv
      rcases hu with ⟨iu, rfl⟩ | ⟨xu, rfl⟩ <;> rcases hv with ⟨iv, rfl⟩ | ⟨xv, rfl⟩
      · exact (hne (hcore iu iv)).elim
      · exact ⟨xv, fun h ↦ hne ((hcore iu i₀).trans h.symm)⟩
      · exact ⟨xu, fun h ↦ hne (h.trans (hcore iv i₀).symm)⟩
      · by_cases hxa : f (Sum.inr (j, xu)) = f (Sum.inl i₀)
        · exact ⟨xv, fun h ↦ hne (hxa.trans h.symm)⟩
        · exact ⟨xu, hxa⟩
  · rintro (⟨i₁, i₂, hne⟩ | ⟨a, hcore, hpet⟩) e he
    · rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at he
      obtain ⟨_, he', rfl⟩ := he
      obtain ⟨j, rfl⟩ := mem_edges_sunflowerUniform_iff.mp he'
      exact ⟨Sum.inl i₁, Finset.mem_coe.mpr (mem_sunflowerPetal_iff.mpr (Or.inl ⟨i₁, rfl⟩)),
        Sum.inl i₂, Finset.mem_coe.mpr (mem_sunflowerPetal_iff.mpr (Or.inl ⟨i₂, rfl⟩)), hne⟩
    · rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at he
      obtain ⟨_, he', rfl⟩ := he
      obtain ⟨j, rfl⟩ := mem_edges_sunflowerUniform_iff.mp he'
      obtain ⟨x, hx⟩ := hpet j
      exact ⟨Sum.inl i₀, Finset.mem_coe.mpr (mem_sunflowerPetal_iff.mpr (Or.inl ⟨i₀, rfl⟩)),
        Sum.inr (j, x), Finset.mem_coe.mpr (mem_sunflowerPetal_iff.mpr (Or.inr ⟨x, rfl⟩)),
        fun h ↦ hx (h.symm.trans (hcore i₀))⟩

private noncomputable def nonConstCoreEquiv (r p k c : ℕ) :
    {f : SunflowerVert r p k → Fin c //
      ∃ i₁ i₂ : Fin (r - p), f (Sum.inl i₁) ≠ f (Sum.inl i₂)} ≃
      {g : Fin (r - p) → Fin c // ∃ i₁ i₂, g i₁ ≠ g i₂} × (Fin k × Fin p → Fin c) where
  toFun f := ⟨⟨fun i ↦ f.1 (Sum.inl i), f.2⟩, fun q ↦ f.1 (Sum.inr q)⟩
  invFun q := ⟨Sum.elim q.1.1 q.2, q.1.2⟩
  left_inv f := Subtype.ext (funext fun x ↦ by cases x <;> rfl)
  right_inv _ := Prod.ext (Subtype.ext rfl) rfl

private noncomputable def constCoreEquiv {r p k c : ℕ} (hpr : p < r) :
    {f : SunflowerVert r p k → Fin c //
      ∃ a : Fin c, (∀ i : Fin (r - p), f (Sum.inl i) = a) ∧
        ∀ j : Fin k, ∃ x : Fin p, f (Sum.inr (j, x)) ≠ a} ≃
      Σ a : Fin c, (Fin k → {g : Fin p → Fin c // g ≠ fun _ ↦ a}) where
  toFun f :=
    have hcp : 0 < r - p := by omega
    let a := f.1 (Sum.inl ⟨0, hcp⟩)
    ⟨a, fun j ↦ ⟨fun x ↦ f.1 (Sum.inr (j, x)), fun heq ↦ by
      obtain ⟨b, hb, hj⟩ := f.2
      obtain ⟨x, hx⟩ := hj j
      have hab : a = b := hb ⟨0, hcp⟩
      have hxg : f.1 (Sum.inr (j, x)) = a := congrFun heq x
      exact hx (hxg.trans hab)⟩⟩
  invFun q := ⟨Sum.elim (fun _ ↦ q.1) (fun v ↦ (q.2 v.1).1 v.2),
    ⟨q.1, fun _ ↦ rfl, fun j ↦ by
      by_contra! hall
      exact (q.2 j).2 (funext hall)⟩⟩
  left_inv f := Subtype.ext (funext fun x ↦ by
    cases x with
    | inl i =>
      obtain ⟨_, hb, _⟩ := f.2
      exact (hb ⟨0, by omega⟩).trans (hb i).symm
    | inr _ => rfl)
  right_inv q := by
    cases q with
    | mk _ _ => rfl

private lemma card_nonConstFinFun (m c : ℕ) (hm : 1 ≤ m) :
    Fintype.card {g : Fin m → Fin c // ∃ i₁ i₂ : Fin m, g i₁ ≠ g i₂} = c ^ m - c := by
  classical
  have hcomp : Fintype.card {g : Fin m → Fin c // ∃ i₁ i₂ : Fin m, g i₁ ≠ g i₂} +
      Fintype.card {g : Fin m → Fin c // ¬ ∃ i₁ i₂ : Fin m, g i₁ ≠ g i₂} = c ^ m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hle : Fintype.card {g : Fin m → Fin c // ∃ i₁ i₂ : Fin m, g i₁ ≠ g i₂} ≤ c ^ m := by
      simpa using Fintype.card_subtype_le (fun g : Fin m → Fin c ↦ ∃ i₁ i₂ : Fin m, g i₁ ≠ g i₂)
    omega
  have hconst : {g : Fin m → Fin c // ¬ ∃ i₁ i₂ : Fin m, g i₁ ≠ g i₂} ≃ Fin c :=
    { toFun := fun g ↦ g.1 ⟨0, hm⟩
      invFun := fun a ↦ ⟨fun _ ↦ a, by push Not; intro _ _; rfl⟩
      left_inv := fun g ↦ Subtype.ext (funext fun i ↦ by
        have h := g.2; push Not at h; exact (h i ⟨0, hm⟩).symm)
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr hconst, Fintype.card_fin] at hcomp
  omega

/-- Exact proper `c`-coloring count of `(sunflowerUniform r p k hpr.le).toHypergraph` when `p < r`:
$(c^{r - p} - c) c^{k p} + c (c^p - 1)^k$. -/
theorem chromaticCount_sunflowerUniform {r p k c : ℕ} (hpr : p < r) :
    ((sunflowerUniform r p k hpr.le).toHypergraph.chromaticCount c : ℤ) =
      ((c : ℤ) ^ (r - p) - (c : ℤ)) * (c : ℤ) ^ (k * p) +
        (c : ℤ) * ((c : ℤ) ^ p - 1) ^ k := by
  classical
  have hcp : 0 < r - p := by omega
  let H := (sunflowerUniform r p k hpr.le).toHypergraph
  rw [H.chromaticCount_eq_card_isProperColoring
    (sunflowerUniform r p k hpr.le).toHypergraph_vertexSet, Nat.card_eq_fintype_card]
  rcases Nat.eq_zero_or_pos c with rfl | hcpos
  · have : IsEmpty {f : SunflowerVert r p k → Fin 0 // H.IsProperColoring f} :=
      ⟨fun ⟨f, _⟩ ↦ Fin.elim0 (f (Sum.inl ⟨0, hcp⟩))⟩
    rw [Fintype.card_eq_zero, Nat.cast_zero]
    have hp0 : (0 : ℤ) ^ (r - p) = 0 := zero_pow (by omega)
    simp [hp0]
  · let P₁ (f : SunflowerVert r p k → Fin c) : Prop :=
      ∃ i₁ i₂ : Fin (r - p), f (Sum.inl i₁) ≠ f (Sum.inl i₂)
    let P₂ (f : SunflowerVert r p k → Fin c) : Prop :=
      ∃ a : Fin c, (∀ i : Fin (r - p), f (Sum.inl i) = a) ∧
        ∀ j : Fin k, ∃ x : Fin p, f (Sum.inr (j, x)) ≠ a
    have hdisj : Disjoint (Finset.univ.filter P₁) (Finset.univ.filter P₂) := by
      rw [Finset.disjoint_left]
      intro f hf₁ hf₂
      obtain ⟨i₁, i₂, hne⟩ := (Finset.mem_filter.mp hf₁).2
      obtain ⟨a, ha, _⟩ := (Finset.mem_filter.mp hf₂).2
      exact hne ((ha i₁).trans (ha i₂).symm)
    have hunion : Finset.univ.filter H.IsProperColoring =
        Finset.univ.filter P₁ ∪ Finset.univ.filter P₂ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact isProperColoring_sunflowerUniform_iff hpr f
    have hcard_split : Fintype.card {f : SunflowerVert r p k → Fin c // H.IsProperColoring f} =
        Fintype.card {f : SunflowerVert r p k → Fin c // P₁ f} +
          Fintype.card {f : SunflowerVert r p k → Fin c // P₂ f} := by
      rw [Fintype.card_subtype, hunion, Finset.card_union_of_disjoint hdisj,
        ← Fintype.card_subtype, ← Fintype.card_subtype]
    have hcard₁ : Fintype.card {f : SunflowerVert r p k → Fin c // P₁ f} =
        (c ^ (r - p) - c) * c ^ (k * p) := by
      rw [Fintype.card_congr (nonConstCoreEquiv r p k c), Fintype.card_prod,
        card_nonConstFinFun (r - p) c hcp, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    have hcard₂ : Fintype.card {f : SunflowerVert r p k → Fin c // P₂ f} =
        c * (c ^ p - 1) ^ k := by
      rw [Fintype.card_congr (constCoreEquiv hpr), Fintype.card_sigma]
      have hfib : ∀ a : Fin c,
          Fintype.card (Fin k → {g : Fin p → Fin c // g ≠ fun _ ↦ a}) = (c ^ p - 1) ^ k := by
        intro a
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin]
        have hsing : Fintype.card {g : Fin p → Fin c // g = fun _ ↦ a} = 1 :=
          (Fintype.card_congr
            { toFun := fun _ ↦ ()
              invFun := fun _ ↦ ⟨fun _ ↦ a, rfl⟩
              left_inv := fun ⟨_, hg⟩ ↦ Subtype.ext hg.symm
              right_inv := fun _ ↦ rfl }).trans Fintype.card_unit
        rw [hsing]
      simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hcard_split, hcard₁, hcard₂, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_pow]
    have hle₁ : c ≤ c ^ (r - p) := Nat.le_self_pow (by omega) c
    have hle₂ : 1 ≤ c ^ p := Nat.one_le_pow p c hcpos
    rw [Nat.cast_sub hle₁, Nat.cast_sub hle₂]
    push_cast
    rfl

/-- Closed-form chromatic polynomial of the sunflower hypergraph $SH(n, p, r)$:
$\chi(SH(n, p, r); X) = (X^{r - p} - X) X^{k p} + X (X^p - 1)^k$. -/
theorem chromaticPoly_sunflowerUniform {r p k : ℕ} (hpr : p < r) :
    chromaticPoly.evalUniform (sunflowerUniform r p k hpr.le) =
      (X ^ (r - p) - X) * X ^ (k * p) + X * (X ^ p - 1) ^ k := by
  symm
  rw [HypergraphPolynomial.evalUniform_def]
  refine eq_chromaticPoly_of_forall_eval_natCast (Set.toFinite _) fun c ↦ ?_
  simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one]
  exact (chromaticCount_sunflowerUniform hpr).symm

/-- Closed-form chromatic polynomial of `sunflowerFin n p r hpr.le hrn hdvd` when
`n = r + (k - 1) * p` (`1 ≤ p < r`, `1 ≤ k`). -/
theorem chromaticPoly_sunflowerFin {n p r k : ℕ} (hp : 1 ≤ p) (hpr : p < r) (hk : 1 ≤ k)
    (hn : n = r + (k - 1) * p) (hrn : r ≤ n) (hdvd : p ∣ n - r) :
    chromaticPoly.evalUniform (sunflowerFin n p r hpr.le hrn hdvd) =
      (X ^ (r - p) - X) * X ^ (k * p) + X * (X ^ p - 1) ^ k := by
  rw [chromaticPoly.evalUniform_eq_of_isIso
    (TauCeti.UniformHypergraph.isIso_iff.mpr ⟨isoSunflowerFinUniform hp hpr.le hk hn hrn hdvd⟩),
    chromaticPoly_sunflowerUniform hpr]

/-- Binomial expansion of the chromatic polynomial of $SH(n, p, r)$:
$\chi(SH(n, p, r); X) = X^{r - p + kp} + \sum_{j = 0}^{k - 1} (-1)^{k - j} \binom{k}{j}
X^{jp + 1}$. -/
theorem chromaticPoly_sunflowerUniform_sum {r p k : ℕ} (hpr : p < r) :
    chromaticPoly.evalUniform (sunflowerUniform r p k hpr.le) =
      X ^ (r - p + k * p) +
        ∑ j ∈ Finset.range k,
          C ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) * X ^ (j * p + 1) := by
  rw [chromaticPoly_sunflowerUniform hpr]
  have hbin : (X ^ p - 1 : ℤ[X]) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        C ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) * X ^ (j * p) := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, mul_comm p j, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [hbin, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one,
    map_one, one_mul, mul_add (X : ℤ[X]), Finset.mul_sum]
  have hsum : (∑ x ∈ Finset.range k,
      X * (C ((-1 : ℤ) ^ (k - x) * (k.choose x : ℤ)) * X ^ (x * p))) =
      ∑ j ∈ Finset.range k,
        C ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) * X ^ (j * p + 1) := by
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [pow_succ]
    ring
  rw [hsum, sub_mul, ← pow_add]
  have h1 : (X : ℤ[X]) * X ^ (k * p) = X ^ (k * p + 1) := by rw [pow_succ']
  rw [h1]
  ring

/-- Vanishing of $[X^m] \chi(SH(n, p, r); X)$ strictly between $(k - 1)p + 1$ and
$r - p + kp$. -/
theorem coeff_chromaticPoly_sunflowerUniform_top {r p k m : ℕ} (hpr : p < r)
    (hm1 : (k - 1) * p + 1 < m) (hm2 : m < r - p + k * p) :
    (chromaticPoly.evalUniform (sunflowerUniform r p k hpr.le)).coeff m = 0 := by
  rw [chromaticPoly_sunflowerUniform_sum hpr, coeff_add, coeff_X_pow,
    ite_eq_right hm2.ne, zero_add, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_lt : j < k := Finset.mem_range.mp hj
  have hj_le : j ≤ k - 1 := Nat.le_pred_of_lt hj_lt
  have hexp : j * p + 1 ≤ (k - 1) * p + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right p hj_le) 1
  have hne : m ≠ j * p + 1 := by omega
  rw [coeff_C_mul_X_pow, ite_eq_right hne]

/-- Vanishing of $[X^m] \chi(SH(n, p, r); X)$ strictly between $(k - 2)p + 1$ and
$(k - 1)p + 1$ when `2 ≤ k`. -/
theorem coeff_chromaticPoly_sunflowerUniform_mid {r p k m : ℕ} (hpr : p < r)
    (hk : 2 ≤ k) (hm1 : (k - 2) * p + 1 < m) (hm2 : m < (k - 1) * p + 1) :
    (chromaticPoly.evalUniform (sunflowerUniform r p k hpr.le)).coeff m = 0 := by
  rw [chromaticPoly_sunflowerUniform_sum hpr, coeff_add, coeff_X_pow]
  have hlt_top : m < r - p + k * p := by
    have hk1 := sub_add_mul_eq_add_pred_mul hpr.le (by omega : 1 ≤ k)
    omega
  rw [ite_eq_right hlt_top.ne, zero_add, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_lt : j < k := Finset.mem_range.mp hj
  have hne : m ≠ j * p + 1 := by
    rcases Nat.lt_or_ge j (k - 1) with h1 | h2
    · have hj_le : j ≤ k - 2 := Nat.le_pred_of_lt h1
      have : j * p + 1 ≤ (k - 2) * p + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right p hj_le) 1
      omega
    · have hj_eq : j = k - 1 := by omega
      subst hj_eq; omega
  rw [coeff_C_mul_X_pow, ite_eq_right hne]

/-- Linear coefficient $[X^1] \chi(SH(n, p, r); X) = (-1)^k$ for `1 ≤ p < r` and `1 ≤ k`. -/
theorem coeff_chromaticPoly_sunflowerUniform_one {r p k : ℕ} (hp1 : 1 ≤ p)
    (hpr : p < r) (hk : 1 ≤ k) :
    (chromaticPoly.evalUniform (sunflowerUniform r p k hpr.le)).coeff 1 = (-1 : ℤ) ^ k := by
  rw [chromaticPoly_sunflowerUniform_sum hpr, coeff_add, coeff_X_pow]
  have htop : 1 < r - p + k * p := by
    have : p ≤ k * p := Nat.le_mul_of_pos_left p hk
    omega
  rw [ite_eq_right htop.ne, zero_add, finsetSum_coeff, Finset.sum_eq_single 0]
  · rw [Nat.zero_mul, zero_add, pow_one, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
      mul_one, coeff_C_mul_X]
    simp
  · intro j _ hne
    have hge1 : 1 ≤ j := Nat.pos_of_ne_zero hne
    have hexp : 1 < j * p + 1 := by
      have : 1 ≤ j * p := Nat.mul_pos hge1 hp1
      omega
    rw [coeff_C_mul_X_pow, ite_eq_right hexp.ne]
  · intro h0
    exact (h0 (Finset.mem_range.mpr hk)).elim

/-- Subleading coefficient $[X^{(k - 1)p + 1}] \chi(SH(n, p, r); X) = -k$ for `1 ≤ p < r` and
`1 ≤ k`. -/
theorem coeff_chromaticPoly_sunflowerUniform_sub {r p k : ℕ} (hp1 : 1 ≤ p) (hpr : p < r)
    (hk : 1 ≤ k) :
    (chromaticPoly.evalUniform (sunflowerUniform r p k hpr.le)).coeff ((k - 1) * p + 1) =
      -(k : ℤ) := by
  rw [chromaticPoly_sunflowerUniform_sum hpr, coeff_add, coeff_X_pow]
  have hlt : (k - 1) * p + 1 < r - p + k * p := by
    have := sub_add_mul_eq_add_pred_mul hpr.le hk
    omega
  rw [ite_eq_right hlt.ne, zero_add, finsetSum_coeff, Finset.sum_eq_single (k - 1)]
  · have hsub : k - (k - 1) = 1 := by omega
    have hch : k.choose (k - 1) = k := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [Nat.add_sub_cancel, ← Nat.choose_symm (by omega : t ≤ t + 1), Nat.add_sub_cancel_left,
        Nat.choose_one_right]
    simp [hsub, hch]
  · intro j _ hne
    have hne' : (k - 1) * p + 1 ≠ j * p + 1 := by
      intro heq
      have h1 : j * p = (k - 1) * p := by omega
      exact hne (Nat.eq_of_mul_eq_mul_right hp1 h1)
    rw [coeff_C_mul_X_pow, ite_eq_right hne']
  · intro hmem
    exact (hmem (Finset.mem_range.mpr (by omega))).elim

/-- Second subleading coefficient $[X^{(k - 2)p + 1}] \chi(SH(n, p, r); X) = \binom{k}{2}$ for
`1 ≤ p < r` and `2 ≤ k`. -/
theorem coeff_chromaticPoly_sunflowerUniform_sub_sub {r p k : ℕ} (hp1 : 1 ≤ p) (hpr : p < r)
    (hk : 2 ≤ k) :
    (chromaticPoly.evalUniform (sunflowerUniform r p k hpr.le)).coeff ((k - 2) * p + 1) =
      (k.choose 2 : ℤ) := by
  rw [chromaticPoly_sunflowerUniform_sum hpr, coeff_add, coeff_X_pow]
  have hlt : (k - 2) * p + 1 < r - p + k * p := by
    have h1 := sub_add_mul_eq_add_pred_mul hpr.le (by omega : 1 ≤ k)
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have ht1 : t + 2 - 1 = t + 1 := by omega
    have ht2 : t + 2 - 2 = t := by omega
    rw [ht1] at h1
    rw [ht2]
    have h2 : (t + 1) * p = p + t * p := by ring
    omega
  rw [ite_eq_right hlt.ne, zero_add, finsetSum_coeff, Finset.sum_eq_single (k - 2)]
  · have hsub : k - (k - 2) = 2 := by omega
    have hch : k.choose (k - 2) = k.choose 2 := Nat.choose_symm (by omega)
    simp [hsub, hch]
  · intro j _ hne
    have hne' : (k - 2) * p + 1 ≠ j * p + 1 := by
      intro heq
      have h1 : j * p = (k - 2) * p := by omega
      exact hne (Nat.eq_of_mul_eq_mul_right hp1 h1)
    rw [coeff_C_mul_X_pow, ite_eq_right hne']
  · intro hmem
    exact (hmem (Finset.mem_range.mpr (by omega))).elim

end SunflowerChromaticPoly

/-! ### 3. Sperner Chromatic-Degree, Edge-Size, and Core Recovery -/

section SpernerChromaticRecovery

private lemma coeff_neg_one_pow_mul_X_pow (a b d : ℕ) :
    ((-1 : ℤ[X]) ^ a * X ^ b).coeff d = if d = b then (-1 : ℤ) ^ a else 0 := by
  rw [show (-1 : ℤ[X]) = C (-1) by simp, ← map_pow, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
    mul_zero]

private lemma triple_sdiff_singleton {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) :
    ({a, b, c} : Set α) \ {a} = {b, c} := by
  ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_left hne,
    fun h ↦ h.elim (fun hx ↦ ⟨Or.inr (Or.inl hx), hx ▸ hab.symm⟩)
      fun hx ↦ ⟨Or.inr (Or.inr hx), hx ▸ hac.symm⟩⟩

private lemma componentCount_spanningSub_pair_lt_singleton {V : Type u} {H : Hypergraph V}
    (hV : V(H).Finite) {e₁ e₂ : Set V} (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H))
    (h2 : 2 ≤ e₂.ncard) (hnot : ¬ e₂ ⊆ e₁) :
    (H.spanningSub {e₁, e₂}).componentCount < (H.spanningSub {e₁}).componentCount := by
  have hne₂ : e₂.Nonempty := (Set.ncard_pos (H.finite_of_mem_edgeSet hV he₂)).mp (by omega)
  rw [Set.singleton_union.symm]
  refine lt_of_le_of_ne (H.componentCount_spanningSub_union_singleton_le hV {e₁} he₂ hne₂)
    fun heq ↦ hnot ?_
  obtain ⟨C, hC, he₂C⟩ :=
    (H.componentCount_spanningSub_union_singleton_eq_iff hV {e₁} he₂ hne₂).mp heq
  rcases H.mem_components_spanningSub_singleton he₁ hC with rfl | ⟨u, -, rfl⟩
  · exact he₂C
  · have hle := Set.ncard_le_ncard he₂C (Set.finite_singleton u)
    rw [Set.ncard_singleton] at hle; omega

private lemma componentCount_spanningSub_singleton_ne_of_antichain {V : Type u} {H : Hypergraph V}
    (hV : V(H).Finite) (hcard2 : ∀ e ∈ E(H), 2 ≤ e.ncard) (hanti : IsAntichain (· ⊆ ·) E(H))
    {S : Set (Set V)} (hSE : S ⊆ E(H)) (hS : 2 ≤ S.ncard) :
    ∀ e₁ ∈ S, (H.spanningSub S).componentCount < (H.spanningSub {e₁}).componentCount := by
  intro e₁ he₁S
  obtain ⟨e₂, he₂S, hne⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < S.ncard) e₁
  have he₁ : e₁ ∈ E(H) := hSE he₁S
  have he₂ : e₂ ∈ E(H) := hSE he₂S
  have hnot : ¬ e₂ ⊆ e₁ := fun hsub ↦ hanti he₂ he₁ hne hsub
  have hlt := componentCount_spanningSub_pair_lt_singleton hV he₁ he₂ (hcard2 e₂ he₂) hnot
  have hanti_c := componentCount_spanningSub_antitone hV
    (by rintro f (rfl | rfl) <;> assumption : ({e₁, e₂} : Set (Set V)) ⊆ S)
  omega

/-- Every finite-vertex Sperner hypergraph `H` has chromatic polynomial of degree `V(H).ncard`. -/
theorem natDegree_chromaticPoly_of_sperner {V : Type u} {H : Hypergraph V}
    (hV : V(H).Finite) (hs : IsSperner H) :
    (chromaticPoly.evalPoly H).natDegree = V(H).ncard :=
  natDegree_chromaticPoly hV hs.1

/-- For a finite-vertex Sperner hypergraph `H` with minimum edge cardinality `≥ s` (`2 ≤ s`),
each coefficient $[X^d] \chi(H; X)$ in the range $|V(H)| - (s - 1) \le d < |V(H)|$ equals minus
the number of hyperedges of cardinality $|V(H)| - d + 1$. -/
theorem coeff_chromaticPoly_order_sub_pred_of_sperner {V : Type u} {H : Hypergraph V}
    (hV : V(H).Finite) (hs : IsSperner H) {s : ℕ} (hs2 : 2 ≤ s)
    (hmin : ∀ e ∈ E(H), s ≤ e.ncard) (hn : s ≤ V(H).ncard) (d : ℕ)
    (hd : V(H).ncard - (s - 1) ≤ d) (hdlt : d < V(H).ncard) :
    (chromaticPoly.evalPoly H).coeff d =
      -(({e ∈ E(H) | e.ncard = V(H).ncard - d + 1} : Set (Set V)).ncard : ℤ) := by
  classical
  set n := V(H).ncard
  set hEfin := H.finite_edgeSet_of_finite_vertexSet hV
  set P₀ := hEfin.powerset.toFinset
  rw [chromaticPoly_eq_sum_powerset hV, finsetSum_coeff]
  have hterm : ∀ S ∈ P₀,
      ((-1 : ℤ[X]) ^ S.ncard * X ^ (H.spanningSub S).componentCount).coeff d =
        if S.ncard = 1 ∧ ∀ e ∈ S, e.ncard = n - d + 1 then -1 else 0 := by
    intro S hS
    have hSE : S ⊆ E(H) := hEfin.powerset.mem_toFinset.mp hS
    have hSfin : S.Finite := hEfin.subset hSE
    rw [coeff_neg_one_pow_mul_X_pow]
    rcases eq_or_ne S.ncard 1 with h1 | hne1
    · obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp h1
      have he : e ∈ E(H) := hSE (Set.mem_singleton e)
      have hadd := H.componentCount_spanningSub_singleton_add_ncard hV he
        ((Set.ncard_pos (H.finite_of_mem_edgeSet hV he)).mp (by have := hmin e he; omega))
      rw [Hypergraph.order_def] at hadd
      have h2 := hs.1 e he
      by_cases hed : e.ncard = n - d + 1
      · have hcomp_d : d = (H.spanningSub {e}).componentCount := by omega
        rw [ite_eq_left hcomp_d, Set.ncard_singleton, ite_eq_left ⟨rfl, fun _ h' ↦ h' ▸ hed⟩]
        norm_num
      · have hne_d : d ≠ (H.spanningSub {e}).componentCount := by omega
        rw [ite_eq_right hne_d, ite_eq_right (fun h' ↦ hed (h'.2 e (Set.mem_singleton e)))]
    · conv_rhs => rw [ite_eq_right (fun h' ↦ hne1 h'.1)]
      rcases Nat.eq_zero_or_pos S.ncard with h0 | hpos
      · obtain rfl : S = ∅ := (Set.ncard_eq_zero hSfin).mp h0
        rw [H.componentCount_spanningSub_empty, Hypergraph.order_def, ite_eq_right (by omega)]
      · obtain ⟨e₁, he₁S⟩ := (Set.ncard_pos hSfin).mp hpos
        have he₁ : e₁ ∈ E(H) := hSE he₁S
        have hlt_c := componentCount_spanningSub_singleton_ne_of_antichain hV hs.1 hs.2 hSE
          (by omega : 2 ≤ S.ncard) e₁ he₁S
        have hadd := H.componentCount_spanningSub_singleton_add_ncard hV he₁
          ((Set.ncard_pos (H.finite_of_mem_edgeSet hV he₁)).mp (by have := hmin e₁ he₁; omega))
        rw [Hypergraph.order_def] at hadd
        have hmin1 := hmin e₁ he₁
        have hle1 : e₁.ncard ≤ n :=
          Set.ncard_le_ncard (H.subset_vertexSet_of_mem_edgeSet he₁) hV
        rw [ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hbij : #(P₀.filter fun S : Set (Set V) ↦ S.ncard = 1 ∧ ∀ e ∈ S, e.ncard = n - d + 1) =
      ({e ∈ E(H) | e.ncard = n - d + 1} : Set (Set V)).ncard := by
    have hEsub_fin : ({e ∈ E(H) | e.ncard = n - d + 1} : Set (Set V)).Finite :=
      hEfin.subset fun _ h ↦ h.1
    rw [Set.ncard_eq_toFinset_card _ hEsub_fin]
    refine Finset.card_bij (fun S hS ↦ (Set.ncard_eq_one.mp (Finset.mem_filter.mp hS).2.1).choose)
      ?_ ?_ ?_
    · intro S hS
      obtain ⟨hSP, hS1, hSlen⟩ := Finset.mem_filter.mp hS
      have hSE : S ⊆ E(H) := hEfin.powerset.mem_toFinset.mp hSP
      have hch := (Set.ncard_eq_one.mp hS1).choose_spec
      have hmemS : (Set.ncard_eq_one.mp hS1).choose ∈ S :=
        Eq.mpr (congrArg ((Set.ncard_eq_one.mp hS1).choose ∈ ·) hch) (Set.mem_singleton _)
      exact hEsub_fin.mem_toFinset.mpr ⟨hSE hmemS, hSlen _ hmemS⟩
    · intro S₁ h₁ S₂ h₂ hEq
      have hc₁ := (Set.ncard_eq_one.mp (Finset.mem_filter.mp h₁).2.1).choose_spec
      have hc₂ := (Set.ncard_eq_one.mp (Finset.mem_filter.mp h₂).2.1).choose_spec
      exact hc₁.trans (hEq ▸ hc₂.symm)
    · intro e he
      obtain ⟨heE, helen⟩ := hEsub_fin.mem_toFinset.mp he
      refine ⟨{e}, Finset.mem_filter.mpr
        ⟨hEfin.powerset.mem_toFinset.mpr (Set.singleton_subset_iff.mpr heE),
          Set.ncard_singleton e, fun _ h ↦ h ▸ helen⟩, ?_⟩
      exact Set.singleton_injective
        (Set.ncard_eq_one.mp (Set.ncard_singleton e)).choose_spec.symm
  rw [Finset.sum_const, hbij]; simp

/-- Minimum-edge-size and size-$r$ hyperedge-count recovery for a finite Sperner hypergraph `H`
whose chromatic polynomial vanishes in degrees $k < m < r + k - 1$ and has $[X^k] = -k$. -/
theorem ge_and_ncard_eq_of_sperner_coeff_chromaticPoly {V : Type u} {H : Hypergraph V}
    (hV : V(H).Finite) (hs : IsSperner H) {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hord : V(H).ncard = r + (k - 1))
    (hvan : ∀ m, k < m → m < r + (k - 1) → (chromaticPoly.evalPoly H).coeff m = 0)
    (hsize_r : (chromaticPoly.evalPoly H).coeff k = -(k : ℤ)) :
    (∀ e ∈ E(H), r ≤ e.ncard) ∧ ({e ∈ E(H) | e.ncard = r} : Set (Set V)).ncard = k := by
  classical
  have hEfin : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have hge_r : ∀ e ∈ E(H), r ≤ e.ncard := by
    by_contra! hlt_ex
    obtain ⟨e₀, he₀, he₀_lt⟩ := hlt_ex
    set Ef := hEfin.toFinset
    have hEf_ne : Ef.Nonempty := ⟨e₀, hEfin.mem_toFinset.mpr he₀⟩
    set s := (Ef.image Set.ncard).min' (hEf_ne.image Set.ncard)
    have hs_le : ∀ e ∈ E(H), s ≤ e.ncard := fun e he ↦
      Finset.min'_le _ _ (Finset.mem_image_of_mem Set.ncard (hEfin.mem_toFinset.mpr he))
    obtain ⟨e_min, he_min_mem, he_min_eq⟩ :=
      Finset.mem_image.mp (Finset.min'_mem (Ef.image Set.ncard) (hEf_ne.image Set.ncard))
    have he_min : e_min ∈ E(H) := hEfin.mem_toFinset.mp he_min_mem
    have hs_ge2 : 2 ≤ s := by
      change 2 ≤ (Ef.image Set.ncard).min' (hEf_ne.image Set.ncard)
      rw [← he_min_eq]
      exact hs.1 e_min he_min
    have hs_lt_r : s < r := (hs_le e₀ he₀).trans_lt he₀_lt
    set d' := V(H).ncard - (s - 1)
    have hd'_gt : k < d' := by omega
    have hd'_lt : d' < r + (k - 1) := by omega
    have hcoeff0 : (chromaticPoly.evalPoly H).coeff d' = 0 := hvan d' hd'_gt hd'_lt
    have hcp := coeff_chromaticPoly_order_sub_pred_of_sperner hV hs hs_ge2 hs_le
      (by omega : s ≤ V(H).ncard) d' le_rfl (by omega)
    have hpos : 0 < ({f ∈ E(H) | f.ncard = V(H).ncard - d' + 1} : Set (Set V)).ncard :=
      (Set.ncard_pos (hEfin.subset (Set.sep_subset _ _))).mpr ⟨e_min, he_min, by
        have : e_min.ncard = s := he_min_eq
        omega⟩
    rw [hcoeff0] at hcp
    omega
  have hcp := coeff_chromaticPoly_order_sub_pred_of_sperner hV hs hr hge_r
    (by omega : r ≤ V(H).ncard) k (by omega) (by omega)
  have hfilt : ({e ∈ E(H) | e.ncard = V(H).ncard - k + 1} : Set (Set V)) =
      {e ∈ E(H) | e.ncard = r} := by
    ext e; simp only [Set.mem_sep_iff]; exact and_congr_right fun _ ↦ by omega
  rw [hfilt, hsize_r] at hcp
  exact ⟨hge_r, by omega⟩

private lemma componentOf_singleton_of_mem {V : Type u} {H : Hypergraph V}
    {e : Set V} (he : e ∈ E(H)) {w : V} (hw : w ∈ e) :
    (H.spanningSub {e}).componentOf w = e := by
  have hwV : w ∈ V(H.spanningSub {e}) := H.mem_vertexSet_of_mem_edgeSet he hw
  rcases H.mem_components_spanningSub_singleton he
      ((H.spanningSub {e}).componentOf_mem_components hwV) with hEq | ⟨u, -, hEq⟩
  · exact hEq
  · ext x; refine ⟨fun hx ↦ ?_, fun hxe ↦ ?_⟩
    · have hxu : x = u := Set.mem_singleton_iff.mp (hEq ▸ hx)
      have hwu : w = u :=
        Set.mem_singleton_iff.mp (hEq ▸ (H.spanningSub {e}).mem_componentOf_self hwV)
      exact (hxu.trans hwu.symm) ▸ hw
    · exact Hypergraph.mem_componentOf_iff.mpr <| Hypergraph.VertReachable.of_mem_edgeSet
        (Hypergraph.mem_spanningSub_edgeSet_iff.mpr ⟨Set.mem_singleton e, he⟩) hw hxe

private lemma componentOf_singleton_of_notMem {V : Type u} {H : Hypergraph V}
    {e : Set V} {u : V} (huV : u ∈ V(H)) (hue : u ∉ e) :
    (H.spanningSub {e}).componentOf u = {u} := by
  ext x; simp only [Hypergraph.mem_componentOf_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, _, hrel⟩ ↦ ?_, ?_⟩
  · cases hrel with
    | refl => rfl
    | tail hrel' hadj =>
      obtain ⟨f, hf, hzf, -⟩ := hadj
      obtain rfl : f = e := Set.mem_singleton_iff.mp hf.1
      have hmem : ∀ {a b : V}, Relation.ReflTransGen (H.spanningSub {f}).Adj a b →
          b ∈ f → a ∈ f := by
        intro a b hr hbf; induction hr with
        | refl => exact hbf
        | tail _ ha ih =>
          obtain ⟨g, hg, hag, -⟩ := ha
          obtain rfl : g = f := Set.mem_singleton_iff.mp hg.1
          exact ih hag
      exact (hue (hmem hrel' hzf)).elim
  · rintro rfl; exact Hypergraph.VertReachable.refl (by simpa using huV)

private lemma componentCount_spanningSub_pair_of_nonempty_ncard {V : Type u} {H : Hypergraph V}
    {r : ℕ} (hV : V(H).Finite) {e₁ e₂ : Set V} (he₁ : e₁ ∈ E(H)) (hr₁ : e₁.ncard = r)
    (he₂ : e₂ ∈ E(H)) (hr₂ : e₂.ncard = r) (hinter : (e₁ ∩ e₂).Nonempty) :
    (H.spanningSub {e₁, e₂}).componentCount + 2 * r =
      V(H).ncard + (e₁ ∩ e₂).ncard + 1 := by
  obtain ⟨w₀, hw₀₁, hw₀₂⟩ := hinter
  have hfin₂ := H.finite_of_mem_edgeSet hV he₂
  rw [Set.singleton_union.symm]
  have h1 := H.componentCount_spanningSub_singleton_add_ncard hV he₁ ⟨w₀, hw₀₁⟩
  rw [Hypergraph.order_def, hr₁] at h1
  have h2 := H.componentCount_spanningSub_union_singleton_add_ncard hV {e₁} he₂ ⟨w₀, hw₀₂⟩
  have hKe_eq : {C ∈ (H.spanningSub {e₁}).components | (C ∩ e₂).Nonempty} =
      insert e₁ ((fun u : V ↦ ({u} : Set V)) '' (e₂ \ e₁)) := by
    ext C; simp only [Set.mem_sep_iff, Set.mem_insert_iff, Set.mem_image]
    constructor
    · rintro ⟨hC, x, hxC, hxe₂⟩
      have hCx := (H.spanningSub {e₁}).componentOf_eq_of_mem_components hC hxC
      by_cases hxe₁ : x ∈ e₁
      · exact Or.inl (hCx.symm.trans (componentOf_singleton_of_mem he₁ hxe₁))
      · exact Or.inr ⟨x, ⟨hxe₂, hxe₁⟩,
          (componentOf_singleton_of_notMem
            (H.mem_vertexSet_of_mem_edgeSet he₂ hxe₂) hxe₁).symm.trans hCx⟩
    · rintro (hCe₁ | ⟨u, ⟨hue₂, hue₁⟩, hCu⟩)
      · rw [hCe₁]
        have hw₀V : w₀ ∈ V(H.spanningSub {e₁}) := H.mem_vertexSet_of_mem_edgeSet he₁ hw₀₁
        exact ⟨Hypergraph.mem_components_iff.mpr
          ⟨w₀, hw₀V, componentOf_singleton_of_mem he₁ hw₀₁⟩, w₀, hw₀₁, hw₀₂⟩
      · rw [← hCu]
        have huV : u ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he₂ hue₂
        exact ⟨Hypergraph.mem_components_iff.mpr
          ⟨u, by simpa using huV, componentOf_singleton_of_notMem huV hue₁⟩, u, rfl, hue₂⟩
  have he₁_notMem : e₁ ∉ (fun u : V ↦ ({u} : Set V)) '' (e₂ \ e₁) := by
    rintro ⟨u, ⟨-, hue₁⟩, hEq⟩; exact hue₁ (hEq ▸ Set.mem_singleton u)
  rw [hKe_eq, Set.ncard_insert_of_notMem he₁_notMem (hfin₂.sdiff.image _),
    Set.ncard_image_of_injective _ Set.singleton_injective] at h2
  have hpart := Set.ncard_inter_add_ncard_sdiff_eq_ncard e₂ e₁ hfin₂
  rw [Set.inter_comm, hr₂] at hpart
  omega

private lemma componentCount_spanningSub_pair_of_disjoint_ncard {V : Type u} {H : Hypergraph V}
    {r : ℕ} (hV : V(H).Finite) {e₁ e₂ : Set V} (he₁ : e₁ ∈ E(H)) (hr₁ : e₁.ncard = r)
    (he₂ : e₂ ∈ E(H)) (hr₂ : e₂.ncard = r) (hr : 1 ≤ r) (hdisj : Disjoint e₁ e₂) :
    (H.spanningSub {e₁, e₂}).componentCount + 2 * r = V(H).ncard + 2 := by
  have hfin₁ := H.finite_of_mem_edgeSet hV he₁
  have hfin₂ := H.finite_of_mem_edgeSet hV he₂
  have hne₁ : e₁.Nonempty := (Set.ncard_pos hfin₁).mp (by omega)
  have hne₂ : e₂.Nonempty := (Set.ncard_pos hfin₂).mp (by omega)
  rw [Set.singleton_union.symm]
  have h1 := H.componentCount_spanningSub_singleton_add_ncard hV he₁ hne₁
  rw [Hypergraph.order_def, hr₁] at h1
  have h2 := H.componentCount_spanningSub_union_singleton_add_ncard hV {e₁} he₂ hne₂
  have hKe_eq : {C ∈ (H.spanningSub {e₁}).components | (C ∩ e₂).Nonempty} =
      (fun u : V ↦ ({u} : Set V)) '' e₂ := by
    ext C; simp only [Set.mem_sep_iff, Set.mem_image]
    constructor
    · rintro ⟨hC, x, hxC, hxe₂⟩
      have hxe₁ : x ∉ e₁ := Set.disjoint_right.mp hdisj hxe₂
      have hxV : x ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he₂ hxe₂
      exact ⟨x, hxe₂, (componentOf_singleton_of_notMem hxV hxe₁).symm.trans
        ((H.spanningSub {e₁}).componentOf_eq_of_mem_components hC hxC)⟩
    · rintro ⟨u, hue₂, rfl⟩
      have hue₁ : u ∉ e₁ := Set.disjoint_right.mp hdisj hue₂
      have huV : u ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he₂ hue₂
      exact ⟨Hypergraph.mem_components_iff.mpr
        ⟨u, by simpa using huV, componentOf_singleton_of_notMem huV hue₁⟩, u, rfl, hue₂⟩
  rw [hKe_eq, Set.ncard_image_of_injective _ Set.singleton_injective, hr₂] at h2
  omega

/-- Spanning-subgraph component-count identity for two intersecting hyperedges in a finite
`r`-uniform hypergraph: $c(H_{\{e_1, e_2\}}) + 2r = |V(H)| + |e_1 \cap e_2| + 1$. -/
theorem componentCount_spanningSub_pair_of_nonempty {V : Type u} {H : Hypergraph V}
    {r : ℕ} (hV : V(H).Finite) (hu : H.IsUniform r) {e₁ e₂ : Set V}
    (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H)) (hinter : (e₁ ∩ e₂).Nonempty) :
    (H.spanningSub {e₁, e₂}).componentCount + 2 * r =
      V(H).ncard + (e₁ ∩ e₂).ncard + 1 :=
  componentCount_spanningSub_pair_of_nonempty_ncard hV he₁ (hu.ncard_eq he₁) he₂
    (hu.ncard_eq he₂) hinter

/-- Spanning-subgraph component-count identity for two disjoint hyperedges in a finite `r`-uniform
hypergraph (`1 ≤ r`): $c(H_{\{e_1, e_2\}}) + 2r = |V(H)| + 2$. -/
theorem componentCount_spanningSub_pair_of_disjoint {V : Type u} {H : Hypergraph V}
    {r : ℕ} (hV : V(H).Finite) (hu : H.IsUniform r) {e₁ e₂ : Set V}
    (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H)) (hr : 1 ≤ r) (hdisj : Disjoint e₁ e₂) :
    (H.spanningSub {e₁, e₂}).componentCount + 2 * r = V(H).ncard + 2 :=
  componentCount_spanningSub_pair_of_disjoint_ncard hV he₁ (hu.ncard_eq he₁) he₂
    (hu.ncard_eq he₂) hr hdisj

private lemma ncard_inter_eq_sub_one_of_pair_componentCount {V : Type u} {H : Hypergraph V}
    {r k : ℕ} (hV : V(H).Finite) (hr : 3 ≤ r) (hord : V(H).ncard = r + (k - 1))
    {e₁ e₂ : Set V} (he₁ : e₁ ∈ E(H)) (hr₁ : e₁.ncard = r) (he₂ : e₂ ∈ E(H))
    (hr₂ : e₂.ncard = r) (hcomp : (H.spanningSub {e₁, e₂}).componentCount = k - 1) :
    (e₁ ∩ e₂).ncard = r - 1 := by
  by_cases hinter : (e₁ ∩ e₂).Nonempty
  · have hform := componentCount_spanningSub_pair_of_nonempty_ncard hV he₁ hr₁ he₂ hr₂ hinter
    rw [hcomp, hord] at hform; omega
  · exfalso
    have hdisj : Disjoint e₁ e₂ := Set.disjoint_iff_inter_eq_empty.mpr
      (Set.not_nonempty_iff_eq_empty.mp hinter)
    have hform := componentCount_spanningSub_pair_of_disjoint_ncard hV he₁ hr₁ he₂ hr₂
      (by omega) hdisj
    rw [hcomp, hord] at hform; omega

private lemma not_three_le_ncard_of_mem_nbcAll_of_pair_le {V : Type u} {H : Hypergraph V}
    (hV : V(H).Finite) {lt : E(H) → E(H) → Prop} [IsStrictTotalOrder E(H) lt]
    {S : Set (Set V)} {d : ℕ} (hS_nbc : S ∈ H.nbcAll lt)
    (hScomp : (H.spanningSub S).componentCount = d)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (H.spanningSub {x, y}).componentCount ≤ d) :
    ¬ (3 ≤ S.ncard) := by
  intro h3
  have hSE : S ⊆ E(H) := (Hypergraph.mem_nbcAll_iff.mp hS_nbc).1
  have hSfin : S.Finite := (H.finite_edgeSet_of_finite_vertexSet hV).subset hSE
  obtain ⟨a, haS⟩ := (Set.ncard_pos hSfin).mp (by omega)
  obtain ⟨b, hbS, hba⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < S.ncard) a
  have hS_ab : 1 ≤ (S \ {a, b}).ncard := by
    have hpart := Set.ncard_sdiff_add_ncard_of_subset
      (by rintro x (rfl | rfl) <;> assumption : ({a, b} : Set (Set V)) ⊆ S) hSfin
    rw [Set.ncard_pair hba.symm] at hpart; omega
  obtain ⟨c, hc_diff⟩ := (Set.ncard_pos hSfin.sdiff).mp hS_ab
  have hca : c ≠ a := fun h ↦ hc_diff.2 (Or.inl h)
  have hcb : c ≠ b := fun h ↦ hc_diff.2 (Or.inr h)
  set T : Set (Set V) := {a, b, c}
  have hTS : T ⊆ S := by rintro x (rfl | rfl | rfl); exacts [haS, hbS, hc_diff.1]
  have hTE : T ⊆ E(H) := hTS.trans hSE
  have hT_pres : H.IsComponentPreserving T := by
    refine Hypergraph.isComponentPreserving_iff.mpr ⟨hTE, ⟨a, Set.mem_insert a _⟩, fun f hfT ↦ ?_⟩
    obtain ⟨x, y, hxy, hxT, hyT, hdiff⟩ :
        ∃ x y, x ≠ y ∧ x ∈ T ∧ y ∈ T ∧ T \ {f} = {x, y} := by
      rcases hfT with hfa | hfb | hfc
      · refine ⟨b, c, hcb.symm, by simp [T], by simp [T], ?_⟩
        rw [hfa]; exact triple_sdiff_singleton hba.symm hca.symm
      · refine ⟨a, c, hca.symm, by simp [T], by simp [T], ?_⟩
        have hT' : T = {b, a, c} := by ext g; simp [T, or_left_comm]
        rw [hfb, hT']; exact triple_sdiff_singleton hba hcb.symm
      · refine ⟨a, b, hba.symm, by simp [T], by simp [T], ?_⟩
        have hfc' : f = c := Set.mem_singleton_iff.mp hfc
        have hT' : T = {c, a, b} := by ext g; simp [T, or_comm, or_left_comm]
        rw [hfc', hT']; exact triple_sdiff_singleton hca hcb
    have h1 : d ≤ (H.spanningSub T).componentCount :=
      hScomp ▸ componentCount_spanningSub_antitone hV hTS
    have h2 := componentCount_spanningSub_antitone hV (Set.sdiff_subset : T \ {f} ⊆ T)
    have h3' : (H.spanningSub (T \ {f})).componentCount ≤ d :=
      hdiff ▸ hpair x (hTS hxT) y (hTS hyT) hxy
    omega
  obtain ⟨F₀, hF₀T, hF₀⟩ := hT_pres.exists_isDeltaCycle_subset hV
  exact H.not_subset_of_mem_nbcAll_of_isDeltaCycle hV hS_nbc hF₀ (hF₀T.trans hTS)

private lemma strictTotalOrder_of_injective {α β : Type*} [LinearOrder β] {f : α → β}
    (hf : Function.Injective f) : IsStrictTotalOrder α (fun a b ↦ f a < f b) where
  toTrichotomous := Std.trichotomous_of_rel_or_eq_or_rel_swap fun {a b} ↦
    (lt_trichotomy (f a) (f b)).imp id (Or.imp (fun h ↦ hf h) id)
  irrefl _ := lt_irrefl _
  trans _ _ _ := lt_trans

/-- Core-recovery theorem for finite Sperner hypergraphs (`3 ≤ r`, `2 ≤ k`): if
`V(H).ncard = r + (k - 1)`, every hyperedge has size `≥ r`, exactly `k` hyperedges have size `r`,
and `[X^{k - 1}] χ(H; X) = k.choose 2`, then all `k` hyperedges of size `r` share a common core of
cardinality `r - 1` as their pairwise intersection. -/
theorem exists_core_of_sperner_coeff_pred_eq_choose_two {V : Type u} {H : Hypergraph V}
    {r k : ℕ} (hV : V(H).Finite) (hs : IsSperner H) (hr : 3 ≤ r) (hk : 2 ≤ k)
    (hord : V(H).ncard = r + (k - 1)) (hmin : ∀ e ∈ E(H), r ≤ e.ncard)
    (hEr : ({e ∈ E(H) | e.ncard = r} : Set (Set V)).ncard = k)
    (hcoeff : (chromaticPoly.evalPoly H).coeff (k - 1) = (k.choose 2 : ℤ)) :
    ∃ core : Set V, core.ncard = r - 1 ∧
      (∀ e ∈ E(H), e.ncard = r → core ⊆ e) ∧
      (∀ e₁ ∈ E(H), e₁.ncard = r → ∀ e₂ ∈ E(H), e₂.ncard = r → e₁ ≠ e₂ →
        e₁ ∩ e₂ = core) := by
  classical
  have hs_min : ∀ e ∈ E(H), 2 ≤ e.ncard := (isSperner_def H).mp hs |>.1
  have hs_anti : IsAntichain (· ⊆ ·) E(H) := (isSperner_def H).mp hs |>.2
  set Er : Set (Set V) := {e ∈ E(H) | e.ncard = r}
  have hEfin : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have hEr_fin : Er.Finite := hEfin.subset fun _ h ↦ h.1
  have hpair_bound : ∀ e₁ ∈ E(H), ∀ e₂ ∈ E(H), e₁ ≠ e₂ →
      (H.spanningSub {e₁, e₂}).componentCount ≤ k - 1 ∧
        ((H.spanningSub {e₁, e₂}).componentCount = k - 1 → e₁ ∈ Er ∧ e₂ ∈ Er) := by
    intro e₁ he₁ e₂ he₂ hne
    have hlt₁ := componentCount_spanningSub_pair_lt_singleton hV he₁ he₂ (hs_min e₂ he₂)
      (fun hsub ↦ hs_anti he₂ he₁ hne.symm hsub)
    have hlt₂ := componentCount_spanningSub_pair_lt_singleton hV he₂ he₁ (hs_min e₁ he₁)
      (fun hsub ↦ hs_anti he₁ he₂ hne hsub)
    rw [Set.pair_comm] at hlt₂
    have hadd₁ := H.componentCount_spanningSub_singleton_add_ncard hV he₁
      ((Set.ncard_pos (H.finite_of_mem_edgeSet hV he₁)).mp (by have := hmin e₁ he₁; omega))
    have hadd₂ := H.componentCount_spanningSub_singleton_add_ncard hV he₂
      ((Set.ncard_pos (H.finite_of_mem_edgeSet hV he₂)).mp (by have := hmin e₂ he₂; omega))
    rw [Hypergraph.order_def, hord] at hadd₁ hadd₂
    have hm₁ := hmin e₁ he₁
    have hm₂ := hmin e₂ he₂
    exact ⟨by omega, fun hEq ↦ ⟨⟨he₁, by omega⟩, ⟨he₂, by omega⟩⟩⟩
  have : Finite E(H) := hEfin.to_subtype
  obtain ⟨_, ⟨emb⟩⟩ := Finite.exists_equiv_fin E(H)
  let lt : E(H) → E(H) → Prop := fun a b ↦ emb a < emb b
  have _ : IsStrictTotalOrder E(H) lt := strictTotalOrder_of_injective emb.injective
  set N₀ := (H.finite_nbcAll hV lt).toFinset
  have hnbc_le_two : ∀ S ∈ N₀, (H.spanningSub S).componentCount = k - 1 →
      S.ncard = 1 ∨ S.ncard = 2 := by
    intro S hSN hScomp
    have hS_nbc : S ∈ H.nbcAll lt := (H.finite_nbcAll hV lt).mem_toFinset.mp hSN
    have hSE : S ⊆ E(H) := (Hypergraph.mem_nbcAll_iff.mp hS_nbc).1
    have hSfin : S.Finite := hEfin.subset hSE
    have hnot3 := not_three_le_ncard_of_mem_nbcAll_of_pair_le hV hS_nbc hScomp
      (fun x hx y hy hxy ↦ (hpair_bound x (hSE hx) y (hSE hy) hxy).1)
    by_contra! hbad
    have h0 : S.ncard = 0 := by omega
    rw [(Set.ncard_eq_zero hSfin).mp h0, H.componentCount_spanningSub_empty,
      Hypergraph.order_def, hord] at hScomp
    omega
  set GoodPairs := N₀.filter fun S ↦ (H.spanningSub S).componentCount = k - 1 ∧ S.ncard = 2
  have hle_good : (k.choose 2 : ℤ) ≤ (#GoodPairs : ℤ) := by
    rw [← hcoeff, chromaticPoly_eq_sum_nbcAll hV lt, finsetSum_coeff]
    have hle_term : ∀ S ∈ N₀,
        ((-1 : ℤ[X]) ^ S.ncard * X ^ (H.spanningSub S).componentCount).coeff (k - 1) ≤
          if (H.spanningSub S).componentCount = k - 1 ∧ S.ncard = 2 then (1 : ℤ) else 0 := by
      intro S hSN
      rw [coeff_neg_one_pow_mul_X_pow]
      by_cases hSc : (H.spanningSub S).componentCount = k - 1
      · rw [ite_eq_left hSc.symm]
        rcases hnbc_le_two S hSN hSc with h1 | h2
        · rw [h1, ite_eq_right (by omega)]; norm_num
        · rw [h2, ite_eq_left ⟨hSc, rfl⟩]; norm_num
      · rw [ite_eq_right (Ne.symm hSc), ite_eq_right (fun h ↦ hSc h.1)]
    exact (Finset.sum_le_sum hle_term).trans_eq (by rw [Finset.sum_boole])
  set AllErPairs := hEr_fin.toFinset.powersetCard 2
  let fromFin : Finset (Set V) → Set (Set V) := fun T ↦ (T : Set (Set V))
  have hAll_card : #AllErPairs = k.choose 2 := by
    rw [Finset.card_powersetCard, ← Set.ncard_eq_toFinset_card Er hEr_fin, hEr]
  have hsub_good : GoodPairs ⊆ AllErPairs.image fromFin := by
    intro S hS
    obtain ⟨hSN, hSc, hS2⟩ := Finset.mem_filter.mp hS
    have hSE : S ⊆ E(H) := (Hypergraph.mem_nbcAll_iff.mp
      ((H.finite_nbcAll hV lt).mem_toFinset.mp hSN)).1
    have hSfin : S.Finite := hEfin.subset hSE
    refine Finset.mem_image.mpr ⟨hSfin.toFinset, Finset.mem_powersetCard.mpr ⟨fun e he ↦ ?_, ?_⟩,
      Set.Finite.coe_toFinset hSfin⟩
    · have heS : e ∈ S := hSfin.mem_toFinset.mp he
      obtain ⟨e', he'S, hne⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < S.ncard) e
      have hpair_eq : S = {e, e'} := (Set.eq_of_subset_of_ncard_le
        (Set.pair_subset heS he'S) (by rw [hS2, Set.ncard_pair hne.symm]) hSfin).symm
      exact hEr_fin.mem_toFinset.mpr
        ((hpair_bound e (hSE heS) e' (hSE he'S) hne.symm).2 (hpair_eq ▸ hSc)).1
    · rw [← Set.ncard_eq_toFinset_card S hSfin, hS2]
  have hGood_eq : GoodPairs = AllErPairs.image fromFin :=
    Finset.eq_of_subset_of_card_le hsub_good <|
      Finset.card_image_le.trans (hAll_card ▸ Int.ofNat_le.mp hle_good)
  have hEr_pair : ∀ e₁ ∈ Er, ∀ e₂ ∈ Er, e₁ ≠ e₂ →
      {e₁, e₂} ∈ H.nbcAll lt ∧ (H.spanningSub {e₁, e₂}).componentCount = k - 1 ∧
        (e₁ ∩ e₂).ncard = r - 1 := by
    intro e₁ he₁ e₂ he₂ hne
    have hmem : ({e₁, e₂} : Set (Set V)) ∈ AllErPairs.image fromFin := by
      refine Finset.mem_image.mpr ⟨{e₁, e₂}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩,
        by simp [fromFin]⟩
      intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf2
      · exact hEr_fin.mem_toFinset.mpr he₁
      · exact (Finset.mem_singleton.mp hf2) ▸ hEr_fin.mem_toFinset.mpr he₂
    rw [← hGood_eq] at hmem
    obtain ⟨hN, hcomp, -⟩ := Finset.mem_filter.mp hmem
    exact ⟨(H.finite_nbcAll hV lt).mem_toFinset.mp hN, hcomp,
      ncard_inter_eq_sub_one_of_pair_componentCount hV hr hord he₁.1 he₁.2 he₂.1 he₂.2 hcomp⟩
  obtain ⟨e₀, he₀⟩ := (Set.ncard_pos hEr_fin).mp (by omega)
  obtain ⟨e₁, he₁, he₁₀⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < Er.ncard) e₀
  set core := e₀ ∩ e₁
  have hcore_card : core.ncard = r - 1 := (hEr_pair e₀ he₀ e₁ he₁ he₁₀.symm).2.2
  have hcore_sub : ∀ e ∈ Er, core ⊆ e := by
    intro e he
    by_cases he0 : e = e₀
    · rw [he0]; exact Set.inter_subset_left
    · by_cases he1 : e = e₁
      · rw [he1]; exact Set.inter_subset_right
      · by_contra hnot_sub
        obtain ⟨x₀, hx₀_core, hx₀_ne⟩ := Set.not_subset.mp hnot_sub
        have hfin0 := H.finite_of_mem_edgeSet hV he₀.1
        have hfin1 := H.finite_of_mem_edgeSet hV he₁.1
        have hfine := H.finite_of_mem_edgeSet hV he.1
        have hsub0 : e₀ \ {x₀} ⊆ e := by
          have hs0 : e₀ ∩ e ⊆ e₀ \ {x₀} := fun z ⟨hz0, hze⟩ ↦
            ⟨hz0, fun hz ↦ hx₀_ne (Set.mem_singleton_iff.mp hz ▸ hze)⟩
          have hc0 : (e₀ \ {x₀}).ncard = r - 1 := by
            have hp := Set.ncard_sdiff_add_ncard_of_subset
              (Set.singleton_subset_iff.mpr hx₀_core.1) hfin0
            rw [Set.ncard_singleton, he₀.2] at hp; omega
          have heq0 := Set.eq_of_subset_of_ncard_le hs0
            (by rw [hc0, (hEr_pair e₀ he₀ e he (Ne.symm he0)).2.2]) hfin0.sdiff
          exact heq0 ▸ Set.inter_subset_right
        have hsub1 : e₁ \ {x₀} ⊆ e := by
          have hs1 : e₁ ∩ e ⊆ e₁ \ {x₀} := fun z ⟨hz1, hze⟩ ↦
            ⟨hz1, fun hz ↦ hx₀_ne (Set.mem_singleton_iff.mp hz ▸ hze)⟩
          have hc1 : (e₁ \ {x₀}).ncard = r - 1 := by
            have hp := Set.ncard_sdiff_add_ncard_of_subset
              (Set.singleton_subset_iff.mpr hx₀_core.2) hfin1
            rw [Set.ncard_singleton, he₁.2] at hp; omega
          have heq1 := Set.eq_of_subset_of_ncard_le hs1
            (by rw [hc1, (hEr_pair e₁ he₁ e he (Ne.symm he1)).2.2]) hfin1.sdiff
          exact heq1 ▸ Set.inter_subset_right
        have he_sub_union : e ⊆ e₀ ∪ e₁ := by
          have hsu : (e₀ ∪ e₁) \ {x₀} ⊆ e := fun z ⟨hzu, hzx⟩ ↦
            hzu.elim (fun hz0 ↦ hsub0 ⟨hz0, hzx⟩) (fun hz1 ↦ hsub1 ⟨hz1, hzx⟩)
          have hunion_card : (e₀ ∪ e₁).ncard = r + 1 := by
            have hu := Set.ncard_union_add_ncard_inter e₀ e₁ hfin0 hfin1
            rw [he₀.2, he₁.2, hcore_card] at hu; omega
          have hsdiff_card : ((e₀ ∪ e₁) \ {x₀}).ncard = r := by
            have hp := Set.ncard_sdiff_add_ncard_of_subset
              (Set.singleton_subset_iff.mpr (Set.mem_union_left _ hx₀_core.1)) (hfin0.union hfin1)
            rw [Set.ncard_singleton, hunion_card] at hp; omega
          have heq_u := Set.eq_of_subset_of_ncard_le hsu (by rw [hsdiff_card, he.2]) hfine
          exact heq_u ▸ Set.sdiff_subset
        set T : Set (Set V) := {e₀, e₁, e}
        have hT_comp : (H.spanningSub T).componentCount = k - 1 := by
          have hT_eq : T = {e₀, e₁} ∪ {e} := by
            ext f
            simp only [T, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc]
          have hw₀V : x₀ ∈ V(H.spanningSub {e₀, e₁}) :=
            H.mem_vertexSet_of_mem_edgeSet he₀.1 hx₀_core.1
          let C₀ := (H.spanningSub {e₀, e₁}).componentOf x₀
          have hC₀_mem : C₀ ∈ (H.spanningSub {e₀, e₁}).components :=
            (H.spanningSub {e₀, e₁}).componentOf_mem_components hw₀V
          have he_sub_C₀ : e ⊆ C₀ := fun z hze ↦ by
            rcases he_sub_union hze with hz0 | hz1
            · exact Hypergraph.mem_componentOf_iff.mpr <|
                Hypergraph.VertReachable.of_mem_edgeSet
                  (Hypergraph.mem_spanningSub_edgeSet_iff.mpr ⟨Set.mem_insert _ _, he₀.1⟩)
                  hx₀_core.1 hz0
            · exact Hypergraph.mem_componentOf_iff.mpr <|
                Hypergraph.VertReachable.of_mem_edgeSet
                  (Hypergraph.mem_spanningSub_edgeSet_iff.mpr
                    ⟨Set.mem_insert_of_mem _ (Set.mem_singleton _), he₁.1⟩)
                  hx₀_core.2 hz1
          have hne_e : e.Nonempty := (Set.ncard_pos hfine).mp (by rw [he.2]; omega)
          rw [hT_eq, (H.componentCount_spanningSub_union_singleton_eq_iff hV {e₀, e₁} he.1
            hne_e).mpr ⟨C₀, hC₀_mem, he_sub_C₀⟩]
          exact (hEr_pair e₀ he₀ e₁ he₁ he₁₀.symm).2.1
        have hTE : T ⊆ E(H) := by rintro f (rfl | rfl | rfl); exacts [he₀.1, he₁.1, he.1]
        have hT_pres : H.IsComponentPreserving T := by
          refine Hypergraph.isComponentPreserving_iff.mpr ⟨hTE, ⟨e₀, Set.mem_insert _ _⟩,
            fun f hfT ↦ ?_⟩
          rw [hT_comp]
          rcases hfT with hfe0 | hfe1 | hf3
          · rw [hfe0, triple_sdiff_singleton he₁₀.symm (Ne.symm he0)]
            exact (hEr_pair e₁ he₁ e he (Ne.symm he1)).2.1
          · have hT' : T = {e₁, e₀, e} := by ext g; simp [T, or_left_comm]
            rw [hfe1, hT', triple_sdiff_singleton he₁₀ (Ne.symm he1)]
            exact (hEr_pair e₀ he₀ e he (Ne.symm he0)).2.1
          · have hfe : f = e := Set.mem_singleton_iff.mp hf3
            have hT' : T = {e, e₀, e₁} := by ext g; simp [T, or_comm, or_left_comm]
            rw [hfe, hT', triple_sdiff_singleton he0 he1]
            exact (hEr_pair e₀ he₀ e₁ he₁ he₁₀.symm).2.1
        obtain ⟨F₀, hF₀T, hF₀⟩ := hT_pres.exists_isDeltaCycle_subset hV
        have hF₀3 := hF₀.three_le_ncard hV hs_min
        have hT_card : T.ncard ≤ 3 := by
          calc
            T.ncard ≤ ({e₁, e} : Set (Set V)).ncard + 1 := Set.ncard_insert_le e₀ {e₁, e}
            _ ≤ ({e} : Set (Set V)).ncard + 1 + 1 :=
              Nat.add_le_add_right (Set.ncard_insert_le e₁ {e}) 1
            _ = 3 := by rw [Set.ncard_singleton]
        have hF₀_eq : F₀ = T :=
          Set.eq_of_subset_of_ncard_le hF₀T (by omega) (Set.toFinite T)
        have hT_delta : H.IsDeltaCycle T := hF₀_eq ▸ hF₀
        let Tfin : Finset E(H) := {⟨e₀, he₀.1⟩, ⟨e₁, he₁.1⟩, ⟨e, he.1⟩}
        obtain ⟨p_max, hp_mem, hp_max⟩ :=
          Tfin.exists_max_image emb ⟨⟨e₀, he₀.1⟩, Finset.mem_insert_self _ _⟩
        have hpT : p_max.1 ∈ T := by
          rcases Finset.mem_insert.mp hp_mem with rfl | hp2
          · exact Set.mem_insert _ _
          · rcases Finset.mem_insert.mp hp2 with rfl | hp3
            · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
            · rw [Finset.mem_singleton.mp hp3]
              exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        have hB_broken : H.IsBrokenCycle lt (T \ {p_max.1}) := by
          rw [Hypergraph.isBrokenCycle_def]
          refine ⟨T, hT_delta, p_max.1, hpT, fun f hf hne ↦ ?_, rfl⟩
          have hf_mem : (⟨f, hT_delta.subset_edgeSet hf⟩ : E(H)) ∈ Tfin := by
            rcases hf with h1 | h2 | hf3
            · subst h1; exact Finset.mem_insert_self _ _
            · subst h2; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · have hfe : f = e := Set.mem_singleton_iff.mp hf3
              subst hfe
              exact Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          exact lt_of_le_of_ne (hp_max _ hf_mem) fun hEq ↦
            hne (congrArg Subtype.val (emb.injective hEq))
        have hB_nbc : T \ {p_max.1} ∈ H.nbcAll lt := by
          rcases hpT with h1 | h2 | h3
          · rw [h1, triple_sdiff_singleton he₁₀.symm (Ne.symm he0)]
            exact (hEr_pair e₁ he₁ e he (Ne.symm he1)).1
          · have hT' : T = {e₁, e₀, e} := by ext g; simp [T, or_left_comm]
            rw [h2, hT', triple_sdiff_singleton he₁₀ (Ne.symm he1)]
            exact (hEr_pair e₀ he₀ e he (Ne.symm he0)).1
          · have hpe : p_max.1 = e := Set.mem_singleton_iff.mp h3
            have hT' : T = {e, e₀, e₁} := by ext g; simp [T, or_comm, or_left_comm]
            rw [hpe, hT', triple_sdiff_singleton he0 he1]
            exact (hEr_pair e₀ he₀ e₁ he₁ he₁₀.symm).1
        exact (Hypergraph.mem_nbcAll_iff.mp hB_nbc).2 _ hB_broken Set.Subset.rfl
  refine ⟨core, hcore_card, fun e he hr_e ↦ hcore_sub e ⟨he, hr_e⟩,
    fun d₁ hd₁ hr₁ d₂ hd₂ hr₂ hne ↦ ?_⟩
  exact (Set.eq_of_subset_of_ncard_le
    (Set.subset_inter (hcore_sub d₁ ⟨hd₁, hr₁⟩) (hcore_sub d₂ ⟨hd₂, hr₂⟩))
    (by rw [(hEr_pair d₁ ⟨hd₁, hr₁⟩ d₂ ⟨hd₂, hr₂⟩ hne).2.2, hcore_card])
    ((H.finite_of_mem_edgeSet hV hd₁).inter_of_left _)).symm

private lemma ncard_eq_two_of_mem_nbcAll_uniform {V : Type u} {H : Hypergraph V} {r d : ℕ}
    (hV : V(H).Finite) (hu : H.IsUniform r) (hr : 2 ≤ r) (hd : d < V(H).ncard - (r - 1))
    {lt : E(H) → E(H) → Prop} [IsStrictTotalOrder E(H) lt] {S : Set (Set V)}
    (hS_nbc : S ∈ H.nbcAll lt) (hScomp : (H.spanningSub S).componentCount = d)
    (hpair : ∀ x ∈ E(H), ∀ y ∈ E(H), x ≠ y → (H.spanningSub {x, y}).componentCount ≤ d) :
    S.ncard = 2 := by
  have hSE : S ⊆ E(H) := (Hypergraph.mem_nbcAll_iff.mp hS_nbc).1
  have hSfin : S.Finite := (H.finite_edgeSet_of_finite_vertexSet hV).subset hSE
  have hnot3 := not_three_le_ncard_of_mem_nbcAll_of_pair_le hV hS_nbc hScomp
    (fun x hx y hy hxy ↦ hpair x (hSE hx) y (hSE hy) hxy)
  by_contra hne2
  rcases (by omega : S.ncard = 0 ∨ S.ncard = 1) with h0 | h1
  · rw [(Set.ncard_eq_zero hSfin).mp h0, H.componentCount_spanningSub_empty,
      Hypergraph.order_def] at hScomp; omega
  · obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp h1
    have he : e ∈ E(H) := hSE (Set.mem_singleton e)
    have hadd := H.componentCount_spanningSub_singleton_add_ncard hV he
      ((hu.hasNonemptyEdges (by omega)) e he)
    rw [Hypergraph.order_def, hu.ncard_eq he, hScomp] at hadd; omega

private lemma coeff_chromaticPoly_eq_card_nbcAll_filter {V : Type u} {H : Hypergraph V}
    {r d : ℕ} (hV : V(H).Finite) (hu : H.IsUniform r) (hr : 2 ≤ r)
    (hd : d < V(H).ncard - (r - 1)) {lt : E(H) → E(H) → Prop} [IsStrictTotalOrder E(H) lt]
    (hpair : ∀ x ∈ E(H), ∀ y ∈ E(H), x ≠ y → (H.spanningSub {x, y}).componentCount ≤ d) :
    (chromaticPoly.evalPoly H).coeff d =
      (#((H.finite_nbcAll hV lt).toFinset.filter
        fun S ↦ (H.spanningSub S).componentCount = d) : ℤ) := by
  rw [chromaticPoly_eq_sum_nbcAll hV lt, finsetSum_coeff]
  have hterm : ∀ S ∈ (H.finite_nbcAll hV lt).toFinset,
      ((-1 : ℤ[X]) ^ S.ncard * X ^ (H.spanningSub S).componentCount).coeff d =
        if (H.spanningSub S).componentCount = d then 1 else 0 := by
    intro S hSN
    rw [coeff_neg_one_pow_mul_X_pow]
    by_cases hSd : (H.spanningSub S).componentCount = d
    · have hS_nbc : S ∈ H.nbcAll lt := (H.finite_nbcAll hV lt).mem_toFinset.mp hSN
      rw [ite_eq_left hSd.symm, ite_eq_left hSd,
        ncard_eq_two_of_mem_nbcAll_uniform hV hu hr hd hS_nbc hSd hpair]
      norm_num
    · rw [ite_eq_right (Ne.symm hSd), ite_eq_right hSd]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]

/-- Upper bound on spanning-subgraph component counts of hyperedge pairs in a finite `r`-uniform
hypergraph (`2 ≤ r`) when all chromatic coefficients strictly between `d₀` and
`V(H).ncard - (r - 1)` vanish. -/
theorem pair_componentCount_le_of_coeff_vanishing {V : Type u} {H : Hypergraph V}
    {r d₀ : ℕ} (hV : V(H).Finite) (hu : H.IsUniform r) (hr : 2 ≤ r)
    (hd₀ : d₀ < V(H).ncard - (r - 1))
    (hvan : ∀ m, d₀ < m → m < V(H).ncard - (r - 1) → (chromaticPoly.evalPoly H).coeff m = 0) :
    ∀ e₁ ∈ E(H), ∀ e₂ ∈ E(H), e₁ ≠ e₂ →
      (H.spanningSub {e₁, e₂}).componentCount ≤ d₀ := by
  by_contra! hgt_ex
  obtain ⟨e₁, he₁, e₂, he₂, he₁₂, hgt₀⟩ := hgt_ex
  have hcard2 : ∀ e ∈ E(H), 2 ≤ e.ncard := fun e he ↦ by rw [hu.ncard_eq he]; omega
  have hEfin : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have : Finite E(H) := hEfin.to_subtype
  obtain ⟨m_e, ⟨emb⟩⟩ := Finite.exists_equiv_fin E(H)
  let edge : Fin m_e → Set V := fun i ↦ (emb.symm i).1
  have hedge : ∀ i, edge i ∈ E(H) := fun i ↦ (emb.symm i).2
  have hedge_inj : Function.Injective edge := fun _ _ h ↦ emb.symm.injective (Subtype.ext h)
  let lt : E(H) → E(H) → Prop := fun a b ↦ emb a < emb b
  have _ : IsStrictTotalOrder E(H) lt := strictTotalOrder_of_injective emb.injective
  let Pairs : Finset (Fin m_e × Fin m_e) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let i₀ : Fin m_e := emb ⟨e₁, he₁⟩
  let j₀ : Fin m_e := emb ⟨e₂, he₂⟩
  have hi₀_eq : edge i₀ = e₁ := congrArg Subtype.val (emb.symm_apply_apply ⟨e₁, he₁⟩)
  have hj₀_eq : edge j₀ = e₂ := congrArg Subtype.val (emb.symm_apply_apply ⟨e₂, he₂⟩)
  have hp₀_mem : (i₀, j₀) ∈ Pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ he₁₂ (hi₀_eq ▸ hj₀_eq ▸ congrArg edge h)⟩
  obtain ⟨p_wit, hp_wit_mem, hp_wit_max⟩ :=
    Pairs.exists_max_image
      (fun p : Fin m_e × Fin m_e ↦ (H.spanningSub {edge p.1, edge p.2}).componentCount)
      ⟨_, hp₀_mem⟩
  generalize hp_wit_eq : (H.spanningSub {edge p_wit.1, edge p_wit.2}).componentCount = M
  have hle_M : ∀ p ∈ Pairs, (H.spanningSub {edge p.1, edge p.2}).componentCount ≤ M :=
    fun p hp ↦ by rw [← hp_wit_eq]; exact hp_wit_max p hp
  have hM_gt : d₀ < M := by
    have h0 := hle_M (i₀, j₀) hp₀_mem
    rw [hi₀_eq, hj₀_eq] at h0
    exact lt_of_lt_of_le hgt₀ h0
  have hM_lt : M < V(H).ncard - (r - 1) := by
    rw [← hp_wit_eq]
    have hpne : edge p_wit.1 ≠ edge p_wit.2 :=
      fun hEq ↦ (Finset.mem_filter.mp hp_wit_mem).2 (hedge_inj hEq)
    have hnot : ¬ edge p_wit.2 ⊆ edge p_wit.1 := fun hsub ↦ hpne.symm <|
      Set.eq_of_subset_of_ncard_le hsub
        (by rw [hu.ncard_eq (hedge p_wit.1), hu.ncard_eq (hedge p_wit.2)])
        (hu.finite_of_mem (hedge p_wit.1))
    have hlt := componentCount_spanningSub_pair_lt_singleton hV (hedge p_wit.1) (hedge p_wit.2)
      (hcard2 _ (hedge p_wit.2)) hnot
    have h1 := H.componentCount_spanningSub_singleton_add_ncard hV (hedge p_wit.1)
      ((hu.hasNonemptyEdges (by omega)) _ (hedge p_wit.1))
    rw [Hypergraph.order_def, hu.ncard_eq (hedge p_wit.1)] at h1
    omega
  have hcoeff_zero : (chromaticPoly.evalPoly H).coeff M = 0 := hvan M hM_gt hM_lt
  let MaxPairs : Finset (Fin m_e × Fin m_e) :=
    Pairs.filter fun p ↦ (H.spanningSub {edge p.1, edge p.2}).componentCount = M
  have hMax_ne : MaxPairs.Nonempty := ⟨p_wit, Finset.mem_filter.mpr ⟨hp_wit_mem, hp_wit_eq⟩⟩
  obtain ⟨p_star, hp_star_mem, hp_star_max⟩ :=
    MaxPairs.exists_max_image (fun p : Fin m_e × Fin m_e ↦ max p.1 p.2) hMax_ne
  obtain ⟨hp_star_pairs, hp_star_comp⟩ := Finset.mem_filter.mp hp_star_mem
  have hab_val_ne : edge p_star.1 ≠ edge p_star.2 :=
    fun hEq ↦ (Finset.mem_filter.mp hp_star_pairs).2 (hedge_inj hEq)
  let S₀ : Set (Set V) := {edge p_star.1, edge p_star.2}
  have hS₀_nbc : S₀ ∈ H.nbcAll lt := by
    refine Hypergraph.mem_nbcAll_iff.mpr
      ⟨by rintro f (rfl | rfl); exacts [hedge p_star.1, hedge p_star.2], fun B hB hBS₀ ↦ ?_⟩
    have hB2 := hB.two_le_ncard hV hcard2
    have hS₀_card : S₀.ncard = 2 := Set.ncard_pair hab_val_ne
    have hS₀_fin : S₀.Finite := (Set.finite_singleton (edge p_star.2)).insert (edge p_star.1)
    have hB_eq : B = S₀ := Set.eq_of_subset_of_ncard_le hBS₀ (by omega) hS₀_fin
    rw [Hypergraph.isBrokenCycle_def] at hB
    obtain ⟨F, hF, c, hcF, hc_max, hBF⟩ := hB
    let cIdx : Fin m_e := emb ⟨c, hF.subset_edgeSet hcF⟩
    have hc_edge : edge cIdx = c :=
      congrArg Subtype.val (emb.symm_apply_apply ⟨c, hF.subset_edgeSet hcF⟩)
    have hS₀_eq_Fc : S₀ = F \ {c} := hB_eq.symm.trans hBF
    have haF : edge p_star.1 ∈ F \ {c} := by rw [← hS₀_eq_Fc]; exact Set.mem_insert _ _
    have hbF : edge p_star.2 ∈ F \ {c} := by
      rw [← hS₀_eq_Fc]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    have ha_lt_c : p_star.1 < cIdx := by
      have h := hc_max (edge p_star.1) haF.1 (Set.notMem_singleton_iff.mp haF.2)
      change emb _ < cIdx at h
      rwa [show (⟨edge p_star.1, _⟩ : E(H)) = emb.symm p_star.1 from Subtype.ext rfl,
        emb.apply_symm_apply] at h
    have hb_lt_c : p_star.2 < cIdx := by
      have h := hc_max (edge p_star.2) hbF.1 (Set.notMem_singleton_iff.mp hbF.2)
      change emb _ < cIdx at h
      rwa [show (⟨edge p_star.2, _⟩ : E(H)) = emb.symm p_star.2 from Subtype.ext rfl,
        emb.apply_symm_apply] at h
    have hF_eq : F = {edge p_star.2, edge p_star.1, c} := by
      have huF : (F \ {c}) ∪ {c} = F := Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hcF)
      rw [← huF, ← hS₀_eq_Fc]; ext f; simp [S₀, or_comm, or_assoc]
    have hF_comp : (H.spanningSub F).componentCount = M := by
      have hpres := (Hypergraph.isComponentPreserving_iff.mp hF.isComponentPreserving).2.2 c hcF
      rw [← hS₀_eq_Fc] at hpres
      exact hpres.symm.trans hp_star_comp
    have hcb : edge p_star.2 ≠ c := fun h ↦
      ne_of_lt hb_lt_c (by rw [← hc_edge] at h; exact hedge_inj h)
    have hFsdiff_b : F \ {edge p_star.2} = {edge p_star.1, edge cIdx} := by
      rw [hc_edge, hF_eq]; exact triple_sdiff_singleton hab_val_ne.symm hcb
    have hpres_b :=
      (Hypergraph.isComponentPreserving_iff.mp hF.isComponentPreserving).2.2 (edge p_star.2) hbF.1
    rw [hFsdiff_b, hF_comp] at hpres_b
    have hq_max : (p_star.1, cIdx) ∈ MaxPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt ha_lt_c⟩, hpres_b⟩
    exact not_lt_of_ge (hp_star_max _ hq_max)
      ((max_lt ha_lt_c hb_lt_c).trans_eq (max_eq_right (le_of_lt ha_lt_c)).symm)
  have hpair_M : ∀ x ∈ E(H), ∀ y ∈ E(H), x ≠ y →
      (H.spanningSub {x, y}).componentCount ≤ M := fun x hx y hy hxy ↦ by
    let ix := emb ⟨x, hx⟩
    let iy := emb ⟨y, hy⟩
    have hix : edge ix = x := congrArg Subtype.val (emb.symm_apply_apply ⟨x, hx⟩)
    have hiy : edge iy = y := congrArg Subtype.val (emb.symm_apply_apply ⟨y, hy⟩)
    have hmem : (ix, iy) ∈ Pairs := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun h ↦ hxy (hix ▸ hiy ▸ congrArg edge h)⟩
    simpa only [hix, hiy] using hle_M (ix, iy) hmem
  rw [coeff_chromaticPoly_eq_card_nbcAll_filter (lt := lt) hV hu hr hM_lt hpair_M] at hcoeff_zero
  have hpos : 0 < #((H.finite_nbcAll hV lt).toFinset.filter
      fun S ↦ (H.spanningSub S).componentCount = M) :=
    Finset.card_pos.mpr
      ⟨S₀, Finset.mem_filter.mpr ⟨(H.finite_nbcAll hV lt).mem_toFinset.mpr hS₀_nbc, hp_star_comp⟩⟩
  exact (Nat.cast_pos.mpr hpos).ne' hcoeff_zero

/-- Exact spanning-subgraph component count `d₀` for every pair of distinct hyperedges in a finite
`r`-uniform hypergraph of size `k` when pairwise component counts are bounded above by `d₀` and
`[X^{d₀}] χ(H; X) = k.choose 2`. -/
theorem pair_componentCount_eq_of_coeff_choose_two {V : Type u} {H : Hypergraph V}
    {r k d₀ : ℕ} (hV : V(H).Finite) (hu : H.IsUniform r) (hr : 2 ≤ r)
    (hsz : H.size = k) (hd₀ : d₀ < V(H).ncard - (r - 1))
    (hle : ∀ e₁ ∈ E(H), ∀ e₂ ∈ E(H), e₁ ≠ e₂ →
      (H.spanningSub {e₁, e₂}).componentCount ≤ d₀)
    (hcoeff : (chromaticPoly.evalPoly H).coeff d₀ = (k.choose 2 : ℤ)) :
    ∀ e₁ ∈ E(H), ∀ e₂ ∈ E(H), e₁ ≠ e₂ →
      (H.spanningSub {e₁, e₂}).componentCount = d₀ := by
  have hEfin : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have : Finite E(H) := hEfin.to_subtype
  obtain ⟨_, ⟨emb⟩⟩ := Finite.exists_equiv_fin E(H)
  let lt : E(H) → E(H) → Prop := fun a b ↦ emb a < emb b
  have _ : IsStrictTotalOrder E(H) lt := strictTotalOrder_of_injective emb.injective
  set N₀ := (H.finite_nbcAll hV lt).toFinset
  rw [coeff_chromaticPoly_eq_card_nbcAll_filter (lt := lt) hV hu hr hd₀ hle] at hcoeff
  set GoodPairs := N₀.filter fun S ↦ (H.spanningSub S).componentCount = d₀
  have hGood_card : #GoodPairs = k.choose 2 := Int.ofNat.inj hcoeff
  classical
  set AllPairs := hEfin.toFinset.powersetCard 2
  have hAll_card : #AllPairs = k.choose 2 := by
    rw [Finset.card_powersetCard, ← Set.ncard_eq_toFinset_card E(H) hEfin, ← Hypergraph.size_def,
      hsz]
  let fromFin : Finset (Set V) → Set (Set V) := fun T ↦ (T : Set (Set V))
  have hsub : GoodPairs ⊆ AllPairs.image fromFin := by
    intro S hS
    have hS_nbc : S ∈ H.nbcAll lt :=
      (H.finite_nbcAll hV lt).mem_toFinset.mp (Finset.mem_filter.mp hS).1
    have hSd : (H.spanningSub S).componentCount = d₀ := (Finset.mem_filter.mp hS).2
    have hSE : S ⊆ E(H) := (Hypergraph.mem_nbcAll_iff.mp hS_nbc).1
    have hSfin : S.Finite := hEfin.subset hSE
    have hS2 : S.ncard = 2 := ncard_eq_two_of_mem_nbcAll_uniform hV hu hr hd₀ hS_nbc hSd hle
    refine Finset.mem_image.mpr ⟨hSfin.toFinset, Finset.mem_powersetCard.mpr ⟨fun e he ↦
      hEfin.mem_toFinset.mpr (hSE (hSfin.mem_toFinset.mp he)), ?_⟩, Set.Finite.coe_toFinset hSfin⟩
    rw [← Set.ncard_eq_toFinset_card S hSfin, hS2]
  have hGood_eq : GoodPairs = AllPairs.image fromFin :=
    Finset.eq_of_subset_of_card_le hsub <|
      Finset.card_image_le.trans (le_of_eq (hAll_card.trans hGood_card.symm))
  intro e₁ he₁ e₂ he₂ hne
  have hpair_mem : ({e₁, e₂} : Set (Set V)) ∈ AllPairs.image fromFin := by
    refine Finset.mem_image.mpr ⟨{e₁, e₂}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩,
      by simp [fromFin]⟩
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf2
    · exact hEfin.mem_toFinset.mpr he₁
    · exact (Finset.mem_singleton.mp hf2) ▸ hEfin.mem_toFinset.mpr he₂
  rw [← hGood_eq] at hpair_mem
  exact (Finset.mem_filter.mp hpair_mem).2

end SpernerChromaticRecovery

end Papers.arxiv_1712_07357

