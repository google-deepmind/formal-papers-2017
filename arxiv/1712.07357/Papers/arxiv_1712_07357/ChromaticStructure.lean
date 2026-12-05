module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Makowsky, R. X. Zhang, "On P-unique
   hypergraphs", arXiv:1712.07357, https://arxiv.org/abs/1712.07357. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1712_07357.Polynomials

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Sperner Hypergraphs, Chromatic Structural Recovery, and the Cycle-Excess Invariant

This module formalizes Sperner (clutter) hypergraphs and Sperner $P$-uniqueness together with
reusable chromatic-polynomial structural recovery theorems and the monotone cycle-excess invariant
$\beta_1$ (`cycleExcess`) for finite $r$-uniform hypergraphs, supporting Proposition 2 of
J. A. Makowsky and R. X. Zhang, *On $P$-unique hypergraphs* (`arXiv:1712.07357v1`, Section 1.2)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1712_07357.IsSperner`, `IsSpernerPUnique`: Sperner hypergraphs (`∀ e ∈ E(H), 2 ≤
  e.ncard` and `IsAntichain (· ⊆ ·) E(H)`) and uniqueness among finite Sperner hypergraphs.
- `Papers.arxiv_1712_07357.chromaticPoly_eq_sum_powerset`, `chromaticPoly_eq_sum_nbcAll`,
  `componentCount_spanningSub_antitone`, `componentCount_le_componentCount_spanningSub`,
  `isConnected_of_coeff_one_ne_zero`, `degree_pos_of_isConnected`,
  `sUnion_edgeSet_eq_vertexSet_of_isConnected`, `natDegree_chromaticPoly_of_isUniform`,
  `coeff_chromaticPoly_order_sub_pred_eq_neg_size`, `isLinear_of_coeff_chromaticPoly_eq_zero`:
  powerset and broken-cycle expansions of $\chi(H; X)$ and recovery of order, size, connectedness,
  minimum degree $\ge 1$, and linearity from chromatic coefficients.
- `Papers.arxiv_1712_07357.cycleExcess`, `componentCount_add_mul_eq_order_add_cycleExcess`,
  `cycleExcess_union_singleton_add_ncard`, `cycleExcess_singleton`,
  `cycleExcess_le_and_union_singleton_le`, `cycleExcess_mono`, `cycleExcess_pair_of_isLinear`,
  `cycleExcess_sdiff_singleton_eq_of_ncard_inter_sUnion_le_one`,
  `cycleExcess_sdiff_singleton_eq_of_degree_ge_two_ncard_le_one`,
  `two_le_ncard_degree_ge_two_of_cycleExcess_sdiff_lt`: the monotone cycle-excess invariant
  $\beta_1(S) = c(H_S) + |S|(r - 1) - |V(H)|$ and pendant-hyperedge trimming laws.

## Source correspondence

- `Zhang-paper.tex` (`arXiv:1712.07357v1`):
  - Section 1.2, Proposition 2 (lines 208–223): shared chromatic structural recovery and Sperner
    uniqueness infrastructure.
-/

@[expose] public section

open scoped Finset Hypergraph Polynomial
open Polynomial

namespace Papers.arxiv_1712_07357

universe u

/-! ### 1. Sperner Hypergraphs and Sperner $P$-Uniqueness -/

section Sperner

/-- A hypergraph `H` is **Sperner** (a clutter with no loops or empty edges) if every hyperedge has
cardinality at least `2` and `E(H)` is an antichain under inclusion `⊆`. -/
def IsSperner {V : Type*} (H : Hypergraph V) : Prop :=
  (∀ e ∈ E(H), 2 ≤ e.ncard) ∧ IsAntichain (· ⊆ ·) E(H)

/-- Definitional unfolding of `IsSperner`. -/
lemma isSperner_def {V : Type*} (H : Hypergraph V) :
    IsSperner H ↔ (∀ e ∈ E(H), 2 ≤ e.ncard) ∧ IsAntichain (· ⊆ ·) E(H) := Iff.rfl

/-- Every `r`-uniform hypergraph with `2 ≤ r` is Sperner. -/
theorem isSperner_of_isUniform {V : Type*} {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r)
    (hu : H.IsUniform r) : IsSperner H := by
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne hsub ↦ hne ?_⟩
  · rw [hu.ncard_eq he]; exact hr
  · exact Set.eq_of_subset_of_ncard_le hsub
      (by rw [hu.ncard_eq he₁, hu.ncard_eq he₂]) (hu.finite_of_mem he₂)

/-- Isomorphisms preserve the Sperner property. -/
theorem isSperner_of_iso {V₁ V₂ : Type*} {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    (φ : H₁.Iso H₂) (h₁ : IsSperner H₁) : IsSperner H₂ := by
  refine ⟨fun e' he' ↦ ?_, fun e₁' he₁' e₂' he₂' hne' hsub' ↦ hne' ?_⟩
  · rw [← φ.map_edgeSet] at he'
    obtain ⟨e, he, rfl⟩ := he'
    rw [Hypergraph.ncard_mapSet φ.toEquiv (H₁.subset_vertexSet_of_mem_edgeSet he)]
    exact h₁.1 e he
  · rw [← φ.map_edgeSet] at he₁' he₂'
    obtain ⟨e₁, he₁, rfl⟩ := he₁'
    obtain ⟨e₂, he₂, rfl⟩ := he₂'
    have hsub : e₁ ⊆ e₂ := by
      intro x hx
      have hx' : (φ.toEquiv ⟨x, H₁.mem_vertexSet_of_mem_edgeSet he₁ hx⟩ : V₂) ∈
          Hypergraph.mapSet φ.toEquiv e₂ :=
        hsub' ((Hypergraph.val_mem_mapSet_iff φ.toEquiv
          ⟨x, H₁.mem_vertexSet_of_mem_edgeSet he₁ hx⟩).mpr hx)
      exact (Hypergraph.val_mem_mapSet_iff φ.toEquiv
        ⟨x, H₁.mem_vertexSet_of_mem_edgeSet he₁ hx⟩).mp hx'
    by_cases heq : e₁ = e₂
    · exact congrArg _ heq
    · exact (h₁.2 he₁ he₂ heq hsub).elim

/-- A hypergraph `H` is **Sperner $P$-unique** if `V(H)` is finite, `H` is Sperner, and every
finite-vertex Sperner hypergraph `H₁` with $P(H_1; X) = P(H; X)$ is isomorphic to `H`. -/
def IsSpernerPUnique (P : HypergraphPolynomial.{u}) {V : Type u} (H : Hypergraph V) : Prop :=
  V(H).Finite ∧ IsSperner H ∧ ∀ {W : Type u} (H₁ : Hypergraph W),
    V(H₁).Finite → IsSperner H₁ → P.evalPoly H₁ = P.evalPoly H → Nonempty (H₁.Iso H)

/-- Definitional unfolding of `IsSpernerPUnique`. -/
lemma isSpernerPUnique_def (P : HypergraphPolynomial.{u}) {V : Type u} (H : Hypergraph V) :
    IsSpernerPUnique P H ↔ V(H).Finite ∧ IsSperner H ∧ ∀ {W : Type u} (H₁ : Hypergraph W),
      V(H₁).Finite → IsSperner H₁ → P.evalPoly H₁ = P.evalPoly H → Nonempty (H₁.Iso H) :=
  Iff.rfl

/-- Every Sperner $P$-unique hypergraph that is $r$-uniform (`2 ≤ r`) is $r$-$P$-unique. -/
theorem IsSpernerPUnique.isUniformPUnique {P : HypergraphPolynomial.{u}} {V : Type u}
    {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r) (h : IsSpernerPUnique P H) (hu : H.IsUniform r) :
    IsUniformPUnique r P H :=
  ⟨h.1, hu, fun H₁ hV₁ hu₁ heq ↦ h.2.2 H₁ hV₁ (isSperner_of_isUniform hr hu₁) heq⟩

/-- Every $P$-unique Sperner hypergraph is Sperner $P$-unique. -/
theorem IsPUnique.isSpernerPUnique {P : HypergraphPolynomial.{u}} {V : Type u}
    {H : Hypergraph V} (h : IsPUnique P H) (hs : IsSperner H) : IsSpernerPUnique P H :=
  ⟨h.1, hs, fun H₁ hV₁ _ heq ↦ h.2 H₁ hV₁ heq⟩

/-- Sperner $P$-uniqueness transfers across hypergraph isomorphisms. -/
theorem IsSpernerPUnique.of_iso {P : HypergraphPolynomial.{u}} {V₁ V₂ : Type u}
    {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} (φ : H₁.Iso H₂) (h₁ : IsSpernerPUnique P H₁) :
    IsSpernerPUnique P H₂ := by
  refine ⟨(finite_vertexSet_of_iso φ).mp h₁.1, isSperner_of_iso φ h₁.2.1,
    fun H' hV' hs' heq ↦ ?_⟩
  rw [← P.evalPoly_eq_of_iso h₁.1 φ] at heq
  exact let ⟨ψ⟩ := h₁.2.2 H' hV' hs' heq; ⟨ψ.trans φ⟩

end Sperner

/-! ### 2. Reusable Chromatic Structural Lemmas and the Cycle-Excess Invariant -/

section ChromaticStructure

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

/-- Powerset expansion of the chromatic polynomial $\chi(H; X)$ on any finite-vertex hypergraph `H`:
$\chi(H; X) = \sum_{S \subseteq E(H)} (-1)^{|S|} X^{c(H_S)}$. -/
theorem chromaticPoly_eq_sum_powerset {V : Type u} {H : Hypergraph V} (hV : V(H).Finite) :
    chromaticPoly.evalPoly H =
      ∑ S ∈ (H.finite_edgeSet_of_finite_vertexSet hV).powerset.toFinset,
        (-1 : ℤ[X]) ^ S.ncard * X ^ (H.spanningSub S).componentCount := by
  symm; refine eq_chromaticPoly_of_forall_eval_natCast hV fun k ↦ ?_
  rw [eval_finsetSum, H.chromaticCount_eq_sum_powerset hV k]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Broken-cycle (`nbcAll`) expansion of $\chi(H; X)$ relative to any strict total order `lt` on
`E(H)`. -/
theorem chromaticPoly_eq_sum_nbcAll {V : Type u} {H : Hypergraph V} (hV : V(H).Finite)
    (lt : E(H) → E(H) → Prop) [IsStrictTotalOrder E(H) lt] :
    chromaticPoly.evalPoly H =
      ∑ S ∈ (H.finite_nbcAll hV lt).toFinset,
        (-1 : ℤ[X]) ^ S.ncard * X ^ (H.spanningSub S).componentCount := by
  symm; refine eq_chromaticPoly_of_forall_eval_natCast hV fun k ↦ ?_
  rw [eval_finsetSum, H.chromaticCount_eq_sum_nbcAll hV lt k]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma componentCount_spanningSub_union_empty_local {V : Type u} (H : Hypergraph V)
    (T : Set (Set V)) :
    (H.spanningSub (T ∪ {∅})).componentCount = (H.spanningSub T).componentCount := by
  have hadj : (H.spanningSub (T ∪ {∅})).Adj = (H.spanningSub T).Adj := by
    ext x y
    simp only [Hypergraph.Adj, Hypergraph.mem_spanningSub_edgeSet_iff, Set.mem_union,
      Set.mem_singleton_iff]
    refine ⟨?_, fun ⟨f, hf, hx, hy⟩ ↦ ⟨f, ⟨Or.inl hf.1, hf.2⟩, hx, hy⟩⟩
    rintro ⟨f, ⟨hfT | rfl, hfE⟩, hx, hy⟩
    · exact ⟨f, ⟨hfT, hfE⟩, hx, hy⟩
    · exact (Set.notMem_empty x hx).elim
  have hcomp : (H.spanningSub (T ∪ {∅})).components = (H.spanningSub T).components := by
    ext C; simp only [Hypergraph.mem_components_iff, Hypergraph.spanningSub_vertexSet]
    refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
    have hc : (H.spanningSub (T ∪ {∅})).componentOf u = (H.spanningSub T).componentOf u := by
      ext v
      simp only [Hypergraph.mem_componentOf_iff, Hypergraph.vertReachable_def,
        Hypergraph.spanningSub_vertexSet]
      rw [hadj]
    rw [hc]
  rw [Hypergraph.componentCount_def, Hypergraph.componentCount_def, hcomp]

/-- Adding hyperedges never increases `(H.spanningSub S).componentCount` on a finite-vertex
hypergraph `H`. -/
theorem componentCount_spanningSub_antitone {V : Type u} {H : Hypergraph V} (hV : V(H).Finite)
    {S₁ S₂ : Set (Set V)} (h12 : S₁ ⊆ S₂) :
    (H.spanningSub S₂).componentCount ≤ (H.spanningSub S₁).componentCount := by
  let f : Set V → Set V := fun C ↦ {v ∈ V(H) | ∃ u ∈ C, (H.spanningSub S₂).VertReachable u v}
  have hf_comp : ∀ u ∈ V(H), f ((H.spanningSub S₁).componentOf u) =
      (H.spanningSub S₂).componentOf u := fun u hu ↦ by
    ext v; simp only [f, Set.mem_sep_iff, Hypergraph.mem_componentOf_iff]
    refine ⟨fun ⟨_, w, huw, hwv⟩ ↦
      (huw.mono_edgeSet (H₁ := H.spanningSub S₁) (H₂ := H.spanningSub S₂) rfl
        (Set.inter_subset_inter_left E(H) h12)).trans hwv,
      fun huv ↦ ⟨huv.mem_right, u, Hypergraph.VertReachable.refl hu, huv⟩⟩
  have himg : (H.spanningSub S₂).components = f '' (H.spanningSub S₁).components := by
    ext C; simp only [Hypergraph.mem_components_iff, Hypergraph.spanningSub_vertexSet,
      Set.mem_image]
    refine ⟨fun ⟨u, hu, hC⟩ ↦ ⟨_, ⟨u, hu, rfl⟩, (hf_comp u hu).trans hC⟩, ?_⟩
    rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, (hf_comp u hu).symm⟩
  rw [Hypergraph.componentCount_def, Hypergraph.componentCount_def, himg]
  exact Set.ncard_image_le ((H.spanningSub S₁).finite_components hV)

/-- Every spanning subhypergraph `H.spanningSub S` of a finite-vertex hypergraph `H` has at least
`H.componentCount` connected components. -/
theorem componentCount_le_componentCount_spanningSub {V : Type u} {H : Hypergraph V}
    (hV : V(H).Finite) (S : Set (Set V)) :
    H.componentCount ≤ (H.spanningSub S).componentCount := by
  have h1 : H.spanningSub (S ∩ E(H)) = H.spanningSub S := by ext <;> simp
  rw [← h1]
  conv_lhs => rw [← H.spanningSub_edgeSet_self]
  exact componentCount_spanningSub_antitone hV Set.inter_subset_right

/-- If `V(H)` is finite with `1 ≤ V(H).ncard` and `[X^1] χ(H; X) ≠ 0`, then `H` is connected. -/
theorem isConnected_of_coeff_one_ne_zero {V : Type u} {H : Hypergraph V} (hV : V(H).Finite)
    (h1 : 1 ≤ V(H).ncard) (hc : (chromaticPoly.evalPoly H).coeff 1 ≠ 0) :
    H.IsConnected := by
  obtain ⟨u, hu⟩ := (Set.ncard_pos hV).mp h1
  have hpos : 1 ≤ H.componentCount := by
    rw [Hypergraph.componentCount_def]
    exact (Set.ncard_pos (H.finite_components hV)).mpr ⟨H.componentOf u,
      H.componentOf_mem_components hu⟩
  rw [Hypergraph.isConnected_iff_componentCount_eq_one]
  by_contra hne1
  apply hc
  rw [chromaticPoly_eq_sum_powerset hV, finsetSum_coeff]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  have hcomp : 2 ≤ (H.spanningSub S).componentCount :=
    (by omega : 2 ≤ H.componentCount).trans (componentCount_le_componentCount_spanningSub hV S)
  rw [coeff_neg_one_pow_mul_X_pow, ite_eq_right (by omega)]

/-- In a connected finite-vertex hypergraph `H` with `2 ≤ V(H).ncard`, every vertex `v ∈ V(H)` has
degree at least `1`. -/
theorem degree_pos_of_isConnected {V : Type u} {H : Hypergraph V} (hV : V(H).Finite)
    (hconn : H.IsConnected) (h2 : 2 ≤ V(H).ncard) {v : V} (hv : v ∈ V(H)) :
    1 ≤ H.degree v := by
  obtain ⟨u, hu, huv⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < V(H).ncard) v
  obtain ⟨-, -, hrel⟩ := hconn.2 hu hv
  cases hrel with
  | refl => exact (huv rfl).elim
  | tail _ hadj =>
    obtain ⟨e, he, _, hve⟩ := hadj
    exact Hypergraph.degree_def H v ▸ (Set.ncard_pos (H.finite_incEdges hV v)).mpr ⟨e, he, hve⟩

/-- In a connected finite-vertex hypergraph `H` with `2 ≤ V(H).ncard`, `⋃₀ E(H) = V(H)` (there are
no isolated vertices). -/
theorem sUnion_edgeSet_eq_vertexSet_of_isConnected {V : Type u} {H : Hypergraph V}
    (hV : V(H).Finite) (hconn : H.IsConnected) (h2 : 2 ≤ V(H).ncard) :
    ⋃₀ E(H) = V(H) := by
  refine Set.Subset.antisymm Hypergraph.sUnion_edgeSet_subset_vertexSet fun v hv ↦ ?_
  have hpos := degree_pos_of_isConnected hV hconn h2 hv
  rw [Hypergraph.degree_def] at hpos
  obtain ⟨e, he, hve⟩ := (Set.ncard_pos (H.finite_incEdges hV v)).mp hpos
  exact Set.mem_sUnion_of_mem hve he

/-- Order recovery for finite $r$-uniform hypergraphs (`2 ≤ r`): the degree of $\chi(H; X)$ equals
`V(H).ncard`. -/
theorem natDegree_chromaticPoly_of_isUniform {V : Type u} {H : Hypergraph V} {r : ℕ}
    (hV : V(H).Finite) (hu : H.IsUniform r) (hr : 2 ≤ r) :
    (chromaticPoly.evalPoly H).natDegree = V(H).ncard :=
  natDegree_chromaticPoly hV fun _ he ↦ hu.ncard_eq he ▸ hr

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

/-- Size recovery for finite $r$-uniform hypergraphs (`2 ≤ r ≤ V(H).ncard`): the coefficient of
$X^{|V(H)| - (r - 1)}$ in $\chi(H; X)$ equals $-|E(H)|$. -/
theorem coeff_chromaticPoly_order_sub_pred_eq_neg_size {V : Type u} {H : Hypergraph V} {r : ℕ}
    (hV : V(H).Finite) (hu : H.IsUniform r) (hr : 2 ≤ r) (hn : r ≤ V(H).ncard) :
    (chromaticPoly.evalPoly H).coeff (V(H).ncard - (r - 1)) = -(H.size : ℤ) := by
  classical
  set n := V(H).ncard
  set hEfin := H.finite_edgeSet_of_finite_vertexSet hV
  set P₀ := hEfin.powerset.toFinset
  rw [chromaticPoly_eq_sum_powerset hV, finsetSum_coeff]
  have hterm : ∀ S ∈ P₀,
      ((-1 : ℤ[X]) ^ S.ncard * X ^ (H.spanningSub S).componentCount).coeff (n - (r - 1)) =
        if S.ncard = 1 then -1 else 0 := by
    intro S hS
    have hSE : S ⊆ E(H) := hEfin.powerset.mem_toFinset.mp hS
    have hSfin : S.Finite := hEfin.subset hSE
    rw [coeff_neg_one_pow_mul_X_pow]
    rcases eq_or_ne S.ncard 1 with h1 | hne1
    · obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp h1
      have he : e ∈ E(H) := hSE (Set.mem_singleton e)
      have hadd := H.componentCount_spanningSub_singleton_add_ncard hV he
        ((hu.hasNonemptyEdges (by omega)) e he)
      rw [Hypergraph.order_def, hu.ncard_eq he] at hadd
      rw [Set.ncard_singleton, ite_eq_left (by omega), ite_eq_left rfl]; norm_num
    · rw [ite_eq_right hne1]
      rcases Nat.eq_zero_or_pos S.ncard with h0 | hpos
      · rw [(Set.ncard_eq_zero hSfin).mp h0, H.componentCount_spanningSub_empty,
          Hypergraph.order_def, ite_eq_right (by omega)]
      · obtain ⟨e₁, he₁S⟩ := (Set.ncard_pos hSfin).mp hpos
        obtain ⟨e₂, he₂S, he₂ne⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < S.ncard) e₁
        have he₁ : e₁ ∈ E(H) := hSE he₁S
        have he₂ : e₂ ∈ E(H) := hSE he₂S
        have hnot_sub : ¬ e₂ ⊆ e₁ := fun hsub ↦ he₂ne <|
          Set.eq_of_subset_of_ncard_le hsub (by rw [hu.ncard_eq he₁, hu.ncard_eq he₂])
            (hu.finite_of_mem he₁)
        have hlt : (H.spanningSub S).componentCount < n - (r - 1) := by
          have h1 := H.componentCount_spanningSub_singleton_add_ncard hV he₁
            ((hu.hasNonemptyEdges (by omega)) e₁ he₁)
          rw [Hypergraph.order_def, hu.ncard_eq he₁] at h1
          have h2 := componentCount_spanningSub_pair_lt_singleton hV he₁ he₂
            (hu.ncard_eq he₂ ▸ hr) hnot_sub
          have h3 := componentCount_spanningSub_antitone hV
            (by rintro f (rfl | rfl) <;> assumption : ({e₁, e₂} : Set (Set V)) ⊆ S)
          omega
        rw [ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hbij : #(P₀.filter fun S : Set (Set V) ↦ S.ncard = 1) = #hEfin.toFinset := by
    refine Finset.card_bij (fun S hS ↦ (Set.ncard_eq_one.mp (Finset.mem_filter.mp hS).2).choose)
      ?_ ?_ ?_
    · intro S hS
      obtain ⟨hSP, hS1⟩ := Finset.mem_filter.mp hS
      have hSE : S ⊆ E(H) := hEfin.powerset.mem_toFinset.mp hSP
      have hch := (Set.ncard_eq_one.mp hS1).choose_spec
      have hmemS : (Set.ncard_eq_one.mp hS1).choose ∈ S :=
        Eq.mpr (congrArg ((Set.ncard_eq_one.mp hS1).choose ∈ ·) hch) (Set.mem_singleton _)
      exact hEfin.mem_toFinset.mpr (hSE hmemS)
    · intro S₁ h₁ S₂ h₂ hEq
      have hc₁ := (Set.ncard_eq_one.mp (Finset.mem_filter.mp h₁).2).choose_spec
      have hc₂ := (Set.ncard_eq_one.mp (Finset.mem_filter.mp h₂).2).choose_spec
      exact hc₁.trans (hEq ▸ hc₂.symm)
    · intro e he
      have heE : e ∈ E(H) := hEfin.mem_toFinset.mp he
      refine ⟨{e}, Finset.mem_filter.mpr
        ⟨hEfin.powerset.mem_toFinset.mpr (Set.singleton_subset_iff.mpr heE),
          Set.ncard_singleton e⟩, ?_⟩
      exact Set.singleton_injective
        (Set.ncard_eq_one.mp (Set.ncard_singleton e)).choose_spec.symm
  rw [Finset.sum_const, hbij, Hypergraph.size_def, Set.ncard_eq_toFinset_card E(H) hEfin]
  simp

private lemma componentOf_spanningSub_singleton_of_mem {V : Type u} {H : Hypergraph V}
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

private lemma componentOf_spanningSub_singleton_of_notMem {V : Type u} {H : Hypergraph V}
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

private lemma componentCount_spanningSub_pair_add_mul {V : Type u} {H : Hypergraph V} {r : ℕ}
    (hV : V(H).Finite) (hu : H.IsUniform r) {e₁ e₂ : Set V} (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H))
    (hne_inter : (e₁ ∩ e₂).Nonempty) :
    (H.spanningSub {e₁, e₂}).componentCount + 2 * r =
      V(H).ncard + (e₁ ∩ e₂).ncard + 1 := by
  obtain ⟨w₀, hw₀₁, hw₀₂⟩ := hne_inter
  rw [Set.singleton_union.symm]
  have h1 := H.componentCount_spanningSub_singleton_add_ncard hV he₁ ⟨w₀, hw₀₁⟩
  rw [Hypergraph.order_def, hu.ncard_eq he₁] at h1
  have h2 := H.componentCount_spanningSub_union_singleton_add_ncard hV {e₁} he₂ ⟨w₀, hw₀₂⟩
  have hKe_eq : {C ∈ (H.spanningSub {e₁}).components | (C ∩ e₂).Nonempty} =
      insert e₁ ((fun u : V ↦ ({u} : Set V)) '' (e₂ \ e₁)) := by
    ext C; simp only [Set.mem_sep_iff, Set.mem_insert_iff, Set.mem_image]
    constructor
    · rintro ⟨hC, x, hxC, hxe₂⟩
      have hCx : (H.spanningSub {e₁}).componentOf x = C :=
        (H.spanningSub {e₁}).componentOf_eq_of_mem_components hC hxC
      by_cases hxe₁ : x ∈ e₁
      · exact Or.inl (hCx.symm.trans (componentOf_spanningSub_singleton_of_mem he₁ hxe₁))
      · exact Or.inr ⟨x, ⟨hxe₂, hxe₁⟩,
          (componentOf_spanningSub_singleton_of_notMem
            (H.mem_vertexSet_of_mem_edgeSet he₂ hxe₂) hxe₁).symm.trans hCx⟩
    · rintro (hCe₁ | ⟨u, ⟨hue₂, hue₁⟩, hCu⟩)
      · rw [hCe₁]
        have hw₀V : w₀ ∈ V(H.spanningSub {e₁}) := H.mem_vertexSet_of_mem_edgeSet he₁ hw₀₁
        exact ⟨Hypergraph.mem_components_iff.mpr
          ⟨w₀, hw₀V, componentOf_spanningSub_singleton_of_mem he₁ hw₀₁⟩, w₀, hw₀₁, hw₀₂⟩
      · rw [← hCu]
        have huV : u ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he₂ hue₂
        exact ⟨Hypergraph.mem_components_iff.mpr
          ⟨u, by simpa using huV, componentOf_spanningSub_singleton_of_notMem huV hue₁⟩,
          u, rfl, hue₂⟩
  have he₁_notMem : e₁ ∉ (fun u : V ↦ ({u} : Set V)) '' (e₂ \ e₁) := by
    rintro ⟨u, ⟨-, hue₁⟩, hEq⟩; exact hue₁ (hEq ▸ Set.mem_singleton u)
  have hsdiff_fin : (e₂ \ e₁).Finite := (hu.finite_of_mem he₂).sdiff
  rw [hKe_eq, Set.ncard_insert_of_notMem he₁_notMem (hsdiff_fin.image _),
    Set.ncard_image_of_injective _ Set.singleton_injective] at h2
  have hpart := Set.ncard_inter_add_ncard_sdiff_eq_ncard e₂ e₁ (hu.finite_of_mem he₂)
  rw [Set.inter_comm, hu.ncard_eq he₂] at hpart
  omega

/-- Linearity recovery for finite $r$-uniform hypergraphs: if $|V(H)| \ge 2(r - 1)$ and every
chromatic coefficient strictly between $|V(H)| - 2(r - 1)$ and $|V(H)| - (r - 1)$ vanishes, then
`H` is linear (`H.IsLinear`). -/
theorem isLinear_of_coeff_chromaticPoly_eq_zero {V : Type u} {H : Hypergraph V} {r : ℕ}
    (hV : V(H).Finite) (hu : H.IsUniform r) (hn : 2 * (r - 1) ≤ V(H).ncard)
    (hvan : ∀ d, V(H).ncard - 2 * (r - 1) < d → d < V(H).ncard - (r - 1) →
      (chromaticPoly.evalPoly H).coeff d = 0) :
    H.IsLinear := by
  classical
  by_contra hnot_lin
  rw [Hypergraph.isLinear_def, Set.Pairwise] at hnot_lin
  push Not at hnot_lin
  obtain ⟨e₁, he₁, e₂, he₂, he₁₂, hnot_sub⟩ := hnot_lin
  have hinter_fin : (e₁ ∩ e₂).Finite := (hu.finite_of_mem he₁).subset Set.inter_subset_left
  have hinter_ge2 : 2 ≤ (e₁ ∩ e₂).ncard := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hnot_sub
    have hxy_sub : ({x, y} : Set V) ⊆ e₁ ∩ e₂ := by rintro z (rfl | rfl) <;> assumption
    exact Set.ncard_pair hxy ▸ Set.ncard_le_ncard hxy_sub hinter_fin
  have hinter_lt_r : (e₁ ∩ e₂).ncard < r := by
    have hle : (e₁ ∩ e₂).ncard ≤ r :=
      hu.ncard_eq he₁ ▸ Set.ncard_le_ncard Set.inter_subset_left (hu.finite_of_mem he₁)
    refine lt_of_le_of_ne hle fun heq ↦ he₁₂ ?_
    have heq₁ : e₁ ∩ e₂ = e₁ := Set.eq_of_subset_of_ncard_le Set.inter_subset_left
      (by rw [hu.ncard_eq he₁, heq]) (hu.finite_of_mem he₁)
    exact Set.eq_of_subset_of_ncard_le (heq₁ ▸ Set.inter_subset_right)
      (by rw [hu.ncard_eq he₁, hu.ncard_eq he₂]) (hu.finite_of_mem he₂)
  have hcard2 : ∀ e ∈ E(H), 2 ≤ e.ncard := fun e he ↦ by rw [hu.ncard_eq he]; omega
  have : Finite E(H) := (H.finite_edgeSet_of_finite_vertexSet hV).to_subtype
  let _ : Fintype E(H) := Fintype.ofFinite E(H)
  obtain ⟨m_e, ⟨emb⟩⟩ := Finite.exists_equiv_fin E(H)
  let lt : E(H) → E(H) → Prop := fun a b ↦ emb a < emb b
  let _ : IsStrictTotalOrder E(H) lt :=
    { toTrichotomous := Std.trichotomous_of_rel_or_eq_or_rel_swap fun {a b} ↦
        (lt_trichotomy (emb a) (emb b)).imp id (Or.imp (fun h ↦ emb.injective h) id)
      irrefl := fun _ ↦ lt_irrefl _
      trans := fun _ _ _ ↦ lt_trans }
  set Pairs : Finset (E(H) × E(H)) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hp₀_mem : ((⟨e₁, he₁⟩, ⟨e₂, he₂⟩) : E(H) × E(H)) ∈ Pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.coe_ne_coe.mp he₁₂⟩
  have hPairs_ne : Pairs.Nonempty := ⟨_, hp₀_mem⟩
  set pairComp : E(H) × E(H) → ℕ := fun p ↦ (H.spanningSub {p.1.1, p.2.1}).componentCount
  set M : ℕ := (Pairs.image pairComp).max' (hPairs_ne.image pairComp)
  have hle_M : ∀ p ∈ Pairs, pairComp p ≤ M := fun p hp ↦
    Finset.le_max' _ _ (Finset.mem_image_of_mem pairComp hp)
  have hM_gt : V(H).ncard - 2 * (r - 1) < M := by
    have hp₀_le := hle_M _ hp₀_mem
    have hadd := componentCount_spanningSub_pair_add_mul hV hu he₁ he₂ hnot_sub.nonempty
    change pairComp (⟨e₁, he₁⟩, ⟨e₂, he₂⟩) + 2 * r = _ at hadd; omega
  obtain ⟨p_witness, hp_wit_mem, hp_wit_eq⟩ :=
    Finset.mem_image.mp (Finset.max'_mem (Pairs.image pairComp) (hPairs_ne.image pairComp))
  change pairComp p_witness = M at hp_wit_eq
  have hM_lt : M < V(H).ncard - (r - 1) := by
    rw [← hp_wit_eq]
    have hpne : p_witness.1.1 ≠ p_witness.2.1 :=
      Subtype.coe_ne_coe.mpr (Finset.mem_filter.mp hp_wit_mem).2
    have hnot : ¬ p_witness.2.1 ⊆ p_witness.1.1 := fun hsub ↦ hpne.symm <|
      Set.eq_of_subset_of_ncard_le hsub
        (by rw [hu.ncard_eq p_witness.1.2, hu.ncard_eq p_witness.2.2])
        (hu.finite_of_mem p_witness.1.2)
    have hlt := componentCount_spanningSub_pair_lt_singleton hV p_witness.1.2 p_witness.2.2
      (hcard2 _ p_witness.2.2) hnot
    have h1 := H.componentCount_spanningSub_singleton_add_ncard hV p_witness.1.2
      ((hu.hasNonemptyEdges (by omega)) _ p_witness.1.2)
    rw [Hypergraph.order_def, hu.ncard_eq p_witness.1.2] at h1
    change pairComp p_witness < _ at hlt; omega
  have hcoeff_zero : (chromaticPoly.evalPoly H).coeff M = 0 := hvan M hM_gt hM_lt
  set MaxPairs : Finset (E(H) × E(H)) := Pairs.filter fun p ↦ pairComp p = M
  have hMax_ne : MaxPairs.Nonempty := ⟨p_witness, Finset.mem_filter.mpr ⟨hp_wit_mem, hp_wit_eq⟩⟩
  set maxIdx : E(H) × E(H) → Fin m_e := fun p ↦ max (emb p.1) (emb p.2)
  obtain ⟨p_star, hp_star_mem, hp_star_max⟩ := MaxPairs.exists_max_image maxIdx hMax_ne
  obtain ⟨hp_star_pairs, hp_star_comp⟩ := Finset.mem_filter.mp hp_star_mem
  have hab_val_ne : p_star.1.1 ≠ p_star.2.1 :=
    Subtype.coe_ne_coe.mpr (Finset.mem_filter.mp hp_star_pairs).2
  set S₀ : Set (Set V) := {p_star.1.1, p_star.2.1}
  have hS₀_nbc : S₀ ∈ H.nbcAll lt := by
    refine Hypergraph.mem_nbcAll_iff.mpr ⟨by rintro f (rfl | rfl); exacts [p_star.1.2, p_star.2.2],
      fun B hB hBS₀ ↦ ?_⟩
    have hB2 := hB.two_le_ncard hV hcard2
    have hS₀_card : S₀.ncard = 2 := Set.ncard_pair hab_val_ne
    have hB_eq : B = S₀ := Set.eq_of_subset_of_ncard_le hBS₀ (by omega) (Set.toFinite S₀)
    obtain ⟨F, hF, c, hcF, hc_max, hBF⟩ := hB
    let cSub : E(H) := ⟨c, hF.subset_edgeSet hcF⟩
    have haF : p_star.1.1 ∈ F \ {c} := hBF ▸ hB_eq ▸ Set.mem_insert _ _
    have hbF : p_star.2.1 ∈ F \ {c} :=
      hBF ▸ hB_eq ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    have ha_lt_c : emb p_star.1 < emb cSub := hc_max _ haF.1 (Set.notMem_singleton_iff.mp haF.2)
    have hb_lt_c : emb p_star.2 < emb cSub := hc_max _ hbF.1 (Set.notMem_singleton_iff.mp hbF.2)
    have hF_eq : F = {p_star.2.1, p_star.1.1, c} := by
      have huF : (F \ {c}) ∪ {c} = F := Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hcF)
      rw [← huF, ← hBF, hB_eq]; ext f; simp [S₀, or_comm, or_left_comm]
    have hF_comp : (H.spanningSub F).componentCount = M := by
      have hpres := hF.isComponentPreserving.2.2 c hcF
      change (H.spanningSub S₀).componentCount = M at hp_star_comp
      rw [← hBF, hB_eq, hp_star_comp] at hpres
      exact hpres.symm
    have hcb : p_star.2.1 ≠ c := fun h ↦ ne_of_lt hb_lt_c (congrArg emb (Subtype.ext h))
    have hFsdiff_b : F \ {p_star.2.1} = {p_star.1.1, c} :=
      hF_eq ▸ triple_sdiff_singleton hab_val_ne.symm hcb
    have hpres_b := hF.isComponentPreserving.2.2 p_star.2.1 hbF.1
    rw [hFsdiff_b, hF_comp] at hpres_b
    have hac_ne : p_star.1 ≠ cSub := fun h ↦ ne_of_lt ha_lt_c (congrArg emb h)
    have hq_max : (p_star.1, cSub) ∈ MaxPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac_ne⟩, hpres_b⟩
    exact not_lt_of_ge (hp_star_max _ hq_max)
      ((max_lt ha_lt_c hb_lt_c).trans_eq (max_eq_right (le_of_lt ha_lt_c)).symm)
  set N₀ := (H.finite_nbcAll hV lt).toFinset
  have hnbc_card_eq_two : ∀ S ∈ N₀, (H.spanningSub S).componentCount = M → S.ncard = 2 := by
    intro S hSN hScomp
    have hS_nbc : S ∈ H.nbcAll lt := (H.finite_nbcAll hV lt).mem_toFinset.mp hSN
    have hSE : S ⊆ E(H) := hS_nbc.1
    have hSfin : S.Finite := (H.finite_edgeSet_of_finite_vertexSet hV).subset hSE
    by_contra hne2
    rcases (by omega : S.ncard = 0 ∨ S.ncard = 1 ∨ 3 ≤ S.ncard) with h0 | h1 | h3
    · rw [(Set.ncard_eq_zero hSfin).mp h0, H.componentCount_spanningSub_empty,
        Hypergraph.order_def] at hScomp; omega
    · obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp h1
      have he : e ∈ E(H) := hSE (Set.mem_singleton e)
      have hadd := H.componentCount_spanningSub_singleton_add_ncard hV he
        ((hu.hasNonemptyEdges (by omega)) e he)
      rw [Hypergraph.order_def, hu.ncard_eq he, hScomp] at hadd; omega
    · obtain ⟨a, haS⟩ := (Set.ncard_pos hSfin).mp (by omega)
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
        refine ⟨hTE, ⟨a, Set.mem_insert a _⟩, fun f hfT ↦ ?_⟩
        obtain ⟨x, y, hxy, hxT, hyT, hdiff⟩ :
            ∃ x y, x ≠ y ∧ x ∈ T ∧ y ∈ T ∧ T \ {f} = {x, y} := by
          rcases hfT with hfa | hfb | hfc
          · refine ⟨b, c, hcb.symm, by simp [T], by simp [T], ?_⟩
            rw [hfa]; exact triple_sdiff_singleton hba.symm hca.symm
          · refine ⟨a, c, hca.symm, by simp [T], by simp [T], ?_⟩
            have hT' : T = {b, a, c} := by
              ext g; simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff]
              exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
                fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
            rw [hfb, hT']; exact triple_sdiff_singleton hba hcb.symm
          · refine ⟨a, b, hba.symm, by simp [T], by simp [T], ?_⟩
            have hfc' : f = c := Set.mem_singleton_iff.mp hfc
            have hT' : T = {c, a, b} := by
              ext g; simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff]
              exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
                fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
            rw [hfc', hT']; exact triple_sdiff_singleton hca hcb
        have h1 : M ≤ (H.spanningSub T).componentCount :=
          hScomp ▸ componentCount_spanningSub_antitone hV hTS
        have h2 := componentCount_spanningSub_antitone hV (Set.sdiff_subset : T \ {f} ⊆ T)
        have h3 : (H.spanningSub (T \ {f})).componentCount ≤ M := hdiff ▸
          hle_M (⟨x, hTE hxT⟩, ⟨y, hTE hyT⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.coe_ne_coe.mp hxy⟩)
        omega
      obtain ⟨F₀, hF₀T, hF₀⟩ := hT_pres.exists_isDeltaCycle_subset hV
      exact H.not_subset_of_mem_nbcAll_of_isDeltaCycle hV hS_nbc hF₀ (hF₀T.trans hTS)
  rw [chromaticPoly_eq_sum_nbcAll hV lt, finsetSum_coeff] at hcoeff_zero
  have hsum_pos : 0 < ∑ S ∈ N₀,
      ((-1 : ℤ[X]) ^ S.ncard * X ^ (H.spanningSub S).componentCount).coeff M := by
    have hterm : ∀ S ∈ N₀,
        ((-1 : ℤ[X]) ^ S.ncard * X ^ (H.spanningSub S).componentCount).coeff M =
          if (H.spanningSub S).componentCount = M then 1 else 0 := by
      intro S hSN
      rw [coeff_neg_one_pow_mul_X_pow]
      by_cases hSM : (H.spanningSub S).componentCount = M
      · rw [ite_eq_left hSM.symm, ite_eq_left hSM, hnbc_card_eq_two S hSN hSM]; norm_num
      · rw [ite_eq_right (Ne.symm hSM), ite_eq_right hSM]
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
    exact_mod_cast Finset.card_pos.mpr
      ⟨S₀, Finset.mem_filter.mpr ⟨(H.finite_nbcAll hV lt).mem_toFinset.mpr hS₀_nbc, hp_star_comp⟩⟩
  exact hsum_pos.ne' hcoeff_zero

/-- Monotone **cycle-excess** ($\beta_1$) invariant of an edge family `S` in an $r$-uniform
hypergraph `H`: $\beta_1(S) = c(H_S) + |S|(r - 1) - |V(H)|$. -/
noncomputable def cycleExcess {V : Type u} (H : Hypergraph V) (r : ℕ) (S : Set (Set V)) : ℕ :=
  (H.spanningSub S).componentCount + S.ncard * (r - 1) - V(H).ncard

/-- Definitional unfolding of `cycleExcess`. -/
lemma cycleExcess_def {V : Type u} (H : Hypergraph V) (r : ℕ) (S : Set (Set V)) :
    cycleExcess H r S =
      (H.spanningSub S).componentCount + S.ncard * (r - 1) - V(H).ncard := rfl

/-- The empty hyperedge subset has `cycleExcess` equal to `0`. -/
@[simp, grind =]
theorem cycleExcess_empty {V : Type u} (H : Hypergraph V) (r : ℕ) :
    cycleExcess H r ∅ = 0 := by
  rw [cycleExcess_def, H.componentCount_spanningSub_empty, Hypergraph.order_def, Set.ncard_empty,
    zero_mul, add_zero, Nat.sub_self]

/-- Clamping-free Euler–component identity for any `S ⊆ E(H)` in a finite $r$-uniform hypergraph
`H`: $c(H_S) + |S|(r - 1) = |V(H)| + \beta_1(S)$. -/
theorem componentCount_add_mul_eq_order_add_cycleExcess {V : Type u} {H : Hypergraph V} {r : ℕ}
    {S : Set (Set V)} (hV : V(H).Finite) (hu : H.IsUniform r) (hS : S ⊆ E(H)) :
    (H.spanningSub S).componentCount + S.ncard * (r - 1) =
      V(H).ncard + cycleExcess H r S := by
  classical
  suffices hle : V(H).ncard ≤ (H.spanningSub S).componentCount + S.ncard * (r - 1) by
    rw [cycleExcess_def]; omega
  have key : ∀ T : Finset (Set V), (T : Set (Set V)) ⊆ E(H) →
      V(H).ncard ≤ (H.spanningSub (T : Set (Set V))).componentCount + #T * (r - 1) := by
    intro T; induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert e X heX ih =>
      intro hinsE
      have heE : e ∈ E(H) := hinsE (Finset.mem_coe.mpr (Finset.mem_insert_self e X))
      have hXE : (X : Set (Set V)) ⊆ E(H) := fun f hf ↦
        hinsE (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hf)))
      have hih := ih hXE
      have hins_coe : ((insert e X : Finset (Set V)) : Set (Set V)) = (X : Set (Set V)) ∪ {e} := by
        rw [Finset.coe_insert, ← Set.union_singleton, Set.union_comm]
      rw [Finset.card_insert_of_notMem heX, hins_coe]
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · have hemp : e = ∅ := (Set.ncard_eq_zero (hu.finite_of_mem heE)).mp (hu.ncard_eq heE)
        rw [hemp, componentCount_spanningSub_union_empty_local]; simpa using hih
      · have hstep := H.componentCount_le_add_componentCount_spanningSub_union_singleton hV
          (X : Set (Set V)) heE ((hu.hasNonemptyEdges hrpos) e heE)
        rw [hu.ncard_eq heE] at hstep
        calc
          V(H).ncard ≤ (H.spanningSub (X : Set (Set V))).componentCount + #X * (r - 1) := hih
          _ ≤ (H.spanningSub ((X : Set (Set V)) ∪ {e})).componentCount +
                (r - 1) + #X * (r - 1) := by omega
          _ = (H.spanningSub ((X : Set (Set V)) ∪ {e})).componentCount +
                (#X + 1) * (r - 1) := by ring
  have hSfin : S.Finite := (H.finite_edgeSet_of_finite_vertexSet hV).subset hS
  have h := key hSfin.toFinset (by rwa [Set.Finite.coe_toFinset])
  rwa [Set.Finite.coe_toFinset, ← Set.ncard_eq_toFinset_card S hSfin] at h

/-- Exact single-hyperedge step identity for `cycleExcess`: adding `e ∈ E(H) \ S` increases
`cycleExcess` by `r` minus the number of components of `H.spanningSub S` intersecting `e`. -/
theorem cycleExcess_union_singleton_add_ncard {V : Type u} {H : Hypergraph V} {r : ℕ}
    {S : Set (Set V)} {e : Set V} (hV : V(H).Finite) (hu : H.IsUniform r) (hr : 1 ≤ r)
    (hS : S ⊆ E(H)) (he : e ∈ E(H)) (heS : e ∉ S) :
    cycleExcess H r (S ∪ {e}) +
        {C ∈ (H.spanningSub S).components | (C ∩ e).Nonempty}.ncard =
      cycleExcess H r S + r := by
  have hSfin : S.Finite := (H.finite_edgeSet_of_finite_vertexSet hV).subset hS
  have h1 := componentCount_add_mul_eq_order_add_cycleExcess hV hu hS
  have h2 := componentCount_add_mul_eq_order_add_cycleExcess hV hu
    (Set.union_subset hS (Set.singleton_subset_iff.mpr he))
  rw [Set.union_singleton, Set.ncard_insert_of_notMem heS hSfin, ← Set.union_singleton,
    Nat.add_mul, one_mul] at h2
  have h3 := H.componentCount_spanningSub_union_singleton_add_ncard hV S he
    ((hu.hasNonemptyEdges hr) e he)
  omega

private lemma components_inter_nonempty_eq_image_local {V : Type u} {H : Hypergraph V}
    (S : Set (Set V)) {e : Set V} (he : e ∈ E(H)) :
    {C ∈ (H.spanningSub S).components | (C ∩ e).Nonempty} =
      (H.spanningSub S).componentOf '' e := by
  ext C; simp only [Set.mem_sep_iff, Set.mem_image]
  refine ⟨fun ⟨hC, x, hxC, hxe⟩ ↦
      ⟨x, hxe, (H.spanningSub S).componentOf_eq_of_mem_components hC hxC⟩, ?_⟩
  rintro ⟨x, hxe, rfl⟩
  have hxV : x ∈ V(H.spanningSub S) := H.mem_vertexSet_of_mem_edgeSet he hxe
  exact ⟨(H.spanningSub S).componentOf_mem_components hxV,
    x, (H.spanningSub S).mem_componentOf_self hxV, hxe⟩

/-- Every single hyperedge `{e}` (`e ∈ E(H)`) of a finite $r$-uniform hypergraph has `cycleExcess`
equal to `0`. -/
theorem cycleExcess_singleton {V : Type u} {H : Hypergraph V} {r : ℕ} {e : Set V}
    (hV : V(H).Finite) (hu : H.IsUniform r) (he : e ∈ E(H)) :
    cycleExcess H r {e} = 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · have hemp : e = ∅ := (Set.ncard_eq_zero (hu.finite_of_mem he)).mp (hu.ncard_eq he)
    rw [hemp, cycleExcess_def, ← Set.empty_union {∅},
      componentCount_spanningSub_union_empty_local, H.componentCount_spanningSub_empty,
      Hypergraph.order_def]; simp
  · have h1 := componentCount_add_mul_eq_order_add_cycleExcess hV hu
      (Set.singleton_subset_iff.mpr he)
    have h2 := H.componentCount_spanningSub_singleton_add_ncard hV he
      ((hu.hasNonemptyEdges hrpos) e he)
    rw [Set.ncard_singleton, one_mul] at h1
    rw [Hypergraph.order_def, hu.ncard_eq he] at h2
    omega

/-- Adding a single hyperedge `e ∈ E(H) \ S` neither decreases `cycleExcess` nor increases it by
more than `r - 1`. -/
theorem cycleExcess_le_and_union_singleton_le {V : Type u} {H : Hypergraph V} {r : ℕ}
    {S : Set (Set V)} {e : Set V} (hV : V(H).Finite) (hu : H.IsUniform r)
    (hS : S ⊆ E(H)) (he : e ∈ E(H)) (heS : e ∉ S) :
    cycleExcess H r S ≤ cycleExcess H r (S ∪ {e}) ∧
      cycleExcess H r (S ∪ {e}) ≤ cycleExcess H r S + (r - 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · have hemp : e = ∅ := (Set.ncard_eq_zero (hu.finite_of_mem he)).mp (hu.ncard_eq he)
    rw [hemp, cycleExcess_def, cycleExcess_def, componentCount_spanningSub_union_empty_local]
    simp
  · have hstep := cycleExcess_union_singleton_add_ncard hV hu hrpos hS he heS
    rw [components_inter_nonempty_eq_image_local S he] at hstep
    have hne : e.Nonempty := (hu.hasNonemptyEdges hrpos) e he
    have hpos : 1 ≤ ((H.spanningSub S).componentOf '' e).ncard :=
      (Set.ncard_pos ((hu.finite_of_mem he).image _)).mpr (hne.image _)
    have hle_r : ((H.spanningSub S).componentOf '' e).ncard ≤ r :=
      hu.ncard_eq he ▸ Set.ncard_image_le (hu.finite_of_mem he)
    omega

/-- Monotonicity of `cycleExcess` under subset inclusion `S₁ ⊆ S₂ ⊆ E(H)`. -/
theorem cycleExcess_mono {V : Type u} {H : Hypergraph V} {r : ℕ} {S₁ S₂ : Set (Set V)}
    (hV : V(H).Finite) (hu : H.IsUniform r) (h12 : S₁ ⊆ S₂) (h2 : S₂ ⊆ E(H)) :
    cycleExcess H r S₁ ≤ cycleExcess H r S₂ := by
  classical
  have key : ∀ T : Finset (Set V), Disjoint S₁ (T : Set (Set V)) → (T : Set (Set V)) ⊆ E(H) →
      cycleExcess H r S₁ ≤ cycleExcess H r (S₁ ∪ (T : Set (Set V))) := by
    intro T; induction T using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert e X heX ih =>
      intro hdisj hXE
      have heE : e ∈ E(H) := hXE (Finset.mem_coe.mpr (Finset.mem_insert_self e X))
      have heS₁ : e ∉ S₁ :=
        Set.disjoint_right.mp hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self e X))
      have hXsub : (X : Set (Set V)) ⊆ (insert e X : Finset (Set V)) :=
        Finset.coe_subset.mpr (Finset.subset_insert e X)
      have hins : S₁ ∪ ((insert e X : Finset (Set V)) : Set (Set V)) = (S₁ ∪ X) ∪ {e} := by
        rw [Finset.coe_insert, ← Set.union_singleton, ← Set.union_assoc]
      rw [hins]
      exact (ih (hdisj.mono_right hXsub) (hXsub.trans hXE)).trans <|
        (cycleExcess_le_and_union_singleton_le hV hu
          (Set.union_subset (h12.trans h2) (hXsub.trans hXE)) heE
          (fun h ↦ h.elim heS₁ (Finset.mem_coe.not.mpr heX))).1
  have hDfin : (S₂ \ S₁).Finite :=
    ((H.finite_edgeSet_of_finite_vertexSet hV).subset h2).subset Set.sdiff_subset
  have h := key hDfin.toFinset
    (by rw [Set.Finite.coe_toFinset]; exact Set.disjoint_sdiff_right)
    (by rw [Set.Finite.coe_toFinset]; exact Set.sdiff_subset.trans h2)
  rwa [Set.Finite.coe_toFinset, Set.union_sdiff_cancel h12] at h

private lemma cycleExcess_union_singleton_eq_of_forall_vertReachable {V : Type u}
    {H : Hypergraph V} {r : ℕ} {S : Set (Set V)} {e : Set V}
    (hV : V(H).Finite) (hu : H.IsUniform r) (hS : S ⊆ E(H)) (he : e ∈ E(H)) (heS : e ∉ S)
    (hinj : ∀ u ∈ e, ∀ v ∈ e, (H.spanningSub S).VertReachable u v → u = v) :
    cycleExcess H r (S ∪ {e}) = cycleExcess H r S := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · exact le_antisymm ((cycleExcess_le_and_union_singleton_le hV hu hS he heS).2)
      ((cycleExcess_le_and_union_singleton_le hV hu hS he heS).1)
  · have hstep := cycleExcess_union_singleton_add_ncard hV hu hrpos hS he heS
    have hinjOn : Set.InjOn (H.spanningSub S).componentOf e := fun u hue v hve heq ↦
      hinj u hue v hve (((H.spanningSub S).componentOf_eq_componentOf_iff
        (H.mem_vertexSet_of_mem_edgeSet he hue)).mp heq)
    rw [components_inter_nonempty_eq_image_local S he, hinjOn.ncard_image, hu.ncard_eq he] at hstep
    omega

/-- In any linear $r$-uniform hypergraph `H` with finite vertex set, every pair `{e₁, e₂} ⊆ E(H)`
has `cycleExcess` equal to `0`. -/
theorem cycleExcess_pair_of_isLinear {V : Type u} {H : Hypergraph V} {r : ℕ}
    (hV : V(H).Finite) (hu : H.IsUniform r) (hlin : H.IsLinear)
    {e₁ e₂ : Set V} (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H)) :
    cycleExcess H r {e₁, e₂} = 0 := by
  rcases eq_or_ne e₁ e₂ with rfl | hne
  · rw [Set.pair_eq_singleton, cycleExcess_singleton hV hu he₁]
  · rw [Set.singleton_union.symm, cycleExcess_union_singleton_eq_of_forall_vertReachable hV hu
      (Set.singleton_subset_iff.mpr he₁) he₂ (Set.notMem_singleton_iff.mpr hne.symm)]
    · exact cycleExcess_singleton hV hu he₁
    · intro u hue₂ v hve₂ hreach
      by_contra huv
      have hue₁ : u ∈ e₁ := by
        by_contra hnu
        exact huv (Set.mem_singleton_iff.mp
          (componentOf_spanningSub_singleton_of_notMem
            (H.mem_vertexSet_of_mem_edgeSet he₂ hue₂) hnu ▸
            Hypergraph.mem_componentOf_iff.mpr hreach)).symm
      have hve₁ : v ∈ e₁ := by
        by_contra hnv
        exact huv (Set.mem_singleton_iff.mp
          (componentOf_spanningSub_singleton_of_notMem
            (H.mem_vertexSet_of_mem_edgeSet he₂ hve₂) hnv ▸
            Hypergraph.mem_componentOf_iff.mpr hreach.symm))
      exact huv (hlin.inter_subsingleton he₁ he₂ hne ⟨hue₁, hue₂⟩ ⟨hve₁, hve₂⟩)

/-- Pendant-hyperedge trimming for `cycleExcess` on any `S ⊆ E(H)`: if `e ∈ S` meets `⋃₀ (S \ {e})`
in at most one vertex, then removing `e` leaves `cycleExcess` unchanged. -/
theorem cycleExcess_sdiff_singleton_eq_of_ncard_inter_sUnion_le_one {V : Type u}
    {H : Hypergraph V} {r : ℕ} {S : Set (Set V)} {e : Set V}
    (hV : V(H).Finite) (hu : H.IsUniform r) (hS : S ⊆ E(H)) (he : e ∈ S)
    (hle : (e ∩ ⋃₀ (S \ {e})).ncard ≤ 1) :
    cycleExcess H r (S \ {e}) = cycleExcess H r S := by
  have heE : e ∈ E(H) := hS he
  have hunion : (S \ {e}) ∪ {e} = S :=
    Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr he)
  conv_rhs => rw [← hunion]
  symm
  refine cycleExcess_union_singleton_eq_of_forall_vertReachable hV hu
    (Set.sdiff_subset.trans hS) heE (fun h ↦ h.2 (Set.mem_singleton e)) fun u hue v hve hreach ↦ ?_
  by_contra huv
  have hu_mem : u ∈ e ∩ ⋃₀ (S \ {e}) := by
    refine ⟨hue, ?_⟩
    obtain ⟨-, -, hrel⟩ := hreach.symm
    cases hrel with
    | refl => exact (huv rfl).elim
    | tail _ hadj => obtain ⟨f, hf, _, huf⟩ := hadj; exact Set.mem_sUnion_of_mem huf hf.1
  have hv_mem : v ∈ e ∩ ⋃₀ (S \ {e}) := by
    refine ⟨hve, ?_⟩
    obtain ⟨-, -, hrel⟩ := hreach
    cases hrel with
    | refl => exact (huv rfl).elim
    | tail _ hadj => obtain ⟨f, hf, _, hvf⟩ := hadj; exact Set.mem_sUnion_of_mem hvf hf.1
  have hsub : ({u, v} : Set V) ⊆ e ∩ ⋃₀ (S \ {e}) := by rintro x (rfl | rfl) <;> assumption
  have h2 : 2 ≤ (e ∩ ⋃₀ (S \ {e})).ncard := Set.ncard_pair huv ▸
    Set.ncard_le_ncard hsub ((hu.finite_of_mem heE).subset Set.inter_subset_left)
  omega

/-- If a hyperedge `e ∈ E(H)` contains at most one vertex of degree `≥ 2` in `H`, removing `e`
leaves `cycleExcess H r E(H)` unchanged. -/
theorem cycleExcess_sdiff_singleton_eq_of_degree_ge_two_ncard_le_one {V : Type u}
    {H : Hypergraph V} {r : ℕ} {e : Set V} (hV : V(H).Finite) (hu : H.IsUniform r)
    (he : e ∈ E(H)) (hdeg : {v ∈ e | 2 ≤ H.degree v}.ncard ≤ 1) :
    cycleExcess H r (E(H) \ {e}) = cycleExcess H r E(H) := by
  refine cycleExcess_sdiff_singleton_eq_of_ncard_inter_sUnion_le_one hV hu Set.Subset.rfl he ?_
  have heq : e ∩ ⋃₀ (E(H) \ {e}) = {v ∈ e | 2 ≤ H.degree v} := by
    ext v; simp only [Set.mem_inter_iff, Set.mem_sUnion, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_sep_iff]
    refine ⟨fun ⟨hve, f, ⟨hfE, hfe⟩, hvf⟩ ↦ ⟨hve, ?_⟩, fun ⟨hve, h2⟩ ↦ ⟨hve, ?_⟩⟩
    · have hsub : ({e, f} : Set (Set V)) ⊆ H.incEdges v := by
        rintro g (rfl | rfl); exacts [⟨he, hve⟩, ⟨hfE, hvf⟩]
      rw [Hypergraph.degree_def]
      exact Set.ncard_pair (Ne.symm hfe) ▸ Set.ncard_le_ncard hsub (H.finite_incEdges hV v)
    · rw [Hypergraph.degree_def] at h2
      obtain ⟨f, hf, hfe⟩ := Set.exists_ne_of_one_lt_ncard (s := H.incEdges v) (by omega) e
      exact ⟨f, ⟨hf.1, hfe⟩, hf.2⟩
  rwa [heq]

/-- Contrapositive of `cycleExcess_sdiff_singleton_eq_of_degree_ge_two_ncard_le_one`: if removing
`e ∈ E(H)` strictly drops `cycleExcess`, then `e` contains at least `2` vertices of degree `≥ 2`. -/
theorem two_le_ncard_degree_ge_two_of_cycleExcess_sdiff_lt {V : Type u} {H : Hypergraph V}
    {r : ℕ} {e : Set V} (hV : V(H).Finite) (hu : H.IsUniform r) (he : e ∈ E(H))
    (hlt : cycleExcess H r (E(H) \ {e}) < cycleExcess H r E(H)) :
    2 ≤ {v ∈ e | 2 ≤ H.degree v}.ncard := by
  by_contra hnot
  have hEq := cycleExcess_sdiff_singleton_eq_of_degree_ge_two_ncard_le_one hV hu he (by omega)
  omega

end ChromaticStructure

end Papers.arxiv_1712_07357
