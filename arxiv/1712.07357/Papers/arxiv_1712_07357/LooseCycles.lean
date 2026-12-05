module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Makowsky, R. X. Zhang, "On P-unique
   hypergraphs", arXiv:1712.07357, https://arxiv.org/abs/1712.07357. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_1712_07357.ChromaticStructure

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Loose Hypercycles and Uniform Chromatic Uniqueness (Proposition 2(i), Positive Direction)

This module constructs the canonical $r$-uniform loose hypercycle $\mathcal{C}_m^r$
(`looseCycleUniform` and `looseCycleFin`), computes its chromatic polynomial
$(X^{r-1} - 1)^m + (-1)^m (X - 1)$, establishes its combinatorial characterization via minimal
`cycleExcess` equal to `1`, and proves the uniform uniqueness half of Proposition 2(i) of
J. A. Makowsky and R. X. Zhang, *On $P$-unique hypergraphs* (`arXiv:1712.07357v1`, Section 1.2)
under standard Lean axioms: for all $r \ge 3$ and $m \ge 3$, $\mathcal{C}_m^r$ is
$r$-$\chi$-unique (`isUniformPUnique_looseCycleUniform`, `isUniformPUnique_looseCycleFin`).

## Main declarations

- `Papers.arxiv_1712_07357.nextCycleIdx`, `cycleEdge`, `looseCycleUniform`, `looseCycleFin`,
  `chromaticPoly_looseCycleUniform`, `chromaticPoly_looseCycleFin`: canonical $r$-uniform loose
  hypercycle $\mathcal{C}_m^r$ on `Fin m × Fin (r - 1)` and `Fin (m * (r - 1))` and its closed-form
  chromatic polynomial.
- `Papers.arxiv_1712_07357.iso_looseCycleUniform_of_size_order_excess`,
  `isUniformPUnique_looseCycleUniform`, `isUniformPUnique_looseCycleFin`: combinatorial
  characterization via order, size, and `cycleExcess`, and $r$-$\chi$-uniqueness for $r, m \ge 3$.

## Source correspondence

- `Zhang-paper.tex` (`arXiv:1712.07357v1`):
  - Section 1.2, Proposition 2(i) (lines 208–211): `looseCycleUniform`, `looseCycleFin`,
    `chromaticPoly_looseCycleUniform`, `isUniformPUnique_looseCycleUniform`,
    `isUniformPUnique_looseCycleFin`.
-/

@[expose] public section

open scoped Finset Hypergraph Polynomial
open Polynomial

namespace Papers.arxiv_1712_07357

universe u

private lemma coeff_neg_one_pow_mul_X_pow (a b d : ℕ) :
    ((-1 : ℤ[X]) ^ a * X ^ b).coeff d = if d = b then (-1 : ℤ) ^ a else 0 := by
  rw [show (-1 : ℤ[X]) = C (-1) by simp, ← map_pow, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
    mul_zero]

/-! ### 1. Canonical $r$-Uniform Loose Hypercycle $\mathcal{C}_m^r$ and Its Chromatic Polynomial -/

section LooseHypercycle

/-- Cyclic successor `(i + 1) mod m` on `Fin m` when `3 ≤ m`. -/
def nextCycleIdx {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Definitional unfolding of `nextCycleIdx`. -/
lemma nextCycleIdx_def {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    nextCycleIdx hm i = ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := rfl

/-- `nextCycleIdx hm i` is never equal to `i` when `3 ≤ m`. -/
theorem nextCycleIdx_ne_self {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    nextCycleIdx hm i ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp [nextCycleIdx] at hv
  by_cases hlt : i.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hi : i.1 + 1 = m := by omega
    rw [hi, Nat.mod_self] at hv; omega

/-- `nextCycleIdx hm` is injective on `Fin m` when `3 ≤ m`. -/
theorem nextCycleIdx_injective {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective (nextCycleIdx hm) := by
  intro i₁ i₂ h; have hv := congrArg Fin.val h; dsimp [nextCycleIdx] at hv; ext
  by_cases h1 : i₁.1 + 1 < m <;> by_cases h2 : i₂.1 + 1 < m
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
  · have hi₂ : i₂.1 + 1 = m := by omega
    rw [Nat.mod_eq_of_lt h1, hi₂, Nat.mod_self] at hv; omega
  · have hi₁ : i₁.1 + 1 = m := by omega
    rw [hi₁, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
  · omega

/-- The $i$-th hyperedge of $\mathcal{C}_m^r$ on `Fin m × Fin (r - 1)`: all `(i, j)` for
`j : Fin (r - 1)` together with `(nextCycleIdx hm i, 0)`. -/
def cycleEdge (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) (i : Fin m) :
    Finset (Fin m × Fin (r - 1)) :=
  insert (nextCycleIdx hm i, ⟨0, by omega⟩)
    (Finset.univ.map ⟨fun j : Fin (r - 1) ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩)

/-- Definitional unfolding of `cycleEdge`. -/
lemma cycleEdge_def (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) (i : Fin m) :
    cycleEdge r m hr hm i =
      insert (nextCycleIdx hm i, ⟨0, by omega⟩)
        (Finset.univ.map ⟨fun j : Fin (r - 1) ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := rfl

/-- Membership characterization for `cycleEdge r m hr hm i`. -/
@[simp, grind =]
theorem mem_cycleEdge_iff {r m : ℕ} {hr : 3 ≤ r} {hm : 3 ≤ m} {i : Fin m}
    {v : Fin m × Fin (r - 1)} :
    v ∈ cycleEdge r m hr hm i ↔
      v = (nextCycleIdx hm i, ⟨0, by omega⟩) ∨ v.1 = i := by
  simp only [cycleEdge_def, Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and]
  exact or_congr Iff.rfl ⟨fun ⟨_, hj⟩ ↦ (congrArg Prod.fst hj).symm,
    fun hv ↦ ⟨v.2, Prod.ext hv.symm rfl⟩⟩

/-- Every `cycleEdge r m hr hm i` has cardinality `r`. -/
@[simp, grind =]
theorem card_cycleEdge (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) (i : Fin m) :
    #(cycleEdge r m hr hm i) = r := by
  rw [cycleEdge_def, Finset.card_insert_of_notMem, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]
  · omega
  · rw [Finset.mem_map]
    rintro ⟨_, _, hj⟩; exact nextCycleIdx_ne_self hm i (congrArg Prod.fst hj).symm

/-- Injectivity of `i ↦ cycleEdge r m hr hm i` for `3 ≤ r` and `3 ≤ m`. -/
theorem cycleEdge_injective (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    Function.Injective (cycleEdge r m hr hm) := by
  intro i₁ i₂ hEq
  have hmem : ((i₁, ⟨1, by omega⟩) : Fin m × Fin (r - 1)) ∈ cycleEdge r m hr hm i₂ := by
    rw [← hEq, mem_cycleEdge_iff]; exact Or.inr rfl
  rcases mem_cycleEdge_iff.mp hmem with hhead | hfst
  · have hj := congrArg (fun p : Fin m × Fin (r - 1) ↦ p.2.1) hhead; simp at hj
  · exact hfst

/-- Canonical $r$-uniform **loose hypercycle** $\mathcal{C}_m^r$ on `Fin m × Fin (r - 1)` for
`3 ≤ r` and `3 ≤ m`. -/
def looseCycleUniform (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    TauCeti.UniformHypergraph r (Fin m × Fin (r - 1)) where
  edges := Finset.univ.image (cycleEdge r m hr hm)
  edge_card e he := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he; exact card_cycleEdge r m hr hm i

/-- Definitional unfolding of `(looseCycleUniform r m hr hm).edges`. -/
lemma edges_looseCycleUniform (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    (looseCycleUniform r m hr hm).edges = Finset.univ.image (cycleEdge r m hr hm) := rfl

/-- Canonical $r$-uniform **loose hypercycle** $\mathcal{C}_m^r$ transported onto
`Fin (m * (r - 1))` via `finProdFinEquiv`. -/
def looseCycleFin (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    TauCeti.UniformHypergraph r (Fin (m * (r - 1))) :=
  (looseCycleUniform r m hr hm).mapEquiv finProdFinEquiv

/-- Definitional unfolding of `looseCycleFin`. -/
lemma looseCycleFin_def (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    looseCycleFin r m hr hm = (looseCycleUniform r m hr hm).mapEquiv finProdFinEquiv := rfl

/-- Canonical isomorphism between `looseCycleUniform r m hr hm` and `looseCycleFin r m hr hm`. -/
def isoLooseCycleUniformFin (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    (looseCycleUniform r m hr hm).Iso (looseCycleFin r m hr hm) :=
  (looseCycleUniform r m hr hm).isoMapEquiv finProdFinEquiv

/-- `looseCycleUniform r m hr hm` has `m` hyperedges. -/
@[simp, grind =]
theorem card_edges_looseCycleUniform (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    #(looseCycleUniform r m hr hm).edges = m := by
  rw [edges_looseCycleUniform, Finset.card_image_of_injective _ (cycleEdge_injective r m hr hm),
    Finset.card_univ, Fintype.card_fin]

/-- Size of `(looseCycleUniform r m hr hm).toHypergraph` equals `m`. -/
theorem size_looseCycleUniform (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    (looseCycleUniform r m hr hm).toHypergraph.size = m := by
  rw [TauCeti.UniformHypergraph.toHypergraph_size, card_edges_looseCycleUniform]

/-- Order of `(looseCycleUniform r m hr hm).toHypergraph` equals `m * (r - 1)`. -/
theorem order_looseCycleUniform (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    V((looseCycleUniform r m hr hm).toHypergraph).ncard = m * (r - 1) := by
  rw [TauCeti.UniformHypergraph.toHypergraph_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Connectedness of `(looseCycleUniform r m hr hm).toHypergraph` for `3 ≤ r` and `3 ≤ m`. -/
theorem isConnected_looseCycleUniform (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    (looseCycleUniform r m hr hm).toHypergraph.IsConnected := by
  set C := (looseCycleUniform r m hr hm).toHypergraph
  let z0 : Fin (r - 1) := ⟨0, by omega⟩
  let u0 : Fin m × Fin (r - 1) := (⟨0, by omega⟩, z0)
  have hu0V : u0 ∈ V(C) := by simp [C]
  have hedge_mem : ∀ i : Fin m, (cycleEdge r m hr hm i : Set (Fin m × Fin (r - 1))) ∈ E(C) :=
    fun i ↦ TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hstep : ∀ i : Fin m, C.VertReachable (i, z0) (nextCycleIdx hm i, z0) := fun i ↦
    Hypergraph.VertReachable.of_mem_edgeSet (hedge_mem i)
      (Finset.mem_coe.mpr (mem_cycleEdge_iff.mpr (Or.inr rfl)))
      (Finset.mem_coe.mpr (mem_cycleEdge_iff.mpr (Or.inl rfl)))
  have hreach_zero : ∀ k : ℕ, C.VertReachable u0 (⟨k % m, Nat.mod_lt _ (by omega)⟩, z0) := by
    intro k; induction k with
    | zero => simpa [u0] using Hypergraph.VertReachable.refl hu0V
    | succ k ih =>
      have hnxt : nextCycleIdx hm ⟨k % m, Nat.mod_lt _ (by omega)⟩ =
          ⟨(k + 1) % m, Nat.mod_lt _ (by omega)⟩ := by ext; simp [nextCycleIdx]
      exact ih.trans (hnxt ▸ hstep ⟨k % m, Nat.mod_lt _ (by omega)⟩)
  have hreach_all : ∀ v : Fin m × Fin (r - 1), C.VertReachable u0 v := fun v ↦ by
    have h0 : C.VertReachable u0 (v.1, z0) := by
      simpa [Nat.mod_eq_of_lt v.1.2] using hreach_zero v.1.1
    exact h0.trans <| Hypergraph.VertReachable.of_mem_edgeSet (hedge_mem v.1)
      (Finset.mem_coe.mpr (mem_cycleEdge_iff.mpr (Or.inr rfl)))
      (Finset.mem_coe.mpr (mem_cycleEdge_iff.mpr (Or.inr rfl)))
  exact ⟨⟨u0, hu0V⟩, fun u _ v _ ↦ (hreach_all u).symm.trans (hreach_all v)⟩

/-- Every proper hyperedge subset of `looseCycleUniform r m hr hm` has `cycleExcess` equal to
`0`. -/
theorem cycleExcess_proper_subset_looseCycleUniform (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    ∀ k < m, ∀ S ⊆ E((looseCycleUniform r m hr hm).toHypergraph), S.ncard = k →
      cycleExcess (looseCycleUniform r m hr hm).toHypergraph r S = 0 := by
  set C := (looseCycleUniform r m hr hm).toHypergraph
  have hV : V(C).Finite := Set.toFinite _
  have hu : C.IsUniform r := (looseCycleUniform r m hr hm).isUniform_toHypergraph
  let eSet (i : Fin m) : Set (Fin m × Fin (r - 1)) := (cycleEdge r m hr hm i : Set _)
  have hEC : E(C) = Set.range eSet := by
    ext s; simp only [C, TauCeti.UniformHypergraph.toHypergraph_edgeSet, edges_looseCycleUniform,
      Finset.mem_image, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_range, eSet]
    exact ⟨fun ⟨_, ⟨a, ha⟩, hs⟩ ↦ ⟨a, ha ▸ hs⟩, fun ⟨a, ha⟩ ↦ ⟨_, ⟨a, rfl⟩, ha⟩⟩
  intro k; induction k with
  | zero =>
    intro _ S hSE hk0
    rw [(Set.ncard_eq_zero ((C.finite_edgeSet_of_finite_vertexSet hV).subset hSE)).mp hk0,
      cycleExcess_empty]
  | succ k ih =>
    intro hkm S hSE hSk
    have hSfin : S.Finite := (C.finite_edgeSet_of_finite_vertexSet hV).subset hSE
    have hEfin : E(C).Finite := C.finite_edgeSet_of_finite_vertexSet hV
    have hmiss : (E(C) \ S).Nonempty := by
      have hp := Set.ncard_sdiff_add_ncard_of_subset hSE hEfin
      rw [← Hypergraph.size_def, size_looseCycleUniform, hSk] at hp
      exact (Set.ncard_pos hEfin.sdiff).mp (by omega)
    obtain ⟨s₀, hs₀E, hs₀S⟩ := hmiss
    obtain ⟨i₀, rfl⟩ := hEC ▸ hs₀E
    obtain ⟨s₁, hs₁S⟩ := (Set.ncard_pos hSfin).mp (by omega : 0 < S.ncard)
    obtain ⟨i₁, rfl⟩ := hEC ▸ (hSE hs₁S)
    let sh (t : ℕ) : Fin m := ⟨(i₀.1 + t) % m, Nat.mod_lt _ (by omega)⟩
    have hex_t : ∃ t : ℕ, 0 < t ∧ eSet (sh t) ∈ S := by
      let t₁ := (i₁.1 + m - i₀.1) % m
      have ht₁_eq : sh t₁ = i₁ := by
        ext; dsimp [sh, t₁]
        rw [Nat.add_mod_mod, show i₀.1 + (i₁.1 + m - i₀.1) = i₁.1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i₁.2]
      have ht₁_pos : 0 < t₁ := by
        by_contra hle0
        have ht0 : t₁ = 0 := by omega
        have hi₀₁ : i₀ = i₁ := by simpa [sh, ht0, Nat.mod_eq_of_lt i₀.2] using ht₁_eq
        exact hs₀S (hi₀₁ ▸ hs₁S)
      exact ⟨t₁, ht₁_pos, ht₁_eq ▸ hs₁S⟩
    classical
    let t₀ := Nat.find hex_t
    obtain ⟨ht₀_pos, ht₀_mem⟩ := Nat.find_spec hex_t
    have hprev_notMem : eSet (sh (t₀ - 1)) ∉ S := by
      rcases eq_or_lt_of_le (Nat.zero_le (t₀ - 1)) with h0 | hpos
      · have hsh0 : sh (t₀ - 1) = i₀ := by ext; simp [← h0, sh, Nat.mod_eq_of_lt i₀.2]
        exact hsh0 ▸ hs₀S
      · exact fun hmem ↦ Nat.find_min hex_t (by omega : t₀ - 1 < t₀) ⟨hpos, hmem⟩
    have hnext_prev : nextCycleIdx hm (sh (t₀ - 1)) = sh t₀ := by
      ext; dsimp [nextCycleIdx, sh]
      rw [Nat.mod_add_mod, show i₀.1 + (t₀ - 1) + 1 = i₀.1 + t₀ by omega]
    have hinter_sub : eSet (sh t₀) ∩ ⋃₀ (S \ {eSet (sh t₀)}) ⊆
        {(nextCycleIdx hm (sh t₀), ⟨0, by omega⟩)} := by
      rintro v ⟨hve, f, ⟨hfS, hfe⟩, hvf⟩
      obtain ⟨l, rfl⟩ := hEC ▸ (hSE hfS)
      have hl_ne : l ≠ sh t₀ := fun h ↦ hfe (congrArg eSet h)
      rcases mem_cycleEdge_iff.mp (Finset.mem_coe.mp hve) with hv_head | hv_fst
      · exact Set.mem_singleton_iff.mpr hv_head
      · rcases mem_cycleEdge_iff.mp (Finset.mem_coe.mp hvf) with hvf_head | hvf_fst
        · have hl_eq : l = sh (t₀ - 1) := nextCycleIdx_injective hm
            (((congrArg Prod.fst hvf_head).symm.trans hv_fst).trans hnext_prev.symm)
          exact (hprev_notMem (hl_eq ▸ hfS)).elim
        · exact (hl_ne (hvf_fst.symm.trans hv_fst)).elim
    have hle1 : (eSet (sh t₀) ∩ ⋃₀ (S \ {eSet (sh t₀)})).ncard ≤ 1 :=
      (Set.ncard_le_ncard hinter_sub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)
    have hex_eq :=
      cycleExcess_sdiff_singleton_eq_of_ncard_inter_sUnion_le_one hV hu hSE ht₀_mem hle1
    have hcard_sdiff : (S \ {eSet (sh t₀)}).ncard = k := by
      rw [Set.ncard_sdiff_singleton_of_mem ht₀_mem, hSk]; omega
    rw [← hex_eq, ih (by omega) _ (Set.sdiff_subset.trans hSE) hcard_sdiff]

private lemma pow_X_pow_sub_one_eq_sum_powerset {V : Type u} {H : Hypergraph V} (hV : V(H).Finite)
    {m a : ℕ} (hsz : H.size = m) :
    (X ^ a - 1 : ℤ[X]) ^ m =
      ∑ S ∈ (H.finite_edgeSet_of_finite_vertexSet hV).powerset.toFinset,
        (-1 : ℤ[X]) ^ S.ncard * X ^ ((m - S.ncard) * a) := by
  classical
  set hEfin := H.finite_edgeSet_of_finite_vertexSet hV
  set E₀ := hEfin.toFinset
  have hE₀_card : #E₀ = m := by
    rw [← Set.ncard_eq_toFinset_card E(H) hEfin, ← Hypergraph.size_def, hsz]
  have h1 : (X ^ a - 1 : ℤ[X]) ^ m = ∏ _e ∈ E₀, ((-1 : ℤ[X]) + X ^ a) := by
    rw [Finset.prod_const, hE₀_card]; ring
  rw [h1, Finset.prod_add]
  refine Finset.sum_nbij (fun T : Finset (Set V) ↦ (T : Set (Set V)))
    (fun T hT ↦ hEfin.powerset.mem_toFinset.mpr fun e he ↦
      hEfin.mem_toFinset.mp (Finset.mem_powerset.mp hT he))
    (fun _ _ _ _ h ↦ Finset.coe_injective h)
    (fun S hS ↦ by
      have hSE : S ⊆ E(H) := hEfin.powerset.mem_toFinset.mp hS
      have hSfin : S.Finite := hEfin.subset hSE
      exact ⟨hSfin.toFinset, Finset.mem_powerset.mpr fun e he ↦
        hEfin.mem_toFinset.mpr (hSE (hSfin.mem_toFinset.mp he)),
        Set.Finite.coe_toFinset hSfin⟩)
    fun T hT ↦ by
      rw [Finset.prod_const, Finset.prod_const,
        Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hT), hE₀_card, ← pow_mul,
        mul_comm a, Set.ncard_coe_finset]

/-- Exact chromatic polynomial of the $r$-uniform loose hypercycle $\mathcal{C}_m^r$ (`3 ≤ r`,
`3 ≤ m`): $\chi(\mathcal{C}_m^r; X) = (X^{r-1} - 1)^m + (-1)^m (X - 1)$. -/
theorem chromaticPoly_looseCycleUniform (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    chromaticPoly.evalUniform (looseCycleUniform r m hr hm) =
      (X ^ (r - 1) - 1) ^ m + (-1 : ℤ[X]) ^ m * (X - 1) := by
  classical
  set C := (looseCycleUniform r m hr hm).toHypergraph
  have hV : V(C).Finite := Set.toFinite _
  have hu : C.IsUniform r := (looseCycleUniform r m hr hm).isUniform_toHypergraph
  set hEfin := C.finite_edgeSet_of_finite_vertexSet hV
  set P₀ := hEfin.powerset.toFinset
  have hpow_bij := pow_X_pow_sub_one_eq_sum_powerset hV (a := r - 1)
    (size_looseCycleUniform r m hr hm)
  rw [HypergraphPolynomial.evalUniform_def, chromaticPoly_eq_sum_powerset hV]
  have hE_mem : E(C) ∈ P₀ := hEfin.powerset.mem_toFinset.mpr Set.Subset.rfl
  rw [← Finset.sum_erase_add P₀ _ hE_mem]
  have hpow_split := Finset.sum_erase_add P₀
    (fun S ↦ (-1 : ℤ[X]) ^ S.ncard * X ^ ((m - S.ncard) * (r - 1))) hE_mem
  have hagree : ∑ S ∈ P₀.erase E(C),
      (-1 : ℤ[X]) ^ S.ncard * X ^ (C.spanningSub S).componentCount =
      ∑ S ∈ P₀.erase E(C), (-1 : ℤ[X]) ^ S.ncard * X ^ ((m - S.ncard) * (r - 1)) := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    obtain ⟨hSne, hSP⟩ := Finset.mem_erase.mp hS
    have hSE : S ⊆ E(C) := hEfin.powerset.mem_toFinset.mp hSP
    have hlt_m : S.ncard < m := by
      have hle : S.ncard ≤ m :=
        (Set.ncard_le_ncard hSE hEfin).trans_eq (size_looseCycleUniform r m hr hm)
      refine lt_of_le_of_ne hle fun heq ↦ hSne ?_
      exact Set.eq_of_subset_of_ncard_le hSE
        (by rw [← Hypergraph.size_def, size_looseCycleUniform, heq]) hEfin
    have hex0 := cycleExcess_proper_subset_looseCycleUniform r m hr hm S.ncard hlt_m S hSE rfl
    have hcomp := componentCount_add_mul_eq_order_add_cycleExcess hV hu hSE
    rw [order_looseCycleUniform, hex0, add_zero] at hcomp
    have hc_eq : (C.spanningSub S).componentCount = (m - S.ncard) * (r - 1) := by
      have hmul : (m - S.ncard) * (r - 1) + S.ncard * (r - 1) = m * (r - 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hlt_m.le]
      omega
    rw [hc_eq]
  have hEC_card : E(C).ncard = m := size_looseCycleUniform r m hr hm
  have hEC_comp : (C.spanningSub E(C)).componentCount = 1 := by
    rw [C.spanningSub_edgeSet_self, ← Hypergraph.isConnected_iff_componentCount_eq_one]
    exact isConnected_looseCycleUniform r m hr hm
  rw [hagree, hEC_card, hEC_comp, hpow_bij, ← hpow_split, hEC_card, Nat.sub_self, zero_mul,
    pow_zero, pow_one]
  ring

/-- Chromatic polynomial of `looseCycleFin r m hr hm` on `Fin (m * (r - 1))`. -/
theorem chromaticPoly_looseCycleFin (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    chromaticPoly.evalUniform (looseCycleFin r m hr hm) =
      (X ^ (r - 1) - 1) ^ m + (-1 : ℤ[X]) ^ m * (X - 1) := by
  rw [← chromaticPoly.evalUniform_eq_of_isIso
    (TauCeti.UniformHypergraph.isIso_iff.mpr ⟨isoLooseCycleUniformFin r m hr hm⟩),
    chromaticPoly_looseCycleUniform]

end LooseHypercycle

/-! ### 2. Combinatorial Characterization and $r$-$\chi$-Uniqueness of $\mathcal{C}_m^r$ -/

section UniformUniqueness

private noncomputable def pickOther {α : Type*} [DecidableEq α] (s : Finset α) (x : α)
    (hs : #s = 2) (hx : x ∈ s) : α :=
  (Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hx, hs])).choose

private lemma pickOther_mem_erase {α : Type*} [DecidableEq α] (s : Finset α) (x : α)
    (hs : #s = 2) (hx : x ∈ s) : pickOther s x hs hx ∈ s.erase x := by
  have h := (Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hx, hs])).choose_spec
  exact Eq.mpr (congrArg (pickOther s x hs hx ∈ ·) h) (Finset.mem_singleton_self _)

private lemma pickOther_mem {α : Type*} [DecidableEq α] (s : Finset α) (x : α)
    (hs : #s = 2) (hx : x ∈ s) : pickOther s x hs hx ∈ s :=
  Finset.mem_of_mem_erase (pickOther_mem_erase s x hs hx)

private lemma pickOther_ne {α : Type*} [DecidableEq α] (s : Finset α) (x : α)
    (hs : #s = 2) (hx : x ∈ s) : pickOther s x hs hx ≠ x :=
  Finset.ne_of_mem_erase (pickOther_mem_erase s x hs hx)

private lemma eq_or_eq_pickOther {α : Type*} [DecidableEq α] (s : Finset α) (x : α)
    (hs : #s = 2) (hx : x ∈ s) {z : α} (hz : z ∈ s) :
    z = x ∨ z = pickOther s x hs hx := by
  by_cases hzx : z = x
  · exact Or.inl hzx
  · have h := (Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hx, hs])).choose_spec
    exact Or.inr (Finset.mem_singleton.mp (h ▸ Finset.mem_erase.mpr ⟨hzx, hz⟩))

private lemma pickOther_invol {α : Type*} [DecidableEq α] (s : Finset α) (x : α)
    (hs : #s = 2) (hx : x ∈ s) :
    pickOther s (pickOther s x hs hx) hs (pickOther_mem s x hs hx) = x :=
  ((eq_or_eq_pickOther s (pickOther s x hs hx) hs (pickOther_mem s x hs hx) hx).resolve_left
    (pickOther_ne s x hs hx).symm).symm

private lemma iterate_comp_ne_of_involutive {F : Type*} {α β : F → F}
    (hα : Function.Involutive α) (hβ : Function.Involutive β)
    (hα_ne : ∀ x, α x ≠ x) (hβ_ne : ∀ x, β x ≠ x) :
    ∀ (k : ℕ) (q : F), (β ∘ α)^[k] q ≠ α q
  | 0, q => (hα_ne q).symm
  | 1, q => hβ_ne (α q)
  | k + 2, q => fun h ↦ by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply'] at h
    have h1 : (β ∘ α)^[k] ((β ∘ α) q) = α ((β ∘ α) q) := by
      have h2 := congrArg (fun z ↦ α (β z)) h
      dsimp [Function.comp_apply] at h2 ⊢
      rwa [hβ, hα] at h2
    exact iterate_comp_ne_of_involutive hα hβ hα_ne hβ_ne k ((β ∘ α) q) h1

/-- Combinatorial characterization of the loose hypercycle $\mathcal{C}_m^r$ (`3 ≤ r`, `3 ≤ m`):
every finite $r$-uniform hypergraph `H` of order `m * (r - 1)` and size `m` whose full edge set
has `cycleExcess` equal to `1` while every proper subset `S ⊂ E(H)` has `cycleExcess` equal to `0`
is isomorphic to `(looseCycleUniform r m hr hm).toHypergraph`. -/
theorem iso_looseCycleUniform_of_size_order_excess {V : Type u} {H : Hypergraph V}
    {r m : ℕ} (hr : 3 ≤ r) (hm : 3 ≤ m) (hV : V(H).Finite) (hu : H.IsUniform r)
    (hord : V(H).ncard = m * (r - 1)) (hsz : H.size = m)
    (hexE : cycleExcess H r E(H) = 1) (hexS : ∀ S, S ⊂ E(H) → cycleExcess H r S = 0) :
    Nonempty (H.Iso (looseCycleUniform r m hr hm).toHypergraph) := by
  classical
  have hcompE := componentCount_add_mul_eq_order_add_cycleExcess hV hu Set.Subset.rfl
  rw [H.spanningSub_edgeSet_self, ← Hypergraph.size_def, hsz, hord, hexE] at hcompE
  have hconn : H.IsConnected :=
    (Hypergraph.isConnected_iff_componentCount_eq_one H).mpr (by omega)
  have hn_ge2 : 2 ≤ V(H).ncard := by
    have : 3 * 2 ≤ m * (r - 1) := Nat.mul_le_mul hm (by omega)
    omega
  have hdeg_pos : ∀ v ∈ V(H), 1 ≤ H.degree v := fun v hv ↦
    degree_pos_of_isConnected hV hconn hn_ge2 hv
  set V₀ := hV.toFinset
  set hEfin := H.finite_edgeSet_of_finite_vertexSet hV
  set E₀ := hEfin.toFinset
  have hV₀_card : #V₀ = m * (r - 1) := by rw [← Set.ncard_eq_toFinset_card V(H) hV, hord]
  have hE₀_card : #E₀ = m := by
    rw [← Set.ncard_eq_toFinset_card E(H) hEfin, ← Hypergraph.size_def, hsz]
  set W₂ := V₀.filter fun v ↦ 2 ≤ H.degree v
  set W₁ := V₀.filter fun v ↦ ¬ 2 ≤ H.degree v
  have hW_part : #W₂ + #W₁ = m * (r - 1) :=
    (Finset.card_filter_add_card_filter_not (s := V₀) _).trans hV₀_card
  have hW₁_deg : ∀ v ∈ W₁, H.degree v = 1 := fun v hv ↦ by
    obtain ⟨hvV, hn2⟩ := Finset.mem_filter.mp hv
    have h1 := hdeg_pos v (hV.mem_toFinset.mp hvV)
    omega
  have hsum_deg : (∑ v ∈ W₂, H.degree v) + #W₁ = r * m := by
    have hhs := hu.sum_degree_eq_mul_size hV
    rw [hsz, ← Finset.sum_filter_add_sum_filter_not V₀ (fun v ↦ 2 ≤ H.degree v)] at hhs
    have hW₁_sum : ∑ v ∈ W₁, H.degree v = #W₁ := by
      rw [Finset.sum_congr rfl hW₁_deg, Finset.sum_const, smul_eq_mul, mul_one]
    rwa [hW₁_sum] at hhs
  have hsum_W₂ : ∑ v ∈ W₂, H.degree v = #W₂ + m := by
    have hrm : r * m = m * (r - 1) + m := by
      have : (r - 1 + 1) * m = r * m := congrArg (· * m) (Nat.sub_add_cancel (by omega : 1 ≤ r))
      linarith
    omega
  have hdeg_eq_filter : ∀ v : V, H.degree v = #(E₀.filter (v ∈ ·)) := fun v ↦ by
    rw [Hypergraph.degree_def, Set.ncard_eq_toFinset_card _ (H.finite_incEdges hV v)]
    congr 1; ext e
    simp [E₀, Hypergraph.mem_incEdges_iff, hEfin.mem_toFinset]
  have hdouble : ∑ v ∈ W₂, H.degree v = ∑ e ∈ E₀, #(W₂.filter (· ∈ e)) := by
    simp_rw [hdeg_eq_filter, Finset.card_filter]
    exact Finset.sum_comm
  have heW₂_ge2 : ∀ e ∈ E₀, 2 ≤ #(W₂.filter (· ∈ e)) := fun e he ↦ by
    have heE : e ∈ E(H) := hEfin.mem_toFinset.mp he
    have hssub' : E(H) \ {e} ⊂ E(H) :=
      ⟨Set.sdiff_subset, fun h ↦ (h heE).2 (Set.mem_singleton e)⟩
    have hlt : cycleExcess H r (E(H) \ {e}) < cycleExcess H r E(H) := by
      rw [hexS _ hssub', hexE]; omega
    have h2 := two_le_ncard_degree_ge_two_of_cycleExcess_sdiff_lt hV hu heE hlt
    have hcoe : ((W₂.filter (· ∈ e) : Finset V) : Set V) = {v ∈ e | 2 ≤ H.degree v} := by
      ext v; simp only [Finset.mem_coe, Finset.mem_filter, V₀, W₂, Set.Finite.mem_toFinset,
        Set.mem_sep_iff]
      exact ⟨fun ⟨⟨_, h2⟩, hve⟩ ↦ ⟨hve, h2⟩,
        fun ⟨hve, h2⟩ ↦ ⟨⟨H.mem_vertexSet_of_mem_edgeSet heE hve, h2⟩, hve⟩⟩
    rwa [← hcoe, Set.ncard_coe_finset] at h2
  have hW₂_le : 2 * #W₂ ≤ ∑ v ∈ W₂, H.degree v := by
    have h := Finset.sum_le_sum (s := W₂) (f := fun _ ↦ 2) (g := H.degree)
      fun v hv ↦ (Finset.mem_filter.mp hv).2
    rwa [Finset.sum_const, smul_eq_mul, mul_comm] at h
  have hE₀_le : 2 * m ≤ ∑ e ∈ E₀, #(W₂.filter (· ∈ e)) := by
    have h := Finset.sum_le_sum (s := E₀) (f := fun _ ↦ 2)
      (g := fun e ↦ #(W₂.filter (· ∈ e))) heW₂_ge2
    rwa [Finset.sum_const, hE₀_card, smul_eq_mul, mul_comm] at h
  have hW₂_card : #W₂ = m := by omega
  have hW₂_deg2 : ∀ v ∈ W₂, H.degree v = 2 := by
    have heq : ∑ _v ∈ W₂, (2 : ℕ) = ∑ v ∈ W₂, H.degree v := by simp [hsum_W₂, hW₂_card]; omega
    exact fun v hv ↦ ((Finset.sum_eq_sum_iff_of_le (s := W₂) (f := fun _ ↦ 2) (g := H.degree)
      fun x hx ↦ (Finset.mem_filter.mp hx).2).mp heq v hv).symm
  have heW₂_eq2 : ∀ e ∈ E₀, #(W₂.filter (· ∈ e)) = 2 := by
    have heq : ∑ _e ∈ E₀, (2 : ℕ) = ∑ e ∈ E₀, #(W₂.filter (· ∈ e)) := by
      simp [← hdouble, hsum_W₂, hW₂_card, hE₀_card]; omega
    exact fun e he ↦ ((Finset.sum_eq_sum_iff_of_le (s := E₀) (f := fun _ ↦ 2)
      (g := fun e ↦ #(W₂.filter (· ∈ e))) heW₂_ge2).mp heq e he).symm
  let Flag := {p : W₂ × E₀ // (p.1 : V) ∈ (p.2 : Set V)}
  let vertsOf (e : E₀) : Finset W₂ := Finset.univ.filter fun v : W₂ ↦ (v : V) ∈ (e : Set V)
  let edgesOf (v : W₂) : Finset E₀ := Finset.univ.filter fun e : E₀ ↦ (v : V) ∈ (e : Set V)
  have hvertsOf_card : ∀ e : E₀, #(vertsOf e) = 2 := fun e ↦ by
    rw [← heW₂_eq2 e.1 e.2]
    refine Finset.card_bij (fun v _ ↦ v.1) (fun v hv ↦ Finset.mem_filter.mpr
      ⟨v.2, (Finset.mem_filter.mp hv).2⟩) (fun _ _ _ _ h ↦ Subtype.ext h) fun v hv ↦
      ⟨⟨v, (Finset.mem_filter.mp hv).1⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩
  have hedgesOf_card : ∀ v : W₂, #(edgesOf v) = 2 := fun v ↦ by
    have hd2 := hW₂_deg2 v.1 v.2
    rw [hdeg_eq_filter] at hd2
    rw [← hd2]
    refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ Finset.mem_filter.mpr
      ⟨e.2, (Finset.mem_filter.mp he).2⟩) (fun _ _ _ _ h ↦ Subtype.ext h) fun e he ↦
      ⟨⟨e, (Finset.mem_filter.mp he).1⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, rfl⟩
  let rev : Flag → Flag := fun q ↦
    let v' := pickOther (vertsOf q.1.2) q.1.1 (hvertsOf_card q.1.2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩)
    ⟨(v', q.1.2), (Finset.mem_filter.mp
      (pickOther_mem (vertsOf q.1.2) q.1.1 (hvertsOf_card q.1.2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩))).2⟩
  let edgeFlip : Flag → Flag := fun q ↦
    let e' := pickOther (edgesOf q.1.1) q.1.2 (hedgesOf_card q.1.1)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩)
    ⟨(q.1.1, e'), (Finset.mem_filter.mp
      (pickOther_mem (edgesOf q.1.1) q.1.2 (hedgesOf_card q.1.1)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩))).2⟩
  have hrev_inv : Function.Involutive rev := fun q ↦ by
    dsimp [rev]; exact Subtype.ext <| Prod.ext (pickOther_invol _ _ _ _) rfl
  have hedgeFlip_inv : Function.Involutive edgeFlip := fun q ↦ by
    dsimp [edgeFlip]; exact Subtype.ext <| Prod.ext rfl (pickOther_invol _ _ _ _)
  have hrev_ne : ∀ q, rev q ≠ q := fun q h ↦ by
    have h' := congrArg (fun x : Flag ↦ x.1.1) h
    dsimp [rev] at h'; exact pickOther_ne _ _ _ _ h'
  have hedgeFlip_ne : ∀ q, edgeFlip q ≠ q := fun q h ↦ by
    have h' := congrArg (fun x : Flag ↦ x.1.2) h
    dsimp [edgeFlip] at h'; exact pickOther_ne _ _ _ _ h'
  let step : Flag → Flag := edgeFlip ∘ rev
  have hstep_inj : Function.Injective step := hedgeFlip_inv.injective.comp hrev_inv.injective
  have he₀_ne : E₀.Nonempty := Finset.card_pos.mp (by omega)
  let e₀ : E₀ := ⟨he₀_ne.choose, he₀_ne.choose_spec⟩
  have hv₀_ne : (vertsOf e₀).Nonempty := Finset.card_pos.mp (by rw [hvertsOf_card]; omega)
  let v₀ : W₂ := hv₀_ne.choose
  let p₀ : Flag := ⟨(v₀, e₀), (Finset.mem_filter.mp hv₀_ne.choose_spec).2⟩
  have hex_per : ∃ L : ℕ, 0 < L ∧ step^[L] p₀ = p₀ := by
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ step^[n] p₀)
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact ⟨b - a, by omega, (Function.Injective.iterate hstep_inj a)
        (by rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le, heq])⟩
    · exact (hab rfl).elim
    · exact ⟨a - b, by omega, (Function.Injective.iterate hstep_inj b)
        (by rw [← Function.iterate_add_apply, Nat.add_sub_of_le hgt.le, heq])⟩
  let L := Nat.find hex_per
  obtain ⟨hL_pos, hL_per⟩ := Nat.find_spec hex_per
  have hstep_ne_lt : ∀ i j, i < j → j < L → step^[i] p₀ ≠ step^[j] p₀ := fun i j hij hjL heq ↦ by
    have hsub : step^[j - i] p₀ = p₀ := (Function.Injective.iterate hstep_inj i) <| by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hij.le, heq]
    exact Nat.find_min hex_per (by omega : j - i < L) ⟨by omega, hsub⟩
  let eMap : Fin L → E₀ := fun i ↦ (step^[i.1] p₀).1.2
  have heMap_inj : Function.Injective eMap := by
    intro i j hij
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hij' : (step^[i.1] p₀).1.2 = (step^[j.1] p₀).1.2 := hij
    have hmem : (step^[j.1] p₀).1.1 ∈ vertsOf (step^[i.1] p₀).1.2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij'.symm ▸ (step^[j.1] p₀).2⟩
    rcases eq_or_eq_pickOther (vertsOf (step^[i.1] p₀).1.2) (step^[i.1] p₀).1.1
        (hvertsOf_card _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (step^[i.1] p₀).2⟩) hmem
      with hv_eq | hv_rev
    · exact hstep_ne_lt i.1 j.1 hlt j.2 (Subtype.ext (Prod.ext hv_eq.symm hij'))
    · have hrev_eq : step^[j.1] p₀ = rev (step^[i.1] p₀) :=
        Subtype.ext (Prod.ext hv_rev hij'.symm)
      have hdiff : step^[j.1 - i.1] (step^[i.1] p₀) = rev (step^[i.1] p₀) := by
        rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
      exact iterate_comp_ne_of_involutive hrev_inv hedgeFlip_inv hrev_ne hedgeFlip_ne
        (j.1 - i.1) (step^[i.1] p₀) hdiff
  have hL_le_m : L ≤ m := by
    simpa [hE₀_card] using Fintype.card_le_of_injective eMap heMap_inj
  have hL_ge_m : m ≤ L := by
    let U : Set V := ⋃ k : Fin L, ((eMap k : E₀) : Set V)
    have hstep_mod : ∀ k : Fin L,
        step (step^[k.1] p₀) = step^[(k.1 + 1) % L] p₀ := fun k ↦ by
      rw [← Function.iterate_succ_apply' step]
      by_cases hk : k.1 + 1 < L
      · rw [Nat.mod_eq_of_lt hk]
      · have hk_eq : k.1 + 1 = L := by omega
        change step^[k.1 + 1] p₀ = step^[(k.1 + 1) % L] p₀
        rw [hk_eq, Nat.mod_self]; exact hL_per
    have he_closed : ∀ k : Fin L, ∀ x ∈ ((eMap k : E₀) : Set V), ∀ f ∈ E(H), x ∈ f →
        ∃ k' : Fin L, f = ((eMap k' : E₀) : Set V) := by
      intro k x hxe f hfE hxf
      have hxV₀ : x ∈ V₀ := hV.mem_toFinset.mpr
        (H.mem_vertexSet_of_mem_edgeSet (hEfin.mem_toFinset.mp (eMap k).2) hxe)
      by_cases hx2 : 2 ≤ H.degree x
      · let xW : W₂ := ⟨x, Finset.mem_filter.mpr ⟨hxV₀, hx2⟩⟩
        let fE : E₀ := ⟨f, hEfin.mem_toFinset.mpr hfE⟩
        have hx_verts : xW ∈ vertsOf (eMap k) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxe⟩
        rcases eq_or_eq_pickOther (vertsOf (eMap k)) (step^[k.1] p₀).1.1 (hvertsOf_card _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (step^[k.1] p₀).2⟩) hx_verts with h1 | h2
        · let kprev : Fin L := ⟨(k.1 + L - 1) % L, Nat.mod_lt _ hL_pos⟩
          have hkprev_nxt : (kprev.1 + 1) % L = k.1 := by
            dsimp [kprev]
            rw [Nat.mod_add_mod, show k.1 + L - 1 + 1 = k.1 + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
          have hst_prev : step (step^[kprev.1] p₀) = step^[k.1] p₀ := by
            rw [hstep_mod kprev, hkprev_nxt]
          have hrev_v : (rev (step^[kprev.1] p₀)).1.1 = xW := by
            have : (step (step^[kprev.1] p₀)).1.1 = (step^[k.1] p₀).1.1 :=
              congrArg (fun z : Flag ↦ z.1.1) hst_prev
            exact this.trans h1.symm
          have hf_edges : fE ∈ edgesOf (rev (step^[kprev.1] p₀)).1.1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrev_v.symm ▸ hxf⟩
          rcases eq_or_eq_pickOther (edgesOf (rev (step^[kprev.1] p₀)).1.1)
              (rev (step^[kprev.1] p₀)).1.2 (hedgesOf_card _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rev (step^[kprev.1] p₀)).2⟩) hf_edges
            with hf1 | hf2
          · exact ⟨kprev, congrArg Subtype.val hf1⟩
          · have hfeq : fE = eMap k := hf2.trans (congrArg (fun z : Flag ↦ z.1.2) hst_prev)
            exact ⟨k, congrArg Subtype.val hfeq⟩
        · let knxt : Fin L := ⟨(k.1 + 1) % L, Nat.mod_lt _ hL_pos⟩
          have hrev_v : (rev (step^[k.1] p₀)).1.1 = xW := h2.symm
          have hf_edges : fE ∈ edgesOf (rev (step^[k.1] p₀)).1.1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrev_v.symm ▸ hxf⟩
          rcases eq_or_eq_pickOther (edgesOf (rev (step^[k.1] p₀)).1.1)
              (rev (step^[k.1] p₀)).1.2 (hedgesOf_card _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rev (step^[k.1] p₀)).2⟩) hf_edges
            with hf1 | hf2
          · exact ⟨k, congrArg Subtype.val hf1⟩
          · have hfeq : fE = eMap knxt :=
              hf2.trans (congrArg (fun z : Flag ↦ z.1.2) (hstep_mod k))
            exact ⟨knxt, congrArg Subtype.val hfeq⟩
      · have hxW₁ : x ∈ W₁ := Finset.mem_filter.mpr ⟨hxV₀, hx2⟩
        have hd1 := hW₁_deg x hxW₁
        rw [Hypergraph.degree_def] at hd1
        obtain ⟨g, hg⟩ := Set.ncard_eq_one.mp hd1
        have hfg : f = g := Set.mem_singleton_iff.mp (hg ▸ (⟨hfE, hxf⟩ : f ∈ H.incEdges x))
        have heg : ((eMap k : E₀) : Set V) = g := Set.mem_singleton_iff.mp
          (hg ▸ (⟨hEfin.mem_toFinset.mp (eMap k).2, hxe⟩ : ((eMap k : E₀) : Set V) ∈ H.incEdges x))
        exact ⟨k, hfg.trans heg.symm⟩
    have hU_closed : ∀ u ∈ U, ∀ v, H.VertReachable u v → v ∈ U := by
      have hgen : ∀ u v, Relation.ReflTransGen H.Adj u v → u ∈ U → v ∈ U := by
        intro u v hrel huU
        induction hrel with
        | refl => exact huU
        | tail _ hadj ih =>
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ih
          obtain ⟨f, hfE, hzf, hvf⟩ := hadj
          obtain ⟨k', rfl⟩ := he_closed k _ hk f hfE hzf
          exact Set.mem_iUnion.mpr ⟨k', hvf⟩
      exact fun u huU v ⟨_, _, hrel⟩ ↦ hgen u v hrel huU
    have hv₀_U : (v₀ : V) ∈ U :=
      Set.mem_iUnion.mpr ⟨⟨0, hL_pos⟩, p₀.2⟩
    have hv₀_V : (v₀ : V) ∈ V(H) := hV.mem_toFinset.mp (Finset.mem_filter.mp v₀.2).1
    have heMap_surj : Function.Surjective eMap := fun f ↦ by
      have hfE : (f : Set V) ∈ E(H) := hEfin.mem_toFinset.mp f.2
      obtain ⟨x, hxf⟩ := (hu.hasNonemptyEdges (by omega)) (f : Set V) hfE
      have hxV : x ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet hfE hxf
      have hxU : x ∈ U := hU_closed (v₀ : V) hv₀_U x (hconn.2 hv₀_V hxV)
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxU
      obtain ⟨k', hk'⟩ := he_closed k x hxk (f : Set V) hfE hxf
      exact ⟨k', Subtype.ext hk'.symm⟩
    simpa [hE₀_card] using Fintype.card_le_of_surjective eMap heMap_surj
  have hLm : L = m := le_antisymm hL_le_m hL_ge_m
  have hm_per : step^[m] p₀ = p₀ := hLm ▸ hL_per
  let eMapM : Fin m → E₀ := fun i ↦ (step^[i.1] p₀).1.2
  have heMapM_inj : Function.Injective eMapM := fun i j hij ↦ by
    have h : (⟨i.1, hLm.symm ▸ i.2⟩ : Fin L) = ⟨j.1, hLm.symm ▸ j.2⟩ := heMap_inj hij
    exact Fin.ext (by simpa using congrArg (fun x : Fin L ↦ x.1) h)
  have hstep_nxt : ∀ i : Fin m, step (step^[i.1] p₀) = step^[(nextCycleIdx hm i).1] p₀ := fun i ↦ by
    rw [(Function.iterate_succ_apply' step i.1 p₀).symm]
    change step^[i.1 + 1] p₀ = step^[(i.1 + 1) % m] p₀
    by_cases hi : i.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hi]
    · rw [show i.1 + 1 = m by omega, Nat.mod_self]; exact hm_per
  let vMap : Fin m → W₂ := fun i ↦ (step^[i.1] p₀).1.1
  have hrev_eq_nxt : ∀ i : Fin m, (rev (step^[i.1] p₀)).1.1 = vMap (nextCycleIdx hm i) := fun i ↦ by
    change (step (step^[i.1] p₀)).1.1 = vMap (nextCycleIdx hm i)
    exact congrArg (fun z : Flag ↦ z.1.1) (hstep_nxt i)
  have hvMap_inj : Function.Injective vMap := by
    intro i j hij; by_contra hne
    let prev (k : Fin m) : Fin m := ⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have hnxt_prev : ∀ k : Fin m, nextCycleIdx hm (prev k) = k := fun k ↦ by
      ext; dsimp [nextCycleIdx, prev]
      rw [Nat.mod_add_mod, show k.1 + m - 1 + 1 = k.1 + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
    have hedges_mem : ∀ k t : Fin m, vMap k = vMap t → t = k ∨ nextCycleIdx hm t = k := by
      intro k t hvk
      have he_mem : eMapM t ∈ edgesOf (rev (step^[(prev k).1] p₀)).1.1 := by
        rw [hrev_eq_nxt (prev k), hnxt_prev k, hvk]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (step^[t.1] p₀).2⟩
      rcases eq_or_eq_pickOther (edgesOf (rev (step^[(prev k).1] p₀)).1.1)
          (rev (step^[(prev k).1] p₀)).1.2 (hedgesOf_card _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rev (step^[(prev k).1] p₀)).2⟩) he_mem
        with he1 | he2
      · exact Or.inr (hnxt_prev k ▸ congrArg (nextCycleIdx hm) (heMapM_inj he1))
      · exact Or.inl <| heMapM_inj <| he2.trans <|
          (congrArg (fun z : Flag ↦ z.1.2) (hstep_nxt (prev k))).trans
            (congrArg eMapM (hnxt_prev k))
    have h1 : nextCycleIdx hm j = i := (hedges_mem i j hij).resolve_left (Ne.symm hne)
    have h2 : nextCycleIdx hm i = j := (hedges_mem j i hij.symm).resolve_left hne
    have hv := congrArg Fin.val (h2.symm ▸ h1 : nextCycleIdx hm (nextCycleIdx hm i) = i)
    dsimp [nextCycleIdx] at hv; rw [Nat.mod_add_mod] at hv
    by_cases hi2 : i.1 + 1 + 1 < m
    · rw [Nat.mod_eq_of_lt hi2] at hv; omega
    · conv_lhs at hv => rw [show i.1 + 1 + 1 = (i.1 + 1 + 1 - m) + m by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 + 1 + 1 - m < m)] at hv; omega
  have hW₁_uniq : ∀ x ∈ W₁, ∀ i₁ i₂ : Fin m,
      x ∈ ((eMapM i₁ : E₀) : Set V) → x ∈ ((eMapM i₂ : E₀) : Set V) → i₁ = i₂ := by
    intro x hxW i₁ i₂ hx₁ hx₂
    have hd1 := hW₁_deg x hxW; rw [Hypergraph.degree_def] at hd1
    obtain ⟨f₀, hf₀⟩ := Set.ncard_eq_one.mp hd1
    have h1 : ((eMapM i₁ : E₀) : Set V) = f₀ := Set.mem_singleton_iff.mp
      (hf₀ ▸ (⟨hEfin.mem_toFinset.mp (eMapM i₁).2, hx₁⟩ : _ ∈ H.incEdges x))
    have h2 : ((eMapM i₂ : E₀) : Set V) = f₀ := Set.mem_singleton_iff.mp
      (hf₀ ▸ (⟨hEfin.mem_toFinset.mp (eMapM i₂).2, hx₂⟩ : _ ∈ H.incEdges x))
    exact heMapM_inj (Subtype.ext (h1.trans h2.symm))
  let P (i : Fin m) : Finset V := W₁.filter (· ∈ ((eMapM i : E₀) : Set V))
  have hP_card : ∀ i : Fin m, #(P i) = r - 2 := fun i ↦ by
    have heE : ((eMapM i : E₀) : Set V) ∈ E(H) := hEfin.mem_toFinset.mp (eMapM i).2
    have he_fin : ((eMapM i : E₀) : Set V).Finite := hu.finite_of_mem heE
    have hunion : W₂.filter (· ∈ ((eMapM i : E₀) : Set V)) ∪ P i = he_fin.toFinset := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, W₂, W₁, P, V₀, Set.Finite.mem_toFinset]
      exact ⟨fun h ↦ h.elim And.right And.right, fun hxe ↦ by
        have hxV := H.mem_vertexSet_of_mem_edgeSet heE hxe
        exact if h2 : 2 ≤ H.degree x then Or.inl ⟨⟨hxV, h2⟩, hxe⟩ else Or.inr ⟨⟨hxV, h2⟩, hxe⟩⟩
    have hdisj : Disjoint (W₂.filter (· ∈ ((eMapM i : E₀) : Set V))) (P i) :=
      Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, heW₂_eq2 _ (eMapM i).2,
      ← Set.ncard_eq_toFinset_card _ he_fin, hu.ncard_eq heE] at hc; omega
  let privEquiv (i : Fin m) : Fin (r - 2) ≃ P i :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hP_card i])).symm
  let gFun : Fin m × Fin (r - 1) → V(H) := fun ⟨i, j⟩ ↦
    if hj0 : j.1 = 0 then ⟨(vMap i : V), hV.mem_toFinset.mp (Finset.mem_filter.mp (vMap i).2).1⟩
    else
      let u := privEquiv i ⟨j.1 - 1, by omega⟩
      ⟨u.1, hV.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp u.2).1).1⟩
  have hg_inj : Function.Injective gFun := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
    have hval : (gFun (i₁, j₁) : V) = (gFun (i₂, j₂) : V) := congrArg Subtype.val hEq
    dsimp only [gFun] at hval
    by_cases hj₁ : j₁.1 = 0 <;> by_cases hj₂ : j₂.1 = 0
    · rw [dite_eq_left hj₁, dite_eq_left hj₂] at hval
      exact Prod.ext (hvMap_inj (Subtype.ext hval)) (Fin.ext (hj₁.trans hj₂.symm))
    · rw [dite_eq_left hj₁, dite_eq_right hj₂] at hval
      exact ((Finset.mem_filter.mp
        (Finset.mem_filter.mp (privEquiv i₂ ⟨j₂.1 - 1, by omega⟩).2).1).2
        (hval ▸ (Finset.mem_filter.mp (vMap i₁).2).2)).elim
    · rw [dite_eq_right hj₁, dite_eq_left hj₂] at hval
      exact ((Finset.mem_filter.mp
        (Finset.mem_filter.mp (privEquiv i₁ ⟨j₁.1 - 1, by omega⟩).2).1).2
        (hval.symm ▸ (Finset.mem_filter.mp (vMap i₂).2).2)).elim
    · rw [dite_eq_right hj₁, dite_eq_right hj₂] at hval
      set u₁ := privEquiv i₁ ⟨j₁.1 - 1, by omega⟩
      set u₂ := privEquiv i₂ ⟨j₂.1 - 1, by omega⟩
      have hi₁₂ : i₁ = i₂ := hW₁_uniq u₁.1 (Finset.mem_filter.mp u₁.2).1 i₁ i₂
        (Finset.mem_filter.mp u₁.2).2 (hval.symm ▸ (Finset.mem_filter.mp u₂.2).2)
      subst hi₁₂
      have hj₁_pos : 1 ≤ j₁.1 := Nat.pos_of_ne_zero hj₁
      have hj₂_pos : 1 ≤ j₂.1 := Nat.pos_of_ne_zero hj₂
      have hj_val : j₁.1 - 1 = j₂.1 - 1 :=
        congrArg Fin.val ((privEquiv i₁).injective (Subtype.ext hval))
      have hj_eq : j₁ = j₂ := Fin.ext (by omega)
      exact Prod.ext rfl hj_eq
  have : Finite V(H) := hV.to_subtype
  let _ : Fintype V(H) := Fintype.ofFinite V(H)
  have hcard_VH : Fintype.card V(H) = Fintype.card (Fin m × Fin (r - 1)) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hord, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  let gEquiv : (Fin m × Fin (r - 1)) ≃ V(H) :=
    Equiv.ofBijective gFun ((Fintype.bijective_iff_injective_and_card gFun).mpr
      ⟨hg_inj, hcard_VH.symm⟩)
  set C := (looseCycleUniform r m hr hm).toHypergraph
  let vEquiv : V(H) ≃ V(C) :=
    gEquiv.symm.trans ⟨fun x ↦ ⟨x, by simp [C]⟩, fun x ↦ x.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hmap_edge : ∀ i : Fin m,
      Hypergraph.mapSet vEquiv ((eMapM i : E₀) : Set V) = (cycleEdge r m hr hm i : Set _) := by
    intro i; ext w
    have hwV : w ∈ V(C) := by simp [C]
    have hmem_lhs : w ∈ Hypergraph.mapSet vEquiv ((eMapM i : E₀) : Set V) ↔
        (gFun w : V) ∈ ((eMapM i : E₀) : Set V) := by
      have h := Hypergraph.val_mem_mapSet_iff vEquiv (vEquiv.symm ⟨w, hwV⟩)
        (s := ((eMapM i : E₀) : Set V))
      rw [vEquiv.apply_symm_apply] at h; exact h
    rw [hmem_lhs, Finset.mem_coe, mem_cycleEdge_iff]
    rcases w with ⟨i', j'⟩; dsimp [gFun]; split_ifs with hj'0
    · have hj'eq : j' = ⟨0, by omega⟩ := Fin.ext hj'0
      rw [hj'eq]
      have hv_in : ((vMap i' : W₂) : V) ∈ ((eMapM i : E₀) : Set V) ↔ vMap i' ∈ vertsOf (eMapM i) :=
        ⟨fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, fun h ↦ (Finset.mem_filter.mp h).2⟩
      rw [hv_in]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases eq_or_eq_pickOther (vertsOf (eMapM i)) (vMap i) (hvertsOf_card _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (step^[i.1] p₀).2⟩) h with h1 | h2
        · exact Or.inr (hvMap_inj h1)
        · exact Or.inl (Prod.ext (hvMap_inj (h2.trans (hrev_eq_nxt i))) rfl)
      · rcases h with hhead | hi'
        · have hi'eq : i' = nextCycleIdx hm i := (Prod.mk.inj hhead).1
          rw [hi'eq, ← hrev_eq_nxt i]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rev (step^[i.1] p₀)).2⟩
        · rw [hi']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (step^[i.1] p₀).2⟩
    · set u := privEquiv i' ⟨j'.1 - 1, by omega⟩
      exact ⟨fun h ↦ Or.inr (hW₁_uniq u.1 (Finset.mem_filter.mp u.2).1 i' i
          (Finset.mem_filter.mp u.2).2 h),
        fun h ↦ h.elim (fun hhead ↦ (hj'0 (congrArg (fun p : _ × Fin _ ↦ p.2.1) hhead)).elim)
          fun hi' ↦ hi' ▸ (Finset.mem_filter.mp u.2).2⟩
  have heMapM_bijective : Function.Bijective eMapM :=
    (Fintype.bijective_iff_injective_and_card eMapM).mpr
      ⟨heMapM_inj, by rw [Fintype.card_fin, Fintype.card_coe, hE₀_card]⟩
  refine ⟨⟨vEquiv, ?_⟩⟩
  ext s
  change s ∈ Hypergraph.mapSet vEquiv '' E(H) ↔ s ∈ E((looseCycleUniform r m hr hm).toHypergraph)
  simp only [Set.mem_image, TauCeti.UniformHypergraph.toHypergraph_edgeSet,
    edges_looseCycleUniform, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, heE, rfl⟩
    obtain ⟨i, hi⟩ := heMapM_bijective.2 ⟨e, hEfin.mem_toFinset.mpr heE⟩
    exact ⟨cycleEdge r m hr hm i, ⟨i, rfl⟩,
      (hmap_edge i).symm.trans (congrArg _ (congrArg Subtype.val hi))⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨((eMapM i : E₀) : Set V), hEfin.mem_toFinset.mp (eMapM i).2, hmap_edge i⟩

private lemma coeff_pow_X_pow_sub_one_eq_zero_of_not_dvd {a k d : ℕ} (hd : ¬ a ∣ d) :
    ((X ^ a - 1 : ℤ[X]) ^ k).coeff d = 0 := by
  induction k generalizing d with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs with h
    · exact (hd (h.symm ▸ dvd_zero a)).elim
    · rfl
  | succ k ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub, ih hd, sub_zero, coeff_mul_X_pow']
    split_ifs with hle
    · refine ih fun hdv ↦ hd ?_
      have : d = d - a + a := (Nat.sub_add_cancel hle).symm
      exact this ▸ dvd_add hdv (dvd_refl a)
    · rfl

/-- For all `3 ≤ r` and `3 ≤ m`, the $r$-uniform loose hypercycle $\mathcal{C}_m^r$
(`looseCycleUniform r m hr hm`) is $r$-$\chi$-unique (`IsUniformPUnique r chromaticPoly`). -/
theorem isUniformPUnique_looseCycleUniform (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    IsUniformPUnique r chromaticPoly (looseCycleUniform r m hr hm).toHypergraph := by
  classical
  set C := (looseCycleUniform r m hr hm).toHypergraph
  have hVC : V(C).Finite := Set.toFinite _
  have huC : C.IsUniform r := (looseCycleUniform r m hr hm).isUniform_toHypergraph
  refine ⟨hVC, huC, fun {W} H₁ hV₁ hu₁ heq ↦ ?_⟩
  have hordC : V(C).ncard = m * (r - 1) := order_looseCycleUniform r m hr hm
  have hszC : C.size = m := size_looseCycleUniform r m hr hm
  have hr_le_ord : r ≤ m * (r - 1) := by
    have : 1 * r ≤ 3 * (r - 1) := by omega
    have : 3 * (r - 1) ≤ m * (r - 1) := Nat.mul_le_mul_right _ hm
    omega
  have hord₁ : V(H₁).ncard = m * (r - 1) := by
    rw [← natDegree_chromaticPoly_of_isUniform hV₁ hu₁ (by omega), heq,
      natDegree_chromaticPoly_of_isUniform hVC huC (by omega), hordC]
  have hsz₁ : H₁.size = m := by
    have hc₁ := coeff_chromaticPoly_order_sub_pred_eq_neg_size hV₁ hu₁ (by omega)
      (hord₁ ▸ hr_le_ord)
    have hcC := coeff_chromaticPoly_order_sub_pred_eq_neg_size hVC huC (by omega)
      (hordC ▸ hr_le_ord)
    rw [heq, hord₁, ← hordC, hcC, hszC] at hc₁
    omega
  have hpoly₁ : chromaticPoly.evalPoly H₁ =
      (X ^ (r - 1) - 1) ^ m + (-1 : ℤ[X]) ^ m * (X - 1) :=
    heq.trans (chromaticPoly_looseCycleUniform r m hr hm)
  have hndvd1 : ¬ (r - 1) ∣ 1 := fun hd ↦ by
    have := Nat.le_of_dvd Nat.one_pos hd; omega
  have hcoeff1_ne : (chromaticPoly.evalPoly H₁).coeff 1 ≠ 0 := by
    rw [hpoly₁, coeff_add, coeff_pow_X_pow_sub_one_eq_zero_of_not_dvd hndvd1, zero_add,
      mul_sub, mul_one, coeff_sub]
    have hX1 : ((-1 : ℤ[X]) ^ m * X).coeff 1 = (-1 : ℤ) ^ m := by
      simpa using coeff_neg_one_pow_mul_X_pow m 1 1
    have h11 : ((-1 : ℤ[X]) ^ m).coeff 1 = 0 := by
      simpa using coeff_neg_one_pow_mul_X_pow m 0 1
    rw [hX1, h11, sub_zero]
    exact pow_ne_zero m (by norm_num)
  have hconn₁ : H₁.IsConnected :=
    isConnected_of_coeff_one_ne_zero hV₁ (by omega) hcoeff1_ne
  have hexE₁ : cycleExcess H₁ r E(H₁) = 1 := by
    have hc := componentCount_add_mul_eq_order_add_cycleExcess hV₁ hu₁ Set.Subset.rfl
    rw [H₁.spanningSub_edgeSet_self,
      (Hypergraph.isConnected_iff_componentCount_eq_one H₁).mp hconn₁,
      ← Hypergraph.size_def, hsz₁, hord₁] at hc
    omega
  have hexS₁ : ∀ S, S ⊂ E(H₁) → cycleExcess H₁ r S = 0 := by
    set hE₁fin := H₁.finite_edgeSet_of_finite_vertexSet hV₁
    set P₁ := hE₁fin.powerset.toFinset
    have hpow₁ := pow_X_pow_sub_one_eq_sum_powerset hV₁ (a := r - 1) hsz₁
    have hdiff_sum : (∑ S ∈ P₁,
          if cycleExcess H₁ r S = 1 then
            (-1 : ℤ[X]) ^ S.ncard * X ^ ((m - S.ncard) * (r - 1))
          else 0) * (X - 1) = (-1 : ℤ[X]) ^ m * (X - 1) := by
      have hsub_eq : chromaticPoly.evalPoly H₁ - (X ^ (r - 1) - 1) ^ m =
          (-1 : ℤ[X]) ^ m * (X - 1) := by rw [hpoly₁]; ring
      rw [← hsub_eq, chromaticPoly_eq_sum_powerset hV₁, hpow₁, ← Finset.sum_sub_distrib,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun S hSP ↦ ?_
      have hSE : S ⊆ E(H₁) := hE₁fin.powerset.mem_toFinset.mp hSP
      have hle_m : S.ncard ≤ m := (Set.ncard_le_ncard hSE hE₁fin).trans_eq hsz₁
      have hex_le1 : cycleExcess H₁ r S ≤ 1 :=
        hexE₁ ▸ cycleExcess_mono hV₁ hu₁ hSE Set.Subset.rfl
      have hcomp := componentCount_add_mul_eq_order_add_cycleExcess hV₁ hu₁ hSE
      rw [hord₁] at hcomp
      have hmul : (m - S.ncard) * (r - 1) + S.ncard * (r - 1) = m * (r - 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hle_m]
      rcases (by omega : cycleExcess H₁ r S = 0 ∨ cycleExcess H₁ r S = 1) with h0 | h1
      · have hc0 : (H₁.spanningSub S).componentCount = (m - S.ncard) * (r - 1) := by omega
        rw [ite_eq_right (by omega), zero_mul, hc0, sub_self]
      · have hc1 : (H₁.spanningSub S).componentCount = (m - S.ncard) * (r - 1) + 1 := by omega
        rw [ite_eq_left h1, hc1, pow_succ]; ring
    have hX_ne : (X - 1 : ℤ[X]) ≠ 0 := by
      simpa using Polynomial.X_sub_C_ne_zero (1 : ℤ)
    have hsum_eq := mul_right_cancel₀ hX_ne hdiff_sum
    intro S₀ hS₀_ssub
    have hS₀E : S₀ ⊆ E(H₁) := hS₀_ssub.subset
    have hex_le1 : cycleExcess H₁ r S₀ ≤ 1 :=
      hexE₁ ▸ cycleExcess_mono hV₁ hu₁ hS₀E Set.Subset.rfl
    by_contra hne0
    have hex1 : cycleExcess H₁ r S₀ = 1 := by omega
    set k := S₀.ncard
    have hk_lt : k < m := by
      have hle : k ≤ m := (Set.ncard_le_ncard hS₀E hE₁fin).trans_eq hsz₁
      refine lt_of_le_of_ne hle fun heq_km ↦ hS₀_ssub.ne ?_
      change S₀.ncard = m at heq_km
      exact Set.eq_of_subset_of_ncard_le hS₀E (by rw [← Hypergraph.size_def, hsz₁, heq_km]) hE₁fin
    set d := (m - k) * (r - 1)
    have hd_pos : 0 < d := Nat.mul_pos (by omega) (by omega)
    have hrhs0 : ((-1 : ℤ[X]) ^ m).coeff d = 0 := by
      simpa [hd_pos.ne'] using coeff_neg_one_pow_mul_X_pow m 0 d
    have hlhs := congrArg (fun p : ℤ[X] ↦ p.coeff d) hsum_eq
    rw [hrhs0, finsetSum_coeff] at hlhs
    have hterm : ∀ S ∈ P₁,
        (if cycleExcess H₁ r S = 1 then
          (-1 : ℤ[X]) ^ S.ncard * X ^ ((m - S.ncard) * (r - 1)) else 0).coeff d =
          if cycleExcess H₁ r S = 1 ∧ S.ncard = k then (-1 : ℤ) ^ k else 0 := by
      intro S hSP
      have hSE : S ⊆ E(H₁) := hE₁fin.powerset.mem_toFinset.mp hSP
      have hle_m : S.ncard ≤ m := (Set.ncard_le_ncard hSE hE₁fin).trans_eq hsz₁
      by_cases hx1 : cycleExcess H₁ r S = 1
      · rw [ite_eq_left hx1, coeff_neg_one_pow_mul_X_pow]
        by_cases hSk : S.ncard = k
        · rw [hSk, ite_eq_left rfl, ite_eq_left ⟨hx1, rfl⟩]
        · have hd_ne : (m - S.ncard) * (r - 1) ≠ d := fun hd_eq ↦ hSk <| by
            have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < r - 1) hd_eq
            omega
          rw [ite_eq_right hd_ne.symm, ite_eq_right (fun h ↦ hSk h.2)]
      · rw [ite_eq_right hx1, coeff_zero, ite_eq_right (fun h ↦ hx1 h.1)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hlhs
    have hcard_pos : 0 < #(P₁.filter fun S ↦ cycleExcess H₁ r S = 1 ∧ S.ncard = k) :=
      Finset.card_pos.mpr ⟨S₀, Finset.mem_filter.mpr
        ⟨hE₁fin.powerset.mem_toFinset.mpr hS₀E, hex1, rfl⟩⟩
    rcases mul_eq_zero.mp hlhs with hcard0 | hpow0
    · exact (Nat.cast_ne_zero.mpr hcard_pos.ne') hcard0
    · exact pow_ne_zero k (by norm_num) hpow0
  exact iso_looseCycleUniform_of_size_order_excess hr hm hV₁ hu₁ hord₁ hsz₁ hexE₁ hexS₁

/-- For all `3 ≤ r` and `3 ≤ m`, `(looseCycleFin r m hr hm).toHypergraph` on `Fin (m * (r - 1))`
is $r$-$\chi$-unique. -/
theorem isUniformPUnique_looseCycleFin (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    IsUniformPUnique r chromaticPoly (looseCycleFin r m hr hm).toHypergraph :=
  IsUniformPUnique.of_iso (uniformIsoToHypergraphIso (isoLooseCycleUniformFin r m hr hm))
    (isUniformPUnique_looseCycleUniform r m hr hm)

end UniformUniqueness

end Papers.arxiv_1712_07357
