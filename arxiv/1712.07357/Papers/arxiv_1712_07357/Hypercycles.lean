module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Makowsky, R. X. Zhang, "On P-unique
   hypergraphs", arXiv:1712.07357, https://arxiv.org/abs/1712.07357. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1712_07357.LooseCycles

/-!
# Connected Sperner Co-Chromatic Mates of Loose Hypercycles (Proposition 2(i), Negative Direction)

This module constructs the connected loopless Sperner co-chromatic mate `looseCycleMate` of size
$m + 1$ for the canonical $r$-uniform loose hypercycle $\mathcal{C}_m^r$ (`3 ≤ r`, `3 ≤ m`) and
proves the negative half of Proposition 2(i) of J. A. Makowsky and R. X. Zhang, *On $P$-unique
hypergraphs* (`arXiv:1712.07357v1`, Section 1.2) under standard Lean axioms: for all $r \ge 3$ and
$m \ge 3$, $\mathcal{C}_m^r$ is neither $\chi$-unique nor Sperner $\chi$-unique
(`not_isPUnique_looseCycleUniform`, `not_isPUnique_looseCycleFin`,
`not_isSpernerPUnique_looseCycleUniform`).

## Main declarations

- `Papers.arxiv_1712_07357.mateAltEdge`, `mateBigEdge`, `looseCycleMateEdges`, `looseCycleMate`,
  `isSperner_looseCycleMate`, `isConnected_looseCycleMate`, `chromaticPoly_looseCycleMate`:
  connected loopless Sperner hypergraph of size $m + 1$ with the same chromatic polynomial as
  $\mathcal{C}_m^r$.
- `Papers.arxiv_1712_07357.not_iso_looseCycleMate_looseCycleUniform`,
  `not_isSpernerPUnique_looseCycleUniform`, `not_isPUnique_looseCycleUniform`,
  `not_isPUnique_looseCycleFin`: refutation of unrestricted and Sperner $\chi$-uniqueness of
  $\mathcal{C}_m^r$ for all $r, m \ge 3$.

## Source correspondence

- `Zhang-paper.tex` (`arXiv:1712.07357v1`):
  - Section 1.2, Proposition 2(i) (lines 208–211): `looseCycleMate`,
    `chromaticPoly_looseCycleMate`, `not_isPUnique_looseCycleUniform`,
    `not_isPUnique_looseCycleFin`, `not_isSpernerPUnique_looseCycleUniform`.
-/

@[expose] public section

open scoped Finset Hypergraph Polynomial
open Polynomial

namespace Papers.arxiv_1712_07357

/-! ### 1. Connected Sperner Co-Chromatic Mate and Non-$\chi$-Uniqueness of $\mathcal{C}_m^r$ -/

section SpernerMate

/-- Auxiliary $r$-vertex hyperedge $\{(0, j) \mid j\} \cup \{(1, 1)\}$ used in `looseCycleMate`. -/
def mateAltEdge (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) : Finset (Fin m × Fin (r - 1)) :=
  insert (⟨1, by omega⟩, ⟨1, by omega⟩)
    (Finset.univ.map ⟨fun j : Fin (r - 1) ↦ (⟨0, by omega⟩, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩)

/-- Auxiliary $(r + 1)$-vertex hyperedge `insert (0, 1) (cycleEdge r m hr hm 1)` used in
`looseCycleMate`. -/
def mateBigEdge (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) : Finset (Fin m × Fin (r - 1)) :=
  insert (⟨0, by omega⟩, ⟨1, by omega⟩) (cycleEdge r m hr hm ⟨1, by omega⟩)

/-- Finset of the `m + 1` hyperedges of `looseCycleMate r m hr hm`. -/
def looseCycleMateEdges (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    Finset (Finset (Fin m × Fin (r - 1))) :=
  insert (mateAltEdge r m hr hm)
    (insert (mateBigEdge r m hr hm)
      ((Finset.univ.erase ⟨1, by omega⟩).image (cycleEdge r m hr hm)))

/-- Connected loopless Sperner co-chromatic mate of $\mathcal{C}_m^r$ (`3 ≤ r`, `3 ≤ m`) on
`Fin m × Fin (r - 1)` of size `m + 1`, obtained by replacing `e₁` with `mateAltEdge` (size `r`)
and `mateBigEdge` (size `r + 1`). -/
def looseCycleMate (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    Hypergraph (Fin m × Fin (r - 1)) where
  vertexSet := Set.univ
  edgeSet := {e | ∃ f ∈ looseCycleMateEdges r m hr hm, (f : Set _) = e}
  subset_vertexSet_of_mem_edgeSet' _ _ _ _ := Set.mem_univ _

/-- Definitional unfolding of `V(looseCycleMate r m hr hm)`. -/
@[simp, grind =]
theorem vertexSet_looseCycleMate (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    V(looseCycleMate r m hr hm) = Set.univ := rfl

private lemma mem_mateAltEdge_iff {r m : ℕ} {hr : 3 ≤ r} {hm : 3 ≤ m}
    {v : Fin m × Fin (r - 1)} :
    v ∈ mateAltEdge r m hr hm ↔
      v = (⟨1, by omega⟩, ⟨1, by omega⟩) ∨ v.1 = ⟨0, by omega⟩ := by
  simp only [mateAltEdge, Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and]
  exact or_congr Iff.rfl ⟨fun ⟨_, hj⟩ ↦ (congrArg Prod.fst hj).symm,
    fun hv ↦ ⟨v.2, Prod.ext hv.symm rfl⟩⟩

private lemma card_mateAltEdge (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    #(mateAltEdge r m hr hm) = r := by
  rw [mateAltEdge, Finset.card_insert_of_notMem, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]
  · omega
  · rw [Finset.mem_map]; rintro ⟨_, _, hj⟩
    have := congrArg (fun p : Fin m × Fin (r - 1) ↦ p.1.1) hj; simp at this

private lemma nextCycleIdx_zero {m : ℕ} (hm : 3 ≤ m) :
    nextCycleIdx hm ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
  rw [nextCycleIdx_def]; ext; dsimp; exact Nat.mod_eq_of_lt (by omega)

private lemma nextCycleIdx_one {m : ℕ} (hm : 3 ≤ m) :
    nextCycleIdx hm ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
  rw [nextCycleIdx_def]; ext; dsimp; exact Nat.mod_eq_of_lt (by omega)

private lemma card_mateBigEdge (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    #(mateBigEdge r m hr hm) = r + 1 := by
  rw [mateBigEdge, Finset.card_insert_of_notMem, card_cycleEdge]
  rw [mem_cycleEdge_iff, nextCycleIdx_one hm]
  rintro (h | h)
  · have := congrArg (fun p : Fin m × Fin (r - 1) ↦ p.1.1) h; simp at this
  · have := congrArg Fin.val h; simp at this

private lemma card_looseCycleMateEdges (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    #(looseCycleMateEdges r m hr hm) = m + 1 := by
  set rest := (Finset.univ.erase (⟨1, by omega⟩ : Fin m)).image (cycleEdge r m hr hm)
  have hrest_card : #rest = m - 1 := by
    rw [Finset.card_image_of_injective _ (cycleEdge_injective r m hr hm),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hbig_not_rest : mateBigEdge r m hr hm ∉ rest := by
    rw [Finset.mem_image]; rintro ⟨i, -, hEq⟩
    have hc := congrArg Finset.card hEq
    rw [card_cycleEdge, card_mateBigEdge] at hc; omega
  have halt_ne_big : mateAltEdge r m hr hm ≠ mateBigEdge r m hr hm := fun hEq ↦ by
    have hc := congrArg Finset.card hEq
    rw [card_mateAltEdge, card_mateBigEdge] at hc; omega
  have halt_not_rest : mateAltEdge r m hr hm ∉ rest := by
    rw [Finset.mem_image]; rintro ⟨i, -, hEq⟩
    have h01 : ((⟨0, by omega⟩, ⟨1, by omega⟩) : Fin m × Fin (r - 1)) ∈ cycleEdge r m hr hm i := by
      rw [hEq, mem_mateAltEdge_iff]; exact Or.inr rfl
    have hi0 : i = ⟨0, by omega⟩ := by
      rcases mem_cycleEdge_iff.mp h01 with hhead | hfst
      · have := congrArg (fun p : Fin m × Fin (r - 1) ↦ p.2.1) hhead; simp at this
      · exact hfst.symm
    rw [hi0] at hEq
    have h11 : ((⟨1, by omega⟩, ⟨1, by omega⟩) : Fin m × Fin (r - 1)) ∈
        cycleEdge r m hr hm ⟨0, by omega⟩ := by
      rw [hEq, mem_mateAltEdge_iff]; exact Or.inl rfl
    rcases mem_cycleEdge_iff.mp h11 with hhead | hfst
    · have := congrArg (fun p : Fin m × Fin (r - 1) ↦ p.2.1) hhead; simp at this
    · have := congrArg Fin.val hfst; simp at this
  have halt_not_ins : mateAltEdge r m hr hm ∉ insert (mateBigEdge r m hr hm) rest := by
    rw [Finset.mem_insert, not_or]; exact ⟨halt_ne_big, halt_not_rest⟩
  rw [looseCycleMateEdges, Finset.card_insert_of_notMem halt_not_ins,
    Finset.card_insert_of_notMem hbig_not_rest, hrest_card]
  omega

/-- `looseCycleMate r m hr hm` has `m + 1` hyperedges. -/
@[simp]
theorem size_looseCycleMate (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    (looseCycleMate r m hr hm).size = m + 1 := by
  have heq : E(looseCycleMate r m hr hm) =
      (((looseCycleMateEdges r m hr hm).image
        (fun f : Finset (Fin m × Fin (r - 1)) ↦ (f : Set (Fin m × Fin (r - 1))))) :
        Set (Set (Fin m × Fin (r - 1)))) := by
    ext e; simp [looseCycleMate]
  rw [Hypergraph.size_def, heq, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ Finset.coe_injective, card_looseCycleMateEdges]

/-- `looseCycleMate r m hr hm` is not isomorphic to `(looseCycleUniform r m hr hm).toHypergraph`. -/
theorem not_iso_looseCycleMate_looseCycleUniform (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    ¬ Nonempty ((looseCycleMate r m hr hm).Iso (looseCycleUniform r m hr hm).toHypergraph) := by
  rintro ⟨φ⟩
  have hsz := φ.size_eq
  rw [size_looseCycleMate, size_looseCycleUniform] at hsz
  omega

/-- Every hyperedge of `looseCycleMate r m hr hm` has cardinality at least `2`. -/
theorem two_le_ncard_of_mem_looseCycleMate (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m)
    {e : Set (Fin m × Fin (r - 1))} (he : e ∈ E(looseCycleMate r m hr hm)) :
    2 ≤ e.ncard := by
  obtain ⟨f, hf, rfl⟩ := he
  rw [Set.ncard_coe_finset]
  simp only [looseCycleMateEdges, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
    Finset.mem_univ, and_true] at hf
  rcases hf with rfl | rfl | ⟨i, -, rfl⟩
  · rw [card_mateAltEdge]; omega
  · rw [card_mateBigEdge]; omega
  · rw [card_cycleEdge]; omega

/-- The hyperedge family of `looseCycleMate r m hr hm` is an antichain under `⊆` (Sperner). -/
theorem isAntichain_looseCycleMate (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    IsAntichain (· ⊆ ·) E(looseCycleMate r m hr hm) := by
  rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ hne hsub
  have hf_ne : f₁ ≠ f₂ := fun h ↦ hne (congrArg _ h)
  have hf_sub : f₁ ⊆ f₂ := Finset.coe_subset.mp hsub
  have hf₁_ge_r : r ≤ #f₁ := by
    simp only [looseCycleMateEdges, Finset.mem_insert, Finset.mem_image] at hf₁
    rcases hf₁ with rfl | rfl | ⟨i, -, rfl⟩
    · rw [card_mateAltEdge]
    · rw [card_mateBigEdge]; omega
    · rw [card_cycleEdge]
  simp only [looseCycleMateEdges, Finset.mem_insert, Finset.mem_image] at hf₂
  rcases hf₂ with rfl | rfl | ⟨j, -, rfl⟩
  · exact hf_ne (Finset.eq_of_subset_of_card_le hf_sub (by rw [card_mateAltEdge]; exact hf₁_ge_r))
  · simp only [looseCycleMateEdges, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true] at hf₁
    rcases hf₁ with rfl | rfl | ⟨i, hi1, rfl⟩
    · have h00 : ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin (r - 1)) ∈
          mateBigEdge r m hr hm :=
        hf_sub (mem_mateAltEdge_iff.mpr (Or.inr rfl))
      simp only [mateBigEdge, Finset.mem_insert, mem_cycleEdge_iff, nextCycleIdx_one hm] at h00
      rcases h00 with h | h | h
      · have := congrArg (fun p : Fin m × Fin (r - 1) ↦ p.2.1) h; simp at this
      · have := congrArg (fun p : Fin m × Fin (r - 1) ↦ p.1.1) h; simp at this
      · have := congrArg Fin.val h; simp at this
    · exact hf_ne rfl
    · by_cases hi0 : i = ⟨0, by omega⟩
      · rw [hi0] at hf_sub
        have h00 : ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin (r - 1)) ∈
            mateBigEdge r m hr hm :=
          hf_sub (mem_cycleEdge_iff.mpr (Or.inr rfl))
        simp only [mateBigEdge, Finset.mem_insert, mem_cycleEdge_iff, nextCycleIdx_one hm] at h00
        rcases h00 with h | h | h
        · have := congrArg (fun p : Fin m × Fin (r - 1) ↦ p.2.1) h; simp at this
        · have := congrArg (fun p : Fin m × Fin (r - 1) ↦ p.1.1) h; simp at this
        · have := congrArg Fin.val h; simp at this
      · have hi_mem : ((i, ⟨1, by omega⟩) : Fin m × Fin (r - 1)) ∈ mateBigEdge r m hr hm :=
          hf_sub (mem_cycleEdge_iff.mpr (Or.inr rfl))
        simp only [mateBigEdge, Finset.mem_insert, mem_cycleEdge_iff, nextCycleIdx_one hm] at hi_mem
        rcases hi_mem with h | h | h
        · exact hi0 (congrArg Prod.fst h)
        · have := congrArg (fun p : Fin m × Fin (r - 1) ↦ p.2.1) h; simp at this
        · exact hi1 h
  · exact hf_ne (Finset.eq_of_subset_of_card_le hf_sub (by rw [card_cycleEdge]; exact hf₁_ge_r))

/-- Connectedness of `looseCycleMate r m hr hm`. -/
theorem isConnected_looseCycleMate (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    (looseCycleMate r m hr hm).IsConnected := by
  set M := looseCycleMate r m hr hm
  let z0 : Fin (r - 1) := ⟨0, by omega⟩
  let u0 : Fin m × Fin (r - 1) := (⟨0, by omega⟩, z0)
  have haltE : (mateAltEdge r m hr hm : Set _) ∈ E(M) :=
    ⟨_, Finset.mem_insert_self _ _, rfl⟩
  have hbigE : (mateBigEdge r m hr hm : Set _) ∈ E(M) :=
    ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl⟩
  have hcycE : ∀ i : Fin m, i ≠ ⟨1, by omega⟩ → (cycleEdge r m hr hm i : Set _) ∈ E(M) :=
    fun i hi ↦ ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩)), rfl⟩
  have h11 : M.VertReachable u0 (⟨1, by omega⟩, ⟨1, by omega⟩) :=
    Hypergraph.VertReachable.of_mem_edgeSet haltE
      (Finset.mem_coe.mpr (mem_mateAltEdge_iff.mpr (Or.inr rfl)))
      (Finset.mem_coe.mpr (mem_mateAltEdge_iff.mpr (Or.inl rfl)))
  have h20 : M.VertReachable u0 (⟨2, by omega⟩, z0) :=
    h11.trans <| Hypergraph.VertReachable.of_mem_edgeSet hbigE
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (mem_cycleEdge_iff.mpr (Or.inr rfl))))
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (mem_cycleEdge_iff.mpr (Or.inl (Prod.ext (nextCycleIdx_one hm).symm rfl)))))
  have hreach_ge2 : ∀ k : ℕ, 2 ≤ k → ∀ (hkm : k < m), M.VertReachable u0 (⟨k, hkm⟩, z0) := by
    intro k hk2
    induction k, hk2 using Nat.le_induction with
    | base => intro _; exact h20
    | succ k _ ih =>
      intro hkm
      have hk_lt : k < m := by omega
      have hnxt : nextCycleIdx hm ⟨k, hk_lt⟩ = ⟨k + 1, hkm⟩ := by
        rw [nextCycleIdx_def]; ext; dsimp; exact Nat.mod_eq_of_lt hkm
      exact (ih hk_lt).trans <| hnxt ▸ Hypergraph.VertReachable.of_mem_edgeSet
        (hcycE ⟨k, hk_lt⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega))
        (Finset.mem_coe.mpr (mem_cycleEdge_iff.mpr (Or.inr rfl)))
        (Finset.mem_coe.mpr (mem_cycleEdge_iff.mpr (Or.inl rfl)))
  have hreach_all : ∀ v : Fin m × Fin (r - 1), M.VertReachable u0 v := fun ⟨i, j⟩ ↦ by
    by_cases hi0 : i = ⟨0, by omega⟩
    · rw [hi0]
      exact Hypergraph.VertReachable.of_mem_edgeSet haltE
        (Finset.mem_coe.mpr (mem_mateAltEdge_iff.mpr (Or.inr rfl)))
        (Finset.mem_coe.mpr (mem_mateAltEdge_iff.mpr (Or.inr rfl)))
    · by_cases hi1 : i = ⟨1, by omega⟩
      · rw [hi1]
        exact h11.trans <| Hypergraph.VertReachable.of_mem_edgeSet hbigE
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (mem_cycleEdge_iff.mpr (Or.inr rfl))))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (mem_cycleEdge_iff.mpr (Or.inr rfl))))
      · have hi2 : 2 ≤ i.1 := by
          have h0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
          have h1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
          omega
        exact (hreach_ge2 i.1 hi2 i.2).trans <|
          Hypergraph.VertReachable.of_mem_edgeSet (hcycE i hi1)
            (Finset.mem_coe.mpr (mem_cycleEdge_iff.mpr (Or.inr rfl)))
            (Finset.mem_coe.mpr (mem_cycleEdge_iff.mpr (Or.inr rfl)))
  exact ⟨⟨u0, Set.mem_univ u0⟩, fun u _ v _ ↦ (hreach_all u).symm.trans (hreach_all v)⟩

private lemma not_nonMono_iff {α β : Type*} {F : Finset α} {u₀ : α} (hu₀ : u₀ ∈ F) {c : α → β} :
    ¬ (∃ x ∈ F, ∃ y ∈ F, c x ≠ c y) ↔ ∀ x ∈ F, c x = c u₀ := by
  constructor
  · intro h x hx; by_contra hne; exact h ⟨x, hx, u₀, hu₀, hne⟩
  · rintro hall ⟨x, hx, y, hy, hne⟩; exact hne ((hall x hx).trans (hall y hy).symm)

private def mateSwapFwd {r m k : ℕ} (hr : 3 ≤ r) (hm : 3 ≤ m)
    (c : Fin m × Fin (r - 1) → Fin k) (v : Fin m × Fin (r - 1)) : Fin k :=
  if v.1 = ⟨0, by omega⟩ ∧ v.2 ≠ ⟨0, by omega⟩ then c (⟨0, by omega⟩, ⟨0, by omega⟩)
  else if v = (⟨1, by omega⟩, ⟨0, by omega⟩) then
    Equiv.swap (c (⟨0, by omega⟩, ⟨0, by omega⟩)) (c (⟨2, by omega⟩, ⟨0, by omega⟩))
      (c (⟨0, by omega⟩, ⟨1, by omega⟩))
  else if v = (⟨1, by omega⟩, ⟨1, by omega⟩) then c (⟨0, by omega⟩, ⟨0, by omega⟩)
  else if v.1 = ⟨1, by omega⟩ then c (⟨0, by omega⟩, v.2)
  else c v

private def mateSwapBwd {r m k : ℕ} (hr : 3 ≤ r) (hm : 3 ≤ m)
    (d : Fin m × Fin (r - 1) → Fin k) (v : Fin m × Fin (r - 1)) : Fin k :=
  if v = (⟨0, by omega⟩, ⟨1, by omega⟩) then
    Equiv.swap (d (⟨0, by omega⟩, ⟨0, by omega⟩)) (d (⟨2, by omega⟩, ⟨0, by omega⟩))
      (d (⟨1, by omega⟩, ⟨0, by omega⟩))
  else if v.1 = ⟨0, by omega⟩ ∧ v.2 ≠ ⟨0, by omega⟩ then d (⟨1, by omega⟩, v.2)
  else if v.1 = ⟨1, by omega⟩ then d (⟨2, by omega⟩, ⟨0, by omega⟩)
  else d v

/-- `looseCycleMate r m hr hm` and `looseCycleUniform r m hr hm` have the exact same chromatic
polynomial. -/
theorem chromaticPoly_looseCycleMate (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    chromaticPoly.evalPoly (looseCycleMate r m hr hm) =
      chromaticPoly.evalUniform (looseCycleUniform r m hr hm) := by
  classical
  set M := looseCycleMate r m hr hm
  set C := (looseCycleUniform r m hr hm).toHypergraph
  rw [HypergraphPolynomial.evalUniform_def]; symm
  refine eq_chromaticPoly_of_forall_eval_natCast (Set.toFinite _) fun k ↦ ?_
  rw [eval_chromaticPoly_natCast (Set.toFinite _)]; congr 1
  rw [M.chromaticCount_eq_card_isProperColoring rfl k,
    C.chromaticCount_eq_card_isProperColoring
      (looseCycleUniform r m hr hm).toHypergraph_vertexSet k]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : IsEmpty (Fin m × Fin (r - 1) → Fin 0) :=
      ⟨fun f ↦ Fin.elim0 (f (⟨0, by omega⟩, ⟨0, by omega⟩))⟩
    simp
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩
  let j0 : Fin (r - 1) := ⟨0, by omega⟩
  let j1 : Fin (r - 1) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  have hj01 : j0 ≠ j1 := fun h ↦ by have := congrArg Fin.val h; simp [j0, j1] at this
  let e0 := cycleEdge r m hr hm i0
  let e1 := cycleEdge r m hr hm i1
  let e2 := mateAltEdge r m hr hm
  let fb := mateBigEdge r m hr hm
  let nonMono (F : Finset (Fin m × Fin (r - 1))) (c : Fin m × Fin (r - 1) → Fin k) : Prop :=
    ∃ x ∈ F, ∃ y ∈ F, c x ≠ c y
  let Good (c : Fin m × Fin (r - 1) → Fin k) : Prop :=
    ∀ i : Fin m, i ≠ i1 → nonMono (cycleEdge r m hr hm i) c
  have hC_iff : ∀ c, C.IsProperColoring c ↔ Good c ∧ nonMono e1 c := fun c ↦ by
    simp only [Hypergraph.isProperColoring_def, C,
      TauCeti.UniformHypergraph.toHypergraph_edgeSet, edges_looseCycleUniform,
      Finset.mem_image, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨fun i _ ↦ h _ ⟨cycleEdge r m hr hm i, ⟨i, rfl⟩, rfl⟩,
        h _ ⟨e1, ⟨i1, rfl⟩, rfl⟩⟩, ?_⟩
    rintro ⟨hg, h1⟩ _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact if hi : i = i1 then hi ▸ h1 else hg i hi
  have hM_iff : ∀ c, M.IsProperColoring c ↔ Good c ∧ nonMono e2 c ∧ nonMono fb c := fun c ↦ by
    simp only [Hypergraph.isProperColoring_def, M, looseCycleMate, looseCycleMateEdges,
      Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
      Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨fun i hi ↦ h _ ⟨_, Or.inr (Or.inr ⟨i, hi, rfl⟩), rfl⟩,
        h _ ⟨_, Or.inl rfl, rfl⟩, h _ ⟨_, Or.inr (Or.inl rfl), rfl⟩⟩, ?_⟩
    rintro ⟨hg, h2, hfb⟩ _ ⟨f, rfl | rfl | ⟨i, hi, rfl⟩, rfl⟩
    · exact h2
    · exact hfb
    · exact hg i hi
  set GoodSet := Finset.univ.filter Good
  set BadC := GoodSet.filter fun c ↦ ¬ nonMono e1 c
  set BadM := GoodSet.filter fun c ↦ ¬ (nonMono e2 c ∧ nonMono fb c)
  suffices hbad : #BadC = #BadM by
    simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcC : (Finset.univ.filter C.IsProperColoring) = GoodSet.filter (nonMono e1) := by
      ext c; simp [GoodSet, hC_iff]
    have hcM : (Finset.univ.filter M.IsProperColoring) =
        GoodSet.filter (fun c ↦ nonMono e2 c ∧ nonMono fb c) := by
      ext c; simp [GoodSet, hM_iff]
    have hpC : #(GoodSet.filter (nonMono e1)) + #BadC = #GoodSet :=
      Finset.card_filter_add_card_filter_not _
    have hpM : #(GoodSet.filter fun c ↦ nonMono e2 c ∧ nonMono fb c) + #BadM = #GoodSet :=
      Finset.card_filter_add_card_filter_not _
    rw [hcC, hcM]; omega
  have h20_e1 : (i2, j0) ∈ e1 :=
    mem_cycleEdge_iff.mpr (Or.inl (Prod.ext (nextCycleIdx_one hm).symm rfl))
  have h00_e2 : (i0, j0) ∈ e2 := mem_mateAltEdge_iff.mpr (Or.inr rfl)
  have h20_fb : (i2, j0) ∈ fb := Finset.mem_insert_of_mem h20_e1
  have hnot_both : ∀ d, Good d → ¬ nonMono e2 d → ¬ nonMono fb d → False := by
    intro d hgd h2 hfb
    have he2 := (not_nonMono_iff h00_e2).mp h2
    have hfb' := (not_nonMono_iff h20_fb).mp hfb
    have h02 : d (i2, j0) = d (i0, j0) :=
      (hfb' (i0, j1) (Finset.mem_insert_self _ _)).symm.trans
        (he2 (i0, j1) (mem_mateAltEdge_iff.mpr (Or.inr rfl)))
    refine (not_nonMono_iff (u₀ := (i0, j0)) (mem_cycleEdge_iff.mpr (Or.inr rfl))).mpr
      (fun x hx ↦ ?_) (hgd i0 hi01)
    rcases mem_cycleEdge_iff.mp hx with h | h
    · rw [nextCycleIdx_zero hm] at h; rw [h]
      exact (hfb' (i1, j0)
        (Finset.mem_insert_of_mem (mem_cycleEdge_iff.mpr (Or.inr rfl)))).trans h02
    · exact he2 x (mem_mateAltEdge_iff.mpr (Or.inr h))
  set BadC_eq := BadC.filter fun c ↦ c (i0, j1) = c (i2, j0)
  set BadC_ne := BadC.filter fun c ↦ c (i0, j1) ≠ c (i2, j0)
  set BadM_fb := GoodSet.filter fun d ↦ ¬ nonMono fb d
  set BadM_e2 := GoodSet.filter fun d ↦ ¬ nonMono e2 d
  have hBadC_part : #BadC_eq + #BadC_ne = #BadC :=
    Finset.card_filter_add_card_filter_not _
  have hBadM_union : BadM = BadM_e2 ∪ BadM_fb := by
    ext d; simp only [BadM, BadM_e2, BadM_fb, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun ⟨hd, hn⟩ ↦ if h2 : nonMono e2 d then Or.inr ⟨hd, fun hf ↦ hn ⟨h2, hf⟩⟩
        else Or.inl ⟨hd, h2⟩,
      fun h ↦ h.elim (fun ⟨hd, h2⟩ ↦ ⟨hd, fun ⟨h2', _⟩ ↦ h2 h2'⟩)
        (fun ⟨hd, hf⟩ ↦ ⟨hd, fun ⟨_, hf'⟩ ↦ hf hf'⟩)⟩
  have hBadM_disj : Disjoint BadM_e2 BadM_fb := Finset.disjoint_left.mpr fun d hd2 hdf ↦
    hnot_both d (Finset.mem_filter.mp (Finset.mem_filter.mp hd2).1).2
      (Finset.mem_filter.mp hd2).2 (Finset.mem_filter.mp hdf).2
  have hBadC_eq_fb : BadC_eq = BadM_fb := by
    ext c; simp only [BadC_eq, BadC, BadM_fb, Finset.mem_filter]
    dsimp only [nonMono]
    rw [not_nonMono_iff h20_e1, not_nonMono_iff h20_fb]
    refine ⟨fun ⟨⟨hg, he1⟩, h01⟩ ↦ ⟨hg, fun x hx ↦ ?_⟩,
      fun ⟨hg, hfb⟩ ↦ ⟨⟨hg, fun x hx ↦ hfb x (Finset.mem_insert_of_mem hx)⟩,
        hfb (i0, j1) (Finset.mem_insert_self _ _)⟩⟩
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact h01
    · exact he1 x hx1
  suffices hbij_ne : #BadC_ne = #BadM_e2 by
    rw [hBadM_union, Finset.card_union_of_disjoint hBadM_disj, ← hBadC_eq_fb, ← hbij_ne,
      ← hBadC_part]; ring
  have hrest_out : ∀ i : Fin m, i ≠ i0 → i ≠ i1 → ∀ v ∈ cycleEdge r m hr hm i,
      v.1 ≠ i1 ∧ ¬ (v.1 = i0 ∧ v.2 ≠ j0) := by
    intro i hi0 hi1 v hv
    rcases mem_cycleEdge_iff.mp hv with rfl | rfl
    · refine ⟨fun h ↦ hi0 (nextCycleIdx_injective hm (h.trans (nextCycleIdx_zero hm).symm)), ?_⟩
      rintro ⟨_, hj⟩; exact hj rfl
    · exact ⟨fun h ↦ hi1 h, fun ⟨h, _⟩ ↦ hi0 h⟩
  have hfwd_mem : ∀ c ∈ BadC_ne, mateSwapFwd hr hm c ∈ BadM_e2 := by
    intro c hc
    have hcBad : c ∈ BadC := (Finset.mem_filter.mp hc).1
    have h01_ne' : c (i0, j1) ≠ c (i2, j0) := (Finset.mem_filter.mp hc).2
    have hgd : Good c := (Finset.mem_filter.mp (Finset.mem_filter.mp hcBad).1).2
    set c' := mateSwapFwd hr hm c
    have hc'00 : c' (i0, j0) = c (i0, j0) := by simp [c', mateSwapFwd, i0, j0]
    have hc'10_ne : c' (i1, j0) ≠ c (i0, j0) := by
      simp only [c', mateSwapFwd, i0, i1, j0, Fin.mk.injEq, one_ne_zero, false_and, ↓reduceIte]
      intro hsw
      exact h01_ne' ((Equiv.swap (c (i0, j0)) (c (i2, j0))).injective
        (hsw.trans (Equiv.swap_apply_right _ _).symm))
    have hc'_e2 : ¬ nonMono e2 c' := (not_nonMono_iff h00_e2).mpr fun x hx ↦ by
      rw [hc'00]
      rcases mem_mateAltEdge_iff.mp hx with rfl | hx0
      · simp [c', mateSwapFwd, i0, j0]
      · by_cases hj : x.2 = j0
        · have hx_eq : x = (i0, j0) := Prod.ext hx0 hj
          rw [hx_eq]; exact hc'00
        · simp [c', mateSwapFwd, i0, j0, hx0, show x.2 ≠ ⟨0, by omega⟩ from hj]
    have hc'_good : Good c' := fun i hi1 ↦ by
      by_cases hi0 : i = i0
      · rw [hi0]
        exact ⟨(i1, j0), mem_cycleEdge_iff.mpr (Or.inl (Prod.ext (nextCycleIdx_zero hm).symm rfl)),
          (i0, j0), mem_cycleEdge_iff.mpr (Or.inr rfl), hc'00 ▸ hc'10_ne⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := hgd i hi1
        have hcx : c' x = c x := by
          obtain ⟨h1, h2⟩ := hrest_out i hi0 hi1 x hx
          simp [c', mateSwapFwd, show x.1 ≠ ⟨1, by omega⟩ from h1,
            show ¬ (x.1 = ⟨0, by omega⟩ ∧ x.2 ≠ ⟨0, by omega⟩) from h2,
            show x ≠ (⟨1, by omega⟩, ⟨0, by omega⟩) from fun h ↦ h1 (congrArg Prod.fst h),
            show x ≠ (⟨1, by omega⟩, ⟨1, by omega⟩) from fun h ↦ h1 (congrArg Prod.fst h)]
        have hcy : c' y = c y := by
          obtain ⟨h1, h2⟩ := hrest_out i hi0 hi1 y hy
          simp [c', mateSwapFwd, show y.1 ≠ ⟨1, by omega⟩ from h1,
            show ¬ (y.1 = ⟨0, by omega⟩ ∧ y.2 ≠ ⟨0, by omega⟩) from h2,
            show y ≠ (⟨1, by omega⟩, ⟨0, by omega⟩) from fun h ↦ h1 (congrArg Prod.fst h),
            show y ≠ (⟨1, by omega⟩, ⟨1, by omega⟩) from fun h ↦ h1 (congrArg Prod.fst h)]
        exact ⟨x, hx, y, hy, by rwa [hcx, hcy]⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'_good⟩, hc'_e2⟩
  have hbwd_mem : ∀ d ∈ BadM_e2, mateSwapBwd hr hm d ∈ BadC_ne := by
    intro d hd
    have hgd : Good d := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
    have hall2 := (not_nonMono_iff h00_e2).mp (Finset.mem_filter.mp hd).2
    have hd10_ne : d (i1, j0) ≠ d (i0, j0) := fun heq ↦
      (not_nonMono_iff (u₀ := (i0, j0)) (mem_cycleEdge_iff.mpr (Or.inr rfl))).mpr
        (fun x hx ↦ (mem_cycleEdge_iff.mp hx).elim
          (fun h ↦ by rw [nextCycleIdx_zero hm] at h; rwa [h])
          (fun h ↦ hall2 x (mem_mateAltEdge_iff.mpr (Or.inr h))))
        (hgd i0 hi01)
    set c := mateSwapBwd hr hm d
    have hc20 : c (i2, j0) = d (i2, j0) := by simp [c, mateSwapBwd, i2, j0]
    have hc01_ne : c (i0, j1) ≠ d (i2, j0) := by
      simp only [c, mateSwapBwd, i0, i2, j0, j1, ↓reduceIte]
      intro hsw
      exact hd10_ne ((Equiv.swap (d (i0, j0)) (d (i2, j0))).injective
        (hsw.trans (Equiv.swap_apply_left _ _).symm))
    have hc_e1 : ¬ nonMono e1 c := (not_nonMono_iff h20_e1).mpr fun x hx ↦ by
      rw [hc20]
      rcases mem_cycleEdge_iff.mp hx with h | h
      · rw [nextCycleIdx_one hm] at h; rw [h]; exact hc20
      · simp [c, mateSwapBwd, i2, j0, show x.1 = ⟨1, by omega⟩ from h,
          show x ≠ (⟨0, by omega⟩, ⟨1, by omega⟩) from fun hx0 ↦
            by have := congrArg (fun p : Fin m × Fin (r - 1) ↦ p.1.1) hx0; simp [h, i1] at this]
    have hc_good : Good c := fun i hi1 ↦ by
      by_cases hi0 : i = i0
      · rw [hi0]
        have hc10 : c (i1, j0) = d (i2, j0) := by simp [c, mateSwapBwd, i1, i2, j0]
        exact ⟨(i0, j1), mem_cycleEdge_iff.mpr (Or.inr rfl),
          (i1, j0), mem_cycleEdge_iff.mpr (Or.inl (Prod.ext (nextCycleIdx_zero hm).symm rfl)),
          hc10 ▸ hc01_ne⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := hgd i hi1
        have hcx : c x = d x := by
          obtain ⟨h1, h2⟩ := hrest_out i hi0 hi1 x hx
          simp [c, mateSwapBwd, show x.1 ≠ ⟨1, by omega⟩ from h1,
            show ¬ (x.1 = ⟨0, by omega⟩ ∧ x.2 ≠ ⟨0, by omega⟩) from h2,
            show x ≠ (⟨0, by omega⟩, ⟨1, by omega⟩) from fun h ↦ h2 ⟨congrArg Prod.fst h,
              (congrArg Prod.snd h).trans_ne hj01.symm⟩]
        have hcy : c y = d y := by
          obtain ⟨h1, h2⟩ := hrest_out i hi0 hi1 y hy
          simp [c, mateSwapBwd, show y.1 ≠ ⟨1, by omega⟩ from h1,
            show ¬ (y.1 = ⟨0, by omega⟩ ∧ y.2 ≠ ⟨0, by omega⟩) from h2,
            show y ≠ (⟨0, by omega⟩, ⟨1, by omega⟩) from fun h ↦ h2 ⟨congrArg Prod.fst h,
              (congrArg Prod.snd h).trans_ne hj01.symm⟩]
        exact ⟨x, hx, y, hy, by rwa [hcx, hcy]⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_good⟩, hc_e1⟩,
        hc20 ▸ hc01_ne⟩
  have hleft : ∀ c ∈ BadC_ne, mateSwapBwd hr hm (mateSwapFwd hr hm c) = c := by
    intro c hc
    have hall1 := (not_nonMono_iff h20_e1).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
    refine funext fun ⟨i, j⟩ ↦ ?_
    have hf00 : mateSwapFwd hr hm c (i0, j0) = c (i0, j0) := by simp [mateSwapFwd, i0, j0]
    have hf20 : mateSwapFwd hr hm c (i2, j0) = c (i2, j0) := by simp [mateSwapFwd, i2, j0]
    have hf10 : mateSwapFwd hr hm c (i1, j0) =
        Equiv.swap (c (i0, j0)) (c (i2, j0)) (c (i0, j1)) := by
      simp [mateSwapFwd, i0, i1, i2, j0, j1]
    by_cases hij01 : (i, j) = (i0, j1)
    · rw [hij01]
      change (if (i0, j1) = (i0, j1) then
        Equiv.swap (mateSwapFwd hr hm c (i0, j0)) (mateSwapFwd hr hm c (i2, j0))
          (mateSwapFwd hr hm c (i1, j0)) else _) = c (i0, j1)
      rw [ite_eq_left rfl, hf00, hf20, hf10, Equiv.swap_apply_self]
    · by_cases hi0' : i = i0
      · rw [hi0']
        by_cases hj0' : j = j0
        · rw [hj0']; simp [mateSwapBwd, mateSwapFwd, i0, j0]
        · have hj1' : j ≠ j1 := fun h ↦ hij01 (Prod.ext hi0' h)
          simp [mateSwapBwd, mateSwapFwd, i0,
            show j ≠ ⟨0, by omega⟩ from hj0', show j ≠ ⟨1, by omega⟩ from hj1']
      · by_cases hi1' : i = i1
        · rw [hi1']
          have hc1j : c (i1, j) = c (i2, j0) := hall1 (i1, j) (mem_cycleEdge_iff.mpr (Or.inr rfl))
          simp [mateSwapBwd, mateSwapFwd, i1, i2, j0, hc1j]
        · simp [mateSwapBwd, mateSwapFwd,
            show i ≠ ⟨0, by omega⟩ from hi0', show i ≠ ⟨1, by omega⟩ from hi1']
  have hright : ∀ d ∈ BadM_e2, mateSwapFwd hr hm (mateSwapBwd hr hm d) = d := by
    intro d hd
    have hall2 := (not_nonMono_iff h00_e2).mp (Finset.mem_filter.mp hd).2
    refine funext fun ⟨i, j⟩ ↦ ?_
    have hb00 : mateSwapBwd hr hm d (i0, j0) = d (i0, j0) := by simp [mateSwapBwd, i0, j0]
    have hb20 : mateSwapBwd hr hm d (i2, j0) = d (i2, j0) := by simp [mateSwapBwd, i2, j0]
    have hb01 : mateSwapBwd hr hm d (i0, j1) =
        Equiv.swap (d (i0, j0)) (d (i2, j0)) (d (i1, j0)) := by
      simp [mateSwapBwd, i0, i1, i2, j0, j1]
    by_cases hi0' : i = i0
    · rw [hi0']
      by_cases hj0' : j = j0
      · rw [hj0']; simp [mateSwapFwd, mateSwapBwd, i0, j0]
      · have hd0j : d (i0, j) = d (i0, j0) := hall2 (i0, j) (mem_mateAltEdge_iff.mpr (Or.inr rfl))
        simp [mateSwapFwd, mateSwapBwd, i0, j0, show j ≠ ⟨0, by omega⟩ from hj0', hd0j]
    · by_cases hi1' : i = i1
      · rw [hi1']
        by_cases hj0' : j = j0
        · rw [hj0']
          change (if _ then _ else if (i1, j0) = (i1, j0) then
            Equiv.swap (mateSwapBwd hr hm d (i0, j0)) (mateSwapBwd hr hm d (i2, j0))
              (mateSwapBwd hr hm d (i0, j1)) else _) = d (i1, j0)
          simp only [i0, i1, Fin.mk.injEq, one_ne_zero, false_and, ↓reduceIte]
          rw [hb00, hb20, hb01, Equiv.swap_apply_self]
        · by_cases hj1' : j = j1
          · rw [hj1']
            have hd11 : d (i1, j1) = d (i0, j0) :=
              hall2 (i1, j1) (mem_mateAltEdge_iff.mpr (Or.inl rfl))
            simp [mateSwapFwd, mateSwapBwd, i0, i1, j0, j1, hd11]
          · simp [mateSwapFwd, mateSwapBwd, i1,
              show j ≠ ⟨0, by omega⟩ from hj0', show j ≠ ⟨1, by omega⟩ from hj1']
      · simp [mateSwapFwd, mateSwapBwd,
          show i ≠ ⟨0, by omega⟩ from hi0', show i ≠ ⟨1, by omega⟩ from hi1']
  exact Finset.card_bij (fun c _ ↦ mateSwapFwd hr hm c) hfwd_mem
    (fun c₁ hc₁ c₂ hc₂ hEq ↦ by rw [← hleft c₁ hc₁, ← hleft c₂ hc₂, hEq])
    (fun d hd ↦ ⟨mateSwapBwd hr hm d, hbwd_mem d hd, hright d hd⟩)

/-- For all `3 ≤ r` and `3 ≤ m`, the $r$-uniform loose hypercycle $\mathcal{C}_m^r$
(`looseCycleUniform r m hr hm`) is **not** $\chi$-unique (`¬ IsPUnique chromaticPoly`), as
witnessed by the connected loopless Sperner co-chromatic mate `looseCycleMate r m hr hm`. -/
theorem not_isPUnique_looseCycleUniform (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    ¬ IsPUnique chromaticPoly (looseCycleUniform r m hr hm).toHypergraph := by
  intro huniq
  exact not_iso_looseCycleMate_looseCycleUniform r m hr hm
    (huniq.2 (looseCycleMate r m hr hm) (Set.toFinite _) (chromaticPoly_looseCycleMate r m hr hm))

/-- For all `3 ≤ r` and `3 ≤ m`, `(looseCycleFin r m hr hm).toHypergraph` on `Fin (m * (r - 1))`
is **not** $\chi$-unique. -/
theorem not_isPUnique_looseCycleFin (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    ¬ IsPUnique chromaticPoly (looseCycleFin r m hr hm).toHypergraph := by
  intro huniq
  exact not_isPUnique_looseCycleUniform r m hr hm <|
    IsPUnique.of_iso (uniformIsoToHypergraphIso (isoLooseCycleUniformFin r m hr hm)).symm huniq


/-- `looseCycleMate r m hr hm` is a Sperner hypergraph. -/
theorem isSperner_looseCycleMate (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    IsSperner (looseCycleMate r m hr hm) :=
  ⟨fun _ he ↦ two_le_ncard_of_mem_looseCycleMate r m hr hm he,
    isAntichain_looseCycleMate r m hr hm⟩

/-- For all `3 ≤ r` and `3 ≤ m`, `(looseCycleUniform r m hr hm).toHypergraph` is **not** even
Sperner $\chi$-unique (`¬ IsSpernerPUnique chromaticPoly`). -/
theorem not_isSpernerPUnique_looseCycleUniform (r m : ℕ) (hr : 3 ≤ r) (hm : 3 ≤ m) :
    ¬ IsSpernerPUnique chromaticPoly (looseCycleUniform r m hr hm).toHypergraph := by
  intro huniq
  exact not_iso_looseCycleMate_looseCycleUniform r m hr hm
    (huniq.2.2 (looseCycleMate r m hr hm) (Set.toFinite _) (isSperner_looseCycleMate r m hr hm)
      (chromaticPoly_looseCycleMate r m hr hm))

end SpernerMate

end Papers.arxiv_1712_07357
