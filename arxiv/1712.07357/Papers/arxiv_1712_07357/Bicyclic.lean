module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Makowsky, R. X. Zhang, "On P-unique
   hypergraphs", arXiv:1712.07357, https://arxiv.org/abs/1712.07357. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1712_07357.BicyclicPoly

/-!
# Uniform Chromatic Uniqueness of $B_{p, p}^{2, 2}$ (Proposition 2(ii))

This module completes the proof of the repaired positive direction of Proposition 2(ii) of
J. A. Makowsky and R. X. Zhang, *On $P$-unique hypergraphs* (`arXiv:1712.07357v1`, Section 1.2),
under standard Lean axioms: for all $r \ge 3$ and $p \ge 3$, the $r$-uniform bicyclic hypergraph
$B_{p, p}^{2, 2}$ (`bicyclicUniform`, `bicyclicFin`, `gluedBicyclicUniform`) is $r$-$\chi$-unique
(`isUniformPUnique_bicyclicUniform`, `isUniformPUnique_bicyclicFin`,
`isUniformPUnique_gluedBicyclicUniform`).

## Main declarations

- `Papers.arxiv_1712_07357.iso_bicyclicUniform_of_chromaticPoly_eq`: structural recovery showing
  that every finite-vertex $r$-uniform hypergraph `H₁` with the same chromatic polynomial as
  `bicyclicUniform r p hr hp` (`3 ≤ r`, `3 ≤ p`) decomposes into two minimal `cycleExcess = 1`
  loose $p$-hypercycles sharing a central hyperedge and both degree-$3$ poles, hence is isomorphic
  to `(bicyclicUniform r p hr hp).toHypergraph`.
- `Papers.arxiv_1712_07357.isUniformPUnique_bicyclicUniform`,
  `isUniformPUnique_bicyclicFin`, `isUniformPUnique_gluedBicyclicUniform`: repaired $r$-$\chi$-
  uniqueness of $B_{p, p}^{2, 2}$ for all $r, p \ge 3$.

## Source correspondence

- `Zhang-paper.tex` (`arXiv:1712.07357v1`):
  - Section 1.2, Proposition 2(ii) (lines 212–215): `iso_bicyclicUniform_of_chromaticPoly_eq`,
    `isUniformPUnique_bicyclicUniform`, `isUniformPUnique_bicyclicFin`,
    `isUniformPUnique_gluedBicyclicUniform`.

## Formalization notes

- **Section 1.2, Proposition 2(ii), lines 212–215 (`arXiv:1712.07357v1`)**: Summarizing
  M. Borowiecki and E. Łazuka (*Discrete Mathematics*, 307:1418–1429, 2007) and R. Zhang (2016),
  the compiled statement omits the uniformity qualifier "$r$-$\chi$-unique" (refuted without
  uniformity by `not_isPUnique_bicyclicUniform` in `Papers.arxiv_1712_07357.BicyclicMate`).
  Restricting to $r$-uniform hypergraphs (`IsUniformPUnique r chromaticPoly`) yields the sharp
  theorem proved below for all $r, p \ge 3$.
-/

public section

open scoped Finset Hypergraph Polynomial
open Polynomial

namespace Papers.arxiv_1712_07357

universe u

/-! ### 1. Automorphisms of $\mathcal{C}_p^r$ and Attachment-Pole Extraction -/

section CycleAutomorphisms

private def rotCycleEquiv (r p : ℕ) (hp : 3 ≤ p) (d : Fin p) :
    (Fin p × Fin (r - 1)) ≃ (Fin p × Fin (r - 1)) where
  toFun q := (⟨(q.1.1 + d.1) % p, Nat.mod_lt _ (by omega)⟩, q.2)
  invFun q := (⟨(q.1.1 + (p - d.1)) % p, Nat.mod_lt _ (by omega)⟩, q.2)
  left_inv q := by
    ext
    · dsimp
      rw [Nat.mod_add_mod, show q.1.1 + d.1 + (p - d.1) = q.1.1 + p by have := d.2; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt q.1.2]
    · rfl
  right_inv q := by
    ext
    · dsimp
      rw [Nat.mod_add_mod, show q.1.1 + (p - d.1) + d.1 = q.1.1 + p by have := d.2; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt q.1.2]
    · rfl

private lemma image_cycleEdge_rotCycleEquiv (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) (d i : Fin p) :
    (cycleEdge r p hr hp i).image (rotCycleEquiv r p hp d) =
      cycleEdge r p hr hp ⟨(i.1 + d.1) % p, Nat.mod_lt _ (by omega)⟩ := by
  refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
  · rw [Finset.mem_image] at hw; obtain ⟨v, hv, rfl⟩ := hw
    rw [mem_cycleEdge_iff] at hv ⊢
    rcases hv with rfl | hfst
    · refine Or.inl (Prod.ext (Fin.ext ?_) rfl)
      dsimp [rotCycleEquiv]; rw [nextCycleIdx_def, nextCycleIdx_def]; dsimp
      rw [Nat.mod_add_mod, Nat.mod_add_mod, add_assoc, add_comm 1 d.1, ← add_assoc]
    · exact Or.inr (Fin.ext (by dsimp [rotCycleEquiv]; rw [hfst]))
  · rw [card_cycleEdge, Finset.card_image_of_injective _ (rotCycleEquiv r p hp d).injective,
      card_cycleEdge]

private def rotCycleUniformIso (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) (d : Fin p) :
    (looseCycleUniform r p hr hp).Iso (looseCycleUniform r p hr hp) where
  toEquiv := rotCycleEquiv r p hp d
  mem_edges_iff e _ := by
    rw [Finset.map_eq_image, edges_looseCycleUniform, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨i, -, rfl⟩
      exact ⟨⟨(i.1 + d.1) % p, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _,
        (image_cycleEdge_rotCycleEquiv r p hr hp d i).symm⟩
    · rintro ⟨k, -, hk⟩
      let d' : Fin p := ⟨(p - d.1) % p, Nat.mod_lt _ (by omega)⟩
      have hsymm : (rotCycleEquiv r p hp d).symm = rotCycleEquiv r p hp d' := by
        ext ⟨a, b⟩
        · dsimp [rotCycleEquiv, d']; rw [Nat.add_mod_mod]
        · rfl
      have he : e = (cycleEdge r p hr hp k).image (rotCycleEquiv r p hp d).symm := by
        rw [hk]; ext x; simp only [Finset.mem_image, Equiv.coe_toEmbedding]
        exact ⟨fun hx ↦ ⟨_, ⟨x, hx, rfl⟩, Equiv.symm_apply_apply _ x⟩,
          fun ⟨y, ⟨z, hz, hzy⟩, hyx⟩ ↦ by rw [← hyx, ← hzy, Equiv.symm_apply_apply]; exact hz⟩
      rw [he, hsymm, image_cycleEdge_rotCycleEquiv]
      exact ⟨_, Finset.mem_univ _, rfl⟩

private def rotCycleIso (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) (d : Fin p) :
    (looseCycleUniform r p hr hp).toHypergraph.Iso (looseCycleUniform r p hr hp).toHypergraph :=
  uniformIsoToHypergraphIso (rotCycleUniformIso r p hr hp d)

private lemma mapSet_rotCycleIso_cycleEdge (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) (d i : Fin p) :
    Hypergraph.mapSet (rotCycleIso r p hr hp d).toEquiv
        (cycleEdge r p hr hp i : Set (Fin p × Fin (r - 1))) =
      (cycleEdge r p hr hp ⟨(i.1 + d.1) % p, Nat.mod_lt _ (by omega)⟩ :
        Set (Fin p × Fin (r - 1))) := by
  have happly : ∀ x : V((looseCycleUniform r p hr hp).toHypergraph),
      ((rotCycleIso r p hr hp d).toEquiv x : Fin p × Fin (r - 1)) =
        rotCycleEquiv r p hp d x.1 := fun _ ↦ rfl
  rw [← image_cycleEdge_rotCycleEquiv r p hr hp d i, Finset.coe_image]
  ext ⟨a, b⟩
  simp only [Hypergraph.mem_mapSet_iff, happly, Set.mem_image, Finset.mem_coe, Subtype.exists]
  exact ⟨fun ⟨x, _, hx, hx'⟩ ↦ ⟨x, hx, hx'⟩,
    fun ⟨x, hx, hx'⟩ ↦ ⟨x, by simp, hx, hx'⟩⟩

private def flipCycleVert (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    Fin p × Fin (r - 1) → Fin p × Fin (r - 1)
  | (i, j) =>
    if j.1 = 0 then (⟨(p + 1 - i.1) % p, Nat.mod_lt _ (by omega)⟩, ⟨0, by omega⟩)
    else (⟨(p - i.1) % p, Nat.mod_lt _ (by omega)⟩, j)

private lemma flipCycleVert_involutive (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    Function.Involutive (flipCycleVert r p hr hp) := by
  rintro ⟨i, j⟩
  have hi_lt := i.2
  by_cases hj0 : j.1 = 0
  · dsimp only [flipCycleVert]; rw [ite_eq_left hj0]
    dsimp only [flipCycleVert]; rw [ite_eq_left rfl]
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · dsimp
      by_cases hi0 : i.1 = 0
      · rw [hi0, Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < p),
          show p + 1 - 1 = p by omega, Nat.mod_self]
      · by_cases hi1 : i.1 = 1
        · rw [hi1, Nat.add_sub_cancel, Nat.mod_self, Nat.sub_zero, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega : 1 < p)]
        · have hlt : p + 1 - i.1 < p := by omega
          rw [Nat.mod_eq_of_lt hlt, show p + 1 - (p + 1 - i.1) = i.1 by omega,
            Nat.mod_eq_of_lt hi_lt]
    · exact hj0.symm
  · dsimp only [flipCycleVert]; rw [ite_eq_right hj0]
    dsimp only [flipCycleVert]; rw [ite_eq_right hj0]
    refine Prod.ext (Fin.ext ?_) rfl
    dsimp
    by_cases hi0 : i.1 = 0
    · simp [hi0]
    · have hlt : p - i.1 < p := by omega
      rw [Nat.mod_eq_of_lt hlt, show p - (p - i.1) = i.1 by omega, Nat.mod_eq_of_lt hi_lt]

private def flipCycleEquiv (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    (Fin p × Fin (r - 1)) ≃ (Fin p × Fin (r - 1)) where
  toFun := flipCycleVert r p hr hp
  invFun := flipCycleVert r p hr hp
  left_inv := flipCycleVert_involutive r p hr hp
  right_inv := flipCycleVert_involutive r p hr hp

private lemma image_cycleEdge_flipCycleEquiv (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) (i : Fin p) :
    (cycleEdge r p hr hp i).image (flipCycleEquiv r p hr hp) =
      cycleEdge r p hr hp ⟨(p - i.1) % p, Nat.mod_lt _ (by omega)⟩ := by
  have hi_lt := i.2
  have happly : ∀ x, flipCycleEquiv r p hr hp x = flipCycleVert r p hr hp x := fun _ ↦ rfl
  refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
  · rw [Finset.mem_image] at hw; obtain ⟨v, hv, rfl⟩ := hw
    rw [mem_cycleEdge_iff] at hv ⊢
    rcases hv with rfl | hfst
    · refine Or.inr (Fin.ext ?_)
      rw [happly]; dsimp only [flipCycleVert]; rw [ite_eq_left rfl, nextCycleIdx_def]; dsimp
      by_cases hlast : i.1 + 1 < p
      · rw [Nat.mod_eq_of_lt hlast, show p + 1 - (i.1 + 1) = p - i.1 by omega]
      · have hil : i.1 + 1 = p := by omega
        rw [hil, Nat.mod_self, show p + 1 - 0 = p + 1 by omega,
          show p - i.1 = 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < p),
          show p + 1 = 1 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < p)]
    · by_cases hj0 : v.2.1 = 0
      · refine Or.inl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
        · rw [happly]; dsimp only [flipCycleVert]; rw [ite_eq_left hj0, nextCycleIdx_def]; dsimp
          rw [Nat.mod_add_mod, hfst]
          by_cases hi0 : i.1 = 0
          · simp [hi0]
          · rw [show p - i.1 + 1 = p + 1 - i.1 by omega]
        · rw [happly]; dsimp only [flipCycleVert]; rw [ite_eq_left hj0]
      · refine Or.inr (Fin.ext ?_)
        rw [happly]; dsimp only [flipCycleVert]; rw [ite_eq_right hj0, hfst]
  · rw [card_cycleEdge, Finset.card_image_of_injective _ (flipCycleEquiv r p hr hp).injective,
      card_cycleEdge]

private def flipCycleUniformIso (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    (looseCycleUniform r p hr hp).Iso (looseCycleUniform r p hr hp) where
  toEquiv := flipCycleEquiv r p hr hp
  mem_edges_iff e _ := by
    rw [Finset.map_eq_image, edges_looseCycleUniform, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨i, -, rfl⟩
      exact ⟨⟨(p - i.1) % p, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _,
        (image_cycleEdge_flipCycleEquiv r p hr hp i).symm⟩
    · rintro ⟨k, -, hk⟩
      have he : e = (cycleEdge r p hr hp k).image (flipCycleEquiv r p hr hp) := by
        rw [hk]; ext x; simp only [Finset.mem_image, Equiv.coe_toEmbedding]
        exact ⟨fun hx ↦ ⟨_, ⟨x, hx, rfl⟩, flipCycleVert_involutive r p hr hp x⟩,
          fun ⟨y, ⟨z, hz, hzy⟩, hyx⟩ ↦ by
            rw [← hyx, ← hzy,
              show flipCycleEquiv r p hr hp (flipCycleEquiv r p hr hp z) = z from
                flipCycleVert_involutive r p hr hp z]
            exact hz⟩
      rw [he, image_cycleEdge_flipCycleEquiv]
      exact ⟨_, Finset.mem_univ _, rfl⟩

private def flipCycleIso (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    (looseCycleUniform r p hr hp).toHypergraph.Iso (looseCycleUniform r p hr hp).toHypergraph :=
  uniformIsoToHypergraphIso (flipCycleUniformIso r p hr hp)

private lemma mapSet_flipCycleIso_cycleEdge_zero (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    Hypergraph.mapSet (flipCycleIso r p hr hp).toEquiv
        (cycleEdge r p hr hp ⟨0, by omega⟩ : Set (Fin p × Fin (r - 1))) =
      (cycleEdge r p hr hp ⟨0, by omega⟩ : Set (Fin p × Fin (r - 1))) := by
  have himg := image_cycleEdge_flipCycleEquiv r p hr hp ⟨0, by omega⟩
  have hidx : (⟨(p - 0) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) = ⟨0, by omega⟩ :=
    Fin.ext (by simp)
  rw [hidx] at himg
  have happly : ∀ x : V((looseCycleUniform r p hr hp).toHypergraph),
      ((flipCycleIso r p hr hp).toEquiv x : Fin p × Fin (r - 1)) =
        flipCycleVert r p hr hp x.1 := fun _ ↦ rfl
  conv_rhs => rw [← himg, Finset.coe_image]
  ext ⟨a, b⟩
  simp only [Hypergraph.mem_mapSet_iff, happly, Set.mem_image, Finset.mem_coe, Subtype.exists]
  exact ⟨fun ⟨x, _, hx, hx'⟩ ↦ ⟨x, hx, hx'⟩, fun ⟨x, hx, hx'⟩ ↦ ⟨x, by simp, hx, hx'⟩⟩

private lemma flipCycleIso_apply_zero_zero (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    ((flipCycleIso r p hr hp).toEquiv
      ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp⟩ : Fin p × Fin (r - 1)) =
      (⟨1, by omega⟩, ⟨0, by omega⟩) := by
  change flipCycleVert r p hr hp (⟨0, by omega⟩, ⟨0, by omega⟩) = _
  ext
  · simp [flipCycleVert, Nat.mod_eq_of_lt (by omega : 1 < p)]
  · rfl

private lemma flipCycleIso_apply_one_zero (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    ((flipCycleIso r p hr hp).toEquiv
      ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by simp⟩ : Fin p × Fin (r - 1)) =
      (⟨0, by omega⟩, ⟨0, by omega⟩) := by
  change flipCycleVert r p hr hp (⟨1, by omega⟩, ⟨0, by omega⟩) = _
  ext
  · simp [flipCycleVert]
  · rfl

private lemma exists_iso_looseCycle_map_edge {W : Type u} {G : Hypergraph W} {r p : ℕ}
    (hr : 3 ≤ r) (hp : 3 ≤ p) (φ : G.Iso (looseCycleUniform r p hr hp).toHypergraph)
    {e₀ : Set W} (he₀ : e₀ ∈ E(G)) :
    ∃ ψ : G.Iso (looseCycleUniform r p hr hp).toHypergraph,
      Hypergraph.mapSet ψ.toEquiv e₀ =
        (cycleEdge r p hr hp ⟨0, by omega⟩ : Set (Fin p × Fin (r - 1))) := by
  have himg : Hypergraph.mapSet φ.toEquiv e₀ ∈ E((looseCycleUniform r p hr hp).toHypergraph) :=
    φ.map_edgeSet ▸ Set.mem_image_of_mem _ he₀
  rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet, edges_looseCycleUniform] at himg
  obtain ⟨g, hg, hk₀⟩ := himg
  rw [Finset.mem_image] at hg
  obtain ⟨k₀, -, rfl⟩ := hg
  let d : Fin p := ⟨(p - k₀.1) % p, Nat.mod_lt _ (by omega)⟩
  refine ⟨φ.trans (rotCycleIso r p hr hp d), ?_⟩
  rw [Hypergraph.Iso.trans_toEquiv, Hypergraph.mapSet_trans, ← hk₀,
    mapSet_rotCycleIso_cycleEdge]
  congr 2; ext; dsimp [d]
  rw [Nat.add_mod_mod, show k₀.1 + (p - k₀.1) = p by have := k₀.2; omega, Nat.mod_self]

private lemma cycleEdge_zero_inter_sUnion_sdiff (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    (cycleEdge r p hr hp ⟨0, by omega⟩ : Set (Fin p × Fin (r - 1))) ∩
        ⋃₀ (E((looseCycleUniform r p hr hp).toHypergraph) \
          {(cycleEdge r p hr hp ⟨0, by omega⟩ : Set (Fin p × Fin (r - 1)))}) =
      {(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩)} := by
  have hnxt0 : nextCycleIdx hp ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    ext; rw [nextCycleIdx_def]; dsimp; exact Nat.mod_eq_of_lt (by omega)
  have hnxt_last : nextCycleIdx hp ⟨p - 1, by omega⟩ = ⟨0, by omega⟩ := by
    ext; rw [nextCycleIdx_def]; dsimp; rw [show p - 1 + 1 = p by omega, Nat.mod_self]
  ext v
  simp only [Set.mem_inter_iff, Set.mem_sUnion, Set.mem_sdiff, Set.mem_singleton_iff,
    Set.mem_insert_iff, Finset.mem_coe, mem_cycleEdge_iff]
  constructor
  · rintro ⟨hv0, f, ⟨hfC, hf0⟩, hvf⟩
    rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet, edges_looseCycleUniform] at hfC
    obtain ⟨g, hg, rfl⟩ := hfC
    rw [Finset.mem_image] at hg
    obtain ⟨i, -, rfl⟩ := hg
    have hi0 : i ≠ ⟨0, by omega⟩ :=
      fun h ↦ hf0 (congrArg (fun k ↦ (cycleEdge r p hr hp k : Set (Fin p × Fin (r - 1)))) h)
    rcases hv0 with rfl | hv_fst
    · exact Or.inr (congrArg (·, (⟨0, by omega⟩ : Fin (r - 1))) hnxt0)
    · rcases mem_cycleEdge_iff.mp hvf with hhead | hifst
      · rw [hhead] at hv_fst ⊢; exact Or.inl (Prod.ext hv_fst rfl)
      · exact (hi0 (hifst.symm.trans hv_fst)).elim
  · rintro (rfl | rfl)
    · refine ⟨Or.inr rfl, (cycleEdge r p hr hp ⟨p - 1, by omega⟩ : Set _), ⟨?_, fun h ↦ ?_⟩, ?_⟩
      · exact TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr
          (by rw [edges_looseCycleUniform]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · have hci := cycleEdge_injective r p hr hp (Finset.coe_injective h)
        have := congrArg Fin.val hci; dsimp at this; omega
      · rw [Finset.mem_coe, mem_cycleEdge_iff, hnxt_last]; exact Or.inl rfl
    · refine ⟨Or.inl (Prod.ext hnxt0.symm rfl),
        (cycleEdge r p hr hp ⟨1, by omega⟩ : Set _), ⟨?_, fun h ↦ ?_⟩, ?_⟩
      · exact TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr
          (by rw [edges_looseCycleUniform]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · have hci := cycleEdge_injective r p hr hp (Finset.coe_injective h)
        have := congrArg Fin.val hci; dsimp at this; omega
      · rw [Finset.mem_coe, mem_cycleEdge_iff]; exact Or.inr rfl

private lemma edge_inter_sUnion_sdiff_eq_pair {W : Type u} {G : Hypergraph W} {r p : ℕ}
    (hr : 3 ≤ r) (hp : 3 ≤ p) (ψ : G.Iso (looseCycleUniform r p hr hp).toHypergraph)
    {e₀ : Set W} (he₀ : e₀ ∈ E(G))
    (hmap : Hypergraph.mapSet ψ.toEquiv e₀ =
      (cycleEdge r p hr hp ⟨0, by omega⟩ : Set (Fin p × Fin (r - 1)))) :
    e₀ ∩ ⋃₀ (E(G) \ {e₀}) =
      {(ψ.toEquiv.symm ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp⟩).1,
       (ψ.toEquiv.symm ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by simp⟩).1} := by
  let C := (looseCycleUniform r p hr hp).toHypergraph
  let c0 : Set (Fin p × Fin (r - 1)) := (cycleEdge r p hr hp ⟨0, by omega⟩ : Set _)
  have hV_G : ∀ w ∈ e₀, w ∈ V(G) := fun w hw ↦ G.mem_vertexSet_of_mem_edgeSet he₀ hw
  have himg_eq : Hypergraph.mapSet ψ.toEquiv (e₀ ∩ ⋃₀ (E(G) \ {e₀})) = c0 ∩ ⋃₀ (E(C) \ {c0}) := by
    ext v; simp only [Hypergraph.mem_mapSet_iff, Set.mem_inter_iff, Set.mem_sUnion,
      Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, ⟨hw₀, f, ⟨hfG, hfe⟩, hwf⟩, rfl⟩
      refine ⟨?_, Hypergraph.mapSet ψ.toEquiv f,
        ⟨ψ.map_edgeSet ▸ Set.mem_image_of_mem _ hfG, fun hfc ↦ ?_⟩,
        (Hypergraph.val_mem_mapSet_iff ψ.toEquiv w).mpr hwf⟩
      · dsimp only [c0]; rw [← hmap]; exact (Hypergraph.val_mem_mapSet_iff ψ.toEquiv w).mpr hw₀
      · exact hfe (by
          have h1 := congrArg (Hypergraph.mapSet ψ.toEquiv.symm) (hfc.trans hmap.symm)
          rwa [Hypergraph.mapSet_symm_mapSet ψ.toEquiv (G.subset_vertexSet_of_mem_edgeSet hfG),
            Hypergraph.mapSet_symm_mapSet ψ.toEquiv (G.subset_vertexSet_of_mem_edgeSet he₀)] at h1)
    · rintro ⟨hv0, g, ⟨hgC, hgc⟩, hvg⟩
      rw [← ψ.map_edgeSet] at hgC; obtain ⟨f, hfG, rfl⟩ := hgC
      let w : V(G) := ψ.toEquiv.symm ⟨v, by simp⟩
      have hwev : (ψ.toEquiv w : Fin p × Fin (r - 1)) = v :=
        congrArg Subtype.val (ψ.toEquiv.apply_symm_apply _)
      refine ⟨w, ⟨?_, f, ⟨hfG, fun hfe ↦ hgc (hfe ▸ hmap)⟩, ?_⟩, hwev⟩
      · exact (Hypergraph.val_mem_mapSet_iff ψ.toEquiv w).mp (hwev.symm ▸ hmap ▸ hv0)
      · exact (Hypergraph.val_mem_mapSet_iff ψ.toEquiv w).mp (hwev.symm ▸ hvg)
  rw [cycleEdge_zero_inter_sUnion_sdiff r p hr hp] at himg_eq
  ext w; constructor
  · intro hw
    have hw_map : (ψ.toEquiv ⟨w, hV_G w hw.1⟩).1 ∈
        ({(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩)} :
          Set (Fin p × Fin (r - 1))) := by
      rw [← himg_eq]
      exact (Hypergraph.val_mem_mapSet_iff ψ.toEquiv ⟨w, hV_G w hw.1⟩).mpr hw
    rcases hw_map with h0 | h1
    · have h0' : ψ.toEquiv ⟨w, hV_G w hw.1⟩ = ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp⟩ :=
        Subtype.ext h0
      exact Or.inl (congrArg Subtype.val ((Equiv.eq_symm_apply ψ.toEquiv).mpr h0'))
    · rw [Set.mem_singleton_iff] at h1
      have h1' : ψ.toEquiv ⟨w, hV_G w hw.1⟩ = ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by simp⟩ :=
        Subtype.ext h1
      exact Or.inr (congrArg Subtype.val ((Equiv.eq_symm_apply ψ.toEquiv).mpr h1'))
  · rintro (rfl | rfl)
    · have hmem : (⟨0, by omega⟩, ⟨0, by omega⟩) ∈
          Hypergraph.mapSet ψ.toEquiv (e₀ ∩ ⋃₀ (E(G) \ {e₀})) := by
        rw [himg_eq]; exact Or.inl rfl
      exact (Hypergraph.val_mem_mapSet_iff ψ.toEquiv
        (ψ.toEquiv.symm ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp⟩)).mp (by simpa using hmem)
    · have hmem : (⟨1, by omega⟩, ⟨0, by omega⟩) ∈
          Hypergraph.mapSet ψ.toEquiv (e₀ ∩ ⋃₀ (E(G) \ {e₀})) := by
        rw [himg_eq]; exact Or.inr rfl
      exact (Hypergraph.val_mem_mapSet_iff ψ.toEquiv
        (ψ.toEquiv.symm ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by simp⟩)).mp (by simpa using hmem)

end CycleAutomorphisms

/-! ### 2. Induced Loose Hypercycles from Minimal `cycleExcess = 1` Edge Families -/

section InducedCycles

private lemma ncard_union_add_inter_local {α : Type*} {A B : Set α}
    (hA : A.Finite) (hB : B.Finite) :
    (A ∪ B).ncard + (A ∩ B).ncard = A.ncard + B.ncard := by
  have h1 := Set.ncard_union_eq (Set.disjoint_sdiff_right : Disjoint A (B \ A)) hA hB.sdiff
  rw [Set.union_sdiff_self] at h1
  have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard B A hB
  rw [Set.inter_comm] at h2
  omega

private lemma subCycle_cycleExcess_eq {W : Type u} {H : Hypergraph W} {r : ℕ}
    (hV : V(H).Finite) (hu : H.IsUniform r) {C : Set (Set W)} (hCE : C ⊆ E(H)) :
    let G : Hypergraph W := ⟨⋃₀ C, C, fun _ he ↦ Set.subset_sUnion_of_mem he⟩
    ∀ S ⊆ C, cycleExcess G r S = cycleExcess H r S := by
  intro G S hSC
  have hUV : V(G) ⊆ V(H) := fun _ ⟨e, heC, hve⟩ ↦ H.mem_vertexSet_of_mem_edgeSet (hCE heC) hve
  have hUfin : V(G).Finite := hV.subset hUV
  have huG : G.IsUniform r := fun e heC ↦ hu e (hCE heC)
  have hS_E : S ⊆ E(H) := hSC.trans hCE
  have hS_G : S ⊆ E(G) := hSC
  have hcomp_in : ∀ x ∈ V(G), (H.spanningSub S).componentOf x = (G.spanningSub S).componentOf x :=
    fun x hxU ↦ by
    ext y
    simp only [Hypergraph.mem_componentOf_iff, Hypergraph.vertReachable_def,
      Hypergraph.spanningSub_vertexSet]
    constructor
    · rintro ⟨_, _, hrel⟩
      have hlift : ∀ {b : W}, Relation.ReflTransGen (H.spanningSub S).Adj x b →
          b ∈ V(G) ∧ Relation.ReflTransGen (G.spanningSub S).Adj x b := by
        intro b hr
        induction hr with
        | refl => exact ⟨hxU, .refl⟩
        | @tail c b _ hadj ih =>
          obtain ⟨_, ih_rel⟩ := ih
          obtain ⟨f, hfS, hcf, hbf⟩ := hadj
          have hfG : f ∈ E(G.spanningSub S) := ⟨hfS.1, hSC hfS.1⟩
          have hbU : b ∈ V(G) := G.mem_vertexSet_of_mem_edgeSet (hSC hfS.1) hbf
          exact ⟨hbU, ih_rel.tail ⟨f, hfG, hcf, hbf⟩⟩
      obtain ⟨hyU, hrelG⟩ := hlift hrel
      exact ⟨hxU, hyU, hrelG⟩
    · rintro ⟨_, hyU, hrelG⟩
      have hdown : ∀ {a b : W}, Relation.ReflTransGen (G.spanningSub S).Adj a b →
          Relation.ReflTransGen (H.spanningSub S).Adj a b := fun hr ↦ by
        induction hr with
        | refl => exact .refl
        | tail _ hadj ih =>
          obtain ⟨f, hfG, haf, hbf⟩ := hadj
          exact ih.tail ⟨f, ⟨hfG.1, hCE hfG.2⟩, haf, hbf⟩
      exact ⟨hUV hxU, hUV hyU, hdown hrelG⟩
  have hcomp_out : ∀ v ∈ V(H) \ V(G), (H.spanningSub S).componentOf v = {v} := fun v hv ↦ by
    ext y; simp only [Hypergraph.mem_componentOf_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, hrel⟩
      have hstay : ∀ {a b : W}, Relation.ReflTransGen (H.spanningSub S).Adj a b →
          a ∉ V(G) → a = b := by
        intro a b hr ha
        induction hr with
        | refl => rfl
        | tail _ hadj ih =>
          have hab := ih; subst hab
          obtain ⟨f, hfS, haf, -⟩ := hadj
          exact (ha (Set.subset_sUnion_of_mem (hSC hfS.1) haf)).elim
      exact (hstay hrel hv.2).symm
    · rintro rfl; exact Hypergraph.VertReachable.refl (by simpa using hv.1)
  let IsoComps : Set (Set W) := (fun v : W ↦ ({v} : Set W)) '' (V(H) \ V(G))
  have hcomps_eq : (H.spanningSub S).components = (G.spanningSub S).components ∪ IsoComps := by
    ext K
    simp only [Hypergraph.mem_components_iff, Hypergraph.spanningSub_vertexSet, Set.mem_union,
      IsoComps, Set.mem_image, Set.mem_sdiff]
    constructor
    · rintro ⟨u, huH, rfl⟩
      by_cases huU : u ∈ V(G)
      · exact Or.inl ⟨u, huU, (hcomp_in u huU).symm⟩
      · exact Or.inr ⟨u, ⟨huH, huU⟩, (hcomp_out u ⟨huH, huU⟩).symm⟩
    · rintro (⟨u, huU, rfl⟩ | ⟨u, huDiff, rfl⟩)
      · exact ⟨u, hUV huU, hcomp_in u huU⟩
      · exact ⟨u, huDiff.1, hcomp_out u huDiff⟩
  have hdisj : Disjoint (G.spanningSub S).components IsoComps := by
    rw [Set.disjoint_left]
    rintro K hKG ⟨v, ⟨_, hvU⟩, rfl⟩
    exact hvU (Hypergraph.subset_vertexSet_of_mem_components hKG rfl)
  have hGfin : (G.spanningSub S).components.Finite := (G.spanningSub S).finite_components hUfin
  have hIfin : IsoComps.Finite := hV.sdiff.image _
  have hcc : (H.spanningSub S).componentCount =
      (G.spanningSub S).componentCount + (V(H) \ V(G)).ncard := by
    rw [Hypergraph.componentCount_def, hcomps_eq, Set.ncard_union_eq hdisj hGfin hIfin,
      Hypergraph.componentCount_def, Set.ncard_image_of_injective _ Set.singleton_injective]
  have hord : V(H).ncard = V(G).ncard + (V(H) \ V(G)).ncard := by
    have := Set.ncard_sdiff_add_ncard_of_subset hUV hV; omega
  have he1 := componentCount_add_mul_eq_order_add_cycleExcess hV hu hS_E
  have he2 := componentCount_add_mul_eq_order_add_cycleExcess hUfin huG hS_G
  omega

private lemma subCycle_iso_looseCycle {W : Type u} {H : Hypergraph W} {r p : ℕ}
    (hr : 3 ≤ r) (hp : 3 ≤ p) (hV : V(H).Finite) (hu : H.IsUniform r)
    {C : Set (Set W)} (hCE : C ⊆ E(H)) (hC_card : C.ncard = p)
    (hC_ex : cycleExcess H r C = 1)
    (hsmall : ∀ S ⊆ E(H), S.ncard < p → cycleExcess H r S = 0) :
    let G : Hypergraph W := ⟨⋃₀ C, C, fun _ he ↦ Set.subset_sUnion_of_mem he⟩
    V(G).ncard = p * (r - 1) ∧ Nonempty (G.Iso (looseCycleUniform r p hr hp).toHypergraph) := by
  classical
  intro G
  have hUV : V(G) ⊆ V(H) := fun _ ⟨e, heC, hve⟩ ↦ H.mem_vertexSet_of_mem_edgeSet (hCE heC) hve
  have hUfin : V(G).Finite := hV.subset hUV
  have huG : G.IsUniform r := fun e heC ↦ hu e (hCE heC)
  have hCfin : C.Finite := (H.finite_edgeSet_of_finite_vertexSet hV).subset hCE
  have hex_eq := subCycle_cycleExcess_eq hV hu hCE
  have hC_exG : cycleExcess G r C = 1 := by rw [hex_eq C Set.Subset.rfl, hC_ex]
  have hG_conn : G.IsConnected := by
    obtain ⟨e_init, he_init⟩ := (Set.ncard_pos hCfin).mp (by omega : 0 < C.ncard)
    obtain ⟨u, hu_e⟩ := (huG.hasNonemptyEdges (by omega)) e_init he_init
    have huU : u ∈ V(G) := Set.subset_sUnion_of_mem he_init hu_e
    by_contra hnot_conn
    rw [Hypergraph.isConnected_def] at hnot_conn
    push Not at hnot_conn
    obtain ⟨a, haU, b, hbU, hnotab⟩ := hnot_conn ⟨u, huU⟩
    have hv_ex : ∃ v ∈ V(G), ¬ G.VertReachable u v := by
      by_cases hua : G.VertReachable u a
      · exact ⟨b, hbU, fun hub ↦ hnotab (hua.symm.trans hub)⟩
      · exact ⟨a, haU, hua⟩
    obtain ⟨v, hvU, huv⟩ := hv_ex
    let K : Set W := G.componentOf u
    have hK_mem : K ∈ G.components := G.componentOf_mem_components huU
    have hKU : K ⊆ V(G) := Hypergraph.subset_vertexSet_of_mem_components hK_mem
    have huK : u ∈ K := G.mem_componentOf_self huU
    have hvK : v ∉ K := fun hv_mem ↦ huv (Hypergraph.mem_componentOf_iff.mp hv_mem)
    let A : Set (Set W) := {e ∈ C | e ⊆ K}
    let B : Set (Set W) := {e ∈ C | ¬ e ⊆ K}
    have hA_sub : A ⊆ C := fun _ h ↦ h.1
    have hB_sub : B ⊆ C := fun _ h ↦ h.1
    have hB_disj : ∀ e ∈ B, Disjoint e K := fun e heB ↦ Set.disjoint_left.mpr fun z hze hzK ↦
      heB.2 ((G.componentOf_eq_of_mem_components hK_mem hzK) ▸
        G.subset_componentOf_of_mem_edgeSet heB.1 hze)
    have hAB_union : A ∪ B = C := by
      ext e; simp only [A, B, Set.mem_union, Set.mem_sep_iff]
      exact ⟨fun h ↦ h.elim And.left And.left, fun he ↦
        if hk : e ⊆ K then Or.inl ⟨he, hk⟩ else Or.inr ⟨he, hk⟩⟩
    have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun _ hA hB ↦ hB.2 hA.2
    obtain ⟨eu, heuC, hu_eu⟩ := Set.mem_sUnion.mp huU
    have heuA : eu ∈ A := ⟨heuC, (G.componentOf_eq_of_mem_components hK_mem huK) ▸
      G.subset_componentOf_of_mem_edgeSet heuC hu_eu⟩
    obtain ⟨ev, hevC, hv_ev⟩ := Set.mem_sUnion.mp hvU
    have hevB : ev ∈ B := ⟨hevC, fun hsub ↦ hvK (hsub hv_ev)⟩
    have hA_pos : 0 < A.ncard := (Set.ncard_pos (hCfin.subset hA_sub)).mpr ⟨eu, heuA⟩
    have hB_pos : 0 < B.ncard := (Set.ncard_pos (hCfin.subset hB_sub)).mpr ⟨ev, hevB⟩
    have hAB_card : A.ncard + B.ncard = p := by
      rw [← Set.ncard_union_eq hAB_disj (hCfin.subset hA_sub) (hCfin.subset hB_sub),
        hAB_union, hC_card]
    have hA_ex : cycleExcess G r A = 0 := by
      rw [hex_eq A hA_sub]; exact hsmall A (hA_sub.trans hCE) (by omega)
    have hB_ex : cycleExcess G r B = 0 := by
      rw [hex_eq B hB_sub]; exact hsmall B (hB_sub.trans hCE) (by omega)
    have hcompA_in : ∀ x ∈ K, (G.spanningSub A).componentOf x = K := fun x hxK ↦ by
      ext y; simp only [Hypergraph.mem_componentOf_iff]
      constructor
      · intro hxy
        exact (G.componentOf_eq_of_mem_components hK_mem hxK) ▸
          Hypergraph.mem_componentOf_iff.mpr
            (hxy.mono_edgeSet (H₁ := G.spanningSub A) (H₂ := G) rfl Set.inter_subset_right)
      · intro hyK
        have hGxy : G.VertReachable x y :=
          (Hypergraph.mem_componentOf_iff.mp hxK).symm.trans (Hypergraph.mem_componentOf_iff.mp hyK)
        obtain ⟨-, -, hrel⟩ := hGxy
        have hlift : ∀ {b : W}, Relation.ReflTransGen G.Adj x b →
            b ∈ K ∧ Relation.ReflTransGen (G.spanningSub A).Adj x b := by
          intro b hr
          induction hr with
          | refl => exact ⟨hxK, .refl⟩
          | @tail c b _ hadj ih =>
            obtain ⟨hcK, ih_rel⟩ := ih
            obtain ⟨f, hfC, hcf, hbf⟩ := hadj
            have hfK : f ⊆ K := (G.componentOf_eq_of_mem_components hK_mem hcK) ▸
              G.subset_componentOf_of_mem_edgeSet hfC hcf
            exact ⟨hfK hbf, ih_rel.tail ⟨f, ⟨⟨hfC, hfK⟩, hfC⟩, hcf, hbf⟩⟩
        exact ⟨hKU hxK, hKU hyK, (hlift hrel).2⟩
    have hcompA_out : ∀ y ∈ V(G) \ K, (G.spanningSub A).componentOf y = {y} := fun y hy ↦ by
      ext z; simp only [Hypergraph.mem_componentOf_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, _, hrel⟩
        have hstay : ∀ {a b : W}, Relation.ReflTransGen (G.spanningSub A).Adj a b →
            a ∉ K → a = b := fun hr haK ↦ by
          induction hr with
          | refl => rfl
          | tail _ hadj ih =>
            have hab := ih; subst hab
            obtain ⟨f, hfA, haf, -⟩ := hadj
            exact (haK (hfA.1.2 haf)).elim
        exact (hstay hrel hy.2).symm
      · rintro rfl; exact Hypergraph.VertReachable.refl (by simpa using hy.1)
    let IsoA : Set (Set W) := (fun y : W ↦ ({y} : Set W)) '' (V(G) \ K)
    have hA_comps : (G.spanningSub A).components = insert K IsoA := by
      ext L; simp only [Hypergraph.mem_components_iff, Hypergraph.spanningSub_vertexSet,
        Set.mem_insert_iff, IsoA, Set.mem_image, Set.mem_sdiff]
      constructor
      · rintro ⟨y, hyU, rfl⟩
        by_cases hyK : y ∈ K
        · exact Or.inl (hcompA_in y hyK)
        · exact Or.inr ⟨y, ⟨hyU, hyK⟩, (hcompA_out y ⟨hyU, hyK⟩).symm⟩
      · rintro (rfl | ⟨y, hyDiff, rfl⟩)
        · exact ⟨u, huU, hcompA_in u huK⟩
        · exact ⟨y, hyDiff.1, hcompA_out y hyDiff⟩
    have hK_not_IsoA : K ∉ IsoA := by
      rintro ⟨y, hyDiff, hyK⟩
      change ({y} : Set W) = K at hyK
      exact hyDiff.2 ((Set.mem_singleton_iff.mp (hyK.symm ▸ huK)) ▸ huK)
    have hA_cc : (G.spanningSub A).componentCount = 1 + (V(G) \ K).ncard := by
      rw [Hypergraph.componentCount_def, hA_comps,
        Set.ncard_insert_of_notMem hK_not_IsoA (hUfin.sdiff.image _),
        Set.ncard_image_of_injective _ Set.singleton_injective]
      omega
    have hcompB_in : ∀ y ∈ K, (G.spanningSub B).componentOf y = {y} := fun y hyK ↦ by
      ext z; simp only [Hypergraph.mem_componentOf_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, _, hrel⟩
        have hstay : ∀ {a b : W}, Relation.ReflTransGen (G.spanningSub B).Adj a b →
            a ∈ K → a = b := fun hr haK ↦ by
          induction hr with
          | refl => rfl
          | tail _ hadj ih =>
            have hab := ih; subst hab
            obtain ⟨f, hfB, haf, -⟩ := hadj
            exact (Set.disjoint_left.mp (hB_disj f hfB.1) haf haK).elim
        exact (hstay hrel hyK).symm
      · rintro rfl; exact Hypergraph.VertReachable.refl (by simpa using hKU hyK)
    have hcompB_out : ∀ x ∈ V(G) \ K, (G.spanningSub B).componentOf x = G.componentOf x :=
      fun x hx ↦ by
      ext y; simp only [Hypergraph.mem_componentOf_iff]
      constructor
      · intro hxy
        exact hxy.mono_edgeSet (H₁ := G.spanningSub B) (H₂ := G) rfl Set.inter_subset_right
      · intro hGxy
        obtain ⟨-, hyU, hrel⟩ := hGxy
        have hlift : ∀ {b : W}, Relation.ReflTransGen G.Adj x b →
            b ∉ K ∧ Relation.ReflTransGen (G.spanningSub B).Adj x b := by
          intro b hr
          induction hr with
          | refl => exact ⟨hx.2, .refl⟩
          | @tail c b _ hadj ih =>
            obtain ⟨hcK, ih_rel⟩ := ih
            obtain ⟨f, hfC, hcf, hbf⟩ := hadj
            have hbK : b ∉ K := fun hbK' ↦ hcK <|
              (G.componentOf_eq_of_mem_components hK_mem hbK') ▸
                G.subset_componentOf_of_mem_edgeSet hfC hbf hcf
            have hfB : f ∈ B := ⟨hfC, fun hsub ↦ hcK (hsub hcf)⟩
            exact ⟨hbK, ih_rel.tail ⟨f, ⟨hfB, hfC⟩, hcf, hbf⟩⟩
        exact ⟨hx.1, hyU, (hlift hrel).2⟩
    let OuterComps : Set (Set W) := G.componentOf '' (V(G) \ K)
    let IsoB : Set (Set W) := (fun y : W ↦ ({y} : Set W)) '' K
    have hB_comps : (G.spanningSub B).components = OuterComps ∪ IsoB := by
      ext L; simp only [Hypergraph.mem_components_iff, Hypergraph.spanningSub_vertexSet,
        Set.mem_union, OuterComps, IsoB, Set.mem_image, Set.mem_sdiff]
      constructor
      · rintro ⟨y, hyU, rfl⟩
        by_cases hyK : y ∈ K
        · exact Or.inr ⟨y, hyK, (hcompB_in y hyK).symm⟩
        · exact Or.inl ⟨y, ⟨hyU, hyK⟩, (hcompB_out y ⟨hyU, hyK⟩).symm⟩
      · rintro (⟨y, hyDiff, rfl⟩ | ⟨y, hyK, rfl⟩)
        · exact ⟨y, hyDiff.1, hcompB_out y hyDiff⟩
        · exact ⟨y, hKU hyK, hcompB_in y hyK⟩
    have hB_disj_comps : Disjoint OuterComps IsoB := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, hxDiff, rfl⟩ ⟨y, hyK, hyEq⟩
      have hyx : y ∈ G.componentOf x := hyEq.symm ▸ Set.mem_singleton y
      exact hxDiff.2 ((G.componentOf_eq_of_mem_components hK_mem hyK) ▸
        Hypergraph.mem_componentOf_iff.mpr (Hypergraph.mem_componentOf_iff.mp hyx).symm)
    have hOuter_fin : OuterComps.Finite := hUfin.sdiff.image _
    have hIsoB_fin : IsoB.Finite := (hUfin.subset hKU).image _
    have hB_cc : (G.spanningSub B).componentCount = OuterComps.ncard + K.ncard := by
      rw [Hypergraph.componentCount_def, hB_comps,
        Set.ncard_union_eq hB_disj_comps hOuter_fin hIsoB_fin,
        Set.ncard_image_of_injective _ Set.singleton_injective]
    have hG_comps : G.components = insert K OuterComps := by
      ext L; simp only [Hypergraph.mem_components_iff, Set.mem_insert_iff, OuterComps,
        Set.mem_image, Set.mem_sdiff]
      constructor
      · rintro ⟨y, hyU, rfl⟩
        by_cases hyK : y ∈ K
        · exact Or.inl (G.componentOf_eq_of_mem_components hK_mem hyK)
        · exact Or.inr ⟨y, ⟨hyU, hyK⟩, rfl⟩
      · rintro (rfl | ⟨y, hyDiff, rfl⟩)
        · exact ⟨u, huU, rfl⟩
        · exact ⟨y, hyDiff.1, rfl⟩
    have hK_not_Outer : K ∉ OuterComps := by
      rintro ⟨x, hxDiff, hxEq⟩
      exact hxDiff.2 (hxEq ▸ G.mem_componentOf_self hxDiff.1)
    have hG_cc_split : G.componentCount = 1 + OuterComps.ncard := by
      rw [Hypergraph.componentCount_def, hG_comps,
        Set.ncard_insert_of_notMem hK_not_Outer hOuter_fin]; omega
    have heG := componentCount_add_mul_eq_order_add_cycleExcess hUfin huG Set.Subset.rfl
    rw [show G.spanningSub E(G) = G from G.spanningSub_edgeSet_self] at heG
    change G.componentCount + C.ncard * (r - 1) = V(G).ncard + cycleExcess G r C at heG
    rw [hC_card, hC_exG] at heG
    have heA := componentCount_add_mul_eq_order_add_cycleExcess hUfin huG hA_sub
    rw [hA_cc, hA_ex, add_zero] at heA
    have heB := componentCount_add_mul_eq_order_add_cycleExcess hUfin huG hB_sub
    rw [hB_cc, hB_ex, add_zero] at heB
    have hK_part := Set.ncard_sdiff_add_ncard_of_subset hKU hUfin
    have hAB_mul : (A.ncard + B.ncard) * (r - 1) = p * (r - 1) := by rw [hAB_card]
    have hmul_eq : A.ncard * (r - 1) + B.ncard * (r - 1) = p * (r - 1) := by
      rw [← Nat.add_mul, hAB_card]
    omega
  have hG_cc : (G.spanningSub C).componentCount = 1 := by
    change (G.spanningSub E(G)).componentCount = 1
    rw [G.spanningSub_edgeSet_self]
    exact (Hypergraph.isConnected_iff_componentCount_eq_one G).mp hG_conn
  have heG := componentCount_add_mul_eq_order_add_cycleExcess hUfin huG Set.Subset.rfl
  change (G.spanningSub C).componentCount + C.ncard * (r - 1) = V(G).ncard + cycleExcess G r C
    at heG
  rw [hG_cc, hC_card, hC_exG] at heG
  have hU_card : V(G).ncard = p * (r - 1) := by omega
  have hG_exS : ∀ S, S ⊂ E(G) → cycleExcess G r S = 0 := fun S hS_ssub ↦ by
    have hSE : S ⊆ C := hS_ssub.subset
    have hS_lt : S.ncard < p := by
      have hle := Set.ncard_le_ncard hSE hCfin
      rw [hC_card] at hle
      refine lt_of_le_of_ne hle fun hEq ↦ hS_ssub.ne ?_
      exact Set.eq_of_subset_of_ncard_le hSE (by rw [hC_card, hEq]) hCfin
    rw [hex_eq S hSE]; exact hsmall S (hSE.trans hCE) hS_lt
  exact ⟨hU_card, iso_looseCycleUniform_of_size_order_excess hr hp hUfin huG hU_card hC_card
    hC_exG hG_exS⟩

end InducedCycles

/-! ### 3. Attachment-Pole Alignment, Branch Gluing, and $r$-$\chi$-Uniqueness -/

section UniformUniqueness

private lemma peel_branch_contradiction {W : Type u} {H₁ : Hypergraph W} {r p : ℕ}
    (hr : 3 ≤ r) (hp : 3 ≤ p) (hV₁ : V(H₁).Finite) (hu₁ : H₁.IsUniform r)
    {C₁ C₂ : Set (Set W)} {e₀ : Set W}
    (hC₁E : C₁ ⊆ E(H₁)) (hC₂E : C₂ ⊆ E(H₁))
    (hC₁₂_union : C₁ ∪ C₂ = E(H₁)) (hC₁₂_inter : C₁ ∩ C₂ = {e₀})
    (hU₁₂_inter : ⋃₀ C₁ ∩ ⋃₀ C₂ = e₀)
    {x₁ y₁ : W} (hpole₁ : e₀ ∩ ⋃₀ (C₁ \ {e₀}) = {x₁, y₁})
    (hex_sdiff : cycleExcess H₁ r (E(H₁) \ {e₀}) = 1)
    (hC₁_sdiff_ex : cycleExcess H₁ r (C₁ \ {e₀}) = 0)
    (ψ : (⟨⋃₀ C₂, C₂, fun _ he ↦ Set.subset_sUnion_of_mem he⟩ :
        Hypergraph W).Iso (looseCycleUniform r p hr hp).toHypergraph)
    (hmap : Hypergraph.mapSet ψ.toEquiv e₀ =
      (cycleEdge r p hr hp ⟨0, by omega⟩ : Set (Fin p × Fin (r - 1))))
    (hy_not : (ψ.toEquiv.symm ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by simp⟩).1 ∉ ({x₁, y₁} : Set W)) :
    False := by
  let G₂ : Hypergraph W := ⟨⋃₀ C₂, C₂, fun _ he ↦ Set.subset_sUnion_of_mem he⟩
  let C := (looseCycleUniform r p hr hp).toHypergraph
  let f (i : Fin p) : Set W :=
    Hypergraph.mapSet ψ.toEquiv.symm (cycleEdge r p hr hp i : Set (Fin p × Fin (r - 1)))
  have hf_mem : ∀ i : Fin p, f i ∈ C₂ := fun i ↦ by
    have hiC : (cycleEdge r p hr hp i : Set (Fin p × Fin (r - 1))) ∈ E(C) :=
      TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr
        (by rw [edges_looseCycleUniform]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
    change f i ∈ E(G₂)
    exact ψ.symm.map_edgeSet ▸ Set.mem_image_of_mem _ hiC
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hsub : ∀ k : Fin p, (cycleEdge r p hr hp k : Set (Fin p × Fin (r - 1))) ⊆ V(C) :=
      fun _ _ _ ↦ by simp [C]
    have hEq := congrArg (Hypergraph.mapSet ψ.toEquiv) hij
    dsimp [f] at hEq
    rw [Hypergraph.mapSet_mapSet_symm ψ.toEquiv (hsub i),
      Hypergraph.mapSet_mapSet_symm ψ.toEquiv (hsub j)] at hEq
    exact cycleEdge_injective r p hr hp (Finset.coe_injective hEq)
  have hf0 : f ⟨0, by omega⟩ = e₀ := by
    dsimp [f]; rw [← hmap]
    exact Hypergraph.mapSet_symm_mapSet ψ.toEquiv
      (G₂.subset_vertexSet_of_mem_edgeSet (hC₁₂_inter ▸ Set.mem_singleton e₀).2)
  have hC₂_eq : C₂ = Set.range f := by
    ext e; constructor
    · intro he
      have himg : Hypergraph.mapSet ψ.toEquiv e ∈ E(C) := ψ.map_edgeSet ▸ Set.mem_image_of_mem _ he
      rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet, edges_looseCycleUniform] at himg
      obtain ⟨g, hg, hi⟩ := himg
      rw [Finset.mem_image] at hg
      obtain ⟨i, -, rfl⟩ := hg
      refine ⟨i, ?_⟩
      dsimp [f]; rw [hi]
      exact Hypergraph.mapSet_symm_mapSet ψ.toEquiv (G₂.subset_vertexSet_of_mem_edgeSet he)
    · rintro ⟨i, rfl⟩; exact hf_mem i
  let tail (k : ℕ) : Set (Set W) := {e | ∃ i : Fin p, k ≤ i.1 ∧ e = f i}
  let T (k : ℕ) : Set (Set W) := (C₁ \ {e₀}) ∪ tail k
  have hT_sub : ∀ k, T k ⊆ E(H₁) := fun k e he ↦ by
    rcases he with ⟨he₁, _⟩ | ⟨i, _, rfl⟩
    · exact hC₁E he₁
    · exact hC₂E (hf_mem i)
  have hT1 : T 1 = E(H₁) \ {e₀} := by
    ext e; simp only [T, tail, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨he₁, he0⟩ | ⟨i, hi1, rfl⟩)
      · exact ⟨hC₁E he₁, he0⟩
      · refine ⟨hC₂E (hf_mem i), fun h0 ↦ ?_⟩
        have hi0 := hf_inj (h0.trans hf0.symm)
        have := congrArg Fin.val hi0; dsimp at this; omega
    · rintro ⟨heE, he0⟩
      rcases hC₁₂_union ▸ heE with he₁ | he₂
      · exact Or.inl ⟨he₁, he0⟩
      · obtain ⟨i, rfl⟩ := hC₂_eq ▸ he₂
        have hi0 : i ≠ ⟨0, by omega⟩ := fun h ↦ he0 (h ▸ hf0)
        exact Or.inr ⟨i, Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h)), rfl⟩
  have hTp : T p = C₁ \ {e₀} := by
    ext e; simp only [T, tail, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim id (fun ⟨i, hip, _⟩ ↦ by have := i.2; omega), Or.inl⟩
  have hstep : ∀ d : ℕ, d ≤ p - 1 → cycleExcess H₁ r (T (p - d)) = cycleExcess H₁ r (T p) := by
    intro d; induction d with
    | zero => intro _; rw [Nat.sub_zero]
    | succ d ih =>
      intro hd
      let k := p - (d + 1)
      have hk1 : 1 ≤ k := by dsimp [k]; omega
      have hkp : k < p := by dsimp [k]; omega
      have hpd : p - d = k + 1 := by dsimp [k]; omega
      let ek := f ⟨k, hkp⟩
      have hek_T : ek ∈ T k := Or.inr ⟨⟨k, hkp⟩, le_rfl, rfl⟩
      have hek_sdiff : T k \ {ek} = T (k + 1) := by
        ext e; simp only [Set.mem_sdiff, Set.mem_singleton_iff, T, tail, Set.mem_union]
        constructor
        · rintro ⟨he₁ | ⟨i, hi, rfl⟩, hne⟩
          · exact Or.inl he₁
          · refine Or.inr ⟨i, ?_, rfl⟩
            by_contra hlt
            have hik : i = ⟨k, hkp⟩ := Fin.ext (by dsimp; omega)
            exact hne (congrArg f hik)
        · rintro (he₁ | ⟨i, hi, rfl⟩)
          · refine ⟨Or.inl he₁, fun hEq ↦ ?_⟩
            have hek_C₁ : ek ∈ C₁ ∩ C₂ := ⟨hEq ▸ he₁.1, hf_mem ⟨k, hkp⟩⟩
            rw [hC₁₂_inter, Set.mem_singleton_iff] at hek_C₁
            have := congrArg Fin.val (hf_inj (hek_C₁.trans hf0.symm)); dsimp at this; omega
          · exact ⟨Or.inr ⟨i, by omega, rfl⟩, fun hEq ↦ by
              have := congrArg Fin.val (hf_inj hEq); dsimp at this; omega⟩
      let z : W := (ψ.toEquiv.symm ⟨(nextCycleIdx hp ⟨k, hkp⟩, ⟨0, by omega⟩), by simp⟩).1
      have hinter_sub : ek ∩ ⋃₀ (T k \ {ek}) ⊆ {z} := by
        rw [hek_sdiff]
        rintro v ⟨hvek, g, hgT, hvg⟩
        have hvU₂ : v ∈ V(G₂) := G₂.mem_vertexSet_of_mem_edgeSet (hf_mem ⟨k, hkp⟩) hvek
        have hψv_k : (ψ.toEquiv ⟨v, hvU₂⟩).1 ∈ cycleEdge r p hr hp ⟨k, hkp⟩ := by
          have hmem : (ψ.toEquiv ⟨v, hvU₂⟩).1 ∈ Hypergraph.mapSet ψ.toEquiv ek :=
            (Hypergraph.val_mem_mapSet_iff ψ.toEquiv ⟨v, hvU₂⟩).mpr hvek
          dsimp [ek, f] at hmem
          rw [Hypergraph.mapSet_mapSet_symm ψ.toEquiv (fun _ _ ↦ by simp)] at hmem
          exact hmem
        rcases hgT with ⟨hg₁, hg0⟩ | ⟨m, hm, rfl⟩
        · have hvU₁ : v ∈ ⋃₀ C₁ := Set.mem_sUnion_of_mem hvg hg₁
          have hve₀ : v ∈ e₀ := hU₁₂_inter ▸ ⟨hvU₁, hvU₂⟩
          have hv_pair : v ∈ ({x₁, y₁} : Set W) :=
            hpole₁ ▸ ⟨hve₀, Set.mem_sUnion_of_mem hvg ⟨hg₁, hg0⟩⟩
          have hψv_0 : (ψ.toEquiv ⟨v, hvU₂⟩).1 ∈ cycleEdge r p hr hp ⟨0, by omega⟩ := by
            rw [← Finset.mem_coe, ← hmap]
            exact (Hypergraph.val_mem_mapSet_iff ψ.toEquiv ⟨v, hvU₂⟩).mpr hve₀
          rcases mem_cycleEdge_iff.mp hψv_0 with h10 | h0fst
          · exfalso; apply hy_not
            have hnxt0 : nextCycleIdx hp ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
              ext; rw [nextCycleIdx_def]; dsimp; exact Nat.mod_eq_of_lt (by omega)
            rw [hnxt0] at h10
            have h10' : ψ.toEquiv ⟨v, hvU₂⟩ = ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by simp⟩ :=
              Subtype.ext h10
            have hv_eq : v = (ψ.toEquiv.symm ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by simp⟩).1 :=
              congrArg Subtype.val ((Equiv.eq_symm_apply ψ.toEquiv).mpr h10')
            exact hv_eq ▸ hv_pair
          · rcases mem_cycleEdge_iff.mp hψv_k with hnxt | hkfst
            · have hnxt' : ψ.toEquiv ⟨v, hvU₂⟩ =
                  ⟨(nextCycleIdx hp ⟨k, hkp⟩, ⟨0, by omega⟩), by simp⟩ := Subtype.ext hnxt
              exact Set.mem_singleton_iff.mpr
                (congrArg Subtype.val ((Equiv.eq_symm_apply ψ.toEquiv).mpr hnxt'))
            · exfalso; have := congrArg Fin.val (h0fst.symm.trans hkfst); dsimp at this; omega
        · have hψv_m : (ψ.toEquiv ⟨v, hvU₂⟩).1 ∈ cycleEdge r p hr hp m := by
            have hmem : (ψ.toEquiv ⟨v, hvU₂⟩).1 ∈ Hypergraph.mapSet ψ.toEquiv (f m) :=
              (Hypergraph.val_mem_mapSet_iff ψ.toEquiv ⟨v, hvU₂⟩).mpr hvg
            dsimp [f] at hmem
            rw [Hypergraph.mapSet_mapSet_symm ψ.toEquiv (fun _ _ ↦ by simp)] at hmem
            exact hmem
          rcases mem_cycleEdge_iff.mp hψv_k with hnxt | hkfst
          · have hnxt' : ψ.toEquiv ⟨v, hvU₂⟩ =
                ⟨(nextCycleIdx hp ⟨k, hkp⟩, ⟨0, by omega⟩), by simp⟩ := Subtype.ext hnxt
            exact Set.mem_singleton_iff.mpr
              (congrArg Subtype.val ((Equiv.eq_symm_apply ψ.toEquiv).mpr hnxt'))
          · exfalso
            rcases mem_cycleEdge_iff.mp hψv_m with hmnxt | hmfst
            · have hnxt_fst : (nextCycleIdx hp m).1 = k := by
                have := congrArg Prod.fst hmnxt; rw [hkfst] at this
                exact (congrArg Fin.val this).symm
              rw [nextCycleIdx_def] at hnxt_fst; dsimp at hnxt_fst
              by_cases hmp : m.1 + 1 < p
              · rw [Nat.mod_eq_of_lt hmp] at hnxt_fst; omega
              · have hm_eq : m.1 + 1 = p := by have := m.2; omega
                rw [hm_eq, Nat.mod_self] at hnxt_fst; omega
            · have := congrArg Fin.val (hkfst.symm.trans hmfst); dsimp at this; omega
      have hle1 : (ek ∩ ⋃₀ (T k \ {ek})).ncard ≤ 1 :=
        (Set.ncard_le_ncard hinter_sub (Set.finite_singleton z)).trans_eq (Set.ncard_singleton z)
      have heq_step := cycleExcess_sdiff_singleton_eq_of_ncard_inter_sUnion_le_one
        hV₁ hu₁ (hT_sub k) hek_T hle1
      rw [hek_sdiff, ← hpd] at heq_step
      exact heq_step.symm.trans (ih (by omega))
  have hfin := hstep (p - 1) le_rfl
  rw [show p - (p - 1) = 1 by omega, hT1, hTp, hex_sdiff, hC₁_sdiff_ex] at hfin
  omega

private lemma bicyclicBranchEnd_ne_centerPriv {r p : ℕ} {hp : 3 ≤ p} {b : Bool} {t : Fin p}
    {k : Fin (r - 2)} : bicyclicBranchEnd r p hp b t ≠ .centerPriv k := by
  rw [bicyclicBranchEnd_def]; split_ifs <;> simp

private def cycToBicyclic (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) (b : Bool) :
    Fin p × Fin (r - 1) → BicyclicVert r p
  | (i, j) =>
    if hi0 : i.1 = 0 then
      if hj0 : j.1 = 0 then .pole false else .centerPriv ⟨j.1 - 1, by omega⟩
    else if hj0 : j.1 = 0 then bicyclicBranchEnd r p hp b ⟨p - i.1, by omega⟩
    else .branchPriv b ⟨p - 1 - i.1, by omega⟩ ⟨j.1 - 1, by omega⟩

private lemma cycToBicyclic_zero_zero (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) (b : Bool) :
    cycToBicyclic r p hr hp b (⟨0, by omega⟩, ⟨0, by omega⟩) = .pole false := by
  simp [cycToBicyclic]

private lemma cycToBicyclic_one_zero (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) (b : Bool) :
    cycToBicyclic r p hr hp b (⟨1, by omega⟩, ⟨0, by omega⟩) = .pole true := by
  simp [cycToBicyclic]

private lemma cycToBicyclic_injective (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) (b : Bool) :
    Function.Injective (cycToBicyclic r p hr hp b) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
  have hi₁_lt := i₁.2; have hi₂_lt := i₂.2; have hj₁_lt := j₁.2; have hj₂_lt := j₂.2
  dsimp [cycToBicyclic] at hEq
  by_cases hi₁ : i₁.1 = 0 <;> by_cases hj₁ : j₁.1 = 0 <;>
    by_cases hi₂ : i₂.1 = 0 <;> by_cases hj₂ : j₂.1 = 0
  · exact Prod.ext (Fin.ext (hi₁.trans hi₂.symm)) (Fin.ext (hj₁.trans hj₂.symm))
  · simp [hi₁, hj₁, hi₂, hj₂] at hEq
  · simp only [hi₁, ↓reduceDIte, hj₁, hi₂, hj₂] at hEq
    rw [← bicyclicBranchEnd_zero r p hp b] at hEq
    rcases bicyclicBranchEnd_eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h12⟩
    · dsimp at h2; omega
    · dsimp at h1; omega
    · have h12v := congrArg Fin.val h12; dsimp at h12v; omega
  · simp [hi₁, hj₁, hi₂, hj₂] at hEq
  · simp [hi₁, hj₁, hi₂, hj₂] at hEq
  · simp only [hi₁, ↓reduceDIte, hj₁, hi₂, hj₂] at hEq
    have hj_eq := BicyclicVert.centerPriv.inj hEq
    have := congrArg Fin.val hj_eq; dsimp at this
    exact congrArg₂ Prod.mk (Fin.ext (hi₁.trans hi₂.symm)) (Fin.ext (by omega))
  · simp only [hi₁, ↓reduceDIte, hj₁, hi₂, hj₂] at hEq
    exact (bicyclicBranchEnd_ne_centerPriv hEq.symm).elim
  · simp [hi₁, hj₁, hi₂, hj₂] at hEq
  · simp only [hi₁, ↓reduceDIte, hj₁, hi₂, hj₂] at hEq
    rw [← bicyclicBranchEnd_zero r p hp b] at hEq
    rcases bicyclicBranchEnd_eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h12⟩
    · dsimp at h1; omega
    · dsimp at h2; omega
    · have h12v := congrArg Fin.val h12; dsimp at h12v; omega
  · simp only [hi₁, ↓reduceDIte, hj₁, hi₂, hj₂] at hEq
    exact (bicyclicBranchEnd_ne_centerPriv hEq).elim
  · simp only [hi₁, ↓reduceDIte, hj₁, hi₂, hj₂] at hEq
    rcases bicyclicBranchEnd_eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, h12⟩
    · dsimp at h1; omega
    · dsimp at h1 h2
      exact congrArg₂ Prod.mk (Fin.ext (by omega)) (Fin.ext (hj₁.trans hj₂.symm))
    · have h12v := congrArg Fin.val h12; dsimp at h12v
      exact congrArg₂ Prod.mk (Fin.ext (by omega)) (Fin.ext (hj₁.trans hj₂.symm))
  · simp only [hi₁, ↓reduceDIte, hj₁, hi₂, hj₂] at hEq
    exact (bicyclicBranchEnd_ne_branchPriv hEq).elim
  · simp [hi₁, hj₁, hi₂, hj₂] at hEq
  · simp [hi₁, hj₁, hi₂, hj₂] at hEq
  · simp only [hi₁, ↓reduceDIte, hj₁, hi₂, hj₂] at hEq
    exact (bicyclicBranchEnd_ne_branchPriv hEq.symm).elim
  · simp only [hi₁, ↓reduceDIte, hj₁, hi₂, hj₂] at hEq
    obtain ⟨_, hfi, hfj⟩ := BicyclicVert.branchPriv.inj hEq
    rw [Fin.ext_iff] at hfi hfj; dsimp at hfi hfj
    exact congrArg₂ Prod.mk (Fin.ext (by omega)) (Fin.ext (by omega))

private lemma cycToBicyclic_false_ne_true_of_notMem (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p)
    {q₁ q₂ : Fin p × Fin (r - 1)} (hq₂ : q₂ ∉ cycleEdge r p hr hp ⟨0, by omega⟩) :
    cycToBicyclic r p hr hp false q₁ ≠ cycToBicyclic r p hr hp true q₂ := by
  have hnxt0 : nextCycleIdx hp ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    ext; rw [nextCycleIdx_def]; dsimp; exact Nat.mod_eq_of_lt (by omega)
  rw [mem_cycleEdge_iff, hnxt0, not_or] at hq₂
  have hq2_i0 : q₂.1.1 ≠ 0 := fun h ↦ hq₂.2 (Fin.ext h)
  have hq2_ne10 : ¬ (q₂.1.1 = 1 ∧ q₂.2.1 = 0) := fun ⟨h1, h0⟩ ↦
    hq₂.1 (Prod.ext (Fin.ext h1) (Fin.ext h0))
  have hq2_val : (∃ t : Fin (p - 2), cycToBicyclic r p hr hp true q₂ = .branchLink true t) ∨
      (∃ j k, cycToBicyclic r p hr hp true q₂ = .branchPriv true j k) := by
    rcases q₂ with ⟨i₂, j₂⟩
    dsimp [cycToBicyclic] at hq2_i0 hq2_ne10 ⊢
    rw [dite_eq_right hq2_i0]
    by_cases hj2 : j₂.1 = 0
    · rw [dite_eq_left hj2, bicyclicBranchEnd_inner r p hp true
        (by dsimp; have := i₂.2; omega) (by dsimp; omega)]
      exact Or.inl ⟨_, rfl⟩
    · rw [dite_eq_right hj2]; exact Or.inr ⟨_, _, rfl⟩
  rcases hq2_val with ⟨t, ht⟩ | ⟨j, k, hjk⟩
  · rw [ht]; rcases q₁ with ⟨i₁, j₁⟩; dsimp [cycToBicyclic]
    split_ifs
    · simp
    · simp
    · rw [bicyclicBranchEnd_def]; split_ifs <;> simp
    · simp
  · rw [hjk]; rcases q₁ with ⟨i₁, j₁⟩; dsimp [cycToBicyclic]
    split_ifs
    · simp
    · simp
    · rw [bicyclicBranchEnd_def]; split_ifs <;> simp
    · simp

private lemma image_cycleEdge_cycToBicyclic (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) (b : Bool)
    (i : Fin p) :
    (cycleEdge r p hr hp i).image (cycToBicyclic r p hr hp b) =
      if hi0 : i.1 = 0 then bicyclicCenterEdge r p
      else bicyclicBranchEdge r p hp b ⟨p - 1 - i.1, by omega⟩ := by
  have hi_lt := i.2
  have hcard : #((cycleEdge r p hr hp i).image (cycToBicyclic r p hr hp b)) = r := by
    rw [Finset.card_image_of_injective _ (cycToBicyclic_injective r p hr hp b), card_cycleEdge]
  split_ifs with hi0
  · refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_)
      ((card_bicyclicCenterEdge r p (by omega)).trans hcard.symm).le
    rw [Finset.mem_image] at hw; obtain ⟨⟨a, c⟩, hac, rfl⟩ := hw
    rw [mem_cycleEdge_iff] at hac
    rcases hac with hac_eq | ha_fst
    · rcases Prod.mk.inj hac_eq with ⟨rfl, rfl⟩
      have hnxt0 : nextCycleIdx hp i = ⟨1, by omega⟩ := by
        ext; rw [nextCycleIdx_def]; dsimp; rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [hnxt0, cycToBicyclic_one_zero]; exact mem_bicyclicCenterEdge_iff.mpr (Or.inr (Or.inl rfl))
    · dsimp only at ha_fst; subst ha_fst
      dsimp [cycToBicyclic]; rw [dite_eq_left hi0]
      by_cases hc0 : c.1 = 0
      · rw [ite_eq_left hc0]; exact mem_bicyclicCenterEdge_iff.mpr (Or.inl rfl)
      · rw [ite_eq_right hc0]; exact mem_bicyclicCenterEdge_iff.mpr (Or.inr (Or.inr ⟨_, rfl⟩))
  · refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_)
      ((card_bicyclicBranchEdge r p (by omega) hp b _).trans hcard.symm).le
    rw [Finset.mem_image] at hw; obtain ⟨⟨a, c⟩, hac, rfl⟩ := hw
    rw [mem_cycleEdge_iff] at hac
    rcases hac with hac_eq | ha_fst
    · rcases Prod.mk.inj hac_eq with ⟨rfl, rfl⟩
      rw [mem_bicyclicBranchEdge_iff]
      by_cases hlast : i.1 + 1 < p
      · have hnxt : nextCycleIdx hp i = ⟨i.1 + 1, hlast⟩ := by
          ext; rw [nextCycleIdx_def]; exact Nat.mod_eq_of_lt hlast
        rw [hnxt]
        dsimp [cycToBicyclic]
        exact Or.inl (congrArg (bicyclicBranchEnd r p hp b) (Fin.ext (by dsimp; omega)))
      · have hnxt : nextCycleIdx hp i = ⟨0, by omega⟩ := by
          ext; rw [nextCycleIdx_def]; dsimp; rw [show i.1 + 1 = p by omega, Nat.mod_self]
        rw [hnxt, cycToBicyclic_zero_zero, ← bicyclicBranchEnd_zero r p hp b]
        exact Or.inl (congrArg (bicyclicBranchEnd r p hp b) (Fin.ext (by dsimp; omega)))
    · dsimp only at ha_fst; subst ha_fst
      dsimp [cycToBicyclic]; rw [dite_eq_right hi0]
      by_cases hc0 : c.1 = 0
      · rw [dite_eq_left hc0, mem_bicyclicBranchEdge_iff]
        exact Or.inr (Or.inl (congrArg (bicyclicBranchEnd r p hp b) (Fin.ext (by dsimp; omega))))
      · rw [dite_eq_right hc0, mem_bicyclicBranchEdge_iff]
        exact Or.inr (Or.inr ⟨⟨c.1 - 1, by omega⟩, rfl⟩)

/-- Structural recovery for $B_{p, p}^{2, 2}$ (`3 ≤ r`, `3 ≤ p`): every finite-vertex $r$-uniform
hypergraph `H₁` whose chromatic polynomial equals that of `bicyclicUniform r p hr hp` is isomorphic
to `(bicyclicUniform r p hr hp).toHypergraph`. -/
theorem iso_bicyclicUniform_of_chromaticPoly_eq {W : Type u} {H₁ : Hypergraph W}
    {r p : ℕ} (hr : 3 ≤ r) (hp : 3 ≤ p) (hV₁ : V(H₁).Finite) (hu₁ : H₁.IsUniform r)
    (heq : chromaticPoly.evalPoly H₁ = chromaticPoly.evalUniform (bicyclicUniform r p hr hp)) :
    Nonempty (H₁.Iso (bicyclicUniform r p hr hp).toHypergraph) := by
  classical
  set B := (bicyclicUniform r p hr hp).toHypergraph
  have hVB : V(B).Finite := Set.toFinite _
  have huB : B.IsUniform r := (bicyclicUniform r p hr hp).isUniform_toHypergraph
  have hordB : V(B).ncard = (2 * p - 1) * (r - 1) - 1 := order_bicyclicUniform r p hr hp
  have hszB : B.size = 2 * p - 1 := size_bicyclicUniform r p hr hp
  have hr_le_ordB : r ≤ V(B).ncard := by
    rw [hordB]
    have h5 : 5 ≤ 2 * p - 1 := by omega
    have hmul : 5 * (r - 1) ≤ (2 * p - 1) * (r - 1) := Nat.mul_le_mul_right (r - 1) h5
    omega
  have heq_poly : chromaticPoly.evalPoly H₁ = chromaticPoly.evalPoly B :=
    heq.trans (HypergraphPolynomial.evalUniform_def _ _)
  have hord₁ : V(H₁).ncard = (2 * p - 1) * (r - 1) - 1 := by
    rw [← natDegree_chromaticPoly_of_isUniform hV₁ hu₁ (by omega), heq_poly,
      natDegree_chromaticPoly_of_isUniform hVB huB (by omega), hordB]
  have hsz₁ : H₁.size = 2 * p - 1 := by
    have hc₁ := coeff_chromaticPoly_order_sub_pred_eq_neg_size hV₁ hu₁ (by omega)
      (by omega : r ≤ V(H₁).ncard)
    have hcB := coeff_chromaticPoly_order_sub_pred_eq_neg_size hVB huB (by omega) hr_le_ordB
    rw [heq_poly, hord₁, ← hordB, hcB, hszB] at hc₁
    omega
  have hcoeff1 : (chromaticPoly.evalPoly H₁).coeff 1 = -1 := by
    rw [heq]; exact coeff_one_chromaticPoly_bicyclicUniform r p hr hp
  have hconn₁ : H₁.IsConnected := isConnected_of_coeff_one_ne_zero hV₁
    (by have := hr_le_ordB; omega) (by rw [hcoeff1]; norm_num)
  have hexE₁ : cycleExcess H₁ r E(H₁) = 2 := by
    have hc := componentCount_add_mul_eq_order_add_cycleExcess hV₁ hu₁ Set.Subset.rfl
    rw [H₁.spanningSub_edgeSet_self,
      (Hypergraph.isConnected_iff_componentCount_eq_one H₁).mp hconn₁,
      ← Hypergraph.size_def, hsz₁, hord₁, hordB.symm] at hc
    have hpos : 1 ≤ (2 * p - 1) * (r - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hmul₁ := mul_X_sub_one_excessQuotPoly hV₁ hu₁ (by omega) (by omega : 1 ≤ 2 * p - 1)
    hord₁ hsz₁ hexE₁
  have hmulB := mul_X_sub_one_excessQuotPoly hVB huB (by omega) (by omega : 1 ≤ 2 * p - 1)
    hordB hszB (cycleExcess_bicyclicUniform_full r p hr hp)
  have hquot_eq : excessQuotPoly H₁ r (2 * p - 1) = excessQuotPoly B r (2 * p - 1) := by
    refine mul_left_cancel₀ (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℤ)) ?_
    rw [hmul₁, hmulB, heq_poly]
  have hcnt := excessCount_eq_of_excessQuotPoly_eq hr hquot_eq
  have hE₁fin : E(H₁).Finite := H₁.finite_edgeSet_of_finite_vertexSet hV₁
  have hex_ssub_le1 : ∀ S, S ⊂ E(H₁) → cycleExcess H₁ r S ≤ 1 := fun S hS_ssub ↦ by
    have hSE : S ⊆ E(H₁) := hS_ssub.subset
    have hle2 : cycleExcess H₁ r S ≤ 2 :=
      hexE₁ ▸ cycleExcess_mono hV₁ hu₁ hSE Set.Subset.rfl
    by_contra hgt1
    have hex2 : cycleExcess H₁ r S = 2 := by omega
    have hk_lt : S.ncard < 2 * p - 1 := by
      have hle := Set.ncard_le_ncard hSE hE₁fin
      rw [← Hypergraph.size_def, hsz₁] at hle
      refine lt_of_le_of_ne hle fun hEq ↦ hS_ssub.ne ?_
      exact Set.eq_of_subset_of_ncard_le hSE (by rw [← Hypergraph.size_def, hsz₁, hEq]) hE₁fin
    have hpos : 0 < excessCount H₁ r S.ncard 2 := by
      have hSfin : {T : Set (Set W) | T ⊆ E(H₁) ∧ T.ncard = S.ncard ∧
          cycleExcess H₁ r T = 2}.Finite := hE₁fin.powerset.subset fun _ h ↦ h.1
      rw [excessCount_def]
      exact (Set.ncard_pos hSfin).mpr ⟨S, hSE, rfl, hex2⟩
    rw [(hcnt S.ncard hk_lt.le).2, excessCount_bicyclic_lt_two hr hp hk_lt] at hpos
    omega
  have hsmall : ∀ S ⊆ E(H₁), S.ncard < p → cycleExcess H₁ r S = 0 := fun S hSE hSlt ↦ by
    have hssub : S ⊂ E(H₁) := ⟨hSE, fun hE_sub ↦ by
      have hle := Set.ncard_le_ncard hE_sub (hE₁fin.subset hSE)
      rw [← Hypergraph.size_def, hsz₁] at hle; omega⟩
    have hle1 := hex_ssub_le1 S hssub
    by_contra hne0
    have hex1 : cycleExcess H₁ r S = 1 := by omega
    have hpos : 0 < excessCount H₁ r S.ncard 1 := by
      have hSfin : {T : Set (Set W) | T ⊆ E(H₁) ∧ T.ncard = S.ncard ∧
          cycleExcess H₁ r T = 1}.Finite := hE₁fin.powerset.subset fun _ h ↦ h.1
      rw [excessCount_def]
      exact (Set.ncard_pos hSfin).mpr ⟨S, hSE, rfl, hex1⟩
    rw [(hcnt S.ncard (by omega)).1, excessCount_bicyclic_lt_p hr hp hSlt] at hpos
    omega
  have hcnt_p : {S : Set (Set W) | S ⊆ E(H₁) ∧ S.ncard = p ∧ cycleExcess H₁ r S = 1}.ncard = 2 := by
    rw [← excessCount_def, (hcnt p (by omega)).1, excessCount_bicyclic_eq_p hr hp]
  have hFam_fin : {S : Set (Set W) | S ⊆ E(H₁) ∧ S.ncard = p ∧ cycleExcess H₁ r S = 1}.Finite :=
    hE₁fin.powerset.subset fun _ ⟨h, _⟩ ↦ h
  obtain ⟨C₁, hC₁_mem⟩ := (Set.ncard_pos hFam_fin).mp (by omega)
  have hgt1 : 1 < ({S : Set (Set W) | S ⊆ E(H₁) ∧ S.ncard = p ∧ cycleExcess H₁ r S = 1}).ncard := by
    omega
  obtain ⟨C₂, hC₂_mem, hC₂_ne⟩ := Set.exists_ne_of_one_lt_ncard hgt1 C₁
  obtain ⟨hC₁E, hC₁_card, hC₁_ex⟩ := hC₁_mem
  obtain ⟨hC₂E, hC₂_card, hC₂_ex⟩ := hC₂_mem
  have hC₁fin : C₁.Finite := hE₁fin.subset hC₁E
  have hC₂fin : C₂.Finite := hE₁fin.subset hC₂E
  have hC₁₂_inter_lt : (C₁ ∩ C₂).ncard < p := by
    have hle := Set.ncard_le_ncard (Set.inter_subset_left (s := C₁) (t := C₂)) hC₁fin
    rw [hC₁_card] at hle
    refine lt_of_le_of_ne hle fun hEq ↦ hC₂_ne.symm ?_
    have hEq₁ : C₁ ∩ C₂ = C₁ :=
      Set.eq_of_subset_of_ncard_le Set.inter_subset_left (by rw [hC₁_card, hEq]) hC₁fin
    exact Set.eq_of_subset_of_ncard_le (hEq₁ ▸ Set.inter_subset_right)
      (by rw [hC₁_card, hC₂_card]) hC₂fin
  have hC₁₂_inter_ex : cycleExcess H₁ r (C₁ ∩ C₂) = 0 :=
    hsmall (C₁ ∩ C₂) (Set.inter_subset_left.trans hC₁E) hC₁₂_inter_lt
  have hsup := cycleExcess_supermodular hV₁ hu₁ (by omega) hC₁E hC₂E
  rw [hC₁_ex, hC₂_ex, hC₁₂_inter_ex, add_zero] at hsup
  have hC₁₂_union : C₁ ∪ C₂ = E(H₁) := by
    by_contra hneE
    have hle1 := hex_ssub_le1 (C₁ ∪ C₂) ⟨Set.union_subset hC₁E hC₂E,
      fun hsub ↦ hneE (Set.Subset.antisymm (Set.union_subset hC₁E hC₂E) hsub)⟩
    omega
  have hC₁₂_inter_card : (C₁ ∩ C₂).ncard = 1 := by
    have h := ncard_union_add_inter_local hC₁fin hC₂fin
    rw [hC₁₂_union, ← Hypergraph.size_def, hsz₁, hC₁_card, hC₂_card] at h; omega
  obtain ⟨e₀, he₀_eq⟩ := Set.ncard_eq_one.mp hC₁₂_inter_card
  have he₀₁ : e₀ ∈ C₁ := (he₀_eq ▸ Set.mem_singleton e₀).1
  have he₀₂ : e₀ ∈ C₂ := (he₀_eq ▸ Set.mem_singleton e₀).2
  have hex_pred_eq :
      {S : Set (Set W) | S ⊆ E(H₁) ∧ S.ncard = 2 * p - 2 ∧ cycleExcess H₁ r S = 1} =
        {S : Set (Set W) | S ⊆ E(H₁) ∧ S.ncard = 2 * p - 2} := by
    refine Set.eq_of_subset_of_ncard_le (fun _ ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩) ?_
      (hE₁fin.powerset.subset fun _ ⟨h, _⟩ ↦ h)
    have h1 : ({S : Set (Set W) | S ⊆ E(H₁) ∧ S.ncard = 2 * p - 2 ∧
        cycleExcess H₁ r S = 1}).ncard = 2 * p - 1 := by
      rw [← excessCount_def, (hcnt (2 * p - 2) (by omega)).1, excessCount_bicyclic_eq_pred hr hp]
    have h2 := ncard_sdiff_singleton_powerset hE₁fin (m := 2 * p - 1) hsz₁ (by omega)
    rw [show 2 * p - 1 - 1 = 2 * p - 2 by omega] at h2
    omega
  have hex_sdiff : cycleExcess H₁ r (E(H₁) \ {e₀}) = 1 := by
    have hmem : E(H₁) \ {e₀} ∈ {S : Set (Set W) | S ⊆ E(H₁) ∧ S.ncard = 2 * p - 2} := by
      refine ⟨Set.sdiff_subset, ?_⟩
      rw [Set.ncard_sdiff_singleton_of_mem (hC₁E he₀₁), ← Hypergraph.size_def, hsz₁]; omega
    rw [← hex_pred_eq] at hmem; exact hmem.2.2
  have hC₁_sdiff_ex : cycleExcess H₁ r (C₁ \ {e₀}) = 0 := by
    refine hsmall (C₁ \ {e₀}) (Set.sdiff_subset.trans hC₁E) ?_
    rw [Set.ncard_sdiff_singleton_of_mem he₀₁, hC₁_card]; omega
  obtain ⟨hU₁_card, ⟨φ₁⟩⟩ := subCycle_iso_looseCycle hr hp hV₁ hu₁ hC₁E hC₁_card hC₁_ex hsmall
  obtain ⟨hU₂_card, ⟨φ₂⟩⟩ := subCycle_iso_looseCycle hr hp hV₁ hu₁ hC₂E hC₂_card hC₂_ex hsmall
  let G₁ : Hypergraph W := ⟨⋃₀ C₁, C₁, fun _ he ↦ Set.subset_sUnion_of_mem he⟩
  let G₂ : Hypergraph W := ⟨⋃₀ C₂, C₂, fun _ he ↦ Set.subset_sUnion_of_mem he⟩
  have hU₁sub : ⋃₀ C₁ ⊆ V(H₁) := fun _ ⟨e, he, hv⟩ ↦ H₁.mem_vertexSet_of_mem_edgeSet (hC₁E he) hv
  have hU₂sub : ⋃₀ C₂ ⊆ V(H₁) := fun _ ⟨e, he, hv⟩ ↦ H₁.mem_vertexSet_of_mem_edgeSet (hC₂E he) hv
  have hU₁fin : (⋃₀ C₁).Finite := hV₁.subset hU₁sub
  have hU₂fin : (⋃₀ C₂).Finite := hV₁.subset hU₂sub
  have hU₁₂_union : ⋃₀ C₁ ∪ ⋃₀ C₂ = V(H₁) := by
    rw [← Set.sUnion_union, hC₁₂_union, sUnion_edgeSet_eq_vertexSet_of_isConnected hV₁ hconn₁
      (by have := hr_le_ordB; omega)]
  have hU₁₂_inter_card : (⋃₀ C₁ ∩ ⋃₀ C₂).ncard = r := by
    have h := ncard_union_add_inter_local hU₁fin hU₂fin
    have h12 : (⋃₀ C₁).ncard = p * (r - 1) := hU₁_card
    have h22 : (⋃₀ C₂).ncard = p * (r - 1) := hU₂_card
    rw [hU₁₂_union, hord₁, h12, h22] at h
    have hmul2 : p * (r - 1) + p * (r - 1) = (2 * p - 1) * (r - 1) + (r - 1) := by
      have hp1 : 2 * p = (2 * p - 1) + 1 := by omega
      calc p * (r - 1) + p * (r - 1) = (2 * p) * (r - 1) := by ring
        _ = ((2 * p - 1) + 1) * (r - 1) := congrArg (· * (r - 1)) hp1
        _ = (2 * p - 1) * (r - 1) + (r - 1) := by ring
    omega
  have he₀_sub_inter : e₀ ⊆ ⋃₀ C₁ ∩ ⋃₀ C₂ :=
    Set.subset_inter (Set.subset_sUnion_of_mem he₀₁) (Set.subset_sUnion_of_mem he₀₂)
  have hU₁₂_inter : ⋃₀ C₁ ∩ ⋃₀ C₂ = e₀ :=
    (Set.eq_of_subset_of_ncard_le he₀_sub_inter
      (by rw [hU₁₂_inter_card, hu₁.ncard_eq (hC₁E he₀₁)]) (hU₁fin.inter_of_left _)).symm
  obtain ⟨ψ₁, hψ₁_map⟩ := exists_iso_looseCycle_map_edge hr hp φ₁ he₀₁
  obtain ⟨ψ₂₀, hψ₂₀_map⟩ := exists_iso_looseCycle_map_edge hr hp φ₂ he₀₂
  let x₁ : W := (ψ₁.toEquiv.symm ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp⟩).1
  let y₁ : W := (ψ₁.toEquiv.symm ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by simp⟩).1
  have hpole₁ : e₀ ∩ ⋃₀ (C₁ \ {e₀}) = {x₁, y₁} :=
    edge_inter_sUnion_sdiff_eq_pair hr hp ψ₁ he₀₁ hψ₁_map
  have hxy₁_ne : x₁ ≠ y₁ := fun h ↦ by
    have hs := ψ₁.toEquiv.symm.injective (Subtype.ext h)
    have := congrArg (fun q : V((looseCycleUniform r p hr hp).toHypergraph) ↦ q.1.1.1) hs
    simp at this
  let x₂₀ : W := (ψ₂₀.toEquiv.symm ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp⟩).1
  let y₂₀ : W := (ψ₂₀.toEquiv.symm ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by simp⟩).1
  have hxy₂₀_ne : x₂₀ ≠ y₂₀ := fun h ↦ by
    have hs := ψ₂₀.toEquiv.symm.injective (Subtype.ext h)
    have := congrArg (fun q : V((looseCycleUniform r p hr hp).toHypergraph) ↦ q.1.1.1) hs
    simp at this
  have hpair_eq : ({x₁, y₁} : Set W) = {x₂₀, y₂₀} := by
    by_contra hne_pair
    have hnot_both : ¬ (x₂₀ ∈ ({x₁, y₁} : Set W) ∧ y₂₀ ∈ ({x₁, y₁} : Set W)) := by
      rintro ⟨hx, hy⟩; apply hne_pair; symm
      refine Set.eq_of_subset_of_ncard_le (fun z hz ↦ by rcases hz with rfl | rfl <;> assumption)
        (by rw [Set.ncard_pair hxy₁_ne, Set.ncard_pair hxy₂₀_ne]) (Set.toFinite _)
    by_cases hy2 : y₂₀ ∈ ({x₁, y₁} : Set W)
    · have hx2 : x₂₀ ∉ ({x₁, y₁} : Set W) := fun hx ↦ hnot_both ⟨hx, hy2⟩
      let ψ₂' := ψ₂₀.trans (flipCycleIso r p hr hp)
      have hψ₂'_map : Hypergraph.mapSet ψ₂'.toEquiv e₀ =
          (cycleEdge r p hr hp ⟨0, by omega⟩ : Set (Fin p × Fin (r - 1))) := by
        rw [Hypergraph.Iso.trans_toEquiv, Hypergraph.mapSet_trans, hψ₂₀_map,
          mapSet_flipCycleIso_cycleEdge_zero]
      have hy'_eq : (ψ₂'.toEquiv.symm ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by simp⟩).1 = x₂₀ := by
        dsimp [ψ₂', x₂₀]
        have hfl : (flipCycleIso r p hr hp).toEquiv.symm
            ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by simp⟩ =
            ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp⟩ :=
          (Equiv.symm_apply_eq _).mpr (Subtype.ext (flipCycleIso_apply_zero_zero r p hr hp).symm)
        rw [hfl]
      exact peel_branch_contradiction hr hp hV₁ hu₁ hC₁E hC₂E hC₁₂_union he₀_eq hU₁₂_inter
        hpole₁ hex_sdiff hC₁_sdiff_ex ψ₂' hψ₂'_map (hy'_eq ▸ hx2)
    · exact peel_branch_contradiction hr hp hV₁ hu₁ hC₁E hC₂E hC₁₂_union he₀_eq hU₁₂_inter
        hpole₁ hex_sdiff hC₁_sdiff_ex ψ₂₀ hψ₂₀_map hy2
  have hxy₂₀_mem : x₂₀ ∈ ({x₁, y₁} : Set W) := by rw [hpair_eq]; exact Or.inl rfl
  obtain ⟨ψ₂, hψ₂_map, hx_align, hy_align⟩ :
      ∃ ψ₂ : G₂.Iso (looseCycleUniform r p hr hp).toHypergraph,
        Hypergraph.mapSet ψ₂.toEquiv e₀ =
          (cycleEdge r p hr hp ⟨0, by omega⟩ : Set (Fin p × Fin (r - 1))) ∧
        (ψ₂.toEquiv.symm ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp⟩).1 = x₁ ∧
        (ψ₂.toEquiv.symm ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by simp⟩).1 = y₁ := by
    rcases hxy₂₀_mem with hxx | hxy
    · refine ⟨ψ₂₀, hψ₂₀_map, hxx, ?_⟩
      have hy_mem : y₂₀ ∈ ({x₁, y₁} : Set W) := by rw [hpair_eq]; exact Or.inr rfl
      exact hy_mem.resolve_left (fun h ↦ hxy₂₀_ne (hxx.trans h.symm))
    · let ψ₂' := ψ₂₀.trans (flipCycleIso r p hr hp)
      have hψ₂'_map : Hypergraph.mapSet ψ₂'.toEquiv e₀ =
          (cycleEdge r p hr hp ⟨0, by omega⟩ : Set (Fin p × Fin (r - 1))) := by
        rw [Hypergraph.Iso.trans_toEquiv, Hypergraph.mapSet_trans, hψ₂₀_map,
          mapSet_flipCycleIso_cycleEdge_zero]
      have hx' : (ψ₂'.toEquiv.symm ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp⟩).1 = y₂₀ := by
        dsimp [ψ₂', y₂₀]
        have hfl : (flipCycleIso r p hr hp).toEquiv.symm
            ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp⟩ =
            ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by simp⟩ :=
          (Equiv.symm_apply_eq _).mpr (Subtype.ext (flipCycleIso_apply_one_zero r p hr hp).symm)
        rw [hfl]
      have hy' : (ψ₂'.toEquiv.symm ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by simp⟩).1 = x₂₀ := by
        dsimp [ψ₂', x₂₀]
        have hfl : (flipCycleIso r p hr hp).toEquiv.symm
            ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by simp⟩ =
            ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp⟩ :=
          (Equiv.symm_apply_eq _).mpr (Subtype.ext (flipCycleIso_apply_zero_zero r p hr hp).symm)
        rw [hfl]
      have hy_mem : y₂₀ ∈ ({x₁, y₁} : Set W) := by rw [hpair_eq]; exact Or.inr rfl
      exact ⟨ψ₂', hψ₂'_map, hx'.trans (hy_mem.resolve_right (fun h ↦ hxy₂₀_ne (hxy.trans h.symm))),
        hy'.trans hxy⟩
  have hpole₂ : e₀ ∩ ⋃₀ (C₂ \ {e₀}) = {x₁, y₁} := by
    rw [edge_inter_sUnion_sdiff_eq_pair hr hp ψ₂ he₀₂ hψ₂_map, hx_align, hy_align]
  let fVert : V(H₁) → BicyclicVert r p := fun w ↦
    if hw₁ : w.1 ∈ ⋃₀ C₁ then
      cycToBicyclic r p hr hp false (ψ₁.toEquiv ⟨w.1, hw₁⟩).1
    else
      have hw₂ : w.1 ∈ ⋃₀ C₂ := (hU₁₂_union.symm.subset w.2).resolve_left hw₁
      cycToBicyclic r p hr hp true (ψ₂.toEquiv ⟨w.1, hw₂⟩).1
  have hfVert_inj : Function.Injective fVert := fun w₁ w₂ hEq ↦ by
    dsimp [fVert] at hEq
    by_cases h1 : w₁.1 ∈ ⋃₀ C₁ <;> by_cases h2 : w₂.1 ∈ ⋃₀ C₁
    · rw [dite_eq_left h1, dite_eq_left h2] at hEq
      have hψ := congrArg Subtype.val
        (ψ₁.toEquiv.injective (Subtype.ext (cycToBicyclic_injective r p hr hp false hEq)))
      exact Subtype.ext hψ
    · rw [dite_eq_left h1, dite_eq_right h2] at hEq
      have hw₂_U₂ : w₂.1 ∈ ⋃₀ C₂ := (hU₁₂_union.symm.subset w₂.2).resolve_left h2
      have hw₂_not_e₀ : w₂.1 ∉ e₀ := fun he ↦ h2 (Set.subset_sUnion_of_mem he₀₁ he)
      have hnot_c0 : (ψ₂.toEquiv ⟨w₂.1, hw₂_U₂⟩).1 ∉
          cycleEdge r p hr hp ⟨0, by omega⟩ := fun hmem ↦ hw₂_not_e₀ <| by
        have hmem' : (ψ₂.toEquiv ⟨w₂.1, hw₂_U₂⟩).1 ∈ Hypergraph.mapSet ψ₂.toEquiv e₀ :=
          hψ₂_map ▸ hmem
        exact (Hypergraph.val_mem_mapSet_iff ψ₂.toEquiv ⟨w₂.1, hw₂_U₂⟩).mp hmem'
      exact (cycToBicyclic_false_ne_true_of_notMem r p hr hp hnot_c0 hEq).elim
    · rw [dite_eq_right h1, dite_eq_left h2] at hEq
      have hw₁_U₂ : w₁.1 ∈ ⋃₀ C₂ := (hU₁₂_union.symm.subset w₁.2).resolve_left h1
      have hw₁_not_e₀ : w₁.1 ∉ e₀ := fun he ↦ h1 (Set.subset_sUnion_of_mem he₀₁ he)
      have hnot_c0 : (ψ₂.toEquiv ⟨w₁.1, hw₁_U₂⟩).1 ∉
          cycleEdge r p hr hp ⟨0, by omega⟩ := fun hmem ↦ hw₁_not_e₀ <| by
        have hmem' : (ψ₂.toEquiv ⟨w₁.1, hw₁_U₂⟩).1 ∈ Hypergraph.mapSet ψ₂.toEquiv e₀ :=
          hψ₂_map ▸ hmem
        exact (Hypergraph.val_mem_mapSet_iff ψ₂.toEquiv ⟨w₁.1, hw₁_U₂⟩).mp hmem'
      exact (cycToBicyclic_false_ne_true_of_notMem r p hr hp hnot_c0 hEq.symm).elim
    · rw [dite_eq_right h1, dite_eq_right h2] at hEq
      have hw₁_U₂ : w₁.1 ∈ ⋃₀ C₂ := (hU₁₂_union.symm.subset w₁.2).resolve_left h1
      have hw₂_U₂ : w₂.1 ∈ ⋃₀ C₂ := (hU₁₂_union.symm.subset w₂.2).resolve_left h2
      have hψ := congrArg Subtype.val
        (ψ₂.toEquiv.injective (Subtype.ext (cycToBicyclic_injective r p hr hp true hEq)))
      exact Subtype.ext hψ
  have : Finite V(H₁) := hV₁.to_subtype
  let _ : Fintype V(H₁) := Fintype.ofFinite V(H₁)
  have hcard_eq : Fintype.card V(H₁) = Fintype.card (BicyclicVert r p) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hord₁, card_bicyclicVert r p hr hp]
  let fEquiv : V(H₁) ≃ BicyclicVert r p :=
    Equiv.ofBijective fVert ((Fintype.bijective_iff_injective_and_card fVert).mpr
      ⟨hfVert_inj, hcard_eq⟩)
  let vEquiv : V(H₁) ≃ V(B) := fEquiv.trans (univVertexSetEquiv (bicyclicUniform r p hr hp)).symm
  have hv_apply : ∀ w : V(H₁), (vEquiv w : BicyclicVert r p) = fVert w := fun _ ↦ rfl
  have hmap_sub : Hypergraph.mapSet vEquiv '' E(H₁) ⊆ E(B) := by
    rintro _ ⟨e, heE, rfl⟩
    rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet, edges_bicyclicUniform]
    rcases hC₁₂_union ▸ heE with he₁ | he₂
    · have himg : Hypergraph.mapSet ψ₁.toEquiv e ∈
          E((looseCycleUniform r p hr hp).toHypergraph) :=
        ψ₁.map_edgeSet ▸ Set.mem_image_of_mem _ he₁
      rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet, edges_looseCycleUniform] at himg
      obtain ⟨g, hg, hi_eq⟩ := himg
      rw [Finset.mem_image] at hg
      obtain ⟨i, -, rfl⟩ := hg
      have hmap_e : Hypergraph.mapSet vEquiv e =
          (((cycleEdge r p hr hp i).image (cycToBicyclic r p hr hp false) :
            Finset (BicyclicVert r p)) : Set (BicyclicVert r p)) := by
        ext z; simp only [Hypergraph.mem_mapSet_iff, hv_apply, Finset.mem_coe, Finset.mem_image]
        constructor
        · rintro ⟨w, hw_e, rfl⟩
          have hw₁ : w.1 ∈ ⋃₀ C₁ := Set.subset_sUnion_of_mem he₁ hw_e
          have hwt : fVert w = cycToBicyclic r p hr hp false (ψ₁.toEquiv ⟨w.1, hw₁⟩).1 := by
            dsimp [fVert]; rw [dite_eq_left hw₁]
          refine ⟨(ψ₁.toEquiv ⟨w.1, hw₁⟩).1, ?_, hwt.symm⟩
          have hmem : (ψ₁.toEquiv ⟨w.1, hw₁⟩).1 ∈ Hypergraph.mapSet ψ₁.toEquiv e :=
            (Hypergraph.val_mem_mapSet_iff ψ₁.toEquiv ⟨w.1, hw₁⟩).mpr hw_e
          rwa [← hi_eq, Finset.mem_coe] at hmem
        · rintro ⟨q, hq_c, rfl⟩
          have hq_map : q ∈ Hypergraph.mapSet ψ₁.toEquiv e := hi_eq ▸ hq_c
          have hw_e : (ψ₁.toEquiv.symm ⟨q, by simp⟩).1 ∈ e := by
            rw [← Hypergraph.val_mem_mapSet_iff ψ₁.toEquiv (ψ₁.toEquiv.symm ⟨q, by simp⟩)]
            simpa using hq_map
          have hw₁ : (ψ₁.toEquiv.symm ⟨q, by simp⟩).1 ∈ ⋃₀ C₁ :=
            Set.subset_sUnion_of_mem he₁ hw_e
          refine ⟨⟨_, H₁.mem_vertexSet_of_mem_edgeSet heE hw_e⟩, hw_e, ?_⟩
          dsimp [fVert]; rw [dite_eq_left hw₁]
          exact congrArg (cycToBicyclic r p hr hp false)
            (congrArg Subtype.val (ψ₁.toEquiv.apply_symm_apply ⟨q, by simp⟩))
      rw [hmap_e, image_cycleEdge_cycToBicyclic]
      split_ifs
      · exact ⟨bicyclicCenterEdge r p, mem_bicyclicEdges_iff.mpr (Or.inl rfl), rfl⟩
      · exact ⟨_, mem_bicyclicEdges_iff.mpr (Or.inr ⟨false, _, rfl⟩), rfl⟩
    · by_cases he₀_eq' : e = e₀
      · subst he₀_eq'
        have hmap_e : Hypergraph.mapSet vEquiv e =
            (((cycleEdge r p hr hp ⟨0, by omega⟩).image (cycToBicyclic r p hr hp false) :
              Finset (BicyclicVert r p)) : Set (BicyclicVert r p)) := by
          ext z; simp only [Hypergraph.mem_mapSet_iff, hv_apply, Finset.mem_coe, Finset.mem_image]
          constructor
          · rintro ⟨w, hw_e, rfl⟩
            have hw₁ : w.1 ∈ ⋃₀ C₁ := Set.subset_sUnion_of_mem he₀₁ hw_e
            have hwt : fVert w = cycToBicyclic r p hr hp false (ψ₁.toEquiv ⟨w.1, hw₁⟩).1 := by
              dsimp [fVert]; rw [dite_eq_left hw₁]
            refine ⟨(ψ₁.toEquiv ⟨w.1, hw₁⟩).1, ?_, hwt.symm⟩
            have hmem : (ψ₁.toEquiv ⟨w.1, hw₁⟩).1 ∈ Hypergraph.mapSet ψ₁.toEquiv e :=
              (Hypergraph.val_mem_mapSet_iff ψ₁.toEquiv ⟨w.1, hw₁⟩).mpr hw_e
            rwa [hψ₁_map, Finset.mem_coe] at hmem
          · rintro ⟨q, hq_c, rfl⟩
            have hq_map : q ∈ Hypergraph.mapSet ψ₁.toEquiv e := hψ₁_map ▸ hq_c
            have hw_e : (ψ₁.toEquiv.symm ⟨q, by simp⟩).1 ∈ e := by
              rw [← Hypergraph.val_mem_mapSet_iff ψ₁.toEquiv (ψ₁.toEquiv.symm ⟨q, by simp⟩)]
              simpa using hq_map
            have hw₁ : (ψ₁.toEquiv.symm ⟨q, by simp⟩).1 ∈ ⋃₀ C₁ :=
              Set.subset_sUnion_of_mem he₀₁ hw_e
            refine ⟨⟨_, H₁.mem_vertexSet_of_mem_edgeSet heE hw_e⟩, hw_e, ?_⟩
            dsimp [fVert]; rw [dite_eq_left hw₁]
            exact congrArg (cycToBicyclic r p hr hp false)
              (congrArg Subtype.val (ψ₁.toEquiv.apply_symm_apply ⟨q, by simp⟩))
        rw [hmap_e, image_cycleEdge_cycToBicyclic, dite_eq_left rfl]
        exact ⟨bicyclicCenterEdge r p, mem_bicyclicEdges_iff.mpr (Or.inl rfl), rfl⟩
      · have himg : Hypergraph.mapSet ψ₂.toEquiv e ∈
            E((looseCycleUniform r p hr hp).toHypergraph) :=
          ψ₂.map_edgeSet ▸ Set.mem_image_of_mem _ he₂
        rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet, edges_looseCycleUniform] at himg
        obtain ⟨g, hg, hi_eq⟩ := himg
        rw [Finset.mem_image] at hg
        obtain ⟨i, -, rfl⟩ := hg
        have hi0 : i.1 ≠ 0 := fun hi ↦ he₀_eq' <| by
          have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
          rw [hi', ← hψ₂_map] at hi_eq
          have h := congrArg (Hypergraph.mapSet ψ₂.toEquiv.symm) hi_eq
          rw [Hypergraph.mapSet_symm_mapSet ψ₂.toEquiv (G₂.subset_vertexSet_of_mem_edgeSet he₀₂),
            Hypergraph.mapSet_symm_mapSet ψ₂.toEquiv (G₂.subset_vertexSet_of_mem_edgeSet he₂)] at h
          exact h.symm
        have hf_on_e : ∀ (w : V(H₁)) (hw_e : w.1 ∈ e),
            fVert w = cycToBicyclic r p hr hp true
              (ψ₂.toEquiv ⟨w.1, Set.subset_sUnion_of_mem he₂ hw_e⟩).1 := fun w hw_e ↦ by
          by_cases hw₁ : w.1 ∈ ⋃₀ C₁
          · have hw_inter : w.1 ∈ ⋃₀ C₁ ∩ ⋃₀ C₂ := ⟨hw₁, Set.subset_sUnion_of_mem he₂ hw_e⟩
            rw [hU₁₂_inter] at hw_inter
            have hw_pole : w.1 ∈ ({x₁, y₁} : Set W) := by
              rw [← hpole₂]
              exact ⟨hw_inter, Set.mem_sUnion_of_mem hw_e ⟨he₂, he₀_eq'⟩⟩
            dsimp [fVert]; rw [dite_eq_left hw₁]
            rcases hw_pole with hwx | hwy
            · have h1' : (⟨w.1, hw₁⟩ : V(G₁)) =
                  ψ₁.toEquiv.symm ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp⟩ := Subtype.ext hwx
              have h1 : (ψ₁.toEquiv ⟨w.1, hw₁⟩).1 = (⟨0, by omega⟩, ⟨0, by omega⟩) :=
                congrArg Subtype.val ((Equiv.eq_symm_apply ψ₁.toEquiv).mp h1')
              have h2' : (⟨w.1, Set.subset_sUnion_of_mem he₂ hw_e⟩ : V(G₂)) =
                  ψ₂.toEquiv.symm ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp⟩ :=
                Subtype.ext (hwx.trans hx_align.symm)
              have h2 : (ψ₂.toEquiv ⟨w.1, Set.subset_sUnion_of_mem he₂ hw_e⟩).1 =
                  (⟨0, by omega⟩, ⟨0, by omega⟩) :=
                congrArg Subtype.val ((Equiv.eq_symm_apply ψ₂.toEquiv).mp h2')
              rw [h1, h2, cycToBicyclic_zero_zero, cycToBicyclic_zero_zero]
            · rw [Set.mem_singleton_iff] at hwy
              have h1' : (⟨w.1, hw₁⟩ : V(G₁)) =
                  ψ₁.toEquiv.symm ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by simp⟩ := Subtype.ext hwy
              have h1 : (ψ₁.toEquiv ⟨w.1, hw₁⟩).1 = (⟨1, by omega⟩, ⟨0, by omega⟩) :=
                congrArg Subtype.val ((Equiv.eq_symm_apply ψ₁.toEquiv).mp h1')
              have h2' : (⟨w.1, Set.subset_sUnion_of_mem he₂ hw_e⟩ : V(G₂)) =
                  ψ₂.toEquiv.symm ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by simp⟩ :=
                Subtype.ext (hwy.trans hy_align.symm)
              have h2 : (ψ₂.toEquiv ⟨w.1, Set.subset_sUnion_of_mem he₂ hw_e⟩).1 =
                  (⟨1, by omega⟩, ⟨0, by omega⟩) :=
                congrArg Subtype.val ((Equiv.eq_symm_apply ψ₂.toEquiv).mp h2')
              rw [h1, h2, cycToBicyclic_one_zero, cycToBicyclic_one_zero]
          · dsimp [fVert]; rw [dite_eq_right hw₁]
        have hmap_e : Hypergraph.mapSet vEquiv e =
            (((cycleEdge r p hr hp i).image (cycToBicyclic r p hr hp true) :
              Finset (BicyclicVert r p)) : Set (BicyclicVert r p)) := by
          ext z; simp only [Hypergraph.mem_mapSet_iff, hv_apply, Finset.mem_coe, Finset.mem_image]
          constructor
          · rintro ⟨w, hw_e, rfl⟩
            have hwt := hf_on_e w hw_e
            refine ⟨(ψ₂.toEquiv ⟨w.1, Set.subset_sUnion_of_mem he₂ hw_e⟩).1, ?_, hwt.symm⟩
            have hmem : (ψ₂.toEquiv ⟨w.1, Set.subset_sUnion_of_mem he₂ hw_e⟩).1 ∈
                Hypergraph.mapSet ψ₂.toEquiv e :=
              (Hypergraph.val_mem_mapSet_iff ψ₂.toEquiv ⟨w.1, _⟩).mpr hw_e
            rwa [← hi_eq, Finset.mem_coe] at hmem
          · rintro ⟨q, hq_c, rfl⟩
            have hq_map : q ∈ Hypergraph.mapSet ψ₂.toEquiv e := hi_eq ▸ hq_c
            have hw_e : (ψ₂.toEquiv.symm ⟨q, by simp⟩).1 ∈ e := by
              rw [← Hypergraph.val_mem_mapSet_iff ψ₂.toEquiv (ψ₂.toEquiv.symm ⟨q, by simp⟩)]
              simpa using hq_map
            let w : V(H₁) := ⟨_, H₁.mem_vertexSet_of_mem_edgeSet heE hw_e⟩
            refine ⟨w, hw_e, ?_⟩
            rw [hf_on_e w hw_e]
            exact congrArg (cycToBicyclic r p hr hp true)
              (congrArg Subtype.val (ψ₂.toEquiv.apply_symm_apply ⟨q, by simp⟩))
        rw [hmap_e, image_cycleEdge_cycToBicyclic, dite_eq_right hi0]
        exact ⟨_, mem_bicyclicEdges_iff.mpr (Or.inr ⟨true, _, rfl⟩), rfl⟩
  have hinj_map : Set.InjOn (Hypergraph.mapSet vEquiv) E(H₁) := fun a ha b hb hEq ↦ by
    have h := congrArg (Hypergraph.mapSet vEquiv.symm) hEq
    rwa [Hypergraph.mapSet_symm_mapSet vEquiv (H₁.subset_vertexSet_of_mem_edgeSet ha),
      Hypergraph.mapSet_symm_mapSet vEquiv (H₁.subset_vertexSet_of_mem_edgeSet hb)] at h
  have hmap_eq : Hypergraph.mapSet vEquiv '' E(H₁) = E(B) :=
    Set.eq_of_subset_of_ncard_le hmap_sub
      (by rw [hinj_map.ncard_image, ← Hypergraph.size_def, ← Hypergraph.size_def, hsz₁, hszB])
      (B.finite_edgeSet_of_finite_vertexSet hVB)
  exact ⟨⟨vEquiv, hmap_eq⟩⟩

/-- **Proposition 2(ii), Repaired $r$-$\chi$-Uniqueness**: For all `3 ≤ r` and `3 ≤ p`, the
$r$-uniform bicyclic hypergraph `(bicyclicUniform r p hr hp).toHypergraph` is $r$-$\chi$-unique. -/
theorem isUniformPUnique_bicyclicUniform (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    IsUniformPUnique r chromaticPoly (bicyclicUniform r p hr hp).toHypergraph :=
  ⟨Set.toFinite _, (bicyclicUniform r p hr hp).isUniform_toHypergraph,
    fun _ hV₁ hu₁ heq ↦ iso_bicyclicUniform_of_chromaticPoly_eq hr hp hV₁ hu₁ heq⟩

/-- **Proposition 2(ii), Repaired $r$-$\chi$-Uniqueness on `Fin n`**: For all `3 ≤ r` and `3 ≤ p`,
`(bicyclicFin r p hr hp).toHypergraph` is $r$-$\chi$-unique. -/
theorem isUniformPUnique_bicyclicFin (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    IsUniformPUnique r chromaticPoly (bicyclicFin r p hr hp).toHypergraph :=
  IsUniformPUnique.of_iso (uniformIsoToHypergraphIso (isoBicyclicUniformFin r p hr hp))
    (isUniformPUnique_bicyclicUniform r p hr hp)

/-- **Proposition 2(ii), Repaired $r$-$\chi$-Uniqueness of Extremity Gluing**: For all `3 ≤ r` and
`3 ≤ p`, `(gluedBicyclicUniform r p hr hp).toHypergraph` is $r$-$\chi$-unique. -/
theorem isUniformPUnique_gluedBicyclicUniform (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    IsUniformPUnique r chromaticPoly (gluedBicyclicUniform r p hr hp).toHypergraph :=
  IsUniformPUnique.of_iso (uniformIsoToHypergraphIso (isoGluedBicyclicUniform r p hr hp).symm)
    (isUniformPUnique_bicyclicUniform r p hr hp)

end UniformUniqueness

end Papers.arxiv_1712_07357
