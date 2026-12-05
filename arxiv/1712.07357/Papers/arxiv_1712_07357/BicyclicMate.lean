module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Makowsky, R. X. Zhang, "On P-unique
   hypergraphs", arXiv:1712.07357, https://arxiv.org/abs/1712.07357. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1712_07357.BicyclicGluing

/-!
# Connected Sperner Co-Chromatic Mates of $B_{p, p}^{2, 2}$ (Proposition 2(ii), Negative Direction)

This module constructs a connected loopless Sperner hypergraph `bicyclicMate` of size $2p$
co-chromatic with the $r$-uniform bicyclic hypergraph $B_{p, p}^{2, 2}$ for all $r \ge 3$ and
$p \ge 3$, refuting unrestricted and Sperner $\chi$-uniqueness in J. A. Makowsky and R. X. Zhang,
*On $P$-unique hypergraphs* (`arXiv:1712.07357v1`, Section 1.2, Proposition 2(ii)), under standard
Lean axioms. Repaired $r$-$\chi$-uniqueness (`IsUniformPUnique r chromaticPoly`) is proved in
`Papers.arxiv_1712_07357.Bicyclic`.

## Main declarations

- `Papers.arxiv_1712_07357.bicyclicMateAltEdge`, `bicyclicMateBigEdge`, `bicyclicMateEdges`,
  `bicyclicMate`: connected loopless Sperner hypergraph of size $2p$ on `BicyclicVert r p`.
- `Papers.arxiv_1712_07357.isConnected_bicyclicMate`, `isSperner_bicyclicMate`,
  `chromaticPoly_bicyclicMate`, `not_iso_bicyclicMate_bicyclicUniform`: connectedness, Sperner
  property, chromatic polynomial equality with $B_{p, p}^{2, 2}$, and non-isomorphism.
- `Papers.arxiv_1712_07357.not_isSpernerPUnique_bicyclicUniform`,
  `not_isPUnique_bicyclicUniform`, `not_isPUnique_bicyclicFin`,
  `not_isPUnique_gluedBicyclicUniform`: refutation of Sperner and unrestricted $\chi$-uniqueness.

## Source correspondence

- `Zhang-paper.tex` (`arXiv:1712.07357v1`):
  - Section 1.2, Proposition 2(ii) (lines 212–215): counterexample to unrestricted
    $\chi$-uniqueness (`bicyclicMate`, `chromaticPoly_bicyclicMate`,
    `not_isPUnique_bicyclicUniform`, `not_isPUnique_bicyclicFin`,
    `not_isPUnique_gluedBicyclicUniform`).

## Formalization notes

- **Section 1.2, Proposition 2(ii), lines 212–215 (`arXiv:1712.07357v1`)**: Summarizing
  M. Borowiecki and E. Łazuka (*Discrete Mathematics*, 307:1418–1429, 2007) and R. Zhang (2016),
  the compiled statement writes "$B_{p, p}^{2, 2}$ is $\chi$-unique" without the uniformity
  qualifier "$r$-$\chi$-unique". For all $r, p \ge 3$, the connected Sperner hypergraph
  `bicyclicMate r p hr hp` of size $2p$ shares the chromatic polynomial of $B_{p, p}^{2, 2}$,
  refuting `IsPUnique` and `IsSpernerPUnique`. Restricting to $r$-uniform hypergraphs
  (`IsUniformPUnique r chromaticPoly`) gives the true theorem proved in `Bicyclic.lean`.
-/

public section

open scoped Finset Hypergraph Polynomial
open Polynomial

namespace Papers.arxiv_1712_07357

/-! ### 1. Connected Sperner Co-Chromatic Mate and Non-$\chi$-Uniqueness of $B_{p, p}^{2, 2}$ -/

section SpernerMate

/-- Auxiliary $r$-vertex hyperedge `(f₀ \ {v₁}) ∪ {z₁}` used in `bicyclicMate r p hr hp`. -/
def bicyclicMateAltEdge (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) : Finset (BicyclicVert r p) :=
  insert (.pole false)
    (insert (.branchPriv false ⟨1, by omega⟩ ⟨0, by omega⟩)
      (Finset.univ.map ⟨BicyclicVert.branchPriv false ⟨0, by omega⟩,
        fun _ _ h ↦ (BicyclicVert.branchPriv.inj h).2.2⟩))

/-- Auxiliary $(r + 1)$-vertex hyperedge `insert z₀ f₁` used in `bicyclicMate r p hr hp`. -/
def bicyclicMateBigEdge (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) : Finset (BicyclicVert r p) :=
  insert (.branchPriv false ⟨0, by omega⟩ ⟨0, by omega⟩)
    (bicyclicBranchEdge r p hp false ⟨1, by omega⟩)

/-- Finset of the `2 * p` hyperedges of `bicyclicMate r p hr hp`. -/
def bicyclicMateEdges (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    Finset (Finset (BicyclicVert r p)) :=
  insert (bicyclicMateAltEdge r p hr hp)
    (insert (bicyclicMateBigEdge r p hr hp)
      ((bicyclicEdges r p hp).erase (bicyclicBranchEdge r p hp false ⟨1, by omega⟩)))

/-- Connected loopless Sperner co-chromatic mate of $B_{p, p}^{2, 2}$ (`3 ≤ r`, `3 ≤ p`) on
`BicyclicVert r p` of size `2 * p`, obtained by replacing edge `1` of branch `false` with
`bicyclicMateAltEdge` (size `r`) and `bicyclicMateBigEdge` (size `r + 1`). -/
def bicyclicMate (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) : Hypergraph (BicyclicVert r p) where
  vertexSet := Set.univ
  edgeSet := {e | ∃ f ∈ bicyclicMateEdges r p hr hp, (f : Set _) = e}
  subset_vertexSet_of_mem_edgeSet' _ _ _ _ := Set.mem_univ _

private lemma mem_bicyclicMateAltEdge_iff {r p : ℕ} {hr : 3 ≤ r} {hp : 3 ≤ p}
    {v : BicyclicVert r p} :
    v ∈ bicyclicMateAltEdge r p hr hp ↔
      v = .pole false ∨ v = .branchPriv false ⟨1, by omega⟩ ⟨0, by omega⟩ ∨
        ∃ k : Fin (r - 2), v = .branchPriv false ⟨0, by omega⟩ k := by
  simp only [bicyclicMateAltEdge, Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and]
  exact or_congr Iff.rfl (or_congr Iff.rfl ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩)

private lemma card_bicyclicMateAltEdge (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    #(bicyclicMateAltEdge r p hr hp) = r := by
  rw [bicyclicMateAltEdge, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · omega
  · rw [Finset.mem_map]; rintro ⟨_, _, hk⟩
    have hv := congrArg Fin.val (BicyclicVert.branchPriv.inj hk).2.1; simp at hv
  · simp

private lemma card_bicyclicMateBigEdge (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    #(bicyclicMateBigEdge r p hr hp) = r + 1 := by
  rw [bicyclicMateBigEdge, Finset.card_insert_of_notMem, card_bicyclicBranchEdge r p (by omega)]
  rw [mem_bicyclicBranchEdge_iff]; rintro (h1 | h2 | ⟨_, hk⟩)
  · exact bicyclicBranchEnd_ne_branchPriv h1.symm
  · exact bicyclicBranchEnd_ne_branchPriv h2.symm
  · have hv := congrArg Fin.val (BicyclicVert.branchPriv.inj hk).2.1; simp at hv

private lemma pole_false_notMem_bicyclicMateBigEdge (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    BicyclicVert.pole false ∉ bicyclicMateBigEdge r p hr hp := by
  simp only [bicyclicMateBigEdge, Finset.mem_insert, mem_bicyclicBranchEdge_iff, not_or, not_exists]
  refine ⟨by simp, fun h1 ↦ ?_, fun h2 ↦ ?_, fun _ hk ↦ by cases hk⟩
  · rw [← bicyclicBranchEnd_zero r p hp false] at h1
    have hv := congrArg Fin.val (bicyclicBranchEnd_injective r p hp false h1); simp at hv
  · rw [← bicyclicBranchEnd_zero r p hp false] at h2
    have hv := congrArg Fin.val (bicyclicBranchEnd_injective r p hp false h2); simp at hv

private lemma card_bicyclicMateEdges (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    #(bicyclicMateEdges r p hr hp) = 2 * p := by
  set f₁ := bicyclicBranchEdge r p hp false ⟨1, by omega⟩
  set rest := (bicyclicEdges r p hp).erase f₁
  have hrest_card : #rest = 2 * p - 2 := by
    rw [Finset.card_erase_of_mem (mem_bicyclicEdges_iff.mpr (Or.inr ⟨false, _, rfl⟩)),
      card_bicyclicEdges r p hr hp]; omega
  have hcard_rest : ∀ g ∈ rest, #g = r := fun g hg ↦
    (bicyclicUniform r p hr hp).edge_card g
      (by rw [edges_bicyclicUniform]; exact Finset.mem_of_mem_erase hg)
  have hbig_not : bicyclicMateBigEdge r p hr hp ∉ rest := fun h ↦ by
    have hc := hcard_rest _ h; rw [card_bicyclicMateBigEdge] at hc; omega
  have halt_ne_big : bicyclicMateAltEdge r p hr hp ≠ bicyclicMateBigEdge r p hr hp := fun h ↦ by
    have hc := congrArg Finset.card h
    rw [card_bicyclicMateAltEdge, card_bicyclicMateBigEdge] at hc; omega
  have halt_not_rest : bicyclicMateAltEdge r p hr hp ∉ rest := fun h ↦ by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp h
    have hz₁ : BicyclicVert.branchPriv false ⟨1, by omega⟩ ⟨0, by omega⟩ ∈
        bicyclicMateAltEdge r p hr hp := mem_bicyclicMateAltEdge_iff.mpr (Or.inr (Or.inl rfl))
    rcases mem_bicyclicEdges_iff.mp hmem with hcent | ⟨b, j, hbr⟩
    · rcases mem_bicyclicCenterEdge_iff.mp (hcent ▸ hz₁) with h0 | h1 | ⟨_, hk⟩ <;>
        first | cases h0 | cases h1 | cases hk
    · rcases mem_bicyclicBranchEdge_iff.mp (hbr ▸ hz₁) with h1 | h2 | ⟨_, hk⟩
      · exact bicyclicBranchEnd_ne_branchPriv h1.symm
      · exact bicyclicBranchEnd_ne_branchPriv h2.symm
      · obtain ⟨rfl, rfl, -⟩ := BicyclicVert.branchPriv.inj hk.symm; exact hne hbr.symm
  rw [bicyclicMateEdges, Finset.card_insert_of_notMem (Finset.mem_insert.not.mpr
    (not_or.mpr ⟨halt_ne_big, halt_not_rest⟩)), Finset.card_insert_of_notMem hbig_not, hrest_card]
  omega

/-- `bicyclicMate r p hr hp` has `2 * p` hyperedges. -/
@[simp]
theorem size_bicyclicMate (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    (bicyclicMate r p hr hp).size = 2 * p := by
  have heq : E(bicyclicMate r p hr hp) =
      (((bicyclicMateEdges r p hr hp).image
        (fun f : Finset (BicyclicVert r p) ↦ (f : Set (BicyclicVert r p)))) :
        Set (Set (BicyclicVert r p))) := by ext e; simp [bicyclicMate]
  rw [Hypergraph.size_def, heq, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ Finset.coe_injective, card_bicyclicMateEdges]

/-- `bicyclicMate r p hr hp` is not isomorphic to `(bicyclicUniform r p hr hp).toHypergraph`. -/
theorem not_iso_bicyclicMate_bicyclicUniform (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    ¬ Nonempty ((bicyclicMate r p hr hp).Iso (bicyclicUniform r p hr hp).toHypergraph) := by
  rintro ⟨φ⟩; have hsz := φ.size_eq; rw [size_bicyclicMate, size_bicyclicUniform] at hsz; omega

/-- Connectedness of `bicyclicMate r p hr hp`. -/
theorem isConnected_bicyclicMate (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    (bicyclicMate r p hr hp).IsConnected := by
  set M := bicyclicMate r p hr hp; set B := (bicyclicUniform r p hr hp).toHypergraph
  have hsub_edge : ∀ e ∈ E(B), ∃ e' ∈ E(M), e ⊆ e' := by
    intro e he
    rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet, edges_bicyclicUniform] at he
    obtain ⟨f, hf, rfl⟩ := he
    by_cases hf1 : f = bicyclicBranchEdge r p hp false ⟨1, by omega⟩
    · exact ⟨(bicyclicMateBigEdge r p hr hp : Set _),
        ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl⟩,
        hf1 ▸ Finset.coe_subset.mpr (Finset.subset_insert _ _)⟩
    · exact ⟨(f : Set _), ⟨f, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hf1, hf⟩)), rfl⟩, Set.Subset.rfl⟩
  have hgen : ∀ x y, Relation.ReflTransGen B.Adj x y → Relation.ReflTransGen M.Adj x y := by
    intro x y hrel; induction hrel with
    | refl => exact .refl
    | tail _ hadj ih =>
      obtain ⟨e, heB, hze, hwe⟩ := hadj; obtain ⟨e', he'M, hsub⟩ := hsub_edge e heB
      exact ih.tail ⟨e', he'M, hsub hze, hsub hwe⟩
  have hconnB := isConnected_bicyclicUniform r p hr hp
  exact ⟨⟨.pole false, Set.mem_univ _⟩, fun u _ v _ ↦
    ⟨Set.mem_univ u, Set.mem_univ v, hgen u v (hconnB.2 (by simp) (by simp)).2.2⟩⟩

/-- `bicyclicMate r p hr hp` is a Sperner hypergraph. -/
theorem isSperner_bicyclicMate (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    IsSperner (bicyclicMate r p hr hp) := by
  have hcard_ge_r : ∀ f ∈ bicyclicMateEdges r p hr hp, r ≤ #f := fun f hf ↦ by
    rcases Finset.mem_insert.mp hf with rfl | h'
    · rw [card_bicyclicMateAltEdge]
    · rcases Finset.mem_insert.mp h' with rfl | hrest
      · rw [card_bicyclicMateBigEdge]; omega
      · rw [(bicyclicUniform r p hr hp).edge_card f
          (by rw [edges_bicyclicUniform]; exact Finset.mem_of_mem_erase hrest)]
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne hsub ↦ ?_⟩
  · obtain ⟨f, hf, rfl⟩ := he; rw [Set.ncard_coe_finset]; have := hcard_ge_r f hf; omega
  · obtain ⟨f₁, hf₁, rfl⟩ := he₁; obtain ⟨f₂, hf₂, rfl⟩ := he₂
    have hf_ne : f₁ ≠ f₂ := fun h ↦ hne (congrArg _ h)
    have hf_sub : f₁ ⊆ f₂ := Finset.coe_subset.mp hsub
    have hf₁_ge := hcard_ge_r f₁ hf₁
    simp only [bicyclicMateEdges, Finset.mem_insert] at hf₁ hf₂
    rcases hf₂ with rfl | rfl | hrest₂
    · exact hf_ne (Finset.eq_of_subset_of_card_le hf_sub (by rw [card_bicyclicMateAltEdge]; omega))
    · rcases hf₁ with rfl | rfl | hrest₁
      · exact pole_false_notMem_bicyclicMateBigEdge r p hr hp
          (hf_sub (mem_bicyclicMateAltEdge_iff.mpr (Or.inl rfl)))
      · exact hf_ne rfl
      · obtain ⟨hne1, hmem1⟩ := Finset.mem_erase.mp hrest₁
        rcases mem_bicyclicEdges_iff.mp hmem1 with rfl | ⟨b, j, rfl⟩
        · exact pole_false_notMem_bicyclicMateBigEdge r p hr hp
            (hf_sub (mem_bicyclicCenterEdge_iff.mpr (Or.inl rfl)))
        · by_cases hbj0 : b = false ∧ j.1 = 0
          · obtain ⟨rfl, hj0⟩ := hbj0
            have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
            rw [hj_eq] at hf_sub
            exact pole_false_notMem_bicyclicMateBigEdge r p hr hp (hf_sub
              (mem_bicyclicBranchEdge_iff.mpr (Or.inl (bicyclicBranchEnd_zero r p hp false).symm)))
          · have hpriv := hf_sub
              (mem_bicyclicBranchEdge_iff.mpr (Or.inr (Or.inr ⟨⟨0, by omega⟩, rfl⟩)))
            simp only [bicyclicMateBigEdge, Finset.mem_insert, mem_bicyclicBranchEdge_iff] at hpriv
            rcases hpriv with h0 | h1 | h2 | ⟨_, hk⟩
            · obtain ⟨rfl, rfl, -⟩ := BicyclicVert.branchPriv.inj h0; exact hbj0 ⟨rfl, rfl⟩
            · exact bicyclicBranchEnd_ne_branchPriv h1.symm
            · exact bicyclicBranchEnd_ne_branchPriv h2.symm
            · obtain ⟨rfl, rfl, -⟩ := BicyclicVert.branchPriv.inj hk; exact hne1 rfl
    · have hc₂ : #f₂ = r := (bicyclicUniform r p hr hp).edge_card f₂
        (by rw [edges_bicyclicUniform]; exact Finset.mem_of_mem_erase hrest₂)
      exact hf_ne (Finset.eq_of_subset_of_card_le hf_sub (by omega))

private def bicyclicSwapFwd {r p k : ℕ} (hr : 3 ≤ r) (hp : 3 ≤ p)
    (c : BicyclicVert r p → Fin k) (v : BicyclicVert r p) : Fin k :=
  match v with
  | .branchPriv false j l =>
      if j.1 = 0 then c (.pole false)
      else if j.1 = 1 then
        if l.1 = 0 then c (.pole false) else c (.branchPriv false ⟨0, by omega⟩ l)
      else c v
  | .branchLink false t =>
      if t.1 = 0 then
        Equiv.swap (c (.pole false)) (c (bicyclicBranchEnd r p hp false ⟨2, by omega⟩))
          (c (.branchPriv false ⟨0, by omega⟩ ⟨0, by omega⟩))
      else c v
  | _ => c v

private def bicyclicSwapBwd {r p k : ℕ} (hp : 3 ≤ p)
    (d : BicyclicVert r p → Fin k) (v : BicyclicVert r p) : Fin k :=
  match v with
  | .branchPriv false j l =>
      if j.1 = 0 then
        if l.1 = 0 then
          Equiv.swap (d (.pole false)) (d (bicyclicBranchEnd r p hp false ⟨2, by omega⟩))
            (d (.branchLink false ⟨0, by omega⟩))
        else d (.branchPriv false ⟨1, by omega⟩ l)
      else if j.1 = 1 then d (bicyclicBranchEnd r p hp false ⟨2, by omega⟩)
      else d v
  | .branchLink false t =>
      if t.1 = 0 then d (bicyclicBranchEnd r p hp false ⟨2, by omega⟩) else d v
  | _ => d v

private lemma not_nonMono_bicyclic_iff {α β : Type*} {F : Finset α} {u₀ : α} (hu₀ : u₀ ∈ F)
    {c : α → β} :
    ¬ (∃ x ∈ F, ∃ y ∈ F, c x ≠ c y) ↔ ∀ x ∈ F, c x = c u₀ := by
  refine ⟨fun h x hx ↦ by_contra fun hne ↦ h ⟨x, hx, u₀, hu₀, hne⟩, ?_⟩
  rintro hall ⟨x, hx, y, hy, hne⟩; exact hne ((hall x hx).trans (hall y hy).symm)

private lemma bicyclicSwap_end2 {r p k : ℕ} (hr : 3 ≤ r) (hp : 3 ≤ p)
    (c : BicyclicVert r p → Fin k) :
    bicyclicSwapFwd hr hp c (bicyclicBranchEnd r p hp false ⟨2, by omega⟩) =
      c (bicyclicBranchEnd r p hp false ⟨2, by omega⟩) ∧
    bicyclicSwapBwd hp c (bicyclicBranchEnd r p hp false ⟨2, by omega⟩) =
      c (bicyclicBranchEnd r p hp false ⟨2, by omega⟩) := by
  rw [bicyclicBranchEnd_def, ite_eq_right (by dsimp; omega)]
  split_ifs <;> simp [bicyclicSwapFwd, bicyclicSwapBwd]

/-- `bicyclicMate r p hr hp` and `bicyclicUniform r p hr hp` have the exact same chromatic
polynomial. -/
theorem chromaticPoly_bicyclicMate (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    chromaticPoly.evalPoly (bicyclicMate r p hr hp) =
      chromaticPoly.evalUniform (bicyclicUniform r p hr hp) := by
  classical
  set M := bicyclicMate r p hr hp; set B := (bicyclicUniform r p hr hp).toHypergraph
  rw [HypergraphPolynomial.evalUniform_def]; symm
  refine eq_chromaticPoly_of_forall_eval_natCast (Set.toFinite _) fun k ↦ ?_
  rw [eval_chromaticPoly_natCast (Set.toFinite _)]; congr 1
  rw [M.chromaticCount_eq_card_isProperColoring rfl k,
    B.chromaticCount_eq_card_isProperColoring
      (bicyclicUniform r p hr hp).toHypergraph_vertexSet k]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : IsEmpty (BicyclicVert r p → Fin 0) := ⟨fun f ↦ Fin.elim0 (f (.pole false))⟩; simp
  let u₀ : BicyclicVert r p := .pole false
  let v₁ : BicyclicVert r p := .branchLink false ⟨0, by omega⟩
  let u₂ : BicyclicVert r p := bicyclicBranchEnd r p hp false ⟨2, by omega⟩
  let z₀ : BicyclicVert r p := .branchPriv false ⟨0, by omega⟩ ⟨0, by omega⟩
  let z₁ : BicyclicVert r p := .branchPriv false ⟨1, by omega⟩ ⟨0, by omega⟩
  let f₀ := bicyclicBranchEdge r p hp false ⟨0, by omega⟩
  let f₁ := bicyclicBranchEdge r p hp false ⟨1, by omega⟩
  let eAlt := bicyclicMateAltEdge r p hr hp
  let eBig := bicyclicMateBigEdge r p hr hp
  let rest := (bicyclicEdges r p hp).erase f₁
  have hv₁_end : bicyclicBranchEnd r p hp false ⟨1, by omega⟩ = v₁ :=
    bicyclicBranchEnd_inner r p hp false (by dsimp; omega) (by dsimp; omega)
  have hf₀_ne_f₁ : f₀ ≠ f₁ := fun h ↦ by
    have := bicyclicBranchEdge_injective r p hr hp (a₁ := (false, ⟨0, by omega⟩))
      (a₂ := (false, ⟨1, by omega⟩)) h
    have hv := congrArg (fun q : Bool × Fin (p - 1) ↦ q.2.1) this; simp at hv
  have hf₀_rest : f₀ ∈ rest :=
    Finset.mem_erase.mpr ⟨hf₀_ne_f₁, mem_bicyclicEdges_iff.mpr (Or.inr ⟨false, _, rfl⟩)⟩
  have hf₁_edges : f₁ ∈ bicyclicEdges r p hp := mem_bicyclicEdges_iff.mpr (Or.inr ⟨false, _, rfl⟩)
  let nonMono (F : Finset (BicyclicVert r p)) (c : BicyclicVert r p → Fin k) : Prop :=
    ∃ x ∈ F, ∃ y ∈ F, c x ≠ c y
  let Good (c : BicyclicVert r p → Fin k) : Prop := ∀ g ∈ rest, nonMono g c
  have hB_iff : ∀ c, B.IsProperColoring c ↔ Good c ∧ nonMono f₁ c := fun c ↦ by
    simp only [Hypergraph.isProperColoring_def, B,
      TauCeti.UniformHypergraph.toHypergraph_edgeSet, edges_bicyclicUniform, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨fun g hg ↦ h _ ⟨g, Finset.mem_of_mem_erase hg, rfl⟩,
        h _ ⟨f₁, hf₁_edges, rfl⟩⟩, ?_⟩
    rintro ⟨hg, h1⟩ _ ⟨g, hgE, rfl⟩
    exact if hgf : g = f₁ then hgf ▸ h1 else hg g (Finset.mem_erase.mpr ⟨hgf, hgE⟩)
  have hM_iff : ∀ c, M.IsProperColoring c ↔ Good c ∧ nonMono eAlt c ∧ nonMono eBig c := fun c ↦ by
    simp only [Hypergraph.isProperColoring_def, M, bicyclicMate, bicyclicMateEdges,
      Finset.mem_insert, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨fun g hg ↦ h _ ⟨g, Or.inr (Or.inr hg), rfl⟩,
        h _ ⟨eAlt, Or.inl rfl, rfl⟩, h _ ⟨eBig, Or.inr (Or.inl rfl), rfl⟩⟩, ?_⟩
    rintro ⟨hg, ha, hb⟩ _ ⟨g, rfl | rfl | hgR, rfl⟩ <;> first | exact ha | exact hb | exact hg g hgR
  set GoodSet := Finset.univ.filter Good
  set BadB := GoodSet.filter fun c ↦ ¬ nonMono f₁ c
  set BadM := GoodSet.filter fun c ↦ ¬ (nonMono eAlt c ∧ nonMono eBig c)
  suffices hbad : #BadB = #BadM by
    simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcB : (Finset.univ.filter B.IsProperColoring) = GoodSet.filter (nonMono f₁) := by
      ext c; simp [GoodSet, hB_iff]
    have hcM : (Finset.univ.filter M.IsProperColoring) =
        GoodSet.filter (fun c ↦ nonMono eAlt c ∧ nonMono eBig c) := by
      ext c; simp [GoodSet, hM_iff]
    have hpB : #(GoodSet.filter (nonMono f₁)) + #BadB = #GoodSet :=
      Finset.card_filter_add_card_filter_not _
    have hpM : #(GoodSet.filter fun c ↦ nonMono eAlt c ∧ nonMono eBig c) + #BadM = #GoodSet :=
      Finset.card_filter_add_card_filter_not _
    rw [hcB, hcM]; omega
  have hu₂_f₁ : u₂ ∈ f₁ := mem_bicyclicBranchEdge_iff.mpr (Or.inr (Or.inl rfl))
  have hu₀_alt : u₀ ∈ eAlt := mem_bicyclicMateAltEdge_iff.mpr (Or.inl rfl)
  have hu₂_big : u₂ ∈ eBig := Finset.mem_insert_of_mem hu₂_f₁
  have hu₀_f₀ : u₀ ∈ f₀ :=
    mem_bicyclicBranchEdge_iff.mpr (Or.inl (bicyclicBranchEnd_zero r p hp false).symm)
  have hnot_both : ∀ d, Good d → ¬ nonMono eAlt d → ¬ nonMono eBig d → False := by
    intro d hgd ha hb
    have ha' := (not_nonMono_bicyclic_iff hu₀_alt).mp ha
    have hb' := (not_nonMono_bicyclic_iff hu₂_big).mp hb
    have h02 : d u₂ = d u₀ := (hb' z₀ (Finset.mem_insert_self _ _)).symm.trans
      (ha' z₀ (mem_bicyclicMateAltEdge_iff.mpr (Or.inr (Or.inr ⟨⟨0, by omega⟩, rfl⟩))))
    refine (not_nonMono_bicyclic_iff hu₀_f₀).mpr (fun x hx ↦ ?_) (hgd f₀ hf₀_rest)
    rcases mem_bicyclicBranchEdge_iff.mp hx with h0 | h1 | ⟨l, rfl⟩
    · rw [h0, bicyclicBranchEnd_zero]
    · rw [h1, hv₁_end]
      exact (hb' v₁ (Finset.mem_insert_of_mem
        (mem_bicyclicBranchEdge_iff.mpr (Or.inl hv₁_end.symm)))).trans h02
    · exact ha' _ (mem_bicyclicMateAltEdge_iff.mpr (Or.inr (Or.inr ⟨l, rfl⟩)))
  set BadB_eq := BadB.filter fun c ↦ c z₀ = c u₂
  set BadB_ne := BadB.filter fun c ↦ c z₀ ≠ c u₂
  set BadM_big := GoodSet.filter fun d ↦ ¬ nonMono eBig d
  set BadM_alt := GoodSet.filter fun d ↦ ¬ nonMono eAlt d
  have hBadB_part : #BadB_eq + #BadB_ne = #BadB := Finset.card_filter_add_card_filter_not _
  have hBadM_union : BadM = BadM_alt ∪ BadM_big := by
    ext d; simp only [BadM, BadM_alt, BadM_big, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun ⟨hd, hn⟩ ↦ if ha : nonMono eAlt d then Or.inr ⟨hd, fun hb ↦ hn ⟨ha, hb⟩⟩
        else Or.inl ⟨hd, ha⟩,
      fun h ↦ h.elim (fun ⟨hd, ha⟩ ↦ ⟨hd, fun ⟨ha', _⟩ ↦ ha ha'⟩)
        (fun ⟨hd, hb⟩ ↦ ⟨hd, fun ⟨_, hb'⟩ ↦ hb hb'⟩)⟩
  have hBadM_disj : Disjoint BadM_alt BadM_big := Finset.disjoint_left.mpr fun d ha hb ↦
    hnot_both d (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hBadB_eq_big : BadB_eq = BadM_big := by
    ext c; simp only [BadB_eq, BadB, BadM_big, Finset.mem_filter]; dsimp only [nonMono]
    rw [not_nonMono_bicyclic_iff hu₂_f₁, not_nonMono_bicyclic_iff hu₂_big]
    refine ⟨fun ⟨⟨hg, hf1⟩, hz⟩ ↦ ⟨hg, fun x hx ↦ ?_⟩,
      fun ⟨hg, hbg⟩ ↦ ⟨⟨hg, fun x hx ↦ hbg x (Finset.mem_insert_of_mem hx)⟩,
        hbg z₀ (Finset.mem_insert_self _ _)⟩⟩
    rcases Finset.mem_insert.mp hx with rfl | hx1 <;> [exact hz; exact hf1 x hx1]
  suffices hbij_ne : #BadB_ne = #BadM_alt by
    rw [hBadM_union, Finset.card_union_of_disjoint hBadM_disj, ← hBadB_eq_big, ← hbij_ne,
      ← hBadB_part]; ring
  have hrest_unchanged : ∀ g ∈ rest, g ≠ f₀ → ∀ x ∈ g, ∀ c : BicyclicVert r p → Fin k,
      bicyclicSwapFwd hr hp c x = c x ∧ bicyclicSwapBwd hp c x = c x := by
    intro g hg hgf₀ x hxg c
    obtain ⟨hgf₁, hgE⟩ := Finset.mem_erase.mp hg
    rcases mem_bicyclicEdges_iff.mp hgE with rfl | ⟨b, j, rfl⟩
    · rcases mem_bicyclicCenterEdge_iff.mp hxg with rfl | rfl | ⟨_, rfl⟩ <;>
        simp [bicyclicSwapFwd, bicyclicSwapBwd]
    · cases b
      · have hj0 : j.1 ≠ 0 := fun h ↦ hgf₀ (congrArg _ (Fin.ext h))
        have hj1 : j.1 ≠ 1 := fun h ↦ hgf₁ (congrArg _ (Fin.ext h))
        have hend_fix : ∀ t : Fin p, t.1 ≠ 1 →
            bicyclicSwapFwd hr hp c (bicyclicBranchEnd r p hp false t) =
              c (bicyclicBranchEnd r p hp false t) ∧
            bicyclicSwapBwd hp c (bicyclicBranchEnd r p hp false t) =
              c (bicyclicBranchEnd r p hp false t) := fun t ht1 ↦ by
          rw [bicyclicBranchEnd_def]; split_ifs with ht0 htl
          · simp [bicyclicSwapFwd, bicyclicSwapBwd]
          · simp [bicyclicSwapFwd, bicyclicSwapBwd, show t.1 - 1 ≠ 0 by omega]
          · simp [bicyclicSwapFwd, bicyclicSwapBwd]
        rcases mem_bicyclicBranchEdge_iff.mp hxg with rfl | rfl | ⟨_, rfl⟩
        · exact hend_fix ⟨j.1, by omega⟩ (by omega)
        · exact hend_fix ⟨j.1 + 1, by omega⟩ (by dsimp; omega)
        · simp [bicyclicSwapFwd, bicyclicSwapBwd, hj0, hj1]
      · rcases mem_bicyclicBranchEdge_iff.mp hxg with rfl | rfl | ⟨_, rfl⟩ <;>
          (try rw [bicyclicBranchEnd_def]; split_ifs) <;> simp [bicyclicSwapFwd, bicyclicSwapBwd]
  have hfwd_mem : ∀ c ∈ BadB_ne, bicyclicSwapFwd hr hp c ∈ BadM_alt := by
    intro c hc
    have hgd : Good c :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).2
    have hz₀_ne : c z₀ ≠ c u₂ := (Finset.mem_filter.mp hc).2
    set c' := bicyclicSwapFwd hr hp c
    have hc'u₀ : c' u₀ = c u₀ := rfl
    have hc'v₁_ne : c' v₁ ≠ c u₀ := fun hsw ↦ hz₀_ne ((Equiv.swap (c u₀) (c u₂)).injective
      (hsw.trans (Equiv.swap_apply_right _ _).symm))
    have hc'_alt : ¬ nonMono eAlt c' := (not_nonMono_bicyclic_iff hu₀_alt).mpr fun x hx ↦ by
      rw [hc'u₀]; rcases mem_bicyclicMateAltEdge_iff.mp hx with rfl | rfl | ⟨_, rfl⟩ <;>
        simp [c', bicyclicSwapFwd, u₀]
    have hc'_good : Good c' := fun g hg ↦ by
      by_cases hgf₀ : g = f₀
      · exact hgf₀ ▸ ⟨v₁, mem_bicyclicBranchEdge_iff.mpr (Or.inr (Or.inl hv₁_end.symm)),
          u₀, hu₀_f₀, hc'u₀ ▸ hc'v₁_ne⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := hgd g hg
        refine ⟨x, hx, y, hy, ?_⟩
        change bicyclicSwapFwd hr hp c x ≠ bicyclicSwapFwd hr hp c y
        rwa [(hrest_unchanged g hg hgf₀ x hx c).1, (hrest_unchanged g hg hgf₀ y hy c).1]
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'_good⟩, hc'_alt⟩
  have hbwd_mem : ∀ d ∈ BadM_alt, bicyclicSwapBwd hp d ∈ BadB_ne := by
    intro d hd
    have hgd : Good d := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
    have hallAlt := (not_nonMono_bicyclic_iff hu₀_alt).mp (Finset.mem_filter.mp hd).2
    have hdv₁_ne : d v₁ ≠ d u₀ := fun heq ↦
      (not_nonMono_bicyclic_iff hu₀_f₀).mpr
        (fun x hx ↦ match mem_bicyclicBranchEdge_iff.mp hx with
          | Or.inl h0 => by rw [h0, bicyclicBranchEnd_zero]
          | Or.inr (Or.inl h1) => by rwa [h1, hv₁_end]
          | Or.inr (Or.inr ⟨l, hpriv⟩) =>
              hpriv ▸ hallAlt _ (mem_bicyclicMateAltEdge_iff.mpr (Or.inr (Or.inr ⟨l, rfl⟩))))
        (hgd f₀ hf₀_rest)
    set c := bicyclicSwapBwd hp d
    have hcu₂ : c u₂ = d u₂ := (bicyclicSwap_end2 hr hp d).2
    have hcz₀_ne : c z₀ ≠ d u₂ := fun hsw ↦ hdv₁_ne ((Equiv.swap (d u₀) (d u₂)).injective
      (hsw.trans (Equiv.swap_apply_left _ _).symm))
    have hc_f₁ : ¬ nonMono f₁ c := (not_nonMono_bicyclic_iff hu₂_f₁).mpr fun x hx ↦ by
      rw [hcu₂]; rcases mem_bicyclicBranchEdge_iff.mp hx with h1 | h2 | ⟨_, rfl⟩
      · rw [h1, hv₁_end]; rfl
      · exact h2 ▸ hcu₂
      · simp [c, bicyclicSwapBwd, u₂]
    have hc_good : Good c := fun g hg ↦ by
      by_cases hgf₀ : g = f₀
      · have hcv₁ : c v₁ = d u₂ := rfl
        exact hgf₀ ▸ ⟨z₀, mem_bicyclicBranchEdge_iff.mpr (Or.inr (Or.inr ⟨⟨0, by omega⟩, rfl⟩)),
          v₁, mem_bicyclicBranchEdge_iff.mpr (Or.inr (Or.inl hv₁_end.symm)), hcv₁ ▸ hcz₀_ne⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := hgd g hg
        refine ⟨x, hx, y, hy, ?_⟩
        change bicyclicSwapBwd hp d x ≠ bicyclicSwapBwd hp d y
        rwa [(hrest_unchanged g hg hgf₀ x hx d).2, (hrest_unchanged g hg hgf₀ y hy d).2]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_good⟩, hc_f₁⟩,
        hcu₂ ▸ hcz₀_ne⟩
  have hleft : ∀ c ∈ BadB_ne, bicyclicSwapBwd hp (bicyclicSwapFwd hr hp c) = c := by
    intro c hc
    have hall1 := (not_nonMono_bicyclic_iff hu₂_f₁).mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
    have hfu₀ : bicyclicSwapFwd hr hp c u₀ = c u₀ := rfl
    have hfu₂ : bicyclicSwapFwd hr hp c u₂ = c u₂ := (bicyclicSwap_end2 hr hp c).1
    refine funext fun v ↦ ?_; rcases v with b | l | ⟨b, t⟩ | ⟨b, j, l⟩
    · rfl
    · rfl
    · cases b
      · by_cases ht0 : t.1 = 0
        · have ht_eq : t = ⟨0, by omega⟩ := Fin.ext ht0
          rw [ht_eq]; dsimp [bicyclicSwapBwd]
          exact hfu₂.trans (hall1 v₁ (mem_bicyclicBranchEdge_iff.mpr (Or.inl hv₁_end.symm))).symm
        · simp [bicyclicSwapBwd, bicyclicSwapFwd, ht0]
      · rfl
    · cases b
      · by_cases hj0 : j.1 = 0
        · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hj_eq]; by_cases hl0 : l.1 = 0
          · have hl_eq : l = ⟨0, by omega⟩ := Fin.ext hl0
            rw [hl_eq]; dsimp [bicyclicSwapBwd]
            change Equiv.swap (bicyclicSwapFwd hr hp c u₀) (bicyclicSwapFwd hr hp c u₂)
              (Equiv.swap (c u₀) (c u₂) (c z₀)) = c z₀
            rw [hfu₀, hfu₂, Equiv.swap_apply_self]
          · simp [bicyclicSwapBwd, bicyclicSwapFwd, hl0]
        · by_cases hj1 : j.1 = 1
          · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
            rw [hj_eq]; dsimp [bicyclicSwapBwd]
            exact hfu₂.trans
              (hall1 _ (mem_bicyclicBranchEdge_iff.mpr (Or.inr (Or.inr ⟨l, rfl⟩)))).symm
          · simp [bicyclicSwapBwd, bicyclicSwapFwd, hj0, hj1]
      · rfl
  have hright : ∀ d ∈ BadM_alt, bicyclicSwapFwd hr hp (bicyclicSwapBwd hp d) = d := by
    intro d hd
    have hallAlt := (not_nonMono_bicyclic_iff hu₀_alt).mp (Finset.mem_filter.mp hd).2
    have hbu₀ : bicyclicSwapBwd hp d u₀ = d u₀ := rfl
    have hbu₂ : bicyclicSwapBwd hp d u₂ = d u₂ := (bicyclicSwap_end2 hr hp d).2
    refine funext fun v ↦ ?_; rcases v with b | l | ⟨b, t⟩ | ⟨b, j, l⟩
    · rfl
    · rfl
    · cases b
      · by_cases ht0 : t.1 = 0
        · have ht_eq : t = ⟨0, by omega⟩ := Fin.ext ht0
          rw [ht_eq]; dsimp [bicyclicSwapFwd]
          change Equiv.swap (bicyclicSwapBwd hp d u₀) (bicyclicSwapBwd hp d u₂)
            (Equiv.swap (d u₀) (d u₂) (d v₁)) = d v₁
          rw [hbu₀, hbu₂, Equiv.swap_apply_self]
        · simp [bicyclicSwapFwd, bicyclicSwapBwd, ht0]
      · rfl
    · cases b
      · by_cases hj0 : j.1 = 0
        · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hj_eq]; dsimp [bicyclicSwapFwd]
          exact (hallAlt _ (mem_bicyclicMateAltEdge_iff.mpr (Or.inr (Or.inr ⟨l, rfl⟩)))).symm
        · by_cases hj1 : j.1 = 1
          · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
            rw [hj_eq]; by_cases hl0 : l.1 = 0
            · have hl_eq : l = ⟨0, by omega⟩ := Fin.ext hl0
              rw [hl_eq]; dsimp [bicyclicSwapFwd]
              exact (hallAlt z₁ (mem_bicyclicMateAltEdge_iff.mpr (Or.inr (Or.inl rfl)))).symm
            · simp [bicyclicSwapFwd, bicyclicSwapBwd, hl0]
          · simp [bicyclicSwapFwd, bicyclicSwapBwd, hj0, hj1]
      · rfl
  exact Finset.card_bij (fun c _ ↦ bicyclicSwapFwd hr hp c) hfwd_mem
    (fun c₁ hc₁ c₂ hc₂ hEq ↦ by rw [← hleft c₁ hc₁, ← hleft c₂ hc₂, hEq])
    (fun d hd ↦ ⟨bicyclicSwapBwd hp d, hbwd_mem d hd, hright d hd⟩)

/-- For all `3 ≤ r` and `3 ≤ p`, `(bicyclicUniform r p hr hp).toHypergraph` is not even Sperner
$\chi$-unique (`¬ IsSpernerPUnique chromaticPoly`). -/
theorem not_isSpernerPUnique_bicyclicUniform (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    ¬ IsSpernerPUnique chromaticPoly (bicyclicUniform r p hr hp).toHypergraph := fun huniq ↦
  not_iso_bicyclicMate_bicyclicUniform r p hr hp
    (huniq.2.2 (bicyclicMate r p hr hp) (Set.toFinite _) (isSperner_bicyclicMate r p hr hp)
      (chromaticPoly_bicyclicMate r p hr hp))

/-- For all `3 ≤ r` and `3 ≤ p`, $B_{p, p}^{2, 2}$ (`bicyclicUniform r p hr hp`) is not
$\chi$-unique (`¬ IsPUnique chromaticPoly`), as witnessed by the connected Sperner co-chromatic
mate `bicyclicMate r p hr hp`. -/
theorem not_isPUnique_bicyclicUniform (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    ¬ IsPUnique chromaticPoly (bicyclicUniform r p hr hp).toHypergraph := fun huniq ↦
  not_isSpernerPUnique_bicyclicUniform r p hr hp
    (huniq.isSpernerPUnique
      (isSperner_of_isUniform (by omega) (bicyclicUniform r p hr hp).isUniform_toHypergraph))

/-- For all `3 ≤ r` and `3 ≤ p`, `(bicyclicFin r p hr hp).toHypergraph` on
`Fin ((2 * p - 1) * (r - 1) - 1)` is not $\chi$-unique. -/
theorem not_isPUnique_bicyclicFin (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    ¬ IsPUnique chromaticPoly (bicyclicFin r p hr hp).toHypergraph := fun huniq ↦
  not_isPUnique_bicyclicUniform r p hr hp <|
    IsPUnique.of_iso (uniformIsoToHypergraphIso (isoBicyclicUniformFin r p hr hp)).symm huniq

/-- For all `3 ≤ r` and `3 ≤ p`, the quotient-glued bicyclic hypergraph
`(gluedBicyclicUniform r p hr hp).toHypergraph` is not $\chi$-unique. -/
theorem not_isPUnique_gluedBicyclicUniform (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    ¬ IsPUnique chromaticPoly (gluedBicyclicUniform r p hr hp).toHypergraph := fun huniq ↦
  not_isPUnique_bicyclicUniform r p hr hp <|
    IsPUnique.of_iso (uniformIsoToHypergraphIso (isoGluedBicyclicUniform r p hr hp)) huniq

end SpernerMate

end Papers.arxiv_1712_07357
