module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Makowsky, R. X. Zhang, "On P-unique
   hypergraphs", arXiv:1712.07357, https://arxiv.org/abs/1712.07357. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.LooseForest
public import Papers.arxiv_1712_07357.LooseCycles

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Bicyclic Hypergraphs $B_{p, p}^{2, 2}$ and Extremity Quotient Gluing

This module constructs the $r$-uniform bicyclic hypergraphs $B_{p, p}^{2, 2}$ (`bicyclicUniform`,
`bicyclicFin`) and the literal extremity quotient gluing (`gluedBicyclicUniform`) of the loose
hypercycle $\mathcal{C}_p^r$ and loose path $\mathcal{P}_{p-1}^r$ for J. A. Makowsky and
R. X. Zhang, *On $P$-unique hypergraphs* (`arXiv:1712.07357v1`, Section 1.2, Proposition 2(ii)),
under standard Lean axioms.

For all $r \ge 3$ and $p \ge 3$, we construct:
1. `bicyclicUniform r p hr hp` on `BicyclicVert r p` of order $(2p - 1)(r - 1) - 1$ and size
   $2p - 1$, together with `bicyclicFin r p hr hp` on `Fin ((2 * p - 1) * (r - 1) - 1)`.
2. The literal quotient gluing `gluedBicyclicUniform r p hr hp` identifying the degree-$1$
   extremities `0` and $(r - 1)(p - 1)$ of $\mathcal{P}_{p-1}^r$
   (`TauCeti.UniformHypergraph.loosePath r (p - 1)`) with the distinct degree-$2$ vertices `(0, 0)`
   and `(1, 0)` in edge `0` of $\mathcal{C}_p^r$ (`looseCycleUniform r p hr hp`), and the explicit
   isomorphism `isoGluedBicyclicUniform` onto `bicyclicUniform r p hr hp`.

## Main declarations

- `Papers.arxiv_1712_07357.BicyclicVert`, `bicyclicCenterEdge`, `bicyclicBranchEnd`,
  `bicyclicBranchEdge`, `bicyclicEdges`, `bicyclicUniform`, `bicyclicFin`, `isoBicyclicUniformFin`:
  symmetric $r$-uniform bicyclic hypergraph $B_{p, p}^{2, 2}$.
- `Papers.arxiv_1712_07357.BicyclicGlueStep`, `BicyclicGluedVert`, `gluedBicyclicUniform`,
  `isoGluedBicyclicUniform`, `degree_looseCycleUniform_zero_zero`,
  `degree_looseCycleUniform_one_zero`, `degree_loosePath_start`, `degree_loosePath_end`: literal
  quotient gluing of $\mathcal{C}_p^r$ and $\mathcal{P}_{p-1}^r$ along their extremities.

## Source correspondence

- `Zhang-paper.tex` (`arXiv:1712.07357v1`):
  - Section 1.2, Proposition 2(ii) (lines 212–215): gluing definition of $B_{p, p}^{2, 2}$
    (`gluedBicyclicUniform`, `bicyclicUniform`, `bicyclicFin`, `isoGluedBicyclicUniform`).
-/

public section

open scoped Finset Hypergraph Polynomial
open Polynomial

namespace Papers.arxiv_1712_07357

/-! ### 1. Symmetric Coordinate Carrier `bicyclicUniform` and `bicyclicFin` -/

section SymmetricCarrier

/-- Coordinate vertex type of the $r$-uniform bicyclic hypergraph $B_{p, p}^{2, 2}$: two degree-$3$
poles (`pole`), `r - 2` degree-$1$ vertices internal to the shared central hyperedge (`centerPriv`),
`p - 2` degree-$2$ internal link vertices along each $(p - 1)$-edge branch (`branchLink`), and
`r - 2` degree-$1$ vertices internal to each branch hyperedge (`branchPriv`). -/
inductive BicyclicVert (r p : ℕ) : Type
  /-- One of the two degree-$3$ pole vertices (`false` or `true`) shared by all three chains. -/
  | pole : Bool → BicyclicVert r p
  /-- Degree-$1$ vertex internal to the central hyperedge connecting the two poles. -/
  | centerPriv : Fin (r - 2) → BicyclicVert r p
  /-- Degree-$2$ internal link vertex along branch `b : Bool`. -/
  | branchLink : Bool → Fin (p - 2) → BicyclicVert r p
  /-- Degree-$1$ vertex internal to the $j$-th hyperedge of branch `b : Bool`. -/
  | branchPriv : Bool → Fin (p - 1) → Fin (r - 2) → BicyclicVert r p
  deriving DecidableEq

/-- Canonical equivalence decomposing `BicyclicVert r p` into finite sum and product types. -/
def bicyclicVertEquiv (r p : ℕ) :
    BicyclicVert r p ≃
      (Bool ⊕ Fin (r - 2)) ⊕ ((Bool × Fin (p - 2)) ⊕ (Bool × Fin (p - 1) × Fin (r - 2))) where
  toFun
    | .pole b => Sum.inl (Sum.inl b)
    | .centerPriv k => Sum.inl (Sum.inr k)
    | .branchLink b t => Sum.inr (Sum.inl (b, t))
    | .branchPriv b j k => Sum.inr (Sum.inr (b, j, k))
  invFun
    | Sum.inl (Sum.inl b) => .pole b
    | Sum.inl (Sum.inr k) => .centerPriv k
    | Sum.inr (Sum.inl (b, t)) => .branchLink b t
    | Sum.inr (Sum.inr (b, j, k)) => .branchPriv b j k
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with (b | k) | (⟨b, t⟩ | ⟨b, j, k⟩) <;> rfl

/-- Finite `Fintype` instance on `BicyclicVert r p`. -/
instance instFintypeBicyclicVert (r p : ℕ) : Fintype (BicyclicVert r p) :=
  Fintype.ofEquiv _ (bicyclicVertEquiv r p).symm

/-- Exact cardinality `(2 * p - 1) * (r - 1) - 1` of `BicyclicVert r p` for `3 ≤ r` and `3 ≤ p`. -/
@[simp, grind =]
theorem card_bicyclicVert (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    Fintype.card (BicyclicVert r p) = (2 * p - 1) * (r - 1) - 1 := by
  rw [Fintype.card_congr (bicyclicVertEquiv r p)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  obtain ⟨d, rfl⟩ : ∃ d, r = d + 3 := ⟨r - 3, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
  simp only [show d + 3 - 2 = d + 1 by omega, show q + 3 - 2 = q + 1 by omega,
    show q + 3 - 1 = q + 2 by omega, show d + 3 - 1 = d + 2 by omega,
    show 2 * (q + 3) - 1 = 2 * q + 5 by omega]
  exact Nat.eq_sub_of_add_eq (by ring)

/-- The central hyperedge of $B_{p, p}^{2, 2}$, consisting of `pole false`, `pole true`, and the
`r - 2` private vertices `centerPriv k`. -/
def bicyclicCenterEdge (r p : ℕ) : Finset (BicyclicVert r p) :=
  insert (.pole false)
    (insert (.pole true)
      (Finset.univ.map ⟨BicyclicVert.centerPriv, fun _ _ h ↦ BicyclicVert.centerPriv.inj h⟩))

/-- Definitional unfolding of `bicyclicCenterEdge`. -/
lemma bicyclicCenterEdge_def (r p : ℕ) :
    bicyclicCenterEdge r p =
      insert (.pole false)
        (insert (.pole true)
          (Finset.univ.map ⟨BicyclicVert.centerPriv, fun _ _ h ↦ BicyclicVert.centerPriv.inj h⟩)) :=
  by rfl

/-- Membership characterization for `bicyclicCenterEdge r p`. -/
@[simp, grind =]
theorem mem_bicyclicCenterEdge_iff {r p : ℕ} {v : BicyclicVert r p} :
    v ∈ bicyclicCenterEdge r p ↔
      v = .pole false ∨ v = .pole true ∨ ∃ k : Fin (r - 2), v = .centerPriv k := by
  simp only [bicyclicCenterEdge_def, Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and]
  exact or_congr Iff.rfl (or_congr Iff.rfl ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩)

/-- For `2 ≤ r`, `bicyclicCenterEdge r p` has cardinality `r`. -/
@[simp, grind =]
theorem card_bicyclicCenterEdge (r p : ℕ) (hr : 2 ≤ r) :
    #(bicyclicCenterEdge r p) = r := by
  rw [bicyclicCenterEdge_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_map, Finset.card_univ, Fintype.card_fin] <;> first | omega | simp

/-- The $t$-th link endpoint (`t : Fin p`) along branch `b : Bool` of $B_{p, p}^{2, 2}$ (`3 ≤ p`):
`pole false` at `t = 0`, `branchLink b (t - 1)` for `0 < t < p - 1`, and `pole true` at
`t = p - 1`. -/
def bicyclicBranchEnd (r p : ℕ) (hp : 3 ≤ p) (b : Bool) (t : Fin p) : BicyclicVert r p :=
  if t.1 = 0 then .pole false
  else if ht : t.1 < p - 1 then .branchLink b ⟨t.1 - 1, by omega⟩
  else .pole true

/-- Definitional unfolding of `bicyclicBranchEnd`. -/
lemma bicyclicBranchEnd_def (r p : ℕ) (hp : 3 ≤ p) (b : Bool) (t : Fin p) :
    bicyclicBranchEnd r p hp b t =
      if t.1 = 0 then .pole false
      else if ht : t.1 < p - 1 then .branchLink b ⟨t.1 - 1, by omega⟩
      else .pole true := by rfl

@[simp]
theorem bicyclicBranchEnd_zero (r p : ℕ) (hp : 3 ≤ p) (b : Bool) :
    bicyclicBranchEnd r p hp b ⟨0, by omega⟩ = .pole false := by
  simp [bicyclicBranchEnd_def]

@[simp]
theorem bicyclicBranchEnd_last (r p : ℕ) (hp : 3 ≤ p) (b : Bool) :
    bicyclicBranchEnd r p hp b ⟨p - 1, by omega⟩ = .pole true := by
  simp [bicyclicBranchEnd_def, show p - 1 ≠ 0 by omega]

theorem bicyclicBranchEnd_inner (r p : ℕ) (hp : 3 ≤ p) (b : Bool) {t : Fin p}
    (ht0 : 0 < t.1) (ht1 : t.1 < p - 1) :
    bicyclicBranchEnd r p hp b t = .branchLink b ⟨t.1 - 1, by omega⟩ := by
  simp [bicyclicBranchEnd_def, show t.1 ≠ 0 by omega, ht1]

/-- Exact equality characterization for `bicyclicBranchEnd` across both branches. -/
theorem bicyclicBranchEnd_eq_iff {r p : ℕ} {hp : 3 ≤ p} {b₁ b₂ : Bool} {t₁ t₂ : Fin p} :
    bicyclicBranchEnd r p hp b₁ t₁ = bicyclicBranchEnd r p hp b₂ t₂ ↔
      (t₁.1 = 0 ∧ t₂.1 = 0) ∨ (t₁.1 = p - 1 ∧ t₂.1 = p - 1) ∨ (b₁ = b₂ ∧ t₁ = t₂) := by
  have ht1_lt := t₁.2; have ht2_lt := t₂.2
  rw [bicyclicBranchEnd_def, bicyclicBranchEnd_def]
  by_cases h10 : t₁.1 = 0 <;> by_cases h20 : t₂.1 = 0
  · simp [h10, h20]
  · rw [ite_eq_left h10, ite_eq_right h20]
    split_ifs <;> refine ⟨(fun h ↦ nomatch h), ?_⟩ <;>
      rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, rfl⟩) <;> first | exact (h20 h).elim | omega
  · rw [ite_eq_right h10, ite_eq_left h20]
    split_ifs <;> refine ⟨(fun h ↦ nomatch h), ?_⟩ <;>
      rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, rfl⟩) <;> first | exact (h10 h).elim | omega
  · rw [ite_eq_right h10, ite_eq_right h20]
    split_ifs with h1lt h2lt h2lt'
    · simp only [BicyclicVert.branchLink.injEq, Fin.mk.injEq]
      refine ⟨fun ⟨hb, ht⟩ ↦ Or.inr (Or.inr ⟨hb, Fin.ext (by omega)⟩), ?_⟩
      rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨rfl, rfl⟩) <;>
        first | exact (h10 h).elim | exact ⟨rfl, rfl⟩ | omega
    · refine ⟨(fun h ↦ nomatch h), ?_⟩
      rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩) <;>
        first | exact (h10 h).elim | exact (h2lt h1lt).elim | omega
    · refine ⟨(fun h ↦ nomatch h), ?_⟩
      rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, rfl⟩) <;>
        first | exact (h10 h).elim | exact (h1lt h2lt').elim | omega
    · exact ⟨fun _ ↦ Or.inr (Or.inl ⟨by omega, by omega⟩), fun _ ↦ rfl⟩

/-- Along a fixed branch `b : Bool`, `bicyclicBranchEnd r p hp b` is injective on `Fin p`. -/
theorem bicyclicBranchEnd_injective (r p : ℕ) (hp : 3 ≤ p) (b : Bool) :
    Function.Injective (bicyclicBranchEnd r p hp b) := by
  intro t₁ t₂ h
  rcases bicyclicBranchEnd_eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h12⟩
  · exact Fin.ext (h1.trans h2.symm)
  · exact Fin.ext (h1.trans h2.symm)
  · exact h12

/-- Neither `centerPriv` nor `branchPriv` is ever equal to a `bicyclicBranchEnd`. -/
theorem bicyclicBranchEnd_ne_branchPriv {r p : ℕ} {hp : 3 ≤ p} {b b' : Bool} {t : Fin p}
    {j : Fin (p - 1)} {k : Fin (r - 2)} :
    bicyclicBranchEnd r p hp b t ≠ .branchPriv b' j k := by
  rw [bicyclicBranchEnd_def]; split_ifs <;> simp

/-- The $j$-th hyperedge (`j : Fin (p - 1)`) along branch `b : Bool` of $B_{p, p}^{2, 2}$,
containing link endpoints `j` and `j + 1` together with the `r - 2` private vertices
`branchPriv b j k`. -/
def bicyclicBranchEdge (r p : ℕ) (hp : 3 ≤ p) (b : Bool) (j : Fin (p - 1)) :
    Finset (BicyclicVert r p) :=
  insert (bicyclicBranchEnd r p hp b ⟨j.1, by omega⟩)
    (insert (bicyclicBranchEnd r p hp b ⟨j.1 + 1, by omega⟩)
      (Finset.univ.map ⟨BicyclicVert.branchPriv b j,
        fun _ _ h ↦ (BicyclicVert.branchPriv.inj h).2.2⟩))

/-- Definitional unfolding of `bicyclicBranchEdge`. -/
lemma bicyclicBranchEdge_def (r p : ℕ) (hp : 3 ≤ p) (b : Bool) (j : Fin (p - 1)) :
    bicyclicBranchEdge r p hp b j =
      insert (bicyclicBranchEnd r p hp b ⟨j.1, by omega⟩)
        (insert (bicyclicBranchEnd r p hp b ⟨j.1 + 1, by omega⟩)
          (Finset.univ.map ⟨BicyclicVert.branchPriv b j,
            fun _ _ h ↦ (BicyclicVert.branchPriv.inj h).2.2⟩)) := by rfl

/-- Membership characterization for `bicyclicBranchEdge r p hp b j`. -/
@[simp, grind =]
theorem mem_bicyclicBranchEdge_iff {r p : ℕ} {hp : 3 ≤ p} {b : Bool} {j : Fin (p - 1)}
    {v : BicyclicVert r p} :
    v ∈ bicyclicBranchEdge r p hp b j ↔
      v = bicyclicBranchEnd r p hp b ⟨j.1, by omega⟩ ∨
        v = bicyclicBranchEnd r p hp b ⟨j.1 + 1, by omega⟩ ∨
        ∃ k : Fin (r - 2), v = .branchPriv b j k := by
  simp only [bicyclicBranchEdge_def, Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and]
  exact or_congr Iff.rfl (or_congr Iff.rfl ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩)

/-- Every `bicyclicBranchEdge r p hp b j` has cardinality `r` when `2 ≤ r`. -/
@[simp, grind =]
theorem card_bicyclicBranchEdge (r p : ℕ) (hr : 2 ≤ r) (hp : 3 ≤ p) (b : Bool) (j : Fin (p - 1)) :
    #(bicyclicBranchEdge r p hp b j) = r := by
  rw [bicyclicBranchEdge_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · omega
  · rw [Finset.mem_map]; rintro ⟨_, -, hk⟩; exact bicyclicBranchEnd_ne_branchPriv hk.symm
  · simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨fun hEq ↦ ?_, fun _ hk ↦ bicyclicBranchEnd_ne_branchPriv hk.symm⟩
    have hv := congrArg Fin.val (bicyclicBranchEnd_injective r p hp b hEq); dsimp at hv; omega

/-- When `3 ≤ r`, `(b, j) ↦ bicyclicBranchEdge r p hp b j` is injective. -/
theorem bicyclicBranchEdge_injective (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    Function.Injective (fun q : Bool × Fin (p - 1) ↦ bicyclicBranchEdge r p hp q.1 q.2) := by
  rintro ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ hEq
  dsimp only at hEq
  have hmem : BicyclicVert.branchPriv b₁ j₁ ⟨0, by omega⟩ ∈ bicyclicBranchEdge r p hp b₂ j₂ :=
    hEq ▸ mem_bicyclicBranchEdge_iff.mpr (Or.inr (Or.inr ⟨⟨0, by omega⟩, rfl⟩))
  rcases mem_bicyclicBranchEdge_iff.mp hmem with h1 | h2 | ⟨_, hk⟩
  · exact (bicyclicBranchEnd_ne_branchPriv h1.symm).elim
  · exact (bicyclicBranchEnd_ne_branchPriv h2.symm).elim
  · obtain ⟨rfl, rfl, -⟩ := BicyclicVert.branchPriv.inj hk; rfl

/-- When `3 ≤ r`, `bicyclicCenterEdge r p` is distinct from every `bicyclicBranchEdge`. -/
theorem bicyclicCenterEdge_ne_bicyclicBranchEdge (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p)
    (b : Bool) (j : Fin (p - 1)) :
    bicyclicCenterEdge r p ≠ bicyclicBranchEdge r p hp b j := by
  intro hEq
  have hmem : BicyclicVert.centerPriv ⟨0, by omega⟩ ∈ bicyclicBranchEdge r p hp b j :=
    hEq ▸ mem_bicyclicCenterEdge_iff.mpr (Or.inr (Or.inr ⟨⟨0, by omega⟩, rfl⟩))
  rcases mem_bicyclicBranchEdge_iff.mp hmem with h1 | h2 | ⟨_, hk⟩
  · rw [bicyclicBranchEnd_def] at h1; split_ifs at h1
  · rw [bicyclicBranchEnd_def] at h2; split_ifs at h2
  · cases hk

/-- Finset of all `2 * p - 1` hyperedges of $B_{p, p}^{2, 2}$ (`3 ≤ p`). -/
def bicyclicEdges (r p : ℕ) (hp : 3 ≤ p) : Finset (Finset (BicyclicVert r p)) :=
  insert (bicyclicCenterEdge r p)
    (Finset.univ.image fun q : Bool × Fin (p - 1) ↦ bicyclicBranchEdge r p hp q.1 q.2)

/-- Definitional unfolding of `bicyclicEdges`. -/
lemma bicyclicEdges_def (r p : ℕ) (hp : 3 ≤ p) :
    bicyclicEdges r p hp =
      insert (bicyclicCenterEdge r p)
        (Finset.univ.image fun q : Bool × Fin (p - 1) ↦ bicyclicBranchEdge r p hp q.1 q.2) := by
  rfl

/-- Membership characterization for `bicyclicEdges r p hp`. -/
@[simp, grind =]
theorem mem_bicyclicEdges_iff {r p : ℕ} {hp : 3 ≤ p} {e : Finset (BicyclicVert r p)} :
    e ∈ bicyclicEdges r p hp ↔
      e = bicyclicCenterEdge r p ∨
        ∃ (b : Bool) (j : Fin (p - 1)), bicyclicBranchEdge r p hp b j = e := by
  simp only [bicyclicEdges_def, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.exists]

/-- Exact cardinality `2 * p - 1` of `bicyclicEdges r p hp` when `3 ≤ r` and `3 ≤ p`. -/
@[simp, grind =]
theorem card_bicyclicEdges (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    #(bicyclicEdges r p hp) = 2 * p - 1 := by
  rw [bicyclicEdges_def, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ (bicyclicBranchEdge_injective r p hr hp),
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  · omega
  · rw [Finset.mem_image]; rintro ⟨⟨b, j⟩, -, hEq⟩
    exact bicyclicCenterEdge_ne_bicyclicBranchEdge r p hr hp b j hEq.symm

/-- Canonical $r$-uniform **bicyclic hypergraph** $B_{p, p}^{2, 2}$ on `BicyclicVert r p` for
`3 ≤ r` and `3 ≤ p`. -/
def bicyclicUniform (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    TauCeti.UniformHypergraph r (BicyclicVert r p) where
  edges := bicyclicEdges r p hp
  edge_card e he := by
    rcases mem_bicyclicEdges_iff.mp he with rfl | ⟨b, j, rfl⟩
    · exact card_bicyclicCenterEdge r p (by omega)
    · exact card_bicyclicBranchEdge r p (by omega) hp b j

/-- Definitional unfolding of `(bicyclicUniform r p hr hp).edges`. -/
lemma edges_bicyclicUniform (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    (bicyclicUniform r p hr hp).edges = bicyclicEdges r p hp := by rfl

/-- Canonical $r$-uniform bicyclic hypergraph $B_{p, p}^{2, 2}$ transported onto
`Fin ((2 * p - 1) * (r - 1) - 1)`. -/
noncomputable def bicyclicFin (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    TauCeti.UniformHypergraph r (Fin ((2 * p - 1) * (r - 1) - 1)) :=
  (bicyclicUniform r p hr hp).mapEquiv (Fintype.equivFinOfCardEq (card_bicyclicVert r p hr hp))

/-- Definitional unfolding of `bicyclicFin`. -/
lemma bicyclicFin_def (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    bicyclicFin r p hr hp =
      (bicyclicUniform r p hr hp).mapEquiv
        (Fintype.equivFinOfCardEq (card_bicyclicVert r p hr hp)) := by rfl

/-- Canonical isomorphism between `bicyclicUniform r p hr hp` and `bicyclicFin r p hr hp`. -/
noncomputable def isoBicyclicUniformFin (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    (bicyclicUniform r p hr hp).Iso (bicyclicFin r p hr hp) :=
  (bicyclicUniform r p hr hp).isoMapEquiv (Fintype.equivFinOfCardEq (card_bicyclicVert r p hr hp))

/-- Number of hyperedges of `bicyclicUniform r p hr hp` equals `2 * p - 1`. -/
@[simp, grind =]
theorem card_edges_bicyclicUniform (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    #(bicyclicUniform r p hr hp).edges = 2 * p - 1 := by
  rw [edges_bicyclicUniform, card_bicyclicEdges r p hr hp]

/-- Size of `(bicyclicUniform r p hr hp).toHypergraph` equals `2 * p - 1`. -/
theorem size_bicyclicUniform (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    (bicyclicUniform r p hr hp).toHypergraph.size = 2 * p - 1 := by
  rw [TauCeti.UniformHypergraph.toHypergraph_size, card_edges_bicyclicUniform]

/-- Order of `(bicyclicUniform r p hr hp).toHypergraph` equals `(2 * p - 1) * (r - 1) - 1`. -/
theorem order_bicyclicUniform (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    V((bicyclicUniform r p hr hp).toHypergraph).ncard = (2 * p - 1) * (r - 1) - 1 := by
  rw [TauCeti.UniformHypergraph.toHypergraph_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card,
    card_bicyclicVert r p hr hp]

/-- Connectedness of `(bicyclicUniform r p hr hp).toHypergraph` for `3 ≤ r` and `3 ≤ p`. -/
theorem isConnected_bicyclicUniform (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    (bicyclicUniform r p hr hp).toHypergraph.IsConnected := by
  set B := (bicyclicUniform r p hr hp).toHypergraph
  have hcentE : (bicyclicCenterEdge r p : Set (BicyclicVert r p)) ∈ E(B) :=
    TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr
      (by rw [edges_bicyclicUniform]; exact mem_bicyclicEdges_iff.mpr (Or.inl rfl))
  have hbrE : ∀ (b : Bool) (j : Fin (p - 1)),
      (bicyclicBranchEdge r p hp b j : Set (BicyclicVert r p)) ∈ E(B) := fun b j ↦
    TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr
      (by rw [edges_bicyclicUniform]; exact mem_bicyclicEdges_iff.mpr (Or.inr ⟨b, j, rfl⟩))
  have hreach_end : ∀ (b : Bool) (t : ℕ) (ht : t < p),
      B.VertReachable (.pole false) (bicyclicBranchEnd r p hp b ⟨t, ht⟩) := by
    intro b t; induction t with
    | zero =>
      intro ht; rw [bicyclicBranchEnd_zero]; exact Hypergraph.VertReachable.refl (by simp [B])
    | succ t ih =>
      intro ht; exact (ih (by omega)).trans <|
        Hypergraph.VertReachable.of_mem_edgeSet (hbrE b ⟨t, by omega⟩)
          (Finset.mem_coe.mpr (mem_bicyclicBranchEdge_iff.mpr (Or.inl rfl)))
          (Finset.mem_coe.mpr (mem_bicyclicBranchEdge_iff.mpr (Or.inr (Or.inl rfl))))
  have hreach_all : ∀ v : BicyclicVert r p, B.VertReachable (.pole false) v := by
    rintro (b | k | ⟨b, t⟩ | ⟨b, j, k⟩)
    · cases b
      · exact Hypergraph.VertReachable.refl (by simp [B])
      · exact Hypergraph.VertReachable.of_mem_edgeSet hcentE
          (Finset.mem_coe.mpr (mem_bicyclicCenterEdge_iff.mpr (Or.inl rfl)))
          (Finset.mem_coe.mpr (mem_bicyclicCenterEdge_iff.mpr (Or.inr (Or.inl rfl))))
    · exact Hypergraph.VertReachable.of_mem_edgeSet hcentE
        (Finset.mem_coe.mpr (mem_bicyclicCenterEdge_iff.mpr (Or.inl rfl)))
        (Finset.mem_coe.mpr (mem_bicyclicCenterEdge_iff.mpr (Or.inr (Or.inr ⟨k, rfl⟩))))
    · have h := hreach_end b (t.1 + 1) (by omega)
      rw [bicyclicBranchEnd_inner r p hp b (by dsimp; omega) (by dsimp; omega)] at h
      simpa using h
    · exact (hreach_end b j.1 (by omega)).trans <|
        Hypergraph.VertReachable.of_mem_edgeSet (hbrE b j)
          (Finset.mem_coe.mpr (mem_bicyclicBranchEdge_iff.mpr (Or.inl rfl)))
          (Finset.mem_coe.mpr (mem_bicyclicBranchEdge_iff.mpr (Or.inr (Or.inr ⟨k, rfl⟩))))
  exact ⟨⟨.pole false, by simp [B]⟩, fun u _ v _ ↦ (hreach_all u).symm.trans (hreach_all v)⟩

/-- Linearity of `(bicyclicUniform r p hr hp).toHypergraph`: since `3 ≤ p` (`2 ≤ p - 1`), any two
distinct hyperedges share at most one vertex. -/
theorem isLinear_bicyclicUniform (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    (bicyclicUniform r p hr hp).toHypergraph.IsLinear := by
  rw [Hypergraph.isLinear_def]
  intro e₁ he₁ e₂ he₂ hne x hx y hy
  rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet, edges_bicyclicUniform] at he₁ he₂
  obtain ⟨f₁, hf₁, rfl⟩ := he₁; obtain ⟨f₂, hf₂, rfl⟩ := he₂
  have hf_ne : f₁ ≠ f₂ := fun h ↦ hne (congrArg _ h)
  have hcent_br : ∀ (b : Bool) (j : Fin (p - 1)) {z : BicyclicVert r p},
      z ∈ bicyclicCenterEdge r p → z ∈ bicyclicBranchEdge r p hp b j →
      (j.1 = 0 ∧ z = .pole false) ∨ (j.1 + 1 = p - 1 ∧ z = .pole true) := by
    intro b j z hzc hzb
    rcases mem_bicyclicCenterEdge_iff.mp hzc with rfl | rfl | ⟨_, rfl⟩
    · rcases mem_bicyclicBranchEdge_iff.mp hzb with h1 | h2 | ⟨_, hk⟩
      · rw [← bicyclicBranchEnd_zero r p hp b] at h1
        exact Or.inl ⟨congrArg Fin.val (bicyclicBranchEnd_injective r p hp b h1.symm), rfl⟩
      · rw [← bicyclicBranchEnd_zero r p hp b] at h2
        have hv := congrArg Fin.val (bicyclicBranchEnd_injective r p hp b h2.symm)
        dsimp at hv; omega
      · cases hk
    · rcases mem_bicyclicBranchEdge_iff.mp hzb with h1 | h2 | ⟨_, hk⟩
      · rw [← bicyclicBranchEnd_last r p hp b] at h1
        have hv := congrArg Fin.val (bicyclicBranchEnd_injective r p hp b h1.symm)
        dsimp at hv; omega
      · rw [← bicyclicBranchEnd_last r p hp b] at h2
        exact Or.inr ⟨congrArg Fin.val (bicyclicBranchEnd_injective r p hp b h2.symm), rfl⟩
      · cases hk
    · rcases mem_bicyclicBranchEdge_iff.mp hzb with h1 | h2 | ⟨_, hk⟩
      · rw [bicyclicBranchEnd_def] at h1; split_ifs at h1
      · rw [bicyclicBranchEnd_def] at h2; split_ifs at h2
      · cases hk
  rcases mem_bicyclicEdges_iff.mp hf₁ with rfl | ⟨b₁, j₁, rfl⟩ <;>
    rcases mem_bicyclicEdges_iff.mp hf₂ with rfl | ⟨b₂, j₂, rfl⟩
  · exact (hf_ne rfl).elim
  · rcases hcent_br b₂ j₂ hx.1 hx.2 with ⟨hj, rfl⟩ | ⟨hj, rfl⟩ <;>
      rcases hcent_br b₂ j₂ hy.1 hy.2 with ⟨hj', rfl⟩ | ⟨hj', rfl⟩ <;> first | rfl | omega
  · rcases hcent_br b₁ j₁ hx.2 hx.1 with ⟨hj, rfl⟩ | ⟨hj, rfl⟩ <;>
      rcases hcent_br b₁ j₁ hy.2 hy.1 with ⟨hj', rfl⟩ | ⟨hj', rfl⟩ <;> first | rfl | omega
  · have hnp : ∀ {b b' : Bool} {j j' : Fin (p - 1)},
        bicyclicBranchEdge r p hp b j ≠ bicyclicBranchEdge r p hp b' j' →
        ∀ {z}, z ∈ bicyclicBranchEdge r p hp b' j' → ∀ k, z ≠ .branchPriv b j k := by
      intro b b' j j' hne' z hz k hk; subst hk
      rcases mem_bicyclicBranchEdge_iff.mp hz with g1 | g2 | ⟨_, hk'⟩
      · exact bicyclicBranchEnd_ne_branchPriv g1.symm
      · exact bicyclicBranchEnd_ne_branchPriv g2.symm
      · obtain ⟨rfl, rfl, -⟩ := BicyclicVert.branchPriv.inj hk'; exact hne' rfl
    have hend : ∀ {b : Bool} {j : Fin (p - 1)} {z}, z ∈ bicyclicBranchEdge r p hp b j →
        (∀ k, z ≠ .branchPriv b j k) →
        ∃ s : Fin p, (s.1 = j.1 ∨ s.1 = j.1 + 1) ∧ z = bicyclicBranchEnd r p hp b s := by
      intro b j z hz hn
      rcases mem_bicyclicBranchEdge_iff.mp hz with h1 | h2 | ⟨k, hk⟩
      · exact ⟨⟨j.1, by omega⟩, Or.inl rfl, h1⟩
      · exact ⟨⟨j.1 + 1, by omega⟩, Or.inr rfl, h2⟩
      · exact (hn k hk).elim
    have hbr_inter : ∀ {z : BicyclicVert r p},
        z ∈ bicyclicBranchEdge r p hp b₁ j₁ → z ∈ bicyclicBranchEdge r p hp b₂ j₂ →
        (j₁.1 = 0 ∧ j₂.1 = 0 ∧ z = .pole false) ∨
          (j₁.1 + 1 = p - 1 ∧ j₂.1 + 1 = p - 1 ∧ z = .pole true) ∨
          (b₁ = b₂ ∧ ((j₁.1 + 1 = j₂.1 ∧ z = bicyclicBranchEnd r p hp b₁ ⟨j₁.1 + 1, by omega⟩) ∨
            (j₂.1 + 1 = j₁.1 ∧ z = bicyclicBranchEnd r p hp b₁ ⟨j₁.1, by omega⟩))) := by
      intro z hz₁ hz₂
      obtain ⟨s, hs, rfl⟩ := hend hz₁ (hnp hf_ne hz₂)
      obtain ⟨t, ht, heq⟩ := hend hz₂ (hnp hf_ne.symm hz₁)
      rcases bicyclicBranchEnd_eq_iff.mp heq with ⟨hs0, ht0⟩ | ⟨hsl, htl⟩ | ⟨rfl, rfl⟩
      · have hs' : s = ⟨0, by omega⟩ := Fin.ext hs0
        exact Or.inl ⟨by omega, by omega, by rw [hs', bicyclicBranchEnd_zero]⟩
      · have hs' : s = ⟨p - 1, by omega⟩ := Fin.ext hsl
        exact Or.inr (Or.inl ⟨by omega, by omega, by rw [hs', bicyclicBranchEnd_last]⟩)
      · have hj_ne : j₁.1 ≠ j₂.1 := fun hj ↦ hf_ne (congrArg _ (Fin.ext hj))
        rcases hs with hs | hs <;> rcases ht with ht | ht
        · omega
        · exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨by omega, congrArg _ (Fin.ext hs)⟩⟩)
        · exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨by omega, congrArg _ (Fin.ext hs)⟩⟩)
        · omega
    rcases hbr_inter hx.1 hx.2 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;>
      rcases hbr_inter hy.1 hy.2 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;>
      first | rfl | omega

end SymmetricCarrier

/-! ### 2. Quotient Gluing of $\mathcal{C}_p^r$ and $\mathcal{P}_{p-1}^r$ -/

section QuotientGluing

/-- Left extremity `0` of the canonical $(p - 1)$-edge loose path
`TauCeti.UniformHypergraph.loosePath r (p - 1)`. -/
def pathStart (r p : ℕ) : Fin (1 + (r - 1) * (p - 1)) := ⟨0, by omega⟩

/-- Right extremity `(r - 1) * (p - 1)` of the canonical $(p - 1)$-edge loose path
`TauCeti.UniformHypergraph.loosePath r (p - 1)`. -/
def pathEnd (r p : ℕ) : Fin (1 + (r - 1) * (p - 1)) := ⟨(r - 1) * (p - 1), by omega⟩

/-- The two extremities `pathStart r p` and `pathEnd r p` of $\mathcal{P}_{p-1}^r$ are distinct
when `3 ≤ r` and `3 ≤ p`. -/
theorem pathStart_ne_pathEnd (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    pathStart r p ≠ pathEnd r p := fun h ↦ by
  have hv := congrArg Fin.val h; dsimp [pathStart, pathEnd] at hv
  have : 0 < (r - 1) * (p - 1) := Nat.mul_pos (by omega) (by omega); omega

/-- Extremity `pathStart r p` belongs to the first hyperedge of $\mathcal{P}_{p-1}^r$ and has
degree `1`. -/
theorem degree_loosePath_start (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    pathStart r p ∈ TauCeti.UniformHypergraph.loosePathEdge r (p - 1) ⟨0, by omega⟩ ∧
      (TauCeti.UniformHypergraph.loosePath r (p - 1)).degree (pathStart r p) = 1 := by
  have hmem0 : pathStart r p ∈ TauCeti.UniformHypergraph.loosePathEdge r (p - 1) ⟨0, by omega⟩ :=
    TauCeti.UniformHypergraph.mem_loosePathEdge_iff.mpr ⟨by dsimp [pathStart]; omega,
      by dsimp [pathStart]; omega⟩
  refine ⟨hmem0, ?_⟩; rw [TauCeti.UniformHypergraph.degree_def]
  have hinc : (TauCeti.UniformHypergraph.loosePath r (p - 1)).incEdges (pathStart r p) =
      {TauCeti.UniformHypergraph.loosePathEdge r (p - 1) ⟨0, by omega⟩} := by
    ext e; rw [TauCeti.UniformHypergraph.mem_incEdges_iff,
      TauCeti.UniformHypergraph.mem_edges_loosePath_iff, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ h ▸ ⟨⟨⟨0, by omega⟩, rfl⟩, hmem0⟩⟩
    rintro ⟨⟨j, rfl⟩, hv⟩
    obtain ⟨h1, -⟩ := TauCeti.UniformHypergraph.mem_loosePathEdge_iff.mp hv
    dsimp [pathStart] at h1
    rcases Nat.eq_zero_or_pos j.1 with h0 | hpos
    · exact congrArg _ (Fin.ext h0)
    · have : 0 < (r - 1) * j.1 := Nat.mul_pos (by omega) hpos; omega
  rw [hinc, Finset.card_singleton]

/-- Extremity `pathEnd r p` belongs to the last hyperedge of $\mathcal{P}_{p-1}^r$ and has
degree `1`. -/
theorem degree_loosePath_end (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    pathEnd r p ∈ TauCeti.UniformHypergraph.loosePathEdge r (p - 1) ⟨p - 2, by omega⟩ ∧
      (TauCeti.UniformHypergraph.loosePath r (p - 1)).degree (pathEnd r p) = 1 := by
  have hmul : (r - 1) * (p - 2) + (r - 1) = (r - 1) * (p - 1) := by
    calc (r - 1) * (p - 2) + (r - 1) = (r - 1) * (p - 2 + 1) := by ring
      _ = (r - 1) * (p - 1) := by rw [show p - 2 + 1 = p - 1 by omega]
  have hmem_last :
      pathEnd r p ∈ TauCeti.UniformHypergraph.loosePathEdge r (p - 1) ⟨p - 2, by omega⟩ :=
    TauCeti.UniformHypergraph.mem_loosePathEdge_iff.mpr ⟨by dsimp [pathEnd]; omega,
      by dsimp [pathEnd]; omega⟩
  refine ⟨hmem_last, ?_⟩; rw [TauCeti.UniformHypergraph.degree_def]
  have hinc : (TauCeti.UniformHypergraph.loosePath r (p - 1)).incEdges (pathEnd r p) =
      {TauCeti.UniformHypergraph.loosePathEdge r (p - 1) ⟨p - 2, by omega⟩} := by
    ext e; rw [TauCeti.UniformHypergraph.mem_incEdges_iff,
      TauCeti.UniformHypergraph.mem_edges_loosePath_iff, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ h ▸ ⟨⟨⟨p - 2, by omega⟩, rfl⟩, hmem_last⟩⟩
    rintro ⟨⟨j, rfl⟩, hv⟩
    obtain ⟨-, h2⟩ := TauCeti.UniformHypergraph.mem_loosePathEdge_iff.mp hv
    dsimp [pathEnd] at h2
    have hj_lt := j.2
    refine congrArg _ (Fin.ext (by_contra fun hne ↦ ?_))
    have hne' : j.1 ≠ p - 2 := hne
    have hle_mul := Nat.mul_le_mul_left (r - 1) (by omega : j.1 + 1 ≤ p - 2)
    have hr1 : r = (r - 1) + 1 := by omega
    have hstep : (r - 1) * j.1 + r = (r - 1) * (j.1 + 1) + 1 := by
      calc (r - 1) * j.1 + r = (r - 1) * j.1 + ((r - 1) + 1) := by rw [← hr1]
        _ = (r - 1) * (j.1 + 1) + 1 := by ring
    omega
  rw [hinc, Finset.card_singleton]

/-- Vertex `(0, 0)` belongs to `cycleEdge r p hr hp 0` and has degree `2` in
`looseCycleUniform r p hr hp`. -/
theorem degree_looseCycleUniform_zero_zero (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin p × Fin (r - 1)) ∈
        cycleEdge r p hr hp ⟨0, by omega⟩ ∧
      (looseCycleUniform r p hr hp).degree (⟨0, by omega⟩, ⟨0, by omega⟩) = 2 := by
  let v₀ : Fin p × Fin (r - 1) := (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hv₀ : v₀ ∈ cycleEdge r p hr hp ⟨0, by omega⟩ := mem_cycleEdge_iff.mpr (Or.inr rfl)
  refine ⟨hv₀, ?_⟩; rw [TauCeti.UniformHypergraph.degree_def]
  have hnxt_last : nextCycleIdx hp ⟨p - 1, by omega⟩ = ⟨0, by omega⟩ := by
    rw [nextCycleIdx_def]; ext; dsimp; rw [show p - 1 + 1 = p by omega, Nat.mod_self]
  have hinc : (looseCycleUniform r p hr hp).incEdges v₀ =
      {cycleEdge r p hr hp ⟨0, by omega⟩, cycleEdge r p hr hp ⟨p - 1, by omega⟩} := by
    ext e
    rw [TauCeti.UniformHypergraph.mem_incEdges_iff, edges_looseCycleUniform, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨i, rfl⟩, hmem⟩; rcases mem_cycleEdge_iff.mp hmem with hhead | hfst
      · exact Or.inr (congrArg _ (nextCycleIdx_injective hp
          (((congrArg Prod.fst hhead).symm).trans hnxt_last.symm)))
      · exact Or.inl (congrArg _ hfst.symm)
    · rintro (rfl | rfl)
      · exact ⟨⟨⟨0, by omega⟩, rfl⟩, hv₀⟩
      · exact ⟨⟨⟨p - 1, by omega⟩, rfl⟩,
          mem_cycleEdge_iff.mpr (Or.inl (Prod.ext hnxt_last.symm rfl))⟩
  refine hinc ▸ Finset.card_pair fun h ↦ ?_
  have hv := congrArg Fin.val (cycleEdge_injective r p hr hp h); dsimp at hv; omega

/-- Vertex `(1, 0)` belongs to `cycleEdge r p hr hp 0`, is distinct from `(0, 0)`, and has
degree `2` in `looseCycleUniform r p hr hp`. -/
theorem degree_looseCycleUniform_one_zero (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    ((⟨1, by omega⟩, ⟨0, by omega⟩) : Fin p × Fin (r - 1)) ∈
        cycleEdge r p hr hp ⟨0, by omega⟩ ∧
      ((⟨1, by omega⟩, ⟨0, by omega⟩) : Fin p × Fin (r - 1)) ≠
        (⟨0, by omega⟩, ⟨0, by omega⟩) ∧
      (looseCycleUniform r p hr hp).degree (⟨1, by omega⟩, ⟨0, by omega⟩) = 2 := by
  let v₁ : Fin p × Fin (r - 1) := (⟨1, by omega⟩, ⟨0, by omega⟩)
  have hnxt0 : nextCycleIdx hp ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    rw [nextCycleIdx_def]; ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
  have hv₁0 : v₁ ∈ cycleEdge r p hr hp ⟨0, by omega⟩ :=
    mem_cycleEdge_iff.mpr (Or.inl (Prod.ext hnxt0.symm rfl))
  have hv₁_ne : v₁ ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) := fun h ↦ by
    have := congrArg (fun q : Fin p × Fin (r - 1) ↦ q.1.1) h; simp [v₁] at this
  refine ⟨hv₁0, hv₁_ne, ?_⟩; rw [TauCeti.UniformHypergraph.degree_def]
  have hinc : (looseCycleUniform r p hr hp).incEdges v₁ =
      {cycleEdge r p hr hp ⟨0, by omega⟩, cycleEdge r p hr hp ⟨1, by omega⟩} := by
    ext e
    rw [TauCeti.UniformHypergraph.mem_incEdges_iff, edges_looseCycleUniform, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨i, rfl⟩, hmem⟩; rcases mem_cycleEdge_iff.mp hmem with hhead | hfst
      · exact Or.inl (congrArg _ (nextCycleIdx_injective hp
          (((congrArg Prod.fst hhead).symm).trans hnxt0.symm)))
      · exact Or.inr (congrArg _ hfst.symm)
    · rintro (rfl | rfl)
      · exact ⟨⟨⟨0, by omega⟩, rfl⟩, hv₁0⟩
      · exact ⟨⟨⟨1, by omega⟩, rfl⟩, mem_cycleEdge_iff.mpr (Or.inr rfl)⟩
  refine hinc ▸ Finset.card_pair fun h ↦ ?_
  have hv := congrArg Fin.val (cycleEdge_injective r p hr hp h); dsimp at hv; omega

/-- Disjoint-union vertex type `(Fin p × Fin (r - 1)) ⊕ Fin (1 + (r - 1) * (p - 1))` of
$\mathcal{C}_p^r$ and $\mathcal{P}_{p-1}^r$ prior to identifying extremities. -/
abbrev BicyclicPreVert (r p : ℕ) : Type :=
  (Fin p × Fin (r - 1)) ⊕ Fin (1 + (r - 1) * (p - 1))

/-- Generating relation identifying the two degree-$1$ extremities `pathStart r p` and `pathEnd r p`
of $\mathcal{P}_{p-1}^r$ with the two distinct degree-$2$ vertices `(0, 0)` and `(1, 0)` in edge `0`
of $\mathcal{C}_p^r$. -/
inductive BicyclicGlueStep (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    BicyclicPreVert r p → BicyclicPreVert r p → Prop
  /-- Identifies left extremity `0` of $\mathcal{P}_{p-1}^r$ with `(0, 0)` in $\mathcal{C}_p^r$. -/
  | glueLeft :
      BicyclicGlueStep r p hr hp (Sum.inr (pathStart r p))
        (Sum.inl (⟨0, by omega⟩, ⟨0, by omega⟩))
  /-- Identifies right extremity `(r - 1) * (p - 1)` of $\mathcal{P}_{p-1}^r$ with `(1, 0)` in
  $\mathcal{C}_p^r$. -/
  | glueRight :
      BicyclicGlueStep r p hr hp (Sum.inr (pathEnd r p))
        (Sum.inl (⟨1, by omega⟩, ⟨0, by omega⟩))

/-- Quotient vertex set of $B_{p, p}^{2, 2}$ obtained by identifying the extremities of
$\mathcal{P}_{p-1}^r$ with `(0, 0)` and `(1, 0)` in $\mathcal{C}_p^r$. -/
def BicyclicGluedVert (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) : Type :=
  Quot (BicyclicGlueStep r p hr hp)

/-- Canonical quotient projection onto `BicyclicGluedVert r p hr hp`. -/
def bicyclicGlueMk (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    BicyclicPreVert r p → BicyclicGluedVert r p hr hp :=
  Quot.mk (BicyclicGlueStep r p hr hp)

private def preVertToBicyclic (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    BicyclicPreVert r p → BicyclicVert r p
  | Sum.inl (i, j) =>
      if hi0 : i.1 = 0 then
        if hj0 : j.1 = 0 then .pole false else .centerPriv ⟨j.1 - 1, by omega⟩
      else
        if hj0 : j.1 = 0 then bicyclicBranchEnd r p hp true ⟨p - i.1, by omega⟩
        else .branchPriv true ⟨p - 1 - i.1, by omega⟩ ⟨j.1 - 1, by omega⟩
  | Sum.inr v =>
      if hrem : v.1 % (r - 1) = 0 then
        bicyclicBranchEnd r p hp false ⟨v.1 / (r - 1), (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
          have hp1 : p = (p - 1) + 1 := by omega
          have : p * (r - 1) = (r - 1) * (p - 1) + (r - 1) := by
            calc p * (r - 1) = ((p - 1) + 1) * (r - 1) := by rw [← hp1]
              _ = (r - 1) * (p - 1) + (r - 1) := by ring
          have hv2 := v.2; omega)⟩
      else
        .branchPriv false ⟨v.1 / (r - 1), by
          have hdiv := Nat.div_add_mod v.1 (r - 1); have hlt := v.2
          by_contra hge
          have := Nat.mul_le_mul_left (r - 1) (by omega : p - 1 ≤ v.1 / (r - 1)); omega⟩
          ⟨v.1 % (r - 1) - 1, by have := Nat.mod_lt v.1 (by omega : 0 < r - 1); omega⟩

private lemma preVertToBicyclic_glueStep {r p : ℕ} {hr : 3 ≤ r} {hp : 3 ≤ p}
    {x y : BicyclicPreVert r p} (h : BicyclicGlueStep r p hr hp x y) :
    preVertToBicyclic r p hr hp x = preVertToBicyclic r p hr hp y := by
  cases h with
  | glueLeft => simp [preVertToBicyclic, pathStart]
  | glueRight =>
    simp [preVertToBicyclic, pathEnd, Nat.mul_mod_right (r - 1) (p - 1),
      Nat.mul_div_right (p - 1) (by omega : 0 < r - 1)]

/-- Map descending `preVertToBicyclic` from `BicyclicGluedVert r p hr hp` to `BicyclicVert r p`. -/
def gluedToBicyclic (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    BicyclicGluedVert r p hr hp → BicyclicVert r p :=
  Quot.lift (preVertToBicyclic r p hr hp) fun _ _ h ↦ preVertToBicyclic_glueStep h

/-- Inverse coordinate map from `BicyclicVert r p` to `BicyclicGluedVert r p hr hp`. -/
def bicyclicToGlued (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    BicyclicVert r p → BicyclicGluedVert r p hr hp
  | .pole false => bicyclicGlueMk r p hr hp (Sum.inl (⟨0, by omega⟩, ⟨0, by omega⟩))
  | .pole true => bicyclicGlueMk r p hr hp (Sum.inl (⟨1, by omega⟩, ⟨0, by omega⟩))
  | .centerPriv k => bicyclicGlueMk r p hr hp (Sum.inl (⟨0, by omega⟩, ⟨k.1 + 1, by omega⟩))
  | .branchLink false t =>
      bicyclicGlueMk r p hr hp (Sum.inr ⟨(r - 1) * (t.1 + 1), by
        have := Nat.mul_le_mul_left (r - 1) (by omega : t.1 + 1 ≤ p - 1); omega⟩)
  | .branchLink true t =>
      bicyclicGlueMk r p hr hp (Sum.inl (⟨p - 1 - t.1, by omega⟩, ⟨0, by omega⟩))
  | .branchPriv false j k =>
      bicyclicGlueMk r p hr hp (Sum.inr ⟨(r - 1) * j.1 + (k.1 + 1), by
        have hk2 := k.2; have hj2 := j.2
        have hstep : (r - 1) * j.1 + (r - 1) = (r - 1) * (j.1 + 1) := by ring
        have := Nat.mul_le_mul_left (r - 1) (by omega : j.1 + 1 ≤ p - 1); omega⟩)
  | .branchPriv true j k =>
      bicyclicGlueMk r p hr hp (Sum.inl (⟨p - 1 - j.1, by omega⟩, ⟨k.1 + 1, by omega⟩))

/-- Explicit vertex equivalence between the quotient-glued carrier `BicyclicGluedVert r p hr hp`
and the symmetric coordinate carrier `BicyclicVert r p`. -/
def gluedBicyclicEquiv (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    BicyclicGluedVert r p hr hp ≃ BicyclicVert r p where
  toFun := gluedToBicyclic r p hr hp
  invFun := bicyclicToGlued r p hr hp
  left_inv := Quot.ind fun x ↦ by
    rcases x with ⟨i, j⟩ | v
    · have hi_lt := i.2; have hj_lt := j.2
      dsimp [gluedToBicyclic, preVertToBicyclic]
      split_ifs with hi0 hj0 hj0'
      · exact congrArg (Quot.mk _) (congrArg Sum.inl (Prod.ext (Fin.ext hi0.symm)
          (Fin.ext hj0.symm)))
      · exact congrArg (Quot.mk _) (congrArg Sum.inl (Prod.ext (Fin.ext hi0.symm)
          (Fin.ext (by dsimp; omega))))
      · by_cases hi1 : i.1 = 1
        · rw [show (⟨p - i.1, by omega⟩ : Fin p) = ⟨p - 1, by omega⟩ from Fin.ext (by dsimp; omega),
            bicyclicBranchEnd_last]
          exact congrArg (Quot.mk _) (congrArg Sum.inl (Prod.ext (Fin.ext hi1.symm)
            (Fin.ext hj0'.symm)))
        · rw [bicyclicBranchEnd_inner r p hp true (by dsimp; omega) (by dsimp; omega)]
          exact congrArg (Quot.mk _) (congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega))
            (Fin.ext hj0'.symm)))
      · exact congrArg (Quot.mk _) (congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega))
          (Fin.ext (by dsimp; omega))))
    · dsimp [gluedToBicyclic, preVertToBicyclic]
      split_ifs with hrem
      · have hv_eq : v.1 = (r - 1) * (v.1 / (r - 1)) := by
          have h := Nat.div_add_mod v.1 (r - 1); rw [hrem, add_zero] at h; exact h.symm
        by_cases hq0 : v.1 / (r - 1) = 0
        · have hzero : (⟨v.1 / (r - 1), by omega⟩ : Fin p) = ⟨0, by omega⟩ := Fin.ext hq0
          rw [hzero, bicyclicBranchEnd_zero,
            show v = pathStart r p from Fin.ext (by dsimp [pathStart]; rw [hv_eq, hq0, mul_zero])]
          exact (Quot.sound BicyclicGlueStep.glueLeft).symm
        · by_cases hqlast : v.1 / (r - 1) < p - 1
          · rw [bicyclicBranchEnd_inner r p hp false
              (by dsimp; exact Nat.pos_of_ne_zero hq0) (by dsimp; exact hqlast)]
            refine congrArg (Quot.mk _) (congrArg Sum.inr (Fin.ext ?_)); dsimp
            rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hq0), ← hv_eq]
          · have hq_eq : v.1 / (r - 1) = p - 1 := by
              have hlt := v.2; by_contra hne
              have hmul := Nat.mul_le_mul_left (r - 1) (by omega : p ≤ v.1 / (r - 1))
              have hp1 : p = (p - 1) + 1 := by omega
              have : (r - 1) * p = (r - 1) * (p - 1) + (r - 1) := by
                calc (r - 1) * p = (r - 1) * ((p - 1) + 1) := by rw [← hp1]
                  _ = (r - 1) * (p - 1) + (r - 1) := by ring
              omega
            have hlast : (⟨v.1 / (r - 1), by omega⟩ : Fin p) = ⟨p - 1, by omega⟩ := Fin.ext hq_eq
            rw [hlast, bicyclicBranchEnd_last,
              show v = pathEnd r p from Fin.ext (by dsimp [pathEnd]; rw [hv_eq, hq_eq])]
            exact (Quot.sound BicyclicGlueStep.glueRight).symm
      · refine congrArg (Quot.mk _) (congrArg Sum.inr (Fin.ext ?_)); dsimp
        have := Nat.div_add_mod v.1 (r - 1); have := Nat.pos_of_ne_zero hrem; omega
  right_inv v := by
    rcases v with b | k | ⟨b, t⟩ | ⟨b, j, k⟩
    · cases b <;> simp [bicyclicToGlued, bicyclicGlueMk, gluedToBicyclic, preVertToBicyclic]
    · dsimp [bicyclicToGlued, bicyclicGlueMk, gluedToBicyclic, preVertToBicyclic]
    · have ht2 := t.2; cases b
      · dsimp [bicyclicToGlued, bicyclicGlueMk, gluedToBicyclic, preVertToBicyclic]
        have hmod : ((r - 1) * (t.1 + 1)) % (r - 1) = 0 := Nat.mul_mod_right _ _
        have hdiv : ((r - 1) * (t.1 + 1)) / (r - 1) = t.1 + 1 := Nat.mul_div_right _ (by omega)
        rw [dite_eq_left hmod]
        have hfin : (⟨((r - 1) * (t.1 + 1)) / (r - 1), by omega⟩ : Fin p) = ⟨t.1 + 1, by omega⟩ :=
          Fin.ext hdiv
        rw [hfin, bicyclicBranchEnd_inner r p hp false (by dsimp; omega) (by dsimp; omega)]; rfl
      · dsimp [bicyclicToGlued, bicyclicGlueMk, gluedToBicyclic, preVertToBicyclic]
        rw [dite_eq_right (by omega),
          show (⟨p - (p - 1 - t.1), by omega⟩ : Fin p) = ⟨t.1 + 1, by omega⟩ from
            Fin.ext (by dsimp; omega),
          bicyclicBranchEnd_inner r p hp true (by dsimp; omega) (by dsimp; omega)]; rfl
    · have hj2 := j.2; have hk2 := k.2; cases b
      · dsimp [bicyclicToGlued, bicyclicGlueMk, gluedToBicyclic, preVertToBicyclic]
        have hk_lt : k.1 + 1 < r - 1 := by omega
        have hmod : ((r - 1) * j.1 + (k.1 + 1)) % (r - 1) = k.1 + 1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk_lt]
        have hdiv : ((r - 1) * j.1 + (k.1 + 1)) / (r - 1) = j.1 := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk_lt, add_zero]
        rw [dite_eq_right (by omega)]
        exact congrArg₂ (BicyclicVert.branchPriv false) (Fin.ext hdiv) (Fin.ext (by dsimp; omega))
      · dsimp [bicyclicToGlued, bicyclicGlueMk, gluedToBicyclic, preVertToBicyclic]
        rw [dite_eq_right (by omega)]
        exact congrArg₂ (BicyclicVert.branchPriv true) (Fin.ext (by dsimp; omega)) rfl

/-- Decidable equality on `BicyclicGluedVert r p hr hp` induced by `gluedBicyclicEquiv`. -/
instance instDecidableEqBicyclicGluedVert (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    DecidableEq (BicyclicGluedVert r p hr hp) := (gluedBicyclicEquiv r p hr hp).decidableEq

/-- Finite `Fintype` instance on `BicyclicGluedVert r p hr hp` induced by `gluedBicyclicEquiv`. -/
instance instFintypeBicyclicGluedVert (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    Fintype (BicyclicGluedVert r p hr hp) := Fintype.ofEquiv _ (gluedBicyclicEquiv r p hr hp).symm

private lemma image_cycleEdge_gluedEquiv (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) (i : Fin p) :
    ((cycleEdge r p hr hp i).image (fun u ↦ bicyclicGlueMk r p hr hp (Sum.inl u))).image
        (gluedBicyclicEquiv r p hr hp) =
      if hi0 : i.1 = 0 then bicyclicCenterEdge r p
      else bicyclicBranchEdge r p hp true ⟨p - 1 - i.1, by omega⟩ := by
  rw [Finset.image_image]
  have hle : #((cycleEdge r p hr hp i).image fun u ↦ preVertToBicyclic r p hr hp (Sum.inl u)) ≤ r :=
    Finset.card_image_le.trans_eq (card_cycleEdge r p hr hp i)
  change (cycleEdge r p hr hp i).image (fun u ↦ preVertToBicyclic r p hr hp (Sum.inl u)) = _
  have hi_lt := i.2; split_ifs with hi0
  · refine (Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_)
      (hle.trans_eq (card_bicyclicCenterEdge r p (by omega)).symm)).symm
    have hi_eq : i = ⟨0, Nat.zero_lt_of_lt hp⟩ := Fin.ext hi0
    have hnxt0 : nextCycleIdx hp ⟨0, Nat.zero_lt_of_lt hp⟩ = ⟨1, by omega⟩ := by
      rw [nextCycleIdx_def]; ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
    rw [hi_eq, Finset.mem_image]
    rcases mem_bicyclicCenterEdge_iff.mp hw with rfl | rfl | ⟨k, rfl⟩
    · exact ⟨(⟨0, Nat.zero_lt_of_lt hp⟩, ⟨0, by omega⟩), mem_cycleEdge_iff.mpr (Or.inr rfl),
        by simp [preVertToBicyclic]⟩
    · exact ⟨(⟨1, by omega⟩, ⟨0, by omega⟩),
        mem_cycleEdge_iff.mpr (Or.inl (Prod.ext hnxt0.symm rfl)), by simp [preVertToBicyclic]⟩
    · exact ⟨(⟨0, Nat.zero_lt_of_lt hp⟩, ⟨k.1 + 1, by omega⟩), mem_cycleEdge_iff.mpr (Or.inr rfl),
        rfl⟩
  · refine (Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_)
      (hle.trans_eq (card_bicyclicBranchEdge r p (by omega) hp true _).symm)).symm
    rw [Finset.mem_image]
    rcases mem_bicyclicBranchEdge_iff.mp hw with rfl | rfl | ⟨k, rfl⟩
    · by_cases hlast : i.1 + 1 < p
      · have hnxt : nextCycleIdx hp i = ⟨i.1 + 1, hlast⟩ := by
          rw [nextCycleIdx_def]; ext; dsimp; exact Nat.mod_eq_of_lt hlast
        exact ⟨(⟨i.1 + 1, hlast⟩, ⟨0, by omega⟩),
          mem_cycleEdge_iff.mpr (Or.inl (Prod.ext hnxt.symm rfl)),
          congrArg (bicyclicBranchEnd r p hp true) (Fin.ext (by dsimp; omega))⟩
      · have hnxt : nextCycleIdx hp i = ⟨0, by omega⟩ := by
          rw [nextCycleIdx_def]; ext; dsimp; rw [show i.1 + 1 = p by omega, Nat.mod_self]
        refine ⟨(⟨0, by omega⟩, ⟨0, by omega⟩),
          mem_cycleEdge_iff.mpr (Or.inl (Prod.ext hnxt.symm rfl)), ?_⟩
        dsimp [preVertToBicyclic]
        rw [show (⟨p - 1 - i.1, by omega⟩ : Fin p) = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega),
          bicyclicBranchEnd_zero]
    · refine ⟨(i, ⟨0, by omega⟩), mem_cycleEdge_iff.mpr (Or.inr rfl), ?_⟩
      dsimp [preVertToBicyclic]; rw [dite_eq_right hi0]
      exact congrArg (bicyclicBranchEnd r p hp true) (Fin.ext (by dsimp; omega))
    · refine ⟨(i, ⟨k.1 + 1, by omega⟩), mem_cycleEdge_iff.mpr (Or.inr rfl), ?_⟩
      dsimp [preVertToBicyclic]; rw [dite_eq_right hi0]

private lemma image_loosePathEdge_gluedEquiv (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p)
    (j : Fin (p - 1)) :
    ((TauCeti.UniformHypergraph.loosePathEdge r (p - 1) j).image
          (fun v ↦ bicyclicGlueMk r p hr hp (Sum.inr v))).image
        (gluedBicyclicEquiv r p hr hp) =
      bicyclicBranchEdge r p hp false j := by
  rw [Finset.image_image]
  have hle : #((TauCeti.UniformHypergraph.loosePathEdge r (p - 1) j).image
      fun v ↦ preVertToBicyclic r p hr hp (Sum.inr v)) ≤ r :=
    Finset.card_image_le.trans_eq (TauCeti.UniformHypergraph.card_loosePathEdge r (p - 1) j)
  change (TauCeti.UniformHypergraph.loosePathEdge r (p - 1) j).image
      (fun v ↦ preVertToBicyclic r p hr hp (Sum.inr v)) = _
  refine (Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_)
    (hle.trans_eq (card_bicyclicBranchEdge r p (by omega) hp false j).symm)).symm
  have hd : 0 < r - 1 := by omega
  have hj_lt := j.2
  rw [Finset.mem_image]
  rcases mem_bicyclicBranchEdge_iff.mp hw with rfl | rfl | ⟨k, rfl⟩
  · have hbound : (r - 1) * j.1 < 1 + (r - 1) * (p - 1) := by
      have := Nat.mul_le_mul_left (r - 1) (by omega : j.1 ≤ p - 1); omega
    refine ⟨⟨(r - 1) * j.1, hbound⟩,
      TauCeti.UniformHypergraph.mem_loosePathEdge_iff.mpr ⟨le_rfl, by dsimp; omega⟩, ?_⟩
    dsimp [preVertToBicyclic]; rw [dite_eq_left (Nat.mul_mod_right _ _)]
    exact congrArg (bicyclicBranchEnd r p hp false) (Fin.ext (Nat.mul_div_right j.1 hd))
  · have hbound : (r - 1) * (j.1 + 1) < 1 + (r - 1) * (p - 1) := by
      have := Nat.mul_le_mul_left (r - 1) (by omega : j.1 + 1 ≤ p - 1); omega
    have hstep : (r - 1) * (j.1 + 1) = (r - 1) * j.1 + (r - 1) := by ring
    refine ⟨⟨(r - 1) * (j.1 + 1), hbound⟩,
      TauCeti.UniformHypergraph.mem_loosePathEdge_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
    dsimp [preVertToBicyclic]; rw [dite_eq_left (Nat.mul_mod_right _ _)]
    exact congrArg (bicyclicBranchEnd r p hp false) (Fin.ext (Nat.mul_div_right (j.1 + 1) hd))
  · have hk2 := k.2; have hk_lt : k.1 + 1 < r - 1 := by omega
    have hbound : (r - 1) * j.1 + (k.1 + 1) < 1 + (r - 1) * (p - 1) := by
      have : (r - 1) * j.1 + (r - 1) = (r - 1) * (j.1 + 1) := by ring
      have := Nat.mul_le_mul_left (r - 1) (by omega : j.1 + 1 ≤ p - 1); omega
    refine ⟨⟨(r - 1) * j.1 + (k.1 + 1), hbound⟩,
      TauCeti.UniformHypergraph.mem_loosePathEdge_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
    dsimp [preVertToBicyclic]
    have hmod : ((r - 1) * j.1 + (k.1 + 1)) % (r - 1) = k.1 + 1 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk_lt]
    have hdiv : ((r - 1) * j.1 + (k.1 + 1)) / (r - 1) = j.1 := by
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hk_lt, add_zero]
    rw [dite_eq_right (by omega)]
    exact congrArg₂ (BicyclicVert.branchPriv false) (Fin.ext hdiv) (Fin.ext (by dsimp; omega))

/-- Literal quotient-glued $r$-uniform bicyclic hypergraph $B_{p, p}^{2, 2}$ obtained by pushing
forward the hyperedges of $\mathcal{C}_p^r$ and $\mathcal{P}_{p-1}^r$ onto `BicyclicGluedVert`. -/
def gluedBicyclicUniform (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    TauCeti.UniformHypergraph r (BicyclicGluedVert r p hr hp) where
  edges :=
    (looseCycleUniform r p hr hp).edges.image
        (fun e ↦ e.image fun u ↦ bicyclicGlueMk r p hr hp (Sum.inl u)) ∪
      (TauCeti.UniformHypergraph.loosePath r (p - 1)).edges.image
        (fun e ↦ e.image fun v ↦ bicyclicGlueMk r p hr hp (Sum.inr v))
  edge_card f hf := by
    rw [← Finset.card_image_of_injective f (gluedBicyclicEquiv r p hr hp).injective]
    rcases Finset.mem_union.mp hf with hcyc | hpath
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hcyc
      rw [edges_looseCycleUniform, Finset.mem_image] at he; obtain ⟨i, -, rfl⟩ := he
      rw [image_cycleEdge_gluedEquiv]; split_ifs
      · exact card_bicyclicCenterEdge r p (by omega)
      · exact card_bicyclicBranchEdge r p (by omega) hp true _
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hpath
      obtain ⟨j, rfl⟩ := TauCeti.UniformHypergraph.mem_edges_loosePath_iff.mp he
      rw [image_loosePathEdge_gluedEquiv]; exact card_bicyclicBranchEdge r p (by omega) hp false j

/-- Explicit isomorphism from `gluedBicyclicUniform r p hr hp` to `bicyclicUniform r p hr hp`. -/
def isoGluedBicyclicUniform (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    (gluedBicyclicUniform r p hr hp).Iso (bicyclicUniform r p hr hp) where
  toEquiv := gluedBicyclicEquiv r p hr hp
  mem_edges_iff f _ := by
    have hmap : f.map (gluedBicyclicEquiv r p hr hp).toEmbedding =
        f.image (gluedBicyclicEquiv r p hr hp) := Finset.map_eq_image _ _
    rw [hmap, edges_bicyclicUniform]; constructor
    · intro hf; rcases Finset.mem_union.mp hf with hcyc | hpath
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hcyc
        rw [edges_looseCycleUniform, Finset.mem_image] at he; obtain ⟨i, -, rfl⟩ := he
        rw [image_cycleEdge_gluedEquiv]; split_ifs
        · exact mem_bicyclicEdges_iff.mpr (Or.inl rfl)
        · exact mem_bicyclicEdges_iff.mpr (Or.inr ⟨true, _, rfl⟩)
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hpath
        obtain ⟨j, rfl⟩ := TauCeti.UniformHypergraph.mem_edges_loosePath_iff.mp he
        rw [image_loosePathEdge_gluedEquiv]
        exact mem_bicyclicEdges_iff.mpr (Or.inr ⟨false, j, rfl⟩)
    · intro himg
      have hinj : ∀ g₁ g₂ : Finset (BicyclicGluedVert r p hr hp),
          g₁.image (gluedBicyclicEquiv r p hr hp) = g₂.image (gluedBicyclicEquiv r p hr hp) →
          g₁ = g₂ := fun _ _ h ↦ Finset.image_injective (gluedBicyclicEquiv r p hr hp).injective h
      rcases mem_bicyclicEdges_iff.mp himg with hcent | ⟨b, j, hbr⟩
      · have h0 := image_cycleEdge_gluedEquiv r p hr hp ⟨0, by omega⟩
        simp only [↓reduceDIte] at h0
        rw [hinj _ _ (hcent.trans h0.symm)]
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨cycleEdge r p hr hp ⟨0, by omega⟩,
          ?_, rfl⟩)
        rw [edges_looseCycleUniform]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · cases b
        · rw [hinj _ _ (hbr.symm.trans (image_loosePathEdge_gluedEquiv r p hr hp j).symm)]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨TauCeti.UniformHypergraph.loosePathEdge r (p - 1) j,
              TauCeti.UniformHypergraph.mem_edges_loosePath_iff.mpr ⟨j, rfl⟩, rfl⟩)
        · have hj2 := j.2; let i : Fin p := ⟨p - 1 - j.1, by omega⟩
          have hi0 : i.1 ≠ 0 := by dsimp [i]; omega
          have hi_eq : (⟨p - 1 - i.1, by omega⟩ : Fin (p - 1)) = j := Fin.ext (by dsimp [i]; omega)
          have hcyc := image_cycleEdge_gluedEquiv r p hr hp i
          rw [dite_eq_right hi0, hi_eq] at hcyc
          rw [hinj _ _ (hbr.symm.trans hcyc.symm)]
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨cycleEdge r p hr hp i, ?_, rfl⟩)
          rw [edges_looseCycleUniform]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

end QuotientGluing

end Papers.arxiv_1712_07357
