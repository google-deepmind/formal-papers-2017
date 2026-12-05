module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Kloster, Daniel Král', and
   Blair D. Sullivan, "Walk entropy and walk-regularity", arXiv:1708.09700 (v1),
   https://arxiv.org/abs/1708.09700. Original paper copyright (c) 2017 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.WalkEntropy

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The Kloster–Král'–Sullivan Non-Regular Maximum-Walk-Entropy Counterexample

This module formalizes the graph family `Papers.arxiv_1708_09700.klosterGraph` (`H_m`), the
24-vertex counterexample `Papers.arxiv_1708_09700.klosterGraphFour` (`H_4`, with its `Fin 24`
isomorphic model `Papers.arxiv_1708_09700.klosterGraphFin24`), its explicit 24-vector orthonormal
eigenbasis and closed-form subgraph centralities, the proof that `H_4` achieves maximum walk
entropy `Real.log 24` at two positive inverse temperatures `0 < β₁ < 1 < β₂`, and the refutations
of Benzi's walk-entropy conjecture and the Estrada–de la Peña non-regular walk-entropy conjecture.

## Main declarations

- **Graph family and symmetries**: `Papers.arxiv_1708_09700.klosterGraph`,
  `Papers.arxiv_1708_09700.klosterGraphFour`, `Papers.arxiv_1708_09700.klosterGraphFin24`,
  `Papers.arxiv_1708_09700.klosterGraphFourIsoFin24`,
  `Papers.arxiv_1708_09700.card_klosterGraph_verts`,
  `Papers.arxiv_1708_09700.card_klosterGraphFour_verts`,
  `Papers.arxiv_1708_09700.degree_klosterGraph_hub`,
  `Papers.arxiv_1708_09700.degree_klosterGraph_clique`,
  `Papers.arxiv_1708_09700.not_exists_isRegularOfDegree_klosterGraph`,
  `Papers.arxiv_1708_09700.not_isWalkRegular_klosterGraph`,
  `Papers.arxiv_1708_09700.klosterRowPermIso`, `Papers.arxiv_1708_09700.klosterCliquePermIso`,
  `Papers.arxiv_1708_09700.exists_aut_klosterGraph_of_degree_eq`,
  `Papers.arxiv_1708_09700.klosterHubCentrality`,
  `Papers.arxiv_1708_09700.klosterCliqueCentrality`,
  `Papers.arxiv_1708_09700.walkEntropy_klosterGraphFour_eq_log_twentyFour_iff`.
- **Spectral decomposition and centralities**:
  `Papers.arxiv_1708_09700.klosterOrthonormalBasis`,
  `Papers.arxiv_1708_09700.klosterEigenvalue`,
  `Papers.arxiv_1708_09700.adjMatrix_klosterGraphFour_mulVec_klosterOrthonormalBasis`,
  `Papers.arxiv_1708_09700.spectrumMultiset_toFinset_klosterGraphFour`,
  `Papers.arxiv_1708_09700.card_spectrumMultiset_toFinset_klosterGraphFour`,
  `Papers.arxiv_1708_09700.klosterHubCentrality_eq`,
  `Papers.arxiv_1708_09700.klosterCliqueCentrality_eq`.
- **Maximum-entropy roots and refutations**:
  `Papers.arxiv_1708_09700.iteratedDeriv_two_klosterHubCentrality_zero`,
  `Papers.arxiv_1708_09700.iteratedDeriv_two_klosterCliqueCentrality_zero`,
  `Papers.arxiv_1708_09700.exists_pos_klosterCliqueCentrality_lt_hub`,
  `Papers.arxiv_1708_09700.abs_klosterHubCentrality_one_sub_lt`,
  `Papers.arxiv_1708_09700.abs_klosterCliqueCentrality_one_sub_lt`,
  `Papers.arxiv_1708_09700.klosterHubCentrality_one_lt_clique`,
  `Papers.arxiv_1708_09700.exists_mem_Ioo_zero_one_walkEntropy_klosterGraphFour_eq`,
  `Papers.arxiv_1708_09700.exists_pos_walkEntropy_klosterGraphFour_eq_log_twentyFour`,
  `Papers.arxiv_1708_09700.exists_pos_walkEntropy_klosterGraphFin24_eq_log_twentyFour`,
  `Papers.arxiv_1708_09700.exists_klosterCliqueCentrality_lt_hub_of_le`,
  `Papers.arxiv_1708_09700.exists_one_lt_walkEntropy_klosterGraphFour_eq_log_twentyFour`,
  `Papers.arxiv_1708_09700.exists_two_ne_pos_walkEntropy_klosterGraphFour_eq`,
  `Papers.arxiv_1708_09700.not_forall_isWalkRegular_iff_exists_pos_walkEntropy_eq`,
  `Papers.arxiv_1708_09700.not_forall_walkEntropy_lt_log_card_of_not_regular`.

## Source correspondence

Corresponds to `walk-regular.tex` (`arXiv:1708.09700v1`), Section 1 (Conjectures 2 and 3) and
Section 2 (Equation (1), Figure 1, Table 1, Theorem 2, and the second root `β > 1`).
-/

public section

open scoped BigOperators Matrix RealInnerProductSpace
open SimpleGraph

namespace Papers.arxiv_1708_09700

/-! ### 1. The Kloster–Král'–Sullivan Graph Family `H_m` and `H_4` -/

section GraphFamily

/-- The **Kloster–Král'–Sullivan graph family** `H_m` on `Fin (m + 2) × Fin m`: block `0` consists
of `m` pairwise non-adjacent hub vertices `(0, r)`, each block `c.succ` (`c : Fin (m + 1)`) forms
an `m`-clique, and each clique `c.succ` is joined to block `0` by `(0, r) ~ (c.succ, r)`. -/
def klosterGraph (m : ℕ) : SimpleGraph (Fin (m + 2) × Fin m) where
  Adj u v := (u.1 = 0 ∧ v.1 ≠ 0 ∧ u.2 = v.2) ∨ (u.1 ≠ 0 ∧ v.1 = 0 ∧ u.2 = v.2) ∨
    (u.1 ≠ 0 ∧ u.1 = v.1 ∧ u.2 ≠ v.2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h3.symm⟩)
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inr ⟨h2 ▸ h1, h2.symm, h3.symm⟩)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, _, h3⟩
    · exact h2 h1
    · exact h1 h2
    · exact h3 rfl⟩

/-- Decidable adjacency relation on `Papers.arxiv_1708_09700.klosterGraph m`. -/
instance instDecidableRelKlosterGraphAdj (m : ℕ) : DecidableRel (klosterGraph m).Adj :=
  fun u v ↦ inferInstanceAs <| Decidable ((u.1 = 0 ∧ v.1 ≠ 0 ∧ u.2 = v.2) ∨
    (u.1 ≠ 0 ∧ v.1 = 0 ∧ u.2 = v.2) ∨ (u.1 ≠ 0 ∧ u.1 = v.1 ∧ u.2 ≠ v.2))
theorem klosterGraph_def (m : ℕ) : (klosterGraph m).Adj = fun u v ↦
    (u.1 = 0 ∧ v.1 ≠ 0 ∧ u.2 = v.2) ∨ (u.1 ≠ 0 ∧ v.1 = 0 ∧ u.2 = v.2) ∨
      (u.1 ≠ 0 ∧ u.1 = v.1 ∧ u.2 ≠ v.2) := by rfl
@[simp, grind =]
theorem klosterGraph_adj (m : ℕ) (u v : Fin (m + 2) × Fin m) :
    (klosterGraph m).Adj u v ↔ (u.1 = 0 ∧ v.1 ≠ 0 ∧ u.2 = v.2) ∨
      (u.1 ≠ 0 ∧ v.1 = 0 ∧ u.2 = v.2) ∨ (u.1 ≠ 0 ∧ u.1 = v.1 ∧ u.2 ≠ v.2) := by rfl

/-- The 24-vertex Kloster–Král'–Sullivan counterexample graph `H_4` on `Fin 6 × Fin 4`. -/
abbrev klosterGraphFour : SimpleGraph (Fin 6 × Fin 4) := klosterGraph 4
/-- The 24-vertex counterexample graph `H_4` transported to `Fin 24` via `finProdFinEquiv`. -/
def klosterGraphFin24 : SimpleGraph (Fin 24) :=
  klosterGraphFour.comap (finProdFinEquiv : Fin 6 × Fin 4 ≃ Fin 24).symm
theorem klosterGraphFin24_def : klosterGraphFin24 =
    klosterGraphFour.comap (finProdFinEquiv : Fin 6 × Fin 4 ≃ Fin 24).symm := by rfl
@[simp, grind =]
theorem klosterGraphFin24_adj (i j : Fin 24) : klosterGraphFin24.Adj i j ↔
    klosterGraphFour.Adj ((finProdFinEquiv : Fin 6 × Fin 4 ≃ Fin 24).symm i)
      ((finProdFinEquiv : Fin 6 × Fin 4 ≃ Fin 24).symm j) := by rfl
/-- Decidable adjacency relation on `Papers.arxiv_1708_09700.klosterGraphFin24`. -/
instance instDecidableRelKlosterGraphFin24Adj : DecidableRel klosterGraphFin24.Adj :=
  fun i j ↦ inferInstanceAs <| Decidable
    (klosterGraphFour.Adj ((finProdFinEquiv : Fin 6 × Fin 4 ≃ Fin 24).symm i)
      ((finProdFinEquiv : Fin 6 × Fin 4 ≃ Fin 24).symm j))
/-- Canonical graph isomorphism `klosterGraphFour ≃g klosterGraphFin24` via `finProdFinEquiv`. -/
def klosterGraphFourIsoFin24 : klosterGraphFour ≃g klosterGraphFin24 :=
  (Iso.comap (finProdFinEquiv : Fin 6 × Fin 4 ≃ Fin 24).symm klosterGraphFour).symm
@[simp, grind =]
theorem klosterGraphFourIsoFin24_apply (u : Fin 6 × Fin 4) :
    klosterGraphFourIsoFin24 u = (finProdFinEquiv : Fin 6 × Fin 4 ≃ Fin 24) u := by rfl
/-- The vertex set `Fin (m + 2) × Fin m` of `klosterGraph m` has cardinality `m ^ 2 + 2 * m`. -/
theorem card_klosterGraph_verts (m : ℕ) :
    Fintype.card (Fin (m + 2) × Fin m) = m ^ 2 + 2 * m := by
  simp only [Fintype.card_prod, Fintype.card_fin]; ring
/-- The vertex set `Fin 6 × Fin 4` of `klosterGraphFour` has cardinality `24`. -/
theorem card_klosterGraphFour_verts : Fintype.card (Fin 6 × Fin 4) = 24 := by decide
/-- The hub–hub diagonal block `(0, 0)` of `(klosterGraph m).adjMatrix ℝ` vanishes. -/
@[grind =]
theorem adjMatrix_klosterGraph_zero_zero (m : ℕ) (i j : Fin m) :
    (klosterGraph m).adjMatrix ℝ (0, i) (0, j) = 0 := by simp [adjMatrix_apply]

/-- Each hub-to-clique block `(0, c.succ)` of `(klosterGraph m).adjMatrix ℝ` is the identity matrix.
-/
@[grind =]
theorem adjMatrix_klosterGraph_zero_succ (m : ℕ) (c : Fin (m + 1)) (i j : Fin m) :
    (klosterGraph m).adjMatrix ℝ (0, i) (c.succ, j) = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
  simp [adjMatrix_apply, Matrix.one_apply, Fin.succ_ne_zero]

/-- Each clique-to-hub block `(c.succ, 0)` of `(klosterGraph m).adjMatrix ℝ` is the identity matrix.
-/
@[grind =]
theorem adjMatrix_klosterGraph_succ_zero (m : ℕ) (c : Fin (m + 1)) (i j : Fin m) :
    (klosterGraph m).adjMatrix ℝ (c.succ, i) (0, j) = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
  simp [adjMatrix_apply, Matrix.one_apply, Fin.succ_ne_zero]

/-- Each diagonal clique block `(c.succ, c.succ)` equals `(⊤ : SimpleGraph (Fin m)).adjMatrix ℝ`.
-/
@[grind =]
theorem adjMatrix_klosterGraph_succ_succ_same (m : ℕ) (c : Fin (m + 1)) (i j : Fin m) :
    (klosterGraph m).adjMatrix ℝ (c.succ, i) (c.succ, j) =
      (⊤ : SimpleGraph (Fin m)).adjMatrix ℝ i j := by simp [adjMatrix_apply, Fin.succ_ne_zero]

/-- Off-diagonal clique blocks `(c₁.succ, c₂.succ)` (`c₁ ≠ c₂`) vanish identically. -/
theorem adjMatrix_klosterGraph_succ_succ_of_ne {m : ℕ} {c₁ c₂ : Fin (m + 1)} (hc : c₁ ≠ c₂)
    (i j : Fin m) : (klosterGraph m).adjMatrix ℝ (c₁.succ, i) (c₂.succ, j) = 0 := by
  simp [adjMatrix_apply, Fin.succ_ne_zero, Fin.succ_inj.ne.mpr hc]

/-- Every hub vertex `(0, r)` in `klosterGraph m` has degree `m + 1`. -/
@[simp, grind =]
theorem degree_klosterGraph_hub (m : ℕ) (r : Fin m) : (klosterGraph m).degree (0, r) = m + 1 := by
  have hnbhd : (klosterGraph m).neighborFinset (0, r) =
      Finset.univ.image (fun c : Fin (m + 1) ↦ (c.succ, r)) := by
    ext ⟨a, s⟩
    simp only [mem_neighborFinset, klosterGraph_adj, true_and, ne_eq, not_true_eq_false, false_and,
      or_false, Finset.mem_image, Finset.mem_univ, Prod.mk.injEq]
    exact ⟨fun ⟨ha, hs⟩ ↦ ⟨a.pred ha, Fin.succ_pred a ha, hs⟩,
      fun ⟨c, hc, hs⟩ ↦ ⟨hc ▸ Fin.succ_ne_zero c, hs⟩⟩
  have hinj : Function.Injective (fun c : Fin (m + 1) ↦ (c.succ, r)) :=
    fun _ _ h ↦ Fin.succ_inj.mp (congrArg Prod.fst h)
  rw [degree, hnbhd, Finset.card_image_of_injective _ hinj]; simp

/-- Every hub vertex `(0, r)` in `klosterGraphFour` has degree `5`. -/
theorem degree_klosterGraphFour_hub (r : Fin 4) : klosterGraphFour.degree (0, r) = 5 :=
  degree_klosterGraph_hub 4 r

/-- For `1 ≤ m`, every clique vertex `(c.succ, r)` in `klosterGraph m` has degree `m`. -/
theorem degree_klosterGraph_clique {m : ℕ} (hm : 1 ≤ m) (c : Fin (m + 1)) (r : Fin m) :
    (klosterGraph m).degree (c.succ, r) = m := by
  let S : Finset (Fin (m + 2) × Fin m) := (Finset.univ.erase r).image (fun s : Fin m ↦ (c.succ, s))
  have hnotMem : ((0 : Fin (m + 2)), r) ∉ S := by simp [S, Fin.succ_ne_zero]
  have hnbhd : (klosterGraph m).neighborFinset (c.succ, r) = insert (0, r) S := by
    ext ⟨a, s⟩
    simp only [mem_neighborFinset, klosterGraph_adj, Fin.succ_ne_zero, false_and, ne_eq,
      not_false_eq_true, true_and, false_or, Finset.mem_insert, Prod.mk.injEq, Finset.mem_image,
      Finset.mem_erase, Finset.mem_univ, and_true, S]
    exact ⟨fun h ↦ h.elim (fun ⟨ha, hs⟩ ↦ Or.inl ⟨ha, hs.symm⟩)
        (fun ⟨ha, hs⟩ ↦ Or.inr ⟨s, Ne.symm hs, ha, rfl⟩),
      fun h ↦ h.elim (fun ⟨ha, hs⟩ ↦ Or.inl ⟨ha, hs.symm⟩)
        (fun ⟨t, ht, ha, hs⟩ ↦ Or.inr ⟨ha, hs ▸ Ne.symm ht⟩)⟩
  rw [degree, hnbhd, Finset.card_insert_of_notMem hnotMem,
    Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin,
    Nat.sub_add_cancel hm]
@[simp]
theorem degree_klosterGraphFour_clique (c : Fin 5) (r : Fin 4) :
    klosterGraphFour.degree (c.succ, r) = 4 := degree_klosterGraph_clique (by decide) c r

/-- For `1 ≤ m`, `klosterGraph m` is not degree-regular of any degree `d`. -/
theorem not_exists_isRegularOfDegree_klosterGraph {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ d : ℕ, (klosterGraph m).IsRegularOfDegree d := by
  rintro ⟨d, hd⟩
  have h0 := hd (0, ⟨0, hm⟩); have h1 := hd ((0 : Fin (m + 1)).succ, ⟨0, hm⟩)
  rw [degree_klosterGraph_hub] at h0; rw [degree_klosterGraph_clique hm] at h1; omega
/-- `klosterGraphFour` is not degree-regular of any degree `d`. -/
theorem not_exists_isRegularOfDegree_klosterGraphFour :
    ¬ ∃ d : ℕ, klosterGraphFour.IsRegularOfDegree d :=
  not_exists_isRegularOfDegree_klosterGraph (by decide)
/-- `klosterGraphFin24` is not degree-regular of any degree `d`. -/
theorem not_exists_isRegularOfDegree_klosterGraphFin24 :
    ¬ ∃ d : ℕ, klosterGraphFin24.IsRegularOfDegree d := fun ⟨d, hd⟩ ↦
  not_exists_isRegularOfDegree_klosterGraphFour
    ⟨d, fun u ↦ (klosterGraphFourIsoFin24.degree_eq u).symm.trans (hd (klosterGraphFourIsoFin24 u))⟩

/-- For `1 ≤ m`, `klosterGraph m` is not walk-regular. -/
theorem not_isWalkRegular_klosterGraph {m : ℕ} (hm : 1 ≤ m) : ¬ (klosterGraph m).IsWalkRegular := by
  have : Nonempty (Fin (m + 2) × Fin m) := ⟨(0, ⟨0, hm⟩)⟩
  exact fun h ↦ not_exists_isRegularOfDegree_klosterGraph hm h.exists_isRegularOfDegree
/-- `klosterGraphFour` is not walk-regular. -/
theorem not_isWalkRegular_klosterGraphFour : ¬ klosterGraphFour.IsWalkRegular :=
  not_isWalkRegular_klosterGraph (by decide)
/-- `klosterGraphFin24` is not walk-regular. -/
theorem not_isWalkRegular_klosterGraphFin24 : ¬ klosterGraphFin24.IsWalkRegular :=
  klosterGraphFourIsoFin24.isWalkRegular_iff.not.mp not_isWalkRegular_klosterGraphFour

/-- Automorphism of `klosterGraph m` permuting row coordinates uniformly by `σ`. -/
def klosterRowPermIso (m : ℕ) (σ : Equiv.Perm (Fin m)) : klosterGraph m ≃g klosterGraph m where
  toEquiv := Equiv.prodCongr (Equiv.refl (Fin (m + 2))) σ
  map_rel_iff' := by simp [σ.injective.eq_iff]
@[simp, grind =]
theorem klosterRowPermIso_apply (m : ℕ) (σ : Equiv.Perm (Fin m)) (u : Fin (m + 2) × Fin m) :
    klosterRowPermIso m σ u = (u.1, σ u.2) := by rfl

private def finSuccPerm {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun c ↦ (τ c).succ)
  invFun := Fin.cases 0 (fun c ↦ (τ.symm c).succ)
  left_inv x := Fin.cases rfl (fun c ↦ by simp) x
  right_inv x := Fin.cases rfl (fun c ↦ by simp) x
private lemma finSuccPerm_eq_zero_iff {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin (n + 1)) :
    finSuccPerm τ x = 0 ↔ x = 0 :=
  Fin.cases Iff.rfl (fun c ↦ by change (τ c).succ = 0 ↔ c.succ = 0; simp [Fin.succ_ne_zero]) x

/-- Automorphism of `klosterGraph m` fixing block `0` and permuting cliques by `τ`. -/
def klosterCliquePermIso (m : ℕ) (τ : Equiv.Perm (Fin (m + 1))) :
    klosterGraph m ≃g klosterGraph m where
  toEquiv := Equiv.prodCongr (finSuccPerm τ) (Equiv.refl (Fin m))
  map_rel_iff' := by simp [finSuccPerm_eq_zero_iff, (finSuccPerm τ).injective.eq_iff]
@[simp, grind =]
theorem klosterCliquePermIso_zero (m : ℕ) (τ : Equiv.Perm (Fin (m + 1))) (r : Fin m) :
    klosterCliquePermIso m τ (0, r) = (0, r) := by rfl
@[simp, grind =]
theorem klosterCliquePermIso_succ (m : ℕ) (τ : Equiv.Perm (Fin (m + 1))) (c : Fin (m + 1))
    (r : Fin m) : klosterCliquePermIso m τ (c.succ, r) = ((τ c).succ, r) := by rfl

/-- Any two vertices of `klosterGraph m` (`1 ≤ m`) having equal degree are related by an
automorphism of `klosterGraph m`. -/
theorem exists_aut_klosterGraph_of_degree_eq {m : ℕ} (hm : 1 ≤ m)
    {u v : Fin (m + 2) × Fin m} (hdeg : (klosterGraph m).degree u = (klosterGraph m).degree v) :
    ∃ e : klosterGraph m ≃g klosterGraph m, e u = v := by
  rcases u with ⟨a, r₁⟩; rcases v with ⟨b, r₂⟩
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => exact ⟨klosterRowPermIso m (Equiv.swap r₁ r₂), by simp⟩
    | succ c₂ => rw [degree_klosterGraph_hub, degree_klosterGraph_clique hm] at hdeg; omega
  | succ c₁ =>
    cases b using Fin.cases with
    | zero => rw [degree_klosterGraph_clique hm, degree_klosterGraph_hub] at hdeg; omega
    | succ c₂ => exact ⟨(klosterCliquePermIso m (Equiv.swap c₁ c₂)).trans
        (klosterRowPermIso m (Equiv.swap r₁ r₂)), by simp⟩

/-- Hub vertex subgraph centrality `f₁(β)` on `klosterGraphFour` at inverse temperature `β`. -/
noncomputable def klosterHubCentrality (β : ℝ) : ℝ := klosterGraphFour.subgraphCentrality β (0, 0)
theorem klosterHubCentrality_def (β : ℝ) :
    klosterHubCentrality β = klosterGraphFour.subgraphCentrality β (0, 0) := by rfl
/-- Clique vertex subgraph centrality `f₂(β)` on `klosterGraphFour` at inverse temperature `β`. -/
noncomputable def klosterCliqueCentrality (β : ℝ) : ℝ :=
  klosterGraphFour.subgraphCentrality β (1, 0)
theorem klosterCliqueCentrality_def (β : ℝ) :
    klosterCliqueCentrality β = klosterGraphFour.subgraphCentrality β (1, 0) := by rfl

@[simp, grind =]
theorem subgraphCentrality_klosterGraphFour_hub (β : ℝ) (r : Fin 4) :
    klosterGraphFour.subgraphCentrality β (0, r) = klosterHubCentrality β := by
  simpa [klosterHubCentrality_def] using
    (klosterRowPermIso 4 (Equiv.swap 0 r)).subgraphCentrality_eq β (0, 0)
@[simp, grind =]
theorem subgraphCentrality_klosterGraphFour_clique (β : ℝ) (c : Fin 5) (r : Fin 4) :
    klosterGraphFour.subgraphCentrality β (c.succ, r) = klosterCliqueCentrality β := by
  let e : klosterGraphFour ≃g klosterGraphFour :=
    (klosterCliquePermIso 4 (Equiv.swap 0 c)).trans (klosterRowPermIso 4 (Equiv.swap 0 r))
  have he : e (1, 0) = (c.succ, r) := by
    change klosterRowPermIso 4 (Equiv.swap 0 r)
      (klosterCliquePermIso 4 (Equiv.swap 0 c) ((0 : Fin 5).succ, 0)) = (c.succ, r)
    rw [klosterCliquePermIso_succ, klosterRowPermIso_apply]; simp
  rw [← he, e.subgraphCentrality_eq, klosterCliqueCentrality_def]

/-- `klosterGraphFour` achieves maximum walk entropy `Real.log 24` at `β` if and only if
`klosterHubCentrality β = klosterCliqueCentrality β`. -/
theorem walkEntropy_klosterGraphFour_eq_log_twentyFour_iff (β : ℝ) :
    klosterGraphFour.walkEntropy β = Real.log 24 ↔
      klosterHubCentrality β = klosterCliqueCentrality β := by
  have hcard : (Real.log (Fintype.card (Fin 6 × Fin 4)) : ℝ) = Real.log 24 := by
    rw [card_klosterGraphFour_verts]; norm_num
  rw [← hcard, klosterGraphFour.walkEntropy_eq_log_card_iff β]
  refine ⟨fun h ↦ ?_, fun h ⟨a, r₁⟩ ⟨b, r₂⟩ ↦ ?_⟩
  · simpa only [klosterHubCentrality_def, klosterCliqueCentrality_def] using h (0, 0) (1, 0)
  · cases a using Fin.cases <;> cases b using Fin.cases <;>
      simp only [subgraphCentrality_klosterGraphFour_hub,
        subgraphCentrality_klosterGraphFour_clique, h]

end GraphFamily

/-! ### 2. Explicit Orthonormal Eigenbasis and Closed-Form Centralities of `H_4` -/

section SpectralDecomposition

private noncomputable def walshVec (j r : Fin 4) : ℝ :=
  match j.val, r.val with
  | 0, _ | 1, 0 | 1, 1 | 2, 0 | 2, 2 | 3, 0 | 3, 3 => 1 / 2
  | _, _ => -1 / 2
private def walshEig (j : Fin 4) : ℝ := if j.val = 0 then 3 else -1
private lemma walshVec_dotProduct (j₁ j₂ : Fin 4) :
    ∑ r : Fin 4, walshVec j₁ r * walshVec j₂ r = if j₁ = j₂ then 1 else 0 := by
  fin_cases j₁ <;> fin_cases j₂ <;> norm_num [Fin.sum_univ_four, walshVec]
private lemma adjMatrix_top_mulVec_walshVec (j : Fin 4) :
    (⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ *ᵥ walshVec j = walshEig j • walshVec j := by
  fin_cases j <;> ext r <;> fin_cases r <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four, adjMatrix_apply, walshVec, walshEig]

private noncomputable def blockDisc (μ : ℝ) : ℝ := Real.sqrt (μ ^ 2 + 20)
private noncomputable def blockHubPlus (μ : ℝ) : ℝ := Real.sqrt ((1 - μ / blockDisc μ) / 2)
private noncomputable def blockCliquePlus (μ : ℝ) : ℝ := Real.sqrt ((1 + μ / blockDisc μ) / 2)
private noncomputable def blockVec (μ : ℝ) (i a : Fin 6) : ℝ :=
  match i.val, a.val with
  | 0, 0 => blockHubPlus μ | 0, _ => blockCliquePlus μ / Real.sqrt 5
  | 1, 0 => -blockCliquePlus μ | 1, _ => blockHubPlus μ / Real.sqrt 5
  | 2, 1 => 1 / Real.sqrt 2 | 2, 2 => -1 / Real.sqrt 2
  | 3, 1 | 3, 2 => 1 / Real.sqrt 6 | 3, 3 => -2 / Real.sqrt 6
  | 4, 1 | 4, 2 | 4, 3 => 1 / Real.sqrt 12 | 4, 4 => -3 / Real.sqrt 12
  | 5, 1 | 5, 2 | 5, 3 | 5, 4 => 1 / Real.sqrt 20 | 5, 5 => -4 / Real.sqrt 20
  | _, _ => 0
private noncomputable def blockEig (μ : ℝ) (i : Fin 6) : ℝ :=
  match i.val with | 0 => (μ + blockDisc μ) / 2 | 1 => (μ - blockDisc μ) / 2 | _ => μ

private lemma sq_blockHubPlus_and_cliquePlus (μ : ℝ) :
    0 < blockDisc μ ∧ blockDisc μ ^ 2 = μ ^ 2 + 20 ∧ 0 < blockHubPlus μ ∧ 0 < blockCliquePlus μ ∧
      blockHubPlus μ ^ 2 = (1 - μ / blockDisc μ) / 2 ∧
      blockCliquePlus μ ^ 2 = (1 + μ / blockDisc μ) / 2 := by
  have hD : 0 < blockDisc μ := Real.sqrt_pos.mpr (by positivity)
  have habs : |μ| < blockDisc μ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg μ) (by linarith)
  have hsub : 0 < (1 - μ / blockDisc μ) / 2 := by linarith [(div_lt_one hD).mpr (abs_lt.mp habs).2]
  have hneg : (-1 : ℝ) * blockDisc μ < μ := by linarith [(abs_lt.mp habs).1]
  have hadd : 0 < (1 + μ / blockDisc μ) / 2 := by linarith [(lt_div_iff₀ hD).mpr hneg]
  exact ⟨hD, Real.sq_sqrt (by positivity), Real.sqrt_pos.mpr hsub, Real.sqrt_pos.mpr hadd,
    Real.sq_sqrt hsub.le, Real.sq_sqrt hadd.le⟩

private lemma block_plus_eig (μ : ℝ) :
    Real.sqrt 5 * blockCliquePlus μ = (μ + blockDisc μ) / 2 * blockHubPlus μ ∧
      Real.sqrt 5 * blockHubPlus μ + μ * blockCliquePlus μ =
        (μ + blockDisc μ) / 2 * blockCliquePlus μ := by
  obtain ⟨hD, hDsq, ha, hz, hsq_a, hsq_z⟩ := sq_blockHubPlus_and_cliquePlus μ
  have hprod : blockHubPlus μ * blockCliquePlus μ = Real.sqrt 5 / blockDisc μ := by
    rw [blockHubPlus, blockCliquePlus, ← Real.sqrt_mul (hsq_a ▸ sq_nonneg (blockHubPlus μ))]
    have hrad : (1 - μ / blockDisc μ) / 2 * ((1 + μ / blockDisc μ) / 2) = 5 / blockDisc μ ^ 2 := by
      field_simp [hD.ne']; nlinarith
    rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_sq hD.le]
  refine ⟨mul_left_cancel₀ ha.ne' ?_, ?_⟩
  · calc
      blockHubPlus μ * (Real.sqrt 5 * blockCliquePlus μ) = 5 / blockDisc μ := by
        rw [← mul_assoc, mul_comm _ (Real.sqrt 5), mul_assoc, hprod, mul_div_assoc',
          Real.mul_self_sqrt (by positivity)]
      _ = (μ + blockDisc μ) / 2 * blockHubPlus μ ^ 2 := by
        rw [hsq_a]; field_simp [hD.ne']; nlinarith
      _ = blockHubPlus μ * ((μ + blockDisc μ) / 2 * blockHubPlus μ) := by ring
  · suffices h : Real.sqrt 5 * blockHubPlus μ = (blockDisc μ - μ) / 2 * blockCliquePlus μ by
      linarith
    refine mul_right_cancel₀ hz.ne' ?_
    calc
      Real.sqrt 5 * blockHubPlus μ * blockCliquePlus μ = 5 / blockDisc μ := by
        rw [mul_assoc, hprod, mul_div_assoc', Real.mul_self_sqrt (by positivity)]
      _ = (blockDisc μ - μ) / 2 * blockCliquePlus μ ^ 2 := by
        rw [hsq_z]; field_simp [hD.ne']; nlinarith
      _ = (blockDisc μ - μ) / 2 * blockCliquePlus μ * blockCliquePlus μ := by ring

private lemma sum_fin_six (f : Fin 6 → ℝ) :
    ∑ a : Fin 6, f a = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ +
      f ⟨3, by decide⟩ + f ⟨4, by decide⟩ + f ⟨5, by decide⟩ := Fin.sum_univ_six f
private lemma sum_fin_five_succ (f : Fin 6 → ℝ) :
    ∑ c : Fin 5, f c.succ = f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
      f ⟨4, by decide⟩ + f ⟨5, by decide⟩ := Fin.sum_univ_five fun c ↦ f c.succ
private lemma div_sqrt_five_eq (x : ℝ) : x / Real.sqrt 5 = x * Real.sqrt 5 / 5 := by
  rw [div_eq_div_iff (Real.sqrt_pos.mpr (by positivity)).ne' (by norm_num), mul_assoc,
    Real.mul_self_sqrt (by norm_num)]
private lemma sq_small_sqrts :
    Real.sqrt 5 ^ 2 = 5 ∧ Real.sqrt 2 ^ 2 = 2 ∧ Real.sqrt 6 ^ 2 = 6 ∧
      Real.sqrt 12 ^ 2 = 12 ∧ Real.sqrt 20 ^ 2 = 20 :=
  ⟨Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)⟩

private lemma blockVec_dotProduct (μ : ℝ) (i₁ i₂ : Fin 6) :
    ∑ a : Fin 6, blockVec μ i₁ a * blockVec μ i₂ a = if i₁ = i₂ then 1 else 0 := by
  obtain ⟨_, _, _, _, hsq_a, hsq_z⟩ := sq_blockHubPlus_and_cliquePlus μ
  obtain ⟨hs5, hs2, hs6, hs12, hs20⟩ := sq_small_sqrts
  have hsum_sq : blockHubPlus μ ^ 2 + blockCliquePlus μ ^ 2 = 1 := by linarith
  rw [sum_fin_six]
  fin_cases i₁ <;> fin_cases i₂ <;> dsimp only [blockVec] <;>
    simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte] <;>
    first | ring1 |
      (ring_nf; simp only [inv_pow, hs5, hs2, hs6, hs12, hs20]; simp only [← one_div]; linarith)

private lemma blockVec_eig_zero (μ : ℝ) (i : Fin 6) :
    ∑ c : Fin 5, blockVec μ i c.succ = blockEig μ i * blockVec μ i 0 := by
  obtain ⟨he0, he1⟩ := block_plus_eig μ
  change ∑ c : Fin 5, blockVec μ i c.succ = blockEig μ i * blockVec μ i ⟨0, by decide⟩
  rw [sum_fin_five_succ]
  fin_cases i <;> dsimp only [blockVec, blockEig] <;> simp only [div_sqrt_five_eq] <;>
    first | ring1 | linear_combination he0 | linear_combination he1

private lemma blockVec_eig_succ (μ : ℝ) (i : Fin 6) (c : Fin 5) :
    blockVec μ i 0 + μ * blockVec μ i c.succ = blockEig μ i * blockVec μ i c.succ := by
  obtain ⟨hs5, _, _, _, _⟩ := sq_small_sqrts; obtain ⟨he0, he1⟩ := block_plus_eig μ
  change blockVec μ i ⟨0, by decide⟩ + μ * blockVec μ i c.succ = blockEig μ i * blockVec μ i c.succ
  fin_cases i <;> fin_cases c <;> dsimp only [Fin.succ, blockVec, blockEig] <;>
    simp only [div_sqrt_five_eq] <;>
    first
    | ring1
    | linear_combination (Real.sqrt 5 / 5) * he1 - (blockHubPlus μ / 5) * hs5
    | linear_combination -(Real.sqrt 5 / 5) * he0 + (blockCliquePlus μ / 5) * hs5

private noncomputable def klosterBasisVec (k : Fin 6 × Fin 4) :
    EuclideanSpace ℝ (Fin 6 × Fin 4) :=
  WithLp.toLp 2 (fun p : Fin 6 × Fin 4 ↦ blockVec (walshEig k.2) k.1 p.1 * walshVec k.2 p.2)
/-- Eigenvalue assignment `Fin 6 × Fin 4 → ℝ` paired with
`Papers.arxiv_1708_09700.klosterOrthonormalBasis` for `klosterGraphFour.adjMatrix ℝ`. -/
noncomputable def klosterEigenvalue (k : Fin 6 × Fin 4) : ℝ := blockEig (walshEig k.2) k.1

private lemma orthonormal_klosterBasisVec : Orthonormal ℝ klosterBasisVec := by
  rw [orthonormal_iff_ite]; intro k₁ k₂; rw [PiLp.inner_apply]
  have hfact : (∑ p : Fin 6 × Fin 4,
      ⟪(klosterBasisVec k₁).ofLp p, (klosterBasisVec k₂).ofLp p⟫) =
      (∑ a : Fin 6, blockVec (walshEig k₁.2) k₁.1 a * blockVec (walshEig k₂.2) k₂.1 a) *
        (∑ r : Fin 4, walshVec k₁.2 r * walshVec k₂.2 r) := by
    simp only [klosterBasisVec, RCLike.inner_apply, conj_trivial]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfact, walshVec_dotProduct]
  by_cases hj : k₁.2 = k₂.2
  · rcases k₁ with ⟨i₁, j₁⟩; rcases k₂ with ⟨i₂, j₂⟩
    simp only at hj; subst hj; simp [blockVec_dotProduct]
  · simp [hj, show k₁ ≠ k₂ from fun h ↦ hj (congrArg Prod.snd h)]

/-- Explicit 24-vector orthonormal eigenbasis of `EuclideanSpace ℝ (Fin 6 × Fin 4)` for the
adjacency matrix of `klosterGraphFour` (`H_4`). -/
noncomputable def klosterOrthonormalBasis :
    OrthonormalBasis (Fin 6 × Fin 4) ℝ (EuclideanSpace ℝ (Fin 6 × Fin 4)) :=
  (basisOfOrthonormalOfCardEqFinrank orthonormal_klosterBasisVec
    (by rw [finrank_euclideanSpace])).toOrthonormalBasis
      (by simpa using orthonormal_klosterBasisVec)
private lemma klosterOrthonormalBasis_apply (k p : Fin 6 × Fin 4) :
    (klosterOrthonormalBasis k).ofLp p =
      blockVec (walshEig k.2) k.1 p.1 * walshVec k.2 p.2 := by
  rw [klosterOrthonormalBasis, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfOrthonormalOfCardEqFinrank]; rfl

/-- Each vector `klosterOrthonormalBasis k` is an eigenvector of `klosterGraphFour.adjMatrix ℝ`
with eigenvalue `klosterEigenvalue k`. -/
theorem adjMatrix_klosterGraphFour_mulVec_klosterOrthonormalBasis (k : Fin 6 × Fin 4) :
    klosterGraphFour.adjMatrix ℝ *ᵥ (klosterOrthonormalBasis k).ofLp =
      klosterEigenvalue k • (klosterOrthonormalBasis k).ofLp := by
  ext ⟨a, r⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ (n := 5),
    klosterOrthonormalBasis_apply, Pi.smul_apply, smul_eq_mul, klosterEigenvalue]
  cases a using Fin.cases with
  | zero =>
    simp only [adjMatrix_klosterGraph_zero_zero, zero_mul, Finset.sum_const_zero, zero_add,
      adjMatrix_klosterGraph_zero_succ, Matrix.one_apply, ite_mul, one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, blockVec_eig_zero, mul_assoc]
  | succ c =>
    simp only [adjMatrix_klosterGraph_succ_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_eq_single c
      (fun c' _ hc' ↦ by simp [adjMatrix_apply, Fin.succ_ne_zero, Fin.succ_inj.ne.mpr hc'.symm])
      (fun h ↦ absurd (Finset.mem_univ c) h)]
    simp only [adjMatrix_klosterGraph_succ_succ_same]
    have hK4 := congrFun (adjMatrix_top_mulVec_walshVec k.2) r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hK4
    have hclq : (∑ s : Fin 4, (⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ r s *
        (blockVec (walshEig k.2) k.1 c.succ * walshVec k.2 s)) =
        blockVec (walshEig k.2) k.1 c.succ * (walshEig k.2 * walshVec k.2 r) := by
      rw [← hK4, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hclq]; linear_combination walshVec k.2 r * blockVec_eig_succ (walshEig k.2) k.1 c

private lemma blockDisc_three : blockDisc 3 = Real.sqrt 29 := by rw [blockDisc]; norm_num
private lemma blockDisc_neg_one : blockDisc (-1) = Real.sqrt 21 := by rw [blockDisc]; norm_num
private lemma sqrt_twentyNine_bounds :
    (538515 : ℝ) / 100000 < Real.sqrt 29 ∧ Real.sqrt 29 < 538517 / 100000 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩
private lemma sqrt_twentyOne_bounds :
    (458257 : ℝ) / 100000 < Real.sqrt 21 ∧ Real.sqrt 21 < 458258 / 100000 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- The distinct adjacency eigenvalues of `klosterGraphFour` (`H_4`) are precisely
`(3 + √29) / 2`, `3`, `(-1 + √21) / 2`, `-1`, `(3 - √29) / 2`, and `(-1 - √21) / 2`. -/
theorem spectrumMultiset_toFinset_klosterGraphFour :
    klosterGraphFour.spectrumMultiset.toFinset =
      {(3 + Real.sqrt 29) / 2, 3, (-1 + Real.sqrt 21) / 2, -1,
        (3 - Real.sqrt 29) / 2, (-1 - Real.sqrt 21) / 2} := by
  have himg : klosterGraphFour.spectrumMultiset.toFinset =
      Finset.univ.image klosterEigenvalue := by
    ext θ; simp only [Multiset.mem_toFinset,
      klosterGraphFour.mem_spectrumMultiset_iff_exists_eigenvector, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨?_, fun ⟨k, hk⟩ ↦ ⟨(klosterOrthonormalBasis k).ofLp, fun h0 ↦ ?_,
      hk ▸ (klosterGraphFour.mem_eigenspace_iff _ _).mpr
        (adjMatrix_klosterGraphFour_mulVec_klosterOrthonormalBasis k)⟩⟩
    · rintro ⟨v, hv_ne, hv_mem⟩
      have hv_eig := (klosterGraphFour.mem_eigenspace_iff θ v).mp hv_mem
      by_contra hnot; push Not at hnot
      have horth : ∀ k : Fin 6 × Fin 4, ⟪klosterOrthonormalBasis k, WithLp.toLp 2 v⟫ = 0 := by
        intro k
        have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr
          klosterGraphFour.isHermitian_adjMatrix_real) (klosterOrthonormalBasis k) (WithLp.toLp 2 v)
        simp only [Matrix.toLpLin_apply, adjMatrix_klosterGraphFour_mulVec_klosterOrthonormalBasis,
          hv_eig, WithLp.toLp_smul, real_inner_smul_left, real_inner_smul_right] at hsym
        exact (mul_eq_zero.mp (by linarith :
          (klosterEigenvalue k - θ) * ⟪klosterOrthonormalBasis k, WithLp.toLp 2 v⟫ =
            0)).resolve_left (sub_ne_zero.mpr (hnot k))
      have hv0 : WithLp.toLp 2 v = 0 := by
        rw [← klosterOrthonormalBasis.sum_repr' (WithLp.toLp 2 v)]; simp [horth]
      exact hv_ne (congrArg WithLp.ofLp hv0)
    · have hnorm := klosterOrthonormalBasis.orthonormal.1 k
      simp [WithLp.ofLp_injective 2 h0] at hnorm
  rw [himg]; ext θ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨i, j, h⟩ ↦ by subst h; fin_cases j <;> fin_cases i <;>
    norm_num [klosterEigenvalue, walshEig, blockEig, blockDisc_three, blockDisc_neg_one], ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
    [exact ⟨0, 0, by norm_num [klosterEigenvalue, walshEig, blockEig, blockDisc_three]⟩;
     exact ⟨2, 0, by norm_num [klosterEigenvalue, walshEig, blockEig]⟩;
     exact ⟨0, 1, by norm_num [klosterEigenvalue, walshEig, blockEig, blockDisc_neg_one]⟩;
     exact ⟨2, 1, by norm_num [klosterEigenvalue, walshEig, blockEig]⟩;
     exact ⟨1, 0, by norm_num [klosterEigenvalue, walshEig, blockEig, blockDisc_three]⟩;
     exact ⟨1, 1, by norm_num [klosterEigenvalue, walshEig, blockEig, blockDisc_neg_one]⟩]

/-- The adjacency matrix of `klosterGraphFour` (`H_4`) has exactly `6` distinct eigenvalues. -/
theorem card_spectrumMultiset_toFinset_klosterGraphFour :
    klosterGraphFour.spectrumMultiset.toFinset.card = 6 := by
  obtain ⟨hs29_lo, hs29_hi⟩ := sqrt_twentyNine_bounds
  obtain ⟨hs21_lo, hs21_hi⟩ := sqrt_twentyOne_bounds
  rw [spectrumMultiset_toFinset_klosterGraphFour,
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h | h | h) <;> linarith),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h | h) <;> linarith),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h) <;> linarith),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h) <;> linarith),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; intro h; linarith),
    Finset.card_singleton]

/-- Closed-form spectral formula for `klosterHubCentrality β` (`f₁(β)` on `H_4`). -/
theorem klosterHubCentrality_eq (β : ℝ) :
    klosterHubCentrality β =
      (1 / 8) * (1 - 3 / Real.sqrt 29) * Real.exp (β * ((3 + Real.sqrt 29) / 2)) +
        (1 / 8) * (1 + 3 / Real.sqrt 29) * Real.exp (β * ((3 - Real.sqrt 29) / 2)) +
        (3 / 8) * (1 + 1 / Real.sqrt 21) * Real.exp (β * ((-1 + Real.sqrt 21) / 2)) +
        (3 / 8) * (1 - 1 / Real.sqrt 21) * Real.exp (β * ((-1 - Real.sqrt 21) / 2)) := by
  rw [klosterHubCentrality_def,
    klosterGraphFour.subgraphCentrality_eq_sum_orthonormalBasis klosterOrthonormalBasis
      adjMatrix_klosterGraphFour_mulVec_klosterOrthonormalBasis β (0, 0), Fintype.sum_prod_type]
  obtain ⟨_, _, _, _, ha3, hz3⟩ := sq_blockHubPlus_and_cliquePlus 3
  obtain ⟨_, _, _, _, ha1, hz1⟩ := sq_blockHubPlus_and_cliquePlus (-1)
  rw [blockDisc_three] at ha3 hz3; rw [blockDisc_neg_one] at ha1 hz1
  norm_num [Fin.sum_univ_six, Fin.sum_univ_four, klosterOrthonormalBasis_apply, walshVec,
    walshEig, klosterEigenvalue, blockEig, blockVec, mul_pow, ha3, hz3, ha1, hz1,
    blockDisc_three, blockDisc_neg_one]; ring

/-- Closed-form spectral formula for `klosterCliqueCentrality β` (`f₂(β)` on `H_4`). -/
theorem klosterCliqueCentrality_eq (β : ℝ) :
    klosterCliqueCentrality β =
      (1 / 5) * Real.exp (3 * β) + (3 / 5) * Real.exp (-β) +
        (1 / 40) * (1 + 3 / Real.sqrt 29) * Real.exp (β * ((3 + Real.sqrt 29) / 2)) +
        (1 / 40) * (1 - 3 / Real.sqrt 29) * Real.exp (β * ((3 - Real.sqrt 29) / 2)) +
        (3 / 40) * (1 - 1 / Real.sqrt 21) * Real.exp (β * ((-1 + Real.sqrt 21) / 2)) +
        (3 / 40) * (1 + 1 / Real.sqrt 21) * Real.exp (β * ((-1 - Real.sqrt 21) / 2)) := by
  rw [klosterCliqueCentrality_def,
    klosterGraphFour.subgraphCentrality_eq_sum_orthonormalBasis klosterOrthonormalBasis
      adjMatrix_klosterGraphFour_mulVec_klosterOrthonormalBasis β (1, 0), Fintype.sum_prod_type]
  obtain ⟨hs5, hs2, hs6, hs12, hs20⟩ := sq_small_sqrts
  obtain ⟨_, _, _, _, ha3, hz3⟩ := sq_blockHubPlus_and_cliquePlus 3
  obtain ⟨_, _, _, _, ha1, hz1⟩ := sq_blockHubPlus_and_cliquePlus (-1)
  rw [blockDisc_three] at ha3 hz3; rw [blockDisc_neg_one] at ha1 hz1
  norm_num [Fin.sum_univ_six, Fin.sum_univ_four, klosterOrthonormalBasis_apply, walshVec,
    walshEig, klosterEigenvalue, blockEig, blockVec, mul_pow, div_pow, hs5, hs2, hs6, hs12, hs20,
    ha3, hz3, ha1, hz1, blockDisc_three, blockDisc_neg_one]
  rw [show β * 3 = 3 * β by ring, show -β = β * -1 by ring]; ring

end SpectralDecomposition

/-! ### 3. Derivatives at `0`, Bounds at `1`, Maximum-Entropy Roots, and Conjecture Refutations -/

section CounterexampleProof

@[simp, grind =]
theorem klosterHubCentrality_zero : klosterHubCentrality 0 = 1 :=
  klosterGraphFour.subgraphCentrality_zero (0, 0)
@[simp, grind =]
theorem klosterCliqueCentrality_zero : klosterCliqueCentrality 0 = 1 :=
  klosterGraphFour.subgraphCentrality_zero (1, 0)
@[simp]
theorem deriv_klosterHubCentrality_zero : deriv klosterHubCentrality 0 = 0 :=
  klosterGraphFour.deriv_subgraphCentrality_zero (0, 0)
@[simp]
theorem deriv_klosterCliqueCentrality_zero : deriv klosterCliqueCentrality 0 = 0 :=
  klosterGraphFour.deriv_subgraphCentrality_zero (1, 0)

/-- The second derivative of `klosterHubCentrality` at `0` equals `5`. -/
theorem iteratedDeriv_two_klosterHubCentrality_zero :
    iteratedDeriv 2 klosterHubCentrality 0 = 5 := by
  rw [funext klosterHubCentrality_def, klosterGraphFour.iteratedDeriv_two_subgraphCentrality_zero,
    degree_klosterGraphFour_hub]; norm_num
/-- The second derivative of `klosterCliqueCentrality` at `0` equals `4`. -/
theorem iteratedDeriv_two_klosterCliqueCentrality_zero :
    iteratedDeriv 2 klosterCliqueCentrality 0 = 4 := by
  rw [funext klosterCliqueCentrality_def,
    klosterGraphFour.iteratedDeriv_two_subgraphCentrality_zero]
  exact mod_cast degree_klosterGraphFour_clique 0 0

private lemma contDiff_klosterHubCentrality : ContDiff ℝ ⊤ klosterHubCentrality := by
  rw [funext klosterHubCentrality_eq]; fun_prop
private lemma contDiff_klosterCliqueCentrality : ContDiff ℝ ⊤ klosterCliqueCentrality := by
  rw [funext klosterCliqueCentrality_eq]; fun_prop

/-- Near `β = 0`, hub vertices have strictly larger subgraph centrality than clique vertices. -/
theorem exists_pos_klosterCliqueCentrality_lt_hub :
    ∃ ε : ℝ, 0 < ε ∧ ∀ β ∈ Set.Ioo 0 ε, klosterCliqueCentrality β < klosterHubCentrality β := by
  let g : ℝ → ℝ := klosterHubCentrality - klosterCliqueCentrality
  have hg_smooth : ContDiff ℝ ⊤ g :=
    contDiff_klosterHubCentrality.sub contDiff_klosterCliqueCentrality
  have hg2_cont : Continuous (iteratedDeriv 2 g) := hg_smooth.continuous_iteratedDeriv 2 le_top
  have hg2_zero : iteratedDeriv 2 g 0 = 1 := by
    have hsub := iteratedDeriv_sub (n := 2) (x := (0 : ℝ))
      (contDiff_klosterHubCentrality.contDiffAt.of_le le_top)
      (contDiff_klosterCliqueCentrality.contDiffAt.of_le le_top)
    change iteratedDeriv 2 (klosterHubCentrality - klosterCliqueCentrality) 0 = 1
    rw [hsub, iteratedDeriv_two_klosterHubCentrality_zero,
      iteratedDeriv_two_klosterCliqueCentrality_zero]; norm_num
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)) hg2_cont) 0 (by simp [hg2_zero])
  refine ⟨ε, hε_pos, fun β hβ ↦ ?_⟩
  have hd2_pos : ∀ x ∈ Set.Ioo 0 β, 0 < deriv (deriv g) x := fun x hx ↦ by
    have hx_ball : x ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact lt_trans hx.2 hβ.2
    exact (by rw [iteratedDeriv_succ, iteratedDeriv_one] : iteratedDeriv 2 g x = _) ▸ hball hx_ball
  have hdg_cont : Continuous (deriv g) := by
    rw [← iteratedDeriv_one]; exact hg_smooth.continuous_iteratedDeriv 1 le_top
  have hdg_mono := strictMonoOn_of_deriv_pos (convex_Icc 0 β) hdg_cont.continuousOn
    (by rw [interior_Icc]; exact hd2_pos)
  have hdg_zero : deriv g 0 = 0 := by
    have hd1 :=
      (contDiff_klosterHubCentrality.differentiable (by simp)).differentiableAt.hasDerivAt (x := 0)
    have hd2 :=
      (contDiff_klosterCliqueCentrality.differentiable (by simp)).differentiableAt.hasDerivAt
        (x := 0)
    simpa using (hd1.sub hd2).deriv
  have hdg_pos : ∀ x ∈ Set.Ioo 0 β, 0 < deriv g x := fun x hx ↦
    hdg_zero ▸ hdg_mono (Set.left_mem_Icc.mpr hβ.1.le) (Set.Ioo_subset_Icc_self hx) hx.1
  have hg_mono := strictMonoOn_of_deriv_pos (convex_Icc 0 β) hg_smooth.continuous.continuousOn
    (by rw [interior_Icc]; exact hdg_pos)
  have hg_pos : 0 < g β := (by simp [g] : g 0 = 0) ▸
    hg_mono (Set.left_mem_Icc.mpr hβ.1.le) (Set.right_mem_Icc.mpr hβ.1.le) hβ.1
  change 0 < klosterHubCentrality β - klosterCliqueCentrality β at hg_pos; linarith

private lemma abs_exp_sub_cubic_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)| ≤ x ^ 4 * (5 / 96) := by
  have h := Real.exp_bound hx (n := 4) (by decide)
  have hsum : (∑ m ∈ Finset.range 4, x ^ m / (m.factorial : ℝ)) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by norm_num [Finset.sum_range_succ]
  have habs4 : |x| ^ 4 = x ^ 4 := by
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
      _ = x ^ 4 := by ring
  rw [hsum, habs4] at h; exact le_trans h (by norm_num [Nat.factorial])
private lemma exp_residual_gt (r δ lo : ℝ) (hrδ : r < δ) (hr : |r| ≤ 1 := by norm_num)
    (hlo : lo < 1 + r + r ^ 2 / 2 + r ^ 3 / 6 - r ^ 4 * (5 / 96) := by norm_num) :
    lo < Real.exp δ :=
  (lt_of_lt_of_le hlo (by linarith [(abs_sub_le_iff.mp (abs_exp_sub_cubic_le hr)).2])).trans
    (Real.exp_lt_exp.mpr hrδ)
private lemma exp_residual_lt (r δ hi : ℝ) (hδr : δ < r) (hr : |r| ≤ 1 := by norm_num)
    (hhi : 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 * (5 / 96) < hi := by norm_num) :
    Real.exp δ < hi :=
  (Real.exp_lt_exp.mpr hδr).trans
    (lt_of_le_of_lt (by linarith [(abs_sub_le_iff.mp (abs_exp_sub_cubic_le hr)).1]) hhi)
private lemma sqrt_ratio_bounds :
    ((55708 : ℝ) / 100000 < 3 / Real.sqrt 29 ∧ 3 / Real.sqrt 29 < 55709 / 100000) ∧
      ((218217 : ℝ) / 1000000 < 1 / Real.sqrt 21 ∧ 1 / Real.sqrt 21 < 218219 / 1000000) := by
  obtain ⟨hs29_lo, hs29_hi⟩ := sqrt_twentyNine_bounds
  obtain ⟨hs21_lo, hs21_hi⟩ := sqrt_twentyOne_bounds
  have hs29_pos : (0 : ℝ) < Real.sqrt 29 := by linarith
  have hs21_pos : (0 : ℝ) < Real.sqrt 21 := by linarith
  exact ⟨⟨(lt_div_iff₀ hs29_pos).mpr ((mul_lt_mul_of_pos_left hs29_hi (by norm_num)).trans_le
      (by norm_num)), (div_lt_iff₀ hs29_pos).mpr (lt_of_le_of_lt (by norm_num)
      (mul_lt_mul_of_pos_left hs29_lo (by norm_num)))⟩,
    ⟨(lt_div_iff₀ hs21_pos).mpr ((mul_lt_mul_of_pos_left hs21_hi (by norm_num)).trans_le
      (by norm_num)), (div_lt_iff₀ hs21_pos).mpr (lt_of_le_of_lt (by norm_num)
      (mul_lt_mul_of_pos_left hs21_lo (by norm_num)))⟩⟩
private lemma exp_pow_mul_bounds (k : ℕ) (u δ e_lo e_hi r_lo r_hi lo hi : ℝ)
    (he_lo : e_lo < Real.exp u) (he_hi : Real.exp u < e_hi)
    (hr_lo : r_lo < Real.exp δ) (hr_hi : Real.exp δ < r_hi)
    (hk : k ≠ 0 := by decide) (he0 : 0 ≤ e_lo := by norm_num) (hr0 : 0 ≤ r_lo := by norm_num)
    (hlo : lo ≤ e_lo ^ k * r_lo := by norm_num) (hhi : e_hi ^ k * r_hi ≤ hi := by norm_num) :
    lo < Real.exp ((k : ℕ) * u + δ) ∧ Real.exp ((k : ℕ) * u + δ) < hi := by
  rw [Real.exp_add, Real.exp_nat_mul]
  exact ⟨lt_of_le_of_lt hlo (mul_lt_mul'' (pow_lt_pow_left₀ he_lo he0 hk) hr_lo
      (pow_nonneg he0 k) hr0),
    (mul_lt_mul'' (pow_lt_pow_left₀ he_hi (Real.exp_pos u).le hk) hr_hi
      (by positivity) (Real.exp_pos δ).le).trans_le hhi⟩
private lemma exp_pm_one_bounds :
    ((2718281 : ℝ) / 1000000 < Real.exp 1 ∧ Real.exp 1 < 2718282 / 1000000) ∧
      ((367879 : ℝ) / 1000000 < Real.exp (-1) ∧ Real.exp (-1) < 367880 / 1000000) :=
  ⟨⟨lt_trans (by norm_num) Real.exp_one_gt_d9, lt_trans Real.exp_one_lt_d9 (by norm_num)⟩,
    ⟨lt_trans (by norm_num) Real.exp_neg_one_gt_d9, lt_trans Real.exp_neg_one_lt_d9 (by norm_num)⟩⟩

private lemma exp_kloster_eig_bounds :
    ((66185 : ℝ) / 1000 < Real.exp ((3 + Real.sqrt 29) / 2) ∧
      Real.exp ((3 + Real.sqrt 29) / 2) < 66195 / 1000) ∧
    ((3033 : ℝ) / 10000 < Real.exp ((3 - Real.sqrt 29) / 2) ∧
      Real.exp ((3 - Real.sqrt 29) / 2) < 3035 / 10000) ∧
    ((59958 : ℝ) / 10000 < Real.exp ((-1 + Real.sqrt 21) / 2) ∧
      Real.exp ((-1 + Real.sqrt 21) / 2) < 59975 / 10000) ∧
    ((6133 : ℝ) / 100000 < Real.exp ((-1 - Real.sqrt 21) / 2) ∧
      Real.exp ((-1 - Real.sqrt 21) / 2) < 6135 / 100000) := by
  obtain ⟨hs29_lo, hs29_hi⟩ := sqrt_twentyNine_bounds
  obtain ⟨hs21_lo, hs21_hi⟩ := sqrt_twentyOne_bounds
  obtain ⟨⟨he1_lo, he1_hi⟩, ⟨hem1_lo, hem1_hi⟩⟩ := exp_pm_one_bounds
  have hb1 := exp_pow_mul_bounds 4 1 ((Real.sqrt 29 - 5) / 2) (2718281 / 1000000)
    (2718282 / 1000000) (121223 / 100000) (121240 / 100000) (66185 / 1000) (66195 / 1000) he1_lo
    he1_hi (exp_residual_gt ((538515 / 100000 - 5) / 2) _ _ (by linarith))
    (exp_residual_lt ((538517 / 100000 - 5) / 2) _ _ (by linarith))
  have hb2 := exp_pow_mul_bounds 1 (-1) (-(Real.sqrt 29 - 5) / 2) (367879 / 1000000)
    (367880 / 1000000) (82469 / 100000) (82485 / 100000) (3033 / 10000) (3035 / 10000) hem1_lo
    hem1_hi (exp_residual_gt (-(538517 / 100000 - 5) / 2) _ _ (by linarith))
    (exp_residual_lt (-(538515 / 100000 - 5) / 2) _ _ (by linarith))
  have hb3 := exp_pow_mul_bounds 2 1 ((Real.sqrt 21 - 5) / 2) (2718281 / 1000000)
    (2718282 / 1000000) (81145 / 100000) (81166 / 100000) (59958 / 10000) (59975 / 10000) he1_lo
    he1_hi (exp_residual_gt ((458257 / 100000 - 5) / 2) _ _ (by linarith))
    (exp_residual_lt ((458258 / 100000 - 5) / 2) _ _ (by linarith))
  have hb4 := exp_pow_mul_bounds 3 (-1) ((5 - Real.sqrt 21) / 2) (367879 / 1000000)
    (367880 / 1000000) (123190 / 100000) (123212 / 100000) (6133 / 100000) (6135 / 100000) hem1_lo
    hem1_hi (exp_residual_gt ((5 - 458258 / 100000) / 2) _ _ (by linarith))
    (exp_residual_lt ((5 - 458257 / 100000) / 2) _ _ (by linarith))
  rw [show (3 + Real.sqrt 29) / 2 = (4 : ℕ) * (1 : ℝ) + (Real.sqrt 29 - 5) / 2 by norm_num; ring,
    show (3 - Real.sqrt 29) / 2 = (1 : ℕ) * (-1 : ℝ) + -(Real.sqrt 29 - 5) / 2 by norm_num; ring,
    show (-1 + Real.sqrt 21) / 2 = (2 : ℕ) * (1 : ℝ) + (Real.sqrt 21 - 5) / 2 by norm_num; ring,
    show (-1 - Real.sqrt 21) / 2 = (3 : ℕ) * (-1 : ℝ) + (5 - Real.sqrt 21) / 2 by norm_num; ring]
  exact ⟨hb1, hb2, hb3, hb4⟩

private lemma mul_box_bounds (a : ℝ) {b : ℝ} (a_lo a_hi b_lo b_hi : ℝ)
    (ha_lo : a_lo < a) (ha_hi : a < a_hi) (hb_lo : b_lo < b) (hb_hi : b < b_hi)
    (ha0 : 0 ≤ a_lo := by norm_num) (hb0 : 0 ≤ b_lo := by norm_num) :
    a_lo * b_lo < a * b ∧ a * b < a_hi * b_hi :=
  ⟨mul_lt_mul'' ha_lo hb_lo ha0 hb0,
    mul_lt_mul'' ha_hi hb_hi (ha0.trans ha_lo.le) (hb0.trans hb_lo.le)⟩

/-- Numerical precision bound at `β = 1`: `|klosterHubCentrality 1 - 6.481| < 1 / 1000`. -/
theorem abs_klosterHubCentrality_one_sub_lt : |klosterHubCentrality 1 - 6.481| < 1 / 1000 := by
  obtain ⟨⟨he1_lo, he1_hi⟩, ⟨he2_lo, he2_hi⟩, ⟨he3_lo, he3_hi⟩, ⟨he4_lo, he4_hi⟩⟩ :=
    exp_kloster_eig_bounds
  obtain ⟨⟨hq29_lo, hq29_hi⟩, ⟨hq21_lo, hq21_hi⟩⟩ := sqrt_ratio_bounds
  obtain ⟨ht1_lo, ht1_hi⟩ := mul_box_bounds ((1 / 8) * (1 - 3 / Real.sqrt 29))
    ((1 / 8) * (1 - 55709 / 100000)) ((1 / 8) * (1 - 55708 / 100000)) (66185 / 1000) (66195 / 1000)
    (by linarith) (by linarith) he1_lo he1_hi
  obtain ⟨ht2_lo, ht2_hi⟩ := mul_box_bounds ((1 / 8) * (1 + 3 / Real.sqrt 29))
    ((1 / 8) * (1 + 55708 / 100000)) ((1 / 8) * (1 + 55709 / 100000)) (3033 / 10000) (3035 / 10000)
    (by linarith) (by linarith) he2_lo he2_hi
  obtain ⟨ht3_lo, ht3_hi⟩ := mul_box_bounds ((3 / 8) * (1 + 1 / Real.sqrt 21))
    ((3 / 8) * (1 + 218217 / 1000000)) ((3 / 8) * (1 + 218219 / 1000000))
    (59958 / 10000) (59975 / 10000) (by linarith) (by linarith) he3_lo he3_hi
  obtain ⟨ht4_lo, ht4_hi⟩ := mul_box_bounds ((3 / 8) * (1 - 1 / Real.sqrt 21))
    ((3 / 8) * (1 - 218219 / 1000000)) ((3 / 8) * (1 - 218217 / 1000000))
    (6133 / 100000) (6135 / 100000) (by linarith) (by linarith) he4_lo he4_hi
  norm_num only at ht1_lo ht1_hi ht2_lo ht2_hi ht3_lo ht3_hi ht4_lo ht4_hi
  rw [klosterHubCentrality_eq, abs_lt]; simp only [one_mul]; exact ⟨by linarith, by linarith⟩

/-- Numerical precision bound at `β = 1`: `|klosterCliqueCentrality 1 - 7.175| < 1 / 1000`. -/
theorem abs_klosterCliqueCentrality_one_sub_lt :
    |klosterCliqueCentrality 1 - 7.175| < 1 / 1000 := by
  obtain ⟨⟨he1_lo, he1_hi⟩, ⟨he2_lo, he2_hi⟩, ⟨he3_lo, he3_hi⟩, ⟨he4_lo, he4_hi⟩⟩ :=
    exp_kloster_eig_bounds
  obtain ⟨⟨hq29_lo, hq29_hi⟩, ⟨hq21_lo, hq21_hi⟩⟩ := sqrt_ratio_bounds
  obtain ⟨⟨he1_lo', he1_hi'⟩, ⟨hem1_lo, hem1_hi⟩⟩ := exp_pm_one_bounds
  have he3_eq : (3 : ℝ) * 1 = (3 : ℕ) * (1 : ℝ) + 0 := by norm_num
  obtain ⟨he3b_lo, he3b_hi⟩ := he3_eq ▸ exp_pow_mul_bounds 3 1 0 (2718281 / 1000000)
    (2718282 / 1000000) (9999999 / 10000000) (10000001 / 10000000) (200855 / 10000) (200856 / 10000)
    he1_lo' he1_hi' (by rw [Real.exp_zero]; norm_num) (by rw [Real.exp_zero]; norm_num)
  obtain ⟨ht1_lo, ht1_hi⟩ := mul_box_bounds ((1 / 40) * (1 + 3 / Real.sqrt 29))
    ((1 / 40) * (1 + 55708 / 100000)) ((1 / 40) * (1 + 55709 / 100000))
    (66185 / 1000) (66195 / 1000) (by linarith) (by linarith) he1_lo he1_hi
  obtain ⟨ht2_lo, ht2_hi⟩ := mul_box_bounds ((1 / 40) * (1 - 3 / Real.sqrt 29))
    ((1 / 40) * (1 - 55709 / 100000)) ((1 / 40) * (1 - 55708 / 100000))
    (3033 / 10000) (3035 / 10000) (by linarith) (by linarith) he2_lo he2_hi
  obtain ⟨ht3_lo, ht3_hi⟩ := mul_box_bounds ((3 / 40) * (1 - 1 / Real.sqrt 21))
    ((3 / 40) * (1 - 218219 / 1000000)) ((3 / 40) * (1 - 218217 / 1000000))
    (59958 / 10000) (59975 / 10000) (by linarith) (by linarith) he3_lo he3_hi
  obtain ⟨ht4_lo, ht4_hi⟩ := mul_box_bounds ((3 / 40) * (1 + 1 / Real.sqrt 21))
    ((3 / 40) * (1 + 218217 / 1000000)) ((3 / 40) * (1 + 218219 / 1000000))
    (6133 / 100000) (6135 / 100000) (by linarith) (by linarith) he4_lo he4_hi
  norm_num only at ht1_lo ht1_hi ht2_lo ht2_hi ht3_lo ht3_hi ht4_lo ht4_hi
  rw [klosterCliqueCentrality_eq, abs_lt]; simp only [one_mul]; exact ⟨by linarith, by linarith⟩

/-- At unit inverse temperature `β = 1`, `klosterHubCentrality 1 < klosterCliqueCentrality 1`. -/
theorem klosterHubCentrality_one_lt_clique :
    klosterHubCentrality 1 < klosterCliqueCentrality 1 := by
  linarith [(abs_lt.mp abs_klosterHubCentrality_one_sub_lt).2,
    (abs_lt.mp abs_klosterCliqueCentrality_one_sub_lt).1]
private lemma continuous_sub_centralities :
    Continuous (fun t ↦ klosterHubCentrality t - klosterCliqueCentrality t) :=
  (klosterGraphFour.continuous_subgraphCentrality (0, 0)).sub
    (klosterGraphFour.continuous_subgraphCentrality (1, 0))

/-- **Kloster–Král'–Sullivan Counterexample Theorem** (on `(0, 1)`): there exists an inverse
temperature `β ∈ Set.Ioo 0 1` at which `klosterGraphFour` (`H_4`) achieves maximum walk entropy
`Real.log 24`. -/
theorem exists_mem_Ioo_zero_one_walkEntropy_klosterGraphFour_eq :
    ∃ β ∈ Set.Ioo (0 : ℝ) 1, klosterGraphFour.walkEntropy β = Real.log 24 := by
  obtain ⟨ε, hε_pos, hε⟩ := exists_pos_klosterCliqueCentrality_lt_hub
  let β₀ : ℝ := min (ε / 2) (1 / 2)
  have hβ₀_pos : 0 < β₀ := lt_min (half_pos hε_pos) (by norm_num)
  have hβ₀_lt_one : β₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hgt := hε β₀ ⟨hβ₀_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)⟩
  have hlt := klosterHubCentrality_one_lt_clique
  obtain ⟨β, hβ_mem, hβ_eq⟩ := intermediate_value_Ioo' hβ₀_lt_one.le
    continuous_sub_centralities.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨by linarith, by linarith⟩)
  exact ⟨β, ⟨lt_trans hβ₀_pos hβ_mem.1, hβ_mem.2⟩,
    (walkEntropy_klosterGraphFour_eq_log_twentyFour_iff β).mpr (by linarith)⟩

/-- There exists `β > 0` such that `klosterGraphFour.walkEntropy β = Real.log 24`. -/
theorem exists_pos_walkEntropy_klosterGraphFour_eq_log_twentyFour :
    ∃ β : ℝ, 0 < β ∧ klosterGraphFour.walkEntropy β = Real.log 24 :=
  let ⟨β, hβ, heq⟩ := exists_mem_Ioo_zero_one_walkEntropy_klosterGraphFour_eq; ⟨β, hβ.1, heq⟩
/-- There exists `β > 0` such that `klosterGraphFin24.walkEntropy β = Real.log 24`. -/
theorem exists_pos_walkEntropy_klosterGraphFin24_eq_log_twentyFour :
    ∃ β : ℝ, 0 < β ∧ klosterGraphFin24.walkEntropy β = Real.log 24 :=
  let ⟨β, hβ_pos, heq⟩ := exists_pos_walkEntropy_klosterGraphFour_eq_log_twentyFour
  ⟨β, hβ_pos, (klosterGraphFourIsoFin24.walkEntropy_eq β).symm.trans heq⟩

/-- Large-`β` Perron–Frobenius dominance on `klosterGraphFour`: there exists `β₀ > 1` such that
`klosterCliqueCentrality β < klosterHubCentrality β` for every `β ≥ β₀`. -/
theorem exists_klosterCliqueCentrality_lt_hub_of_le :
    ∃ β₀ : ℝ, 1 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → klosterCliqueCentrality β < klosterHubCentrality β := by
  refine ⟨10, by norm_num, fun β hβ ↦ ?_⟩
  obtain ⟨hs29_lo, hs29_hi⟩ := sqrt_twentyNine_bounds
  obtain ⟨hs21_lo, hs21_hi⟩ := sqrt_twentyOne_bounds
  obtain ⟨⟨hq29_lo, hq29_hi⟩, ⟨hq21_lo, hq21_hi⟩⟩ := sqrt_ratio_bounds
  have hhub_ge : (1 / 8) * (1 - 3 / Real.sqrt 29) * Real.exp (β * ((3 + Real.sqrt 29) / 2)) ≤
      klosterHubCentrality β := by
    rw [klosterHubCentrality_eq]
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (1 / 8) * (1 + 3 / Real.sqrt 29))
        (Real.exp_pos (β * ((3 - Real.sqrt 29) / 2))).le,
      mul_nonneg (by linarith : (0 : ℝ) ≤ (3 / 8) * (1 + 1 / Real.sqrt 21))
        (Real.exp_pos (β * ((-1 + Real.sqrt 21) / 2))).le,
      mul_nonneg (by linarith : (0 : ℝ) ≤ (3 / 8) * (1 - 1 / Real.sqrt 21))
        (Real.exp_pos (β * ((-1 - Real.sqrt 21) / 2))).le]
  have hsub_le : (1 / 5) * Real.exp (3 * β) + (3 / 5) * Real.exp (-β) +
      (1 / 40) * (1 - 3 / Real.sqrt 29) * Real.exp (β * ((3 - Real.sqrt 29) / 2)) +
      (3 / 40) * (1 - 1 / Real.sqrt 21) * Real.exp (β * ((-1 + Real.sqrt 21) / 2)) +
      (3 / 40) * (1 + 1 / Real.sqrt 21) * Real.exp (β * ((-1 - Real.sqrt 21) / 2)) ≤
      Real.exp (3 * β) := by
    have hcoeff : (1 / 5 : ℝ) + 3 / 5 + (1 / 40) * (1 - 3 / Real.sqrt 29) +
        (3 / 40) * (1 - 1 / Real.sqrt 21) + (3 / 40) * (1 + 1 / Real.sqrt 21) ≤ 1 := by linarith
    linarith [mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos (3 * β)).le,
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith : -β ≤ 3 * β))
        (by norm_num : (0 : ℝ) ≤ 3 / 5),
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith : β * ((3 - Real.sqrt 29) / 2) ≤ 3 * β))
        (by linarith : (0 : ℝ) ≤ (1 / 40) * (1 - 3 / Real.sqrt 29)),
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith : β * ((-1 + Real.sqrt 21) / 2) ≤ 3 * β))
        (by linarith : (0 : ℝ) ≤ (3 / 40) * (1 - 1 / Real.sqrt 21)),
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith : β * ((-1 - Real.sqrt 21) / 2) ≤ 3 * β))
        (by linarith : (0 : ℝ) ≤ (3 / 40) * (1 + 1 / Real.sqrt 21))]
  have he10 : (100 : ℝ) < Real.exp 10 := by
    rw [show (10 : ℝ) = (10 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact lt_of_le_of_lt (by norm_num)
      (pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by decide))
  have hle10 := Real.exp_le_exp.mpr (by nlinarith : (10 : ℝ) ≤ β * (((3 + Real.sqrt 29) / 2) - 3))
  have hexp_gap : 100 * Real.exp (3 * β) < Real.exp (β * ((3 + Real.sqrt 29) / 2)) := by
    have hmul := (mul_lt_mul_of_pos_right he10 (Real.exp_pos (3 * β))).trans_le
      (mul_le_mul_of_nonneg_right hle10 (Real.exp_pos (3 * β)).le)
    rwa [← Real.exp_add, show β * (((3 + Real.sqrt 29) / 2) - 3) + 3 * β =
      β * ((3 + Real.sqrt 29) / 2) by ring] at hmul
  have hlead_diff : (1 / 100 : ℝ) ≤
      (1 / 8) * (1 - 3 / Real.sqrt 29) - (1 / 40) * (1 + 3 / Real.sqrt 29) := by linarith
  have hlead_gt := mul_le_mul_of_nonneg_right hlead_diff
    (Real.exp_pos (β * ((3 + Real.sqrt 29) / 2))).le
  rw [klosterCliqueCentrality_eq]; linarith

/-- There exists a second maximum-walk-entropy temperature `β > 1` at which
`klosterGraphFour.walkEntropy β = Real.log 24`. -/
theorem exists_one_lt_walkEntropy_klosterGraphFour_eq_log_twentyFour :
    ∃ β : ℝ, 1 < β ∧ klosterGraphFour.walkEntropy β = Real.log 24 := by
  obtain ⟨β₀, hβ₀_gt, hβ₀⟩ := exists_klosterCliqueCentrality_lt_hub_of_le
  have hlt1 := klosterHubCentrality_one_lt_clique; have hgt0 := hβ₀ β₀ le_rfl
  obtain ⟨β, hβ_mem, hβ_eq⟩ := intermediate_value_Ioo hβ₀_gt.le
    continuous_sub_centralities.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨by linarith, by linarith⟩)
  exact ⟨β, hβ_mem.1, (walkEntropy_klosterGraphFour_eq_log_twentyFour_iff β).mpr (by linarith)⟩

/-- `klosterGraphFour` (`H_4`) achieves maximum walk entropy `Real.log 24` at two distinct positive
inverse temperatures `0 < β₁ < 1 < β₂`. -/
theorem exists_two_ne_pos_walkEntropy_klosterGraphFour_eq :
    ∃ β₁ β₂ : ℝ, 0 < β₁ ∧ β₁ < 1 ∧ 1 < β₂ ∧ klosterGraphFour.walkEntropy β₁ = Real.log 24 ∧
      klosterGraphFour.walkEntropy β₂ = Real.log 24 :=
  let ⟨β₁, ⟨hβ₁_pos, hβ₁_lt⟩, h1⟩ := exists_mem_Ioo_zero_one_walkEntropy_klosterGraphFour_eq
  let ⟨β₂, hβ₂_gt, h2⟩ := exists_one_lt_walkEntropy_klosterGraphFour_eq_log_twentyFour
  ⟨β₁, β₂, hβ₁_pos, hβ₁_lt, hβ₂_gt, h1, h2⟩

/-- **Refutation of Benzi's Walk-Entropy Conjecture** (Benzi, *Linear Algebra Appl.* 443 (2014),
Conjecture 3.1): it is false that a nonempty finite simple graph `G` is walk-regular if and only if
there exists `β > 0` with `G.walkEntropy β = Real.log (Fintype.card V)`. -/
theorem not_forall_isWalkRegular_iff_exists_pos_walkEntropy_eq :
    ¬ (∀ ⦃V : Type⦄ [Fintype V] [Nonempty V] (G : SimpleGraph V),
      G.IsWalkRegular ↔ ∃ β : ℝ, 0 < β ∧ G.walkEntropy β = Real.log (Fintype.card V)) := by
  intro h; obtain ⟨β, hβ_pos, hβ_eq⟩ := exists_pos_walkEntropy_klosterGraphFour_eq_log_twentyFour
  have hcard : (Real.log (Fintype.card (Fin 6 × Fin 4)) : ℝ) = Real.log 24 := by
    rw [card_klosterGraphFour_verts]; norm_num
  exact not_isWalkRegular_klosterGraphFour
    ((h klosterGraphFour).mpr ⟨β, hβ_pos, hcard.trans hβ_eq.symm |>.symm⟩)

/-- **Refutation of the Estrada–de la Peña Non-Regular Walk-Entropy Conjecture** (Estrada and
de la Peña, *Linear Algebra Appl.* 448 (2014), Conjecture 1.2): it is false that every
non-degree-regular nonempty finite simple graph `G` satisfies
`G.walkEntropy β < Real.log (Fintype.card V)` for all `β > 0`. -/
theorem not_forall_walkEntropy_lt_log_card_of_not_regular :
    ¬ (∀ ⦃V : Type⦄ [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (¬ ∃ d : ℕ, G.IsRegularOfDegree d) →
        ∀ β : ℝ, 0 < β → G.walkEntropy β < Real.log (Fintype.card V)) := by
  intro h; obtain ⟨β, hβ_pos, hβ_eq⟩ := exists_pos_walkEntropy_klosterGraphFour_eq_log_twentyFour
  have hlt := h klosterGraphFour not_exists_isRegularOfDegree_klosterGraphFour β hβ_pos
  rw [card_klosterGraphFour_verts] at hlt; norm_num [hβ_eq] at hlt

end CounterexampleProof

end Papers.arxiv_1708_09700
