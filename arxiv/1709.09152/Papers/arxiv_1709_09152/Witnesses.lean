module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Dreier, Philipp Kuinke, Ba Le Xuan,
   Peter Rossmanith, "Local Structure Theorems for Erdos Renyi Graphs and their Algorithmic
   Applications", arXiv:1709.09152v1, https://arxiv.org/abs/1709.09152v1. Original paper copyright
   (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1709_09152.BoundedExpansion
public import Papers.arxiv_1709_09152.CenteredColoringAlg
public import Papers.arxiv_1709_09152.LCyclesCounterexample
public import Papers.arxiv_1709_09152.SubgraphIso
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Witnesses (`arXiv:1709.09152`)

Provides explicit, non-degenerate intended-domain witnesses (no empty, singleton, or trivial
graphs) verifying joint satisfiability of the hypotheses of all main definitions and theorems
in `Papers.«arxiv-1709.09152»`, as well as positive/negative separation witnesses for shallow
topological minors, `findSubgraphAlg`, and Algorithm 1 (`computePCenteredColoring`).
-/

public section

open Filter MeasureTheory SimpleGraph

namespace Papers.arxiv_1709_09152

section Witnesses

/-- Positive witness: `K_3` is a `1`-shallow topological minor of `C_4` (using the length-`2`
subdivided path `0 - 3 - 2` between nails `0` and `2`), demonstrating non-trivial subdivision. -/
theorem witness_shallowTopologicalMinor_pos :
    IsShallowTopologicalMinor 1 (⊤ : SimpleGraph (Fin 3)) (cycleGraph 4) := by
  let f : Fin 3 → Fin 4 := fun i ↦ ⟨i.val, by omega⟩
  have hf : Function.Injective f := fun a b h ↦ Fin.ext (Fin.mk.inj h)
  have h01 : (cycleGraph 4).Adj (0 : Fin 4) 1 := by decide
  have h12 : (cycleGraph 4).Adj (1 : Fin 4) 2 := by decide
  have h23 : (cycleGraph 4).Adj (2 : Fin 4) 3 := by decide
  have h30 : (cycleGraph 4).Adj (3 : Fin 4) 0 := by decide
  let P : ∀ ⦃u v : Fin 3⦄, (⊤ : SimpleGraph (Fin 3)).Adj u v →
      (cycleGraph 4).Walk (f u) (f v) := fun {u v} _ ↦
    match u, v with
    | 0, 1 => Walk.cons h01 Walk.nil
    | 1, 0 => Walk.cons h01.symm Walk.nil
    | 1, 2 => Walk.cons h12 Walk.nil
    | 2, 1 => Walk.cons h12.symm Walk.nil
    | 0, 2 => Walk.cons h30.symm (Walk.cons h23.symm Walk.nil)
    | 2, 0 => Walk.cons h23 (Walk.cons h30 Walk.nil)
    | 0, 0 => Walk.nil
    | 1, 1 => Walk.nil
    | 2, 2 => Walk.nil
  rw [isShallowTopologicalMinor_iff]
  refine ⟨f, (isShallowTopologicalMinorModel_iff ..).mpr ⟨hf, P, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u v h
    fin_cases u <;> fin_cases v <;> first | exact absurd rfl h | rfl
  · intro u v h
    fin_cases u <;> fin_cases v <;> first
      | exact absurd rfl h
      | (dsimp only [P]; exact Walk.IsPath.mk' (by simp [Walk.support, f]))
  · intro u v h
    fin_cases u <;> fin_cases v <;> first | exact absurd rfl h | (dsimp only [P]; simp)
  · intro u v h w hw
    fin_cases u <;> fin_cases v <;> fin_cases w <;> first
      | exact absurd rfl h
      | simp [P, f] at hw ⊢
  · have hsupp : ∀ ⦃u v : Fin 3⦄ (h : (⊤ : SimpleGraph (Fin 3)).Adj u v) (z : Fin 4),
        z ∈ (P h).support → z = f u ∨ z = f v ∨ (s(u, v) = s((0 : Fin 3), 2) ∧ z = 3) := by
      intro u v h z hz
      fin_cases u <;> fin_cases v <;> first
        | exact absurd rfl h
        | (fin_cases z <;> simp [P, f] at hz ⊢)
    have hf3 : ∀ w : Fin 3, f w ≠ 3 := by intro w; fin_cases w <;> decide
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    have hs₁ := hsupp h₁ z hz₁
    have hs₂ := hsupp h₂ z hz₂
    by_cases hz3 : z = 3
    · subst hz3
      have h1' : s(u₁, v₁) = s((0 : Fin 3), 2) := by
        rcases hs₁ with h | h | ⟨h, _⟩
        · exact absurd h.symm (hf3 u₁)
        · exact absurd h.symm (hf3 v₁)
        · exact h
      have h2' : s(u₂, v₂) = s((0 : Fin 3), 2) := by
        rcases hs₂ with h | h | ⟨h, _⟩
        · exact absurd h.symm (hf3 u₂)
        · exact absurd h.symm (hf3 v₂)
        · exact h
      exact absurd (h1'.trans h2'.symm) hne
    · constructor
      · rcases hs₁ with h | h | ⟨_, h⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hz3
      · rcases hs₂ with h | h | ⟨_, h⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hz3

private lemma adj_of_walk_length_le_one {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hne : a ≠ b) (hlen : p.length ≤ 1) : G.Adj a b := by
  cases p with
  | nil => exact absurd rfl hne
  | cons h rest =>
    cases rest with
    | nil => exact h
    | cons _ _ => simp at hlen

/-- Negative witness: `K_3` is NOT a `0`-shallow topological minor of `C_4`, since `C_4` is
triangle-free and `0`-shallow topological minors are subgraphs. -/
theorem witness_shallowTopologicalMinor_neg :
    ¬ IsShallowTopologicalMinor 0 (⊤ : SimpleGraph (Fin 3)) (cycleGraph 4) := by
  intro h
  obtain ⟨f, hfM⟩ := (isShallowTopologicalMinor_iff ..).mp h
  obtain ⟨hf, P, _, _, hlen, _, _⟩ := (isShallowTopologicalMinorModel_iff ..).mp hfM
  have hadj : ∀ {u v : Fin 3}, u ≠ v → (cycleGraph 4).Adj (f u) (f v) := fun {u v} huv ↦
    adj_of_walk_length_le_one (P (show (⊤ : SimpleGraph (Fin 3)).Adj u v from huv))
      (fun h ↦ huv (hf h)) (by simpa using hlen (show (⊤ : SimpleGraph (Fin 3)).Adj u v from huv))
  have h01 : (cycleGraph 4).Adj (f 0) (f 1) := hadj (by decide)
  have h12 : (cycleGraph 4).Adj (f 1) (f 2) := hadj (by decide)
  have h02 : (cycleGraph 4).Adj (f 0) (f 2) := hadj (by decide)
  have hno : ∀ a b c : Fin 4,
      ¬ ((cycleGraph 4).Adj a b ∧ (cycleGraph 4).Adj b c ∧ (cycleGraph 4).Adj a c) := by decide
  exact hno (f 0) (f 1) (f 2) ⟨h01, h12, h02⟩

/-- Joint-hypothesis witness for Lemma 1 (`lemma_pathr`) on `n = 10, r = 2, d = 2`. -/
theorem witness_lemma_pathr :
    (2 : ℝ) / (10 : ℝ) ≤
      G(Fin 10, edgeProb 2 10).real {G : SimpleGraph (Fin 10) | HasShortPath G 2 0 1} ∧
    G(Fin 10, edgeProb 2 10).real {G : SimpleGraph (Fin 10) | HasShortPath G 2 0 1} ≤
      2 * (2 : ℝ) ^ 2 / (10 : ℝ) := by
  simpa using lemma_pathr (n := 10) (r := 2) (d := 2) (by omega) (by norm_num) (by norm_num)
    (by omega) (u := (0 : Fin 10)) (v := (1 : Fin 10)) (by decide)

/-- Joint-hypothesis witness for Theorem 1 (`thm_bounded_exp_aas`) at constant average degree
`d = 4`, inhabiting `HasBoundedExpansion`. -/
theorem witness_thm_bounded_exp_aas :
    ∃ 𝒞 : ∀ ⦃V : Type⦄, SimpleGraph V → Prop,
      HasBoundedExpansion 𝒞 ∧
      Tendsto (fun n : ℕ ↦ G(Fin n, edgeProb 4 n).real {G : SimpleGraph (Fin n) | 𝒞 G})
        atTop (nhds 1) :=
  thm_bounded_exp_aas 4

/-- Joint-hypothesis witness for the sharp repaired Lemma 3 (`lemma_lcycles`) on `n = 20, r = 1,
m = 1, d = 2`. -/
theorem witness_lemma_lcycles :
    G(Fin 20, edgeProb 2 20).real
      {G : SimpleGraph (Fin 20) |
        ∃ v : Fin 20, (G.closedBallFinset v 1).card + 1 ≤ neighborhoodEdgeCard G v 1} ≤
      lcyclesConst 1 1 * (2 : ℝ) ^ (2 * 1 + 1) * ((2 : ℝ) ^ (2 * 1 + 1) / (20 : ℝ)) ^ 1 :=
  lemma_lcycles (n := 20) (r := 1) (m := 1) (d := 2) (by omega) (by norm_num) (by norm_num)

/-- Joint-hypothesis witness for Theorem 2 (`thm_locally_bounded_treewidth_aas`) and the nowhere
dense corollary (`cor_nowhere_dense_aas`) with `d(n) = log n`. -/
theorem witness_thm_locally_bounded_treewidth_and_nowhere_dense :
    ∃ 𝒞 : ∀ ⦃V : Type⦄, SimpleGraph V → Prop,
      HasLocallyBoundedTreewidth 𝒞 ∧ IsNowhereDense 𝒞 ∧
      Tendsto
        (fun n : ℕ ↦ G(Fin n, edgeProb (Real.log (n : ℝ)) n).real {G : SimpleGraph (Fin n) | 𝒞 G})
        atTop (nhds 1) := by
  obtain ⟨hsub, hrange⟩ := log_isSubpolynomial_and_valid
  have hrange0 : ∀ᶠ n : ℕ in atTop, 0 ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ (n : ℝ) :=
    hrange.mono fun _ h ↦ ⟨by linarith [h.1], h.2⟩
  obtain ⟨𝒞, hloc, haas⟩ := thm_locally_bounded_treewidth_aas hsub hrange0
  exact ⟨𝒞, hloc, hloc.isNowhereDense, haas⟩

/-- Joint-hypothesis witness for Lemma 4 (`lemma_nhood_small`) on `n = 500, r = 2, d = 2`. -/
theorem witness_lemma_nhood_small :
    1 - (500 : ℝ) ^ (-(1 / 4 : ℝ) * Real.log (500 : ℝ)) ≤
      G(Fin 500, edgeProb 2 500).real
        {G : SimpleGraph (Fin 500) |
          ∀ v : Fin 500, ((G.closedBallFinset v 2).card : ℝ) ≤
            (Real.log (500 : ℝ)) ^ (2 * 2) * (2 : ℝ) ^ 2} :=
  lemma_nhood_small (n := 500) (r := 2) (d := 2) (by omega) (by norm_num) (by norm_num)

private lemma pathGraph_four_radius_le_two : (pathGraph 4).radius ≤ (2 : ℕ∞) := by
  have h1 : (pathGraph 4).eccent (1 : Fin 4) ≤ (2 : ℕ∞) := by
    rw [SimpleGraph.eccent_def]
    refine iSup_le fun u ↦ ?_
    have h01 : (pathGraph 4).Adj (0 : Fin 4) 1 := by simp [pathGraph_adj]
    have h12 : (pathGraph 4).Adj (1 : Fin 4) 2 := by simp [pathGraph_adj]
    have h23 : (pathGraph 4).Adj (2 : Fin 4) 3 := by simp [pathGraph_adj]
    fin_cases u
    · exact (SimpleGraph.edist_le (Walk.cons h01.symm Walk.nil)).trans (by norm_num)
    · simp
    · exact (SimpleGraph.edist_le (Walk.cons h12 Walk.nil)).trans (by norm_num)
    · exact (SimpleGraph.edist_le (Walk.cons h12 (Walk.cons h23 Walk.nil))).trans (by norm_num)
  exact (SimpleGraph.radius_le_eccent (u := (1 : Fin 4))).trans h1

/-- Positive concrete witness for `findSubgraphAlg`: `P_4 ⊑ C_4` is decided as `true`. -/
theorem witness_findSubgraphAlg_pos :
    (findSubgraphAlg (pathGraph 4) 2 4 (canonicalAdjList (cycleGraph 4))).ret = true := by
  rw [findSubgraphAlg_correct (pathGraph 4) (connected_pathGraph.mpr (by omega))
    pathGraph_four_radius_le_two 4 (cycleGraph 4) (canonicalAdjList_valid _)]
  rw [SimpleGraph.isContained_iff_exists_le_comap]
  exact ⟨Function.Embedding.refl _, pathGraph_le_cycleGraph⟩

/-- Negative concrete witness for `findSubgraphAlg`: `K_3 ⋢ C_4` is decided as `false`. -/
theorem witness_findSubgraphAlg_neg :
    (findSubgraphAlg (⊤ : SimpleGraph (Fin 3)) 1 4 (canonicalAdjList (cycleGraph 4))).ret =
      false := by
  have hK3_conn : (⊤ : SimpleGraph (Fin 3)).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases h : u = v
    · subst h; exact Reachable.refl u
    · exact Adj.reachable h
  have hK3_rad : (⊤ : SimpleGraph (Fin 3)).radius ≤ (1 : ℕ∞) := by
    refine (SimpleGraph.radius_le_eccent (u := (0 : Fin 3))).trans ?_
    rw [SimpleGraph.eccent_def]
    refine iSup_le fun u ↦ ?_
    by_cases h : (0 : Fin 3) = u
    · subst h; simp
    · exact (SimpleGraph.edist_le (Walk.cons (show (⊤ : SimpleGraph (Fin 3)).Adj 0 u from h)
        Walk.nil)).trans (by norm_num)
  rw [Bool.eq_false_iff, ne_eq, findSubgraphAlg_correct _ hK3_conn hK3_rad 4 (cycleGraph 4)
    (canonicalAdjList_valid _), SimpleGraph.isContained_iff_exists_le_comap]
  rintro ⟨φ, hφ⟩
  have h01 : (cycleGraph 4).Adj (φ 0) (φ 1) := hφ (by decide)
  have h12 : (cycleGraph 4).Adj (φ 1) (φ 2) := hφ (by decide)
  have h02 : (cycleGraph 4).Adj (φ 0) (φ 2) := hφ (by decide)
  have hno : ∀ a b c : Fin 4,
      ¬ ((cycleGraph 4).Adj a b ∧ (cycleGraph 4).Adj b c ∧ (cycleGraph 4).Adj a c) := by decide
  exact hno (φ 0) (φ 1) (φ 2) ⟨h01, h12, h02⟩

/-- Joint-hypothesis witness for Theorem 3 (`thm_findH_expected_time`) instantiated on
`H = pathGraph 4` (`h = 4`, `r = 2`) and `d(n) = log n`. -/
theorem witness_thm_findH_expected_time :
    ∃ C c₁ c₂ : ℕ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop,
        ∫ G, ((findSubgraphAlg (pathGraph 4) 2 (degCap n (Real.log (n : ℝ)))
            (@canonicalAdjList n G (Classical.decRel G.Adj))).time : ℝ)
          ∂G(Fin n, edgeProb (Real.log (n : ℝ)) n) ≤
          (C : ℝ) * (2 : ℝ) ^ (c₁ * 4) *
            (Real.log (n : ℝ) * Real.log (n : ℝ)) ^ (c₂ * 2) * (n : ℝ) := by
  obtain ⟨C, c₁, c₂, hC, hall⟩ := thm_findH_expected_time
  obtain ⟨hsub, hrange⟩ := log_isSubpolynomial_and_valid
  have hrange1 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ (n : ℝ) :=
    hrange.mono fun _ h ↦ ⟨by linarith [h.1], h.2⟩
  have hspec := hall (pathGraph 4) (connected_pathGraph.mpr (by omega))
    pathGraph_four_radius_le_two hsub hrange1
  refine ⟨C, c₁, c₂, hC, hspec.2 (fun n G ↦ @canonicalAdjList n G (Classical.decRel G.Adj))
    (fun n G ↦ @canonicalAdjList_valid n G (Classical.decRel G.Adj))⟩

/-- Concrete non-degenerate witness for Algorithm 1 (`computePCenteredColoring`) on `C_4` with
`p = 2`, and `oneTFAStep` inhabiting `IsOneTransitiveFraternalAugmentation` on a 4-cycle. -/
theorem witness_algorithm1_and_oneTFA :
    IsPCenteredColoring (cycleGraph 4) 2 (computePCenteredColoring (cycleGraph 4) 2) ∧
    let D0 : Digraph (Fin 4) := ⟨fun u v ↦ v = u + 1⟩
    IsOneTransitiveFraternalAugmentation D0 (oneTFAStep D0) :=
  ⟨computePCenteredColoring_isPCenteredColoring (cycleGraph 4) 2,
    oneTFAStep_isOneTFA ⟨fun u v ↦ v = u + 1⟩⟩

end Witnesses

end Papers.arxiv_1709_09152
