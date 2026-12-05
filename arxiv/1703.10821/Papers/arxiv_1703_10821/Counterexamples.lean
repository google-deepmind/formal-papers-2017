module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kovács, Zsolt Tuza, Béla Vizvári,
   Hajie K. Jabbari, "A Note on the Polytope of Bipartite TSP", arXiv:1703.10821 (v1),
   https://arxiv.org/abs/1703.10821. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1703_10821.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharpness Counterexamples, Formalization-Note Witnesses, and Non-Vacuity

Concrete finite-graph counterexamples, formalization-note witnesses, and non-degenerate fractional
intended-domain joint-satisfiability witnesses for Gergely Kovács, Zsolt Tuza, Béla Vizvári, and
Hajie K. Jabbari (*Hajieh K. Jabbari* in `main.tex`), *"A Note on the Polytope of Bipartite TSP"*
(`arXiv:1703.10821v1`).

## Main declarations

- **Table 1 sharpness counterexample on $K_{4,4}$**:
  `Papers.arxiv_1703_10821.tableOneComb`,
  `Papers.arxiv_1703_10821.tableOneWeights`,
  `Papers.arxiv_1703_10821.isTspLpFeasible_tableOneWeights`,
  `Papers.arxiv_1703_10821.edgeWeightSum_tableOne_hand`,
  `Papers.arxiv_1703_10821.combLhs_tableOne`,
  `Papers.arxiv_1703_10821.combRhs_tableOne`, and
  `Papers.arxiv_1703_10821.not_satisfiesComb_tableOne`, showing that when vertices from both
  bipartition classes appear in more than half of the handle--tooth intersections ($p = 2, q = 1$),
  a DFJ TSP LP feasible vector can violate the comb inequality ($15 / 2 > 7$).
- **Table 2 sharpness counterexample and literal weight-list discrepancy on $K_{4,5}$**:
  `Papers.arxiv_1703_10821.tableTwoPartition`,
  `Papers.arxiv_1703_10821.tableTwoComb`,
  `Papers.arxiv_1703_10821.tableTwo_toothless_counts`,
  `Papers.arxiv_1703_10821.tableTwoWeights`,
  `Papers.arxiv_1703_10821.isTspLpFeasible_tableTwoWeights`,
  `Papers.arxiv_1703_10821.edgeWeightSum_tableTwo_hand`,
  `Papers.arxiv_1703_10821.combLhs_tableTwo`,
  `Papers.arxiv_1703_10821.combRhs_tableTwo`,
  `Papers.arxiv_1703_10821.not_satisfiesComb_tableTwo`,
  `Papers.arxiv_1703_10821.tableTwoLiteralWeights`,
  `Papers.arxiv_1703_10821.isTspLpFeasible_tableTwoLiteralWeights`,
  `Papers.arxiv_1703_10821.edgeWeightSum_tableTwoLiteral_hand`, and
  `Papers.arxiv_1703_10821.satisfiesComb_tableTwoLiteral`.
- **Section 2 literal comb definition witness on $K_{3,3}$**:
  `Papers.arxiv_1703_10821.literalCombEx`,
  `Papers.arxiv_1703_10821.literalCombTourWeights`,
  `Papers.arxiv_1703_10821.isTspLpFeasible_literalCombTourWeights`,
  `Papers.arxiv_1703_10821.literalCombLhs_literalCombEx`,
  `Papers.arxiv_1703_10821.literalCombRhs_literalCombEx`, and
  `Papers.arxiv_1703_10821.not_satisfiesLiteralComb_literalCombEx`, showing that omitting
  $\mathcal{T}_i \setminus \mathcal{H} \ne \emptyset$ allows an integer Hamiltonian 6-cycle tour to
  violate the comb inequality ($4 > 3$).
- **Non-degenerate intended-domain joint-satisfiability witnesses**:
  `Papers.arxiv_1703_10821.intendedFractionalComb`,
  `Papers.arxiv_1703_10821.intendedFractionalWeights`,
  `Papers.arxiv_1703_10821.intendedFractionalWeights_half`,
  `Papers.arxiv_1703_10821.isTspLpFeasible_intendedFractionalWeights`,
  `Papers.arxiv_1703_10821.intendedFractionalComb_hypotheses`, and
  `Papers.arxiv_1703_10821.satisfiesComb_intendedFractionalWeights` on $K_{4,5}$ ($w = 1, y = 0,
  p = 1, q = 2, s_0 = 1, r_1 = 1$, sharp equality $1 \le 0 + 0 + 1$), together with
  `Papers.arxiv_1703_10821.intendedFractionalCombFull`,
  `Papers.arxiv_1703_10821.intendedFractionalWeightsFull`,
  `Papers.arxiv_1703_10821.intendedFractionalWeightsFull_half`,
  `Papers.arxiv_1703_10821.isTspLpFeasible_intendedFractionalWeightsFull`,
  `Papers.arxiv_1703_10821.intendedFractionalCombFull_hypotheses`, and
  `Papers.arxiv_1703_10821.satisfiesComb_intendedFractionalWeightsFull` on $K_{5,5}$ ($w = 1,
  y = 1, p = 1, q = 2, s_0 = 1, r_1 = 1$, strict inequality $1 \le 1 + 0 + 1 = 2$).

## Source correspondence

- `main.tex` (`arXiv:1703.10821v1`):
  - Section 2 (Eq. (5), lines 221–231): literal comb definition and comb inequality.
  - Section 3 (Table 1, lines 564–586): sharpness counterexample on $K_{4,4}$ when $p = 2 > q = 1$.
  - Section 3 (Theorem 1 and Table 2, lines 605–706): sharpness counterexample on $K_{4,5}$ when
    $w > y + \frac{q - (p+1)}{2} + \sum_{i=p+1}^t r_i$, and joint-satisfiability witnesses for
    Theorem 1.

## Formalization notes

- Section 2 (`main.tex`, lines 221–226): the displayed comb constraints omit
  $\mathcal{T}_i \setminus \mathcal{H} \ne \emptyset$. Without it, `literalCombEx` on $K_{3,3}$
  with $\mathcal{T}_0 = \{a_0\} \subseteq \mathcal{H}$ is violated by the integer incidence vector
  `literalCombTourWeights` of a Hamiltonian 6-cycle (`4 > 3`).
- Section 3 (`main.tex`, lines 698–706, Table 2):
  1. Line 700 states that vertex $e$ has no tooth and $w = 1, y = 0$. In Table 2, $\mathcal{H} =
     \{a, b, c, d, e\}$ with $\mathcal{C}\ell_1 = \{a, b, f, g, h\}$ and $\mathcal{C}\ell_2 =
     \{c, d, e, i\}$, and $\mathcal{T}_3 = \{h, e\}$, so $e \in \mathcal{H}^2 \cap \mathcal{T}_3$
     belongs to tooth $\mathcal{T}_3$ ($y = 0$), while $b \in \mathcal{H}^1$ is the unique vertex
     without a tooth ($w = 1$).
  2. Line 703 prints $1 = x_{ac} = x_{fi} = x_{dg} = x_{eh}$, $0.5 = x_{ad} = x_{ai} = x_{bc} =
     x_{bd} = x_{cf}$, omitting $x_{be} = 1$. With $x_{be} = 1$ restored (`tableTwoWeights`),
     $\mathbf{x}(\mathcal{H}) = 7 / 2$ and the comb inequality is violated ($17 / 2 > 8$),
     whereas omitting $x_{be} = 1$ (`tableTwoLiteralWeights`) gives
     $\mathbf{x}(\mathcal{H}) = 5 / 2$ and satisfies the comb inequality ($15 / 2 \le 8$).
- Note on vertex count for fractional witnesses: any `Comb V` with $p = 1, q = 2$ and
  nonnegative parameters $s_0, r_0, r_1, r_2, w, y$ satisfies $|V| = |\mathcal{H}| +
  |V \setminus \mathcal{H}| \ge (3 + s_0 + r_0 + r_1 + r_2 + w + y) + 3$, so achieving
  $s_0 = r_1 = w = y = 1$ requires $|V| \ge 10$ (realized on $K_{5,5}$ by
  `intendedFractionalCombFull`, while $K_{4,5}$ with $|V| = 9$ realizes $s_0 = r_1 = w = 1, y = 0$
  with sharp equality $1 \le 0 + 0 + 1$ in `intendedFractionalComb`).
-/

public section

namespace Papers.arxiv_1703_10821

open Optimization.TspPolytope

/-- Decidable adjacency instance for `completeBipartiteGraph V₁ V₂`. -/
scoped instance instDecidableRelCompleteBipartiteGraph (V₁ V₂ : Type*) :
    DecidableRel (completeBipartiteGraph V₁ V₂).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u.isLeft = true ∧ v.isRight = true ∨ u.isRight = true ∧ v.isLeft = true))

/-! ### Half-integer complete-bipartite verification helpers -/

section Helpers

/-- Underlying symmetric `ℝ`-valued vertex-pair weight function for `bipEdgeWeights`. -/
noncomputable def bipRawWeight {V₁ V₂ : Type*} (w : V₁ → V₂ → ℕ) :
    (V₁ ⊕ V₂) → (V₁ ⊕ V₂) → ℝ
  | Sum.inl a, Sum.inr b => (w a b : ℝ) * (1 / 2)
  | Sum.inr b, Sum.inl a => (w a b : ℝ) * (1 / 2)
  | _, _ => 0

/-- Symmetry of `bipRawWeight`. -/
lemma bipRawWeight_symm {V₁ V₂ : Type*} (w : V₁ → V₂ → ℕ) (u v : V₁ ⊕ V₂) :
    bipRawWeight w u v = bipRawWeight w v u := by
  rcases u with a | b <;> rcases v with c | d <;> rfl

/-- Half-integer edge-weight function on `V₁ ⊕ V₂` induced by `w : V₁ → V₂ → ℕ`, assigning
`(w a b : ℝ) * (1 / 2)` to each cross-class edge `s(Sum.inl a, Sum.inr b)` and `0` within each
bipartition part. -/
noncomputable def bipEdgeWeights {V₁ V₂ : Type*} (w : V₁ → V₂ → ℕ) : Sym2 (V₁ ⊕ V₂) → ℝ :=
  Sym2.lift ⟨bipRawWeight w, bipRawWeight_symm w⟩

/-- Computable `ℕ`-valued bipartite edge twice-weight matrix `V₁ → V₂ → ℕ` assigning `2` to pairs
in `pairs₂`, `1` to pairs in `pairs₁`, and `0` otherwise. -/
def bipMatrixTwice {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (pairs₂ pairs₁ : List (V₁ × V₂)) (a : V₁) (b : V₂) : ℕ :=
  if (a, b) ∈ pairs₂ then 2 else if (a, b) ∈ pairs₁ then 1 else 0

/-- Computable twice-weight sum of cross-class edges induced by `S` in
`completeBipartiteGraph V₁ V₂`. -/
def bipSumNat {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (w : V₁ → V₂ → ℕ) (S : Finset (V₁ ⊕ V₂)) : ℕ :=
  ∑ a ∈ (Finset.univ : Finset V₁).filter (fun a ↦ Sum.inl a ∈ S),
    ∑ b ∈ (Finset.univ : Finset V₂).filter (fun b ↦ Sum.inr b ∈ S), w a b

private lemma edgeWeightSum_bipEdgeWeights {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (w : V₁ → V₂ → ℕ) (S : Finset (V₁ ⊕ V₂)) :
    edgeWeightSum (completeBipartiteGraph V₁ V₂) (bipEdgeWeights w) S =
      (bipSumNat w S : ℝ) * (1 / 2) := by
  let L : Finset V₁ := (Finset.univ : Finset V₁).filter (fun a ↦ Sum.inl a ∈ S)
  let R : Finset V₂ := (Finset.univ : Finset V₂).filter (fun b ↦ Sum.inr b ∈ S)
  have himg : inducedEdges (completeBipartiteGraph V₁ V₂) S =
      (L ×ˢ R).image (fun p ↦ s(Sum.inl p.1, Sum.inr p.2)) := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    rw [mem_inducedEdges, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image]
    constructor
    · rintro ⟨hadj, hmem⟩
      have hu : u ∈ S := hmem u (Sym2.mem_mk_left u v)
      have hv : v ∈ S := hmem v (Sym2.mem_mk_right u v)
      rcases u with a | b <;> rcases v with c | d
      · simp at hadj
      · exact ⟨(a, d), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, hu⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ d, hv⟩⟩, rfl⟩
      · exact ⟨(c, b), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ c, hv⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ b, hu⟩⟩, Sym2.eq_swap⟩
      · simp at hadj
    · rintro ⟨⟨a, d⟩, hp, h⟩
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        refine ⟨by simp, fun w hw ↦ ?_⟩ <;>
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;>
        first | exact hp.1.2 | exact hp.2.2
  have hinj : (↑(L ×ˢ R) : Set (V₁ × V₂)).InjOn (fun p ↦ s(Sum.inl p.1, Sum.inr p.2)) := by
    rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · exact absurd h1 (by simp)
  rw [edgeWeightSum_def, himg, Finset.sum_image hinj, Finset.sum_product]
  simp_rw [bipEdgeWeights, Sym2.lift_mk, bipRawWeight, ← Finset.sum_mul, ← Nat.cast_sum]
  rfl

private lemma weightedDeg_bipEdgeWeights_inl {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (w : V₁ → V₂ → ℕ) (a : V₁) :
    weightedDeg (completeBipartiteGraph V₁ V₂) (bipEdgeWeights w) (Sum.inl a) =
      ((∑ b : V₂, w a b : ℕ) : ℝ) * (1 / 2) := by
  classical
  rw [weightedDeg_eq_sum_neighborFinset]
  have hnb : (completeBipartiteGraph V₁ V₂).neighborFinset (Sum.inl a) =
      (Finset.univ : Finset V₂).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext v
    rcases v with c | d <;> simp
  rw [hnb, Finset.sum_map]
  simp_rw [Function.Embedding.coeFn_mk, bipEdgeWeights, Sym2.lift_mk, bipRawWeight,
    ← Finset.sum_mul, ← Nat.cast_sum]

private lemma weightedDeg_bipEdgeWeights_inr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (w : V₁ → V₂ → ℕ) (b : V₂) :
    weightedDeg (completeBipartiteGraph V₁ V₂) (bipEdgeWeights w) (Sum.inr b) =
      ((∑ a : V₁, w a b : ℕ) : ℝ) * (1 / 2) := by
  classical
  rw [weightedDeg_eq_sum_neighborFinset]
  have hnb : (completeBipartiteGraph V₁ V₂).neighborFinset (Sum.inr b) =
      (Finset.univ : Finset V₁).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext v
    rcases v with c | d <;> simp
  rw [hnb, Finset.sum_map]
  simp_rw [Function.Embedding.coeFn_mk, bipEdgeWeights, Sym2.lift_mk, bipRawWeight,
    ← Finset.sum_mul, ← Nat.cast_sum]

private lemma isTspLpFeasible_bipEdgeWeights {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (w : V₁ → V₂ → ℕ)
    (hdeg₁ : ∀ a : V₁, (∑ b : V₂, w a b) ≤ 4)
    (hdeg₂ : ∀ b : V₂, (∑ a : V₁, w a b) ≤ 4)
    (hsub : ∀ k : ℕ, 3 ≤ k → k ≤ Fintype.card (V₁ ⊕ V₂) - 1 →
      ∀ S ∈ (Finset.univ : Finset (V₁ ⊕ V₂)).powersetCard k,
        bipSumNat w S ≤ 2 * (k - 1))
    (hbox : ∀ a : V₁, ∀ b : V₂, w a b ≤ 2) :
    IsTspLpFeasible (completeBipartiteGraph V₁ V₂) (bipEdgeWeights w) := by
  rw [isTspLpFeasible_iff, isDegreeConstrained_iff, isSubtourEliminated_iff, isBoxConstrained_iff]
  refine ⟨fun v ↦ ?_, fun S h3 hmax ↦ ?_, fun e he ↦ ?_⟩
  · rcases v with a | b
    · rw [weightedDeg_bipEdgeWeights_inl]
      have hle : ((∑ b : V₂, w a b : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hdeg₁ a
      linarith
    · rw [weightedDeg_bipEdgeWeights_inr]
      have hle : ((∑ a : V₁, w a b : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hdeg₂ b
      linarith
  · rw [edgeWeightSum_bipEdgeWeights]
    have hmem : S ∈ (Finset.univ : Finset (V₁ ⊕ V₂)).powersetCard S.card :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩
    have hle : (bipSumNat w S : ℝ) ≤ ((2 * (S.card - 1) : ℕ) : ℝ) := by
      exact_mod_cast hsub S.card h3 hmax S hmem
    have h1 : 1 ≤ S.card := by omega
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h1, Nat.cast_one] at hle
    linarith
  · induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset] at he
    rcases u with a | b <;> rcases v with c | d
    · simp at he
    · have hle : (w a d : ℝ) ≤ 2 := by exact_mod_cast hbox a d
      have : (0 : ℝ) ≤ (w a d : ℝ) := Nat.cast_nonneg _
      simp only [bipEdgeWeights, Sym2.lift_mk, bipRawWeight]
      constructor <;> linarith
    · have hle : (w c b : ℝ) ≤ 2 := by exact_mod_cast hbox c b
      have : (0 : ℝ) ≤ (w c b : ℝ) := Nat.cast_nonneg _
      simp only [bipEdgeWeights, Sym2.lift_mk, bipRawWeight]
      constructor <;> linarith
    · simp at he

/-- Canonical list of all vertices in `Fin m ⊕ Fin n`. -/
def allBipVerts (m n : ℕ) : List (Fin m ⊕ Fin n) :=
  (List.finRange m).map Sum.inl ++ (List.finRange n).map Sum.inr

private lemma mem_allBipVerts {m n : ℕ} (v : Fin m ⊕ Fin n) : v ∈ allBipVerts m n := by
  rcases v with a | b
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩)

/-- Computable list of all `k`-element sublists of a list `l`. -/
def listSubsetsOfLen {α : Type*} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (listSubsetsOfLen k xs).map (x :: ·) ++ listSubsetsOfLen (k + 1) xs

private lemma exists_mem_listSubsetsOfLen {α : Type*} :
    ∀ (l : List α) (S : Finset α), (∀ v ∈ S, v ∈ l) →
      ∃ sub ∈ listSubsetsOfLen S.card l, ∀ v, v ∈ S ↔ v ∈ sub
  | [], S, hS => by
    have h0 : S = ∅ := Finset.eq_empty_of_forall_notMem fun v hv ↦ by simpa using hS v hv
    subst h0
    exact ⟨[], List.mem_singleton.mpr rfl, fun v ↦ by simp⟩
  | x :: xs, S, hS => by
    classical
    by_cases hx : x ∈ S
    · have hsub : ∀ v ∈ S.erase x, v ∈ xs := fun v hv ↦ by
        rcases Finset.mem_erase.mp hv with ⟨hne, hvS⟩
        rcases List.mem_cons.mp (hS v hvS) with rfl | hmem
        · exact absurd rfl hne
        · exact hmem
      obtain ⟨sub, hmem, hiff⟩ := exists_mem_listSubsetsOfLen xs (S.erase x) hsub
      have hcard : S.card = (S.erase x).card + 1 := (Finset.card_erase_add_one hx).symm
      rw [hcard]
      refine ⟨x :: sub, List.mem_append_left _ (List.mem_map.mpr ⟨sub, hmem, rfl⟩), fun v ↦ ?_⟩
      rw [List.mem_cons, ← hiff]
      constructor
      · intro hv
        by_cases hvx : v = x
        · exact Or.inl hvx
        · exact Or.inr (Finset.mem_erase.mpr ⟨hvx, hv⟩)
      · rintro (rfl | hv)
        · exact hx
        · exact (Finset.mem_erase.mp hv).2
    · have hsub : ∀ v ∈ S, v ∈ xs := fun v hv ↦ by
        rcases List.mem_cons.mp (hS v hv) with rfl | hmem
        · exact absurd hv hx
        · exact hmem
      obtain ⟨sub, hmem, hiff⟩ := exists_mem_listSubsetsOfLen xs S hsub
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · rw [h0]
        exact ⟨[], List.mem_singleton.mpr rfl, fun v ↦ by
          rw [Finset.card_eq_zero.mp h0]; simp⟩
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        rw [hk]
        exact ⟨sub, List.mem_append_right _ (by simpa [hk] using hmem), hiff⟩

/-- Tail-recursive `ℕ`-valued twice-weight sum of cross-class edges induced by a vertex list
`sub` in `Fin m ⊕ Fin n`. -/
def bipSumList {m n : ℕ} (w : Fin m → Fin n → ℕ) (sub : List (Fin m ⊕ Fin n)) : ℕ :=
  (List.finRange m).foldl (fun acc a ↦
    if sub.elem (Sum.inl a) then
      acc + (List.finRange n).foldl (fun acc2 b ↦
        if sub.elem (Sum.inr b) then acc2 + w a b else acc2) 0
    else acc) 0

private lemma list_foldl_add {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma bipSumList_eq_bipSumNat {m n : ℕ} (w : Fin m → Fin n → ℕ)
    (S : Finset (Fin m ⊕ Fin n)) (sub : List (Fin m ⊕ Fin n))
    (hiff : ∀ v, v ∈ S ↔ v ∈ sub) :
    bipSumList w sub = bipSumNat w S := by
  have hinner : ∀ a : Fin m,
      (List.finRange n).foldl
          (fun acc2 b ↦ if sub.elem (Sum.inr b) then acc2 + w a b else acc2) 0 =
        ∑ b ∈ (Finset.univ : Finset (Fin n)).filter (fun b ↦ Sum.inr b ∈ S), w a b := by
    intro a
    have hfn : (fun acc2 (b : Fin n) ↦ if sub.elem (Sum.inr b) then acc2 + w a b else acc2) =
        (fun acc2 b ↦ acc2 + if sub.elem (Sum.inr b) then w a b else 0) := by
      ext acc2 b
      split_ifs <;> omega
    rw [hfn, list_foldl_add, zero_add, Finset.sum_filter, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun b _ ↦ ?_
    simp only [List.elem_eq_mem, decide_eq_true_eq, ← hiff]
  have houter : (fun acc (a : Fin m) ↦
      if sub.elem (Sum.inl a) then
        acc + (List.finRange n).foldl
          (fun acc2 b ↦ if sub.elem (Sum.inr b) then acc2 + w a b else acc2) 0
      else acc) =
      (fun acc a ↦ acc + if sub.elem (Sum.inl a) then
        ∑ b ∈ (Finset.univ : Finset (Fin n)).filter (fun b ↦ Sum.inr b ∈ S), w a b else 0) := by
    ext acc a
    rw [hinner a]
    split_ifs <;> omega
  rw [bipSumList, houter, list_foldl_add, zero_add, bipSumNat, Finset.sum_filter, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun a _ ↦ ?_
  simp only [List.elem_eq_mem, decide_eq_true_eq, ← hiff]

private lemma forall_powersetCard_of_listSubsets {m n k : ℕ} (w : Fin m → Fin n → ℕ)
    (l : List (Fin m ⊕ Fin n)) (hl : ∀ v : Fin m ⊕ Fin n, v ∈ l)
    (h : (listSubsetsOfLen k l).all
      (fun sub ↦ decide (bipSumList w sub ≤ 2 * (k - 1))) = true) :
    ∀ S ∈ (Finset.univ : Finset (Fin m ⊕ Fin n)).powersetCard k,
      bipSumNat w S ≤ 2 * (k - 1) := by
  intro S hS
  rw [Finset.mem_powersetCard] at hS
  obtain ⟨sub, hmem, hiff⟩ := exists_mem_listSubsetsOfLen l S (fun v _ ↦ hl v)
  rw [hS.2] at hmem
  have hsub := List.all_eq_true.mp h sub hmem
  rw [decide_eq_true_eq, bipSumList_eq_bipSumNat w S sub hiff] at hsub
  exact hsub

private lemma forall_powersetCard_five_of_splitList {m n : ℕ} (w : Fin m → Fin n → ℕ)
    (v₀ : Fin m ⊕ Fin n)
    (hnot : (listSubsetsOfLen 5 ((allBipVerts m n).erase v₀)).all
      (fun sub ↦ decide (bipSumList w sub ≤ 8)) = true)
    (hmem : (listSubsetsOfLen 4 ((allBipVerts m n).erase v₀)).all
      (fun sub ↦ decide (bipSumList w (v₀ :: sub) ≤ 8)) = true) :
    ∀ S ∈ (Finset.univ : Finset (Fin m ⊕ Fin n)).powersetCard 5,
      bipSumNat w S ≤ 8 := by
  intro S hS
  rw [Finset.mem_powersetCard] at hS
  by_cases hv : v₀ ∈ S
  · have herase : ∀ v ∈ S.erase v₀, v ∈ (allBipVerts m n).erase v₀ := fun v hv' ↦ by
      rcases Finset.mem_erase.mp hv' with ⟨hne, _⟩
      exact (List.mem_erase_of_ne hne).mpr (mem_allBipVerts v)
    obtain ⟨sub, hmemSub, hiff⟩ :=
      exists_mem_listSubsetsOfLen ((allBipVerts m n).erase v₀) (S.erase v₀) herase
    have hcard : (S.erase v₀).card = 4 := by rw [Finset.card_erase_of_mem hv, hS.2]
    rw [hcard] at hmemSub
    have hok := List.all_eq_true.mp hmem sub hmemSub
    rw [decide_eq_true_eq] at hok
    have hiff' : ∀ v, v ∈ S ↔ v ∈ v₀ :: sub := fun v ↦ by
      rw [List.mem_cons, ← hiff]
      constructor
      · intro hvS
        by_cases hv0 : v = v₀
        · exact Or.inl hv0
        · exact Or.inr (Finset.mem_erase.mpr ⟨hv0, hvS⟩)
      · rintro (rfl | hv')
        · exact hv
        · exact (Finset.mem_erase.mp hv').2
    rwa [← bipSumList_eq_bipSumNat w S (v₀ :: sub) hiff']
  · have hnotMem : ∀ v ∈ S, v ∈ (allBipVerts m n).erase v₀ := fun v hvS ↦
      (List.mem_erase_of_ne (by rintro rfl; exact hv hvS)).mpr (mem_allBipVerts v)
    obtain ⟨sub, hmemSub, hiff⟩ :=
      exists_mem_listSubsetsOfLen ((allBipVerts m n).erase v₀) S hnotMem
    rw [hS.2] at hmemSub
    have hok := List.all_eq_true.mp hnot sub hmemSub
    rw [decide_eq_true_eq] at hok
    rwa [← bipSumList_eq_bipSumNat w S sub hiff]

private lemma forall_powersetCard_of_or {m n k : ℕ} (w : Fin m → Fin n → ℕ)
    (hk3 : 3 ≤ k) (hkmax : k ≤ Fintype.card (Fin m ⊕ Fin n) - 1)
    (h : m + n ≤ k ∨ (listSubsetsOfLen k (allBipVerts m n)).all
      (fun sub ↦ decide (bipSumList w sub ≤ 2 * (k - 1))) = true) :
    ∀ S ∈ (Finset.univ : Finset (Fin m ⊕ Fin n)).powersetCard k,
      bipSumNat w S ≤ 2 * (k - 1) := by
  have hcard : Fintype.card (Fin m ⊕ Fin n) = m + n := by simp
  rcases h with hge | hok
  · omega
  · exact forall_powersetCard_of_listSubsets w (allBipVerts m n) mem_allBipVerts hok

private lemma isTspLpFeasible_bipMatrix_le_nine {m n : ℕ}
    (hcard : m + n ≤ 9)
    (pairs₂ pairs₁ : List (Fin m × Fin n))
    (hdeg₁ : ∀ a : Fin m, (∑ b : Fin n, bipMatrixTwice pairs₂ pairs₁ a b) ≤ 4)
    (hdeg₂ : ∀ b : Fin n, (∑ a : Fin m, bipMatrixTwice pairs₂ pairs₁ a b) ≤ 4)
    (hsub :
      (m + n ≤ 3 ∨ (listSubsetsOfLen 3 (allBipVerts m n)).all
        (fun sub ↦ decide (bipSumList (bipMatrixTwice pairs₂ pairs₁) sub ≤ 4)) = true) ∧
      (m + n ≤ 4 ∨ (listSubsetsOfLen 4 (allBipVerts m n)).all
        (fun sub ↦ decide (bipSumList (bipMatrixTwice pairs₂ pairs₁) sub ≤ 6)) = true) ∧
      (m + n ≤ 5 ∨ (listSubsetsOfLen 5 (allBipVerts m n)).all
        (fun sub ↦ decide (bipSumList (bipMatrixTwice pairs₂ pairs₁) sub ≤ 8)) = true) ∧
      (m + n ≤ 6 ∨ (listSubsetsOfLen 6 (allBipVerts m n)).all
        (fun sub ↦ decide (bipSumList (bipMatrixTwice pairs₂ pairs₁) sub ≤ 10)) = true) ∧
      (m + n ≤ 7 ∨ (listSubsetsOfLen 7 (allBipVerts m n)).all
        (fun sub ↦ decide (bipSumList (bipMatrixTwice pairs₂ pairs₁) sub ≤ 12)) = true) ∧
      (m + n ≤ 8 ∨ (listSubsetsOfLen 8 (allBipVerts m n)).all
        (fun sub ↦ decide (bipSumList (bipMatrixTwice pairs₂ pairs₁) sub ≤ 14)) = true))
    (hbox : ∀ a : Fin m, ∀ b : Fin n, bipMatrixTwice pairs₂ pairs₁ a b ≤ 2) :
    IsTspLpFeasible (completeBipartiteGraph (Fin m) (Fin n))
      (bipEdgeWeights (bipMatrixTwice pairs₂ pairs₁)) := by
  refine isTspLpFeasible_bipEdgeWeights (bipMatrixTwice pairs₂ pairs₁) hdeg₁ hdeg₂
    (fun k hk3 hkmax ↦ ?_) hbox
  rcases hsub with ⟨h3, h4, h5, h6, h7, h8⟩
  have hcard' : Fintype.card (Fin m ⊕ Fin n) = m + n := by simp
  have hk8 : k ≤ 8 := by omega
  interval_cases k
  · exact forall_powersetCard_of_or _ hk3 hkmax h3
  · exact forall_powersetCard_of_or _ hk3 hkmax h4
  · exact forall_powersetCard_of_or _ hk3 hkmax h5
  · exact forall_powersetCard_of_or _ hk3 hkmax h6
  · exact forall_powersetCard_of_or _ hk3 hkmax h7
  · exact forall_powersetCard_of_or _ hk3 hkmax h8

private lemma sum_fin_three_eq {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n = 3)
    (f : Fin n → M) :
    (∑ i : Fin n, f i) =
      f (Fin.cast hn.symm (0 : Fin 3)) + f (Fin.cast hn.symm (1 : Fin 3)) +
        f (Fin.cast hn.symm (2 : Fin 3)) := by
  subst hn
  rw [Fin.sum_univ_three]
  rfl

private lemma exists_fin_three_iff {n : ℕ} (hn : n = 3) (P : Fin n → Prop) :
    (∃ i : Fin n, P i) ↔
      P (Fin.cast hn.symm (0 : Fin 3)) ∨ P (Fin.cast hn.symm (1 : Fin 3)) ∨
        P (Fin.cast hn.symm (2 : Fin 3)) := by
  subst hn
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

private lemma toothlessHand₁_eq_of_forall {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : Comb V) (hnum : C.numTeeth = 3)
    (B : BipartitePartition G) (S : Finset V)
    (h : ∀ v : V, ((v ∈ C.hand ∧ v ∈ B.class₁) ∧
      ¬ (v ∈ C.tooth (Fin.cast hnum.symm (0 : Fin 3)) ∨
         v ∈ C.tooth (Fin.cast hnum.symm (1 : Fin 3)) ∨
         v ∈ C.tooth (Fin.cast hnum.symm (2 : Fin 3)))) ↔ v ∈ S) :
    toothlessHand₁ C B = S := by
  classical
  ext v
  rw [mem_toothlessHand₁, mem_handClass₁, mem_toothUnion, exists_fin_three_iff hnum]
  exact h v

private lemma toothlessHand₂_eq_of_forall {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : Comb V) (hnum : C.numTeeth = 3)
    (B : BipartitePartition G) (S : Finset V)
    (h : ∀ v : V, ((v ∈ C.hand ∧ v ∈ B.class₂) ∧
      ¬ (v ∈ C.tooth (Fin.cast hnum.symm (0 : Fin 3)) ∨
         v ∈ C.tooth (Fin.cast hnum.symm (1 : Fin 3)) ∨
         v ∈ C.tooth (Fin.cast hnum.symm (2 : Fin 3)))) ↔ v ∈ S) :
    toothlessHand₂ C B = S := by
  classical
  ext v
  rw [mem_toothlessHand₂, mem_handClass₂, mem_toothUnion, exists_fin_three_iff hnum]
  exact h v

/-- Computable twice-weight comb LHS for a 3-tooth comb on `completeBipartiteGraph V₁ V₂`. -/
def bipCombTwiceLhs {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (pairs₂ pairs₁ : List (V₁ × V₂)) (C : Comb (V₁ ⊕ V₂)) (hnum : C.numTeeth = 3) : ℕ :=
  let w := bipMatrixTwice pairs₂ pairs₁
  bipSumNat w C.hand + bipSumNat w (C.tooth (Fin.cast hnum.symm (0 : Fin 3))) +
    bipSumNat w (C.tooth (Fin.cast hnum.symm (1 : Fin 3))) +
    bipSumNat w (C.tooth (Fin.cast hnum.symm (2 : Fin 3)))

/-- Total vertex-incidence cardinality `|H| + |T₀| + |T₁| + |T₂|` of a 3-tooth comb. -/
def bipCombCardSum {V : Type*} [DecidableEq V] (C : Comb V) (hnum : C.numTeeth = 3) : ℕ :=
  C.hand.card + (C.tooth (Fin.cast hnum.symm (0 : Fin 3))).card +
    (C.tooth (Fin.cast hnum.symm (1 : Fin 3))).card +
    (C.tooth (Fin.cast hnum.symm (2 : Fin 3))).card

/-- Computable twice-weight literal comb LHS for a 3-tooth literal comb on
`completeBipartiteGraph V₁ V₂`. -/
def bipLiteralCombTwiceLhs {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (pairs₂ pairs₁ : List (V₁ × V₂)) (C : LiteralComb (V₁ ⊕ V₂)) (hnum : C.numTeeth = 3) : ℕ :=
  let w := bipMatrixTwice pairs₂ pairs₁
  bipSumNat w C.hand + bipSumNat w (C.tooth (Fin.cast hnum.symm (0 : Fin 3))) +
    bipSumNat w (C.tooth (Fin.cast hnum.symm (1 : Fin 3))) +
    bipSumNat w (C.tooth (Fin.cast hnum.symm (2 : Fin 3)))

/-- Total vertex-incidence cardinality `|H| + |T₀| + |T₁| + |T₂|` of a 3-tooth literal comb. -/
def bipLiteralCombCardSum {V : Type*} [DecidableEq V]
    (C : LiteralComb V) (hnum : C.numTeeth = 3) : ℕ :=
  C.hand.card + (C.tooth (Fin.cast hnum.symm (0 : Fin 3))).card +
    (C.tooth (Fin.cast hnum.symm (1 : Fin 3))).card +
    (C.tooth (Fin.cast hnum.symm (2 : Fin 3))).card

private lemma combLhs_three_bipMatrix {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (pairs₂ pairs₁ : List (V₁ × V₂)) (C : Comb (V₁ ⊕ V₂)) (hnum : C.numTeeth = 3) :
    combLhs (completeBipartiteGraph V₁ V₂) C (bipEdgeWeights (bipMatrixTwice pairs₂ pairs₁)) =
      (bipCombTwiceLhs pairs₂ pairs₁ C hnum : ℝ) * (1 / 2) := by
  rw [combLhs_def, sum_fin_three_eq hnum]
  simp_rw [edgeWeightSum_bipEdgeWeights]
  dsimp [bipCombTwiceLhs]
  push_cast
  ring

private lemma combRhs_three {V : Type*} [DecidableEq V] (C : Comb V) (hnum : C.numTeeth = 3) :
    combRhs C = (bipCombCardSum C hnum : ℝ) - 5 := by
  rw [combRhs_def, sum_fin_three_eq hnum]
  have h3 : ((3 * C.numTeeth + 1 : ℕ) : ℝ) / 2 = 5 := by rw [hnum]; norm_num
  rw [h3]
  dsimp [bipCombCardSum]
  push_cast
  ring

private lemma literalCombLhs_three_bipMatrix {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (pairs₂ pairs₁ : List (V₁ × V₂)) (C : LiteralComb (V₁ ⊕ V₂)) (hnum : C.numTeeth = 3) :
    literalCombLhs (completeBipartiteGraph V₁ V₂) C
        (bipEdgeWeights (bipMatrixTwice pairs₂ pairs₁)) =
      (bipLiteralCombTwiceLhs pairs₂ pairs₁ C hnum : ℝ) * (1 / 2) := by
  rw [literalCombLhs_def, sum_fin_three_eq hnum]
  simp_rw [edgeWeightSum_bipEdgeWeights]
  dsimp [bipLiteralCombTwiceLhs]
  push_cast
  ring

private lemma literalCombRhs_three {V : Type*} [DecidableEq V]
    (C : LiteralComb V) (hnum : C.numTeeth = 3) :
    literalCombRhs C = (bipLiteralCombCardSum C hnum : ℝ) - 5 := by
  rw [literalCombRhs_def, sum_fin_three_eq hnum]
  have h3 : ((3 * C.numTeeth + 1 : ℕ) : ℝ) / 2 = 5 := by rw [hnum]; norm_num
  rw [h3]
  dsimp [bipLiteralCombCardSum]
  push_cast
  ring

end Helpers

/-! ### 1. Table 1 sharpness counterexample on $K_{4,4}$ -/

section TableOne

/-- Three-tooth balanced-class Chvátal comb on `Fin 4 ⊕ Fin 4`, with handle `{a, b, c, d}` and
three teeth `{a, e}`, `{b, g, c, f}`, and `{h, d}` (`p = 2, q = 1`). -/
def tableOneComb : Comb (Fin 4 ⊕ Fin 4) where
  hand := {Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1}
  numTeeth := 3
  tooth := fun i ↦ match i with
    | 0 => {Sum.inl 0, Sum.inr 2}
    | 1 => {Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 3}
    | 2 => {Sum.inl 3, Sum.inr 1}
  hand_inter_tooth_nonempty i := by fin_cases i <;> decide
  tooth_sdiff_hand_nonempty i := by fin_cases i <;> decide
  tooth_pairwise_disjoint i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  three_le_numTeeth := by norm_num
  odd_numTeeth := ⟨1, rfl⟩

/-- Weight-`1` edge list for the `K_{4,4}` counterexample in `Fin 4 × Fin 4`:
`{a, e}, {b, c}, {g, f}, {h, d}`. -/
def tableOnePairsTwo : List (Fin 4 × Fin 4) :=
  [(0, 2), (1, 0), (2, 3), (3, 1)]

/-- Weight-`1 / 2` edge list for the `K_{4,4}` counterexample in `Fin 4 × Fin 4`:
`{a, c}, {a, d}, {b, d}, {b, f}, {g, c}`. -/
def tableOnePairsOne : List (Fin 4 × Fin 4) :=
  [(0, 0), (0, 1), (1, 1), (1, 3), (2, 0)]

/-- Edge weights on `completeBipartiteGraph (Fin 4) (Fin 4)`: `1` on
`{a, e}, {b, c}, {f, g}, {d, h}`, `1 / 2` on `{a, c}, {a, d}, {b, d}, {b, f}, {c, g}`, and `0`
otherwise. -/
noncomputable def tableOneWeights : Sym2 (Fin 4 ⊕ Fin 4) → ℝ :=
  bipEdgeWeights (bipMatrixTwice tableOnePairsTwo tableOnePairsOne)

/-- The `K_{4,4}` counterexample edge-weight vector is DFJ TSP LP feasible on
`completeBipartiteGraph (Fin 4) (Fin 4)`. -/
theorem isTspLpFeasible_tableOneWeights :
    IsTspLpFeasible (completeBipartiteGraph (Fin 4) (Fin 4)) tableOneWeights := by
  refine isTspLpFeasible_bipMatrix_le_nine (by decide) _ _ (by decide) (by decide) ?_ (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The `K_{4,4}` counterexample handle weight equals `5 / 2`. -/
theorem edgeWeightSum_tableOne_hand :
    edgeWeightSum (completeBipartiteGraph (Fin 4) (Fin 4)) tableOneWeights tableOneComb.hand =
      5 / 2 := by
  rw [tableOneWeights, edgeWeightSum_bipEdgeWeights]
  have hval : bipSumNat (bipMatrixTwice tableOnePairsTwo tableOnePairsOne) tableOneComb.hand = 5 :=
    by decide
  rw [hval]
  norm_num

/-- The `K_{4,4}` counterexample comb left-hand side equals `15 / 2`. -/
theorem combLhs_tableOne :
    combLhs (completeBipartiteGraph (Fin 4) (Fin 4)) tableOneComb tableOneWeights = 15 / 2 := by
  rw [tableOneWeights, combLhs_three_bipMatrix tableOnePairsTwo tableOnePairsOne tableOneComb rfl]
  have hval : bipCombTwiceLhs tableOnePairsTwo tableOnePairsOne tableOneComb rfl = 15 := by decide
  rw [hval]
  norm_num

/-- The `K_{4,4}` counterexample comb right-hand side equals `7`. -/
theorem combRhs_tableOne : combRhs tableOneComb = 7 := by
  rw [combRhs_three tableOneComb rfl]
  have hcard : bipCombCardSum tableOneComb rfl = 12 := by decide
  rw [hcard]
  norm_num

/-- The `K_{4,4}` DFJ TSP LP feasible vector strictly violates the comb inequality
(`15 / 2 > 7`). -/
theorem not_satisfiesComb_tableOne :
    ¬ SatisfiesComb (completeBipartiteGraph (Fin 4) (Fin 4)) tableOneComb tableOneWeights := by
  rw [satisfiesComb_iff, combLhs_tableOne, combRhs_tableOne]
  norm_num

end TableOne

/-! ### 2. Table 2 sharpness counterexample and literal weight-list erratum on $K_{4,5}$ -/

section TableTwo

/-- Bipartite vertex partition on `completeBipartiteGraph (Fin 4) (Fin 5)`:
`class₁ = {a, b, f, g, h}` (`Sum.inr 0 .. 4`) and `class₂ = {c, d, e, i}` (`Sum.inl 0 .. 3`). -/
def tableTwoPartition : BipartitePartition (completeBipartiteGraph (Fin 4) (Fin 5)) :=
  (BipartitePartition.completeBipartite (Fin 4) (Fin 5)).symm

/-- Three-tooth toothless-handle Chvátal comb on `Fin 4 ⊕ Fin 5`, with handle `{a, b, c, d, e}`
and three teeth `{a, f, c, i}`, `{g, d}`, and `{h, e}`. -/
def tableTwoComb : Comb (Fin 4 ⊕ Fin 5) where
  hand := {Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inl 2}
  numTeeth := 3
  tooth := fun i ↦ match i with
    | 0 => {Sum.inr 0, Sum.inr 2, Sum.inl 0, Sum.inl 3}
    | 1 => {Sum.inr 3, Sum.inl 1}
    | 2 => {Sum.inr 4, Sum.inl 2}
  hand_inter_tooth_nonempty i := by fin_cases i <;> decide
  tooth_sdiff_hand_nonempty i := by fin_cases i <;> decide
  tooth_pairwise_disjoint i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  three_le_numTeeth := by norm_num
  odd_numTeeth := ⟨1, rfl⟩

/-- For `tableTwoComb`, vertex `b` (`Sum.inr 1`) is the unique toothless handle vertex
(`w = 1, y = 0`), whereas vertex `e` (`Sum.inl 2`) belongs to tooth `2`. -/
theorem tableTwo_toothless_counts :
    toothlessHand₁ tableTwoComb tableTwoPartition = {Sum.inr 1} ∧
      toothlessHand₂ tableTwoComb tableTwoPartition = ∅ ∧
      (toothlessHand₁ tableTwoComb tableTwoPartition).card = 1 ∧
      (toothlessHand₂ tableTwoComb tableTwoPartition).card = 0 ∧
      Sum.inl 2 ∈ tableTwoComb.tooth ⟨2, by decide⟩ := by
  have h1 : toothlessHand₁ tableTwoComb tableTwoPartition = {Sum.inr 1} :=
    toothlessHand₁_eq_of_forall tableTwoComb rfl tableTwoPartition {Sum.inr 1} (by
      rw [tableTwoPartition, BipartitePartition.symm_class₁,
        BipartitePartition.completeBipartite_class₂]
      decide)
  have h2 : toothlessHand₂ tableTwoComb tableTwoPartition = ∅ :=
    toothlessHand₂_eq_of_forall tableTwoComb rfl tableTwoPartition ∅ (by
      rw [tableTwoPartition, BipartitePartition.symm_class₂,
        BipartitePartition.completeBipartite_class₁]
      decide)
  refine ⟨h1, h2, ?_, ?_, by decide⟩
  · rw [h1, Finset.card_singleton]
  · rw [h2, Finset.card_empty]

/-- Weight-`1` edge list for the repaired `K_{4,5}` counterexample in `Fin 4 × Fin 5`:
`{e, b}, {c, a}, {i, f}, {d, g}, {e, h}`. -/
def tableTwoPairsTwo : List (Fin 4 × Fin 5) :=
  [(2, 1), (0, 0), (3, 2), (1, 3), (2, 4)]

/-- Verbatim printed weight-`1` edge list in `Fin 4 × Fin 5` omitting `x_{be} = 1`:
`{c, a}, {i, f}, {d, g}, {e, h}`. -/
def tableTwoLiteralPairsTwo : List (Fin 4 × Fin 5) :=
  [(0, 0), (3, 2), (1, 3), (2, 4)]

/-- Weight-`1 / 2` edge list for the `K_{4,5}` counterexample in `Fin 4 × Fin 5`:
`{d, a}, {i, a}, {c, b}, {d, b}, {c, f}`. -/
def tableTwoPairsOne : List (Fin 4 × Fin 5) :=
  [(1, 0), (3, 0), (0, 1), (1, 1), (0, 2)]

/-- Repaired `K_{4,5}` edge-weight vector on `completeBipartiteGraph (Fin 4) (Fin 5)` with
`x_{be} = 1` alongside `x_{ac} = x_{fi} = x_{dg} = x_{eh} = 1` and
`x_{ad} = x_{ai} = x_{bc} = x_{bd} = x_{cf} = 1 / 2`. -/
noncomputable def tableTwoWeights : Sym2 (Fin 4 ⊕ Fin 5) → ℝ :=
  bipEdgeWeights (bipMatrixTwice tableTwoPairsTwo tableTwoPairsOne)

/-- Literal printed `K_{4,5}` edge-weight vector omitting `x_{be} = 1`. -/
noncomputable def tableTwoLiteralWeights : Sym2 (Fin 4 ⊕ Fin 5) → ℝ :=
  bipEdgeWeights (bipMatrixTwice tableTwoLiteralPairsTwo tableTwoPairsOne)

/-- The repaired `K_{4,5}` edge-weight vector is DFJ TSP LP feasible on
`completeBipartiteGraph (Fin 4) (Fin 5)`. -/
theorem isTspLpFeasible_tableTwoWeights :
    IsTspLpFeasible (completeBipartiteGraph (Fin 4) (Fin 5)) tableTwoWeights := by
  refine isTspLpFeasible_bipMatrix_le_nine (by decide) _ _ (by decide) (by decide) ?_ (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The repaired `K_{4,5}` handle weight equals `7 / 2`. -/
theorem edgeWeightSum_tableTwo_hand :
    edgeWeightSum (completeBipartiteGraph (Fin 4) (Fin 5)) tableTwoWeights tableTwoComb.hand =
      7 / 2 := by
  rw [tableTwoWeights, edgeWeightSum_bipEdgeWeights]
  have hval : bipSumNat (bipMatrixTwice tableTwoPairsTwo tableTwoPairsOne) tableTwoComb.hand = 7 :=
    by decide
  rw [hval]
  norm_num

/-- The repaired `K_{4,5}` comb left-hand side equals `17 / 2`. -/
theorem combLhs_tableTwo :
    combLhs (completeBipartiteGraph (Fin 4) (Fin 5)) tableTwoComb tableTwoWeights = 17 / 2 := by
  rw [tableTwoWeights, combLhs_three_bipMatrix tableTwoPairsTwo tableTwoPairsOne tableTwoComb rfl]
  have hval : bipCombTwiceLhs tableTwoPairsTwo tableTwoPairsOne tableTwoComb rfl = 17 := by decide
  rw [hval]
  norm_num

/-- The `K_{4,5}` comb right-hand side equals `8`. -/
theorem combRhs_tableTwo : combRhs tableTwoComb = 8 := by
  rw [combRhs_three tableTwoComb rfl]
  have hcard : bipCombCardSum tableTwoComb rfl = 13 := by decide
  rw [hcard]
  norm_num

/-- The repaired `K_{4,5}` DFJ TSP LP feasible vector strictly violates the comb inequality
(`17 / 2 > 8`). -/
theorem not_satisfiesComb_tableTwo :
    ¬ SatisfiesComb (completeBipartiteGraph (Fin 4) (Fin 5)) tableTwoComb tableTwoWeights := by
  rw [satisfiesComb_iff, combLhs_tableTwo, combRhs_tableTwo]
  norm_num

/-- The literal `K_{4,5}` edge-weight vector omitting `x_{be} = 1` is DFJ TSP LP feasible on
`completeBipartiteGraph (Fin 4) (Fin 5)`. -/
theorem isTspLpFeasible_tableTwoLiteralWeights :
    IsTspLpFeasible (completeBipartiteGraph (Fin 4) (Fin 5)) tableTwoLiteralWeights := by
  refine isTspLpFeasible_bipMatrix_le_nine (by decide) _ _ (by decide) (by decide) ?_ (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Omitting `x_{be} = 1` reduces the `K_{4,5}` handle weight to `5 / 2`. -/
theorem edgeWeightSum_tableTwoLiteral_hand :
    edgeWeightSum (completeBipartiteGraph (Fin 4) (Fin 5)) tableTwoLiteralWeights
      tableTwoComb.hand = 5 / 2 := by
  rw [tableTwoLiteralWeights, edgeWeightSum_bipEdgeWeights]
  have hval :
      bipSumNat (bipMatrixTwice tableTwoLiteralPairsTwo tableTwoPairsOne) tableTwoComb.hand = 5 :=
    by decide
  rw [hval]
  norm_num

/-- Omitting `x_{be} = 1` satisfies the comb inequality (`15 / 2 ≤ 8`). -/
theorem satisfiesComb_tableTwoLiteral :
    SatisfiesComb (completeBipartiteGraph (Fin 4) (Fin 5)) tableTwoComb
      tableTwoLiteralWeights := by
  rw [satisfiesComb_iff, tableTwoLiteralWeights,
    combLhs_three_bipMatrix tableTwoLiteralPairsTwo tableTwoPairsOne tableTwoComb rfl,
    combRhs_tableTwo]
  have hval :
      bipCombTwiceLhs tableTwoLiteralPairsTwo tableTwoPairsOne tableTwoComb rfl = 15 := by decide
  rw [hval]
  norm_num

end TableTwo

/-! ### 3. Section 2 literal comb definition erratum on $K_{3,3}$ -/

section LiteralCombErratum

/-- Literal comb on `Fin 3 ⊕ Fin 3` with handle `{a₀, b₁, b₂}` and three teeth `{a₀}`
(`⊆ hand`), `{b₁, a₁}`, and `{b₂, a₂}`. -/
def literalCombEx : LiteralComb (Fin 3 ⊕ Fin 3) where
  hand := {Sum.inl 0, Sum.inr 1, Sum.inr 2}
  numTeeth := 3
  tooth := fun i ↦ match i with
    | 0 => {Sum.inl 0}
    | 1 => {Sum.inr 1, Sum.inl 1}
    | 2 => {Sum.inr 2, Sum.inl 2}
  hand_inter_tooth_nonempty i := by fin_cases i <;> decide
  tooth_pairwise_disjoint i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  three_le_numTeeth := by norm_num
  odd_numTeeth := ⟨1, rfl⟩

/-- Edge list of the Hamiltonian 6-cycle `a₀ - b₁ - a₁ - b₀ - a₂ - b₂ - a₀` in `Fin 3 × Fin 3`. -/
def literalCombTourPairs : List (Fin 3 × Fin 3) :=
  [(0, 1), (1, 1), (1, 0), (2, 0), (2, 2), (0, 2)]

/-- Characteristic vector of the Hamiltonian 6-cycle `a₀ - b₁ - a₁ - b₀ - a₂ - b₂ - a₀` on
`completeBipartiteGraph (Fin 3) (Fin 3)`. -/
noncomputable def literalCombTourWeights : Sym2 (Fin 3 ⊕ Fin 3) → ℝ :=
  bipEdgeWeights (bipMatrixTwice literalCombTourPairs [])

/-- The Hamiltonian 6-cycle incidence vector is DFJ TSP LP feasible on
`completeBipartiteGraph (Fin 3) (Fin 3)`. -/
theorem isTspLpFeasible_literalCombTourWeights :
    IsTspLpFeasible (completeBipartiteGraph (Fin 3) (Fin 3)) literalCombTourWeights := by
  refine isTspLpFeasible_bipMatrix_le_nine (by decide) _ _ (by decide) (by decide) ?_ (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The literal comb LHS of `literalCombEx` under `literalCombTourWeights` equals `4`. -/
theorem literalCombLhs_literalCombEx :
    literalCombLhs (completeBipartiteGraph (Fin 3) (Fin 3)) literalCombEx
      literalCombTourWeights = 4 := by
  rw [literalCombTourWeights,
    literalCombLhs_three_bipMatrix literalCombTourPairs [] literalCombEx rfl]
  have hval : bipLiteralCombTwiceLhs literalCombTourPairs [] literalCombEx rfl = 8 := by decide
  rw [hval]
  norm_num

/-- The literal comb RHS of `literalCombEx` equals `3`. -/
theorem literalCombRhs_literalCombEx : literalCombRhs literalCombEx = 3 := by
  rw [literalCombRhs_three literalCombEx rfl]
  have hcard : bipLiteralCombCardSum literalCombEx rfl = 8 := by decide
  rw [hcard]
  norm_num

/-- The Hamiltonian 6-cycle incidence vector violates the literal comb inequality for
`literalCombEx` (`4 > 3`), proving that `\mathcal{T}_i \setminus \mathcal{H} \ne \emptyset`
cannot be omitted. -/
theorem not_satisfiesLiteralComb_literalCombEx :
    ¬ SatisfiesLiteralComb (completeBipartiteGraph (Fin 3) (Fin 3)) literalCombEx
      literalCombTourWeights := by
  rw [satisfiesLiteralComb_iff, literalCombLhs_literalCombEx, literalCombRhs_literalCombEx]
  norm_num

end LiteralCombErratum

/-! ### 4. Non-degenerate intended-domain joint-satisfiability witnesses -/

section IntendedDomainWitnesses

/-- Fractional Chvátal comb on `Fin 4 ⊕ Fin 5` with `p = 1, q = 2`, multiple intersections
`s₀ = 1` (`|H¹ ∩ T₀| = 2`), `r₁ = 1` (`|H² ∩ T₁| = 2`), and toothless handle counts `w = 1, y = 0`
achieving sharp equality `1 ≤ 0 + (2 - (1 + 1)) / 2 + 1` in the side condition. -/
def intendedFractionalComb : Comb (Fin 4 ⊕ Fin 5) where
  hand := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2}
  numTeeth := 3
  tooth := fun i ↦ match i with
    | 0 => {Sum.inl 0, Sum.inl 1, Sum.inr 3}
    | 1 => {Sum.inr 0, Sum.inr 1, Sum.inr 4}
    | 2 => {Sum.inr 2, Sum.inl 3}
  hand_inter_tooth_nonempty i := by fin_cases i <;> decide
  tooth_sdiff_hand_nonempty i := by fin_cases i <;> decide
  tooth_pairwise_disjoint i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  three_le_numTeeth := by norm_num
  odd_numTeeth := ⟨1, rfl⟩

/-- Weight-`1` edge list for `intendedFractionalWeights` in `Fin 4 × Fin 5`. -/
def intendedFractionalPairsTwo : List (Fin 4 × Fin 5) :=
  [(1, 0), (1, 1), (3, 2)]

/-- Weight-`1 / 2` edge list for `intendedFractionalWeights` in `Fin 4 × Fin 5`. -/
def intendedFractionalPairsOne : List (Fin 4 × Fin 5) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (2, 0), (2, 1), (2, 2), (2, 4), (3, 3), (3, 4)]

/-- Genuinely fractional edge-weight vector `(1 / 2) C₈ + (1 / 2) C₈'` on
`completeBipartiteGraph (Fin 4) (Fin 5)` with ten `1 / 2`-edges and three `1`-edges. -/
noncomputable def intendedFractionalWeights : Sym2 (Fin 4 ⊕ Fin 5) → ℝ :=
  bipEdgeWeights (bipMatrixTwice intendedFractionalPairsTwo intendedFractionalPairsOne)

/-- `intendedFractionalWeights` assigns genuinely fractional weight `1 / 2` to edge
`s(Sum.inl 0, Sum.inr 0)`. -/
theorem intendedFractionalWeights_half :
    intendedFractionalWeights s(Sum.inl 0, Sum.inr 0) = 1 / 2 := by
  have hval : bipMatrixTwice intendedFractionalPairsTwo intendedFractionalPairsOne 0 0 = 1 := by
    decide
  simp [intendedFractionalWeights, bipEdgeWeights, bipRawWeight, hval]

/-- The fractional edge-weight vector `intendedFractionalWeights` is DFJ TSP LP feasible on
`completeBipartiteGraph (Fin 4) (Fin 5)`. -/
theorem isTspLpFeasible_intendedFractionalWeights :
    IsTspLpFeasible (completeBipartiteGraph (Fin 4) (Fin 5)) intendedFractionalWeights := by
  refine isTspLpFeasible_bipMatrix_le_nine (by decide) _ _ (by decide) (by decide) ?_ (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- `intendedFractionalComb` satisfies all multiple-intersection and side-condition hypotheses
(`p = 1, q = 2, s₀ = 1, r₁ = 1, w = 1, y = 0`, sharp equality `1 ≤ 0 + 0 + 1`). -/
theorem intendedFractionalComb_hypotheses :
    let B := BipartitePartition.completeBipartite (Fin 4) (Fin 5)
    (teethMeeting₁ intendedFractionalComb B).card = 1 ∧
      (teethDisjoint₁ intendedFractionalComb B).card = 2 ∧
      (handClass₁ intendedFractionalComb B ∩
        intendedFractionalComb.tooth ⟨0, by decide⟩).card = 2 ∧
      (handClass₂ intendedFractionalComb B ∩
        intendedFractionalComb.tooth ⟨0, by decide⟩).card = 0 ∧
      (handClass₂ intendedFractionalComb B ∩
        intendedFractionalComb.tooth ⟨1, by decide⟩).card = 2 ∧
      (handClass₂ intendedFractionalComb B ∩
        intendedFractionalComb.tooth ⟨2, by decide⟩).card = 1 ∧
      (toothlessHand₁ intendedFractionalComb B).card = 1 ∧
      (toothlessHand₂ intendedFractionalComb B).card = 0 ∧
      ((toothlessHand₁ intendedFractionalComb B).card : ℝ) ≤
        ((toothlessHand₂ intendedFractionalComb B).card : ℝ) +
          (((teethDisjoint₁ intendedFractionalComb B).card : ℝ) -
            (((teethMeeting₁ intendedFractionalComb B).card : ℝ) + 1)) / 2 +
          ∑ i ∈ teethDisjoint₁ intendedFractionalComb B,
            (((handClass₂ intendedFractionalComb B ∩
              intendedFractionalComb.tooth i).card - 1 : ℕ) : ℝ) := by
  dsimp only
  have hmeet : teethMeeting₁ intendedFractionalComb
      (BipartitePartition.completeBipartite (Fin 4) (Fin 5)) = {⟨0, by decide⟩} := by
    ext i
    rw [mem_teethMeeting₁, handClass₁_def, BipartitePartition.completeBipartite_class₁]
    fin_cases i <;> decide
  have hdisj : teethDisjoint₁ intendedFractionalComb
      (BipartitePartition.completeBipartite (Fin 4) (Fin 5)) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext i
    rw [mem_teethDisjoint₁, handClass₁_def, BipartitePartition.completeBipartite_class₁]
    fin_cases i <;> decide
  have hs0 : (handClass₁ intendedFractionalComb
      (BipartitePartition.completeBipartite (Fin 4) (Fin 5)) ∩
      intendedFractionalComb.tooth ⟨0, by decide⟩).card = 2 := by
    rw [handClass₁_def, BipartitePartition.completeBipartite_class₁]
    decide
  have hr0 : (handClass₂ intendedFractionalComb
      (BipartitePartition.completeBipartite (Fin 4) (Fin 5)) ∩
      intendedFractionalComb.tooth ⟨0, by decide⟩).card = 0 := by
    rw [handClass₂_def, BipartitePartition.completeBipartite_class₂]
    decide
  have hr1 : (handClass₂ intendedFractionalComb
      (BipartitePartition.completeBipartite (Fin 4) (Fin 5)) ∩
      intendedFractionalComb.tooth ⟨1, by decide⟩).card = 2 := by
    rw [handClass₂_def, BipartitePartition.completeBipartite_class₂]
    decide
  have hr2 : (handClass₂ intendedFractionalComb
      (BipartitePartition.completeBipartite (Fin 4) (Fin 5)) ∩
      intendedFractionalComb.tooth ⟨2, by decide⟩).card = 1 := by
    rw [handClass₂_def, BipartitePartition.completeBipartite_class₂]
    decide
  have h1 : toothlessHand₁ intendedFractionalComb
      (BipartitePartition.completeBipartite (Fin 4) (Fin 5)) = {Sum.inl 2} :=
    toothlessHand₁_eq_of_forall intendedFractionalComb rfl _ {Sum.inl 2} (by
      rw [BipartitePartition.completeBipartite_class₁]
      decide)
  have h2 : toothlessHand₂ intendedFractionalComb
      (BipartitePartition.completeBipartite (Fin 4) (Fin 5)) = ∅ :=
    toothlessHand₂_eq_of_forall intendedFractionalComb rfl _ ∅ (by
      rw [BipartitePartition.completeBipartite_class₂]
      decide)
  have hw : (toothlessHand₁ intendedFractionalComb
      (BipartitePartition.completeBipartite (Fin 4) (Fin 5))).card = 1 := by
    rw [h1, Finset.card_singleton]
  have hy : (toothlessHand₂ intendedFractionalComb
      (BipartitePartition.completeBipartite (Fin 4) (Fin 5))).card = 0 := by
    rw [h2, Finset.card_empty]
  have hp : (teethMeeting₁ intendedFractionalComb
      (BipartitePartition.completeBipartite (Fin 4) (Fin 5))).card = 1 := by
    rw [hmeet]; decide
  have hq : (teethDisjoint₁ intendedFractionalComb
      (BipartitePartition.completeBipartite (Fin 4) (Fin 5))).card = 2 := by
    rw [hdisj]; decide
  refine ⟨hp, hq, hs0, hr0, hr1, hr2, hw, hy, ?_⟩
  rw [hp, hq, hw, hy, hdisj, Finset.sum_pair (by decide), hr1, hr2]
  norm_num

/-- `intendedFractionalWeights` satisfies the comb inequality for `intendedFractionalComb`
(`13 / 2 ≤ 9`). -/
theorem satisfiesComb_intendedFractionalWeights :
    SatisfiesComb (completeBipartiteGraph (Fin 4) (Fin 5)) intendedFractionalComb
      intendedFractionalWeights := by
  rw [satisfiesComb_iff, intendedFractionalWeights,
    combLhs_three_bipMatrix intendedFractionalPairsTwo intendedFractionalPairsOne
      intendedFractionalComb rfl,
    combRhs_three intendedFractionalComb rfl]
  have hval : bipCombTwiceLhs intendedFractionalPairsTwo intendedFractionalPairsOne
      intendedFractionalComb rfl = 13 := by decide
  have hcard : bipCombCardSum intendedFractionalComb rfl = 14 := by decide
  rw [hval, hcard]
  norm_num

/-- Full 10-vertex fractional Chvátal comb on `Fin 5 ⊕ Fin 5` (`K_{5,5}`) realizing all
nontrivial parameters simultaneously: `p = 1, q = 2`, `s₀ = 1`, `r₁ = 1`, `w = 1`, and `y = 1`
(`1 ≤ 1 + (2 - (1 + 1)) / 2 + 1 = 2`). -/
def intendedFractionalCombFull : Comb (Fin 5 ⊕ Fin 5) where
  hand := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3}
  numTeeth := 3
  tooth := fun i ↦ match i with
    | 0 => {Sum.inl 0, Sum.inl 1, Sum.inr 4}
    | 1 => {Sum.inr 0, Sum.inr 1, Sum.inl 3}
    | 2 => {Sum.inr 2, Sum.inl 4}
  hand_inter_tooth_nonempty i := by fin_cases i <;> decide
  tooth_sdiff_hand_nonempty i := by fin_cases i <;> decide
  tooth_pairwise_disjoint i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  three_le_numTeeth := by norm_num
  odd_numTeeth := ⟨1, rfl⟩

/-- Weight-`1` edge list for `intendedFractionalWeightsFull` in `Fin 5 × Fin 5`. -/
def intendedFractionalFullPairsTwo : List (Fin 5 × Fin 5) :=
  [(1, 0), (1, 1), (3, 2), (3, 3), (4, 4), (0, 4)]

/-- Weight-`1 / 2` edge list for `intendedFractionalWeightsFull` in `Fin 5 × Fin 5`. -/
def intendedFractionalFullPairsOne : List (Fin 5 × Fin 5) :=
  [(0, 0), (0, 1), (2, 0), (2, 1), (2, 2), (2, 3), (4, 2), (4, 3)]

/-- Genuinely fractional edge-weight vector `(1 / 2) C₁₀ + (1 / 2) C₁₀'` on
`completeBipartiteGraph (Fin 5) (Fin 5)` with eight `1 / 2`-edges and six `1`-edges. -/
noncomputable def intendedFractionalWeightsFull : Sym2 (Fin 5 ⊕ Fin 5) → ℝ :=
  bipEdgeWeights (bipMatrixTwice intendedFractionalFullPairsTwo intendedFractionalFullPairsOne)

/-- `intendedFractionalWeightsFull` assigns genuinely fractional weight `1 / 2` to edge
`s(Sum.inl 0, Sum.inr 0)`. -/
theorem intendedFractionalWeightsFull_half :
    intendedFractionalWeightsFull s(Sum.inl 0, Sum.inr 0) = 1 / 2 := by
  have hval :
      bipMatrixTwice intendedFractionalFullPairsTwo intendedFractionalFullPairsOne 0 0 = 1 := by
    decide
  simp [intendedFractionalWeightsFull, bipEdgeWeights, bipRawWeight, hval]

/-- The 10-vertex fractional edge-weight vector `intendedFractionalWeightsFull` is DFJ TSP LP
feasible on `completeBipartiteGraph (Fin 5) (Fin 5)`. -/
theorem isTspLpFeasible_intendedFractionalWeightsFull :
    IsTspLpFeasible (completeBipartiteGraph (Fin 5) (Fin 5)) intendedFractionalWeightsFull := by
  refine isTspLpFeasible_bipEdgeWeights _ (by decide) (by decide) (fun k hk3 hkmax ↦ ?_)
    (by decide)
  have : Fintype.card (Fin 5 ⊕ Fin 5) = 10 := by decide
  have hk9 : k ≤ 9 := by omega
  interval_cases k
  · exact forall_powersetCard_of_listSubsets _ (allBipVerts 5 5) mem_allBipVerts (by decide)
  · exact forall_powersetCard_of_listSubsets _ (allBipVerts 5 5) mem_allBipVerts (by decide)
  · refine forall_powersetCard_five_of_splitList _ (Sum.inl 0) (by decide) (by decide)
  · exact forall_powersetCard_of_listSubsets _ (allBipVerts 5 5) mem_allBipVerts (by decide)
  · exact forall_powersetCard_of_listSubsets _ (allBipVerts 5 5) mem_allBipVerts (by decide)
  · exact forall_powersetCard_of_listSubsets _ (allBipVerts 5 5) mem_allBipVerts (by decide)
  · exact forall_powersetCard_of_listSubsets _ (allBipVerts 5 5) mem_allBipVerts (by decide)

/-- `intendedFractionalCombFull` satisfies all intersection and side-condition hypotheses for the
multiple-intersection theorem (`p = 1, q = 2, s₀ = 1, r₁ = 1, w = 1, y = 1`, strict inequality
`1 ≤ 1 + 0 + 1`). -/
theorem intendedFractionalCombFull_hypotheses :
    let B := BipartitePartition.completeBipartite (Fin 5) (Fin 5)
    (teethMeeting₁ intendedFractionalCombFull B).card = 1 ∧
      (teethDisjoint₁ intendedFractionalCombFull B).card = 2 ∧
      (handClass₁ intendedFractionalCombFull B ∩
        intendedFractionalCombFull.tooth ⟨0, by decide⟩).card = 2 ∧
      (handClass₂ intendedFractionalCombFull B ∩
        intendedFractionalCombFull.tooth ⟨0, by decide⟩).card = 0 ∧
      (handClass₂ intendedFractionalCombFull B ∩
        intendedFractionalCombFull.tooth ⟨1, by decide⟩).card = 2 ∧
      (handClass₂ intendedFractionalCombFull B ∩
        intendedFractionalCombFull.tooth ⟨2, by decide⟩).card = 1 ∧
      (toothlessHand₁ intendedFractionalCombFull B).card = 1 ∧
      (toothlessHand₂ intendedFractionalCombFull B).card = 1 ∧
      ((toothlessHand₁ intendedFractionalCombFull B).card : ℝ) ≤
        ((toothlessHand₂ intendedFractionalCombFull B).card : ℝ) +
          (((teethDisjoint₁ intendedFractionalCombFull B).card : ℝ) -
            (((teethMeeting₁ intendedFractionalCombFull B).card : ℝ) + 1)) / 2 +
          ∑ i ∈ teethDisjoint₁ intendedFractionalCombFull B,
            (((handClass₂ intendedFractionalCombFull B ∩
              intendedFractionalCombFull.tooth i).card - 1 : ℕ) : ℝ) := by
  dsimp only
  have hmeet : teethMeeting₁ intendedFractionalCombFull
      (BipartitePartition.completeBipartite (Fin 5) (Fin 5)) = {⟨0, by decide⟩} := by
    ext i
    rw [mem_teethMeeting₁, handClass₁_def, BipartitePartition.completeBipartite_class₁]
    fin_cases i <;> decide
  have hdisj : teethDisjoint₁ intendedFractionalCombFull
      (BipartitePartition.completeBipartite (Fin 5) (Fin 5)) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext i
    rw [mem_teethDisjoint₁, handClass₁_def, BipartitePartition.completeBipartite_class₁]
    fin_cases i <;> decide
  have hs0 : (handClass₁ intendedFractionalCombFull
      (BipartitePartition.completeBipartite (Fin 5) (Fin 5)) ∩
      intendedFractionalCombFull.tooth ⟨0, by decide⟩).card = 2 := by
    rw [handClass₁_def, BipartitePartition.completeBipartite_class₁]
    decide
  have hr0 : (handClass₂ intendedFractionalCombFull
      (BipartitePartition.completeBipartite (Fin 5) (Fin 5)) ∩
      intendedFractionalCombFull.tooth ⟨0, by decide⟩).card = 0 := by
    rw [handClass₂_def, BipartitePartition.completeBipartite_class₂]
    decide
  have hr1 : (handClass₂ intendedFractionalCombFull
      (BipartitePartition.completeBipartite (Fin 5) (Fin 5)) ∩
      intendedFractionalCombFull.tooth ⟨1, by decide⟩).card = 2 := by
    rw [handClass₂_def, BipartitePartition.completeBipartite_class₂]
    decide
  have hr2 : (handClass₂ intendedFractionalCombFull
      (BipartitePartition.completeBipartite (Fin 5) (Fin 5)) ∩
      intendedFractionalCombFull.tooth ⟨2, by decide⟩).card = 1 := by
    rw [handClass₂_def, BipartitePartition.completeBipartite_class₂]
    decide
  have h1 : toothlessHand₁ intendedFractionalCombFull
      (BipartitePartition.completeBipartite (Fin 5) (Fin 5)) = {Sum.inl 2} :=
    toothlessHand₁_eq_of_forall intendedFractionalCombFull rfl _ {Sum.inl 2} (by
      rw [BipartitePartition.completeBipartite_class₁]
      decide)
  have h2 : toothlessHand₂ intendedFractionalCombFull
      (BipartitePartition.completeBipartite (Fin 5) (Fin 5)) = {Sum.inr 3} :=
    toothlessHand₂_eq_of_forall intendedFractionalCombFull rfl _ {Sum.inr 3} (by
      rw [BipartitePartition.completeBipartite_class₂]
      decide)
  have hw : (toothlessHand₁ intendedFractionalCombFull
      (BipartitePartition.completeBipartite (Fin 5) (Fin 5))).card = 1 := by
    rw [h1, Finset.card_singleton]
  have hy : (toothlessHand₂ intendedFractionalCombFull
      (BipartitePartition.completeBipartite (Fin 5) (Fin 5))).card = 1 := by
    rw [h2, Finset.card_singleton]
  have hp : (teethMeeting₁ intendedFractionalCombFull
      (BipartitePartition.completeBipartite (Fin 5) (Fin 5))).card = 1 := by
    rw [hmeet]; decide
  have hq : (teethDisjoint₁ intendedFractionalCombFull
      (BipartitePartition.completeBipartite (Fin 5) (Fin 5))).card = 2 := by
    rw [hdisj]; decide
  refine ⟨hp, hq, hs0, hr0, hr1, hr2, hw, hy, ?_⟩
  rw [hp, hq, hw, hy, hdisj, Finset.sum_pair (by decide), hr1, hr2]
  norm_num

/-- `intendedFractionalWeightsFull` satisfies the comb inequality for `intendedFractionalCombFull`
(`13 / 2 ≤ 10`). -/
theorem satisfiesComb_intendedFractionalWeightsFull :
    SatisfiesComb (completeBipartiteGraph (Fin 5) (Fin 5)) intendedFractionalCombFull
      intendedFractionalWeightsFull := by
  rw [satisfiesComb_iff, intendedFractionalWeightsFull,
    combLhs_three_bipMatrix intendedFractionalFullPairsTwo intendedFractionalFullPairsOne
      intendedFractionalCombFull rfl,
    combRhs_three intendedFractionalCombFull rfl]
  have hval : bipCombTwiceLhs intendedFractionalFullPairsTwo intendedFractionalFullPairsOne
      intendedFractionalCombFull rfl = 13 := by decide
  have hcard : bipCombCardSum intendedFractionalCombFull rfl = 15 := by decide
  rw [hval, hcard]
  norm_num

end IntendedDomainWitnesses

end Papers.arxiv_1703_10821
