module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bahman Ahmadi, M.H. Shirdareh Haghighi,
   Ahmad Mokhtar, "Perfect quantum state transfer on the Johnson scheme", arXiv:1710.09096v2,
   https://arxiv.org/abs/1710.09096v2, DOI: https://doi.org/10.1016/j.laa.2019.09.021. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.JohnsonScheme
public import Mathlib.LinearAlgebra.Matrix.Permutation

import PaperLib.Combinatorics.SpectralGraph.SchemeStateTransfer

/-!
# Perfect State Transfer on Unions of Classes in the Johnson Scheme

Formalization of Section 4 ("PST on Sums of the Classes") of Bahman Ahmadi, M. H. Shirdareh
Haghighi, and Ahmad Mokhtar, *Perfect quantum state transfer on the Johnson scheme*
(`arXiv:1710.09096v2`, `main.tex`, lines 515--605). We analyze perfect state transfer (PST) on
arbitrary and finite unions of generalized Johnson graphs $J(V, k, i)$ on $k$-element subsets
`{s : Finset V // s.card = k}`.

## Main declarations

* **Decidable union adjacency** (`Papers.arxiv_1710_09096`):
  `sup_generalizedJohnsonGraph_adj`, `instDecidableRelSupGeneralizedJohnsonGraphAdj`.
* **Complement, monogamy, automorphisms & complete graphs**:
  `hasPerfectStateTransferAt_compl_of_regular`,
  `not_source_eq_target_of_pst_pathGraph_two`,
  `not_forall_source_eq_of_hasPerfectStateTransfer`,
  `target_eq_of_hasPerfectStateTransfer`,
  `not_hasPerfectStateTransfer_of_aut_fix_move`,
  `not_hasPerfectStateTransfer_completeGraph_of_two_lt`.
* **Complementarity of PST partners & middle-slice necessity**:
  `val_eq_sdiff_univ_of_hasPerfectStateTransfer_iSup`,
  `val_eq_sdiff_univ_of_hasPerfectStateTransfer_sup`,
  `val_eq_sdiff_univ_of_hasPerfectStateTransfer_generalizedJohnsonGraph`,
  `card_eq_two_mul_of_hasPerfectStateTransfer_iSup`,
  `card_eq_two_mul_of_hasPerfectStateTransfer_sup`,
  `card_eq_two_mul_of_hasPerfectStateTransfer_generalizedJohnsonGraph`.
* **PST on the complement of the middle-slice Kneser graph & $J(6, 3)$ witness**:
  `three_le_of_four_dvd_centralBinom`,
  `sup_Icc_generalizedJohnsonGraph_eq_compl_kneserGraph`,
  `hasPerfectStateTransferAt_sup_Icc_generalizedJohnsonGraph`,
  `hasPerfectStateTransferAt_sup_fin_six_three`.
* **Fixed-point-free involution transition matrix on class unions**:
  `card_eq_two_mul_and_exists_permMatrix_of_sup_pstAt`.

## Source correspondence

`main.tex` (`arXiv:1710.09096v2`, Section 4, lines 515--605):
* Proposition 4.1: `hasPerfectStateTransferAt_compl_of_regular`.
* Proposition 4.2: `not_source_eq_target_of_pst_pathGraph_two` and
  `not_forall_source_eq_of_hasPerfectStateTransfer` (disproofs of the literal statement), paired
  with `target_eq_of_hasPerfectStateTransfer` (sharp repaired monogamy theorem).
* Proposition 4.3: `not_hasPerfectStateTransfer_of_aut_fix_move`.
* Corollary 4.4: `not_hasPerfectStateTransfer_completeGraph_of_two_lt`.
* Lemma 4.5: `val_eq_sdiff_univ_of_hasPerfectStateTransfer_iSup`,
  `val_eq_sdiff_univ_of_hasPerfectStateTransfer_sup`, and
  `val_eq_sdiff_univ_of_hasPerfectStateTransfer_generalizedJohnsonGraph`.
* Corollary 4.6: `card_eq_two_mul_of_hasPerfectStateTransfer_iSup`,
  `card_eq_two_mul_of_hasPerfectStateTransfer_sup`, and
  `card_eq_two_mul_of_hasPerfectStateTransfer_generalizedJohnsonGraph`.
* Corollary 4.7 and lines 588--589: `three_le_of_four_dvd_centralBinom`,
  `sup_Icc_generalizedJohnsonGraph_eq_compl_kneserGraph`,
  `hasPerfectStateTransferAt_sup_Icc_generalizedJohnsonGraph`, and
  `hasPerfectStateTransferAt_sup_fin_six_three`.
* Lemma 4.8: `card_eq_two_mul_and_exists_permMatrix_of_sup_pstAt`.

## Formalization Notes

In `main.tex` (`arXiv:1710.09096v2`, Proposition 4.2, line 530), Kay's monogamy theorem is
stated with a typographical slip in the conclusion: "If there is PST in a graph $X$ from $u$ to
$v$ and also from $u$ to $w$, then $u = w$." Taking $w = v$ refutes $u = w$ on every graph admitting
PST (since PST between $u$ and $v$ requires $u \neq v$), as witnessed on $P_2$ in
`not_source_eq_target_of_pst_pathGraph_two` and `not_forall_source_eq_of_hasPerfectStateTransfer`.
The intended conclusion $v = w$ (used in the proof of Proposition 4.3 on line 544) is
formalized in `target_eq_of_hasPerfectStateTransfer`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_1710_09096

/-! ### 1. Decidable Adjacency for Finite Unions of Generalized Johnson Graphs -/

/-- Adjacency characterization of a finite union
`S.sup (SimpleGraph.generalizedJohnsonGraph V k)` via intersection cardinality in `S`. -/
@[scoped simp]
theorem sup_generalizedJohnsonGraph_adj {V : Type*} [DecidableEq V] {k : ℕ} {S : Finset ℕ}
    (s t : {s : Finset V // s.card = k}) :
    (S.sup (SimpleGraph.generalizedJohnsonGraph V k)).Adj s t ↔
      s ≠ t ∧ (s.1 ∩ t.1).card ∈ S := by
  rw [Finset.sup_eq_iSup]
  simp only [SimpleGraph.iSup_adj, SimpleGraph.generalizedJohnsonGraph_adj]
  exact ⟨fun ⟨i, hi, hne, hcard⟩ ↦ ⟨hne, hcard.symm ▸ hi⟩,
    fun ⟨hne, hmem⟩ ↦ ⟨(s.1 ∩ t.1).card, hmem, hne, rfl⟩⟩

/-- Scoped decidable adjacency for a finite union `S.sup (SimpleGraph.generalizedJohnsonGraph V k)`
of generalized Johnson graphs when `[DecidableEq V]`. -/
scoped instance instDecidableRelSupGeneralizedJohnsonGraphAdj {V : Type*} [DecidableEq V] (k : ℕ)
    (S : Finset ℕ) : DecidableRel (S.sup (SimpleGraph.generalizedJohnsonGraph V k)).Adj :=
  fun s t ↦ decidable_of_iff (s ≠ t ∧ (s.1 ∩ t.1).card ∈ S)
    (sup_generalizedJohnsonGraph_adj s t).symm

/-! ### 2. Complement Transfer, Monogamy, Automorphisms, and Complete Graphs -/

/-- If a `d`-regular finite simple graph `X` admits perfect state transfer from `u` to `v` at time
`τ` and `τ` is an integer multiple of `2 * Real.pi / Fintype.card V`, then the complement graph
`Xᶜ` also admits perfect state transfer from `u` to `v` at time `τ`. -/
theorem hasPerfectStateTransferAt_compl_of_regular {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] [DecidableRel Xᶜ.Adj] {d : ℕ} {u v : V} {τ : ℝ}
    (hreg : X.IsRegularOfDegree d) (hpst : X.HasPerfectStateTransferAt u v τ)
    (hτ : ∃ m : ℤ, τ = (m : ℝ) * (2 * Real.pi / (Fintype.card V : ℝ))) :
    (Xᶜ).HasPerfectStateTransferAt u v τ :=
  hpst.compl_of_isRegularOfDegree_of_eq_mul_div hreg hτ

/-- Concrete counterexample on `SimpleGraph.pathGraph 2` showing that perfect state transfer from
`0` to `1` and from `0` to `1` occurs with `(0 : Fin 2) ≠ 1`, refuting the literal `u = w`
conclusion. -/
theorem not_source_eq_target_of_pst_pathGraph_two :
    (SimpleGraph.pathGraph 2).HasPerfectStateTransfer 0 1 ∧
      (SimpleGraph.pathGraph 2).HasPerfectStateTransfer 0 1 ∧ (0 : Fin 2) ≠ (1 : Fin 2) :=
  ⟨SimpleGraph.hasPerfectStateTransfer_pathGraph_two,
    SimpleGraph.hasPerfectStateTransfer_pathGraph_two, by decide⟩

/-- Negation of the literal universal claim that perfect state transfer from `u` to `v` and from
`u` to `w` implies `u = w`. -/
theorem not_forall_source_eq_of_hasPerfectStateTransfer :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (X : SimpleGraph V) [DecidableRel X.Adj]
      (u v w : V), X.HasPerfectStateTransfer u v → X.HasPerfectStateTransfer u w → u = w) := by
  intro hall
  obtain ⟨h01, _, hne⟩ := not_source_eq_target_of_pst_pathGraph_two
  exact hne (hall (Fin 2) (SimpleGraph.pathGraph 2) 0 1 1 h01 h01)

/-- Kay's monogamy theorem: if a finite simple graph `X` admits perfect state transfer from `u` to
`v` and from `u` to `w`, then `v = w`. -/
theorem target_eq_of_hasPerfectStateTransfer {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {u v w : V}
    (huv : X.HasPerfectStateTransfer u v) (huw : X.HasPerfectStateTransfer u w) : v = w :=
  huv.eq_of_left huw

/-- If a finite simple graph `X` admits a graph automorphism `σ : X ≃g X` fixing `u` and moving
`v`, then `X` does not admit perfect state transfer between `u` and `v`. -/
theorem not_hasPerfectStateTransfer_of_aut_fix_move {V : Type*} [Fintype V] [DecidableEq V]
    {X : SimpleGraph V} [DecidableRel X.Adj] {u v : V} (σ : X ≃g X) (hu : σ u = u)
    (hv : σ v ≠ v) : ¬ X.HasPerfectStateTransfer u v :=
  fun hpst ↦ hv (hpst.aut_eq_of_eq σ hu)

/-- On more than two vertices (`2 < Fintype.card V`), the complete graph `⊤ : SimpleGraph V`
admits no perfect state transfer between any pair of vertices `u` and `v`. -/
theorem not_hasPerfectStateTransfer_completeGraph_of_two_lt {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] {u v : V} (hcard : 2 < Fintype.card V) :
    ¬ (⊤ : SimpleGraph V).HasPerfectStateTransfer u v :=
  SimpleGraph.not_hasPerfectStateTransfer_top_of_three_le_card (by omega) u v

/-! ### 3. Complementarity of PST Partners and Middle-Slice Necessity (`|V| = 2k`) -/

private lemma map_swap_eq_self_of_mem_iff {V : Type*} [DecidableEq V] {s : Finset V} {x y : V}
    (hxy : x ∈ s ↔ y ∈ s) :
    s.map (Equiv.swap x y).toEmbedding = s := by
  ext z
  simp only [Finset.mem_map_equiv, Equiv.symm_swap]
  by_cases hzx : z = x
  · subst hzx; simpa [Equiv.swap_apply_left] using hxy.symm
  · by_cases hzy : z = y
    · subst hzy; simpa [Equiv.swap_apply_right] using hxy
    · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]

private lemma val_eq_sdiff_univ_of_hasPerfectStateTransfer_of_perm_aut {V : Type*} [Fintype V]
    [DecidableEq V] {k : ℕ} {G : SimpleGraph {s : Finset V // s.card = k}} [DecidableRel G.Adj]
    (haut : ∀ π : Equiv.Perm V, ∃ φ : G ≃g G, ∀ s, (φ s).1 = s.1.map π.toEmbedding)
    {A B : {s : Finset V // s.card = k}} (hpst : G.HasPerfectStateTransfer A B) :
    B.1 = Finset.univ \ A.1 := by
  obtain ⟨τ, hτ⟩ := (G.hasPerfectStateTransfer_def A B).mp hpst
  obtain ⟨hAB, -⟩ := (G.hasPerfectStateTransferAt_def A B τ).mp hτ
  by_contra hne
  have hex_swap : ∃ x y : V, (x ∈ A.1 ↔ y ∈ A.1) ∧ x ∈ B.1 ∧ y ∉ B.1 := by
    by_cases hinter : (A.1 ∩ B.1).Nonempty
    · obtain ⟨x, hx⟩ := hinter
      obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
      have hnsub : ¬ A.1 ⊆ B.1 := fun hsub ↦
        hAB (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [A.2, B.2])))
      obtain ⟨x', hx'A, hx'B⟩ := Finset.not_subset.mp hnsub
      exact ⟨x, x', by simp [hxA, hx'A], hxB, hx'B⟩
    · rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hinter
      have hsub : B.1 ⊆ Finset.univ \ A.1 :=
        Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hinter.symm⟩
      have hnsub : ¬ Finset.univ \ A.1 ⊆ B.1 := fun hsup ↦
        hne (Finset.Subset.antisymm hsub hsup)
      obtain ⟨y', hy'sdiff, hy'B⟩ := Finset.not_subset.mp hnsub
      have hy'A : y' ∉ A.1 := (Finset.mem_sdiff.mp hy'sdiff).2
      have hB_nonempty : B.1.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hB0
        have hk0 : k = 0 := by rw [← B.2, hB0, Finset.card_empty]
        exact hAB (Subtype.ext ((Finset.card_eq_zero.mp (A.2.trans hk0)).trans hB0.symm))
      obtain ⟨y, hyB⟩ := hB_nonempty
      have hyA : y ∉ A.1 := Finset.disjoint_right.mp hinter hyB
      exact ⟨y, y', by simp [hyA, hy'A], hyB, hy'B⟩
  obtain ⟨x, y, hAxy, hxB, hyB⟩ := hex_swap
  obtain ⟨φ, hφ⟩ := haut (Equiv.swap x y)
  have hφA : φ A = A := Subtype.ext ((hφ A).trans (map_swap_eq_self_of_mem_iff hAxy))
  have hφB : φ B ≠ B := by
    intro hfixB
    have hy_mem : y ∈ (φ B).1 := by
      rw [hφ B, Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_right]
      exact hxB
    rw [hfixB] at hy_mem
    exact hyB hy_mem
  exact not_hasPerfectStateTransfer_of_aut_fix_move φ hφA hφB hpst

/-- If an indexed union `⨆ i ∈ S, SimpleGraph.generalizedJohnsonGraph V k i` of generalized Johnson
graphs admits perfect state transfer between `A` and `B`, then `B.1 = Finset.univ \ A.1`. -/
theorem val_eq_sdiff_univ_of_hasPerfectStateTransfer_iSup {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (S : Set ℕ) [DecidableRel (⨆ i ∈ S, SimpleGraph.generalizedJohnsonGraph V k i).Adj]
    {A B : {s : Finset V // s.card = k}}
    (hpst : (⨆ i ∈ S, SimpleGraph.generalizedJohnsonGraph V k i).HasPerfectStateTransfer A B) :
    B.1 = Finset.univ \ A.1 :=
  val_eq_sdiff_univ_of_hasPerfectStateTransfer_of_perm_aut
    (fun π ↦ ⟨SimpleGraph.iSupGeneralizedJohnsonGraphIso π k S,
      SimpleGraph.iSupGeneralizedJohnsonGraphIso_apply_val π k S⟩) hpst

/-- If a finite union `S.sup (SimpleGraph.generalizedJohnsonGraph V k)` of generalized Johnson
graphs admits perfect state transfer between `A` and `B`, then `B.1 = Finset.univ \ A.1`. -/
theorem val_eq_sdiff_univ_of_hasPerfectStateTransfer_sup {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} {S : Finset ℕ} {A B : {s : Finset V // s.card = k}}
    (hpst : (S.sup (SimpleGraph.generalizedJohnsonGraph V k)).HasPerfectStateTransfer A B) :
    B.1 = Finset.univ \ A.1 :=
  val_eq_sdiff_univ_of_hasPerfectStateTransfer_of_perm_aut
    (fun π ↦ ⟨SimpleGraph.supGeneralizedJohnsonGraphIso π k S,
      SimpleGraph.supGeneralizedJohnsonGraphIso_apply_val π k S⟩) hpst

/-- If a single generalized Johnson graph `SimpleGraph.generalizedJohnsonGraph V k i` admits
perfect state transfer between `A` and `B`, then `B.1 = Finset.univ \ A.1`. -/
theorem val_eq_sdiff_univ_of_hasPerfectStateTransfer_generalizedJohnsonGraph {V : Type*}
    [Fintype V] [DecidableEq V] {k i : ℕ} {A B : {s : Finset V // s.card = k}}
    (hpst : (SimpleGraph.generalizedJohnsonGraph V k i).HasPerfectStateTransfer A B) :
    B.1 = Finset.univ \ A.1 :=
  val_eq_sdiff_univ_of_hasPerfectStateTransfer_of_perm_aut
    (fun π ↦ ⟨SimpleGraph.generalizedJohnsonGraphIso π k i,
      SimpleGraph.generalizedJohnsonGraphIso_apply_val π k i⟩) hpst

private lemma card_eq_two_mul_of_val_eq_sdiff_univ {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {A B : {s : Finset V // s.card = k}} (hB : B.1 = Finset.univ \ A.1) :
    Fintype.card V = 2 * k := by
  have hle : k ≤ Fintype.card V := A.2 ▸ A.1.card_le_univ
  have hcard := congrArg Finset.card hB
  rw [B.2, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, A.2] at hcard
  omega

/-- If an indexed union `⨆ i ∈ S, SimpleGraph.generalizedJohnsonGraph V k i` admits perfect state
transfer between `A` and `B`, then `Fintype.card V = 2 * k`. -/
theorem card_eq_two_mul_of_hasPerfectStateTransfer_iSup {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (S : Set ℕ) [DecidableRel (⨆ i ∈ S, SimpleGraph.generalizedJohnsonGraph V k i).Adj]
    {A B : {s : Finset V // s.card = k}}
    (hpst : (⨆ i ∈ S, SimpleGraph.generalizedJohnsonGraph V k i).HasPerfectStateTransfer A B) :
    Fintype.card V = 2 * k :=
  card_eq_two_mul_of_val_eq_sdiff_univ (val_eq_sdiff_univ_of_hasPerfectStateTransfer_iSup S hpst)

/-- If a finite union `S.sup (SimpleGraph.generalizedJohnsonGraph V k)` admits perfect state
transfer between `A` and `B`, then `Fintype.card V = 2 * k`. -/
theorem card_eq_two_mul_of_hasPerfectStateTransfer_sup {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} {S : Finset ℕ} {A B : {s : Finset V // s.card = k}}
    (hpst : (S.sup (SimpleGraph.generalizedJohnsonGraph V k)).HasPerfectStateTransfer A B) :
    Fintype.card V = 2 * k :=
  card_eq_two_mul_of_val_eq_sdiff_univ (val_eq_sdiff_univ_of_hasPerfectStateTransfer_sup hpst)

/-- If `SimpleGraph.generalizedJohnsonGraph V k i` admits perfect state transfer between `A` and
`B`, then `Fintype.card V = 2 * k`. -/
theorem card_eq_two_mul_of_hasPerfectStateTransfer_generalizedJohnsonGraph {V : Type*}
    [Fintype V] [DecidableEq V] {k i : ℕ} {A B : {s : Finset V // s.card = k}}
    (hpst : (SimpleGraph.generalizedJohnsonGraph V k i).HasPerfectStateTransfer A B) :
    Fintype.card V = 2 * k :=
  card_eq_two_mul_of_val_eq_sdiff_univ
    (val_eq_sdiff_univ_of_hasPerfectStateTransfer_generalizedJohnsonGraph hpst)

/-! ### 4. Perfect State Transfer on `J(2k, k, 1) ∪ ⋯ ∪ J(2k, k, k - 1)` and `J(6, 3)` Witness -/

/-- If `4` divides the central binomial coefficient `(2 * k).choose k`, then `3 ≤ k`. -/
theorem three_le_of_four_dvd_centralBinom {k : ℕ} (hdvd : 4 ∣ (2 * k).choose k) : 3 ≤ k := by
  rcases k with _ | _ | _ | k
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · omega

/-- When `1 ≤ k` and `Fintype.card V = 2 * k`, the union
`(Finset.Icc 1 (k - 1)).sup (SimpleGraph.generalizedJohnsonGraph V k)` equals the complement of
`SimpleGraph.kneserGraph V k`. -/
theorem sup_Icc_generalizedJohnsonGraph_eq_compl_kneserGraph {V : Type*} [Fintype V]
    [DecidableEq V] {k : ℕ} (hk : 1 ≤ k) (hn : Fintype.card V = 2 * k) :
    (Finset.Icc 1 (k - 1)).sup (SimpleGraph.generalizedJohnsonGraph V k) =
      (SimpleGraph.kneserGraph V k)ᶜ := by
  ext s t
  rw [sup_generalizedJohnsonGraph_adj, SimpleGraph.compl_adj,
    SimpleGraph.kneserGraph_adj_iff_eq_johnsonComplementVertex hk hn, Finset.mem_Icc]
  refine and_congr_right fun hne ↦ ⟨fun ⟨h1, _⟩ heq ↦ ?_, fun hnc ↦ ?_⟩
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (s.1 ∩ t.1).card)
    obtain ⟨hxs, hxt⟩ := Finset.mem_inter.mp hx
    rw [heq, SimpleGraph.johnsonComplementVertex_val] at hxt
    exact (Finset.mem_sdiff.mp hxt).2 hxs
  · have hlt : (s.1 ∩ t.1).card < k := by
      have hle : (s.1 ∩ t.1).card ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans_eq s.2
      refine lt_of_le_of_ne hle fun heq ↦ hne <| Subtype.ext <|
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [s.2, heq])).symm.trans
          (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [t.2, heq]))
    have hpos : 1 ≤ (s.1 ∩ t.1).card := by
      by_contra h0
      have hemp : s.1 ∩ t.1 = ∅ := Finset.card_eq_zero.mp (by omega)
      have hdisj : Disjoint s.1 t.1 := Finset.disjoint_iff_inter_eq_empty.mpr hemp
      exact hnc ((SimpleGraph.kneserGraph_adj_iff_eq_johnsonComplementVertex hk hn s t).mp
        ((SimpleGraph.kneserGraph_adj_iff_disjoint hk s t).mpr hdisj))
    exact ⟨hpos, by omega⟩

/-- When `Fintype.card V = 2 * k` and `4 ∣ (2 * k).choose k`, the union
`(Finset.Icc 1 (k - 1)).sup (SimpleGraph.generalizedJohnsonGraph V k)` admits perfect state transfer
from every vertex `A` to `SimpleGraph.johnsonComplementVertex hn A` at time `Real.pi / 2`. -/
theorem hasPerfectStateTransferAt_sup_Icc_generalizedJohnsonGraph {V : Type*} [Fintype V]
    [DecidableEq V] {k : ℕ} (hn : Fintype.card V = 2 * k) (hdvd : 4 ∣ (2 * k).choose k)
    (A : {s : Finset V // s.card = k}) :
    ((Finset.Icc 1 (k - 1)).sup
      (SimpleGraph.generalizedJohnsonGraph V k)).HasPerfectStateTransferAt
        A (SimpleGraph.johnsonComplementVertex hn A) (Real.pi / 2) := by
  classical
  have hk3 : 3 ≤ k := three_le_of_four_dvd_centralBinom hdvd
  have hk1 : 1 ≤ k := by omega
  have hreg : (SimpleGraph.kneserGraph V k).IsRegularOfDegree 1 := fun s ↦ by
    have hnbhd : (SimpleGraph.kneserGraph V k).neighborFinset s =
        {SimpleGraph.johnsonComplementVertex hn s} := by
      ext t
      rw [SimpleGraph.mem_neighborFinset,
        SimpleGraph.kneserGraph_adj_iff_eq_johnsonComplementVertex hk1 hn, Finset.mem_singleton]
    rw [SimpleGraph.degree, hnbhd, Finset.card_singleton]
  have hpst_kneser := SimpleGraph.hasPerfectStateTransferAt_kneserGraph_of_card_eq_two_mul hk1 hn A
  have hcard_vert : Fintype.card {s : Finset V // s.card = k} = (2 * k).choose k := by
    rw [SimpleGraph.card_finset_card_eq, hn]
  obtain ⟨a, ha⟩ := hdvd
  have ha_pos : 0 < a := by
    have hpos : 0 < Fintype.card {s : Finset V // s.card = k} := Fintype.card_pos_iff.mpr ⟨A⟩
    rw [hcard_vert, ha] at hpos
    omega
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
  have hτ : ∃ m : ℤ, Real.pi / 2 =
      (m : ℝ) * (2 * Real.pi / (Fintype.card {s : Finset V // s.card = k} : ℝ)) := by
    refine ⟨(a : ℤ), ?_⟩
    rw [hcard_vert, ha]
    push_cast
    field_simp [ha_ne]
    ring
  have hpst_compl : (SimpleGraph.kneserGraph V k)ᶜ.HasPerfectStateTransferAt A
      (SimpleGraph.johnsonComplementVertex hn A) (Real.pi / 2) :=
    hasPerfectStateTransferAt_compl_of_regular hreg hpst_kneser hτ
  let iso : (SimpleGraph.kneserGraph V k)ᶜ ≃g
      (Finset.Icc 1 (k - 1)).sup (SimpleGraph.generalizedJohnsonGraph V k) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by
        simp [sup_Icc_generalizedJohnsonGraph_eq_compl_kneserGraph hk1 hn] }
  exact (iso.hasPerfectStateTransferAt_iff A (SimpleGraph.johnsonComplementVertex hn A)
    (Real.pi / 2)).mpr hpst_compl

/-- Concrete intended-domain witness in $J(6, 3)$ (`20` vertices): the union
`J(6, 3, 1) ∪ J(6, 3, 2)` admits perfect state transfer from `{0, 1, 2}` to `{3, 4, 5}` at time
`Real.pi / 2`. -/
theorem hasPerfectStateTransferAt_sup_fin_six_three :
    ((Finset.Icc 1 2).sup
      (SimpleGraph.generalizedJohnsonGraph (Fin 6) 3)).HasPerfectStateTransferAt
        ⟨{0, 1, 2}, by decide⟩ ⟨{3, 4, 5}, by decide⟩ (Real.pi / 2) := by
  have h := hasPerfectStateTransferAt_sup_Icc_generalizedJohnsonGraph (V := Fin 6) (k := 3)
    (by simp) (by decide) ⟨{0, 1, 2}, by decide⟩
  have hcomp : SimpleGraph.johnsonComplementVertex (V := Fin 6) (k := 3) (by simp)
      ⟨{0, 1, 2}, by decide⟩ = ⟨{3, 4, 5}, by decide⟩ := Subtype.ext (by decide)
  rwa [hcomp] at h

/-! ### 5. Fixed-Point-Free Involution Transition Matrix on Finite Class Unions -/

/-- If a finite union `S.sup (SimpleGraph.generalizedJohnsonGraph V k)` admits perfect state
transfer from `u` to `v` at time `τ`, then `Fintype.card V = 2 * k` and there exist a
fixed-point-free involution `σ : Equiv.Perm {s : Finset V // s.card = k}` (`orderOf σ = 2`,
`Function.fixedPoints σ = ∅`, `σ u = v`) and a unit scalar `γ : ℂ` (`‖γ‖ = 1`) such that the
quantum walk matrix at time `τ` equals `γ • σ.permMatrix ℂ`. -/
theorem card_eq_two_mul_and_exists_permMatrix_of_sup_pstAt {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} {S : Finset ℕ} {u v : {s : Finset V // s.card = k}} {τ : ℝ}
    (hpst : (S.sup (SimpleGraph.generalizedJohnsonGraph V k)).HasPerfectStateTransferAt u v τ) :
    Fintype.card V = 2 * k ∧
      ∃ (σ : Equiv.Perm {s : Finset V // s.card = k}) (γ : ℂ),
        orderOf σ = 2 ∧ Function.fixedPoints σ = ∅ ∧ σ u = v ∧ ‖γ‖ = 1 ∧
          (S.sup (SimpleGraph.generalizedJohnsonGraph V k)).quantumWalk τ =
            γ • σ.permMatrix ℂ := by
  have hpst_ex : (S.sup (SimpleGraph.generalizedJohnsonGraph V k)).HasPerfectStateTransfer u v :=
    ((S.sup (SimpleGraph.generalizedJohnsonGraph V k)).hasPerfectStateTransfer_def u v).mpr
      ⟨τ, hpst⟩
  obtain ⟨σ, γ, hord, hfix, huv, hγ, hwalk, _⟩ :=
    (SimpleGraph.isVertexTransitive_sup_generalizedJohnsonGraph V k S
      ).exists_permMatrix_of_hasPerfectStateTransferAt hpst
  exact ⟨card_eq_two_mul_of_hasPerfectStateTransfer_sup hpst_ex,
    ⟨σ, γ, hord, hfix, huv, hγ, hwalk⟩⟩

end Papers.arxiv_1710_09096
