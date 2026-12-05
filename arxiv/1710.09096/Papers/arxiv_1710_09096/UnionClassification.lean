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

public import Papers.arxiv_1710_09096.MainTheorem

import Mathlib.Data.Nat.Prime.Int

/-!
# Classification of Class Unions Admitting PST in $J(4, 2)$ and $J(6, 3)$

Formalization of the complete class-union analyses in Section 4 of Bahman Ahmadi, M. H. Shirdareh
Haghighi, and Ahmad Mokhtar, *Perfect quantum state transfer on the Johnson scheme*
(`arXiv:1710.09096v2`, `main.tex`, lines 574--590):

1. **Full-range union and additive adjacency decomposition**: the union of all non-diagonal classes
   `0 ≤ i < k` equals the complete graph `⊤` (`sup_range_generalizedJohnsonGraph_eq_top`), and for
   every finite index set `S : Finset ℕ`, the adjacency matrix of `S.sup (generalizedJohnsonGraph V
   k)` equals the sum of the class adjacency matrices (`adjMatrix_sup_generalizedJohnsonGraph`).
2. **$2$-adic valuation obstruction on middle-slice class unions**: if a union `S ⊆ {0, …, k - 1}`
   in $J(2k, k)$ admits PST, then every pair of odd harmonic indices $l_1, l_2$ has equal $2$-adic
   valuation $\mathrm{ord}_2(\mu_0 - \mu_{l_1}) = \mathrm{ord}_2(\mu_0 - \mu_{l_2})$ where
   $\mu_j = \sum_{i \in S} \lambda_j^i(2k, k)$ (`emultiplicity_two_sub_eq_of_sup_pst`).
3. **Complete classification of class unions in $J(4, 2)$** (`S ⊆ {0, 1}`): PST occurs if and only
   if `S = {0}` (`exists_hasPerfectStateTransfer_sup_fin_four_two_iff`).
4. **Complete classification of class unions in $J(6, 3)$** (`S ⊆ {0, 1, 2}`): PST occurs if and
   only if `S = {0}` ($K(6, 3)$) or `S = {1, 2}` ($J(6, 3, 1) \cup J(6, 3, 2)$), proving
   algebraically via $2$-adic valuations ($\mathrm{ord}_2(14) = 1 \ne 3 = \mathrm{ord}_2(8)$) that
   neither $T \cup R_1$ (`{0, 1}`) nor $T \cup R_2$ (`{0, 2}`) admits PST
   (`exists_hasPerfectStateTransfer_sup_fin_six_three_iff`).

## Main declarations

* `Papers.arxiv_1710_09096.sup_range_generalizedJohnsonGraph_eq_top`
* `Papers.arxiv_1710_09096.adjMatrix_sup_generalizedJohnsonGraph`
* `Papers.arxiv_1710_09096.emultiplicity_two_sub_eq_of_sup_pst`
* `Papers.arxiv_1710_09096.exists_hasPerfectStateTransfer_sup_fin_four_two_iff`
* `Papers.arxiv_1710_09096.not_exists_hasPerfectStateTransfer_fin_six_three_one`
* `Papers.arxiv_1710_09096.not_exists_hasPerfectStateTransfer_fin_six_three_two`
* `Papers.arxiv_1710_09096.exists_hasPerfectStateTransfer_sup_fin_six_three_iff`

## Source correspondence

`main.tex` (`arXiv:1710.09096v2`, Section 4, lines 574--590):
* $J(4, 2)$ union classification (lines 574--576):
  `sup_range_generalizedJohnsonGraph_eq_top`,
  `exists_hasPerfectStateTransfer_sup_fin_four_two_iff`.
* $J(6, 3)$ single-class and union classification, including $T + R_1$ and $T + R_2$ (lines
  588--589):
  `adjMatrix_sup_generalizedJohnsonGraph`,
  `emultiplicity_two_sub_eq_of_sup_pst`,
  `not_exists_hasPerfectStateTransfer_fin_six_three_one`,
  `not_exists_hasPerfectStateTransfer_fin_six_three_two`,
  `exists_hasPerfectStateTransfer_sup_fin_six_three_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1710_09096

/-! ### 1. General Union Adjacency Matrix and $2$-Adic Valuation Obstruction -/

private lemma two_le_choose_of_lt_aux {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n) : 2 ≤ n.choose r := by
  have hn1 : n = (n - 1) + 1 := by omega
  have hr1 : r = (r - 1) + 1 := by omega
  rw [hn1, hr1, Nat.choose_succ_succ]
  have h1 : 1 ≤ (n - 1).choose (r - 1) := Nat.choose_pos (by omega)
  have h2 : 1 ≤ (n - 1).choose (r - 1).succ := Nat.choose_pos (by omega)
  omega

private lemma valency_one_fin_eq_last_aux {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (h2k : 2 * k ≤ Fintype.card V) {t : Fin (k + 1)} (ht_ne : t ≠ 0)
    (hval : AssociationScheme.valency (AssociationScheme.johnsonSchemeAdj V k) t = 1) :
    t = ⟨k, Nat.lt_succ_self k⟩ := by
  rw [AssociationScheme.valency_johnsonSchemeAdj h2k t] at hval
  obtain ⟨hchoose1, _⟩ := mul_eq_one.mp hval
  have ht_pos : 0 < t.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne ht_ne)
  have ht_le : t.1 ≤ k := Nat.lt_succ_iff.mp t.isLt
  have hsub0 : k - t.1 = 0 := by
    by_contra hne
    have hlt2 := two_le_choose_of_lt_aux (Nat.pos_of_ne_zero hne) (by omega : k - t.1 < k)
    omega
  exact Fin.ext (by dsimp; omega)

private lemma adjMatrix_generalizedJohnsonGraph_eq_schemeAdj
    {V : Type*} [DecidableEq V] {k i : ℕ} (hik : i < k) :
    (SimpleGraph.generalizedJohnsonGraph V k i).adjMatrix ℂ =
      AssociationScheme.johnsonSchemeAdj V k ⟨k - i, by omega⟩ := by
  have hm_ne : (⟨k - i, by omega⟩ : Fin (k + 1)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv; omega
  rw [AssociationScheme.johnsonSchemeAdj_eq_adjMatrix hm_ne]
  congr 1; dsimp; rw [Nat.sub_sub_self hik.le]

private lemma not_hasPerfectStateTransfer_bot_aux {W : Type*} [Fintype W] [DecidableEq W]
    [DecidableRel (⊥ : SimpleGraph W).Adj] (u v : W) :
    ¬ (⊥ : SimpleGraph W).HasPerfectStateTransfer u v := by
  intro hpst
  obtain ⟨τ, hτ⟩ := ((⊥ : SimpleGraph W).hasPerfectStateTransfer_def u v).mp hpst
  obtain ⟨huv, _, hnorm⟩ :=
    ((⊥ : SimpleGraph W).hasPerfectStateTransferAt_iff_norm_eq_one u v τ).mp hτ
  have hadj : (⊥ : SimpleGraph W).adjMatrix ℂ = 0 := by
    ext x y; simp [SimpleGraph.adjMatrix_apply]
  rw [SimpleGraph.quantumWalk_def, hadj, smul_zero, NormedSpace.exp_zero,
    Matrix.one_apply_ne huv, norm_zero] at hnorm
  norm_num at hnorm

/-- The union of all non-diagonal classes `SimpleGraph.generalizedJohnsonGraph V k i` for
`i ∈ Finset.range k` equals the complete graph `⊤` on `{s : Finset V // s.card = k}`. -/
theorem sup_range_generalizedJohnsonGraph_eq_top
    {V : Type*} [DecidableEq V] (k : ℕ) :
    (Finset.range k).sup (SimpleGraph.generalizedJohnsonGraph V k) =
      (⊤ : SimpleGraph {s : Finset V // s.card = k}) := by
  ext s t
  rw [sup_generalizedJohnsonGraph_adj, SimpleGraph.top_adj, Finset.mem_range]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
  have hle : (s.1 ∩ t.1).card ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans_eq s.2
  exact lt_of_le_of_ne hle fun heq ↦ hne <| Subtype.ext <|
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [s.2, heq])).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [t.2, heq]))

/-- Because distinct `k`-subsets have a unique intersection cardinality, the complex adjacency
matrix of `S.sup (SimpleGraph.generalizedJohnsonGraph V k)` equals the sum of the class adjacency
matrices over `i ∈ S`. -/
theorem adjMatrix_sup_generalizedJohnsonGraph
    {V : Type*} [DecidableEq V] (k : ℕ) (S : Finset ℕ) :
    ((S.sup (SimpleGraph.generalizedJohnsonGraph V k)).adjMatrix ℂ) =
      ∑ i ∈ S, (SimpleGraph.generalizedJohnsonGraph V k i).adjMatrix ℂ := by
  ext s t
  simp only [Matrix.sum_apply, SimpleGraph.adjMatrix_apply, sup_generalizedJohnsonGraph_adj,
    SimpleGraph.generalizedJohnsonGraph_adj]
  by_cases hst : s = t
  · subst hst; simp
  · simp only [ne_eq, hst, not_false_eq_true, true_and]
    by_cases hmem : (s.1 ∩ t.1).card ∈ S
    · simp only [hmem, ↓reduceIte]
      rw [Finset.sum_eq_single (s.1 ∩ t.1).card]
      · simp
      · intro i _ hne; simp [Ne.symm hne]
      · intro hnot; exact False.elim (hnot hmem)
    · simp only [hmem, ↓reduceIte]
      exact (Finset.sum_eq_zero fun i hi ↦ by
        have hne : (s.1 ∩ t.1).card ≠ i := fun h ↦ hmem (h ▸ hi)
        simp [hne]).symm

/-- If `Fintype.card V = 2 * k`, `S` is a finite subset of `{0, …, k - 1}`, and the union
`S.sup (SimpleGraph.generalizedJohnsonGraph V k)` admits perfect state transfer between `u` and `v`,
then for all odd harmonic indices `l₁, l₂ : Fin (k + 1)`, the summed eigenvalues
`lam j = ∑ i ∈ S, generalizedJohnsonEigenvalue (2 * k) k i j` satisfy
`emultiplicity 2 (lam 0 - lam l₁) = emultiplicity 2 (lam 0 - lam l₂)`. -/
theorem emultiplicity_two_sub_eq_of_sup_pst
    {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {S : Finset ℕ}
    (hn : Fintype.card V = 2 * k) (hS_lt : ∀ i ∈ S, i < k)
    {u v : {s : Finset V // s.card = k}}
    (hpst : (S.sup (SimpleGraph.generalizedJohnsonGraph V k)).HasPerfectStateTransfer u v)
    {l₁ l₂ : Fin (k + 1)} (hl₁ : Odd l₁.1) (hl₂ : Odd l₂.1) :
    let lam : Fin (k + 1) → ℤ :=
      fun j ↦ ∑ i ∈ S, AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i j.1
    emultiplicity (2 : ℤ) (lam 0 - lam l₁) = emultiplicity (2 : ℤ) (lam 0 - lam l₂) := by
  obtain ⟨τ, hτ⟩ :=
    ((S.sup (SimpleGraph.generalizedJohnsonGraph V k)).hasPerfectStateTransfer_def u v).mp hpst
  have h2k : 2 * k ≤ Fintype.card V := by omega
  let hsym := AssociationScheme.isSymmAssociationScheme_johnsonSchemeAdj (V := V) h2k
  let hE := AssociationScheme.isPrimitiveIdempotentBasis_johnsonSchemeIdempotent (V := V) h2k
  have hX : (S.sup (SimpleGraph.generalizedJohnsonGraph V k)).adjMatrix ℂ ∈
      hsym.isAssociationScheme.boseMesnerSubmodule := by
    rw [adjMatrix_sup_generalizedJohnsonGraph]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    rw [adjMatrix_generalizedJohnsonGraph_eq_schemeAdj (hS_lt i hi)]
    exact hsym.isAssociationScheme.apply_mem_boseMesnerSubmodule ⟨k - i, by omega⟩
  obtain ⟨t, _, γ, ht_ne, hval, _, _, _, _, _, hwalk⟩ :=
    exists_scheme_class_permMatrix_of_pstAt hsym hX hτ
  have ht_eq : t = ⟨k, Nat.lt_succ_self k⟩ := valency_one_fin_eq_last_aux h2k ht_ne hval
  subst ht_eq
  let lam : Fin (k + 1) → ℤ :=
    fun j ↦ ∑ i ∈ S, AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i j.1
  have hlam : ∀ j : Fin (k + 1),
      (S.sup (SimpleGraph.generalizedJohnsonGraph V k)).adjMatrix ℂ *
          AssociationScheme.johnsonSchemeIdempotent V k j =
        (lam j : ℂ) • AssociationScheme.johnsonSchemeIdempotent V k j := fun j ↦ by
    rw [adjMatrix_sup_generalizedJohnsonGraph, Matrix.sum_mul]
    have hterm : ∀ i ∈ S,
        (SimpleGraph.generalizedJohnsonGraph V k i).adjMatrix ℂ *
            AssociationScheme.johnsonSchemeIdempotent V k j =
          (AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i j.1 : ℂ) •
            AssociationScheme.johnsonSchemeIdempotent V k j := fun i hi ↦ by
      rw [adjMatrix_generalizedJohnsonGraph_eq_schemeAdj (hS_lt i hi),
        AssociationScheme.johnsonSchemeAdj_mul_idempotent h2k ⟨k - i, by omega⟩ j, hn,
        AssociationScheme.generalizedJohnsonEigenvalue_def]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
    simp [lam]
  obtain ⟨_, _, _, _, _, _, hneg_ord⟩ :=
    ord_two_partition_of_scheme_pstAt hsym hE hX hτ hwalk hlam
  exact (hneg_ord l₁ ((mem_schemeIdempotentNegSet_johnson_kneser_iff hn l₁).mpr hl₁)).trans
    (hneg_ord l₂ ((mem_schemeIdempotentNegSet_johnson_kneser_iff hn l₂).mpr hl₂)).symm

/-! ### 2. Complete Classifications on $J(4, 2)$ and $J(6, 3)$ -/

private lemma eq_of_subset_pair {S : Finset ℕ} (hS : S ⊆ {0, 1}) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
  have hmem : S ∈ ({0, 1} : Finset ℕ).powerset := Finset.mem_powerset.mpr hS
  decide +revert

private lemma eq_of_subset_triple {S : Finset ℕ} (hS : S ⊆ {0, 1, 2}) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} ∨
      S = {0, 1, 2} := by
  have hmem : S ∈ ({0, 1, 2} : Finset ℕ).powerset := Finset.mem_powerset.mpr hS
  decide +revert

private lemma emultiplicity_two_fourteen_ne_eight :
    emultiplicity (2 : ℤ) (14 : ℤ) ≠ emultiplicity (2 : ℤ) (8 : ℤ) := by
  intro heq
  have hlt : emultiplicity (2 : ℤ) (14 : ℤ) < (2 : ℕ) :=
    emultiplicity_lt_iff_not_dvd.mpr (by decide)
  have hge : ((2 : ℕ) : ℕ∞) ≤ emultiplicity (2 : ℤ) (8 : ℤ) :=
    pow_dvd_iff_le_emultiplicity.mp ⟨2, by ring⟩
  exact lt_irrefl ((2 : ℕ) : ℕ∞) (hge.trans_lt (heq ▸ hlt))

private lemma not_pst_of_eq_singleton_non_kneser
    {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ} (hk : 1 ≤ k) (hi : i ≠ 0) :
    ¬ ∃ u v, (({i} : Finset ℕ).sup
      (SimpleGraph.generalizedJohnsonGraph V k)).HasPerfectStateTransfer u v := by
  rintro ⟨u, v, hpst⟩
  let iso : ({i} : Finset ℕ).sup (SimpleGraph.generalizedJohnsonGraph V k) ≃g
      SimpleGraph.generalizedJohnsonGraph V k i :=
    { toEquiv := Equiv.refl _, map_rel_iff' := by simp }
  exact hi ((exists_hasPerfectStateTransfer_generalizedJohnsonGraph_iff hk).mp
    ⟨u, v, (iso.hasPerfectStateTransfer_iff u v).mpr hpst⟩).2

/-- Classification of PST across all unions of classes in the Johnson scheme $J(4, 2)$: for
`S ⊆ {0, 1}`, `S.sup (SimpleGraph.generalizedJohnsonGraph (Fin 4) 2)` admits PST if and only if
`S = {0}` (the Kneser graph $K(4, 2)$). -/
theorem exists_hasPerfectStateTransfer_sup_fin_four_two_iff
    {S : Finset ℕ} (hS : S ⊆ {0, 1}) :
    (∃ u v, (S.sup (SimpleGraph.generalizedJohnsonGraph (Fin 4) 2)).HasPerfectStateTransfer u v) ↔
      S = {0} := by
  rcases eq_of_subset_pair hS with rfl | rfl | rfl | rfl
  · refine ⟨?_, fun h ↦ absurd h (by decide)⟩
    rintro ⟨u, v, hpst⟩
    let iso : (∅ : Finset ℕ).sup (SimpleGraph.generalizedJohnsonGraph (Fin 4) 2) ≃g
        (⊥ : SimpleGraph {s : Finset (Fin 4) // s.card = 2}) :=
      { toEquiv := Equiv.refl _, map_rel_iff' := by simp }
    exact False.elim
      (not_hasPerfectStateTransfer_bot_aux u v ((iso.hasPerfectStateTransfer_iff u v).mpr hpst))
  · refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
    obtain ⟨u, v, hpst⟩ :=
      (exists_hasPerfectStateTransfer_generalizedJohnsonGraph_iff (V := Fin 4) (i := 0)
        (by decide : 1 ≤ 2)).mpr ⟨by decide, rfl⟩
    let iso : SimpleGraph.generalizedJohnsonGraph (Fin 4) 2 0 ≃g
        ({0} : Finset ℕ).sup (SimpleGraph.generalizedJohnsonGraph (Fin 4) 2) :=
      { toEquiv := Equiv.refl _, map_rel_iff' := by simp }
    exact ⟨u, v, (iso.hasPerfectStateTransfer_iff u v).mpr hpst⟩
  · exact ⟨fun h ↦ False.elim (not_pst_of_eq_singleton_non_kneser (by decide) (by decide) h),
      fun h ↦ absurd h (by decide)⟩
  · refine ⟨?_, fun h ↦ absurd h (by decide)⟩
    rintro ⟨u, v, hpst⟩
    have htop := sup_range_generalizedJohnsonGraph_eq_top (V := Fin 4) 2
    have hrange : Finset.range 2 = ({0, 1} : Finset ℕ) := by decide
    rw [hrange] at htop
    let iso : ({0, 1} : Finset ℕ).sup (SimpleGraph.generalizedJohnsonGraph (Fin 4) 2) ≃g
        (⊤ : SimpleGraph {s : Finset (Fin 4) // s.card = 2}) :=
      { toEquiv := Equiv.refl _, map_rel_iff' := by simp [htop] }
    have hcard : 2 < Fintype.card {s : Finset (Fin 4) // s.card = 2} := by
      rw [SimpleGraph.card_finset_card_eq]; decide
    exact False.elim (not_hasPerfectStateTransfer_completeGraph_of_two_lt hcard
      ((iso.hasPerfectStateTransfer_iff u v).mpr hpst))

/-- The single class `SimpleGraph.generalizedJohnsonGraph (Fin 6) 3 1` admits no perfect state
transfer (contrasting with PST on the union `J(6, 3, 1) ∪ J(6, 3, 2)`). -/
theorem not_exists_hasPerfectStateTransfer_fin_six_three_one :
    ¬ ∃ u v : {s : Finset (Fin 6) // s.card = 3},
      (SimpleGraph.generalizedJohnsonGraph (Fin 6) 3 1).HasPerfectStateTransfer u v := by
  intro h
  have heq := (exists_hasPerfectStateTransfer_generalizedJohnsonGraph_iff (by decide : 1 ≤ 3)).mp h
  exact absurd heq.2 (by decide)

/-- The single class `SimpleGraph.generalizedJohnsonGraph (Fin 6) 3 2` admits no perfect state
transfer (contrasting with PST on the union `J(6, 3, 1) ∪ J(6, 3, 2)`). -/
theorem not_exists_hasPerfectStateTransfer_fin_six_three_two :
    ¬ ∃ u v : {s : Finset (Fin 6) // s.card = 3},
      (SimpleGraph.generalizedJohnsonGraph (Fin 6) 3 2).HasPerfectStateTransfer u v := by
  intro h
  have heq := (exists_hasPerfectStateTransfer_generalizedJohnsonGraph_iff (by decide : 1 ≤ 3)).mp h
  exact absurd heq.2 (by decide)

/-- Complete classification of PST across all unions of classes in the Johnson scheme $J(6, 3)$:
for `S ⊆ {0, 1, 2}`, `S.sup (SimpleGraph.generalizedJohnsonGraph (Fin 6) 3)` admits PST if and only
if `S = {0}` (the Kneser graph $K(6, 3)$) or `S = {1, 2}` (the union $J(6, 3, 1) \cup J(6, 3, 2)$).
In particular, neither $T \cup R_1$ (`{0, 1}`) nor $T \cup R_2$ (`{0, 2}`) admits PST. -/
theorem exists_hasPerfectStateTransfer_sup_fin_six_three_iff
    {S : Finset ℕ} (hS : S ⊆ {0, 1, 2}) :
    (∃ u v, (S.sup (SimpleGraph.generalizedJohnsonGraph (Fin 6) 3)).HasPerfectStateTransfer u v) ↔
      S = {0} ∨ S = {1, 2} := by
  rcases eq_of_subset_triple hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, fun h ↦ absurd h (by decide)⟩
    rintro ⟨u, v, hpst⟩
    let iso : (∅ : Finset ℕ).sup (SimpleGraph.generalizedJohnsonGraph (Fin 6) 3) ≃g
        (⊥ : SimpleGraph {s : Finset (Fin 6) // s.card = 3}) :=
      { toEquiv := Equiv.refl _, map_rel_iff' := by simp }
    exact False.elim
      (not_hasPerfectStateTransfer_bot_aux u v ((iso.hasPerfectStateTransfer_iff u v).mpr hpst))
  · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ?_⟩
    obtain ⟨u, v, hpst⟩ :=
      (exists_hasPerfectStateTransfer_generalizedJohnsonGraph_iff (V := Fin 6) (i := 0)
        (by decide : 1 ≤ 3)).mpr ⟨by decide, rfl⟩
    let iso : SimpleGraph.generalizedJohnsonGraph (Fin 6) 3 0 ≃g
        ({0} : Finset ℕ).sup (SimpleGraph.generalizedJohnsonGraph (Fin 6) 3) :=
      { toEquiv := Equiv.refl _, map_rel_iff' := by simp }
    exact ⟨u, v, (iso.hasPerfectStateTransfer_iff u v).mpr hpst⟩
  · exact ⟨fun h ↦ False.elim (not_pst_of_eq_singleton_non_kneser (by decide) (by decide) h),
      fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun h ↦ False.elim (not_pst_of_eq_singleton_non_kneser (by decide) (by decide) h),
      fun h ↦ absurd h (by decide)⟩
  · refine ⟨?_, fun h ↦ absurd h (by decide)⟩
    rintro ⟨u, v, hpst⟩
    have hord := emultiplicity_two_sub_eq_of_sup_pst (V := Fin 6) (k := 3) (S := {0, 1})
      (by decide) (by decide) hpst (l₁ := (1 : Fin 4)) (l₂ := (3 : Fin 4))
      (by decide) (by decide)
    dsimp only at hord
    have hd1 : (∑ i ∈ ({0, 1} : Finset ℕ),
        AssociationScheme.generalizedJohnsonEigenvalue (2 * 3) 3 i (0 : Fin 4).1) -
      (∑ i ∈ ({0, 1} : Finset ℕ),
        AssociationScheme.generalizedJohnsonEigenvalue (2 * 3) 3 i (1 : Fin 4).1) = 14 := by
      simp_rw [AssociationScheme.generalizedJohnsonEigenvalue_def,
        AssociationScheme.eberleinEigenvalue_def]
      decide
    have hd3 : (∑ i ∈ ({0, 1} : Finset ℕ),
        AssociationScheme.generalizedJohnsonEigenvalue (2 * 3) 3 i (0 : Fin 4).1) -
      (∑ i ∈ ({0, 1} : Finset ℕ),
        AssociationScheme.generalizedJohnsonEigenvalue (2 * 3) 3 i (3 : Fin 4).1) = 8 := by
      simp_rw [AssociationScheme.generalizedJohnsonEigenvalue_def,
        AssociationScheme.eberleinEigenvalue_def]
      decide
    rw [hd1, hd3] at hord
    exact False.elim (emultiplicity_two_fourteen_ne_eight hord)
  · refine ⟨?_, fun h ↦ absurd h (by decide)⟩
    rintro ⟨u, v, hpst⟩
    have hord := emultiplicity_two_sub_eq_of_sup_pst (V := Fin 6) (k := 3) (S := {0, 2})
      (by decide) (by decide) hpst (l₁ := (3 : Fin 4)) (l₂ := (1 : Fin 4))
      (by decide) (by decide)
    dsimp only at hord
    have hd3 : (∑ i ∈ ({0, 2} : Finset ℕ),
        AssociationScheme.generalizedJohnsonEigenvalue (2 * 3) 3 i (0 : Fin 4).1) -
      (∑ i ∈ ({0, 2} : Finset ℕ),
        AssociationScheme.generalizedJohnsonEigenvalue (2 * 3) 3 i (3 : Fin 4).1) = 14 := by
      simp_rw [AssociationScheme.generalizedJohnsonEigenvalue_def,
        AssociationScheme.eberleinEigenvalue_def]
      decide
    have hd1 : (∑ i ∈ ({0, 2} : Finset ℕ),
        AssociationScheme.generalizedJohnsonEigenvalue (2 * 3) 3 i (0 : Fin 4).1) -
      (∑ i ∈ ({0, 2} : Finset ℕ),
        AssociationScheme.generalizedJohnsonEigenvalue (2 * 3) 3 i (1 : Fin 4).1) = 8 := by
      simp_rw [AssociationScheme.generalizedJohnsonEigenvalue_def,
        AssociationScheme.eberleinEigenvalue_def]
      decide
    rw [hd3, hd1] at hord
    exact False.elim (emultiplicity_two_fourteen_ne_eight hord)
  · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ?_⟩
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    have hpst := hasPerfectStateTransferAt_sup_fin_six_three
    rw [hIcc] at hpst
    exact ⟨⟨{0, 1, 2}, by decide⟩, ⟨{3, 4, 5}, by decide⟩,
      ((({1, 2} : Finset ℕ).sup (SimpleGraph.generalizedJohnsonGraph (Fin 6) 3)
        ).hasPerfectStateTransfer_def _ _).mpr ⟨Real.pi / 2, hpst⟩⟩
  · refine ⟨?_, fun h ↦ absurd h (by decide)⟩
    rintro ⟨u, v, hpst⟩
    have htop := sup_range_generalizedJohnsonGraph_eq_top (V := Fin 6) 3
    have hrange : Finset.range 3 = ({0, 1, 2} : Finset ℕ) := by decide
    rw [hrange] at htop
    let iso : ({0, 1, 2} : Finset ℕ).sup (SimpleGraph.generalizedJohnsonGraph (Fin 6) 3) ≃g
        (⊤ : SimpleGraph {s : Finset (Fin 6) // s.card = 3}) :=
      { toEquiv := Equiv.refl _, map_rel_iff' := by simp [htop] }
    have hcard : 2 < Fintype.card {s : Finset (Fin 6) // s.card = 3} := by
      rw [SimpleGraph.card_finset_card_eq]; decide
    exact False.elim (not_hasPerfectStateTransfer_completeGraph_of_two_lt hcard
      ((iso.hasPerfectStateTransfer_iff u v).mpr hpst))

end Papers.arxiv_1710_09096
