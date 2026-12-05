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

public import Papers.arxiv_1710_09096.Background
public import Papers.arxiv_1710_09096.ClassUnions

import Mathlib.Data.Nat.Prime.Int
import Papers.arxiv_1710_09096.BinomialEigenvalues

/-!
# Classification of Perfect State Transfer on the Johnson Scheme

Complete formalization of Section 3 of Bahman Ahmadi, M. H. Shirdareh Haghighi, and Ahmad Mokhtar,
*Perfect quantum state transfer on the Johnson scheme* (`arXiv:1710.09096v2`, `main.tex`,
lines 244--510).

Building on `Papers.arxiv_1710_09096.Background`, `Papers.arxiv_1710_09096.LucasBinomial`,
`Papers.arxiv_1710_09096.BinomialEigenvalues`, and `Papers.arxiv_1710_09096.ClassUnions`, this
module proves:

1. **Middle-slice necessity (`|V| = 2k`)**: any class $J(V, k, i)$ ($2k \le |V|$) admitting PST
   forces a valency-$1$ scheme relation, hence $|V| = 2k$.
2. **Kneser PST characterization & $k = 0$ boundary note**: refutation of the literal $k = 0$
   claim on `Fin 0`, sharp repaired characterization for $1 \le k$, and unconditional
   characterization across all $k \in \mathbb{N}$.
3. **Kneser idempotent sign partition**: identification of $(\mathcal{I}_T^+, \mathcal{I}_T^-)$
   for the middle-slice Kneser involution $T = A_k$ with even and odd harmonic indices $j$.
4. **Elimination of middle-slice classes ($1 \le i < k$)**:
   - Even $\binom{k}{i}$ case via $2$-adic comparison of $\lambda_0 - \lambda_1$ and
     $\lambda_k - \lambda_{k-1}$.
   - Odd $\binom{k}{i}$ valuation bound $\mathrm{ord}_2(\alpha) \le 1$ from
     $\lambda_i - \lambda_{i+1} \equiv 2 \pmod{4}$.
   - Odd $\binom{k}{i}$, even $\binom{k-1}{i}$ case via $4 \mid (\lambda_0 - \lambda_1)$.
   - Odd $\binom{k}{i}$, odd $\binom{k-1}{i}$ case via $\mathrm{ord}_2(\alpha) = 1$ and the
     mod-$4$ differences $\lambda_{k-i+2} - \lambda_{k-i}$ (even $k$) and
     $\lambda_{k-i+1} - \lambda_{k-i-1}$ (odd $k$).
5. **Main classification theorem**: sharp repaired (`1 ≤ k`), unconditional (`k i : ℕ`), and
   vertex-pair characterizations of PST on `SimpleGraph.generalizedJohnsonGraph V k i`, plus
   the $k = 0$ counterexample.

## Main declarations

* **Middle-slice necessity** (`Papers.arxiv_1710_09096`):
  `card_eq_two_mul_of_johnsonScheme_class_pst`.
* **Kneser PST & $k = 0$ disproof/repair**:
  `not_exists_hasPerfectStateTransfer_kneserGraph_fin_zero`,
  `not_forall_kneserGraph_pst_iff_card_eq_two_mul`,
  `exists_hasPerfectStateTransfer_kneserGraph_iff`,
  `exists_hasPerfectStateTransfer_kneserGraph_iff_unconditional`.
* **Idempotent sign partition & involution class**:
  `mem_schemeIdempotentPosSet_johnson_kneser_iff`,
  `mem_schemeIdempotentNegSet_johnson_kneser_iff`,
  `perm_class_eq_last_of_middleGeneralizedJohnsonGraph_pstAt`.
* **Modular & $2$-adic obstructions for $1 \le i < k$**:
  `not_hasPerfectStateTransfer_of_even_choose`,
  `ord_two_middleJohnsonEigenvalueDiffGcd_le_one`,
  `not_hasPerfectStateTransfer_of_odd_choose_of_even_pred_choose`,
  `not_hasPerfectStateTransfer_of_odd_choose_of_odd_pred_choose`.
* **Main theorem**:
  `not_exists_hasPerfectStateTransfer_generalizedJohnsonGraph_fin_zero`,
  `not_forall_generalizedJohnsonGraph_pst_iff_card_eq_two_mul`,
  `exists_hasPerfectStateTransfer_generalizedJohnsonGraph_iff`,
  `exists_hasPerfectStateTransfer_generalizedJohnsonGraph_iff_unconditional`,
  `hasPerfectStateTransfer_generalizedJohnsonGraph_iff`.

## Source correspondence

`main.tex` (`arXiv:1710.09096v2`, Section 3, lines 244--510):
* Proposition 3.1 (line 248): `card_eq_two_mul_of_johnsonScheme_class_pst`.
* Corollary 3.2 (line 256):
  `not_exists_hasPerfectStateTransfer_kneserGraph_fin_zero`,
  `not_forall_kneserGraph_pst_iff_card_eq_two_mul`,
  `exists_hasPerfectStateTransfer_kneserGraph_iff`,
  `exists_hasPerfectStateTransfer_kneserGraph_iff_unconditional`.
* Theorem 3.3 (line 266):
  `not_exists_hasPerfectStateTransfer_generalizedJohnsonGraph_fin_zero`,
  `not_forall_generalizedJohnsonGraph_pst_iff_card_eq_two_mul`,
  `exists_hasPerfectStateTransfer_generalizedJohnsonGraph_iff`,
  `exists_hasPerfectStateTransfer_generalizedJohnsonGraph_iff_unconditional`,
  `hasPerfectStateTransfer_generalizedJohnsonGraph_iff`.
* Proposition 3.5 (line 293):
  `mem_schemeIdempotentPosSet_johnson_kneser_iff`,
  `mem_schemeIdempotentNegSet_johnson_kneser_iff`,
  `perm_class_eq_last_of_middleGeneralizedJohnsonGraph_pstAt`.
* Lemma 3.6 (line 310):
  `not_hasPerfectStateTransfer_of_even_choose`.
* Lemma 3.11 (line 354):
  `ord_two_middleJohnsonEigenvalueDiffGcd_le_one`.
* Lemma 3.12 (line 394):
  `not_hasPerfectStateTransfer_of_odd_choose_of_even_pred_choose`.
* Lemma 3.17 (line 483):
  `not_hasPerfectStateTransfer_of_odd_choose_of_odd_pred_choose`.

## Formalization Notes

In `main.tex` (`arXiv:1710.09096v2`), Corollary 3.2 (line 257) and Theorem 3.3 (line 267) omit the
lower bound `1 ≤ k`. At $k = 0$ and $V = \mathrm{Fin}\ 0$ (`n = 0`), both $n = 2k$
($0 = 2 \cdot 0$) and $n \ge 2k$ hold with $i = 0 \le k$, yet `{s : Finset (Fin 0) // s.card = 0}`
has cardinality $\binom{0}{0} = 1$, so there are no distinct vertices and
`K(Fin 0, 0) = J(Fin 0, 0, 0) = ⊥` admits no PST (moreover, the proof at line 260 assumes
$K(2k, k) \cong \frac{1}{2}\binom{2k}{k} K_2$, which fails at $k = 0$ because $\binom{0}{0} = 1$ is
odd). We refute both unguarded universal statements in
`not_forall_kneserGraph_pst_iff_card_eq_two_mul` and
`not_forall_generalizedJohnsonGraph_pst_iff_card_eq_two_mul`, and formalize both the sharp
repaired `1 ≤ k` statements and the unconditional characterizations.
-/

public section

namespace Papers.arxiv_1710_09096

/-! ### Private Helpers -/

private lemma two_le_choose_of_lt {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n) : 2 ≤ n.choose r := by
  have hn1 : n = (n - 1) + 1 := by omega
  have hr1 : r = (r - 1) + 1 := by omega
  rw [hn1, hr1, Nat.choose_succ_succ]
  have h1 : 1 ≤ (n - 1).choose (r - 1) := Nat.choose_pos (by omega)
  have h2 : 1 ≤ (n - 1).choose (r - 1).succ := Nat.choose_pos (by omega)
  omega

private lemma adjMatrix_generalizedJohnsonGraph_eq_johnsonSchemeAdj
    {V : Type*} [DecidableEq V] {k i : ℕ} (hik : i < k) :
    (SimpleGraph.generalizedJohnsonGraph V k i).adjMatrix ℂ =
      AssociationScheme.johnsonSchemeAdj V k ⟨k - i, by omega⟩ := by
  have hm_ne : (⟨k - i, by omega⟩ : Fin (k + 1)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  rw [AssociationScheme.johnsonSchemeAdj_eq_adjMatrix hm_ne]
  congr 1
  dsimp
  rw [Nat.sub_sub_self hik.le]

private lemma adjMatrix_generalizedJohnsonGraph_mem_boseMesner
    {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ} (h2k : 2 * k ≤ Fintype.card V)
    (hik : i < k) :
    (SimpleGraph.generalizedJohnsonGraph V k i).adjMatrix ℂ ∈
      (AssociationScheme.isSymmAssociationScheme_johnsonSchemeAdj (V := V) h2k
        ).isAssociationScheme.boseMesnerSubmodule := by
  rw [adjMatrix_generalizedJohnsonGraph_eq_johnsonSchemeAdj hik]
  exact (AssociationScheme.isSymmAssociationScheme_johnsonSchemeAdj (V := V) h2k
    ).isAssociationScheme.apply_mem_boseMesnerSubmodule ⟨k - i, by omega⟩

private lemma not_hasPerfectStateTransfer_bot {W : Type*} [Fintype W] [DecidableEq W]
    [DecidableRel (⊥ : SimpleGraph W).Adj] (u v : W) :
    ¬ (⊥ : SimpleGraph W).HasPerfectStateTransfer u v := by
  intro hpst
  obtain ⟨τ, hτ⟩ := ((⊥ : SimpleGraph W).hasPerfectStateTransfer_def u v).mp hpst
  obtain ⟨huv, _, hnorm⟩ :=
    ((⊥ : SimpleGraph W).hasPerfectStateTransferAt_iff_norm_eq_one u v τ).mp hτ
  have hadj : (⊥ : SimpleGraph W).adjMatrix ℂ = 0 := by
    ext x y
    simp [SimpleGraph.adjMatrix_apply]
  rw [SimpleGraph.quantumWalk_def, hadj, smul_zero, NormedSpace.exp_zero,
    Matrix.one_apply_ne huv, norm_zero] at hnorm
  norm_num at hnorm

private lemma hasPerfectStateTransfer_zero_subsingleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph {s : Finset V // s.card = 0}} [DecidableRel G.Adj]
    (u v : {s : Finset V // s.card = 0}) : ¬ G.HasPerfectStateTransfer u v := by
  intro hpst
  obtain ⟨τ, hτ⟩ := (G.hasPerfectStateTransfer_def u v).mp hpst
  obtain ⟨huv, -⟩ := (G.hasPerfectStateTransferAt_def u v τ).mp hτ
  exact huv (Subtype.ext ((Finset.card_eq_zero.mp u.2).trans (Finset.card_eq_zero.mp v.2).symm))

private lemma hasPerfectStateTransfer_kneser_iff_generalizedJohnson_zero
    {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (u v : {s : Finset V // s.card = k}) :
    (SimpleGraph.kneserGraph V k).HasPerfectStateTransfer u v ↔
      (SimpleGraph.generalizedJohnsonGraph V k 0).HasPerfectStateTransfer u v := by
  let iso : SimpleGraph.kneserGraph V k ≃g SimpleGraph.generalizedJohnsonGraph V k 0 :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by simp [SimpleGraph.generalizedJohnsonGraph_zero_right] }
  exact (iso.hasPerfectStateTransfer_iff u v).symm

private lemma valency_one_fin_eq_last {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (h2k : 2 * k ≤ Fintype.card V) {t : Fin (k + 1)} (ht_ne : t ≠ 0)
    (hval : AssociationScheme.valency (AssociationScheme.johnsonSchemeAdj V k) t = 1) :
    t = ⟨k, Nat.lt_succ_self k⟩ := by
  rw [AssociationScheme.valency_johnsonSchemeAdj h2k t] at hval
  obtain ⟨hchoose1, _⟩ := mul_eq_one.mp hval
  have ht_pos : 0 < t.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne ht_ne)
  have ht_le : t.1 ≤ k := Nat.lt_succ_iff.mp t.isLt
  have hsub0 : k - t.1 = 0 := by
    by_contra hne
    have hlt2 := two_le_choose_of_lt (Nat.pos_of_ne_zero hne) (by omega : k - t.1 < k)
    omega
  exact Fin.ext (by dsimp; omega)

/-! ### 1. Middle-Slice Necessity (`|V| = 2k`) -/

/-- If `2 * k ≤ Fintype.card V` and `SimpleGraph.generalizedJohnsonGraph V k i` admits perfect
state transfer between `u` and `v`, then `Fintype.card V = 2 * k`. -/
theorem card_eq_two_mul_of_johnsonScheme_class_pst
    {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ} (h2k : 2 * k ≤ Fintype.card V)
    {u v : {s : Finset V // s.card = k}}
    (hpst : (SimpleGraph.generalizedJohnsonGraph V k i).HasPerfectStateTransfer u v) :
    Fintype.card V = 2 * k := by
  rcases le_or_gt k i with hik_ge | hik
  · let iso : SimpleGraph.generalizedJohnsonGraph V k i ≃g
        (⊥ : SimpleGraph {s : Finset V // s.card = k}) :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := by simp [SimpleGraph.generalizedJohnsonGraph_eq_bot_of_le V hik_ge] }
    exact False.elim
      (not_hasPerfectStateTransfer_bot u v ((iso.hasPerfectStateTransfer_iff u v).mpr hpst))
  · obtain ⟨τ, hτ⟩ :=
      ((SimpleGraph.generalizedJohnsonGraph V k i).hasPerfectStateTransfer_def u v).mp hpst
    let hsym := AssociationScheme.isSymmAssociationScheme_johnsonSchemeAdj (V := V) h2k
    have hX := adjMatrix_generalizedJohnsonGraph_mem_boseMesner h2k hik
    obtain ⟨t, _, _, ht_ne, hval, _, _, _, _, _, _⟩ :=
      exists_scheme_class_permMatrix_of_pstAt hsym hX hτ
    have ht_last : t = ⟨k, Nat.lt_succ_self k⟩ := valency_one_fin_eq_last h2k ht_ne hval
    rw [AssociationScheme.valency_johnsonSchemeAdj h2k t, ht_last] at hval
    dsimp at hval
    obtain ⟨_, hchoose2⟩ := mul_eq_one.mp hval
    have hk_pos : 1 ≤ k := Nat.succ_le_of_lt (Nat.zero_lt_of_lt hik)
    have hcard_sub : Fintype.card V - k = k := by
      by_contra hne
      have hlt2 := two_le_choose_of_lt hk_pos (by omega : k < Fintype.card V - k)
      omega
    omega

/-! ### 2. Kneser Graph PST Characterization and `k = 0` Boundary Note -/

/-- At `k = 0` on `Fin 0`, `SimpleGraph.kneserGraph (Fin 0) 0` has only one vertex and admits no
perfect state transfer. -/
theorem not_exists_hasPerfectStateTransfer_kneserGraph_fin_zero :
    ¬ ∃ u v : {s : Finset (Fin 0) // s.card = 0},
      (SimpleGraph.kneserGraph (Fin 0) 0).HasPerfectStateTransfer u v := by
  rintro ⟨u, v, hpst⟩
  exact hasPerfectStateTransfer_zero_subsingleton u v hpst

/-- Refutation of the unguarded universal Kneser PST equivalence without `1 ≤ k`, witnessed at
`V = Fin 0` and `k = 0`. -/
theorem not_forall_kneserGraph_pst_iff_card_eq_two_mul :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (k : ℕ), 2 * k ≤ Fintype.card V →
      ((∃ u v, (SimpleGraph.kneserGraph V k).HasPerfectStateTransfer u v) ↔
        Fintype.card V = 2 * k)) := by
  intro hall
  have h0 := (hall (Fin 0) 0 (by decide)).mpr (by decide)
  exact not_exists_hasPerfectStateTransfer_kneserGraph_fin_zero h0

/-- When `1 ≤ k`, `SimpleGraph.kneserGraph V k` admits perfect state transfer between some pair of
vertices if and only if `Fintype.card V = 2 * k`. -/
theorem exists_hasPerfectStateTransfer_kneserGraph_iff
    {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (hk : 1 ≤ k) :
    (∃ u v, (SimpleGraph.kneserGraph V k).HasPerfectStateTransfer u v) ↔
      Fintype.card V = 2 * k := by
  constructor
  · rintro ⟨u, v, hpst⟩
    have hpst0 := (hasPerfectStateTransfer_kneser_iff_generalizedJohnson_zero k u v).mp hpst
    exact card_eq_two_mul_of_hasPerfectStateTransfer_generalizedJohnsonGraph hpst0
  · intro hn
    obtain ⟨s₀, -, hs₀⟩ := (Finset.univ : Finset V).exists_subset_card_eq
      (by rw [Finset.card_univ]; omega : k ≤ (Finset.univ : Finset V).card)
    let u : {s : Finset V // s.card = k} := ⟨s₀, hs₀⟩
    exact ⟨u, SimpleGraph.johnsonComplementVertex hn u,
      SimpleGraph.hasPerfectStateTransfer_kneserGraph_of_card_eq_two_mul hk hn u⟩

/-- Unconditional Kneser PST characterization for all `k : ℕ`: `SimpleGraph.kneserGraph V k`
admits perfect state transfer if and only if `Fintype.card V = 2 * k` and `1 ≤ k`. -/
theorem exists_hasPerfectStateTransfer_kneserGraph_iff_unconditional
    {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    (∃ u v, (SimpleGraph.kneserGraph V k).HasPerfectStateTransfer u v) ↔
      Fintype.card V = 2 * k ∧ 1 ≤ k := by
  constructor
  · rintro ⟨u, v, hpst⟩
    have hk : 1 ≤ k := by
      by_contra! hk0
      obtain rfl : k = 0 := Nat.lt_one_iff.mp hk0
      exact hasPerfectStateTransfer_zero_subsingleton u v hpst
    exact ⟨(exists_hasPerfectStateTransfer_kneserGraph_iff hk).mp ⟨u, v, hpst⟩, hk⟩
  · rintro ⟨hn, hk⟩
    exact (exists_hasPerfectStateTransfer_kneserGraph_iff hk).mpr hn

/-! ### 3. Idempotent Sign Partition for the Middle-Slice Kneser Involution -/

private lemma johnson_kneser_mul_idempotent_sign {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hn : Fintype.card V = 2 * k) (j : Fin (k + 1)) (s : ℤ) :
    (AssociationScheme.johnsonSchemeAdj V k ⟨k, Nat.lt_succ_self k⟩ *
        AssociationScheme.johnsonSchemeIdempotent V k j =
      (s : ℂ) • AssociationScheme.johnsonSchemeIdempotent V k j) ↔
    (-1 : ℤ) ^ j.1 = s := by
  have h2k : 2 * k ≤ Fintype.card V := by omega
  have hE := AssociationScheme.isPrimitiveIdempotentBasis_johnsonSchemeIdempotent (V := V) h2k
  rw [AssociationScheme.johnsonSchemeAdj_mul_idempotent h2k ⟨k, Nat.lt_succ_self k⟩ j, hn,
    AssociationScheme.eberleinEigenvalue_two_mul_self k j.1 (Nat.lt_succ_iff.mp j.isLt)]
  constructor
  · intro heq
    have hzero : ((((-1 : ℤ) ^ j.1 : ℤ) : ℂ) - (s : ℂ)) •
        AssociationScheme.johnsonSchemeIdempotent V k j = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact heq
    have hsc : ((((-1 : ℤ) ^ j.1 : ℤ) : ℂ) - (s : ℂ)) = 0 :=
      (smul_eq_zero.mp hzero).resolve_right (hE.ne_zero j)
    exact Int.cast_injective (sub_eq_zero.mp hsc)
  · intro heq
    rw [heq]

/-- When `Fintype.card V = 2 * k`, a harmonic index `j : Fin (k + 1)` belongs to the positive
sign set `schemeIdempotentPosSet` of the Kneser adjacency matrix `A_k` if and only if `Even j.1`. -/
theorem mem_schemeIdempotentPosSet_johnson_kneser_iff
    {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (hn : Fintype.card V = 2 * k)
    (j : Fin (k + 1)) :
    j ∈ schemeIdempotentPosSet
        (AssociationScheme.johnsonSchemeAdj V k ⟨k, Nat.lt_succ_self k⟩)
        (AssociationScheme.johnsonSchemeIdempotent V k) ↔ Even j.1 := by
  rw [mem_schemeIdempotentPosSet_iff]
  have h := johnson_kneser_mul_idempotent_sign (V := V) hn j 1
  rw [Int.cast_one, one_smul] at h
  rw [h]
  rcases Nat.even_or_odd j.1 with hj | hj
  · simp [hj, hj.neg_one_pow]
  · simp [Nat.not_even_iff_odd.mpr hj, hj.neg_one_pow]

/-- When `Fintype.card V = 2 * k`, a harmonic index `j : Fin (k + 1)` belongs to the negative
sign set `schemeIdempotentNegSet` of the Kneser adjacency matrix `A_k` if and only if `Odd j.1`. -/
theorem mem_schemeIdempotentNegSet_johnson_kneser_iff
    {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (hn : Fintype.card V = 2 * k)
    (j : Fin (k + 1)) :
    j ∈ schemeIdempotentNegSet
        (AssociationScheme.johnsonSchemeAdj V k ⟨k, Nat.lt_succ_self k⟩)
        (AssociationScheme.johnsonSchemeIdempotent V k) ↔ Odd j.1 := by
  rw [mem_schemeIdempotentNegSet_iff]
  have h := johnson_kneser_mul_idempotent_sign (V := V) hn j (-1)
  rw [Int.cast_neg, Int.cast_one, neg_one_smul] at h
  rw [h]
  rcases Nat.even_or_odd j.1 with hj | hj
  · simp [Nat.not_odd_iff_even.mpr hj, hj.neg_one_pow]
  · simp [hj, hj.neg_one_pow]

/-- If `Fintype.card V = 2 * k`, `i < k`, and `SimpleGraph.generalizedJohnsonGraph V k i` admits
PST from `u` to `v` at `τ` with `quantumWalk τ = γ • johnsonSchemeAdj V k t`, then `t` is the
last class `⟨k, Nat.lt_succ_self k⟩` (the Kneser class). -/
theorem perm_class_eq_last_of_middleGeneralizedJohnsonGraph_pstAt
    {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ} (hn : Fintype.card V = 2 * k)
    (hik : i < k) {u v : {s : Finset V // s.card = k}} {τ : ℝ} {γ : ℂ} {t : Fin (k + 1)}
    (hpst : (SimpleGraph.generalizedJohnsonGraph V k i).HasPerfectStateTransferAt u v τ)
    (hwalk : (SimpleGraph.generalizedJohnsonGraph V k i).quantumWalk τ =
      γ • AssociationScheme.johnsonSchemeAdj V k t) :
    t = ⟨k, Nat.lt_succ_self k⟩ := by
  have h2k : 2 * k ≤ Fintype.card V := by omega
  let hsym := AssociationScheme.isSymmAssociationScheme_johnsonSchemeAdj (V := V) h2k
  have hX := adjMatrix_generalizedJohnsonGraph_mem_boseMesner h2k hik
  obtain ⟨⟨t₀, _, ht₀_uniq⟩, ⟨t₁, _, γ₁, ht₁_ne, hval₁, _, _, _, _, _, hwalk₁⟩⟩ :=
    hsym.exists_permMatrix_of_hasPerfectStateTransferAt hX hpst
  have ht_eq : t = t₁ := (ht₀_uniq t ⟨γ, hwalk⟩).trans (ht₀_uniq t₁ ⟨γ₁, hwalk₁⟩).symm
  rw [ht_eq]
  exact valency_one_fin_eq_last h2k ht₁_ne hval₁

/-! ### 4. Elimination of Middle-Slice Classes (`1 ≤ i < k`) -/

private lemma middleGeneralizedJohnsonGraph_pst_partition
    {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ} (hn : Fintype.card V = 2 * k)
    (hi : 1 ≤ i) (hik : i < k) {u v : {s : Finset V // s.card = k}}
    (hpst : (SimpleGraph.generalizedJohnsonGraph V k i).HasPerfectStateTransfer u v) :
    let lam : Fin (k + 1) → ℤ :=
      fun j ↦ AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i j.1
    (∀ j : Fin (k + 1), Even j.1 →
      emultiplicity (2 : ℤ) (middleJohnsonEigenvalueDiffGcd k i) <
        emultiplicity (2 : ℤ) (lam 0 - lam j)) ∧
    emultiplicity (2 : ℤ) (2 * (k.choose i : ℤ) * ((k - 1).choose i : ℤ)) =
      emultiplicity (2 : ℤ) (middleJohnsonEigenvalueDiffGcd k i) := by
  obtain ⟨τ, hτ⟩ :=
    ((SimpleGraph.generalizedJohnsonGraph V k i).hasPerfectStateTransfer_def u v).mp hpst
  have hk_gt_one : 1 < k := lt_of_le_of_lt hi hik
  have hk1 : 1 ≤ k := Nat.le_of_lt hk_gt_one
  have h2k : 2 * k ≤ Fintype.card V := by omega
  let hsym := AssociationScheme.isSymmAssociationScheme_johnsonSchemeAdj (V := V) h2k
  let hE := AssociationScheme.isPrimitiveIdempotentBasis_johnsonSchemeIdempotent (V := V) h2k
  have hX := adjMatrix_generalizedJohnsonGraph_mem_boseMesner h2k hik
  obtain ⟨t, _, γ, _, _, _, _, _, _, _, hwalk⟩ :=
    exists_scheme_class_permMatrix_of_pstAt hsym hX hτ
  have ht_eq := perm_class_eq_last_of_middleGeneralizedJohnsonGraph_pstAt hn hik hτ hwalk
  subst ht_eq
  let lam : Fin (k + 1) → ℤ :=
    fun j ↦ AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i j.1
  have hlam : ∀ j : Fin (k + 1),
      (SimpleGraph.generalizedJohnsonGraph V k i).adjMatrix ℂ *
          AssociationScheme.johnsonSchemeIdempotent V k j =
        (lam j : ℂ) • AssociationScheme.johnsonSchemeIdempotent V k j := fun j ↦ by
    rw [adjMatrix_generalizedJohnsonGraph_eq_johnsonSchemeAdj hik,
      AssociationScheme.johnsonSchemeAdj_mul_idempotent h2k ⟨k - i, by omega⟩ j, hn]
    simp [lam, AssociationScheme.generalizedJohnsonEigenvalue_def]
  obtain ⟨_, _, _, _, _, hpos_ord, hneg_ord⟩ :=
    ord_two_partition_of_scheme_pstAt hsym hE hX hτ hwalk hlam
  rw [← middleJohnsonEigenvalueDiffGcd_def] at hpos_ord hneg_ord
  have hord_01 := hneg_ord ⟨1, Nat.lt_succ_of_lt hk_gt_one⟩
    ((mem_schemeIdempotentNegSet_johnson_kneser_iff hn ⟨1, Nat.lt_succ_of_lt hk_gt_one⟩).mpr
      (by decide : Odd 1))
  change emultiplicity (2 : ℤ)
      (AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i 0 -
        AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i 1) =
      emultiplicity (2 : ℤ) (middleJohnsonEigenvalueDiffGcd k i) at hord_01
  rw [generalizedJohnsonEigenvalue_two_mul_zero_sub_one hk1 hik.le] at hord_01
  exact ⟨fun j hj ↦ hpos_ord j ((mem_schemeIdempotentPosSet_johnson_kneser_iff hn j).mpr hj),
    hord_01⟩

/-- When `Fintype.card V = 2 * k`, `1 ≤ i < k`, and `Even (k.choose i)`, the generalized Johnson
graph `SimpleGraph.generalizedJohnsonGraph V k i` admits no perfect state transfer. -/
theorem not_hasPerfectStateTransfer_of_even_choose
    {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ} (hn : Fintype.card V = 2 * k)
    (hi : 1 ≤ i) (hik : i < k) (heven : Even (k.choose i))
    (u v : {s : Finset V // s.card = k}) :
    ¬ (SimpleGraph.generalizedJohnsonGraph V k i).HasPerfectStateTransfer u v := by
  intro hpst
  have hk1 : 1 ≤ k := Nat.le_of_lt (lt_of_le_of_lt hi hik)
  obtain ⟨_, hord_01⟩ := middleGeneralizedJohnsonGraph_pst_partition hn hi hik hpst
  have hdvd :
      middleJohnsonEigenvalueDiffGcd k i ∣
        AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i k -
          AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i (k - 1) :=
    middleJohnsonEigenvalueDiffGcd_dvd_sub_sub le_rfl (Nat.sub_le k 1)
  have hle_kk1 :
      emultiplicity (2 : ℤ) (middleJohnsonEigenvalueDiffGcd k i) ≤
        emultiplicity (2 : ℤ)
          (AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i k -
            AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i (k - 1)) :=
    emultiplicity_le_emultiplicity_of_dvd_right hdvd
  rw [generalizedJohnsonEigenvalue_two_mul_self_sub_pred hk1 hik.le] at hle_kk1
  set a : ℤ := 2 * (-1 : ℤ) ^ (k - i) * ((k - 1).choose i : ℤ)
  have ha_ne : a ≠ 0 := by
    have hpos_ch : 0 < (k - 1).choose i := Nat.choose_pos (by omega : i ≤ k - 1)
    have hpow_ne : (-1 : ℤ) ^ (k - i) ≠ 0 := pow_ne_zero _ (by decide)
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpow_ne) (Int.natCast_ne_zero.mpr hpos_ch.ne')
  have hfin_a : FiniteMultiplicity (2 : ℤ) a :=
    Int.finiteMultiplicity_iff.mpr ⟨by decide, ha_ne⟩
  obtain ⟨c, hc⟩ := even_iff_two_dvd.mp heven
  have h2a_dvd :
      2 * a ∣ 2 * (k.choose i : ℤ) * ((k - 1).choose i : ℤ) := by
    refine ⟨(-1 : ℤ) ^ (k - i) * (c : ℤ), ?_⟩
    have hsq : (-1 : ℤ) ^ (k - i) * (-1 : ℤ) ^ (k - i) = 1 := by
      rw [← mul_pow]; simp
    dsimp [a]; rw [hc]; push_cast
    calc
      2 * (2 * (c : ℤ)) * ((k - 1).choose i : ℤ) =
          (2 * (2 * (c : ℤ)) * ((k - 1).choose i : ℤ)) *
            ((-1 : ℤ) ^ (k - i) * (-1 : ℤ) ^ (k - i)) := by rw [hsq, mul_one]
      _ = 2 * (2 * (-1 : ℤ) ^ (k - i) * ((k - 1).choose i : ℤ)) *
            ((-1 : ℤ) ^ (k - i) * (c : ℤ)) := by ring
  have hlt_a : emultiplicity (2 : ℤ) a < emultiplicity (2 : ℤ) (2 * a) := by
    conv_rhs =>
      rw [emultiplicity_mul Int.prime_two,
        show emultiplicity (2 : ℤ) (2 : ℤ) = 1 from by
          simpa using emultiplicity_pow_self_of_prime Int.prime_two 1]
    rw [hfin_a.emultiplicity_eq_multiplicity]
    let m : ℕ := _root_.multiplicity (2 : ℤ) a
    change (m : ℕ∞) < 1 + (m : ℕ∞)
    calc
      (m : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self m)
      _ = 1 + (m : ℕ∞) := by push_cast; ring
  have hle_01 :
      emultiplicity (2 : ℤ) (2 * a) ≤
        emultiplicity (2 : ℤ) (middleJohnsonEigenvalueDiffGcd k i) := by
    rw [← hord_01]
    exact emultiplicity_le_emultiplicity_of_dvd_right h2a_dvd
  exact lt_irrefl (emultiplicity (2 : ℤ) a) (lt_of_lt_of_le hlt_a (hle_01.trans hle_kk1))

/-- Whenever `i < k` and `Odd (k.choose i)`, the $2$-adic valuation of the middle-slice
eigenvalue-difference GCD satisfies `emultiplicity 2 (middleJohnsonEigenvalueDiffGcd k i) ≤ 1`. -/
theorem ord_two_middleJohnsonEigenvalueDiffGcd_le_one {k i : ℕ} (hik : i < k)
    (hodd : Odd (k.choose i)) :
    emultiplicity (2 : ℤ) (middleJohnsonEigenvalueDiffGcd k i) ≤ 1 := by
  have hdvd :
      middleJohnsonEigenvalueDiffGcd k i ∣
        AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i i -
          AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i (i + 1) :=
    middleJohnsonEigenvalueDiffGcd_dvd_sub_sub hik.le hik
  have hmod := generalizedJohnsonEigenvalue_index_sub_succ_modEq_two hik hodd
  have hnot_dvd4 : ¬ (2 : ℤ) ^ 2 ∣ middleJohnsonEigenvalueDiffGcd k i := by
    intro h4
    have h4diff : (4 : ℤ) ∣
        AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i i -
          AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i (i + 1) :=
      dvd_trans (by simpa using h4) hdvd
    have h0 :
        (AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i i -
          AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i (i + 1)) % 4 = 0 :=
      Int.emod_eq_zero_of_dvd h4diff
    have hmod' :
        (AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i i -
          AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i (i + 1)) % 4 = 2 % 4 := hmod
    omega
  have hlt2 : emultiplicity (2 : ℤ) (middleJohnsonEigenvalueDiffGcd k i) < (2 : ℕ) :=
    emultiplicity_lt_iff_not_dvd.mpr hnot_dvd4
  simpa using hlt2

/-- When `Fintype.card V = 2 * k`, `1 ≤ i < k`, `Odd (k.choose i)`, and
`Even ((k - 1).choose i)`, the generalized Johnson graph `SimpleGraph.generalizedJohnsonGraph V k i`
admits no perfect state transfer. -/
theorem not_hasPerfectStateTransfer_of_odd_choose_of_even_pred_choose
    {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ} (hn : Fintype.card V = 2 * k)
    (hi : 1 ≤ i) (hik : i < k) (hk_odd : Odd (k.choose i)) (hk1_even : Even ((k - 1).choose i))
    (u v : {s : Finset V // s.card = k}) :
    ¬ (SimpleGraph.generalizedJohnsonGraph V k i).HasPerfectStateTransfer u v := by
  intro hpst
  obtain ⟨_, hord_01⟩ := middleGeneralizedJohnsonGraph_pst_partition hn hi hik hpst
  have hle1 : emultiplicity (2 : ℤ) (middleJohnsonEigenvalueDiffGcd k i) ≤ 1 :=
    ord_two_middleJohnsonEigenvalueDiffGcd_le_one hik hk_odd
  obtain ⟨c, hc⟩ := even_iff_two_dvd.mp hk1_even
  have h4_dvd :
      (2 : ℤ) ^ 2 ∣ 2 * (k.choose i : ℤ) * ((k - 1).choose i : ℤ) := by
    rw [hc]
    refine ⟨(k.choose i : ℤ) * (c : ℤ), ?_⟩
    push_cast; ring
  have hge2 :
      ((2 : ℕ) : ℕ∞) ≤ emultiplicity (2 : ℤ) (2 * (k.choose i : ℤ) * ((k - 1).choose i : ℤ)) :=
    pow_dvd_iff_le_emultiplicity.mp h4_dvd
  rw [hord_01] at hge2
  have hcontra : ((2 : ℕ) : ℕ∞) ≤ 1 := hge2.trans hle1
  exact absurd hcontra (by decide)

private lemma not_four_dvd_of_modEq_two {x : ℤ} (hmod : x ≡ 2 [ZMOD 4]) (hdvd : (4 : ℤ) ∣ x) :
    False := by
  have h0 : x % 4 = 0 := Int.emod_eq_zero_of_dvd hdvd
  have h2 : x % 4 = 2 % 4 := hmod
  omega

private lemma four_dvd_sub_of_even_indices
    {k i j₁ j₂ : ℕ} (hj₁ : j₁ ≤ k) (hj₂ : j₂ ≤ k)
    (he₁ : Even j₁) (he₂ : Even j₂)
    (hpos_ord : ∀ j : Fin (k + 1), Even j.1 →
      emultiplicity (2 : ℤ) (middleJohnsonEigenvalueDiffGcd k i) <
        emultiplicity (2 : ℤ)
          (AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i 0 -
            AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i j.1))
    (hα1 : emultiplicity (2 : ℤ) (middleJohnsonEigenvalueDiffGcd k i) = 1) :
    (4 : ℤ) ∣
      AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i j₁ -
        AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i j₂ := by
  have h4_sub : ∀ {j : ℕ} (hj : j ≤ k), Even j →
      (4 : ℤ) ∣
        AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i 0 -
          AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i j := by
    intro j hj hej
    have hlt := hpos_ord ⟨j, Nat.lt_succ_of_le hj⟩ hej
    rw [hα1] at hlt
    have hge2 : ((2 : ℕ) : ℕ∞) ≤
        emultiplicity (2 : ℤ)
          (AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i 0 -
            AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i j) :=
      Order.add_one_le_of_lt (by simpa using hlt)
    simpa using pow_dvd_iff_le_emultiplicity.mpr hge2
  have h1 := h4_sub hj₁ he₁
  have h2 := h4_sub hj₂ he₂
  have hsub :
      (AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i 0 -
          AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i j₂) -
        (AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i 0 -
          AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i j₁) =
        AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i j₁ -
          AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i j₂ := by ring
  exact hsub ▸ dvd_sub h2 h1

/-- When `Fintype.card V = 2 * k`, `1 ≤ i < k`, `Odd (k.choose i)`, and
`Odd ((k - 1).choose i)`, the generalized Johnson graph `SimpleGraph.generalizedJohnsonGraph V k i`
admits no perfect state transfer. -/
theorem not_hasPerfectStateTransfer_of_odd_choose_of_odd_pred_choose
    {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ} (hn : Fintype.card V = 2 * k)
    (hi : 1 ≤ i) (hik : i < k) (hk_odd : Odd (k.choose i)) (hk1_odd : Odd ((k - 1).choose i))
    (u v : {s : Finset V // s.card = k}) :
    ¬ (SimpleGraph.generalizedJohnsonGraph V k i).HasPerfectStateTransfer u v := by
  intro hpst
  obtain ⟨hpos_ord, hord_01⟩ := middleGeneralizedJohnsonGraph_pst_partition hn hi hik hpst
  have hnot_dvd2 : ¬ (2 : ℤ) ∣ ((k.choose i : ℤ) * ((k - 1).choose i : ℤ)) := by
    obtain ⟨s, hs⟩ := hk_odd.mul hk1_odd
    rintro ⟨r, hr⟩
    have hprod : ((k.choose i * (k - 1).choose i : ℕ) : ℤ) = ((2 * s + 1 : ℕ) : ℤ) :=
      congrArg Nat.cast hs
    push_cast at hprod; omega
  have hα1 : emultiplicity (2 : ℤ) (middleJohnsonEigenvalueDiffGcd k i) = 1 := by
    rw [← hord_01, mul_assoc, emultiplicity_mul Int.prime_two,
      show emultiplicity (2 : ℤ) (2 : ℤ) = 1 from by
        simpa using emultiplicity_pow_self_of_prime Int.prime_two 1,
      emultiplicity_eq_zero.mpr hnot_dvd2, add_zero]
  have hi_even : Even i := by
    by_contra hi_not
    rw [Nat.not_even_iff_odd] at hi_not
    rcases Nat.even_or_odd k with hk_even | hk_odd'
    · exact (Nat.not_even_iff_odd.mpr hk_odd) (even_choose_of_even_of_odd hk_even hi_not)
    · have hk1_even : Even (k - 1) := by obtain ⟨m, rfl⟩ := hk_odd'; exact ⟨m, by omega⟩
      exact (Nat.not_even_iff_odd.mpr hk1_odd) (even_choose_of_even_of_odd hk1_even hi_not)
  have hi2 : 2 ≤ i := by obtain ⟨m, rfl⟩ := hi_even; omega
  rcases Nat.even_or_odd k with hk_even | hk_odd'
  · have he1 : Even (k - i + 2) := by
      obtain ⟨a, rfl⟩ := hk_even; obtain ⟨b, rfl⟩ := hi_even; exact ⟨a - b + 1, by omega⟩
    have he2 : Even (k - i) := by
      obtain ⟨a, rfl⟩ := hk_even; obtain ⟨b, rfl⟩ := hi_even; exact ⟨a - b, by omega⟩
    have h4 := four_dvd_sub_of_even_indices (by omega : k - i + 2 ≤ k) (Nat.sub_le k i)
      he1 he2 hpos_ord hα1
    exact not_four_dvd_of_modEq_two
      (generalizedJohnsonEigenvalue_sub_modEq_two_of_even hi hik hk_odd hk1_odd hk_even) h4
  · have he1 : Even (k - i + 1) := by
      obtain ⟨a, rfl⟩ := hk_odd'; obtain ⟨b, rfl⟩ := hi_even; exact ⟨a - b + 1, by omega⟩
    have he2 : Even (k - i - 1) := by
      obtain ⟨a, rfl⟩ := hk_odd'; obtain ⟨b, rfl⟩ := hi_even; exact ⟨a - b, by omega⟩
    have h4 := four_dvd_sub_of_even_indices (by omega : k - i + 1 ≤ k) (by omega : k - i - 1 ≤ k)
      he1 he2 hpos_ord hα1
    exact not_four_dvd_of_modEq_two
      (generalizedJohnsonEigenvalue_sub_modEq_two_of_odd hi hik hk_odd hk1_odd hk_odd') h4

/-! ### 5. Main Classification Theorem and `k = 0` Boundary Note -/

/-- At `k = 0`, `i = 0` on `Fin 0`, `SimpleGraph.generalizedJohnsonGraph (Fin 0) 0 0` has only one
vertex and admits no perfect state transfer. -/
theorem not_exists_hasPerfectStateTransfer_generalizedJohnsonGraph_fin_zero :
    ¬ ∃ u v : {s : Finset (Fin 0) // s.card = 0},
      (SimpleGraph.generalizedJohnsonGraph (Fin 0) 0 0).HasPerfectStateTransfer u v := by
  rintro ⟨u, v, hpst⟩
  exact hasPerfectStateTransfer_zero_subsingleton u v hpst

/-- Refutation of the unguarded universal generalized-Johnson PST classification without `1 ≤ k`,
witnessed at `V = Fin 0`, `k = 0`, `i = 0`. -/
theorem not_forall_generalizedJohnsonGraph_pst_iff_card_eq_two_mul :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (k i : ℕ),
      2 * k ≤ Fintype.card V → i ≤ k →
        ((∃ u v, (SimpleGraph.generalizedJohnsonGraph V k i).HasPerfectStateTransfer u v) ↔
          Fintype.card V = 2 * k ∧ i = 0)) := by
  intro hall
  have h0 := (hall (Fin 0) 0 0 (by decide) (by decide)).mpr ⟨by decide, rfl⟩
  exact not_exists_hasPerfectStateTransfer_generalizedJohnsonGraph_fin_zero h0

/-- When `1 ≤ k`, `SimpleGraph.generalizedJohnsonGraph V k i` admits perfect state transfer
between some pair of vertices if and only if `Fintype.card V = 2 * k` and `i = 0`. -/
theorem exists_hasPerfectStateTransfer_generalizedJohnsonGraph_iff
    {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ} (hk : 1 ≤ k) :
    (∃ u v, (SimpleGraph.generalizedJohnsonGraph V k i).HasPerfectStateTransfer u v) ↔
      Fintype.card V = 2 * k ∧ i = 0 := by
  constructor
  · rintro ⟨u, v, hpst⟩
    have hn : Fintype.card V = 2 * k :=
      card_eq_two_mul_of_hasPerfectStateTransfer_generalizedJohnsonGraph hpst
    have hik : i < k := by
      by_contra! hik_ge
      let iso : SimpleGraph.generalizedJohnsonGraph V k i ≃g
          (⊥ : SimpleGraph {s : Finset V // s.card = k}) :=
        { toEquiv := Equiv.refl _
          map_rel_iff' := by simp [SimpleGraph.generalizedJohnsonGraph_eq_bot_of_le V hik_ge] }
      exact not_hasPerfectStateTransfer_bot u v ((iso.hasPerfectStateTransfer_iff u v).mpr hpst)
    have hi0 : i = 0 := by
      by_contra hi_ne
      have hi : 1 ≤ i := Nat.pos_of_ne_zero hi_ne
      rcases Nat.even_or_odd (k.choose i) with hk_even | hk_odd
      · exact not_hasPerfectStateTransfer_of_even_choose hn hi hik hk_even u v hpst
      · rcases Nat.even_or_odd ((k - 1).choose i) with hk1_even | hk1_odd
        · exact not_hasPerfectStateTransfer_of_odd_choose_of_even_pred_choose
            hn hi hik hk_odd hk1_even u v hpst
        · exact not_hasPerfectStateTransfer_of_odd_choose_of_odd_pred_choose
            hn hi hik hk_odd hk1_odd u v hpst
    exact ⟨hn, hi0⟩
  · rintro ⟨hn, rfl⟩
    obtain ⟨u, v, hpst⟩ := (exists_hasPerfectStateTransfer_kneserGraph_iff hk).mpr hn
    exact ⟨u, v, (hasPerfectStateTransfer_kneser_iff_generalizedJohnson_zero k u v).mp hpst⟩

/-- Unconditional generalized-Johnson PST classification for all `k i : ℕ`:
`SimpleGraph.generalizedJohnsonGraph V k i` admits perfect state transfer between some pair of
vertices if and only if `Fintype.card V = 2 * k`, `1 ≤ k`, and `i = 0`. -/
theorem exists_hasPerfectStateTransfer_generalizedJohnsonGraph_iff_unconditional
    {V : Type*} [Fintype V] [DecidableEq V] (k i : ℕ) :
    (∃ u v, (SimpleGraph.generalizedJohnsonGraph V k i).HasPerfectStateTransfer u v) ↔
      Fintype.card V = 2 * k ∧ 1 ≤ k ∧ i = 0 := by
  constructor
  · rintro ⟨u, v, hpst⟩
    have hk : 1 ≤ k := by
      by_contra! hk0
      obtain rfl : k = 0 := Nat.lt_one_iff.mp hk0
      exact hasPerfectStateTransfer_zero_subsingleton u v hpst
    obtain ⟨hn, hi⟩ :=
      (exists_hasPerfectStateTransfer_generalizedJohnsonGraph_iff hk).mp ⟨u, v, hpst⟩
    exact ⟨hn, hk, hi⟩
  · rintro ⟨hn, hk, hi⟩
    exact (exists_hasPerfectStateTransfer_generalizedJohnsonGraph_iff hk).mpr ⟨hn, hi⟩

/-- Vertex-pair characterization when `1 ≤ k`: `SimpleGraph.generalizedJohnsonGraph V k i` admits
perfect state transfer between `u` and `v` if and only if `Fintype.card V = 2 * k`, `i = 0`, and
`v.1 = Finset.univ \ u.1`. -/
theorem hasPerfectStateTransfer_generalizedJohnsonGraph_iff
    {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ} (hk : 1 ≤ k)
    (u v : {s : Finset V // s.card = k}) :
    (SimpleGraph.generalizedJohnsonGraph V k i).HasPerfectStateTransfer u v ↔
      Fintype.card V = 2 * k ∧ i = 0 ∧ v.1 = Finset.univ \ u.1 := by
  constructor
  · intro hpst
    obtain ⟨hn, hi⟩ :=
      (exists_hasPerfectStateTransfer_generalizedJohnsonGraph_iff hk).mp ⟨u, v, hpst⟩
    exact ⟨hn, hi, val_eq_sdiff_univ_of_hasPerfectStateTransfer_generalizedJohnsonGraph hpst⟩
  · rintro ⟨hn, rfl, hv⟩
    have hv_eq : v = SimpleGraph.johnsonComplementVertex hn u :=
      Subtype.ext (by rw [hv, SimpleGraph.johnsonComplementVertex_val])
    rw [hv_eq]
    exact (hasPerfectStateTransfer_kneser_iff_generalizedJohnson_zero k u _).mp
      (SimpleGraph.hasPerfectStateTransfer_kneserGraph_of_card_eq_two_mul hk hn u)

end Papers.arxiv_1710_09096
