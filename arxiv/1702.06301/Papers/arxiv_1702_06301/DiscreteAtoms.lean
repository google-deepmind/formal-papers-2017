module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ugo Bindini, "Marginals with finite repulsive cost", arXiv:1702.06301v5 (2017-02-21; Can. J. Math.
72 (2020), 373-391, DOI 10.4153/S0008414X18000664), https://arxiv.org/abs/1702.06301v5. Original
paper copyright (c) 2017 Ugo Bindini, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_1702_06301.Basic

/-!
# Discrete Purely Atomic Symmetric Transport Plans

Formalization of Lemma 5.4 and Proposition 5.5 of Ugo Bindini, *Marginals with finite repulsive
cost* (`arXiv:1702.06301v5`), constructing purely atomic symmetric multi-marginal transport plans
supported away from the diagonal when the largest atom mass satisfies
$(N - 1) b_1 \le \sum_{j = 2}^k b_j$.

## Main declarations

* `exists_splitting_weights_t_lemma`: Lemma 5.4, splitting ordered nonnegative
  atom weights $(b_1, \dots, b_k)$ ($k \ge N + 2$) into $(t_2, \dots, t_k)$ and
  $(b_2 - t_2, \dots, b_k - t_k)$ preserving antitonicity and the inductive mass inequalities.
* `exists_purely_atomic_symmetric_plan`: Proposition 5.5, constructing by
  double induction on $(N, k)$ a finite symmetric measure $P$ on $(\mathbb{R}^d)^N$ with identical
  marginals $\sum_{j = 1}^k b_j \delta_{x_j}$ giving zero mass to an $\alpha$-diagonal region
  $D_\alpha$ ($\alpha > 0$) and supported on $\{x_1, \dots, x_k\}^N$.
* `exists_purely_atomic_symmetric_plan_finite_cost`: finite repulsive cost corollary for every
  repulsive modulus $\omega$.

## Source correspondence

`arXiv:1702.06301v5`, Section 5, Subsection 5.2 ("The number of atoms is greater than $N$"):
* Lemma 5.4 (Equation (10)): `exists_splitting_weights_t_lemma`.
* Proposition 5.5 (Equation (11)): `exists_purely_atomic_symmetric_plan`,
  `exists_purely_atomic_symmetric_plan_finite_cost`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_1702_06301

/-! ### Weight-splitting lemma (Lemma 5.4) -/

private def extendWeights {k : ℕ} (b : Fin k → ℝ) (j : ℕ) : ℝ :=
  if hj : j < k then b ⟨j, hj⟩ else 0

private def tailWeightSum {k : ℕ} (b : Fin k → ℝ) (j : ℕ) : ℝ :=
  ∑ h ∈ Finset.Ico j k, extendWeights b h

private theorem extendWeights_nonneg {k : ℕ} {b : Fin k → ℝ} (hb : ∀ j, 0 ≤ b j) (j : ℕ) :
    0 ≤ extendWeights b j := by
  unfold extendWeights
  split_ifs
  · exact hb _
  · exact le_rfl

private theorem extendWeights_le_zero {k : ℕ} {b : Fin k → ℝ} (hb_nonneg : ∀ j, 0 ≤ b j)
    (hb_anti : Antitone b) (hk : 0 < k) (j : ℕ) :
    extendWeights b j ≤ b ⟨0, hk⟩ := by
  unfold extendWeights
  split_ifs with hj
  · exact hb_anti (Nat.zero_le j)
  · exact hb_nonneg ⟨0, hk⟩

private theorem extendWeights_anti {k : ℕ} {b : Fin k → ℝ} (hb_anti : Antitone b)
    {i j : ℕ} (hij : i ≤ j) (hj : j < k) :
    extendWeights b j ≤ extendWeights b i := by
  have hi : i < k := lt_of_le_of_lt hij hj
  simp only [extendWeights, hi, hj, ↓reduceDIte]
  exact hb_anti hij

private theorem tailWeightSum_nonneg {k : ℕ} {b : Fin k → ℝ} (hb : ∀ j, 0 ≤ b j) (j : ℕ) :
    0 ≤ tailWeightSum b j :=
  Finset.sum_nonneg fun h _ ↦ extendWeights_nonneg hb h

private theorem tailWeightSum_eq_add_tailWeightSum {k : ℕ} (b : Fin k → ℝ)
    {a c : ℕ} (hac : a ≤ c) (hck : c ≤ k) :
    tailWeightSum b a = (∑ h ∈ Finset.Ico a c, extendWeights b h) + tailWeightSum b c := by
  unfold tailWeightSum
  exact (Finset.sum_Ico_consecutive (extendWeights b) hac hck).symm

private theorem tailWeightSum_succ {k : ℕ} (b : Fin k → ℝ) {j : ℕ} (hj : j < k) :
    tailWeightSum b j = extendWeights b j + tailWeightSum b (j + 1) := by
  rw [tailWeightSum_eq_add_tailWeightSum b (Nat.le_succ j) hj, Nat.Ico_succ_singleton,
    Finset.sum_singleton]

private theorem sum_Ico_extendWeights_le_mul_zero {k : ℕ} {b : Fin k → ℝ}
    (hb_nonneg : ∀ j, 0 ≤ b j) (hb_anti : Antitone b) (hk : 0 < k) (m : ℕ) :
    ∑ h ∈ Finset.Ico 1 m, extendWeights b h ≤ ((m - 1 : ℕ) : ℝ) * b ⟨0, hk⟩ := by
  calc
    ∑ h ∈ Finset.Ico 1 m, extendWeights b h
        ≤ ∑ _h ∈ Finset.Ico 1 m, b ⟨0, hk⟩ :=
          Finset.sum_le_sum fun h _ ↦ extendWeights_le_zero hb_nonneg hb_anti hk h
    _ = ((Finset.Ico 1 m).card : ℝ) * b ⟨0, hk⟩ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((m - 1 : ℕ) : ℝ) * b ⟨0, hk⟩ := by rw [Nat.card_Ico]

private def splittingPivotFinset (N : ℕ) {k : ℕ} (b : Fin k → ℝ) : Finset ℕ :=
  (Finset.Icc 1 (N + 1)).filter
    (fun j ↦ ((N + 1 - j : ℕ) : ℝ) * extendWeights b j ≤ tailWeightSum b j)

private theorem mem_splittingPivotFinset_N {N k : ℕ} (hN : 2 ≤ N) (hk : N + 2 ≤ k)
    {b : Fin k → ℝ} (hb_nonneg : ∀ j, 0 ≤ b j) :
    N ∈ splittingPivotFinset N b := by
  dsimp only [splittingPivotFinset]
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  have hsub : N + 1 - N = 1 := by omega
  rw [hsub, Nat.cast_one, one_mul, tailWeightSum_succ b (by omega)]
  linarith [tailWeightSum_nonneg hb_nonneg (N + 1)]

private def splittingPivot {N k : ℕ} (hN : 2 ≤ N) (hk : N + 2 ≤ k)
    {b : Fin k → ℝ} (hb_nonneg : ∀ j, 0 ≤ b j) : ℕ :=
  (splittingPivotFinset N b).min' ⟨N, mem_splittingPivotFinset_N hN hk hb_nonneg⟩

private theorem splittingPivot_ge_one {N k : ℕ} (hN : 2 ≤ N) (hk : N + 2 ≤ k)
    {b : Fin k → ℝ} (hb_nonneg : ∀ j, 0 ≤ b j) :
    1 ≤ splittingPivot hN hk hb_nonneg := by
  have hmem := Finset.min'_mem (splittingPivotFinset N b)
    ⟨N, mem_splittingPivotFinset_N hN hk hb_nonneg⟩
  dsimp only [splittingPivotFinset] at hmem
  rw [Finset.mem_filter, Finset.mem_Icc] at hmem
  exact hmem.1.1

private theorem splittingPivot_le_N {N k : ℕ} (hN : 2 ≤ N) (hk : N + 2 ≤ k)
    {b : Fin k → ℝ} (hb_nonneg : ∀ j, 0 ≤ b j) :
    splittingPivot hN hk hb_nonneg ≤ N :=
  Finset.min'_le _ N (mem_splittingPivotFinset_N hN hk hb_nonneg)

private theorem splittingPivot_spec {N k : ℕ} (hN : 2 ≤ N) (hk : N + 2 ≤ k)
    {b : Fin k → ℝ} (hb_nonneg : ∀ j, 0 ≤ b j) :
    ((N + 1 - splittingPivot hN hk hb_nonneg : ℕ) : ℝ) *
      extendWeights b (splittingPivot hN hk hb_nonneg) ≤
      tailWeightSum b (splittingPivot hN hk hb_nonneg) := by
  have hmem := Finset.min'_mem (splittingPivotFinset N b)
    ⟨N, mem_splittingPivotFinset_N hN hk hb_nonneg⟩
  dsimp only [splittingPivotFinset] at hmem
  rw [Finset.mem_filter] at hmem
  exact hmem.2

private theorem splittingPivot_minimal {N k : ℕ} (hN : 2 ≤ N) (hk : N + 2 ≤ k)
    {b : Fin k → ℝ} (hb_nonneg : ∀ j, 0 ≤ b j) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j < splittingPivot hN hk hb_nonneg) :
    tailWeightSum b j < ((N + 1 - j : ℕ) : ℝ) * extendWeights b j := by
  have hjN := splittingPivot_le_N hN hk hb_nonneg
  by_contra hle
  push Not at hle
  have hmem : j ∈ splittingPivotFinset N b := by
    rw [splittingPivotFinset, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hj1, by omega⟩, hle⟩
  exact not_lt_of_ge (Finset.min'_le _ j hmem) hj2

private theorem splittingDelta_mul_le_tailWeightSum {N k : ℕ} (hN : 2 ≤ N) (hk : N + 2 ≤ k)
    {b : Fin k → ℝ} (hb_nonneg : ∀ j, 0 ≤ b j) (hb_anti : Antitone b)
    (hcond : ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ ≤ tailWeightSum b 1) :
    let jbar := splittingPivot hN hk hb_nonneg
    let delta := (tailWeightSum b 1 - ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩) / (N : ℝ)
    delta * ((N + 1 - jbar : ℕ) : ℝ) ≤ tailWeightSum b jbar := by
  intro jbar delta
  have hj1 : 1 ≤ jbar := splittingPivot_ge_one hN hk hb_nonneg
  have hjN : jbar ≤ N := splittingPivot_le_N hN hk hb_nonneg
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp1 : tailWeightSum b 1 =
      (∑ h ∈ Finset.Ico 1 jbar, extendWeights b h) + tailWeightSum b jbar :=
    tailWeightSum_eq_add_tailWeightSum b hj1 (by omega)
  have hS1_le : ∑ h ∈ Finset.Ico 1 jbar, extendWeights b h ≤
      ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ := by
    calc
      ∑ h ∈ Finset.Ico 1 jbar, extendWeights b h
          ≤ ((jbar - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ :=
            sum_Ico_extendWeights_le_mul_zero hb_nonneg hb_anti (by omega) jbar
      _ ≤ ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ := by
            have hcast : ((jbar - 1 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
              exact_mod_cast (show jbar - 1 ≤ N - 1 by omega)
            exact mul_le_mul_of_nonneg_right hcast (hb_nonneg _)
  have hjbar_cast : ((N + 1 - jbar : ℕ) : ℝ) + ((jbar - 1 : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast (show N + 1 - jbar + (jbar - 1) = N by omega)
  have hsub_nonneg : 0 ≤ tailWeightSum b 1 - ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ :=
    sub_nonneg.mpr hcond
  have hjbar_sub1_nonneg : (0 : ℝ) ≤ ((jbar - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmain : (tailWeightSum b 1 - ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩) *
      ((N + 1 - jbar : ℕ) : ℝ) ≤ (N : ℝ) * tailWeightSum b jbar := by
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos]
  linarith

private theorem splittingDelta_eq_zero_of_tailWeightSum_eq_zero {N k : ℕ} (hN : 2 ≤ N)
    (hk : N + 2 ≤ k) {b : Fin k → ℝ} (hb_nonneg : ∀ j, 0 ≤ b j) (hb_anti : Antitone b)
    (hcond : ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ ≤ tailWeightSum b 1)
    (hpj : tailWeightSum b (splittingPivot hN hk hb_nonneg) = 0) :
    (tailWeightSum b 1 - ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩) / (N : ℝ) = 0 := by
  have hj1 : 1 ≤ splittingPivot hN hk hb_nonneg := splittingPivot_ge_one hN hk hb_nonneg
  have hjN : splittingPivot hN hk hb_nonneg ≤ N := splittingPivot_le_N hN hk hb_nonneg
  have hp1 : tailWeightSum b 1 ≤ ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ := by
    rw [tailWeightSum_eq_add_tailWeightSum b hj1 (by omega), hpj, add_zero]
    calc
      ∑ h ∈ Finset.Ico 1 (splittingPivot hN hk hb_nonneg), extendWeights b h
          ≤ ((splittingPivot hN hk hb_nonneg - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ :=
            sum_Ico_extendWeights_le_mul_zero hb_nonneg hb_anti (by omega)
              (splittingPivot hN hk hb_nonneg)
      _ ≤ ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ := by
            have hcast : ((splittingPivot hN hk hb_nonneg - 1 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
              exact_mod_cast (show splittingPivot hN hk hb_nonneg - 1 ≤ N - 1 by omega)
            exact mul_le_mul_of_nonneg_right hcast (hb_nonneg _)
  have heq : tailWeightSum b 1 = ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ := le_antisymm hp1 hcond
  simp [heq]

/-- Lemma 5.4: splitting ordered non-negative weights `(b_0, b_1, ..., b_{k-1})`
with `k ≥ N + 2` and `(N - 1) * b_0 ≤ ∑_{j = 1}^{k - 1} b_j` into weights `(t_1, ..., t_{k-1})`
and `(b_1 - t_1, ..., b_{k-1} - t_{k-1})` preserving antitonicity and the inductive mass
inequalities. -/
theorem exists_splitting_weights_t_lemma {N k : ℕ} (hN : 2 ≤ N) (hk : N + 2 ≤ k)
    (b : Fin k → ℝ) (hb_nonneg : ∀ j, 0 ≤ b j) (hb_anti : Antitone b)
    (hcond : ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ ≤
      ∑ j ∈ Finset.Ico 1 k, if hj : j < k then b ⟨j, hj⟩ else 0) :
    ∃ t : Fin k → ℝ,
      t ⟨0, by omega⟩ = 0 ∧
      (∑ j ∈ Finset.Ico 1 k, if hj : j < k then t ⟨j, hj⟩ else 0) =
        ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ ∧
      (∀ (j : ℕ) (hj : j < k), 1 ≤ j → 0 ≤ t ⟨j, hj⟩ ∧ t ⟨j, hj⟩ ≤ b ⟨j, hj⟩) ∧
      (∀ (i j : ℕ) (hi : i < k) (hj : j < k), 1 ≤ i → i ≤ j → t ⟨j, hj⟩ ≤ t ⟨i, hi⟩) ∧
      (∀ (i j : ℕ) (hi : i < k) (hj : j < k), 1 ≤ i → i ≤ j →
        b ⟨j, hj⟩ - t ⟨j, hj⟩ ≤ b ⟨i, hi⟩ - t ⟨i, hi⟩) ∧
      (((N - 2 : ℕ) : ℝ) * t ⟨1, by omega⟩ ≤
        ∑ j ∈ Finset.Ico 2 k, if hj : j < k then t ⟨j, hj⟩ else 0) ∧
      (((N - 1 : ℕ) : ℝ) * (b ⟨1, by omega⟩ - t ⟨1, by omega⟩) ≤
        ∑ j ∈ Finset.Ico 2 k, if hj : j < k then b ⟨j, hj⟩ - t ⟨j, hj⟩ else 0) := by
  have hcond' : ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ ≤ tailWeightSum b 1 := hcond
  let jbar : ℕ := splittingPivot hN hk hb_nonneg
  let delta : ℝ := (tailWeightSum b 1 - ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩) / (N : ℝ)
  let cTail : ℝ := delta * ((N + 1 - jbar : ℕ) : ℝ) / tailWeightSum b jbar
  let t : Fin k → ℝ := fun j ↦
    if (j : ℕ) = 0 then 0
    else if (j : ℕ) < jbar then b j - delta
    else b j * (1 - cTail)
  have hjbar1 : 1 ≤ jbar := splittingPivot_ge_one hN hk hb_nonneg
  have hjbarN : jbar ≤ N := splittingPivot_le_N hN hk hb_nonneg
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hdelta_nonneg : 0 ≤ delta := div_nonneg (sub_nonneg.mpr hcond') (le_of_lt hN_pos)
  have hpjbar_nonneg : 0 ≤ tailWeightSum b jbar := tailWeightSum_nonneg hb_nonneg jbar
  have hdelta_mul_le : delta * ((N + 1 - jbar : ℕ) : ℝ) ≤ tailWeightSum b jbar :=
    splittingDelta_mul_le_tailWeightSum hN hk hb_nonneg hb_anti hcond'
  have hcTail_nonneg : 0 ≤ cTail :=
    div_nonneg (mul_nonneg hdelta_nonneg (Nat.cast_nonneg _)) hpjbar_nonneg
  have hcTail_le_one : cTail ≤ 1 := by
    rcases eq_or_lt_of_le hpjbar_nonneg with hp0 | hp_pos
    · simp [cTail, ← hp0]
    · exact (div_le_one hp_pos).mpr hdelta_mul_le
  have hsum_t : (∑ j ∈ Finset.Ico 1 k, if hj : j < k then t ⟨j, hj⟩ else 0) =
      ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ := by
    have hsplit := Finset.sum_Ico_consecutive
      (fun j ↦ if hj : j < k then t ⟨j, hj⟩ else 0) hjbar1 (show jbar ≤ k by omega)
    rw [← hsplit]
    have hleft : (∑ j ∈ Finset.Ico 1 jbar, if hj : j < k then t ⟨j, hj⟩ else 0) =
        (∑ j ∈ Finset.Ico 1 jbar, extendWeights b j) - ((jbar - 1 : ℕ) : ℝ) * delta := by
      have hcongr : (∑ j ∈ Finset.Ico 1 jbar, if hj : j < k then t ⟨j, hj⟩ else 0) =
          ∑ j ∈ Finset.Ico 1 jbar, (extendWeights b j - delta) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        have hjk : j < k := by omega
        simp [t, extendWeights, hjk, show j ≠ 0 by omega, hj.2]
      rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hright : (∑ j ∈ Finset.Ico jbar k, if hj : j < k then t ⟨j, hj⟩ else 0) =
        tailWeightSum b jbar - delta * ((N + 1 - jbar : ℕ) : ℝ) := by
      have hcongr : (∑ j ∈ Finset.Ico jbar k, if hj : j < k then t ⟨j, hj⟩ else 0) =
          ∑ j ∈ Finset.Ico jbar k, extendWeights b j * (1 - cTail) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        have hnotlt : ¬ j < jbar := not_lt.mpr hj.1
        simp [t, extendWeights, hj.2, show j ≠ 0 by omega, hnotlt]
      rw [hcongr, ← Finset.sum_mul, ← tailWeightSum, mul_sub, mul_one]
      congr 1
      rcases eq_or_lt_of_le hpjbar_nonneg with hp0 | hp_pos
      · have hd0 : delta = 0 :=
          splittingDelta_eq_zero_of_tailWeightSum_eq_zero hN hk hb_nonneg hb_anti hcond' hp0.symm
        simp [cTail, ← hp0, hd0]
      · simp only [cTail, mul_div_cancel₀ _ (ne_of_gt hp_pos)]
    have hp1 : (∑ j ∈ Finset.Ico 1 jbar, extendWeights b j) + tailWeightSum b jbar =
        tailWeightSum b 1 :=
      (tailWeightSum_eq_add_tailWeightSum b hjbar1 (by omega)).symm
    have hjbar_cast : ((jbar - 1 : ℕ) : ℝ) + ((N + 1 - jbar : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast (show jbar - 1 + (N + 1 - jbar) = N by omega)
    have hNdelta : (N : ℝ) * delta = tailWeightSum b 1 - ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ :=
      mul_div_cancel₀ _ (ne_of_gt hN_pos)
    calc
      (∑ j ∈ Finset.Ico 1 jbar, if hj : j < k then t ⟨j, hj⟩ else 0) +
          (∑ j ∈ Finset.Ico jbar k, if hj : j < k then t ⟨j, hj⟩ else 0)
          = ((∑ j ∈ Finset.Ico 1 jbar, extendWeights b j) + tailWeightSum b jbar) -
              (((jbar - 1 : ℕ) : ℝ) + ((N + 1 - jbar : ℕ) : ℝ)) * delta := by
            rw [hleft, hright]
            ring
      _ = tailWeightSum b 1 - (N : ℝ) * delta := by rw [hp1, hjbar_cast]
      _ = ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ := by rw [hNdelta]; ring
  have hbounds : ∀ (j : ℕ) (hj : j < k), 1 ≤ j → 0 ≤ t ⟨j, hj⟩ ∧ t ⟨j, hj⟩ ≤ b ⟨j, hj⟩ := by
    intro j hj hj1
    by_cases hlt : j < jbar
    · have ht_eq : t ⟨j, hj⟩ = b ⟨j, hj⟩ - delta := by
        simp [t, show j ≠ 0 by omega, hlt]
      rw [ht_eq]
      refine ⟨?_, sub_le_self _ hdelta_nonneg⟩
      have hmin := splittingPivot_minimal hN hk hb_nonneg hj1 hlt
      have hp1 : tailWeightSum b 1 ≤ ((j - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ + tailWeightSum b j := by
        rw [tailWeightSum_eq_add_tailWeightSum b hj1 (le_of_lt hj)]
        exact add_le_add_left (sum_Ico_extendWeights_le_mul_zero hb_nonneg hb_anti (by omega) j) _
      have hj_cast : ((N + 1 - j : ℕ) : ℝ) + ((j - 1 : ℕ) : ℝ) = (N : ℝ) := by
        exact_mod_cast (show N + 1 - j + (j - 1) = N by omega)
      have hN_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        exact_mod_cast (show N - 1 + 1 = N by omega)
      have hsub_cast : ((j - 1 : ℕ) : ℝ) + ((N - j : ℕ) : ℝ) = ((N - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show j - 1 + (N - j) = N - 1 by omega)
      have hbj_eq : extendWeights b j = b ⟨j, hj⟩ := by simp [extendWeights, hj]
      rw [hbj_eq] at hmin
      have hNdelta : (N : ℝ) * delta = tailWeightSum b 1 - ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ :=
        mul_div_cancel₀ _ (ne_of_gt hN_pos)
      have hbj_nonneg : 0 ≤ b ⟨j, hj⟩ := hb_nonneg _
      have hb0_nonneg : 0 ≤ b ⟨0, by omega⟩ := hb_nonneg _
      have hj_sub1_nonneg : (0 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hNj_nonneg : (0 : ℝ) ≤ ((N - j : ℕ) : ℝ) := Nat.cast_nonneg _
      have hnum_pos : 0 < (N : ℝ) * (b ⟨j, hj⟩ - delta) := by nlinarith
      exact le_of_lt (pos_of_mul_pos_right hnum_pos (le_of_lt hN_pos))
    · have ht_eq : t ⟨j, hj⟩ = b ⟨j, hj⟩ * (1 - cTail) := by
        simp [t, show j ≠ 0 by omega, hlt]
      rw [ht_eq]
      exact ⟨mul_nonneg (hb_nonneg _) (sub_nonneg.mpr hcTail_le_one),
        mul_le_of_le_one_right (hb_nonneg _) (sub_le_self _ hcTail_nonneg)⟩
  have ht_anti : ∀ (i j : ℕ) (hi : i < k) (hj : j < k), 1 ≤ i → i ≤ j → t ⟨j, hj⟩ ≤ t ⟨i, hi⟩ := by
    have hcross : ∀ (hjbar : jbar < k) (hpred : jbar - 1 < k),
        1 < jbar → t ⟨jbar, hjbar⟩ ≤ t ⟨jbar - 1, hpred⟩ := by
      intro hjbar hpred hjbar_gt
      have h1 : t ⟨jbar - 1, hpred⟩ = b ⟨jbar - 1, hpred⟩ - delta := by
        simp [t, show jbar - 1 ≠ 0 by omega, show jbar - 1 < jbar by omega]
      have h2 : t ⟨jbar, hjbar⟩ = b ⟨jbar, hjbar⟩ * (1 - cTail) := by
        simp [t, show jbar ≠ 0 by omega]
      rw [h1, h2]
      rcases eq_or_lt_of_le hpjbar_nonneg with hp0 | hp_pos
      · have hd0 : delta = 0 :=
          splittingDelta_eq_zero_of_tailWeightSum_eq_zero hN hk hb_nonneg hb_anti hcond' hp0.symm
        have hc0 : cTail = 0 := by simp [cTail, ← hp0]
        rw [hd0, hc0, sub_zero, sub_zero, mul_one]
        exact hb_anti (Nat.sub_le jbar 1)
      · have hmin := splittingPivot_minimal hN hk hb_nonneg (show 1 ≤ jbar - 1 by omega)
          (show jbar - 1 < jbar by omega)
        rw [tailWeightSum_succ b hpred, show jbar - 1 + 1 = jbar by omega] at hmin
        simp only [extendWeights, hpred, ↓reduceDIte] at hmin
        have hspec := splittingPivot_spec hN hk hb_nonneg
        change ((N + 1 - jbar : ℕ) : ℝ) * extendWeights b jbar ≤ tailWeightSum b jbar at hspec
        simp only [extendWeights, hjbar, ↓reduceDIte] at hspec
        have hrem_pos : (0 : ℝ) < ((N + 1 - jbar : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < N + 1 - jbar by omega)
        have hrem_cast : ((N + 1 - (jbar - 1) : ℕ) : ℝ) = ((N + 1 - jbar : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show N + 1 - (jbar - 1) = N + 1 - jbar + 1 by omega)
        rw [hrem_cast] at hmin
        have h_est1 : delta ≤ tailWeightSum b jbar / ((N + 1 - jbar : ℕ) : ℝ) :=
          (le_div_iff₀ hrem_pos).mpr hdelta_mul_le
        have h_factor_nonneg : 0 ≤ 1 - b ⟨jbar, hjbar⟩ * ((N + 1 - jbar : ℕ) : ℝ) /
            tailWeightSum b jbar :=
          sub_nonneg.mpr ((div_le_one hp_pos).mpr (by linarith))
        have h_prod : delta * (1 - b ⟨jbar, hjbar⟩ * ((N + 1 - jbar : ℕ) : ℝ) /
            tailWeightSum b jbar) ≤ tailWeightSum b jbar / ((N + 1 - jbar : ℕ) : ℝ) -
            b ⟨jbar, hjbar⟩ := by
          calc
            delta * (1 - b ⟨jbar, hjbar⟩ * ((N + 1 - jbar : ℕ) : ℝ) / tailWeightSum b jbar)
                ≤ (tailWeightSum b jbar / ((N + 1 - jbar : ℕ) : ℝ)) *
                    (1 - b ⟨jbar, hjbar⟩ * ((N + 1 - jbar : ℕ) : ℝ) / tailWeightSum b jbar) :=
                  mul_le_mul_of_nonneg_right h_est1 h_factor_nonneg
            _ = tailWeightSum b jbar / ((N + 1 - jbar : ℕ) : ℝ) - b ⟨jbar, hjbar⟩ := by
                  field_simp [ne_of_gt hp_pos, ne_of_gt hrem_pos]
        have h_strict : tailWeightSum b jbar / ((N + 1 - jbar : ℕ) : ℝ) < b ⟨jbar - 1, hpred⟩ := by
          rw [div_lt_iff₀ hrem_pos]
          linarith
        have h_cTail : b ⟨jbar, hjbar⟩ * cTail =
            delta * (b ⟨jbar, hjbar⟩ * ((N + 1 - jbar : ℕ) : ℝ) / tailWeightSum b jbar) := by
          simp only [cTail]
          ring
        linarith
    intro i j hi hj hi1 hij
    by_cases hj_lt : j < jbar
    · have hi_lt : i < jbar := lt_of_le_of_lt hij hj_lt
      simp only [t, show i ≠ 0 by omega, show j ≠ 0 by omega, hi_lt, hj_lt, ↓reduceIte]
      exact sub_le_sub_right (hb_anti hij) delta
    · by_cases hi_lt : i < jbar
      · have hjbar_gt : 1 < jbar := by omega
        have hi_le_pred : i ≤ jbar - 1 := by omega
        have hjbar_le_j : jbar ≤ j := le_of_not_gt hj_lt
        have hpart1 : t ⟨jbar - 1, by omega⟩ ≤ t ⟨i, hi⟩ := by
          simp only [t, show i ≠ 0 by omega, show jbar - 1 ≠ 0 by omega,
            hi_lt, show jbar - 1 < jbar by omega, ↓reduceIte]
          exact sub_le_sub_right (hb_anti hi_le_pred) delta
        have hpart2 : t ⟨j, hj⟩ ≤ t ⟨jbar, by omega⟩ := by
          simp only [t, show j ≠ 0 by omega, show jbar ≠ 0 by omega,
            hj_lt, lt_irrefl jbar, ↓reduceIte]
          exact mul_le_mul_of_nonneg_right (hb_anti hjbar_le_j) (sub_nonneg.mpr hcTail_le_one)
        exact le_trans hpart2 (le_trans (hcross (by omega) (by omega) hjbar_gt) hpart1)
      · simp only [t, show i ≠ 0 by omega, show j ≠ 0 by omega, hi_lt, hj_lt, ↓reduceIte]
        exact mul_le_mul_of_nonneg_right (hb_anti hij) (sub_nonneg.mpr hcTail_le_one)
  have hdiff_anti : ∀ (i j : ℕ) (hi : i < k) (hj : j < k), 1 ≤ i → i ≤ j →
      b ⟨j, hj⟩ - t ⟨j, hj⟩ ≤ b ⟨i, hi⟩ - t ⟨i, hi⟩ := by
    have hdiff_tail_le_delta : ∀ (j : ℕ) (hj : j < k), jbar ≤ j →
        b ⟨j, hj⟩ - t ⟨j, hj⟩ ≤ delta := by
      intro j hj hj_ge
      have ht_eq : t ⟨j, hj⟩ = b ⟨j, hj⟩ * (1 - cTail) := by
        simp [t, show j ≠ 0 by omega, show ¬ j < jbar by omega]
      rw [ht_eq]
      have hjbar_lt : jbar < k := by omega
      have hspec := splittingPivot_spec hN hk hb_nonneg
      change ((N + 1 - jbar : ℕ) : ℝ) * extendWeights b jbar ≤ tailWeightSum b jbar at hspec
      simp only [extendWeights, hjbar_lt, ↓reduceDIte] at hspec
      rw [mul_comm] at hspec
      have hbj_le : b ⟨j, hj⟩ ≤ b ⟨jbar, hjbar_lt⟩ := hb_anti hj_ge
      have hmul_le : b ⟨j, hj⟩ * ((N + 1 - jbar : ℕ) : ℝ) ≤ tailWeightSum b jbar :=
        le_trans (mul_le_mul_of_nonneg_right hbj_le (Nat.cast_nonneg _)) hspec
      have heq_sub : b ⟨j, hj⟩ - b ⟨j, hj⟩ * (1 - cTail) =
          delta * (b ⟨j, hj⟩ * ((N + 1 - jbar : ℕ) : ℝ) / tailWeightSum b jbar) := by
        simp only [cTail]
        ring
      rw [heq_sub]
      rcases eq_or_lt_of_le hpjbar_nonneg with hp0 | hp_pos
      · simp [← hp0, hdelta_nonneg]
      · exact mul_le_of_le_one_right hdelta_nonneg ((div_le_one hp_pos).mpr hmul_le)
    intro i j hi hj hi1 hij
    by_cases hj_lt : j < jbar
    · have hi_lt : i < jbar := lt_of_le_of_lt hij hj_lt
      simp [t, show i ≠ 0 by omega, show j ≠ 0 by omega, hi_lt, hj_lt]
    · by_cases hi_lt : i < jbar
      · have hi_eq : b ⟨i, hi⟩ - t ⟨i, hi⟩ = delta := by
          simp [t, show i ≠ 0 by omega, hi_lt]
        rw [hi_eq]
        exact hdiff_tail_le_delta j hj (le_of_not_gt hj_lt)
      · have hi_eq : b ⟨i, hi⟩ - t ⟨i, hi⟩ = b ⟨i, hi⟩ * cTail := by
          simp only [t, show i ≠ 0 by omega, hi_lt, ↓reduceIte]
          ring
        have hj_eq : b ⟨j, hj⟩ - t ⟨j, hj⟩ = b ⟨j, hj⟩ * cTail := by
          simp only [t, show j ≠ 0 by omega, hj_lt, ↓reduceIte]
          ring
        rw [hi_eq, hj_eq]
        exact mul_le_mul_of_nonneg_right (hb_anti hij) hcTail_nonneg
  have hcond_t : ((N - 2 : ℕ) : ℝ) * t ⟨1, by omega⟩ ≤
      ∑ j ∈ Finset.Ico 2 k, if hj : j < k then t ⟨j, hj⟩ else 0 := by
    have hsplit : (∑ j ∈ Finset.Ico 1 k, if hj : j < k then t ⟨j, hj⟩ else 0) =
        t ⟨1, by omega⟩ + ∑ j ∈ Finset.Ico 2 k, if hj : j < k then t ⟨j, hj⟩ else 0 := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k)]
      simp [show 1 < k by omega]
    have ht1_le : t ⟨1, by omega⟩ ≤ b ⟨0, by omega⟩ :=
      le_trans (hbounds 1 (by omega) le_rfl).2 (hb_anti (Nat.zero_le 1))
    have hN_cast : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show N - 2 + 1 = N - 1 by omega)
    have hN1_nonneg : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : ((N - 2 : ℕ) : ℝ) * t ⟨1, by omega⟩ + t ⟨1, by omega⟩ =
        ((N - 1 : ℕ) : ℝ) * t ⟨1, by omega⟩ := by
      calc ((N - 2 : ℕ) : ℝ) * t ⟨1, by omega⟩ + t ⟨1, by omega⟩
          = (((N - 2 : ℕ) : ℝ) + 1) * t ⟨1, by omega⟩ := by ring
        _ = ((N - 1 : ℕ) : ℝ) * t ⟨1, by omega⟩ := by rw [hN_cast]
    nlinarith
  have hcond_diff : ((N - 1 : ℕ) : ℝ) * (b ⟨1, by omega⟩ - t ⟨1, by omega⟩) ≤
      ∑ j ∈ Finset.Ico 2 k, if hj : j < k then b ⟨j, hj⟩ - t ⟨j, hj⟩ else 0 := by
    have hsplit_b : tailWeightSum b 1 =
        b ⟨1, by omega⟩ + ∑ j ∈ Finset.Ico 2 k, if hj : j < k then b ⟨j, hj⟩ else 0 := by
      unfold tailWeightSum extendWeights
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k)]
      simp [show 1 < k by omega]
    have hsplit_t : (∑ j ∈ Finset.Ico 1 k, if hj : j < k then t ⟨j, hj⟩ else 0) =
        t ⟨1, by omega⟩ + ∑ j ∈ Finset.Ico 2 k, if hj : j < k then t ⟨j, hj⟩ else 0 := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k)]
      simp [show 1 < k by omega]
    have hsplit_diff :
        (∑ j ∈ Finset.Ico 2 k, if hj : j < k then b ⟨j, hj⟩ - t ⟨j, hj⟩ else 0) =
          (∑ j ∈ Finset.Ico 2 k, if hj : j < k then b ⟨j, hj⟩ else 0) -
            (∑ j ∈ Finset.Ico 2 k, if hj : j < k then t ⟨j, hj⟩ else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      simp [hj.2]
    have hdiff1_le : b ⟨1, by omega⟩ - t ⟨1, by omega⟩ ≤ delta := by
      by_cases h1_lt : 1 < jbar
      · simp [t, h1_lt]
      · have hjbar1_eq : jbar = 1 := by omega
        have hspec := splittingPivot_spec hN hk hb_nonneg
        change ((N + 1 - jbar : ℕ) : ℝ) * extendWeights b jbar ≤ tailWeightSum b jbar at hspec
        rw [hjbar1_eq] at hspec
        simp only [extendWeights, show 1 < k by omega, ↓reduceDIte] at hspec
        rw [mul_comm] at hspec
        have hsub_eq : b ⟨1, by omega⟩ - t ⟨1, by omega⟩ =
            delta * (b ⟨1, by omega⟩ * ((N + 1 - 1 : ℕ) : ℝ) / tailWeightSum b 1) := by
          simp only [t, hjbar1_eq, one_ne_zero, lt_irrefl 1, ↓reduceIte, cTail]
          ring
        rw [hsub_eq]
        rcases eq_or_lt_of_le hpjbar_nonneg with hp0 | hp_pos
        · rw [hjbar1_eq] at hp0
          simp [← hp0, hdelta_nonneg]
        · rw [hjbar1_eq] at hp_pos
          exact mul_le_of_le_one_right hdelta_nonneg ((div_le_one hp_pos).mpr hspec)
    have hN_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      exact_mod_cast (show N - 1 + 1 = N by omega)
    have hNdelta : (N : ℝ) * delta = tailWeightSum b 1 - ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ :=
      mul_div_cancel₀ _ (ne_of_gt hN_pos)
    have h1 : ((N - 1 : ℕ) : ℝ) * (b ⟨1, by omega⟩ - t ⟨1, by omega⟩) +
        (b ⟨1, by omega⟩ - t ⟨1, by omega⟩) =
        (N : ℝ) * (b ⟨1, by omega⟩ - t ⟨1, by omega⟩) := by
      calc ((N - 1 : ℕ) : ℝ) * (b ⟨1, by omega⟩ - t ⟨1, by omega⟩) +
            (b ⟨1, by omega⟩ - t ⟨1, by omega⟩)
          = (((N - 1 : ℕ) : ℝ) + 1) * (b ⟨1, by omega⟩ - t ⟨1, by omega⟩) := by ring
        _ = (N : ℝ) * (b ⟨1, by omega⟩ - t ⟨1, by omega⟩) := by rw [hN_cast]
    have hle_mul : (N : ℝ) * (b ⟨1, by omega⟩ - t ⟨1, by omega⟩) ≤ (N : ℝ) * delta :=
      mul_le_mul_of_nonneg_left hdiff1_le (le_of_lt hN_pos)
    linarith
  exact ⟨t, by simp [t], hsum_t, hbounds, ht_anti, hdiff_anti, hcond_t, hcond_diff⟩

/-! ### Purely atomic symmetric plans (Proposition 5.5) -/

private theorem exists_pos_dist_le_of_injective {k d : ℕ} (hk : 2 ≤ k)
    {x : Fin k → EuclideanSpace ℝ (Fin d)} (hx_inj : Function.Injective x) :
    ∃ α : ℝ, 0 < α ∧ ∀ u v : Fin k, u ≠ v → α ≤ dist (x u) (x v) := by
  let S : Finset ℝ :=
    Finset.univ.offDiag.image (fun p : Fin k × Fin k ↦ dist (x p.1) (x p.2))
  have hS_ne : S.Nonempty := by
    refine ⟨dist (x ⟨0, by omega⟩) (x ⟨1, by omega⟩), Finset.mem_image.mpr ?_⟩
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_offDiag.mpr ?_, rfl⟩
    refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
    intro h
    have := congrArg Fin.val h
    dsimp at this
    omega
  refine ⟨S.min' hS_ne, ?_, ?_⟩
  · have hmem := Finset.min'_mem S hS_ne
    rcases Finset.mem_image.mp hmem with ⟨p, hp, hp_eq⟩
    rw [Finset.mem_offDiag] at hp
    rw [← hp_eq]
    exact dist_pos.mpr (hx_inj.ne hp.2.2)
  · intro u v huv
    apply Finset.min'_le
    exact Finset.mem_image.mpr
      ⟨(u, v), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, huv⟩, rfl⟩

private theorem finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem measurableSet_pi_univ_range (N k d : ℕ) (x : Fin k → EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (Set.pi Set.univ fun _ : Fin N ↦ Set.range x) :=
  MeasurableSet.univ_pi fun _ ↦ (Set.finite_range x).measurableSet

private theorem preimage_perm_pi_univ_range_compl (N k d : ℕ)
    (x : Fin k → EuclideanSpace ℝ (Fin d)) (σ : Equiv.Perm (Fin N)) :
    (fun z : Fin N → EuclideanSpace ℝ (Fin d) ↦ fun i ↦ z (σ i)) ⁻¹'
      (Set.pi Set.univ fun _ ↦ Set.range x)ᶜ =
    (Set.pi Set.univ fun _ ↦ Set.range x)ᶜ := by
  ext z
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left]
  refine not_congr ⟨fun h i ↦ ?_, fun h i ↦ h (σ i)⟩
  simpa using h (σ.symm i)

private theorem base_case_one_dim {k d : ℕ}
    (x : Fin k → EuclideanSpace ℝ (Fin d)) (b : Fin k → ℝ) :
    ∃ (P : Measure (Fin 1 → EuclideanSpace ℝ (Fin d))) (α : ℝ),
      0 < α ∧ IsFiniteMeasure P ∧ IsSymmetricMeasure P ∧
      (∀ i : Fin 1, P.map (Function.eval i) =
        ∑ j : Fin k, ENNReal.ofReal (b j) • Measure.dirac (x j)) ∧
      P (offDiagonalRegion 1 d α) = 0 ∧
      P (Set.pi Set.univ fun _ ↦ Set.range x)ᶜ = 0 := by
  let P : Measure (Fin 1 → EuclideanSpace ℝ (Fin d)) :=
    ∑ j : Fin k, ENNReal.ofReal (b j) • Measure.dirac (fun _ : Fin 1 ↦ x j)
  refine ⟨P, 1, zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_⟩
    simp only [P, finset_sum_measure_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.sum_lt_top.mpr fun j _ ↦ ENNReal.ofReal_lt_top
  · intro σ
    have hσ : σ = 1 := Subsingleton.elim σ 1
    subst hσ
    simp
  · intro i
    have hmap_sum :
        P.map (Function.eval i) =
          ∑ j : Fin k, (ENNReal.ofReal (b j) •
            Measure.dirac (fun _ : Fin 1 ↦ x j)).map (Function.eval i) := by
      dsimp only [P]
      refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
      rw [Finset.sum_insert ha, Measure.map_add _ _ (measurable_pi_apply i), ih,
        Finset.sum_insert ha]
    rw [hmap_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Measure.map_smul, Measure.map_dirac' (measurable_pi_apply i)]
    exact (measurable_pi_apply i).aemeasurable
  · have hemp : offDiagonalRegion 1 d 1 = ∅ := by
      ext z
      simp only [mem_offDiagonalRegion_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro i j hij
      exact False.elim (hij (Subsingleton.elim i j))
    rw [hemp, measure_empty]
  · simp only [P, finset_sum_measure_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : (fun _ : Fin 1 ↦ x j) ∉ (Set.pi Set.univ fun _ ↦ Set.range x)ᶜ := by
      simp
    rw [Measure.dirac_apply, Set.indicator_of_notMem hnot, mul_zero]

private theorem base_case_next_dim {N d : ℕ} (hN : 2 ≤ N)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (hx_inj : Function.Injective x)
    (b : Fin (N + 1) → ℝ) (hb_anti : Antitone b)
    (hcond : ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ ≤
      ∑ j ∈ Finset.Ico 1 (N + 1), if hj : j < N + 1 then b ⟨j, hj⟩ else 0) :
    ∃ (P : Measure (Fin N → EuclideanSpace ℝ (Fin d))) (α : ℝ),
      0 < α ∧ IsFiniteMeasure P ∧ IsSymmetricMeasure P ∧
      (∀ i : Fin N, P.map (Function.eval i) =
        ∑ j : Fin (N + 1), ENNReal.ofReal (b j) • Measure.dirac (x j)) ∧
      P (offDiagonalRegion N d α) = 0 ∧
      P (Set.pi Set.univ fun _ ↦ Set.range x)ᶜ = 0 := by
  have hNeZero : NeZero N := ⟨by omega⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let B : ℝ := ∑ j : Fin (N + 1), b j
  let a : Fin (N + 1) → ℝ := fun i ↦ (B - (N : ℝ) * b i) / (N : ℝ)
  have ha_nonneg : ∀ i : Fin (N + 1), 0 ≤ a i := by
    intro i
    have hB_split : B = b ⟨0, by omega⟩ +
        ∑ j ∈ Finset.Ico 1 (N + 1), if hj : j < N + 1 then b ⟨j, hj⟩ else 0 := by
      dsimp only [B]
      rw [Fin.sum_univ_succ]
      congr 1
      refine Finset.sum_bij (fun j _ ↦ (j : ℕ) + 1) ?_ ?_ ?_ ?_
      · intro j _
        rw [Finset.mem_Ico]
        exact ⟨by omega, by omega⟩
      · intro j₁ _ j₂ _ heq
        ext
        omega
      · intro m hm
        rw [Finset.mem_Ico] at hm
        refine ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp
        omega
      · intro j _
        simp only [add_lt_add_iff_right, Fin.is_lt, ↓reduceDIte]
        rfl
    have hN_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      exact_mod_cast (show N - 1 + 1 = N by omega)
    have hbi_le : b i ≤ b ⟨0, by omega⟩ := hb_anti (Fin.zero_le i)
    have hNb0 : ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ + b ⟨0, by omega⟩ =
        (N : ℝ) * b ⟨0, by omega⟩ := by
      calc ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ + b ⟨0, by omega⟩
          = (((N - 1 : ℕ) : ℝ) + 1) * b ⟨0, by omega⟩ := by ring
        _ = (N : ℝ) * b ⟨0, by omega⟩ := by rw [hN_cast]
    have hnum_nonneg : 0 ≤ B - (N : ℝ) * b i := by nlinarith
    exact div_nonneg hnum_nonneg (le_of_lt hN_pos)
  have ha_sum_erase : ∀ j : Fin (N + 1), ∑ i ∈ Finset.univ.erase j, a i = b j := by
    intro j
    have hsum_all : ∑ i : Fin (N + 1), a i = B / (N : ℝ) := by
      calc
        ∑ i : Fin (N + 1), (B - (N : ℝ) * b i) / (N : ℝ)
            = (∑ i : Fin (N + 1), (B - (N : ℝ) * b i)) / (N : ℝ) := (Finset.sum_div _ _ _).symm
        _ = (((N + 1 : ℕ) : ℝ) * B - (N : ℝ) * B) / (N : ℝ) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, ← Finset.mul_sum]
        _ = B / (N : ℝ) := by
              push_cast
              field_simp [ne_of_gt hN_pos]
              ring
    have herase : (∑ i ∈ Finset.univ.erase j, a i) + a j = ∑ i : Fin (N + 1), a i :=
      Finset.sum_erase_add Finset.univ a (Finset.mem_univ j)
    have haj : a j = B / (N : ℝ) - b j := by
      dsimp only [a]
      field_simp [ne_of_gt hN_pos]
    linarith
  let y : Fin (N + 1) → Fin N → EuclideanSpace ℝ (Fin d) := fun i r ↦ x (i.succAbove r)
  let P : Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
    ∑ i : Fin (N + 1), ENNReal.ofReal ((N : ℝ) * a i) • symmetrizeMeasure (Measure.dirac (y i))
  obtain ⟨α, hα_pos, hα_dist⟩ := exists_pos_dist_le_of_injective (show 2 ≤ N + 1 by omega) hx_inj
  refine ⟨P, α, hα_pos, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_⟩
    simp only [P, finset_sum_measure_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.ofReal_lt_top
  · refine IsSymmetricMeasure.finset_sum Finset.univ fun i _ ↦ ?_
    exact (isSymmetricMeasure_symmetrizeMeasure (Measure.dirac (y i))).smul _
  · intro m
    have hmap_sum :
        P.map (Function.eval m) =
          ∑ i : Fin (N + 1), (ENNReal.ofReal ((N : ℝ) * a i) •
            symmetrizeMeasure (Measure.dirac (y i))).map (Function.eval m) := by
      dsimp only [P]
      refine Finset.induction_on Finset.univ (by simp) fun u s hu ih ↦ ?_
      rw [Finset.sum_insert hu, Measure.map_add _ _ (measurable_pi_apply m), ih,
        Finset.sum_insert hu]
    rw [hmap_sum]
    have hterm : ∀ i : Fin (N + 1),
        (ENNReal.ofReal ((N : ℝ) * a i) •
          symmetrizeMeasure (Measure.dirac (y i))).map (Function.eval m) =
        ∑ r : Fin N, ENNReal.ofReal (a i) • Measure.dirac (x (i.succAbove r)) := by
      intro i
      rw [Measure.map_smul]
      · rw [map_eval_symmetrizeMeasure, smul_smul, ENNReal.ofReal_mul (le_of_lt hN_pos),
          ENNReal.ofReal_natCast, mul_right_comm,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top N),
          one_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Measure.map_dirac' (measurable_pi_apply r)]
      · exact (measurable_pi_apply m).aemeasurable
    simp_rw [hterm]
    have hreindex : ∀ i : Fin (N + 1),
        (∑ r : Fin N, ENNReal.ofReal (a i) • Measure.dirac (x (i.succAbove r))) =
          ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (a i) • Measure.dirac (x j) := by
      intro i
      refine Finset.sum_bij (fun r _ ↦ i.succAbove r) ?_ ?_ ?_ ?_
      · intro r _
        exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne i r, Finset.mem_univ _⟩
      · intro r₁ _ r₂ _ heq
        exact Fin.succAbove_right_injective heq
      · intro j hj
        rcases Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1 with ⟨r, rfl⟩
        exact ⟨r, Finset.mem_univ _, rfl⟩
      · intro r _
        rfl
    simp_rw [hreindex]
    have hswap :
        (∑ i : Fin (N + 1),
          ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (a i) • Measure.dirac (x j)) =
        ∑ j : Fin (N + 1),
          ∑ i ∈ Finset.univ.erase j, ENNReal.ofReal (a i) • Measure.dirac (x j) := by
      ext s _
      simp only [finset_sum_measure_apply, smul_apply, smul_eq_mul]
      have herase_sub : ∀ (u : Fin (N + 1)) (f : Fin (N + 1) → ℝ≥0∞),
          (∑ v ∈ Finset.univ.erase u, f v) + f u = ∑ v : Fin (N + 1), f v :=
        fun u f ↦ Finset.sum_erase_add Finset.univ f (Finset.mem_univ u)
      have htot1 :
          (∑ i : Fin (N + 1),
            ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (a i) * Measure.dirac (x j) s) +
          (∑ j : Fin (N + 1), ENNReal.ofReal (a j) * Measure.dirac (x j) s) =
          ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), ENNReal.ofReal (a i) * Measure.dirac (x j) s := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ herase_sub i _
      have htot2 :
          (∑ j : Fin (N + 1),
            ∑ i ∈ Finset.univ.erase j, ENNReal.ofReal (a i) * Measure.dirac (x j) s) +
          (∑ j : Fin (N + 1), ENNReal.ofReal (a j) * Measure.dirac (x j) s) =
          ∑ j : Fin (N + 1), ∑ i : Fin (N + 1), ENNReal.ofReal (a i) * Measure.dirac (x j) s := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ herase_sub j _
      have hcomm :
          (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), ENNReal.ofReal (a i) * Measure.dirac (x j) s) =
            ∑ j : Fin (N + 1), ∑ i : Fin (N + 1), ENNReal.ofReal (a i) * Measure.dirac (x j) s :=
        Finset.sum_comm
      rw [hcomm] at htot1
      have hfin : ∑ j : Fin (N + 1), ENNReal.ofReal (a j) * Measure.dirac (x j) s ≠ ⊤ :=
        ne_of_lt (ENNReal.sum_lt_top.mpr fun j _ ↦
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ s))
      exact (ENNReal.add_left_inj hfin).mp (htot1.trans htot2.symm)
    rw [hswap]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ ha_nonneg i), ha_sum_erase j]
  · simp only [P, finset_sum_measure_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [symmetrizeMeasure_measure_of_perm_invariant _ (measurableSet_offDiagonalRegion N d α)
      (preimage_perm_offDiagonalRegion N d α)]
    have hnot : y i ∉ offDiagonalRegion N d α := by
      rw [mem_offDiagonalRegion_iff]
      rintro ⟨r₁, r₂, hr, hlt⟩
      exact not_lt_of_ge
        (hα_dist (i.succAbove r₁) (i.succAbove r₂) (Fin.succAbove_right_injective.ne hr)) hlt
    rw [Measure.dirac_apply, Set.indicator_of_notMem hnot, mul_zero]
  · simp only [P, finset_sum_measure_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [symmetrizeMeasure_measure_of_perm_invariant _
      (measurableSet_pi_univ_range N (N + 1) d x).compl
      (preimage_perm_pi_univ_range_compl N (N + 1) d x)]
    have hnot : y i ∉ (Set.pi Set.univ fun _ ↦ Set.range x)ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left, not_not]
      intro r
      exact ⟨i.succAbove r, rfl⟩
    rw [Measure.dirac_apply, Set.indicator_of_notMem hnot, mul_zero]

private theorem inductive_step_dim {N' k d : ℕ} (hN' : 1 ≤ N') (hk : N' + 3 ≤ k)
    (x : Fin k → EuclideanSpace ℝ (Fin d)) (hx_inj : Function.Injective x)
    (b : Fin k → ℝ) (hb_nonneg : ∀ j, 0 ≤ b j) (hb_anti : Antitone b)
    (hcond : ((N' : ℕ) : ℝ) * b ⟨0, by omega⟩ ≤
      ∑ j ∈ Finset.Ico 1 k, if hj : j < k then b ⟨j, hj⟩ else 0)
    (ih1 : ∀ (x' : Fin (k - 1) → EuclideanSpace ℝ (Fin d)), Function.Injective x' →
      ∀ (b' : Fin (k - 1) → ℝ), (∀ j, 0 ≤ b' j) → Antitone b' →
      (((N' - 1 : ℕ) : ℝ) * b' ⟨0, by omega⟩ ≤
        ∑ j ∈ Finset.Ico 1 (k - 1), if hj : j < k - 1 then b' ⟨j, hj⟩ else 0) →
      ∃ (Q₁ : Measure (Fin N' → EuclideanSpace ℝ (Fin d))) (α₁ : ℝ),
        0 < α₁ ∧ IsFiniteMeasure Q₁ ∧ IsSymmetricMeasure Q₁ ∧
        (∀ i : Fin N', Q₁.map (Function.eval i) =
          ∑ j : Fin (k - 1), ENNReal.ofReal (b' j) • Measure.dirac (x' j)) ∧
        Q₁ (offDiagonalRegion N' d α₁) = 0 ∧
        Q₁ (Set.pi Set.univ fun _ ↦ Set.range x')ᶜ = 0)
    (ih2 : ∀ (x' : Fin (k - 1) → EuclideanSpace ℝ (Fin d)), Function.Injective x' →
      ∀ (b' : Fin (k - 1) → ℝ), (∀ j, 0 ≤ b' j) → Antitone b' →
      (((N' : ℕ) : ℝ) * b' ⟨0, by omega⟩ ≤
        ∑ j ∈ Finset.Ico 1 (k - 1), if hj : j < k - 1 then b' ⟨j, hj⟩ else 0) →
      ∃ (R : Measure (Fin (N' + 1) → EuclideanSpace ℝ (Fin d))) (α₂ : ℝ),
        0 < α₂ ∧ IsFiniteMeasure R ∧ IsSymmetricMeasure R ∧
        (∀ i : Fin (N' + 1), R.map (Function.eval i) =
          ∑ j : Fin (k - 1), ENNReal.ofReal (b' j) • Measure.dirac (x' j)) ∧
        R (offDiagonalRegion (N' + 1) d α₂) = 0 ∧
        R (Set.pi Set.univ fun _ ↦ Set.range x')ᶜ = 0) :
    ∃ (P : Measure (Fin (N' + 1) → EuclideanSpace ℝ (Fin d))) (α : ℝ),
      0 < α ∧ IsFiniteMeasure P ∧ IsSymmetricMeasure P ∧
      (∀ i : Fin (N' + 1), P.map (Function.eval i) =
        ∑ j : Fin k, ENNReal.ofReal (b j) • Measure.dirac (x j)) ∧
      P (offDiagonalRegion (N' + 1) d α) = 0 ∧
      P (Set.pi Set.univ fun _ ↦ Set.range x)ᶜ = 0 := by
  have hcond_N : (((N' + 1) - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ ≤
      ∑ j ∈ Finset.Ico 1 k, if hj : j < k then b ⟨j, hj⟩ else 0 := hcond
  obtain ⟨t, _, ht_sum, ht_bounds, ht_anti, hdiff_anti, ht_cond, hdiff_cond⟩ :=
    exists_splitting_weights_t_lemma (show 2 ≤ N' + 1 by omega) (show N' + 1 + 2 ≤ k by omega)
      b hb_nonneg hb_anti hcond_N
  let x' : Fin (k - 1) → EuclideanSpace ℝ (Fin d) := fun j ↦ x ⟨j.1 + 1, by omega⟩
  have hx'_inj : Function.Injective x' := by
    intro j₁ j₂ heq
    have := Fin.mk.inj (hx_inj heq)
    ext
    omega
  let t' : Fin (k - 1) → ℝ := fun j ↦ t ⟨j.1 + 1, by omega⟩
  have ht'_nonneg : ∀ j, 0 ≤ t' j := fun j ↦ (ht_bounds (j.1 + 1) (by omega) (by omega)).1
  have ht'_anti : Antitone t' := fun i j hij ↦
    ht_anti (i.1 + 1) (j.1 + 1) (by omega) (by omega) (by omega) (by omega)
  have ht'_cond : ((N' - 1 : ℕ) : ℝ) * t' ⟨0, by omega⟩ ≤
      ∑ j ∈ Finset.Ico 1 (k - 1), if hj : j < k - 1 then t' ⟨j, hj⟩ else 0 := by
    have hshift :
        (∑ j ∈ Finset.Ico 1 (k - 1), if hj : j < k - 1 then t' ⟨j, hj⟩ else 0) =
          ∑ j ∈ Finset.Ico 2 k, if hj : j < k then t ⟨j, hj⟩ else 0 := by
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ico] at hj ⊢
        exact ⟨by omega, by omega⟩
      · intro j₁ _ j₂ _ heq
        omega
      · intro m hm
        rw [Finset.mem_Ico] at hm
        exact ⟨m - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Ico] at hj
        simp [t', show j < k - 1 by omega, show j + 1 < k by omega]
    rw [hshift]
    simpa [t', show N' + 1 - 2 = N' - 1 by omega] using ht_cond
  obtain ⟨Q₁, α₁, hα₁_pos, hQ₁_fin, hQ₁_sym, hQ₁_marg, hQ₁_diag, hQ₁_supp⟩ :=
    ih1 x' hx'_inj t' ht'_nonneg ht'_anti ht'_cond
  let r' : Fin (k - 1) → ℝ := fun j ↦ b ⟨j.1 + 1, by omega⟩ - t ⟨j.1 + 1, by omega⟩
  have hr'_nonneg : ∀ j, 0 ≤ r' j := fun j ↦
    sub_nonneg.mpr (ht_bounds (j.1 + 1) (by omega) (by omega)).2
  have hr'_anti : Antitone r' := fun i j hij ↦
    hdiff_anti (i.1 + 1) (j.1 + 1) (by omega) (by omega) (by omega) (by omega)
  have hr'_cond : ((N' : ℕ) : ℝ) * r' ⟨0, by omega⟩ ≤
      ∑ j ∈ Finset.Ico 1 (k - 1), if hj : j < k - 1 then r' ⟨j, hj⟩ else 0 := by
    have hshift :
        (∑ j ∈ Finset.Ico 1 (k - 1), if hj : j < k - 1 then r' ⟨j, hj⟩ else 0) =
          ∑ j ∈ Finset.Ico 2 k, if hj : j < k then b ⟨j, hj⟩ - t ⟨j, hj⟩ else 0 := by
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ico] at hj ⊢
        exact ⟨by omega, by omega⟩
      · intro j₁ _ j₂ _ heq
        omega
      · intro m hm
        rw [Finset.mem_Ico] at hm
        exact ⟨m - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Ico] at hj
        simp [r', show j < k - 1 by omega, show j + 1 < k by omega]
    rw [hshift]
    simpa [r', show N' + 1 - 1 = N' by omega] using hdiff_cond
  obtain ⟨R, α₂, hα₂_pos, hR_fin, hR_sym, hR_marg, hR_diag, hR_supp⟩ :=
    ih2 x' hx'_inj r' hr'_nonneg hr'_anti hr'_cond
  let x₀ : EuclideanSpace ℝ (Fin d) := x ⟨0, by omega⟩
  let Q : Measure (Fin (N' + 1) → EuclideanSpace ℝ (Fin d)) :=
    ((N' : ℝ≥0∞))⁻¹ • ∑ j : Fin (N' + 1), insertCoordMeasure Q₁ j (Measure.dirac x₀)
  let P : Measure (Fin (N' + 1) → EuclideanSpace ℝ (Fin d)) := Q + R
  obtain ⟨α₀, hα₀_pos, hα₀_dist⟩ := exists_pos_dist_le_of_injective (show 2 ≤ k by omega) hx_inj
  let α : ℝ := min α₀ (min α₁ α₂)
  have hα_pos : 0 < α := lt_min hα₀_pos (lt_min hα₁_pos hα₂_pos)
  have hN'_ne0 : (N' : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN'_netop : (N' : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N'
  have hQ₁_univ : Q₁ Set.univ = (N' : ℝ≥0∞) * ENNReal.ofReal (b ⟨0, by omega⟩) := by
    have h0 : (0 : ℕ) < N' := by omega
    calc
      Q₁ Set.univ = (Q₁.map (Function.eval (⟨0, h0⟩ : Fin N'))) Set.univ := by
            symm
            rw [Measure.map_apply (measurable_pi_apply (⟨0, h0⟩ : Fin N')) MeasurableSet.univ,
              Set.preimage_univ]
      _ = ∑ m : Fin (k - 1), ENNReal.ofReal (t' m) := by
            simp [hQ₁_marg ⟨0, h0⟩]
      _ = ENNReal.ofReal (∑ m : Fin (k - 1), t' m) :=
            (ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ ht'_nonneg m)).symm
      _ = ENNReal.ofReal (((N' : ℕ) : ℝ) * b ⟨0, by omega⟩) := by
            congr 1
            have hsum_eq : (∑ m : Fin (k - 1), t' m) =
                ∑ j ∈ Finset.Ico 1 k, if hj : j < k then t ⟨j, hj⟩ else 0 := by
              refine Finset.sum_bij (fun m _ ↦ (m : ℕ) + 1) ?_ ?_ ?_ ?_
              · intro m _
                rw [Finset.mem_Ico]
                exact ⟨by omega, by omega⟩
              · intro m₁ _ m₂ _ heq
                ext
                omega
              · intro j hj
                rw [Finset.mem_Ico] at hj
                refine ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, ?_⟩
                dsimp
                omega
              · intro m _
                simp [t', show (m : ℕ) + 1 < k by omega]
            rw [hsum_eq, ht_sum]
            simp [show N' + 1 - 1 = N' by omega]
      _ = (N' : ℝ≥0∞) * ENNReal.ofReal (b ⟨0, by omega⟩) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hQ_fin : IsFiniteMeasure Q := by
    refine ⟨?_⟩
    simp only [Q, smul_apply, finset_sum_measure_apply,
      insertCoordMeasure_univ, measure_univ, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hN'_ne0))
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (measure_lt_top Q₁ Set.univ))
  have hQ_sym : IsSymmetricMeasure Q :=
    (isSymmetricMeasure_sum_insertCoordMeasure hQ₁_sym (Measure.dirac x₀)).smul _
  have hQ_marg : ∀ i : Fin (N' + 1), Q.map (Function.eval i) =
      ENNReal.ofReal (b ⟨0, by omega⟩) • Measure.dirac x₀ +
        ∑ m : Fin (k - 1), ENNReal.ofReal (t' m) • Measure.dirac (x' m) := by
    intro i
    rw [Measure.map_smul]
    · have hmap_sum :
          (∑ j : Fin (N' + 1), insertCoordMeasure Q₁ j (Measure.dirac x₀)).map (Function.eval i) =
            ∑ j : Fin (N' + 1),
              (insertCoordMeasure Q₁ j (Measure.dirac x₀)).map (Function.eval i) := by
        refine Finset.induction_on Finset.univ (by simp) fun u s hu ih ↦ ?_
        rw [Finset.sum_insert hu, Measure.map_add _ _ (measurable_pi_apply i), ih,
          Finset.sum_insert hu]
      rw [hmap_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        map_eval_insertCoordMeasure_same, hQ₁_univ, mul_smul]
      have herase_sum :
          (∑ j ∈ Finset.univ.erase i,
            (insertCoordMeasure Q₁ j (Measure.dirac x₀)).map (Function.eval i)) =
          (N' : ℝ≥0∞) • ∑ m : Fin (k - 1), ENNReal.ofReal (t' m) • Measure.dirac (x' m) := by
        have hterm : ∀ j ∈ Finset.univ.erase i,
            (insertCoordMeasure Q₁ j (Measure.dirac x₀)).map (Function.eval i) =
              ∑ m : Fin (k - 1), ENNReal.ofReal (t' m) • Measure.dirac (x' m) := by
          intro j hj
          rcases Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1.symm with ⟨r, rfl⟩
          rw [map_eval_insertCoordMeasure_succAbove, measure_univ, one_smul, hQ₁_marg r]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel,
          ← Nat.cast_smul_eq_nsmul ℝ≥0∞]
      simp only [herase_sum, smul_add, smul_smul, ← mul_assoc,
        ENNReal.inv_mul_cancel hN'_ne0 hN'_netop, one_mul, one_smul]
    · exact (measurable_pi_apply i).aemeasurable
  have hQ_diag : Q (offDiagonalRegion (N' + 1) d α) = 0 := by
    simp only [Q, smul_apply, finset_sum_measure_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero, mul_zero]
    intro j _
    let A : Set (Fin N' → EuclideanSpace ℝ (Fin d)) :=
      (offDiagonalRegion N' d α₁)ᶜ ∩ (Set.pi Set.univ fun _ ↦ Set.range x')
    refine insertCoordMeasure_measure_eq_zero_of_forall Q₁ j (Measure.dirac x₀)
      (A := A) (B := {x₀}) ?_ (by simp) ?_
    · have hAc : Aᶜ = offDiagonalRegion N' d α₁ ∪ (Set.pi Set.univ fun _ ↦ Set.range x')ᶜ := by
        dsimp only [A]
        rw [Set.compl_inter, compl_compl]
      rw [hAc]
      exact measure_union_null hQ₁_diag hQ₁_supp
    · intro y hy z hz hmem
      rw [Set.mem_singleton_iff] at hz
      subst hz
      rw [mem_offDiagonalRegion_iff] at hmem
      rcases hmem with ⟨u, v, huv, hlt⟩
      by_cases huj : u = j
      · subst huj
        rcases Fin.exists_succAbove_eq huv.symm with ⟨r, rfl⟩
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hlt
        rcases hy.2 r (Set.mem_univ r) with ⟨m, hm⟩
        have hdist : α ≤ dist x₀ (x' m) :=
          le_trans (min_le_left _ _) (hα₀_dist ⟨0, by omega⟩ ⟨m.1 + 1, by omega⟩ (by
            intro h
            have := congrArg Fin.val h
            dsimp at this
            omega))
        rw [hm] at hdist
        exact not_lt_of_ge hdist hlt
      · by_cases hvj : v = j
        · subst hvj
          rcases Fin.exists_succAbove_eq huv with ⟨r, rfl⟩
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hlt
          rcases hy.2 r (Set.mem_univ r) with ⟨m, hm⟩
          have hdist : α ≤ dist (x' m) x₀ :=
            le_trans (min_le_left _ _) (hα₀_dist ⟨m.1 + 1, by omega⟩ ⟨0, by omega⟩ (by
              intro h
              have := congrArg Fin.val h
              dsimp at this
              omega))
          rw [hm] at hdist
          exact not_lt_of_ge hdist hlt
        · rcases Fin.exists_succAbove_eq huj with ⟨r₁, rfl⟩
          rcases Fin.exists_succAbove_eq hvj with ⟨r₂, rfl⟩
          simp only [Fin.insertNth_apply_succAbove] at hlt
          have hr : r₁ ≠ r₂ := fun h ↦ huv (congrArg j.succAbove h)
          have hdist : α ≤ dist (y r₁) (y r₂) := by
            refine le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) ?_
            by_contra hlt₁
            exact hy.1 ⟨r₁, r₂, hr, lt_of_not_ge hlt₁⟩
          exact not_lt_of_ge hdist hlt
  have hQ_supp : Q (Set.pi Set.univ fun _ ↦ Set.range x)ᶜ = 0 := by
    simp only [Q, smul_apply, finset_sum_measure_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero, mul_zero]
    intro j _
    refine insertCoordMeasure_measure_eq_zero_of_forall Q₁ j (Measure.dirac x₀)
      (A := Set.pi Set.univ fun _ ↦ Set.range x') (B := {x₀}) hQ₁_supp (by simp) ?_
    intro y hy z hz hmem
    rw [Set.mem_singleton_iff] at hz
    subst hz
    simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left] at hmem
    apply hmem
    intro u
    by_cases huj : u = j
    · subst huj
      simp only [Fin.insertNth_apply_same]
      exact ⟨⟨0, by omega⟩, rfl⟩
    · rcases Fin.exists_succAbove_eq huj with ⟨r, rfl⟩
      simp only [Fin.insertNth_apply_succAbove]
      rcases hy r (Set.mem_univ r) with ⟨m, hm⟩
      exact ⟨⟨m.1 + 1, by omega⟩, hm⟩
  refine ⟨P, α, hα_pos, inferInstance, hQ_sym.add hR_sym, ?_, ?_, ?_⟩
  · intro i
    dsimp only [P]
    rw [Measure.map_add _ _ (measurable_pi_apply i), hQ_marg i, hR_marg i, add_assoc,
      ← Finset.sum_add_distrib]
    have hcombine :
        (∑ m : Fin (k - 1),
          (ENNReal.ofReal (t' m) • Measure.dirac (x' m) +
            ENNReal.ofReal (r' m) • Measure.dirac (x' m))) =
        ∑ m : Fin (k - 1),
          ENNReal.ofReal (b ⟨m.1 + 1, by omega⟩) • Measure.dirac (x ⟨m.1 + 1, by omega⟩) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← add_smul, ← ENNReal.ofReal_add (ht'_nonneg m) (hr'_nonneg m)]
      have hsum_br : t' m + r' m = b ⟨m.1 + 1, by omega⟩ := by
        dsimp only [t', r']
        ring
      rw [hsum_br]
    rw [hcombine]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    symm
    rw [Fin.sum_univ_succ]
    rfl
  · dsimp only [P]
    rw [add_apply, hQ_diag, zero_add]
    refine measure_mono_null ?_ hR_diag
    intro z hz
    rw [mem_offDiagonalRegion_iff] at hz ⊢
    rcases hz with ⟨u, v, huv, hlt⟩
    exact ⟨u, v, huv, lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_right _ _))⟩
  · dsimp only [P]
    rw [add_apply, hQ_supp, zero_add]
    refine measure_mono_null ?_ hR_supp
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left] at hz ⊢
    intro hall
    apply hz
    intro u
    rcases hall u with ⟨m, hm⟩
    exact ⟨⟨m.1 + 1, by omega⟩, hm⟩

/-- Proposition 5.5: for `1 ≤ N < k`, distinct points `x_0, ..., x_{k-1}`
in `ℝ^d`, and antitone non-negative weights `b_0 ≥ b_1 ≥ ... ≥ b_{k-1} ≥ 0` satisfying
`(N - 1) * b_0 ≤ ∑_{j = 1}^{k - 1} b_j`, there exist `α > 0` and a finite symmetric measure `P` on
`(ℝ^d)^N` whose one-coordinate marginals all equal `∑_{j = 0}^{k - 1} b_j δ_{x_j}`, giving zero
mass to `offDiagonalRegion N d α` and supported on `{x_0, ..., x_{k-1}}^N`. -/
theorem exists_purely_atomic_symmetric_plan {N k d : ℕ} (hN : 1 ≤ N) (hk : N < k)
    (x : Fin k → EuclideanSpace ℝ (Fin d)) (hx_inj : Function.Injective x)
    (b : Fin k → ℝ) (hb_nonneg : ∀ j, 0 ≤ b j) (hb_anti : Antitone b)
    (hcond : ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ ≤
      ∑ j ∈ Finset.Ico 1 k, if hj : j < k then b ⟨j, hj⟩ else 0) :
    ∃ (P : Measure (Fin N → EuclideanSpace ℝ (Fin d))) (α : ℝ),
      0 < α ∧ IsFiniteMeasure P ∧ IsSymmetricMeasure P ∧
      (∀ i : Fin N, P.map (Function.eval i) =
        ∑ j : Fin k, ENNReal.ofReal (b j) • Measure.dirac (x j)) ∧
      P (offDiagonalRegion N d α) = 0 ∧
      P (Set.pi Set.univ fun _ ↦ Set.range x)ᶜ = 0 := by
  suffices h : ∀ (m N k : ℕ), N + k = m → (hN : 1 ≤ N) → (hk : N < k) →
      ∀ (x : Fin k → EuclideanSpace ℝ (Fin d)), Function.Injective x →
      ∀ (b : Fin k → ℝ), (∀ j, 0 ≤ b j) → Antitone b →
      (((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ ≤
        ∑ j ∈ Finset.Ico 1 k, if hj : j < k then b ⟨j, hj⟩ else 0) →
      ∃ (P : Measure (Fin N → EuclideanSpace ℝ (Fin d))) (α : ℝ),
        0 < α ∧ IsFiniteMeasure P ∧ IsSymmetricMeasure P ∧
        (∀ i : Fin N, P.map (Function.eval i) =
          ∑ j : Fin k, ENNReal.ofReal (b j) • Measure.dirac (x j)) ∧
        P (offDiagonalRegion N d α) = 0 ∧
        P (Set.pi Set.univ fun _ ↦ Set.range x)ᶜ = 0 from
    h (N + k) N k rfl hN hk x hx_inj b hb_nonneg hb_anti hcond
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro N k hm hN hk x hx_inj b hb_nonneg hb_anti hcond
    rcases eq_or_lt_of_le hN with rfl | hN2
    · exact base_case_one_dim x b
    · by_cases hk_eq : k = N + 1
      · subst hk_eq
        exact base_case_next_dim hN2 x hx_inj b hb_anti hcond
      · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
        exact inductive_step_dim (show 1 ≤ N' by omega) (show N' + 3 ≤ k by omega)
          x hx_inj b hb_nonneg hb_anti hcond
          (fun x' hx' b' hb' hanti' hcond' ↦
            ih (N' + (k - 1)) (by omega) N' (k - 1) rfl (by omega) (by omega)
              x' hx' b' hb' hanti' hcond')
          (fun x' hx' b' hb' hanti' hcond' ↦
            ih (N' + 1 + (k - 1)) (by omega) (N' + 1) (k - 1) rfl (by omega) (by omega)
              x' hx' b' hb' hanti' hcond')

/-- Corollary of Proposition 5.5: under the hypotheses of
`exists_purely_atomic_symmetric_plan`, for every repulsive modulus `ω` there exists a purely atomic
symmetric transport plan `P` with marginals `∑ j, b j δ_{x j}` and finite repulsive cost. -/
theorem exists_purely_atomic_symmetric_plan_finite_cost {N k d : ℕ} (hN : 1 ≤ N) (hk : N < k)
    {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω)
    (x : Fin k → EuclideanSpace ℝ (Fin d)) (hx_inj : Function.Injective x)
    (b : Fin k → ℝ) (hb_nonneg : ∀ j, 0 ≤ b j) (hb_anti : Antitone b)
    (hcond : ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩ ≤
      ∑ j ∈ Finset.Ico 1 k, if hj : j < k then b ⟨j, hj⟩ else 0) :
    ∃ P : Measure (Fin N → EuclideanSpace ℝ (Fin d)),
      IsFiniteMeasure P ∧ IsSymmetricMeasure P ∧
      (∀ i : Fin N, P.map (Function.eval i) =
        ∑ j : Fin k, ENNReal.ofReal (b j) • Measure.dirac (x j)) ∧
      P (Set.pi Set.univ fun _ ↦ Set.range x)ᶜ = 0 ∧
      ∫⁻ z, repulsiveCost ω z ∂P < ⊤ := by
  obtain ⟨P, α, hα_pos, hP_fin, hP_sym, hP_marg, hP_diag, hP_supp⟩ :=
    exists_purely_atomic_symmetric_plan hN hk x hx_inj b hb_nonneg hb_anti hcond
  have : IsFiniteMeasure P := hP_fin
  exact ⟨P, hP_fin, hP_sym, hP_marg, hP_supp,
    lintegral_repulsiveCost_lt_top_of_measure_offDiagonalRegion_eq_zero hω hα_pos hP_diag⟩

end Papers.arxiv_1702_06301
