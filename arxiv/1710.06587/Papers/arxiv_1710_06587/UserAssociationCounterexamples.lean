module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Wei Xu, Jianfeng Shi, Hao Xu,
   Ming Chen, "Association and Load Optimization with User Priorities in Load-Coupled
   Heterogeneous Networks", arXiv:1710.06587 (v1), https://arxiv.org/abs/1710.06587. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_06587.UserAssociation

/-!
# Theorem 3 Binary Optimality Witness and Counterexamples

Non-vacuous intended-domain witness and explicit `HetNetParams` counterexamples for Theorem 3
(Section III.B) of Zhaohui Yang, Wei Xu, Jianfeng Shi, Hao Xu, and Ming Chen,
*Association and Load Optimization with User Priorities in Load-Coupled Heterogeneous Networks*
(`arXiv:1710.06587v1`).

## Main declarations

* `exists_hetNetParams_binary_optimality`: non-vacuous `HetNetParams` witness where binary
  optimality holds (`IsGreedyAssoc`, zero duality gap, and global optimality over `AssocSimplex`).
* `exists_hetNetParams_no_binary_max`: 2-BS, 1-user `HetNetParams` counterexample refuting
  unconditional binary optimality (and zero discrete duality gap) both for `assocPrimalObj` and
  directly for `reducedUtility`.
* `exists_hetNetParams_two_users_no_binary_max`: 2-BS, 2-user unequal-priority `HetNetParams`
  counterexample where every BS carries strictly positive fractional load at the continuous
  optimum, refuting unconditional binary optimality both for `assocPrimalObj` and directly for
  `reducedUtility`.

## Source correspondence

* Section III.B (`max1_2`, `max1_2_21`, Theorem 3, `max1_2_22`, `max1_7`, `sol1`):
  `HetAssociationLong_arxiv_final.tex`, lines 273–409.

## Formalization Notes

1. **Unconditional binary optimality and discrete zero duality gap in Theorem 3
   (`HetAssociationLong_arxiv_final.tex`, lines 312–315 and 406–408, `arXiv:1710.06587v1`)**:
   Theorem 3 asserts that solving the Lagrangian dual problem (`max1_7`) via the binary greedy rule
   (`sol1`) yields an optimal solution to (`max1_2_21`) and (`max1_2`) satisfying $x_{ij} \in \{0,
   1\}$. When the optimal continuous BS loads cannot be realized by integer assignments, every
   binary $x$ is strictly suboptimal for both `assocPrimalObj` and `reducedUtility` on
   `AssocSimplex`, and retains a strictly positive duality gap against `assocDualObj`
   (`exists_hetNetParams_no_binary_max`, `exists_hetNetParams_two_users_no_binary_max`).
-/

namespace Papers.arxiv_1710_06587

public section

/-- Non-vacuous intended-domain witness where binary optimality holds: on `Fin 2` BSs and `Fin 2`
users with `K = 1, B = 1, σ² = 1, ω = (1, 1), d = (1, 1), p = (1, 1)`, and strongly diagonal
channel gains `g 0 0 = g 1 1 = 3`, `g 0 1 = g 1 0 = 1`, the identity binary association `xStar`
and dual multiplier `μStar = fun _ ↦ 1 / Real.log 2` satisfy `IsGreedyAssoc`, zero duality gap,
and global optimality over `AssocSimplex (Fin 2) (Fin 2)`. -/
theorem exists_hetNetParams_binary_optimality :
    ∃ (params : HetNetParams (Fin 2) (Fin 2)) (d p : Fin 2 → ℝ) (μStar : Fin 2 → ℝ)
      (xStar : Fin 2 → Fin 2 → ℝ),
      (∀ i, 0 < d i ∧ d i ≤ 1) ∧
        (∀ i, 0 < p i ∧ p i ≤ params.maxPower i) ∧
          IsGreedyAssoc (assocLinkCoeff params d p) params.priority μStar xStar ∧
            assocPrimalObj (assocLinkCoeff params d p) params.priority xStar =
              assocDualObj (assocLinkCoeff params d p) params.priority μStar ∧
              IsMaxOn (assocPrimalObj (assocLinkCoeff params d p) params.priority)
                (AssocSimplex (Fin 2) (Fin 2)) xStar := by
  let params : HetNetParams (Fin 2) (Fin 2) :=
    { numBlocks := 1
      blockBandwidth := 1
      noisePower := 1
      maxPower := fun _ ↦ 1
      gain := fun i j ↦ if i = j then 3 else 1
      priority := fun _ ↦ 1
      numBlocks_pos := zero_lt_one
      blockBandwidth_pos := zero_lt_one
      noisePower_pos := zero_lt_one
      maxPower_pos := fun _ ↦ zero_lt_one
      gain_pos := fun i j ↦ by split_ifs <;> norm_num
      priority_pos := fun _ ↦ zero_lt_one }
  let d : Fin 2 → ℝ := fun _ ↦ 1
  let p : Fin 2 → ℝ := fun _ ↦ 1
  let μStar : Fin 2 → ℝ := fun _ ↦ 1 / Real.log 2
  let xStar : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
  have hd : ∀ i, 0 < d i ∧ d i ≤ 1 := fun _ ↦ ⟨zero_lt_one, le_rfl⟩
  have hp : ∀ i, 0 < p i ∧ p i ≤ params.maxPower i := fun _ ↦ ⟨zero_lt_one, le_rfl⟩
  have hc_diag : ∀ j : Fin 2,
      assocLinkCoeff params d p j j = Real.logb 2 (Real.logb 2 (5 / 2)) := by
    intro j
    rw [assocLinkCoeff_def, sinr_def]
    fin_cases j <;> norm_num [params, d, p, Finset.sum_erase_eq_sub, Fin.sum_univ_two]
  have hc_off : ∀ i j : Fin 2, i ≠ j →
      assocLinkCoeff params d p i j = Real.logb 2 (Real.logb 2 (5 / 4)) := by
    intro i j hij
    rw [assocLinkCoeff_def, sinr_def]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      norm_num [params, d, p, Finset.sum_erase_eq_sub, Fin.sum_univ_two]
  have hc_lt : Real.logb 2 (Real.logb 2 (5 / 4)) < Real.logb 2 (Real.logb 2 (5 / 2)) := by
    have hlog54 : 0 < Real.logb 2 (5 / 4) := Real.logb_pos one_lt_two (by norm_num)
    have hlog_lt : Real.logb 2 (5 / 4) < Real.logb 2 (5 / 2) :=
      Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
    exact Real.logb_lt_logb one_lt_two hlog54 hlog_lt
  have hgreedy : IsGreedyAssoc (assocLinkCoeff params d p) params.priority μStar xStar := by
    rw [isGreedyAssoc_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_assocSimplex_iff]
      refine ⟨fun i j ↦ by simp only [xStar]; split_ifs <;> norm_num, fun j ↦ ?_⟩
      fin_cases j <;> simp [xStar]
    · intro i j
      simp only [xStar]
      split_ifs <;> simp
    · intro i j hij k
      have hij_eq : i = j := by
        by_contra hne
        simp [xStar, hne] at hij
      subst hij_eq
      change assocLinkCoeff params d p k i - 1 * (1 / Real.log 2) ≤
        assocLinkCoeff params d p i i - 1 * (1 / Real.log 2)
      by_cases hki : k = i
      · subst hki; exact le_rfl
      · rw [hc_diag i, hc_off k i hki]
        linarith
  have hload : ∀ i : Fin 2, assocBsLoad params.priority xStar i = dualLoadOpt μStar i := by
    intro i
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    rw [assocBsLoad_apply, dualLoadOpt_def]
    have harg : Real.log 2 * (1 / Real.log 2) - 1 = 0 := by
      field_simp
      ring
    rw [harg, Real.exp_zero]
    fin_cases i <;> simp [params, xStar]
  have hopt := theorem_3_binary_of_load_eq (assocLinkCoeff params d p) params.priority_pos hgreedy
    hload
  exact ⟨params, d, p, μStar, xStar, hd, hp, hgreedy, hopt.1, hopt.2⟩

/-- Counterexample 1 (2 BSs, 1 user) to unconditional binary optimality in Theorem 3:
for a genuine symmetric `HetNetParams (Fin 2) (Fin 1)` with full loads `d = 1` and full power
`p = 1`, every binary association `x ∈ AssocSimplex (Fin 2) (Fin 1)` falls strictly below the
continuous optimum by `1` (both under `assocPrimalObj` and directly under `reducedUtility`, and
retains a strict duality gap `≥ 1` against every `μ`). -/
theorem exists_hetNetParams_no_binary_max :
    ∃ (params : HetNetParams (Fin 2) (Fin 1)) (d p : Fin 2 → ℝ) (xFrac : Fin 2 → Fin 1 → ℝ),
      (∀ i, d i = 1) ∧
        (∀ i, p i = params.maxPower i) ∧
          xFrac ∈ AssocSimplex (Fin 2) (Fin 1) ∧
            ∀ (xBin : Fin 2 → Fin 1 → ℝ),
              xBin ∈ AssocSimplex (Fin 2) (Fin 1) →
                (∀ i j, xBin i j = 0 ∨ xBin i j = 1) →
                  assocPrimalObj (assocLinkCoeff params d p) params.priority xBin + 1 ≤
                    assocPrimalObj (assocLinkCoeff params d p) params.priority xFrac ∧
                    ¬ IsMaxOn (assocPrimalObj (assocLinkCoeff params d p) params.priority)
                      (AssocSimplex (Fin 2) (Fin 1)) xBin ∧
                    (∀ (μ : Fin 2 → ℝ),
                      assocPrimalObj (assocLinkCoeff params d p) params.priority xBin + 1 ≤
                        assocDualObj (assocLinkCoeff params d p) params.priority μ) ∧
                    reducedUtility params xBin d p + 1 ≤ reducedUtility params xFrac d p ∧
                    ¬ IsMaxOn (fun x ↦ reducedUtility params x d p)
                      (AssocSimplex (Fin 2) (Fin 1)) xBin := by
  let params : HetNetParams (Fin 2) (Fin 1) :=
    { numBlocks := 1
      blockBandwidth := 1
      noisePower := 1
      maxPower := fun _ ↦ 1
      gain := fun _ _ ↦ 1
      priority := fun _ ↦ 1
      numBlocks_pos := zero_lt_one
      blockBandwidth_pos := zero_lt_one
      noisePower_pos := zero_lt_one
      maxPower_pos := fun _ ↦ zero_lt_one
      gain_pos := fun _ _ ↦ zero_lt_one
      priority_pos := fun _ ↦ zero_lt_one }
  let d : Fin 2 → ℝ := fun _ ↦ 1
  let p : Fin 2 → ℝ := fun _ ↦ 1
  let xFrac : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1 / 2
  have hd_pos : ∀ i, 0 < d i := fun _ ↦ zero_lt_one
  have hp_pos : ∀ i, 0 < p i := fun _ ↦ zero_lt_one
  have hxFrac_mem : xFrac ∈ AssocSimplex (Fin 2) (Fin 1) := by
    rw [mem_assocSimplex_iff]
    refine ⟨fun _ _ ↦ by norm_num, fun j ↦ ?_⟩
    fin_cases j
    norm_num [xFrac, Fin.sum_univ_two]
  have hlog_half : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  have hc_const : assocLinkCoeff params d p 0 0 = assocLinkCoeff params d p 1 0 := by
    rw [assocLinkCoeff_def, assocLinkCoeff_def, sinr_def, sinr_def]
    norm_num [params, d, p, Finset.sum_erase_eq_sub, Fin.sum_univ_two]
  have hval_frac :
      assocPrimalObj (assocLinkCoeff params d p) params.priority xFrac =
        assocLinkCoeff params d p 0 0 + 1 := by
    rw [assocPrimalObj_def]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, assocBsLoad_apply, params, xFrac]
    rw [hc_const]
    ring_nf
    rw [hlog_half]
    ring
  have hred_frac :
      assocPrimalObj (assocLinkCoeff params d p) params.priority xFrac =
        reducedUtility params xFrac d p :=
    assocPrimalObj_eq_reducedUtility params hd_pos hp_pos hxFrac_mem
  refine ⟨params, d, p, xFrac, fun _ ↦ rfl, fun _ ↦ rfl, hxFrac_mem, fun xBin hxBin hbin ↦ ?_⟩
  have hxBin_sum : xBin 0 0 + xBin 1 0 = 1 := by
    have hxBin' := hxBin
    rw [mem_assocSimplex_iff] at hxBin'
    simpa [Fin.sum_univ_two] using hxBin'.2 0
  have hval_bin :
      assocPrimalObj (assocLinkCoeff params d p) params.priority xBin =
        assocLinkCoeff params d p 0 0 := by
    rw [assocPrimalObj_def]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, assocBsLoad_apply, params]
    rcases hbin 0 0 with h0 | h0
    · have h1 : xBin 1 0 = 1 := by linarith
      rw [h0, h1]
      simp only [mul_zero, zero_add, mul_one, Real.logb_one, add_zero]
      linarith [hc_const]
    · have h1 : xBin 1 0 = 0 := by linarith
      rw [h0, h1]
      simp
  have hlt : assocPrimalObj (assocLinkCoeff params d p) params.priority xBin + 1 ≤
      assocPrimalObj (assocLinkCoeff params d p) params.priority xFrac := by
    rw [hval_bin, hval_frac]
  have hred_bin :
      assocPrimalObj (assocLinkCoeff params d p) params.priority xBin =
        reducedUtility params xBin d p :=
    assocPrimalObj_eq_reducedUtility params hd_pos hp_pos hxBin
  have hred_lt : reducedUtility params xBin d p + 1 ≤ reducedUtility params xFrac d p := by
    linarith
  refine ⟨hlt, fun hmax ↦ ?_, fun μ ↦ ?_, hred_lt, fun hmax ↦ ?_⟩
  · have hle : assocPrimalObj (assocLinkCoeff params d p) params.priority xFrac ≤
        assocPrimalObj (assocLinkCoeff params d p) params.priority xBin := hmax hxFrac_mem
    linarith
  · have hweak := assocPrimalObj_le_assocDualObj (assocLinkCoeff params d p)
      params.priority_pos hxFrac_mem μ
    linarith
  · have hle : reducedUtility params xFrac d p ≤ reducedUtility params xBin d p :=
      hmax hxFrac_mem
    linarith

/-- Counterexample 2 (2 BSs, 2 users, unequal priorities) to unconditional binary optimality in
Theorem 3: even when the number of users equals the number of BSs (`|κ| = |α| = 2`) so that
binary associations can place strictly positive load on every BS (making the ratio form
`max1_2_21` well-defined everywhere on the optimum), symmetric channel gains with unequal
priorities `ω = ![1, 2]` yield a fractional association `xFrac` with strictly positive loads
`(3/2, 3/2)` that strictly outperforms every binary association on `AssocSimplex (Fin 2) (Fin 2)`
under both `assocPrimalObj` and `reducedUtility`, creating a strict duality gap against every
`μ : Fin 2 → ℝ`. -/
theorem exists_hetNetParams_two_users_no_binary_max :
    ∃ (params : HetNetParams (Fin 2) (Fin 2)) (d p : Fin 2 → ℝ) (xFrac : Fin 2 → Fin 2 → ℝ),
      (∀ i, d i = 1) ∧
        (∀ i, p i = params.maxPower i) ∧
          xFrac ∈ AssocSimplex (Fin 2) (Fin 2) ∧
            (∀ i, 0 < assocBsLoad params.priority xFrac i) ∧
              ∀ (xBin : Fin 2 → Fin 2 → ℝ),
                xBin ∈ AssocSimplex (Fin 2) (Fin 2) →
                  (∀ i j, xBin i j = 0 ∨ xBin i j = 1) →
                    assocPrimalObj (assocLinkCoeff params d p) params.priority xBin <
                      assocPrimalObj (assocLinkCoeff params d p) params.priority xFrac ∧
                      ¬ IsMaxOn (assocPrimalObj (assocLinkCoeff params d p) params.priority)
                        (AssocSimplex (Fin 2) (Fin 2)) xBin ∧
                      (∀ (μ : Fin 2 → ℝ),
                        assocPrimalObj (assocLinkCoeff params d p) params.priority xBin <
                          assocDualObj (assocLinkCoeff params d p) params.priority μ) ∧
                      reducedUtility params xBin d p < reducedUtility params xFrac d p ∧
                      ¬ IsMaxOn (fun x ↦ reducedUtility params x d p)
                        (AssocSimplex (Fin 2) (Fin 2)) xBin := by
  let params : HetNetParams (Fin 2) (Fin 2) :=
    { numBlocks := 1
      blockBandwidth := 1
      noisePower := 1
      maxPower := fun _ ↦ 1
      gain := fun _ _ ↦ 1
      priority := fun j ↦ if j = 0 then 1 else 2
      numBlocks_pos := zero_lt_one
      blockBandwidth_pos := zero_lt_one
      noisePower_pos := zero_lt_one
      maxPower_pos := fun _ ↦ zero_lt_one
      gain_pos := fun _ _ ↦ zero_lt_one
      priority_pos := fun j ↦ by fin_cases j <;> norm_num }
  let d : Fin 2 → ℝ := fun _ ↦ 1
  let p : Fin 2 → ℝ := fun _ ↦ 1
  let xFrac : Fin 2 → Fin 2 → ℝ :=
    fun i j ↦ if j = 0 then (if i = 0 then 1 else 0) else (if i = 0 then 1 / 4 else 3 / 4)
  have hd_pos : ∀ i, 0 < d i := fun _ ↦ zero_lt_one
  have hp_pos : ∀ i, 0 < p i := fun _ ↦ zero_lt_one
  have hxFrac_mem : xFrac ∈ AssocSimplex (Fin 2) (Fin 2) := by
    rw [mem_assocSimplex_iff]
    refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [xFrac]
    · fin_cases j <;> norm_num [xFrac, Fin.sum_univ_two]
  have hxFrac_load0 : assocBsLoad params.priority xFrac 0 = 3 / 2 := by
    rw [assocBsLoad_apply]
    norm_num [params, xFrac, Fin.sum_univ_two]
  have hxFrac_load1 : assocBsLoad params.priority xFrac 1 = 3 / 2 := by
    rw [assocBsLoad_apply]
    norm_num [params, xFrac, Fin.sum_univ_two]
  have hNpos : ∀ i : Fin 2, 0 < assocBsLoad params.priority xFrac i := by
    intro i
    fin_cases i
    · dsimp; rw [hxFrac_load0]; norm_num
    · dsimp; rw [hxFrac_load1]; norm_num
  have hc_symm : ∀ j : Fin 2,
      assocLinkCoeff params d p 0 j = assocLinkCoeff params d p 1 j := by
    intro j
    rw [assocLinkCoeff_def, assocLinkCoeff_def, sinr_def, sinr_def]
    fin_cases j <;> norm_num [params, d, p, Finset.sum_erase_eq_sub, Fin.sum_univ_two]
  let Ctot : ℝ := assocLinkCoeff params d p 0 0 + assocLinkCoeff params d p 0 1
  have hlin_const : ∀ x ∈ AssocSimplex (Fin 2) (Fin 2),
      (∑ i : Fin 2, ∑ j : Fin 2, assocLinkCoeff params d p i j * x i j) = Ctot := by
    intro x hx
    rw [mem_assocSimplex_iff] at hx
    have hs0 : x 0 0 + x 1 0 = 1 := by simpa [Fin.sum_univ_two] using hx.2 0
    have hs1 : x 0 1 + x 1 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2 1
    simp only [Fin.sum_univ_two, Ctot]
    rw [hc_symm 0, hc_symm 1]
    calc
      (assocLinkCoeff params d p 1 0 * x 0 0 + assocLinkCoeff params d p 1 1 * x 0 1) +
          (assocLinkCoeff params d p 1 0 * x 1 0 + assocLinkCoeff params d p 1 1 * x 1 1)
          = assocLinkCoeff params d p 1 0 * (x 0 0 + x 1 0) +
              assocLinkCoeff params d p 1 1 * (x 0 1 + x 1 1) := by ring
      _ = assocLinkCoeff params d p 1 0 + assocLinkCoeff params d p 1 1 := by
            rw [hs0, hs1, mul_one, mul_one]
  have hlog32 : Real.logb 2 (3 / 2 : ℝ) = Real.logb 2 3 - 1 := by
    rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_self_eq_one one_lt_two]
  have hval_frac :
      assocPrimalObj (assocLinkCoeff params d p) params.priority xFrac =
        Ctot + (3 - 3 * Real.logb 2 3) := by
    rw [assocPrimalObj_def, hlin_const xFrac hxFrac_mem]
    simp only [Fin.sum_univ_two, hxFrac_load0, hxFrac_load1]
    rw [hlog32]
    ring
  have hlog3_lt : 3 * Real.logb 2 3 < 5 := by
    have hpow_eq : (3 : ℝ) * Real.logb 2 3 = Real.logb 2 ((3 : ℝ) ^ 3) := by
      have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [h3, ← Real.logb_pow]
    have h5_eq : (5 : ℝ) = Real.logb 2 ((2 : ℝ) ^ 5) := by
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, Nat.cast_ofNat, mul_one]
    rw [hpow_eq, h5_eq, Real.logb_lt_logb_iff one_lt_two (by positivity) (by positivity)]
    norm_num
  have hlog3_pos : 0 < Real.logb 2 3 := Real.logb_pos one_lt_two (by norm_num)
  have hred_frac :
      assocPrimalObj (assocLinkCoeff params d p) params.priority xFrac =
        reducedUtility params xFrac d p :=
    assocPrimalObj_eq_reducedUtility params hd_pos hp_pos hxFrac_mem
  refine ⟨params, d, p, xFrac, fun _ ↦ rfl, fun _ ↦ rfl, hxFrac_mem, hNpos,
    fun xBin hxBin hbin ↦ ?_⟩
  have hlin_bin := hlin_const xBin hxBin
  have hx0_sum : xBin 0 0 + xBin 1 0 = 1 := by
    have hxBin' := hxBin
    rw [mem_assocSimplex_iff] at hxBin'
    simpa [Fin.sum_univ_two] using hxBin'.2 0
  have hx1_sum : xBin 0 1 + xBin 1 1 = 1 := by
    have hxBin' := hxBin
    rw [mem_assocSimplex_iff] at hxBin'
    simpa [Fin.sum_univ_two] using hxBin'.2 1
  have hbin_lt :
      assocPrimalObj (assocLinkCoeff params d p) params.priority xBin <
        assocPrimalObj (assocLinkCoeff params d p) params.priority xFrac := by
    rw [assocPrimalObj_def, hlin_bin, hval_frac]
    simp only [Fin.sum_univ_two, assocBsLoad_apply, params]
    norm_num
    rcases hbin 0 0 with h00 | h00 <;> rcases hbin 0 1 with h01 | h01
    · have h10 : xBin 1 0 = 1 := by linarith
      have h11 : xBin 1 1 = 1 := by linarith
      rw [h00, h01, h10, h11]
      norm_num
      linarith
    · have h10 : xBin 1 0 = 1 := by linarith
      have h11 : xBin 1 1 = 0 := by linarith
      rw [h00, h01, h10, h11]
      norm_num
      linarith
    · have h10 : xBin 1 0 = 0 := by linarith
      have h11 : xBin 1 1 = 1 := by linarith
      rw [h00, h01, h10, h11]
      norm_num
      linarith
    · have h10 : xBin 1 0 = 0 := by linarith
      have h11 : xBin 1 1 = 0 := by linarith
      rw [h00, h01, h10, h11]
      norm_num
      linarith
  have hred_bin :
      assocPrimalObj (assocLinkCoeff params d p) params.priority xBin =
        reducedUtility params xBin d p :=
    assocPrimalObj_eq_reducedUtility params hd_pos hp_pos hxBin
  have hred_lt : reducedUtility params xBin d p < reducedUtility params xFrac d p := by
    linarith
  refine ⟨hbin_lt, fun hmax ↦ ?_, fun μ ↦ ?_, hred_lt, fun hmax ↦ ?_⟩
  · have hle : assocPrimalObj (assocLinkCoeff params d p) params.priority xFrac ≤
        assocPrimalObj (assocLinkCoeff params d p) params.priority xBin := hmax hxFrac_mem
    linarith
  · have hweak := assocPrimalObj_le_assocDualObj (assocLinkCoeff params d p)
      params.priority_pos hxFrac_mem μ
    linarith
  · have hle : reducedUtility params xFrac d p ≤ reducedUtility params xBin d p :=
      hmax hxFrac_mem
    linarith

end

end Papers.arxiv_1710_06587
