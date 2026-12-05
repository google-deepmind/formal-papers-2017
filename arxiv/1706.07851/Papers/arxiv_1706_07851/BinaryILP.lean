module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Kloster, Philipp Kuinke, Michael P.
   O'Brien, Felix Reidl, Fernando Sánchez Villaamil, Blair D. Sullivan, Andrew van der Poel, "A
   practical fpt algorithm for Flow Decomposition and transcript assembly", arXiv:1706.07851,
   https://arxiv.org/abs/1706.07851. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Integer Linear Programming: Cramer Bounds and Conformal Proximity

This module establishes the linear-algebraic foundation of our self-contained fixed-parameter
tractable solver for binary linear systems `A z = b, z ∈ ℕ^k` (`A ∈ {-1, 0, 1}^{r × k}`),
paired with `SteinitzRuntime.lean` for Steinitz's Lemma, Tube-BFS, Proposition 6, Theorem 7,
and Theorem 1.

## Main results

* `abs_det_le_factorial`: any `d × d` matrix with entries in `{-1, 0, 1}` has `|det M| ≤ d!`.
* `exists_basic_nonneg_sol`, `exists_cramer_basic_sol`: vertex existence and Cramer integer
  representation `x₀ = num / D` (`1 ≤ D ≤ r!`) for feasible nonnegative rational systems.
* `exists_close_nat_sol`, `exists_shifted_nat_sol`: **Conformal Proximity Theorem** showing
  some `z ∈ ℕ^k` solving `A z = b` satisfies `‖z - x₀‖_∞ ≤ k · r!`, reducing `A z = b` to
  bounded nonnegative variables `y j ≤ 2 k r!`.
-/

public section

namespace Papers.arxiv_1706_07851

open Finset
open scoped Matrix

/-! ### Determinant bound for `{-1, 0, 1}` matrices -/

/-- Any `d × d` integer matrix with entries in `{-1, 0, 1}` has `|det M| ≤ d!`. -/
theorem abs_det_le_factorial {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (hM : ∀ i j, |M i j| ≤ 1) : |M.det| ≤ (d.factorial : ℤ) := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin d, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin d), |(Equiv.Perm.sign σ : ℤ) • ∏ i : Fin d, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), (1 : ℤ) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have habs_prod : ∀ s : Finset (Fin d),
            |∏ i ∈ s, M (σ i) i| = ∏ i ∈ s, |M (σ i) i| := fun s =>
          Finset.induction_on s (by simp) fun a s ha ih => by
            rw [Finset.prod_insert ha, Finset.prod_insert ha, abs_mul, ih]
        rw [zsmul_eq_mul, abs_mul, habs_prod]
        have hprod : ∏ i : Fin d, |M (σ i) i| ≤ 1 := by
          have hnat : ∏ i : Fin d, Int.natAbs (M (σ i) i) ≤ 1 :=
            Finset.prod_le_one fun i _ => by
              have h := hM (σ i) i
              rw [← Int.natCast_natAbs] at h
              exact_mod_cast h
          have hcast : ((∏ i : Fin d, Int.natAbs (M (σ i) i) : ℕ) : ℤ) ≤ 1 := by
            exact_mod_cast hnat
          simpa only [Nat.cast_prod, Int.natCast_natAbs] using hcast
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, hprod]
    _ = (d.factorial : ℤ) := by
        simp [Fintype.card_perm]

/-! ### Basic feasible solutions and Cramer representation -/

/-- Matrix-vector multiplication expressed as linear combination of columns. -/
private lemma mulVec_eq_sum_col {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℚ) (x : Fin k → ℚ) :
    A *ᵥ x = ∑ j : Fin k, x j • A.col j := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Any feasible nonnegative rational system `A x = b` admits a basic feasible solution `x₀ ≥ 0`
whose active columns `{ A.col j | x₀ j ≠ 0 }` are linearly independent over `ℚ`. -/
theorem exists_basic_nonneg_sol {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℚ) (b : Fin r → ℚ)
    (hfeas : ∃ x : Fin k → ℚ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b) :
    ∃ x₀ : Fin k → ℚ, (∀ j, 0 ≤ x₀ j) ∧ A *ᵥ x₀ = b ∧
      LinearIndependent ℚ (fun j : {j : Fin k // x₀ j ≠ 0} => A.col j.val) := by
  classical
  have hind : ∀ n (x : Fin k → ℚ),
      (Finset.univ.filter fun j => x j ≠ 0).card ≤ n →
      (∀ j, 0 ≤ x j) → A *ᵥ x = b →
      ∃ x₀ : Fin k → ℚ, (∀ j, 0 ≤ x₀ j) ∧ A *ᵥ x₀ = b ∧
        LinearIndependent ℚ (fun j : {j : Fin k // x₀ j ≠ 0} => A.col j.val) := by
    intro n
    induction n with
    | zero =>
      intro x hcard hnn hAx
      have hx0 : ∀ j, x j = 0 := by
        intro j
        by_contra hne
        have hmem : j ∈ Finset.univ.filter fun j => x j ≠ 0 := by simp [hne]
        have := Finset.card_pos.2 ⟨j, hmem⟩
        omega
      refine ⟨x, hnn, hAx, ?_⟩
      have : IsEmpty {j : Fin k // x j ≠ 0} := ⟨fun j => j.2 (hx0 j.1)⟩
      exact linearIndependent_empty_type
    | succ n ih =>
      intro x hcard hnn hAx
      by_cases hli : LinearIndependent ℚ (fun j : {j : Fin k // x j ≠ 0} => A.col j.val)
      · exact ⟨x, hnn, hAx, hli⟩
      · rw [Fintype.not_linearIndependent_iff] at hli
        obtain ⟨c, hcsum, j₀, hj₀⟩ := hli
        let d₀ : Fin k → ℚ := fun j => if hj : x j ≠ 0 then c ⟨j, hj⟩ else 0
        have hd₀_ker : A *ᵥ d₀ = 0 := by
          rw [mulVec_eq_sum_col]
          have h1 : ∑ j : Fin k, d₀ j • A.col j =
              ∑ j ∈ Finset.univ.filter (fun j => x j ≠ 0), d₀ j • A.col j := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
            simp [d₀, hnot]
          rw [h1]
          have h2 : ∑ j ∈ Finset.univ.filter (fun j => x j ≠ 0), d₀ j • A.col j =
              ∑ j : {j : Fin k // x j ≠ 0}, c j • A.col j.val := by
            rw [← Finset.sum_coe_sort (Finset.univ.filter fun j => x j ≠ 0)
              (fun j => d₀ j • A.col j)]
            refine Fintype.sum_equiv
              (Equiv.subtypeEquivRight fun j => by simp) _ _ fun j => ?_
            have hjne : x j.val ≠ 0 := (Finset.mem_filter.1 j.2).2
            dsimp only [d₀]
            rw [dite_eq_left hjne]
            rfl
          rw [h2, hcsum]
        let sgn : ℚ := if 0 < c j₀ then 1 else -1
        let d : Fin k → ℚ := fun j => sgn * d₀ j
        have hd_ker : A *ᵥ d = 0 := by
          have : d = sgn • d₀ := rfl
          rw [this, Matrix.mulVec_smul, hd₀_ker, smul_zero]
        have hd_supp : ∀ j, x j = 0 → d j = 0 := fun j hj => by simp [d, d₀, hj]
        have hd_pos_j0 : 0 < d j₀.1 := by
          have hval : d₀ j₀.1 = c j₀ := by simp [d₀, j₀.2]
          simp only [d, sgn, hval]
          split_ifs with h
          · linarith
          · have hlt : c j₀ < 0 := lt_of_le_of_ne (not_lt.1 h) hj₀
            linarith
        let P := Finset.univ.filter fun j : Fin k => 0 < d j
        have hP_ne : P.Nonempty := ⟨j₀.1, by simp [P, hd_pos_j0]⟩
        obtain ⟨jstar, hjstarP, hmin⟩ := Finset.exists_min_image P (fun j => x j / d j) hP_ne
        have hdjstar : 0 < d jstar := (Finset.mem_filter.1 hjstarP).2
        have hxjstar_ne : x jstar ≠ 0 := fun h0 => by linarith [hd_supp jstar h0]
        let t : ℚ := x jstar / d jstar
        have ht_nn : 0 ≤ t := div_nonneg (hnn jstar) hdjstar.le
        let x' : Fin k → ℚ := fun j => x j - t * d j
        have hx'_nn : ∀ j, 0 ≤ x' j := by
          intro j
          by_cases hdj : 0 < d j
          · have hjP : j ∈ P := by simp [P, hdj]
            have hle : t ≤ x j / d j := hmin j hjP
            have hmul : t * d j ≤ x j := (le_div_iff₀ hdj).1 hle
            dsimp [x']; linarith
          · have hle : d j ≤ 0 := not_lt.1 hdj
            have : t * d j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_nn hle
            dsimp [x']; linarith [hnn j]
        have hx'_eq : A *ᵥ x' = b := by
          have : x' = x - t • d := rfl
          rw [this, Matrix.mulVec_sub, Matrix.mulVec_smul, hAx, hd_ker, smul_zero, sub_zero]
        have hx'_jstar : x' jstar = 0 := by
          dsimp [x', t]; field_simp [hdjstar.ne']; ring
        have hsub : (Finset.univ.filter fun j => x' j ≠ 0) ⊆
            (Finset.univ.filter fun j => x j ≠ 0).erase jstar := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hj ⊢
          refine ⟨fun h => hj (h ▸ hx'_jstar), fun hx0 => hj ?_⟩
          simp [x', hx0, hd_supp j hx0]
        have hcard' : (Finset.univ.filter fun j => x' j ≠ 0).card ≤ n := by
          have hjmem : jstar ∈ Finset.univ.filter fun j => x j ≠ 0 := by simp [hxjstar_ne]
          have hlt := Finset.card_erase_lt_of_mem hjmem
          have hle := Finset.card_le_card hsub
          omega
        exact ih x' hcard' hx'_nn hx'_eq
  obtain ⟨x, hnn, hAx⟩ := hfeas
  exact hind k x ((Finset.card_filter_le _ _).trans (by simp)) hnn hAx

/-- **Cramer basic feasible solution**: if `A ∈ {-1, 0, 1}^{r × k}` has a nonnegative rational
solution `A x = b`, then some square minor `A_{ρ, γ}` of size `s ≤ min r k` has nonzero
determinant `|det| = D ∈ [1, r!]`, and its Cramer vector yields a nonnegative integer vector
`num : Fin k → ℕ` supported on `range γ` satisfying `A *ᵥ num = D • b`. -/
theorem exists_cramer_basic_sol {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℤ)
    (hA : ∀ i j, |A i j| ≤ 1) (b : Fin r → ℤ)
    (hfeas : ∃ x : Fin k → ℚ, (∀ j, 0 ≤ x j) ∧
      A.map (Int.cast : ℤ → ℚ) *ᵥ x = fun i => (b i : ℚ)) :
    ∃ (s : ℕ) (ρ : Fin s → Fin r) (γ : Fin s → Fin k),
      s ≤ r ∧ s ≤ k ∧ Function.Injective ρ ∧ Function.Injective γ ∧
      (A.submatrix ρ γ).det ≠ 0 ∧
      let M : Matrix (Fin s) (Fin s) ℤ := A.submatrix ρ γ
      let D := Int.natAbs M.det
      let sgn : ℤ := if 0 < M.det then 1 else -1
      let num : Fin k → ℤ := fun j =>
        if h : ∃ q : Fin s, γ q = j then
          sgn * Matrix.cramer M (fun p => b (ρ p)) h.choose
        else 0
      1 ≤ D ∧ D ≤ r.factorial ∧ (∀ j, 0 ≤ num j) ∧ A *ᵥ num = (D : ℤ) • b := by
  classical
  let Aq : Matrix (Fin r) (Fin k) ℚ := A.map (Int.cast : ℤ → ℚ)
  let bq : Fin r → ℚ := fun i => (b i : ℚ)
  obtain ⟨x₀, hx₀_nn, hx₀_eq, hx₀_li⟩ := exists_basic_nonneg_sol Aq bq hfeas
  let S := {j : Fin k // x₀ j ≠ 0}
  let s := Fintype.card S
  let eS : Fin s ≃ S := (Fintype.equivFin S).symm
  let γ : Fin s → Fin k := fun q => (eS q).val
  have hγ_inj : Function.Injective γ := fun q₁ q₂ h => eS.injective (Subtype.ext h)
  let AS : Matrix (Fin r) (Fin s) ℚ := fun i q => Aq i (γ q)
  have hAS_li : LinearIndependent ℚ AS.col := by
    have hcol : AS.col = (fun j : S => Aq.col j.val) ∘ eS := by
      ext q i; rfl
    rw [hcol]
    exact hx₀_li.comp eS eS.injective
  have hAS_rank : AS.rank = s := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hAS_li, Fintype.card_fin]
  have hs_le_r : s ≤ r := by
    have := AS.rank_le_height
    simpa [hAS_rank] using this
  have hs_le_k : s ≤ k :=
    (Fintype.card_subtype_le (fun j : Fin k => x₀ j ≠ 0)).trans (by simp)
  obtain ⟨ρ₀, c₀, hρ₀_inj, hc₀_inj, hdet₀⟩ := Matrix.exists_submatrix_det_ne_zero AS
  let eRank : Fin s ≃ Fin AS.rank := finCongr hAS_rank.symm
  let ρ : Fin s → Fin r := ρ₀ ∘ eRank
  have hρ_inj : Function.Injective ρ := hρ₀_inj.comp eRank.injective
  let σc : Equiv.Perm (Fin s) :=
    Equiv.ofBijective (c₀ ∘ eRank) (Finite.injective_iff_bijective.1 (hc₀_inj.comp eRank.injective))
  let M : Matrix (Fin s) (Fin s) ℤ := A.submatrix ρ γ
  let Mq : Matrix (Fin s) (Fin s) ℚ := M.map (Int.cast : ℤ → ℚ)
  have hMq_det : Mq.det ≠ 0 := by
    have hsub : Mq.submatrix id σc = (AS.submatrix ρ₀ c₀).submatrix eRank eRank := by
      ext p q; rfl
    have hdet_re : ((AS.submatrix ρ₀ c₀).submatrix eRank eRank).det ≠ 0 := by
      have hre : (AS.submatrix ρ₀ c₀).submatrix eRank eRank =
          Matrix.reindex eRank.symm eRank.symm (AS.submatrix ρ₀ c₀) := rfl
      rw [hre, Matrix.det_reindex_self]; exact hdet₀
    rw [← hsub, Matrix.det_permute', mul_ne_zero_iff] at hdet_re
    exact hdet_re.2
  have hM_det : M.det ≠ 0 := by
    intro h0
    apply hMq_det
    have : Mq.det = (M.det : ℚ) := ((Int.castRingHom ℚ).map_det M).symm
    rw [this, h0, Int.cast_zero]
  have hD_le : Int.natAbs M.det ≤ r.factorial := by
    have h1 : |M.det| ≤ (s.factorial : ℤ) := abs_det_le_factorial M fun p q => hA (ρ p) (γ q)
    have h2 : (Int.natAbs M.det : ℤ) ≤ (s.factorial : ℤ) := by
      rwa [Int.natCast_natAbs]
    have h3 : Int.natAbs M.det ≤ s.factorial := by exact_mod_cast h2
    exact h3.trans (Nat.factorial_le hs_le_r)
  have hD_pos : 1 ≤ Int.natAbs M.det := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 hM_det)
  -- `Mq *ᵥ (x₀ ∘ γ) = bq ∘ ρ`, so by Cramer `M.det * x₀ (γ q) = M.cramer (b ∘ ρ) q`
  have hMq_x : Mq *ᵥ (x₀ ∘ γ) = bq ∘ ρ := by
    ext p
    have hrow := congrFun hx₀_eq (ρ p)
    dsimp only [Function.comp_apply]
    rw [← hrow]
    simp only [Mq, M, Aq, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.map_apply,
      Function.comp_apply]
    symm
    have hsum1 : ∑ j : Fin k, (A (ρ p) j : ℚ) * x₀ j =
        ∑ j ∈ Finset.univ.filter (fun j => x₀ j ≠ 0), (A (ρ p) j : ℚ) * x₀ j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      simp [hnot]
    rw [hsum1, ← Finset.sum_coe_sort (Finset.univ.filter fun j => x₀ j ≠ 0)
      (fun j => (A (ρ p) j : ℚ) * x₀ j)]
    refine Fintype.sum_equiv ((Equiv.subtypeEquivRight fun j => by simp).trans eS.symm) _ _
      fun j => by simp [γ]
  have hcramer_eq : ∀ q : Fin s,
      (M.det : ℚ) * x₀ (γ q) = (M.cramer (fun p => b (ρ p)) q : ℚ) := by
    have hmul : Mq *ᵥ (Mq.det • (x₀ ∘ γ) - Mq.cramer (bq ∘ ρ)) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hMq_x, Matrix.mulVec_cramer, sub_self]
    have hzero : Mq.det • (x₀ ∘ γ) - Mq.cramer (bq ∘ ρ) = 0 := by
      have hunit : IsUnit Mq.det := isUnit_iff_ne_zero.2 hMq_det
      have hinv := congrArg (fun v => Mq⁻¹ *ᵥ v) hmul
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hinv
      exact hinv
    intro q
    have hq := congrFun hzero q
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero,
      Function.comp_apply] at hq
    have hdet_cast : Mq.det = (M.det : ℚ) := ((Int.castRingHom ℚ).map_det M).symm
    have hcr_cast : Mq.cramer (bq ∘ ρ) q = (M.cramer (fun p => b (ρ p)) q : ℚ) := by
      rw [Matrix.cramer_apply, Matrix.cramer_apply]
      have hup : Mq.updateCol q (bq ∘ ρ) = (M.updateCol q (fun p => b (ρ p))).map
          (Int.cast : ℤ → ℚ) := by
        ext i j; by_cases hj : j = q <;> simp [hj, Mq, bq]
      rw [hup]
      exact ((Int.castRingHom ℚ).map_det _).symm
    rw [← hdet_cast, ← hcr_cast]
    exact hq
  let D := Int.natAbs M.det
  let sgn : ℤ := if 0 < M.det then 1 else -1
  let num : Fin k → ℤ := fun j =>
    if h : ∃ q : Fin s, γ q = j then sgn * M.cramer (fun p => b (ρ p)) h.choose else 0
  have hsgn_det : (sgn : ℚ) * (M.det : ℚ) = (D : ℚ) := by
    have h1 : sgn * M.det = (D : ℤ) := by
      dsimp [sgn, D]
      split_ifs with h
      · rw [one_mul, Int.natAbs_of_nonneg h.le]
      · have hlt : M.det < 0 := lt_of_le_of_ne (not_lt.1 h) hM_det
        rw [neg_one_mul, ← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]
    exact_mod_cast h1
  have hnum_eq : ∀ j : Fin k, (num j : ℚ) = (D : ℚ) * x₀ j := by
    intro j
    by_cases h : ∃ q : Fin s, γ q = j
    · simp only [num, h, ↓reduceDIte, Int.cast_mul]
      have hq := h.choose_spec
      rw [← hcramer_eq h.choose, hq, ← mul_assoc, hsgn_det]
    · simp only [num, h, ↓reduceDIte, Int.cast_zero]
      have hx0 : x₀ j = 0 := by
        by_contra hne
        exact h ⟨eS.symm ⟨j, hne⟩, by simp [γ]⟩
      rw [hx0, mul_zero]
  refine ⟨s, ρ, γ, hs_le_r, hs_le_k, hρ_inj, hγ_inj, hM_det, hD_pos, hD_le, fun j => ?_, ?_⟩
  · have hnnq : (0 : ℚ) ≤ (num j : ℚ) := by
      rw [hnum_eq j]
      exact mul_nonneg (Nat.cast_nonneg D) (hx₀_nn j)
    exact_mod_cast hnnq
  · ext i
    have hq : ((A *ᵥ num) i : ℚ) = (((D : ℤ) • b) i : ℚ) := by
      have h1 : ((A *ᵥ num) i : ℚ) = (Aq *ᵥ fun j => (num j : ℚ)) i := by
        simp [Aq, Matrix.mulVec, dotProduct]
      have h2 : (fun j => (num j : ℚ)) = (D : ℚ) • x₀ := funext hnum_eq
      rw [h1, h2, Matrix.mulVec_smul, hx₀_eq]
      simp [bq]
    exact_mod_cast hq

/-! ### Conformal kernel decomposition and Proximity Theorem -/

/-- Two vectors `δ, u : Fin k → ℚ` are *sign-conformal* (`u` conforms to `δ`) when every
coordinate of `u` agrees in sign with (or vanishes alongside) the corresponding entry of `δ`. -/
private def Conformal {k : ℕ} (δ u : Fin k → ℚ) : Prop :=
  ∀ j, (0 ≤ δ j → 0 ≤ u j) ∧ (δ j ≤ 0 → u j ≤ 0)

private lemma Conformal.refl {k : ℕ} (δ : Fin k → ℚ) : Conformal δ δ :=
  fun _ => ⟨id, id⟩

private lemma Conformal.trans {k : ℕ} {δ u v : Fin k → ℚ}
    (h1 : Conformal δ u) (h2 : Conformal u v) : Conformal δ v :=
  fun j => ⟨fun h => (h2 j).1 ((h1 j).1 h), fun h => (h2 j).2 ((h1 j).2 h)⟩

private lemma Conformal.zero_of_zero {k : ℕ} {δ u : Fin k → ℚ}
    (h : Conformal δ u) {j : Fin k} (hj : δ j = 0) : u j = 0 :=
  le_antisymm ((h j).2 hj.le) ((h j).1 hj.ge)

private lemma Conformal.smul_pos {k : ℕ} {δ u : Fin k → ℚ}
    (h : Conformal δ u) {c : ℚ} (hc : 0 < c) : Conformal δ (c • u) :=
  fun j => ⟨fun h0 => mul_nonneg hc.le ((h j).1 h0),
    fun h0 => mul_nonpos_of_nonneg_of_nonpos hc.le ((h j).2 h0)⟩

/-- Given a nonzero kernel vector `δ ∈ ker A_ℚ` of a `{-1, 0, 1}` matrix
`A : Matrix (Fin r) (Fin k) ℤ`, there exists a nonzero integer kernel vector `v ∈ ker A` that
conforms to `δ` and satisfies `‖v‖_∞ ≤ r!`. -/
private theorem exists_conformal_cramer_vec {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℤ)
    (hA : ∀ i j, |A i j| ≤ 1) {δ : Fin k → ℚ} (hδ_ne : δ ≠ 0)
    (hδ_ker : A.map (Int.cast : ℤ → ℚ) *ᵥ δ = 0) :
    ∃ v : Fin k → ℤ, v ≠ 0 ∧ A *ᵥ v = 0 ∧ Conformal δ (fun j => (v j : ℚ)) ∧
      ∀ j, |v j| ≤ (r.factorial : ℤ) := by
  classical
  let Aq : Matrix (Fin r) (Fin k) ℚ := A.map (Int.cast : ℤ → ℚ)
  let supp : (Fin k → ℚ) → Finset (Fin k) := fun u => Finset.univ.filter fun j => u j ≠ 0
  let P : ℕ → Prop := fun n =>
    ∃ u : Fin k → ℚ, u ≠ 0 ∧ Aq *ᵥ u = 0 ∧ Conformal δ u ∧ (supp u).card = n
  have hP_ex : ∃ n, P n := ⟨(supp δ).card, δ, hδ_ne, hδ_ker, Conformal.refl δ, rfl⟩
  let m0 := Nat.find hP_ex
  obtain ⟨u, hu_ne, hu_ker, hu_conf, hu_card⟩ := Nat.find_spec hP_ex
  -- Minimal-support conformal kernel vector has 1-dimensional kernel on its support!
  have hdim1 : ∀ w : Fin k → ℚ, Aq *ᵥ w = 0 → (∀ j, u j = 0 → w j = 0) →
      ∃ c : ℚ, w = c • u := by
    intro w hw_ker hw_supp
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, u j₀ ≠ 0 := Function.ne_iff.1 hu_ne
    let c₀ : ℚ := w j₀ / u j₀
    let w' : Fin k → ℚ := w - c₀ • u
    by_cases hw'0 : w' = 0
    · exact ⟨c₀, sub_eq_zero.1 hw'0⟩
    · exfalso
      have hw'_ker : Aq *ᵥ w' = 0 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hw_ker, hu_ker, smul_zero, sub_zero]
      have hw'_j0 : w' j₀ = 0 := by
        simp [w', c₀, div_mul_cancel₀ _ hj₀]
      have hw'_supp : ∀ j, u j = 0 → w' j = 0 := fun j hj => by
        simp [w', hw_supp j hj, hj]
      obtain ⟨j₁, hj₁⟩ : ∃ j₁, w' j₁ ≠ 0 := Function.ne_iff.1 hw'0
      have huj₁ : u j₁ ≠ 0 := fun h0 => hj₁ (hw'_supp j₁ h0)
      let sgn : ℚ := if 0 < u j₁ * w' j₁ then 1 else -1
      let w'' : Fin k → ℚ := sgn • w'
      have hw''_ker : Aq *ᵥ w'' = 0 := by rw [Matrix.mulVec_smul, hw'_ker, smul_zero]
      have hw''_j0 : w'' j₀ = 0 := by simp [w'', hw'_j0]
      have hw''_supp : ∀ j, u j = 0 → w'' j = 0 := fun j hj => by simp [w'', hw'_supp j hj]
      have hpos_j1 : 0 < u j₁ * w'' j₁ := by
        simp only [w'', Pi.smul_apply, smul_eq_mul, sgn]
        split_ifs with h
        · linarith
        · have hne : u j₁ * w' j₁ ≠ 0 := mul_ne_zero huj₁ hj₁
          have hlt : u j₁ * w' j₁ < 0 := lt_of_le_of_ne (not_lt.1 h) hne
          nlinarith
      let Q := Finset.univ.filter fun j : Fin k => 0 < u j * w'' j
      have hQ_ne : Q.Nonempty := ⟨j₁, by simp [Q, hpos_j1]⟩
      obtain ⟨jstar, hjstarQ, hmin⟩ := Finset.exists_min_image Q (fun j => u j / w'' j) hQ_ne
      have hmul_pos : 0 < u jstar * w'' jstar := (Finset.mem_filter.1 hjstarQ).2
      have hw''_jstar : w'' jstar ≠ 0 := fun h0 => by simp [h0] at hmul_pos
      have hu_jstar : u jstar ≠ 0 := fun h0 => by simp [h0] at hmul_pos
      let t : ℚ := u jstar / w'' jstar
      have ht_pos : 0 < t := by
        dsimp [t]
        rw [div_pos_iff]
        rcases lt_or_gt_of_ne hw''_jstar with hwlt | hwgt
        · exact Or.inr ⟨by nlinarith, hwlt⟩
        · exact Or.inl ⟨by nlinarith, hwgt⟩
      let u' : Fin k → ℚ := u - t • w''
      have hu'_ne : u' ≠ 0 := fun h0 => hj₀ (by
        have := congrFun h0 j₀; simpa [u', hw''_j0] using this)
      have hu'_ker : Aq *ᵥ u' = 0 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hu_ker, hw''_ker, smul_zero, sub_zero]
      have hu'_conf_u : Conformal u u' := by
        intro j
        by_cases hqj : j ∈ Q
        · have hpos : 0 < u j * w'' j := (Finset.mem_filter.1 hqj).2
          have hle : t ≤ u j / w'' j := hmin j hqj
          constructor <;> intro hsign
          · have huj_pos : 0 < u j := lt_of_le_of_ne hsign (fun h0 => by simp [← h0] at hpos)
            have hwj_pos : 0 < w'' j := by nlinarith
            have : t * w'' j ≤ u j := (le_div_iff₀ hwj_pos).1 hle
            simp only [u', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
          · have huj_neg : u j < 0 := lt_of_le_of_ne hsign (fun h0 => by simp [h0] at hpos)
            have hwj_neg : w'' j < 0 := by nlinarith
            have hneg_pos : 0 < -w'' j := neg_pos.2 hwj_neg
            have hle' : t ≤ (-u j) / (-w'' j) := by
              simpa [neg_div_neg_eq] using hle
            have : t * (-w'' j) ≤ -u j := (le_div_iff₀ hneg_pos).1 hle'
            simp only [u', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
        · have hnp : u j * w'' j ≤ 0 := not_lt.1 (by simpa [Q] using hqj)
          constructor <;> intro hsign
          · by_cases h0 : u j = 0
            · simp [u', h0, hw''_supp j h0]
            · have huj_pos : 0 < u j := lt_of_le_of_ne hsign (Ne.symm h0)
              have hwj_le : w'' j ≤ 0 := by nlinarith
              simp only [u', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; nlinarith
          · by_cases h0 : u j = 0
            · simp [u', h0, hw''_supp j h0]
            · have huj_neg : u j < 0 := lt_of_le_of_ne hsign h0
              have hwj_ge : 0 ≤ w'' j := by nlinarith
              simp only [u', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; nlinarith
      have hu'_jstar : u' jstar = 0 := by
        simp [u', t, div_mul_cancel₀ _ hw''_jstar]
      have hsub : supp u' ⊆ (supp u).erase jstar := by
        intro j hj
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hj ⊢
        exact ⟨fun h => hj (h ▸ hu'_jstar), fun h0 => hj (hu'_conf_u.zero_of_zero h0)⟩
      have hlt : (supp u').card < m0 := by
        dsimp [m0]
        rw [← hu_card]
        exact (Finset.card_le_card hsub).trans_lt
          (Finset.card_erase_lt_of_mem (by simp [supp, hu_jstar]))
      exact Nat.find_min hP_ex hlt ⟨u', hu'_ne, hu'_ker, hu_conf.trans hu'_conf_u, rfl⟩
  -- Pick `j₁ ∈ supp u`, set `S' = (supp u).erase j₁`; columns on `S'` are linearly independent!
  obtain ⟨j₁, hj₁⟩ : ∃ j₁, u j₁ ≠ 0 := Function.ne_iff.1 hu_ne
  let S' := (supp u).erase j₁
  let s := S'.card
  let eS' : Fin s ≃ S' := (Fintype.equivFinOfCardEq (Fintype.card_coe S')).symm
  let γ : Fin s → Fin k := fun q => (eS' q).val
  let AS : Matrix (Fin r) (Fin s) ℚ := fun i q => Aq i (γ q)
  have hAS_li : LinearIndependent ℚ AS.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hcsum q
    let w : Fin k → ℚ := fun j => if hj : j ∈ S' then c (eS'.symm ⟨j, hj⟩) else 0
    have hw_ker : Aq *ᵥ w = 0 := by
      rw [mulVec_eq_sum_col]
      have h1 : ∑ j : Fin k, w j • Aq.col j = ∑ j ∈ S', w j • Aq.col j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => by simp [w, hnot]
      rw [h1, ← Finset.sum_coe_sort S' (fun j => w j • Aq.col j)]
      have h2 : ∑ j : S', w j.val • Aq.col j.val = ∑ q : Fin s, c q • AS.col q := by
        symm
        refine Fintype.sum_equiv eS' _ _ fun q => ?_
        simp [w, γ, AS]; rfl
      rw [h2, hcsum]
    have hw_supp : ∀ j, u j = 0 → w j = 0 := fun j hj => by
      have hnot : j ∉ S' := by simp [S', supp, hj]
      simp [w, hnot]
    obtain ⟨lam, hlam⟩ := hdim1 w hw_ker hw_supp
    have hj1_not : j₁ ∉ S' := Finset.notMem_erase j₁ (supp u)
    have hlam0 : lam = 0 := by
      have h1 := congrFun hlam j₁
      simp only [w, hj1_not, ↓reduceDIte, Pi.smul_apply, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_right hj₁
    have hq := congrFun hlam (γ q)
    simp only [hlam0, zero_smul, Pi.zero_apply, w, γ, (eS' q).2, ↓reduceDIte,
      Subtype.coe_eta, Equiv.symm_apply_apply] at hq
    exact hq
  have hAS_rank : AS.rank = s := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hAS_li, Fintype.card_fin]
  have hs_le_r : s ≤ r := by
    have := AS.rank_le_height
    simpa [hAS_rank] using this
  obtain ⟨ρ₀, c₀, hρ₀_inj, hc₀_inj, hdet₀⟩ := Matrix.exists_submatrix_det_ne_zero AS
  let eRank : Fin s ≃ Fin AS.rank := finCongr hAS_rank.symm
  let ρ : Fin s → Fin r := ρ₀ ∘ eRank
  let σc : Equiv.Perm (Fin s) :=
    Equiv.ofBijective (c₀ ∘ eRank) (Finite.injective_iff_bijective.1 (hc₀_inj.comp eRank.injective))
  let M : Matrix (Fin s) (Fin s) ℤ := A.submatrix ρ γ
  let Mq : Matrix (Fin s) (Fin s) ℚ := M.map (Int.cast : ℤ → ℚ)
  have hMq_det : Mq.det ≠ 0 := by
    have hsub : Mq.submatrix id σc = (AS.submatrix ρ₀ c₀).submatrix eRank eRank := by
      ext p q; rfl
    have hdet_re : ((AS.submatrix ρ₀ c₀).submatrix eRank eRank).det ≠ 0 := by
      have hre : (AS.submatrix ρ₀ c₀).submatrix eRank eRank =
          Matrix.reindex eRank.symm eRank.symm (AS.submatrix ρ₀ c₀) := rfl
      rw [hre, Matrix.det_reindex_self]; exact hdet₀
    rw [← hsub, Matrix.det_permute', mul_ne_zero_iff] at hdet_re
    exact hdet_re.2
  have hM_det : M.det ≠ 0 := by
    intro h0
    apply hMq_det
    have : Mq.det = (M.det : ℚ) := ((Int.castRingHom ℚ).map_det M).symm
    rw [this, h0, Int.cast_zero]
  -- Define integer Cramer kernel vector `v₀` supported on `S' ∪ {j₁}`!
  let col1 : Fin s → ℤ := fun p => A (ρ p) j₁
  let v₀ : Fin k → ℤ := fun j =>
    if j = j₁ then M.det
    else if hj : j ∈ S' then -(M.cramer col1 (eS'.symm ⟨j, hj⟩))
    else 0
  -- Prove `(v₀ : Fin k → ℚ) = ((M.det : ℚ) / u j₁) • u` directly via invertibility of `Mq`!
  have hv₀_eq : (fun j => (v₀ j : ℚ)) = ((M.det : ℚ) / u j₁) • u := by
    let α : ℚ := (M.det : ℚ) / u j₁
    let diff : Fin k → ℚ := fun j => (v₀ j : ℚ) - α * u j
    have hdiff_j1 : diff j₁ = 0 := by
      simp [diff, v₀, α, div_mul_cancel₀ _ hj₁]
    have hdiff_out : ∀ j, j ∉ S' → diff j = 0 := by
      intro j hj
      by_cases hjj1 : j = j₁
      · exact hjj1 ▸ hdiff_j1
      · have hu0 : u j = 0 := by
          by_contra hne
          exact hj (Finset.mem_erase.2 ⟨hjj1, by simp [supp, hne]⟩)
        simp [diff, v₀, hjj1, hj, hu0]
    have hMq_diff : Mq *ᵥ (diff ∘ γ) = 0 := by
      ext p
      have hrow_u : ∑ q : Fin s, Mq p q * u (γ q) + (A (ρ p) j₁ : ℚ) * u j₁ = 0 := by
        have hrow := congrFun hu_ker (ρ p)
        simp only [Aq, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hrow
        rw [← hrow]
        have h1 : ∑ j : Fin k, (A (ρ p) j : ℚ) * u j =
            ∑ j ∈ supp u, (A (ρ p) j : ℚ) * u j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => by
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
            simp [hnot]
        rw [h1, ← Finset.add_sum_erase _ _ (show j₁ ∈ supp u by simp [supp, hj₁]), add_comm]
        congr 1
        change ∑ q : Fin s, Mq p q * u (γ q) = ∑ x ∈ S', (A (ρ p) x : ℚ) * u x
        rw [← Finset.sum_coe_sort S' (fun x => (A (ρ p) x : ℚ) * u x)]
        exact Fintype.sum_equiv eS' _ _ fun q => by simp [Mq, M, γ]
      have hrow_v0 : ∑ q : Fin s, Mq p q * (v₀ (γ q) : ℚ) +
          (A (ρ p) j₁ : ℚ) * (M.det : ℚ) = 0 := by
        have hcr := congrFun (Matrix.mulVec_cramer M col1) p
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, col1] at hcr
        have hcrq : ∑ q : Fin s, Mq p q * (M.cramer col1 q : ℚ) =
            (M.det : ℚ) * (A (ρ p) j₁ : ℚ) := by
          have : (∑ q : Fin s, M p q * M.cramer col1 q : ℤ) = M.det * A (ρ p) j₁ := hcr
          have hq : ((∑ q : Fin s, M p q * M.cramer col1 q : ℤ) : ℚ) =
              ((M.det * A (ρ p) j₁ : ℤ) : ℚ) := by exact_mod_cast this
          simpa [Mq, M] using hq
        have hv0_q : ∀ q : Fin s, (v₀ (γ q) : ℚ) = -(M.cramer col1 q : ℚ) := by
          intro q
          have hne : γ q ≠ j₁ := (Finset.mem_erase.1 (eS' q).2).1
          simp [v₀, hne, γ, (eS' q).2]
        simp only [hv0_q, mul_neg, Finset.sum_neg_distrib, hcrq]
        ring
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply, diff, mul_sub,
        Finset.sum_sub_distrib, Pi.zero_apply]
      have hmul : ∑ q : Fin s, Mq p q * (α * u (γ q)) =
          α * ∑ q : Fin s, Mq p q * u (γ q) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      rw [hmul]
      have h1 : ∑ q : Fin s, Mq p q * (v₀ (γ q) : ℚ) = -((A (ρ p) j₁ : ℚ) * (M.det : ℚ)) := by
        linarith
      have h2 : ∑ q : Fin s, Mq p q * u (γ q) = -((A (ρ p) j₁ : ℚ) * u j₁) := by linarith
      rw [h1, h2]
      dsimp [α]
      field_simp [hj₁]
      ring
    have hdiff_S' : diff ∘ γ = 0 := by
      have hunit : IsUnit Mq.det := isUnit_iff_ne_zero.2 hMq_det
      have hinv := congrArg (fun v => Mq⁻¹ *ᵥ v) hMq_diff
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hinv
      exact hinv
    funext j
    have hdj : diff j = 0 := by
      by_cases hj : j ∈ S'
      · have h := congrFun hdiff_S' (eS'.symm ⟨j, hj⟩)
        simpa [γ] using h
      · exact hdiff_out j hj
    exact sub_eq_zero.1 hdj
  let α : ℚ := (M.det : ℚ) / u j₁
  have hα_ne : α ≠ 0 := div_ne_zero (by exact_mod_cast hM_det) hj₁
  let sgn : ℤ := if 0 < α then 1 else -1
  let v : Fin k → ℤ := fun j => sgn * v₀ j
  have hv_scale : (fun j => (v j : ℚ)) = ((sgn : ℚ) * α) • u := by
    funext j
    have h1 := congrFun hv₀_eq j
    simp only [v, Int.cast_mul, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [h1, mul_assoc]
  have hsgnα_pos : 0 < (sgn : ℚ) * α := by
    dsimp [sgn]
    split_ifs with h
    · push_cast; linarith
    · have hlt : α < 0 := lt_of_le_of_ne (not_lt.1 h) hα_ne
      push_cast; linarith
  refine ⟨v, ?_, ?_, hu_conf.trans ((Conformal.refl u).smul_pos hsgnα_pos |> fun h =>
      hv_scale.symm ▸ h), fun j => ?_⟩
  · intro hv0
    have h1 := congrFun hv_scale j₁
    simp only [hv0, Pi.zero_apply, Int.cast_zero, Pi.smul_apply, smul_eq_mul] at h1
    exact (mul_ne_zero hsgnα_pos.ne' hj₁) h1.symm
  · ext i
    have hq : ((A *ᵥ v) i : ℚ) = (0 : ℚ) := by
      have h1 : ((A *ᵥ v) i : ℚ) = (Aq *ᵥ fun j => (v j : ℚ)) i := by
        simp [Aq, Matrix.mulVec, dotProduct]
      rw [h1, hv_scale, Matrix.mulVec_smul, hu_ker, smul_zero, Pi.zero_apply]
    exact_mod_cast hq
  · have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hv_abs : |v j| = |v₀ j| := by simp [v, abs_mul, hsgn_abs]
    rw [hv_abs]
    have hfact_le : (s.factorial : ℤ) ≤ (r.factorial : ℤ) := by
      exact_mod_cast Nat.factorial_le hs_le_r
    dsimp [v₀]
    split_ifs with h1 h2
    · exact (abs_det_le_factorial M fun p q => hA (ρ p) (γ q)).trans hfact_le
    · rw [abs_neg, Matrix.cramer_apply]
      refine (abs_det_le_factorial _ fun p q => ?_).trans hfact_le
      by_cases hq : q = eS'.symm ⟨j, h2⟩
      · simp [hq, col1, hA]
      · simp [hq, M, hA]
    · positivity

/-- Every kernel vector `δ ∈ ker A_ℚ` of a `{-1, 0, 1}` matrix `A : Matrix (Fin r) (Fin k) ℤ` is
a positive rational combination of at most `|supp δ|` sign-conformal integer kernel vectors
`v_t ∈ ker A` with `‖v_t‖_∞ ≤ r!`. -/
private theorem exists_conformal_decomp {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℤ)
    (hA : ∀ i j, |A i j| ≤ 1) (δ : Fin k → ℚ)
    (hδ_ker : A.map (Int.cast : ℤ → ℚ) *ᵥ δ = 0) :
    ∃ (m : ℕ) (lam : Fin m → ℚ) (v : Fin m → (Fin k → ℤ)),
      m ≤ k ∧ (∀ t, 0 < lam t) ∧ (∀ t, v t ≠ 0) ∧ (∀ t, A *ᵥ v t = 0) ∧
      (∀ t, Conformal δ (fun j => (v t j : ℚ))) ∧
      (∀ t j, |v t j| ≤ (r.factorial : ℤ)) ∧
      δ = ∑ t : Fin m, lam t • fun j => (v t j : ℚ) := by
  classical
  let Aq : Matrix (Fin r) (Fin k) ℚ := A.map (Int.cast : ℤ → ℚ)
  let supp : (Fin k → ℚ) → Finset (Fin k) := fun u => Finset.univ.filter fun j => u j ≠ 0
  have hind : ∀ n (δ : Fin k → ℚ), (supp δ).card ≤ n → Aq *ᵥ δ = 0 →
      ∃ (m : ℕ) (lam : Fin m → ℚ) (v : Fin m → (Fin k → ℤ)),
        m ≤ n ∧ (∀ t, 0 < lam t) ∧ (∀ t, v t ≠ 0) ∧ (∀ t, A *ᵥ v t = 0) ∧
        (∀ t, Conformal δ (fun j => (v t j : ℚ))) ∧
        (∀ t j, |v t j| ≤ (r.factorial : ℤ)) ∧
        δ = ∑ t : Fin m, lam t • fun j => (v t j : ℚ) := by
    intro n
    induction n with
    | zero =>
      intro δ hcard _
      have hδ0 : δ = 0 := by
        funext j
        by_contra hne
        simp only [Pi.zero_apply] at hne
        have hmem : j ∈ supp δ := by simp [supp, hne]
        have := Finset.card_pos.2 ⟨j, hmem⟩
        omega
      exact ⟨0, Fin.elim0, Fin.elim0, le_rfl, fun t => t.elim0, fun t => t.elim0,
        fun t => t.elim0, fun t => t.elim0, fun t => t.elim0, by simp [hδ0]⟩
    | succ n ih =>
      intro δ hcard hker
      by_cases hδ0 : δ = 0
      · exact ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun t => t.elim0, fun t => t.elim0,
          fun t => t.elim0, fun t => t.elim0, fun t => t.elim0, by simp [hδ0]⟩
      · obtain ⟨v, hv_ne, hv_ker, hv_conf, hv_bd⟩ := exists_conformal_cramer_vec A hA hδ0 hker
        let Q := Finset.univ.filter fun j : Fin k => v j ≠ 0
        have hQ_ne : Q.Nonempty := by
          obtain ⟨j, hj⟩ := Function.ne_iff.1 hv_ne
          simp only [Pi.zero_apply] at hj
          exact ⟨j, by simp [Q, hj]⟩
        obtain ⟨jstar, hjstarQ, hmin⟩ :=
          Finset.exists_min_image Q (fun j => δ j / (v j : ℚ)) hQ_ne
        have hvjstar : (v jstar : ℚ) ≠ 0 := by
          have := (Finset.mem_filter.1 hjstarQ).2; exact_mod_cast this
        have hδjstar : δ jstar ≠ 0 := fun h0 => hvjstar (hv_conf.zero_of_zero h0)
        let lam0 : ℚ := δ jstar / (v jstar : ℚ)
        have hlam0_pos : 0 < lam0 := by
          dsimp [lam0]
          rw [div_pos_iff]
          rcases lt_or_gt_of_ne hδjstar with hlt | hgt
          · have hv_neg : (v jstar : ℚ) < 0 :=
              lt_of_le_of_ne ((hv_conf jstar).2 hlt.le) hvjstar
            exact Or.inr ⟨hlt, hv_neg⟩
          · have hv_pos : 0 < (v jstar : ℚ) :=
              lt_of_le_of_ne ((hv_conf jstar).1 hgt.le) (Ne.symm hvjstar)
            exact Or.inl ⟨hgt, hv_pos⟩
        let δ' : Fin k → ℚ := δ - lam0 • fun j => (v j : ℚ)
        have hv_ker_q : Aq *ᵥ (fun j => (v j : ℚ)) = 0 := by
          ext i
          have h1 := congrFun hv_ker i
          have hq : ((A *ᵥ v) i : ℚ) = 0 := by exact_mod_cast h1
          simpa [Aq, Matrix.mulVec, dotProduct] using hq
        have hδ'_ker : Aq *ᵥ δ' = 0 := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hker, hv_ker_q, smul_zero, sub_zero]
        have hδ'_conf : Conformal δ δ' := by
          intro j
          by_cases hjQ : j ∈ Q
          · have hvj : (v j : ℚ) ≠ 0 := by
              have := (Finset.mem_filter.1 hjQ).2; exact_mod_cast this
            have hle : lam0 ≤ δ j / (v j : ℚ) := hmin j hjQ
            constructor <;> intro hsign
            · have hv_pos : 0 < (v j : ℚ) :=
                lt_of_le_of_ne ((hv_conf j).1 hsign) (Ne.symm hvj)
              have : lam0 * (v j : ℚ) ≤ δ j := (le_div_iff₀ hv_pos).1 hle
              simp only [δ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
            · have hv_neg : (v j : ℚ) < 0 :=
                lt_of_le_of_ne ((hv_conf j).2 hsign) hvj
              have hneg_pos : 0 < -(v j : ℚ) := neg_pos.2 hv_neg
              have hle' : lam0 ≤ (-δ j) / (-(v j : ℚ)) := by
                simpa [neg_div_neg_eq] using hle
              have : lam0 * (-(v j : ℚ)) ≤ -δ j := (le_div_iff₀ hneg_pos).1 hle'
              simp only [δ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
          · have hv0 : v j = 0 := not_not.1 (by simpa [Q] using hjQ)
            simp [δ', hv0]
        have hδ'_jstar : δ' jstar = 0 := by
          simp [δ', lam0, div_mul_cancel₀ _ hvjstar]
        have hsub : supp δ' ⊆ (supp δ).erase jstar := by
          intro j hj
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hj ⊢
          exact ⟨fun h => hj (h ▸ hδ'_jstar), fun h0 => hj (hδ'_conf.zero_of_zero h0)⟩
        have hcard' : (supp δ').card ≤ n := by
          have hjmem : jstar ∈ supp δ := by simp [supp, hδjstar]
          have hlt := Finset.card_erase_lt_of_mem hjmem
          have hle := Finset.card_le_card hsub
          omega
        obtain ⟨m', lam', v', hm', hlam', hv'ne, hv'ker, hv'conf, hv'bd, hδ'eq⟩ :=
          ih δ' hcard' hδ'_ker
        refine ⟨m' + 1, Fin.cons lam0 lam', Fin.cons v v', by omega,
          Fin.cases hlam0_pos hlam', Fin.cases hv_ne hv'ne, Fin.cases hv_ker hv'ker,
          Fin.cases hv_conf (fun t => hδ'_conf.trans (hv'conf t)),
          Fin.cases hv_bd hv'bd, ?_⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, ← hδ'eq, δ', add_sub_cancel]
  exact hind k δ ((Finset.card_filter_le _ _).trans (by simp)) hδ_ker

/-- **Conformal Proximity Theorem**: for any `{-1, 0, 1}` matrix `A : Matrix (Fin r) (Fin k) ℤ`,
integer vector `b`, and nonnegative rational solution `x₀` to `A x₀ = b`, if `A z = b` has ANY
solution `z ∈ ℕ^k`, then it has a solution `z ∈ ℕ^k` satisfying `‖z - x₀‖_∞ ≤ k · r!`. -/
theorem exists_close_nat_sol {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℤ)
    (hA : ∀ i j, |A i j| ≤ 1) (b : Fin r → ℤ) {x₀ : Fin k → ℚ}
    (hx₀_nn : ∀ j, 0 ≤ x₀ j) (hx₀_eq : A.map (Int.cast : ℤ → ℚ) *ᵥ x₀ = fun i => (b i : ℚ))
    (hnat : ∃ z : Fin k → ℕ, A *ᵥ (fun j => (z j : ℤ)) = b) :
    ∃ z : Fin k → ℕ, A *ᵥ (fun j => (z j : ℤ)) = b ∧
      ∀ j, |(z j : ℚ) - x₀ j| ≤ (k : ℚ) * (r.factorial : ℚ) := by
  classical
  -- Scale `x₀` by a common positive integer denominator `D` so the `ℓ₁` distance is a `ℕ`.
  let D : ℕ := ∏ j : Fin k, (x₀ j).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ => (x₀ j).pos
  have hD_q_pos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD_pos
  have hDx_int : ∀ j : Fin k, ∃ q : ℤ, (D : ℚ) * x₀ j = (q : ℚ) := by
    intro j
    have hdvd : (x₀ j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨(x₀ j).num * (c : ℤ), ?_⟩
    have hmul : x₀ j * ((x₀ j).den : ℚ) = ((x₀ j).num : ℚ) := Rat.mul_den_eq_num (x₀ j)
    have h1 : (D : ℚ) = ((x₀ j).den : ℚ) * (c : ℚ) := by exact_mod_cast hc
    rw [h1]
    push_cast
    calc ((x₀ j).den : ℚ) * (c : ℚ) * x₀ j
        = (x₀ j * ((x₀ j).den : ℚ)) * (c : ℚ) := by ring
      _ = ((x₀ j).num : ℚ) * (c : ℚ) := by rw [hmul]
  choose q hq using hDx_int
  let Ψ : (Fin k → ℕ) → ℕ := fun z => ∑ j : Fin k, Int.natAbs ((D : ℤ) * (z j : ℤ) - q j)
  let P : ℕ → Prop := fun n => ∃ z : Fin k → ℕ, A *ᵥ (fun j => (z j : ℤ)) = b ∧ Ψ z = n
  have hP_ex : ∃ n, P n := let ⟨z, hz⟩ := hnat; ⟨Ψ z, z, hz, rfl⟩
  obtain ⟨z, hz_eq, hz_min⟩ := Nat.find_spec hP_ex
  let δ : Fin k → ℚ := fun j => (z j : ℚ) - x₀ j
  have hδ_ker : A.map (Int.cast : ℤ → ℚ) *ᵥ δ = 0 := by
    have hz_q : A.map (Int.cast : ℤ → ℚ) *ᵥ (fun j => (z j : ℚ)) = fun i => (b i : ℚ) := by
      ext i
      have h1 := congrFun hz_eq i
      have h2 : ((A *ᵥ fun j => (z j : ℤ)) i : ℚ) = (b i : ℚ) := by exact_mod_cast h1
      simpa [Matrix.mulVec, dotProduct] using h2
    have : δ = (fun j => (z j : ℚ)) - x₀ := rfl
    rw [this, Matrix.mulVec_sub, hz_q, hx₀_eq, sub_self]
  obtain ⟨m, lam, v, hm, hlam_pos, hv_ne, hv_ker, hv_conf, hv_bd, hδ_eq⟩ :=
    exists_conformal_decomp A hA δ hδ_ker
  -- Minimality of `Ψ z` forces `lam t < 1` for every `t : Fin m`!
  have hlam_lt_one : ∀ t : Fin m, lam t < 1 := by
    intro t
    by_contra hge
    have hlam_ge : 1 ≤ lam t := not_lt.1 hge
    -- For every `j`, `|v t j| ≤ |δ j|` and `v t j` has the same sign as `δ j`.
    have hdom : ∀ j : Fin k,
        (0 ≤ δ j → 0 ≤ (v t j : ℚ) ∧ (v t j : ℚ) ≤ δ j) ∧
        (δ j ≤ 0 → (v t j : ℚ) ≤ 0 ∧ δ j ≤ (v t j : ℚ)) := by
      intro j
      have hsum_j : δ j = ∑ s : Fin m, lam s * (v s j : ℚ) := by
        have := congrFun hδ_eq j; simpa [Finset.sum_apply] using this
      constructor
      · intro hnn
        refine ⟨(hv_conf t j).1 hnn, ?_⟩
        have hterm_nn : ∀ s : Fin m, 0 ≤ lam s * (v s j : ℚ) := fun s =>
          mul_nonneg (hlam_pos s).le ((hv_conf s j).1 hnn)
        have h1 : lam t * (v t j : ℚ) ≤ ∑ s : Fin m, lam s * (v s j : ℚ) :=
          Finset.single_le_sum (fun s _ => hterm_nn s) (Finset.mem_univ t)
        have h2 : (v t j : ℚ) ≤ lam t * (v t j : ℚ) :=
          le_mul_of_one_le_left ((hv_conf t j).1 hnn) hlam_ge
        linarith
      · intro hnp
        refine ⟨(hv_conf t j).2 hnp, ?_⟩
        have hterm_np : ∀ s : Fin m, lam s * (v s j : ℚ) ≤ 0 := fun s =>
          mul_nonpos_of_nonneg_of_nonpos (hlam_pos s).le ((hv_conf s j).2 hnp)
        have h1 : ∑ s : Fin m, lam s * (v s j : ℚ) ≤ lam t * (v t j : ℚ) := by
          have hneg : -(lam t * (v t j : ℚ)) ≤ ∑ s : Fin m, -(lam s * (v s j : ℚ)) :=
            Finset.single_le_sum (fun s _ => neg_nonneg.2 (hterm_np s)) (Finset.mem_univ t)
          rw [Finset.sum_neg_distrib] at hneg; linarith
        have h2 : lam t * (v t j : ℚ) ≤ (v t j : ℚ) := by
          have : 0 ≤ -(v t j : ℚ) := neg_nonneg.2 ((hv_conf t j).2 hnp)
          nlinarith
        linarith
    -- Define `z' j := z j - v t j`; it stays in `ℕ`!
    have hz'_nn : ∀ j : Fin k, 0 ≤ (z j : ℤ) - v t j := by
      intro j
      have hq : (0 : ℚ) ≤ ((z j : ℤ) - v t j : ℤ) := by
        push_cast
        rcases le_total 0 (δ j) with hnn | hnp
        · have hle := (hdom j).1 hnn
          dsimp [δ] at hle; linarith [hx₀_nn j]
        · have hle := (hdom j).2 hnp
          linarith [Nat.cast_nonneg (α := ℚ) (z j)]
      exact_mod_cast hq
    let z' : Fin k → ℕ := fun j => Int.toNat ((z j : ℤ) - v t j)
    have hz'_cast : ∀ j, (z' j : ℤ) = (z j : ℤ) - v t j := fun j =>
      Int.toNat_of_nonneg (hz'_nn j)
    have hz'_eq : A *ᵥ (fun j => (z' j : ℤ)) = b := by
      have : (fun j => (z' j : ℤ)) = (fun j => (z j : ℤ)) - v t := funext hz'_cast
      rw [this, Matrix.mulVec_sub, hz_eq, hv_ker t, sub_zero]
    -- And `Ψ z' < Ψ z`, contradicting minimality!
    have hΨ_lt : Ψ z' < Ψ z := by
      have hcast_abs : ∀ w : ℤ, (Int.natAbs w : ℚ) = |(w : ℚ)| := fun w => by
        rw [← Int.cast_natCast (R := ℚ), Int.natCast_natAbs, Int.cast_abs]
      have hle_j : ∀ j, Int.natAbs ((D : ℤ) * (z' j : ℤ) - q j) ≤
          Int.natAbs ((D : ℤ) * (z j : ℤ) - q j) := by
        intro j
        suffices hq_abs : |((D : ℤ) * (z' j : ℤ) - q j : ℚ)| ≤
            |((D : ℤ) * (z j : ℤ) - q j : ℚ)| by
          have h1 : (Int.natAbs ((D : ℤ) * (z' j : ℤ) - q j) : ℚ) ≤
              (Int.natAbs ((D : ℤ) * (z j : ℤ) - q j) : ℚ) := by
            rw [hcast_abs, hcast_abs]; exact_mod_cast hq_abs
          exact_mod_cast h1
        have h1 : ((D : ℤ) * (z j : ℤ) - q j : ℚ) = (D : ℚ) * δ j := by
          push_cast; rw [← hq j]; dsimp [δ]; ring
        have h2 : ((D : ℤ) * (z' j : ℤ) - q j : ℚ) = (D : ℚ) * (δ j - (v t j : ℚ)) := by
          rw [hz'_cast j]; push_cast; rw [← hq j]; dsimp [δ]; ring
        rw [h1, h2, abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rcases le_total 0 (δ j) with hnn | hnp
        · obtain ⟨h0, hle⟩ := (hdom j).1 hnn
          rw [abs_of_nonneg (by linarith), abs_of_nonneg hnn]; linarith
        · obtain ⟨h0, hle⟩ := (hdom j).2 hnp
          rw [abs_of_nonpos (by linarith), abs_of_nonpos hnp]; linarith
      obtain ⟨j₀, hj₀⟩ : ∃ j₀, v t j₀ ≠ 0 := Function.ne_iff.1 (hv_ne t)
      have hlt_j0 : Int.natAbs ((D : ℤ) * (z' j₀ : ℤ) - q j₀) <
          Int.natAbs ((D : ℤ) * (z j₀ : ℤ) - q j₀) := by
        suffices hq_abs : |((D : ℤ) * (z' j₀ : ℤ) - q j₀ : ℚ)| <
            |((D : ℤ) * (z j₀ : ℤ) - q j₀ : ℚ)| by
          have h1 : (Int.natAbs ((D : ℤ) * (z' j₀ : ℤ) - q j₀) : ℚ) <
              (Int.natAbs ((D : ℤ) * (z j₀ : ℤ) - q j₀) : ℚ) := by
            rw [hcast_abs, hcast_abs]; exact_mod_cast hq_abs
          exact_mod_cast h1
        have h1 : ((D : ℤ) * (z j₀ : ℤ) - q j₀ : ℚ) = (D : ℚ) * δ j₀ := by
          push_cast; rw [← hq j₀]; dsimp [δ]; ring
        have h2 : ((D : ℤ) * (z' j₀ : ℤ) - q j₀ : ℚ) = (D : ℚ) * (δ j₀ - (v t j₀ : ℚ)) := by
          rw [hz'_cast j₀]; push_cast; rw [← hq j₀]; dsimp [δ]; ring
        rw [h1, h2, abs_mul, abs_mul, abs_of_pos hD_q_pos]
        refine mul_lt_mul_of_pos_left ?_ hD_q_pos
        have hv_ne_q : (v t j₀ : ℚ) ≠ 0 := by exact_mod_cast hj₀
        rcases le_total 0 (δ j₀) with hnn | hnp
        · obtain ⟨h0, hle⟩ := (hdom j₀).1 hnn
          have hv_pos : 0 < (v t j₀ : ℚ) := lt_of_le_of_ne h0 (Ne.symm hv_ne_q)
          rw [abs_of_nonneg (by linarith), abs_of_nonneg hnn]; linarith
        · obtain ⟨h0, hle⟩ := (hdom j₀).2 hnp
          have hv_neg : (v t j₀ : ℚ) < 0 := lt_of_le_of_ne h0 hv_ne_q
          rw [abs_of_nonpos (by linarith), abs_of_nonpos hnp]; linarith
      exact Finset.sum_lt_sum (fun j _ => hle_j j) ⟨j₀, Finset.mem_univ j₀, hlt_j0⟩
    exact Nat.find_min hP_ex (hz_min ▸ hΨ_lt) ⟨z', hz'_eq, rfl⟩
  -- Conclude `|δ j| ≤ m * r! ≤ k * r!`.
  refine ⟨z, hz_eq, fun j => ?_⟩
  have hsum_j : (z j : ℚ) - x₀ j = ∑ t : Fin m, lam t * (v t j : ℚ) := by
    have := congrFun hδ_eq j; simpa [δ, Finset.sum_apply] using this
  rw [hsum_j]
  calc |∑ t : Fin m, lam t * (v t j : ℚ)|
      ≤ ∑ t : Fin m, |lam t * (v t j : ℚ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : Fin m, (r.factorial : ℚ) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [abs_mul, abs_of_pos (hlam_pos t)]
        have hvq : |(v t j : ℚ)| ≤ (r.factorial : ℚ) := by exact_mod_cast hv_bd t j
        calc lam t * |(v t j : ℚ)|
            ≤ 1 * (r.factorial : ℚ) :=
              mul_le_mul (hlam_lt_one t).le hvq (abs_nonneg _) zero_le_one
          _ = (r.factorial : ℚ) := one_mul _
    _ = (m : ℚ) * (r.factorial : ℚ) := by simp
    _ ≤ (k : ℚ) * (r.factorial : ℚ) := by
        have hmq : (m : ℚ) ≤ (k : ℚ) := by exact_mod_cast hm
        exact mul_le_mul_of_nonneg_right hmq (Nat.cast_nonneg _)

/-- Lower-corner shift `ℓ_j = ⌊num j / D⌋ - k · r!` (clamped at `0` in `ℕ`) around a Cramer
basic feasible solution `x₀ = num / D`. -/
@[expose] def baseShift (k r D : ℕ) (num : Fin k → ℕ) : Fin k → ℕ :=
  fun j => num j / D - k * r.factorial

theorem baseShift_apply (k r D : ℕ) (num : Fin k → ℕ) (j : Fin k) :
    baseShift k r D num j = num j / D - k * r.factorial := rfl

/-- **Shifted proximity corollary**: if `A ∈ {-1, 0, 1}^{r × k}` satisfies `A *ᵥ num = D • b`
with `D ≥ 1`, and `A z = b` has a solution `z ∈ ℕ^k`, then there exists `y ∈ ℕ^k` with
`y j ≤ 2 * k * r!` for all `j` such that `z = y + baseShift k r D num` solves `A z = b`. -/
theorem exists_shifted_nat_sol {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℤ)
    (hA : ∀ i j, |A i j| ≤ 1) (b : Fin r → ℤ) {D : ℕ} (hD : 1 ≤ D)
    {num : Fin k → ℕ} (hnum : A *ᵥ (fun j => (num j : ℤ)) = (D : ℤ) • b)
    (hnat : ∃ z : Fin k → ℕ, A *ᵥ (fun j => (z j : ℤ)) = b) :
    ∃ y : Fin k → ℕ,
      A *ᵥ (fun j => ((y j + baseShift k r D num j : ℕ) : ℤ)) = b ∧
      ∀ j, y j ≤ 2 * k * r.factorial := by
  let x₀ : Fin k → ℚ := fun j => (num j : ℚ) / (D : ℚ)
  have hDq : (0 : ℚ) < (D : ℚ) := by exact_mod_cast (show 0 < D by omega)
  have hx₀_nn : ∀ j, 0 ≤ x₀ j := fun j => div_nonneg (Nat.cast_nonneg _) hDq.le
  have hx₀_eq : A.map (Int.cast : ℤ → ℚ) *ᵥ x₀ = fun i => (b i : ℚ) := by
    ext i
    have h1 := congrFun hnum i
    have h2 : ((A *ᵥ fun j => (num j : ℤ)) i : ℚ) = (D : ℚ) * (b i : ℚ) := by
      have : ((A *ᵥ fun j => (num j : ℤ)) i : ℚ) = (((D : ℤ) • b) i : ℚ) := by
        exact_mod_cast h1
      simpa using this
    have h3 : (A.map (Int.cast : ℤ → ℚ) *ᵥ x₀) i =
        ((A *ᵥ fun j => (num j : ℤ)) i : ℚ) / (D : ℚ) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, x₀, Int.cast_sum, Int.cast_mul,
        Int.cast_natCast, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    rw [h3, h2, mul_div_cancel_left₀ _ hDq.ne']
  obtain ⟨z, hz_eq, hz_close⟩ := exists_close_nat_sol A hA b hx₀_nn hx₀_eq hnat
  have hdiv_le : ∀ j, ((num j / D : ℕ) : ℚ) ≤ x₀ j := fun j => by
    dsimp [x₀]
    rw [le_div_iff₀ hDq]
    exact_mod_cast Nat.div_mul_le_self (num j) D
  have hx₀_lt : ∀ j, x₀ j < ((num j / D + 1 : ℕ) : ℚ) := fun j => by
    dsimp [x₀]
    rw [div_lt_iff₀ hDq]
    have hlt : num j < (num j / D + 1) * D := by
      have hrem : num j % D < D := Nat.mod_lt _ (by omega)
      have hdm := Nat.div_add_mod (num j) D
      nlinarith
    exact_mod_cast hlt
  have hge_shift : ∀ j, baseShift k r D num j ≤ z j := by
    intro j
    have habs := abs_le.1 (hz_close j)
    have h1 : ((num j / D : ℕ) : ℚ) - (k : ℚ) * (r.factorial : ℚ) ≤ (z j : ℚ) := by
      linarith [hdiv_le j]
    by_cases hle : k * r.factorial ≤ num j / D
    · have h2 : ((num j / D - k * r.factorial : ℕ) : ℚ) ≤ (z j : ℚ) := by
        rw [Nat.cast_sub hle, Nat.cast_mul]; exact h1
      exact_mod_cast h2
    · have h0 : baseShift k r D num j = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [h0]; exact Nat.zero_le _
  refine ⟨fun j => z j - baseShift k r D num j, ?_, fun j => ?_⟩
  · have heq : (fun j => (((z j - baseShift k r D num j) + baseShift k r D num j : ℕ) : ℤ)) =
        fun j => (z j : ℤ) := funext fun j => by rw [Nat.sub_add_cancel (hge_shift j)]
    rw [heq]; exact hz_eq
  · have habs := abs_le.1 (hz_close j)
    have hxj := hx₀_lt j
    push_cast at hxj
    have hz_lt : (z j : ℚ) < ((num j / D + 1 + k * r.factorial : ℕ) : ℚ) := by
      push_cast; linarith
    have hz_lt_nat : z j < num j / D + 1 + k * r.factorial := by exact_mod_cast hz_lt
    have h2 : 2 * k * r.factorial = 2 * (k * r.factorial) := by ring
    dsimp [baseShift]
    omega


end Papers.arxiv_1706_07851
