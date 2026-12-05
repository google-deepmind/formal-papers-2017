module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Makowsky, R. X. Zhang, "On P-unique
   hypergraphs", arXiv:1712.07357, https://arxiv.org/abs/1712.07357. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1712_07357.Polynomials
public import Papers.arxiv_1712_07357.StirlingFacts

/-!
# Asymptotic Weak Distinguishing Theorems for Chromatic, Independence, and Matching Polynomials

This module formalizes the polynomial-count upper bounds, ratio limits, sharp rank-threshold
counterexamples, and headline weak-distinguishing theorems from Sections 1.2, 3, and 4 of
J. A. Makowsky and R. X. Zhang, *On $P$-unique hypergraphs* (`arXiv:1712.07357v1`), under standard
Lean axioms.

## Main declarations

- **Chromatic polynomial asymptotics and weak distinguishing**:
  - `Papers.arxiv_1712_07357.polyCount_chromatic_le_prod_stirlingSecond_add_one`:
    $\mathcal{B}_\chi(n) \le \prod_{i=1}^n (S(n, i) + 1)$ for $n \ge 1$.
  - `Papers.arxiv_1712_07357.prod_stirlingSecond_three_lt_uniformPolyCount_two_chromatic`,
    `Papers.arxiv_1712_07357.prod_stirlingSecond_three_lt_polyCount_chromatic`:
    order-$3$ counterexamples to the unshifted product $\prod_{i=1}^n S(n, i)$.
  - `Papers.arxiv_1712_07357.tendsto_polyCount_chromatic_div`,
    `Papers.arxiv_1712_07357.tendsto_uniformPolyCount_chromatic_div`,
    `Papers.arxiv_1712_07357.isWeaklyDistinguishing_chromatic`,
    `Papers.arxiv_1712_07357.isUniformWeaklyDistinguishing_chromatic`:
    $\mathcal{B}_\chi(n) / \mathcal{H}(n) \to 0$, $\mathcal{B}_\chi^r(n) / \mathcal{H}^r(n) \to 0$
    for $r \ge 3$, and weak distinguishing of $\chi(H; X)$ on general and $r$-uniform ($r \ge 3$)
    hypergraphs.
- **Independence polynomial asymptotics and weak distinguishing**:
  - `Papers.arxiv_1712_07357.polyCount_independence_le`,
    `Papers.arxiv_1712_07357.tendsto_polyCount_independence_div`,
    `Papers.arxiv_1712_07357.tendsto_uniformPolyCount_independence_div`,
    `Papers.arxiv_1712_07357.isWeaklyDistinguishing_independence`,
    `Papers.arxiv_1712_07357.isUniformWeaklyDistinguishing_independence`:
    $\mathcal{B}_{\mathrm{Ind}}(n) \le \prod_{i=0}^n (\binom{n}{i} + 1)$, ratio limits to $0$ on
    general hypergraphs and on $r$-uniform hypergraphs for all $r \ge 2$ (including an elementary
    formalization of the $r = 2$ Makowsky–Rakita threshold split at $k_0 = \lfloor n / 4 \rfloor$),
    and weak distinguishing of $\mathrm{Ind}(H; X)$.
  - `Papers.arxiv_1712_07357.unlabeledUniformCount_zero`,
    `Papers.arxiv_1712_07357.unlabeledUniformCount_one`,
    `Papers.arxiv_1712_07357.uniformPolyCount_zero_independence_eq`,
    `Papers.arxiv_1712_07357.not_tendsto_uniformPolyCount_zero_independence_div`,
    `Papers.arxiv_1712_07357.uniformPolyCount_one_independence_eq`,
    `Papers.arxiv_1712_07357.not_tendsto_uniformPolyCount_one_independence_div`:
    exact rank-$0$ and rank-$1$ evaluations showing $\mathcal{B}_{\mathrm{Ind}}^r(n) =
    \mathcal{H}^r(n)$ for $r \in \{0, 1\}$.
- **Matching polynomial asymptotics, universal matching bound, and weak distinguishing**:
  - `Papers.arxiv_1712_07357.matchingCount_complete_three_fin_six_gt_choose`:
    order-$6$, $3$-uniform counterexample to $\mu_i(H) \le \binom{\lfloor n / k_H \rfloor}{i}$.
  - `Papers.arxiv_1712_07357.matchingCount_le_two_mul_succ_pow`,
    `Papers.arxiv_1712_07357.polyCount_matching_le`:
    universal fiber-encoding bound $\mu_i(H) \le 2 (i + 1)^n$ and deduced polynomial-count bound
    $\mathcal{B}_{\mathrm{M}}(n) \le (2 (n + 2)^n + 1)^{n + 1}$.
  - `Papers.arxiv_1712_07357.uniformPolyCount_zero_matching_eq`,
    `Papers.arxiv_1712_07357.not_tendsto_uniformPolyCount_zero_matching_div`,
    `Papers.arxiv_1712_07357.uniformPolyCount_one_matching_eq`,
    `Papers.arxiv_1712_07357.not_tendsto_uniformPolyCount_one_matching_div`,
    `Papers.arxiv_1712_07357.tendsto_polyCount_matching_div`,
    `Papers.arxiv_1712_07357.tendsto_uniformPolyCount_matching_div`,
    `Papers.arxiv_1712_07357.isWeaklyDistinguishing_matching`,
    `Papers.arxiv_1712_07357.isUniformWeaklyDistinguishing_matching`:
    rank-$0$ and rank-$1$ counterexamples, ratio limits to $0$, and weak distinguishing of
    $\mathrm{M}(H; X)$ on general and $r$-uniform ($r \ge 3$) hypergraphs.
- **Intended-domain non-vacuity witness**:
  - `Papers.arxiv_1712_07357.isUniformPUnique_three_chromatic_empty_fin_four`,
    `Papers.arxiv_1712_07357.uniformThreeWeaklyDistinguishing_and_orderFour_witness`:
    joint $3$-uniform weak-distinguishing witness across all three polynomials together with strict
    positivity $\mathcal{U}_\chi^3(4) > 0$.

## Source correspondence

- `Zhang-paper.tex` (`arXiv:1712.07357v1`):
  - Section 1.2 (`Three hypergraph polynomials`, lines 229–311):
    - Theorem 3 (lines 229–243): `isWeaklyDistinguishing_chromatic`,
      `isUniformWeaklyDistinguishing_chromatic`.
    - Theorem 4 (lines 258–274): `isWeaklyDistinguishing_independence`,
      `isUniformWeaklyDistinguishing_independence`.
    - Theorem 5 (lines 295–309): `isWeaklyDistinguishing_matching`,
      `isUniformWeaklyDistinguishing_matching`.
  - Section 3 (`Proof of Theorem 3`, lines 403–533):
    - Lemma 9 (line 418): `polyCount_chromatic_le_prod_stirlingSecond_add_one`,
      `prod_stirlingSecond_three_lt_uniformPolyCount_two_chromatic`,
      `prod_stirlingSecond_three_lt_polyCount_chromatic`.
    - Theorem 10 (line 426) and lines 525–532: `tendsto_polyCount_chromatic_div`,
      `tendsto_uniformPolyCount_chromatic_div`.
  - Section 4 (`Proof of Theorems 4 and 5`, lines 560–766):
    - Theorem 11 (lines 567–649): `polyCount_independence_le`,
      `tendsto_polyCount_independence_div`, `tendsto_uniformPolyCount_independence_div`,
      `not_tendsto_uniformPolyCount_zero_independence_div`,
      `not_tendsto_uniformPolyCount_one_independence_div`.
    - Theorem 12 (lines 695–765): `matchingCount_complete_three_fin_six_gt_choose`,
      `matchingCount_le_two_mul_succ_pow`, `polyCount_matching_le`,
      `tendsto_polyCount_matching_div`, `tendsto_uniformPolyCount_matching_div`,
      `not_tendsto_uniformPolyCount_zero_matching_div`,
      `not_tendsto_uniformPolyCount_one_matching_div`.

## Formalization notes

- **Section 3, Lemma 9, line 418 (`arXiv:1712.07357v1`)**: From $0 \le b_i(H) \le S(n, i)$ there are
  $S(n, i) + 1$ integer choices (including $0$) for each falling-factorial coefficient $b_i(H)$,
  rather than $S(n, i)$. At $n = 3$, $\prod_{i=1}^3 S(3, i) = 1 \cdot 3 \cdot 1 = 3$, whereas
  $2$-uniform graphs on $3$ vertices already realize $4$ distinct chromatic polynomials
  (`prod_stirlingSecond_three_lt_uniformPolyCount_two_chromatic`). Replacing $S(n, i)$ by
  $S(n, i) + 1$ gives `polyCount_chromatic_le_prod_stirlingSecond_add_one` without changing the
  subsequent asymptotic limit.
- **Section 4, Theorem 11(ii), lines 577–581 and 589–592 (`arXiv:1712.07357v1`)**:
  Line 592 similarly omits $+ 1$ in $\prod_{i=0}^n (\binom{n}{i} + 1)$
  (`polyCount_independence_le`), and Theorem 11(ii) omits the hypothesis $r \ge 2$
  stated in Theorem 4(ii): for $r = 0$ and $r = 1$,
  $\mathcal{B}_{\mathrm{Ind}}^r(n) = \mathcal{H}^r(n)$ for all $n$, so the ratio equals $1$ and
  does not converge to $0$ (`not_tendsto_uniformPolyCount_zero_independence_div`,
  `not_tendsto_uniformPolyCount_one_independence_div`). In addition, the Section 4 reduction of
  $\mathcal{B}_{\mathrm{Ind}}^r(n)$ to $\mathcal{B}_{\mathrm{Ind}}(n)$ establishes $r \ge 3$, while
  $r = 2$ (cited to Makowsky–Rakita 2017 in Section 1.2) is proved directly here via a threshold
  split at $k_0 = \lfloor n / 4 \rfloor$ (`tendsto_uniformPolyCount_independence_div`).
- **Section 4, Theorem 12 and proof, lines 695–716 (`arXiv:1712.07357v1`)**: Part (ii) omits
  the hypothesis $r \ge 3$ stated in Theorem 5(ii) ($r = 0$ and $r = 1$ have
  ratio identically $1$; see `not_tendsto_uniformPolyCount_zero_matching_div` and
  `not_tendsto_uniformPolyCount_one_matching_div`), and line 710 bounds the $i$-matching count by
  $\binom{\lfloor n / k_H \rfloor}{i}$, which is smaller than $\mu_1(K_6^{(3)}) = \binom{6}{3} = 20
  > 2 = \binom{6/3}{1}$ (`matchingCount_complete_three_fin_six_gt_choose`). Replacing this step by
  the universal bound $\mu_i(H) \le 2 (i + 1)^n$ (`matchingCount_le_two_mul_succ_pow`) establishes
  `polyCount_matching_le`, `tendsto_polyCount_matching_div`, and
  `tendsto_uniformPolyCount_matching_div` for all $r \ge 3$.
-/

public section

open scoped Finset Hypergraph Polynomial
open Filter Polynomial

namespace Papers.arxiv_1712_07357

/-! ### 1. Shared Combinatorial and Exponential-Decay Helpers -/

section AsymptoticHelpers

private lemma factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (m + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ m) m))

private lemma choose_le_two_pow_fin (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  have h1 : n.choose k = #((Finset.univ : Finset (Fin n)).powersetCard k) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have h2 : 2 ^ n = #((Finset.univ : Finset (Fin n)).powerset) := by
    rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
  rw [h1, h2]
  exact Finset.card_le_card fun s hs ↦
    Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hs).1

private lemma choose_three_shift_le_choose {r n : ℕ} (hr : 3 ≤ r) (hn : r ≤ n) :
    (n - (r - 3)).choose 3 ≤ n.choose r := by
  have hcard_univ : #(Finset.univ : Finset (Fin n)) = n := by
    rw [Finset.card_univ, Fintype.card_fin]
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ :=
    Finset.exists_subset_card_eq (by rw [hcard_univ]; omega : r - 3 ≤ #Finset.univ)
  let U : Finset (Fin n) := Finset.univ \ S₀
  have hU_card : #U = n - (r - 3) := by
    rw [Finset.card_sdiff_of_subset hS₀_sub, hcard_univ, hS₀_card]
  have h1 : (n - (r - 3)).choose 3 = #(U.powersetCard 3) := by
    rw [Finset.card_powersetCard, hU_card]
  have h2 : n.choose r = #((Finset.univ : Finset (Fin n)).powersetCard r) := by
    rw [Finset.card_powersetCard, hcard_univ]
  rw [h1, h2]
  have hdisj_of : ∀ {T : Finset (Fin n)}, T ∈ U.powersetCard 3 → Disjoint T S₀ := fun hT ↦
    Finset.disjoint_left.mpr fun _ hxT hxS ↦
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hT).1 hxT)).2 hxS
  refine Finset.card_le_card_of_injOn (fun T ↦ T ∪ S₀) (fun T hT ↦ ?_) (fun T₁ hT₁ T₂ hT₂ heq ↦ ?_)
  · refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_union_of_disjoint (hdisj_of hT), (Finset.mem_powersetCard.mp hT).2, hS₀_card]
    omega
  · dsimp only at heq
    rw [← Finset.union_sdiff_cancel_right (hdisj_of hT₁),
      ← Finset.union_sdiff_cancel_right (hdisj_of hT₂), heq]

private lemma polyCount_le_card_of_exists_preimage {P : HypergraphPolynomial.{0}} {n : ℕ}
    {T : Type*} [Fintype T] (f : T → ℤ[X])
    (hf : ∀ H : LabeledHypergraph n, ∃ t : T, f t = P.evalPoly H.1) :
    polyCount P n ≤ Fintype.card T := by
  classical
  let _ : Finite (LabeledHypergraph n) := finiteLabeledHypergraph n
  let _ : Fintype (LabeledHypergraph n) := Fintype.ofFinite _
  rw [polyCount_def, Nat.card_eq_fintype_card, ← Set.toFinset_card]
  have hsub : (Set.range fun H : LabeledHypergraph n ↦ P.evalPoly H.1).toFinset ⊆
      Finset.univ.image f := by
    intro p hp
    obtain ⟨H, rfl⟩ := Set.mem_toFinset.mp hp
    obtain ⟨t, ht⟩ := hf H
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq Finset.card_univ)

private lemma rpow_nat_eq_exp_mul_log {x : ℝ} (hx : 0 < x) (m : ℕ) :
    x ^ m = Real.exp ((m : ℝ) * Real.log x) := by
  rw [Real.exp_nat_mul, Real.exp_log hx]

private lemma tendsto_log_shift_div :
    Tendsto (fun n : ℕ ↦ Real.log (n + 3 : ℝ) / (n + 3 : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x ^ 1 / (1 * x + 0)) atTop (nhds 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := h1.congr fun _ ↦ by simp
  exact h2.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_exp_pow_log_sub_pow (k : ℕ) {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        Real.exp (C * (n + 3 : ℝ) ^ k * Real.log (n + 3 : ℝ) - c * (n + 3 : ℝ) ^ (k + 1)))
      atTop (nhds 0) := by
  have hcoef : Tendsto (fun n : ℕ ↦ C * (Real.log (n + 3 : ℝ) / (n + 3 : ℝ)) - c)
      atTop (nhds (-c)) := by
    simpa using (tendsto_log_shift_div.const_mul C).sub_const c
  have hev : ∀ᶠ n : ℕ in atTop, C * (Real.log (n + 3 : ℝ) / (n + 3 : ℝ)) - c < -(c / 2) :=
    hcoef.eventually (gt_mem_nhds (by linarith))
  have hlin : Tendsto (fun n : ℕ ↦ -(c / 2) * (n + 3 : ℝ)) atTop atBot :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg
      (by linarith)
  refine Real.tendsto_exp_atBot.comp (tendsto_atBot_mono' atTop ?_ hlin)
  filter_upwards [hev] with n hn
  have hbase_ge : (1 : ℝ) ≤ (n + 3 : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 3)
  have hbase_pos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
  have hpow_ge : (n + 3 : ℝ) ≤ (n + 3 : ℝ) ^ (k + 1) := by
    simpa using pow_le_pow_right₀ hbase_ge (Nat.succ_pos k)
  have hfac : C * (n + 3 : ℝ) ^ k * Real.log (n + 3 : ℝ) - c * (n + 3 : ℝ) ^ (k + 1) =
      (n + 3 : ℝ) ^ (k + 1) * (C * (Real.log (n + 3 : ℝ) / (n + 3 : ℝ)) - c) := by
    rw [pow_succ]
    field_simp [hbase_pos.ne']
  rw [hfac]
  calc
    (n + 3 : ℝ) ^ (k + 1) * (C * (Real.log (n + 3 : ℝ) / (n + 3 : ℝ)) - c)
        ≤ (n + 3 : ℝ) ^ (k + 1) * (-(c / 2)) :=
          mul_le_mul_of_nonneg_left hn.le (by positivity)
    _ ≤ (n + 3 : ℝ) * (-(c / 2)) := mul_le_mul_of_nonpos_right hpow_ge (by linarith)
    _ = -(c / 2) * (n + 3 : ℝ) := by ring

private lemma ratio_le_of_two_pow_le_mul_factorial {a b e n : ℕ}
    (hpow : 2 ^ e ≤ b * n.factorial) :
    (a : ℝ) / (b : ℝ) ≤ ((a : ℝ) * (n.factorial : ℝ)) / (2 : ℝ) ^ e := by
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [← mul_div_mul_right (a : ℝ) (b : ℝ) hfac_ne]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hpow)

private lemma tendsto_div_of_quad_exp_and_choose_three_shift {B D : ℕ → ℕ} (d : ℕ)
    (hB : ∀ᶠ n in atTop, B n ≤ (n + 3) ^ ((n + 2) ^ 2))
    (hD : ∀ᶠ n in atTop, 2 ^ ((n - d).choose 3) ≤ D n * n.factorial) :
    Tendsto (fun n : ℕ ↦ (B n : ℝ) / (D n : ℝ)) atTop (nhds 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdom := tendsto_exp_pow_log_sub_pow 2 (c := Real.log 2 / 162) (by positivity) 1
  refine squeeze_zero'
    (Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ hdom
  filter_upwards [hB, hD, eventually_ge_atTop (3 * d + 9)] with n hBn hDn hn
  have hrat := ratio_le_of_two_pow_le_mul_factorial (a := B n) hDn
  have hnum_nat : B n * n.factorial ≤ (n + 3) ^ ((n + 3) ^ 2) := by
    have hf : n.factorial ≤ (n + 3) ^ (n + 2) :=
      (factorial_le_pow_self n).trans
        ((Nat.pow_le_pow_left (by omega : n ≤ n + 3) n).trans
          (Nat.pow_le_pow_right (by omega) (by omega : n ≤ n + 2)))
    calc
      B n * n.factorial ≤ (n + 3) ^ ((n + 2) ^ 2) * (n + 3) ^ (n + 2) := Nat.mul_le_mul hBn hf
      _ = (n + 3) ^ ((n + 2) ^ 2 + (n + 2)) := (pow_add _ _ _).symm
      _ ≤ (n + 3) ^ ((n + 3) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  set m := n - d
  have hcube_nat : (n + 3) ^ 3 ≤ 162 * m.choose 3 := by
    have hm3 : n + 3 ≤ 3 * (m - 2) := by omega
    have hdesc : m.descFactorial 3 = 6 * m.choose 3 := by
      simpa [Nat.factorial] using Nat.descFactorial_eq_factorial_mul_choose m 3
    have hprod : m * (m - 1) * (m - 2) = m.descFactorial 3 := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_assoc, mul_comm]
    have hle_m : (m - 2) ^ 3 ≤ m * (m - 1) * (m - 2) := by
      calc
        (m - 2) ^ 3 = (m - 2) * (m - 2) * (m - 2) := by ring
        _ ≤ m * (m - 1) * (m - 2) :=
          Nat.mul_le_mul_right (m - 2) (Nat.mul_le_mul (by omega) (by omega))
    calc
      (n + 3) ^ 3 ≤ (3 * (m - 2)) ^ 3 := Nat.pow_le_pow_left hm3 3
      _ = 27 * (m - 2) ^ 3 := by ring
      _ ≤ 27 * (m * (m - 1) * (m - 2)) := Nat.mul_le_mul_left 27 hle_m
      _ = 162 * m.choose 3 := by rw [hprod, hdesc]; ring
  have hbase_pos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (m.choose 3) := by positivity
  have hnum_real : ((B n : ℝ) * (n.factorial : ℝ)) ≤
      Real.exp (1 * (n + 3 : ℝ) ^ 2 * Real.log (n + 3 : ℝ)) := by
    have hcast : ((B n : ℝ) * (n.factorial : ℝ)) ≤ (n + 3 : ℝ) ^ ((n + 3) ^ 2) := by
      exact_mod_cast hnum_nat
    have hexp : (n + 3 : ℝ) ^ ((n + 3) ^ 2) =
        Real.exp (1 * (n + 3 : ℝ) ^ 2 * Real.log (n + 3 : ℝ)) := by
      rw [rpow_nat_eq_exp_mul_log hbase_pos]
      congr 1; push_cast; ring
    rwa [← hexp]
  have h2pow_eq : (2 : ℝ) ^ (m.choose 3) = Real.exp ((m.choose 3 : ℝ) * Real.log 2) :=
    rpow_nat_eq_exp_mul_log two_pos _
  have hcube_real : (Real.log 2 / 162) * (n + 3 : ℝ) ^ 3 ≤ (m.choose 3 : ℝ) * Real.log 2 := by
    have hc : ((n + 3 : ℝ) ^ 3) ≤ 162 * (m.choose 3 : ℝ) := by exact_mod_cast hcube_nat
    have hmul := mul_le_mul_of_nonneg_right hc (div_nonneg hlog2.le (by norm_num : (0 : ℝ) ≤ 162))
    linarith
  calc
    (B n : ℝ) / (D n : ℝ) ≤ ((B n : ℝ) * (n.factorial : ℝ)) / (2 : ℝ) ^ (m.choose 3) := hrat
    _ ≤ Real.exp (1 * (n + 3 : ℝ) ^ 2 * Real.log (n + 3 : ℝ)) /
          Real.exp ((m.choose 3 : ℝ) * Real.log 2) := by
        rw [← h2pow_eq]
        exact div_le_div_of_nonneg_right hnum_real h2pow_pos.le
    _ = Real.exp (1 * (n + 3 : ℝ) ^ 2 * Real.log (n + 3 : ℝ) -
          (m.choose 3 : ℝ) * Real.log 2) := (Real.exp_sub _ _).symm
    _ ≤ Real.exp (1 * (n + 3 : ℝ) ^ 2 * Real.log (n + 3 : ℝ) -
          (Real.log 2 / 162) * (n + 3 : ℝ) ^ 3) := Real.exp_le_exp.mpr (by linarith)

private lemma tendsto_div_unlabeledCount_of_quad_exp {B : ℕ → ℕ}
    (hB : ∀ᶠ n in atTop, B n ≤ (n + 3) ^ ((n + 2) ^ 2)) :
    Tendsto (fun n : ℕ ↦ (B n : ℝ) / (unlabeledCount n : ℝ)) atTop (nhds 0) := by
  refine tendsto_div_of_quad_exp_and_choose_three_shift 0 hB
    (Eventually.of_forall fun n ↦ ?_)
  rw [Nat.sub_zero]
  exact (Nat.pow_le_pow_right (by decide) (choose_le_two_pow_fin n 3)).trans
    ((labeledCount_eq n).symm ▸ labeledCount_le_unlabeledCount_mul_factorial n)

private lemma tendsto_div_unlabeledUniformCount_of_quad_exp {r : ℕ} (hr : 3 ≤ r) {B : ℕ → ℕ}
    (hB : ∀ᶠ n in atTop, B n ≤ (n + 3) ^ ((n + 2) ^ 2)) :
    Tendsto (fun n : ℕ ↦ (B n : ℝ) / (unlabeledUniformCount r n : ℝ)) atTop (nhds 0) := by
  refine tendsto_div_of_quad_exp_and_choose_three_shift (r - 3) hB ?_
  filter_upwards [eventually_ge_atTop r] with n hn
  exact (Nat.pow_le_pow_right (by decide) (choose_three_shift_le_choose hr hn)).trans
    ((labeledUniformCount_eq r n).symm ▸
      labeledUniformCount_le_unlabeledUniformCount_mul_factorial r n)

private lemma not_tendsto_div_zero_of_forall_eq {f g : ℕ → ℕ} (hpos : ∀ n, 0 < g n)
    (heq : ∀ n, f n = g n) :
    ¬ Tendsto (fun n : ℕ ↦ (f n : ℝ) / (g n : ℝ)) atTop (nhds 0) := by
  intro h
  have h1 : (fun n : ℕ ↦ (f n : ℝ) / (g n : ℝ)) = fun _ ↦ (1 : ℝ) := by
    ext n
    rw [heq n]
    exact div_self (Nat.cast_ne_zero.mpr (hpos n).ne')
  rw [h1] at h
  have hlim : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at hlim

end AsymptoticHelpers

/-! ### 2. Chromatic Polynomial Bounds, Counterexample, and Weak Distinguishing -/

section ChromaticAsymptotics

/-- For every $n \ge 1$, the number $\mathcal{B}_\chi(n)$ of distinct chromatic polynomials of
hypergraphs of order $n$ is at most $\prod_{i=1}^n (S(n, i) + 1)$. -/
theorem polyCount_chromatic_le_prod_stirlingSecond_add_one {n : ℕ} (hn : 1 ≤ n) :
    polyCount chromaticPoly n ≤ ∏ i ∈ Finset.Icc 1 n, (Nat.stirlingSecond n i + 1) := by
  classical
  let T := ∀ i : Finset.Icc 1 n, Fin (Nat.stirlingSecond n i.1 + 1)
  let fromTuple : T → ℤ[X] := fun t ↦
    ∑ i ∈ (Finset.Icc 1 n).attach, ((t i).1 : ℤ) • descPochhammer ℤ i.1
  refine (polyCount_le_card_of_exists_preimage fromTuple fun H ↦ ?_).trans_eq ?_
  · have hVfin : V(H.1).Finite := Set.toFinite _
    have hncard : V(H.1).ncard = n := by rw [H.2, Set.ncard_univ, Nat.card_fin]
    have hne : V(H.1).Nonempty := by rw [H.2]; exact ⟨⟨0, hn⟩, Set.mem_univ _⟩
    refine ⟨fun i ↦ ⟨indepPartitionCount H.1 i.1,
      Nat.lt_succ_of_le
        ((indepPartitionCount_le_stirlingSecond hVfin i.1).trans_eq (by rw [hncard]))⟩, ?_⟩
    dsimp only [fromTuple]
    rw [chromaticPoly_eq_sum_Icc hVfin hne, hncard, ← Finset.sum_attach (Finset.Icc 1 n)]
  · rw [Fintype.card_pi]
    simp_rw [Fintype.card_fin]
    exact Finset.prod_coe_sort (Finset.Icc 1 n) (fun i ↦ Nat.stirlingSecond n i + 1)

private def graphFinThree : Fin 4 → TauCeti.UniformHypergraph 2 (Fin 3)
  | 0 => ⟨∅, fun _ he ↦ absurd he (Finset.notMem_empty _)⟩
  | 1 => ⟨{{0, 1}}, fun e he ↦ by rw [Finset.mem_singleton.mp he]; decide⟩
  | 2 => ⟨{{0, 1}, {1, 2}}, fun e he ↦ by
      rcases Finset.mem_insert.mp he with rfl | h1 <;>
        [decide; (rw [Finset.mem_singleton.mp h1]; decide)]⟩
  | 3 => ⟨{{0, 1}, {1, 2}, {0, 2}}, fun e he ↦ by
      rcases Finset.mem_insert.mp he with rfl | h1
      · decide
      · rcases Finset.mem_insert.mp h1 with rfl | h2 <;>
          [decide; (rw [Finset.mem_singleton.mp h2]; decide)]⟩

private lemma chromaticCount_uniform_eq_card_filter {r n k : ℕ}
    (G : TauCeti.UniformHypergraph r (Fin n)) :
    G.toHypergraph.chromaticCount k =
      #(Finset.univ.filter fun c : Fin n → Fin k ↦
        ∀ e ∈ G.edges, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v) := by
  classical
  rw [G.toHypergraph.chromaticCount_eq_card_isProperColoring G.toHypergraph_vertexSet,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Hypergraph.isProperColoring_def,
    TauCeti.UniformHypergraph.toHypergraph_edgeSet]
  constructor
  · intro hc e he
    obtain ⟨u, hu, v, hv, hne⟩ := hc (e : Set (Fin n)) ⟨e, he, rfl⟩
    exact ⟨u, Finset.mem_coe.mp hu, v, Finset.mem_coe.mp hv, hne⟩
  · rintro hc _ ⟨e, he, rfl⟩
    obtain ⟨u, hu, v, hv, hne⟩ := hc e he
    exact ⟨u, Finset.mem_coe.mpr hu, v, Finset.mem_coe.mpr hv, hne⟩

/-- At $n = 3$, the unshifted Stirling product $\prod_{i=1}^3 S(3, i) = 3$ is strictly smaller than
the number $\mathcal{B}_\chi^2(3)$ of distinct chromatic polynomials of $2$-uniform hypergraphs on
$3$ vertices (realized by the $0$-, $1$-, $2$-, and $3$-edge graphs on `Fin 3`). -/
theorem prod_stirlingSecond_three_lt_uniformPolyCount_two_chromatic :
    (∏ i ∈ Finset.Icc 1 3, Nat.stirlingSecond 3 i) < uniformPolyCount 2 chromaticPoly 3 := by
  have hprod : (∏ i ∈ Finset.Icc 1 3, Nat.stirlingSecond 3 i) = 3 := by decide
  rw [hprod]
  let valAtTwo : Fin 4 → ℤ
    | 0 => 8 | 1 => 4 | 2 => 2 | 3 => 0
  have heval : ∀ j : Fin 4,
      (chromaticPoly.evalPoly (graphFinThree j).toHypergraph).eval (2 : ℤ) = valAtTwo j := by
    intro j
    change (chromaticPoly.evalPoly (graphFinThree j).toHypergraph).eval ((2 : ℕ) : ℤ) = _
    rw [eval_chromaticPoly_natCast (Set.toFinite _) 2, chromaticCount_uniform_eq_card_filter]
    fin_cases j <;> decide
  let toRange : Fin 4 →
      Set.range (fun H : TauCeti.UniformHypergraph 2 (Fin 3) ↦
        chromaticPoly.evalPoly H.toHypergraph) :=
    fun j ↦ ⟨chromaticPoly.evalPoly (graphFinThree j).toHypergraph, graphFinThree j, rfl⟩
  have hinj : Function.Injective toRange := by
    intro j₁ j₂ hEq
    have hv : valAtTwo j₁ = valAtTwo j₂ := by
      rw [← heval j₁, ← heval j₂]
      exact congrArg (Polynomial.eval (2 : ℤ)) (congrArg Subtype.val hEq)
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all [valAtTwo]
  let _ : Finite (TauCeti.UniformHypergraph 2 (Fin 3)) := finiteUniformHypergraph
  have : Finite (Set.range fun H : TauCeti.UniformHypergraph 2 (Fin 3) ↦
      chromaticPoly.evalPoly H.toHypergraph) := (Set.finite_range _).to_subtype
  have h4 : 4 ≤ uniformPolyCount 2 chromaticPoly 3 := by
    rw [uniformPolyCount_def]
    simpa [Nat.card_fin] using Nat.card_le_card_of_injective toRange hinj
  omega

/-- At $n = 3$, the unshifted Stirling product $\prod_{i=1}^3 S(3, i) = 3$ is strictly smaller than
$\mathcal{B}_\chi(3)$. -/
theorem prod_stirlingSecond_three_lt_polyCount_chromatic :
    (∏ i ∈ Finset.Icc 1 3, Nat.stirlingSecond 3 i) < polyCount chromaticPoly 3 :=
  prod_stirlingSecond_three_lt_uniformPolyCount_two_chromatic.trans_le
    (uniformPolyCount_le_polyCount 2 chromaticPoly 3)

private lemma polyCount_chromatic_eventually_le_quad_exp :
    ∀ᶠ n : ℕ in atTop, polyCount chromaticPoly n ≤ (n + 3) ^ ((n + 2) ^ 2) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 := (polyCount_chromatic_le_prod_stirlingSecond_add_one hn).trans
    (prod_stirlingSecond_add_one_le hn)
  have hbase : 2 * n ^ n ≤ (n + 3) ^ (n + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul (by omega : 2 ≤ n + 3) (Nat.pow_le_pow_left (by omega : n ≤ n + 3) n)
  calc
    polyCount chromaticPoly n ≤ (2 * n ^ n) ^ n := h1
    _ ≤ ((n + 3) ^ (n + 1)) ^ n := Nat.pow_le_pow_left hbase n
    _ = (n + 3) ^ ((n + 1) * n) := (pow_mul _ _ _).symm
    _ ≤ (n + 3) ^ ((n + 2) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)

/-- The ratio $\mathcal{B}_\chi(n) / \mathcal{H}(n)$ of distinct order-$n$ chromatic polynomials to
non-isomorphic hypergraphs of order $n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_polyCount_chromatic_div :
    Tendsto (fun n : ℕ ↦ (polyCount chromaticPoly n : ℝ) / (unlabeledCount n : ℝ))
      atTop (nhds 0) :=
  tendsto_div_unlabeledCount_of_quad_exp polyCount_chromatic_eventually_le_quad_exp

/-- For every rank $r \ge 3$, the ratio $\mathcal{B}_\chi^r(n) / \mathcal{H}^r(n)$ of distinct
order-$n$ $r$-uniform chromatic polynomials to non-isomorphic $r$-uniform hypergraphs of order $n$
converges to $0$ as $n \to \infty$. -/
theorem tendsto_uniformPolyCount_chromatic_div {r : ℕ} (hr : 3 ≤ r) :
    Tendsto
      (fun n : ℕ ↦ (uniformPolyCount r chromaticPoly n : ℝ) / (unlabeledUniformCount r n : ℝ))
      atTop (nhds 0) :=
  tendsto_div_unlabeledUniformCount_of_quad_exp hr <| by
    filter_upwards [polyCount_chromatic_eventually_le_quad_exp] with n hn
    exact (uniformPolyCount_le_polyCount r chromaticPoly n).trans hn

/-- The chromatic polynomial $\chi(H; X)$ is weakly distinguishing on hypergraphs:
$\lim_{n \to \infty} \mathcal{U}_\chi(n) / \mathcal{H}(n) = 0$. -/
theorem isWeaklyDistinguishing_chromatic : IsWeaklyDistinguishing chromaticPoly :=
  isWeaklyDistinguishing_of_tendsto_polyCount_div tendsto_polyCount_chromatic_div

/-- For every rank $r \ge 3$, the chromatic polynomial $\chi(H; X)$ is weakly distinguishing on
$r$-uniform hypergraphs: $\lim_{n \to \infty} \mathcal{U}_\chi^r(n) / \mathcal{H}^r(n) = 0$. -/
theorem isUniformWeaklyDistinguishing_chromatic {r : ℕ} (hr : 3 ≤ r) :
    IsUniformWeaklyDistinguishing r chromaticPoly :=
  isUniformWeaklyDistinguishing_of_tendsto_uniformPolyCount_div
    (tendsto_uniformPolyCount_chromatic_div hr)

end ChromaticAsymptotics

/-! ### 3. Rank-$0$ and Rank-$1$ Uniform Hypergraph Classifications -/

section LowRankClassifications

private lemma eq_empty_or_complete_uniform_zero {n : ℕ}
    (H : TauCeti.UniformHypergraph 0 (Fin n)) :
    H = TauCeti.UniformHypergraph.empty 0 (Fin n) ∨
      H = TauCeti.UniformHypergraph.complete 0 (Fin n) := by
  have hsub : H.edges ⊆ {∅} := by
    simpa [Finset.powersetCard_zero] using H.edges_subset_powersetCard
  rcases Finset.subset_singleton_iff.mp hsub with hemp | hfull
  · left
    exact TauCeti.UniformHypergraph.ext (hemp.trans TauCeti.UniformHypergraph.edges_empty.symm)
  · right
    refine TauCeti.UniformHypergraph.ext (hfull.trans ?_)
    ext e
    simp

/-- For every $n \in \mathbb{N}$, there are exactly $2$ non-isomorphic $0$-uniform hypergraphs on
$n$ vertices (`empty` and `{∅}`). -/
theorem unlabeledUniformCount_zero (n : ℕ) : unlabeledUniformCount 0 n = 2 := by
  classical
  let c₀ : Quotient (uniformIsoSetoid 0 n) :=
    Quotient.mk _ (TauCeti.UniformHypergraph.empty 0 (Fin n))
  let c₁ : Quotient (uniformIsoSetoid 0 n) :=
    Quotient.mk _ (TauCeti.UniformHypergraph.complete 0 (Fin n))
  have hne : c₀ ≠ c₁ := by
    intro hEq
    obtain ⟨φ⟩ := TauCeti.UniformHypergraph.isIso_iff.mp (Quotient.exact hEq)
    have hc := φ.card_edges_eq
    have hc0 : #(TauCeti.UniformHypergraph.empty 0 (Fin n)).edges = 0 := by
      rw [TauCeti.UniformHypergraph.edges_empty, Finset.card_empty]
    have hc1 : #(TauCeti.UniformHypergraph.complete 0 (Fin n)).edges = 1 := by
      rw [TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin, Nat.choose_zero_right]
    omega
  let e : Bool ≃ Quotient (uniformIsoSetoid 0 n) :=
    Equiv.ofBijective (fun b ↦ if b then c₁ else c₀) ⟨fun b₁ b₂ h ↦ by
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd h hne
      · exact absurd h.symm hne
      · rfl, fun q ↦ by
      obtain ⟨H, rfl⟩ := Quotient.exists_rep q
      rcases eq_empty_or_complete_uniform_zero H with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩⟩
  rw [unlabeledUniformCount_def, Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma uniformPolyCount_zero_eq_of_ne {P : HypergraphPolynomial.{0}} {n : ℕ}
    (hne : P.evalPoly (TauCeti.UniformHypergraph.empty 0 (Fin n)).toHypergraph ≠
      P.evalPoly (TauCeti.UniformHypergraph.complete 0 (Fin n)).toHypergraph) :
    uniformPolyCount 0 P n = unlabeledUniformCount 0 n := by
  have hle := uniformPolyCount_le_unlabeledUniformCount 0 P n
  rw [unlabeledUniformCount_zero] at hle ⊢
  let H₀ := TauCeti.UniformHypergraph.empty 0 (Fin n)
  let H₁ := TauCeti.UniformHypergraph.complete 0 (Fin n)
  let f : Bool →
      Set.range (fun H : TauCeti.UniformHypergraph 0 (Fin n) ↦ P.evalPoly H.toHypergraph) :=
    fun b ↦ if b then ⟨_, H₁, rfl⟩ else ⟨_, H₀, rfl⟩
  have hfinj : Function.Injective f := fun b₁ b₂ h ↦ by
    cases b₁ <;> cases b₂
    · rfl
    · exact absurd (congrArg Subtype.val h) hne
    · exact absurd (congrArg Subtype.val h).symm hne
    · rfl
  let _ : Finite (TauCeti.UniformHypergraph 0 (Fin n)) := finiteUniformHypergraph
  have : Finite (Set.range fun H : TauCeti.UniformHypergraph 0 (Fin n) ↦
      P.evalPoly H.toHypergraph) := (Set.finite_range _).to_subtype
  have hge : 2 ≤ uniformPolyCount 0 P n := by
    rw [uniformPolyCount_def]
    have hc := Nat.card_le_card_of_injective f hfinj
    rwa [Nat.card_eq_fintype_card, Fintype.card_bool] at hc
  omega

private def singletonSupport {n : ℕ} (H : TauCeti.UniformHypergraph 1 (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ ({v} : Finset (Fin n)) ∈ H.edges

private lemma edges_eq_image_singletonSupport {n : ℕ} (H : TauCeti.UniformHypergraph 1 (Fin n)) :
    H.edges = (singletonSupport H).image (fun v ↦ ({v} : Finset (Fin n))) := by
  ext e
  simp only [singletonSupport, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun he ↦ ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (H.edge_card e he)
    exact ⟨v, he, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact hv

private lemma card_singletonSupport {n : ℕ} (H : TauCeti.UniformHypergraph 1 (Fin n)) :
    #(singletonSupport H) = #H.edges := by
  rw [edges_eq_image_singletonSupport H,
    Finset.card_image_of_injective _ Finset.singleton_injective]

private def prefixUniformOne (n : ℕ) (m : Fin (n + 1)) : TauCeti.UniformHypergraph 1 (Fin n) where
  edges := ((Finset.univ : Finset (Fin n)).filter fun v ↦ v.1 < m.1).image
    (fun v ↦ ({v} : Finset (Fin n)))
  edge_card e he := by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp he
    exact Finset.card_singleton v

private lemma card_edges_prefixUniformOne (n : ℕ) (m : Fin (n + 1)) :
    #(prefixUniformOne n m).edges = m.1 := by
  rw [prefixUniformOne, Finset.card_image_of_injective _ Finset.singleton_injective]
  have heq : #(Finset.univ.filter fun v : Fin n ↦ v.1 < m.1) = Fintype.card (Fin m.1) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun v ↦ ⟨v.1.1, (Finset.mem_filter.mp v.2).2⟩
        invFun := fun j ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
        left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun _ ↦ Fin.ext rfl }
  rw [heq, Fintype.card_fin]

private lemma isIso_uniform_one_iff_card_edges_eq {n : ℕ}
    (H₁ H₂ : TauCeti.UniformHypergraph 1 (Fin n)) :
    H₁.IsIso H₂ ↔ #H₁.edges = #H₂.edges := by
  classical
  refine ⟨fun h ↦ let ⟨φ⟩ := TauCeti.UniformHypergraph.isIso_iff.mp h; φ.card_edges_eq, fun hcard ↦
    TauCeti.UniformHypergraph.isIso_iff.mpr ?_⟩
  let S₁ := singletonSupport H₁
  let S₂ := singletonSupport H₂
  have hcard_in : Fintype.card (S₁ : Set (Fin n)) = Fintype.card (S₂ : Set (Fin n)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Nat.card_coe_set_eq, Set.ncard_coe_finset, Set.ncard_coe_finset, card_singletonSupport,
      card_singletonSupport, hcard]
  have hcard_out : Fintype.card ((S₁ : Set (Fin n))ᶜ : Set (Fin n)) =
      Fintype.card ((S₂ : Set (Fin n))ᶜ : Set (Fin n)) := by
    rw [Fintype.card_compl_set, Fintype.card_compl_set, hcard_in]
  let eIn := Fintype.equivOfCardEq hcard_in
  let eOut := Fintype.equivOfCardEq hcard_out
  let σ : Fin n ≃ Fin n :=
    (Equiv.Set.sumCompl (S₁ : Set (Fin n))).symm.trans
      ((Equiv.sumCongr eIn eOut).trans (Equiv.Set.sumCompl (S₂ : Set (Fin n))))
  have hmemS : ∀ v : Fin n, v ∈ S₁ ↔ σ v ∈ S₂ := fun v ↦ by
    by_cases hv : v ∈ (S₁ : Set (Fin n))
    · have hσ : σ v = (eIn ⟨v, hv⟩).1 := by
        change (Equiv.Set.sumCompl (S₂ : Set (Fin n)))
          ((Equiv.sumCongr eIn eOut) ((Equiv.Set.sumCompl (S₁ : Set (Fin n))).symm v)) = _
        have hsymm : (Equiv.Set.sumCompl (S₁ : Set (Fin n))).symm v = Sum.inl ⟨v, hv⟩ :=
          (Equiv.Set.sumCompl (S₁ : Set (Fin n))).symm_apply_eq.mpr rfl
        rw [hsymm]; rfl
      exact iff_of_true (Finset.mem_coe.mp hv) (hσ ▸ Finset.mem_coe.mp (eIn ⟨v, hv⟩).2)
    · have hσ : σ v = (eOut ⟨v, hv⟩).1 := by
        change (Equiv.Set.sumCompl (S₂ : Set (Fin n)))
          ((Equiv.sumCongr eIn eOut) ((Equiv.Set.sumCompl (S₁ : Set (Fin n))).symm v)) = _
        have hsymm : (Equiv.Set.sumCompl (S₁ : Set (Fin n))).symm v = Sum.inr ⟨v, hv⟩ :=
          (Equiv.Set.sumCompl (S₁ : Set (Fin n))).symm_apply_eq.mpr rfl
        rw [hsymm]; rfl
      exact iff_of_false (fun h ↦ hv (Finset.mem_coe.mpr h))
        (fun h ↦ (eOut ⟨v, hv⟩).2 (Finset.mem_coe.mpr (hσ ▸ h)))
  refine ⟨{ toEquiv := σ, mem_edges_iff := fun e he ↦ ?_ }⟩
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp he
  rw [Finset.map_singleton _ v]
  simpa [S₁, S₂, singletonSupport] using hmemS v

/-- For every $n \in \mathbb{N}$, there are exactly $n + 1$ non-isomorphic $1$-uniform hypergraphs
on $n$ vertices, classified by their edge count $m \in \{0, \dots, n\}$. -/
theorem unlabeledUniformCount_one (n : ℕ) : unlabeledUniformCount 1 n = n + 1 := by
  let toQuot : Fin (n + 1) → Quotient (uniformIsoSetoid 1 n) :=
    fun m ↦ Quotient.mk _ (prefixUniformOne n m)
  have hbij : Function.Bijective toQuot := ⟨fun m₁ m₂ hEq ↦ by
    have hc := (isIso_uniform_one_iff_card_edges_eq _ _).mp (Quotient.exact hEq)
    rw [card_edges_prefixUniformOne, card_edges_prefixUniformOne] at hc
    exact Fin.ext hc, fun q ↦ by
    obtain ⟨H, rfl⟩ := Quotient.exists_rep q
    have hle : #H.edges ≤ n := by
      have h1 := Finset.card_le_card H.edges_subset_powersetCard
      simpa [Finset.card_powersetCard, Fintype.card_fin] using h1
    refine ⟨⟨#H.edges, Nat.lt_succ_of_le hle⟩, Quotient.sound ?_⟩
    change (prefixUniformOne n ⟨#H.edges, Nat.lt_succ_of_le hle⟩).IsIso H
    rw [isIso_uniform_one_iff_card_edges_eq, card_edges_prefixUniformOne]⟩
  rw [unlabeledUniformCount_def, Nat.card_congr (Equiv.ofBijective toQuot hbij).symm, Nat.card_fin]

end LowRankClassifications

/-! ### 4. Independence Polynomial Bounds, Rank-$2$ Split, and Weak Distinguishing -/

section IndependenceAsymptotics

/-- For every $n \in \mathbb{N}$, the number $\mathcal{B}_{\mathrm{Ind}}(n)$ of distinct
independence polynomials of hypergraphs of order $n$ is at most
$\prod_{i=0}^n (\binom{n}{i} + 1)$. -/
theorem polyCount_independence_le (n : ℕ) :
    polyCount independencePoly n ≤ ∏ i ∈ Finset.range (n + 1), (n.choose i + 1) := by
  classical
  let T := ∀ i : Finset.range (n + 1), Fin (n.choose i.1 + 1)
  let fromTuple : T → ℤ[X] := fun t ↦
    ∑ i ∈ (Finset.range (n + 1)).attach, Polynomial.monomial i.1 ((t i).1 : ℤ)
  refine (polyCount_le_card_of_exists_preimage fromTuple fun H ↦ ?_).trans_eq ?_
  · have hVfin : V(H.1).Finite := Set.toFinite _
    have hncard : V(H.1).ncard = n := by rw [H.2, Set.ncard_univ, Nat.card_fin]
    refine ⟨fun i ↦ ⟨indepSetCount H.1 i.1,
      Nat.lt_succ_of_le ((indepSetCount_le_choose hVfin i.1).trans_eq (by rw [hncard]))⟩, ?_⟩
    dsimp only [fromTuple]
    rw [independencePoly_evalPoly_of_finite hVfin, hncard,
      ← Finset.sum_attach (Finset.range (n + 1))]
  · rw [Fintype.card_pi]
    simp_rw [Fintype.card_fin]
    exact Finset.prod_coe_sort (Finset.range (n + 1)) (fun i ↦ n.choose i + 1)

private lemma polyCount_independence_le_quad_exp (n : ℕ) :
    polyCount independencePoly n ≤ (n + 3) ^ ((n + 2) ^ 2) := by
  have hterm : ∀ i ∈ Finset.range (n + 1), n.choose i + 1 ≤ (n + 3) ^ (n + 1) := fun i _ ↦ by
    have hc := choose_le_two_pow_fin n i
    have h2 : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ]; omega
    exact (Nat.add_le_add_right hc 1).trans
      (h2.trans (Nat.pow_le_pow_left (by omega : 2 ≤ n + 3) (n + 1)))
  calc
    polyCount independencePoly n ≤ ∏ i ∈ Finset.range (n + 1), (n.choose i + 1) :=
      polyCount_independence_le n
    _ ≤ ∏ _i ∈ Finset.range (n + 1), (n + 3) ^ (n + 1) := Finset.prod_le_prod hterm
    _ = ((n + 3) ^ (n + 1)) ^ (n + 1) := by simp
    _ = (n + 3) ^ ((n + 1) ^ 2) := by rw [← pow_mul, sq]
    _ ≤ (n + 3) ^ ((n + 2) ^ 2) :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left (by omega) 2)

/-- The ratio $\mathcal{B}_{\mathrm{Ind}}(n) / \mathcal{H}(n)$ of distinct order-$n$ independence
polynomials to non-isomorphic hypergraphs of order $n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_polyCount_independence_div :
    Tendsto (fun n : ℕ ↦ (polyCount independencePoly n : ℝ) / (unlabeledCount n : ℝ))
      atTop (nhds 0) :=
  tendsto_div_unlabeledCount_of_quad_exp
    (Eventually.of_forall polyCount_independence_le_quad_exp)

/-- At rank $r = 0$, every isomorphism class of $0$-uniform hypergraphs of order $n$ has a distinct
independence polynomial: $\mathcal{B}_{\mathrm{Ind}}^0(n) = \mathcal{H}^0(n) = 2$. -/
theorem uniformPolyCount_zero_independence_eq (n : ℕ) :
    uniformPolyCount 0 independencePoly n = unlabeledUniformCount 0 n := by
  refine uniformPolyCount_zero_eq_of_ne fun hEq ↦ ?_
  have hc₀ : indepSetCount (TauCeti.UniformHypergraph.empty 0 (Fin n)).toHypergraph 0 = 1 := by
    classical
    rw [indepSetCount_def, ite_eq_left (Set.toFinite _)]
    have : Unique {I : Set (Fin n) //
        I ⊆ V((TauCeti.UniformHypergraph.empty 0 (Fin n)).toHypergraph) ∧
          (TauCeti.UniformHypergraph.empty 0 (Fin n)).toHypergraph.IsStrongIndep I ∧
          I.ncard = 0} :=
      { default := ⟨∅, Set.empty_subset _, by
          rw [Hypergraph.isStrongIndep_iff, TauCeti.UniformHypergraph.toHypergraph_edgeSet]
          rintro _ ⟨e, he, rfl⟩ -
          rw [TauCeti.UniformHypergraph.edges_empty] at he
          exact Finset.notMem_empty e he, Set.ncard_empty _⟩
        uniq := fun ⟨I, _, _, hcard⟩ ↦
          Subtype.ext ((Set.ncard_eq_zero (Set.toFinite I)).mp hcard) }
    exact Nat.card_unique
  have hc₁ : indepSetCount (TauCeti.UniformHypergraph.complete 0 (Fin n)).toHypergraph 0 = 0 := by
    classical
    rw [indepSetCount_def, ite_eq_left (Set.toFinite _)]
    refine @Nat.card_of_isEmpty _ ⟨fun ⟨I, _, hI, _⟩ ↦ ?_⟩
    have hemp_mem :
        (∅ : Set (Fin n)) ∈ E((TauCeti.UniformHypergraph.complete 0 (Fin n)).toHypergraph) := by
      have hmem : (∅ : Finset (Fin n)) ∈ (TauCeti.UniformHypergraph.complete 0 (Fin n)).edges :=
        TauCeti.UniformHypergraph.mem_edges_complete.mpr Finset.card_empty
      simpa using TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr hmem
    exact hI ∅ hemp_mem (Set.empty_subset I)
  have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff 0) hEq
  simp only [coeff_independencePoly, hc₀, hc₁] at hcoeff
  omega

/-- At rank $r = 0$, the ratio $\mathcal{B}_{\mathrm{Ind}}^0(n) / \mathcal{H}^0(n)$ is identically
$1$ and does not converge to $0$. -/
theorem not_tendsto_uniformPolyCount_zero_independence_div :
    ¬ Tendsto
      (fun n : ℕ ↦
        (uniformPolyCount 0 independencePoly n : ℝ) / (unlabeledUniformCount 0 n : ℝ))
      atTop (nhds 0) :=
  not_tendsto_div_zero_of_forall_eq (unlabeledUniformCount_pos 0)
    uniformPolyCount_zero_independence_eq

private lemma indepSetCount_uniform_one_one {n : ℕ} (H : TauCeti.UniformHypergraph 1 (Fin n)) :
    indepSetCount H.toHypergraph 1 = n - #H.edges := by
  classical
  rw [indepSetCount_def, ite_eq_left (Set.toFinite _)]
  let goodVerts : Finset (Fin n) := Finset.univ \ singletonSupport H
  have hcard_good : #goodVerts = n - #H.edges := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      card_singletonSupport]
  rw [← hcard_good, ← Set.ncard_coe_finset goodVerts,
    ← Nat.card_coe_set_eq (goodVerts : Set (Fin n))]
  refine Nat.card_congr
    { toFun := fun I ↦
        let h1 := Set.ncard_eq_one.mp I.2.2.2
        ⟨h1.choose, Finset.mem_coe.mpr <| Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ by
          have he : (({h1.choose} : Finset (Fin n)) : Set (Fin n)) ∈ E(H.toHypergraph) :=
            TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr
              (Finset.mem_filter.mp hmem).2
          exact I.2.2.1 (({h1.choose} : Finset (Fin n)) : Set (Fin n)) he
            ((Finset.coe_singleton _).trans_subset h1.choose_spec.symm.subset)⟩⟩
      invFun := fun v ↦
        ⟨{v.1}, fun x _ ↦ H.toHypergraph_vertexSet.symm ▸ Set.mem_univ x, by
          rw [Hypergraph.isStrongIndep_iff, TauCeti.UniformHypergraph.toHypergraph_edgeSet]
          rintro _ ⟨e, he, rfl⟩ hsub
          obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (H.edge_card e he)
          have hwv : w = v.1 := by
            simpa using hsub (Finset.mem_coe.mpr (Finset.mem_singleton_self w))
          subst hwv
          exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp v.2)).2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩),
         Set.ncard_singleton v.1⟩
      left_inv := fun I ↦ Subtype.ext (Set.ncard_eq_one.mp I.2.2.2).choose_spec.symm
      right_inv := fun v ↦ Subtype.ext <| by
        have h := (Set.ncard_eq_one.mp (Set.ncard_singleton v.1)).choose_spec
        exact (Set.singleton_eq_singleton_iff.mp h).symm }

/-- At rank $r = 1$, every isomorphism class of $1$-uniform hypergraphs of order $n$ has a distinct
independence polynomial: $\mathcal{B}_{\mathrm{Ind}}^1(n) = \mathcal{H}^1(n) = n + 1$. -/
theorem uniformPolyCount_one_independence_eq (n : ℕ) :
    uniformPolyCount 1 independencePoly n = unlabeledUniformCount 1 n := by
  have hle := uniformPolyCount_le_unlabeledUniformCount 1 independencePoly n
  rw [unlabeledUniformCount_one] at hle ⊢
  let toRange : Fin (n + 1) →
      Set.range (fun H : TauCeti.UniformHypergraph 1 (Fin n) ↦
        independencePoly.evalPoly H.toHypergraph) :=
    fun m ↦ ⟨independencePoly.evalPoly (prefixUniformOne n m).toHypergraph,
      prefixUniformOne n m, rfl⟩
  have hinj : Function.Injective toRange := fun m₁ m₂ hEq ↦ by
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 1) (congrArg Subtype.val hEq)
    simp only [toRange, coeff_independencePoly, indepSetCount_uniform_one_one,
      card_edges_prefixUniformOne] at hc
    have hnat : n - m₁.1 = n - m₂.1 := Int.ofNat.inj hc
    exact Fin.ext (by omega)
  let _ : Finite (TauCeti.UniformHypergraph 1 (Fin n)) := finiteUniformHypergraph
  have : Finite (Set.range fun H : TauCeti.UniformHypergraph 1 (Fin n) ↦
      independencePoly.evalPoly H.toHypergraph) := (Set.finite_range _).to_subtype
  have hge : n + 1 ≤ uniformPolyCount 1 independencePoly n := by
    rw [uniformPolyCount_def]
    simpa [Nat.card_fin] using Nat.card_le_card_of_injective toRange hinj
  omega

/-- At rank $r = 1$, the ratio $\mathcal{B}_{\mathrm{Ind}}^1(n) / \mathcal{H}^1(n)$ is identically
$1$ and does not converge to $0$. -/
theorem not_tendsto_uniformPolyCount_one_independence_div :
    ¬ Tendsto
      (fun n : ℕ ↦
        (uniformPolyCount 1 independencePoly n : ℝ) / (unlabeledUniformCount 1 n : ℝ))
      atTop (nhds 0) :=
  not_tendsto_div_zero_of_forall_eq (unlabeledUniformCount_pos 1)
    uniformPolyCount_one_independence_eq

private lemma indepSetCount_eq_zero_of_le {V : Type*} [Finite V] {H : Hypergraph V} {k i : ℕ}
    (hk : indepSetCount H k = 0) (hki : k ≤ i) : indepSetCount H i = 0 := by
  classical
  have hV : V(H).Finite := Set.toFinite _
  by_contra hne
  have hpos : 0 < indepSetCount H i := Nat.pos_of_ne_zero hne
  rw [indepSetCount_def, ite_eq_left hV] at hpos hk
  obtain ⟨⟨I, hIV, hIind, hIcard⟩⟩ := Nat.card_pos_iff.mp hpos
  have hIfin : I.Finite := Set.toFinite I
  have hcard_fs : #hIfin.toFinset = i := (Set.ncard_eq_toFinset_card I hIfin).symm.trans hIcard
  obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq (hcard_fs ▸ hki)
  have hJsubI : (J : Set V) ⊆ I := fun x hx ↦ hIfin.mem_toFinset.mp (hJI (Finset.mem_coe.mp hx))
  have hJind : H.IsStrongIndep (J : Set V) := by
    rw [Hypergraph.isStrongIndep_iff] at hIind ⊢
    exact fun e he hsub ↦ hIind e he (hsub.trans hJsubI)
  have : Nonempty {A : Set V // A ⊆ V(H) ∧ H.IsStrongIndep A ∧ A.ncard = k} :=
    ⟨⟨(J : Set V), hJsubI.trans hIV, hJind, (Set.ncard_coe_finset J).trans hJcard⟩⟩
  have : Finite {A : Set V // A ⊆ V(H) ∧ H.IsStrongIndep A ∧ A.ncard = k} := Subtype.finite
  exact (Nat.card_pos (α := {A : Set V // A ⊆ V(H) ∧ H.IsStrongIndep A ∧ A.ncard = k})).ne' hk

private lemma uniformPolyCount_two_independence_le_split (n : ℕ) :
    uniformPolyCount 2 independencePoly n ≤
      2 ^ ((n + 1) * (n / 4)) + 2 ^ n * 2 ^ (n.choose 2 - (n / 4).choose 2) := by
  classical
  set k₀ := n / 4
  let R : Set ℤ[X] :=
    Set.range fun H : TauCeti.UniformHypergraph 2 (Fin n) ↦ independencePoly.evalPoly H.toHypergraph
  let R₀ : Set ℤ[X] := {p ∈ R | p.coeff k₀ = 0}
  let R₁ : Set ℤ[X] := {p ∈ R | p.coeff k₀ ≠ 0}
  let _ : Finite (TauCeti.UniformHypergraph 2 (Fin n)) := finiteUniformHypergraph
  let _ : Fintype (TauCeti.UniformHypergraph 2 (Fin n)) := Fintype.ofFinite _
  have hR_fin : R.Finite := Set.finite_range _
  have hR₀_fin : R₀.Finite := hR_fin.subset fun _ h ↦ h.1
  have hR₁_fin : R₁.Finite := hR_fin.subset fun _ h ↦ h.1
  have hunion : R ⊆ R₀ ∪ R₁ := fun p hp ↦
    if hc : p.coeff k₀ = 0 then Or.inl ⟨hp, hc⟩ else Or.inr ⟨hp, hc⟩
  have hR₀_le : R₀.ncard ≤ 2 ^ ((n + 1) * k₀) := by
    let T₀ := Fin k₀ → Fin (2 ^ (n + 1))
    let enc₀ : R₀ → T₀ := fun p j ↦ by
      refine ⟨(p.1.coeff j.1).toNat, ?_⟩
      obtain ⟨H, hH⟩ := p.2.1
      have hnc : V(H.toHypergraph).ncard = n := by
        rw [H.toHypergraph_vertexSet, Set.ncard_univ, Nat.card_fin]
      have hle : indepSetCount H.toHypergraph j.1 ≤ n.choose j.1 :=
        (indepSetCount_le_choose (H := H.toHypergraph) (Set.toFinite _) j.1).trans_eq (by rw [hnc])
      have hlt : indepSetCount H.toHypergraph j.1 < 2 ^ (n + 1) := by
        have h1 := choose_le_two_pow_fin n j.1
        have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        rw [pow_succ]; omega
      have hc : (p.1.coeff j.1).toNat = indepSetCount H.toHypergraph j.1 := by
        rw [← hH, coeff_independencePoly, Int.toNat_natCast]
      rwa [hc]
    have henc₀_inj : Function.Injective enc₀ := by
      rintro ⟨p₁, hp₁R, hp₁0⟩ ⟨p₂, hp₂R, hp₂0⟩ hEq
      obtain ⟨H₁, rfl⟩ := hp₁R
      obtain ⟨H₂, rfl⟩ := hp₂R
      refine Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_))
      by_cases hi : i < k₀
      · have hj := congrArg (fun f : T₀ ↦ (f ⟨i, hi⟩).1) hEq
        simp only [enc₀, coeff_independencePoly, Int.toNat_natCast] at hj ⊢
        exact congrArg Nat.cast hj
      · have hk₁ : indepSetCount H₁.toHypergraph k₀ = 0 :=
          Int.ofNat_eq_zero.mp (by simpa [coeff_independencePoly] using hp₁0)
        have hk₂ : indepSetCount H₂.toHypergraph k₀ = 0 :=
          Int.ofNat_eq_zero.mp (by simpa [coeff_independencePoly] using hp₂0)
        rw [coeff_independencePoly, coeff_independencePoly,
          indepSetCount_eq_zero_of_le hk₁ (by omega), indepSetCount_eq_zero_of_le hk₂ (by omega)]
    have : Finite R₀ := hR₀_fin.to_subtype
    rw [← Nat.card_coe_set_eq R₀]
    calc
      Nat.card R₀ ≤ Nat.card T₀ := Nat.card_le_card_of_injective enc₀ henc₀_inj
      _ = 2 ^ ((n + 1) * k₀) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          ← pow_mul]
  have hR₁_le : R₁.ncard ≤ 2 ^ n * 2 ^ (n.choose 2 - k₀.choose 2) := by
    let GoodH : Finset (TauCeti.UniformHypergraph 2 (Fin n)) :=
      Finset.univ.filter fun H ↦ 0 < indepSetCount H.toHypergraph k₀
    have hR₁_sub : hR₁_fin.toFinset ⊆
        GoodH.image (fun H ↦ independencePoly.evalPoly H.toHypergraph) := by
      intro p hp
      obtain ⟨⟨H, rfl⟩, hne0⟩ := hR₁_fin.mem_toFinset.mp hp
      rw [coeff_independencePoly, Nat.cast_ne_zero] at hne0
      exact Finset.mem_image.mpr
        ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ H, Nat.pos_of_ne_zero hne0⟩, rfl⟩
    let toUH : Finset (Finset (Fin n)) → TauCeti.UniformHypergraph 2 (Fin n) := fun E ↦
      if hE : E ⊆ (Finset.univ : Finset (Fin n)).powersetCard 2 then
        ⟨E, fun _ he ↦ (Finset.mem_powersetCard.mp (hE he)).2⟩
      else TauCeti.UniformHypergraph.empty 2 (Fin n)
    let cover : Finset (TauCeti.UniformHypergraph 2 (Fin n)) :=
      ((Finset.univ : Finset (Fin n)).powersetCard k₀).biUnion fun S ↦
        (((Finset.univ : Finset (Fin n)).powersetCard 2 \ S.powersetCard 2).powerset).image toUH
    have hGood_sub : GoodH ⊆ cover := by
      intro H hH
      have hpos : 0 < indepSetCount H.toHypergraph k₀ := (Finset.mem_filter.mp hH).2
      rw [indepSetCount_def, ite_eq_left (Set.toFinite _)] at hpos
      obtain ⟨⟨I, -, hIind, hIcard⟩⟩ := Nat.card_pos_iff.mp hpos
      have hIfin : I.Finite := Set.toFinite I
      let S : Finset (Fin n) := hIfin.toFinset
      have hS_mem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard k₀ :=
        Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ S, (Set.ncard_eq_toFinset_card I hIfin).symm.trans hIcard⟩
      have hE_sub : H.edges ⊆ (Finset.univ : Finset (Fin n)).powersetCard 2 \ S.powersetCard 2 := by
        intro e he
        refine Finset.mem_sdiff.mpr ⟨H.edges_subset_powersetCard he, fun heS ↦ ?_⟩
        have heI : (e : Set (Fin n)) ⊆ I := fun x hx ↦
          hIfin.mem_toFinset.mp ((Finset.mem_powersetCard.mp heS).1 (Finset.mem_coe.mp hx))
        exact hIind (e : Set (Fin n))
          (TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr he) heI
      refine Finset.mem_biUnion.mpr ⟨S, hS_mem, Finset.mem_image.mpr ⟨H.edges,
        Finset.mem_powerset.mpr hE_sub, ?_⟩⟩
      dsimp [toUH]
      rw [dite_eq_left H.edges_subset_powersetCard]
    have hcover_card : #cover ≤ 2 ^ n * 2 ^ (n.choose 2 - k₀.choose 2) := by
      calc
        #cover ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k₀,
            #((((Finset.univ : Finset (Fin n)).powersetCard 2 \
              S.powersetCard 2).powerset).image toUH) := Finset.card_biUnion_le
        _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k₀,
            2 ^ (n.choose 2 - k₀.choose 2) := by
          refine Finset.sum_le_sum fun S hS ↦ Finset.card_image_le.trans ?_
          rw [Finset.card_powerset]
          have hsubS : S.powersetCard 2 ⊆ (Finset.univ : Finset (Fin n)).powersetCard 2 :=
            Finset.powersetCard_mono (Finset.subset_univ S)
          rw [Finset.card_sdiff_of_subset hsubS, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hS).2]
        _ = n.choose k₀ * 2 ^ (n.choose 2 - k₀.choose 2) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
        _ ≤ 2 ^ n * 2 ^ (n.choose 2 - k₀.choose 2) :=
          Nat.mul_le_mul_right _ (choose_le_two_pow_fin n k₀)
    rw [Set.ncard_eq_toFinset_card R₁ hR₁_fin]
    exact (Finset.card_le_card hR₁_sub).trans
      (Finset.card_image_le.trans ((Finset.card_le_card hGood_sub).trans hcover_card))
  rw [uniformPolyCount_def, Nat.card_coe_set_eq]
  exact (Set.ncard_le_ncard hunion (hR₀_fin.union hR₁_fin)).trans
    ((Set.ncard_union_le R₀ R₁).trans (Nat.add_le_add hR₀_le hR₁_le))

private lemma tendsto_uniformPolyCount_two_independence_div :
    Tendsto
      (fun n : ℕ ↦
        (uniformPolyCount 2 independencePoly n : ℝ) / (unlabeledUniformCount 2 n : ℝ))
      atTop (nhds 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlim1 := tendsto_exp_pow_log_sub_pow 1 (c := Real.log 2 / 32) (by positivity) 1
  have hlim2 := tendsto_exp_pow_log_sub_pow 1 (c := Real.log 2 / 512) (by positivity) 2
  have hsum : Tendsto (fun n : ℕ ↦
      Real.exp (1 * (n + 3 : ℝ) ^ 1 * Real.log (n + 3 : ℝ) - (Real.log 2 / 32) * (n + 3 : ℝ) ^ 2) +
      Real.exp (2 * (n + 3 : ℝ) ^ 1 * Real.log (n + 3 : ℝ) - (Real.log 2 / 512) * (n + 3 : ℝ) ^ 2))
      atTop (nhds 0) := by
    simpa using hlim1.add hlim2
  refine squeeze_zero'
    (Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ hsum
  filter_upwards [eventually_ge_atTop 16] with n hn
  have hDpow : 2 ^ n.choose 2 ≤ unlabeledUniformCount 2 n * n.factorial :=
    (labeledUniformCount_eq 2 n).symm ▸
      labeledUniformCount_le_unlabeledUniformCount_mul_factorial 2 n
  have hrat := ratio_le_of_two_pow_le_mul_factorial (a := uniformPolyCount 2 independencePoly n)
    hDpow
  have hsplit := uniformPolyCount_two_independence_le_split n
  set k₀ := n / 4
  have hbase_pos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
  have hfac_nat : n.factorial ≤ (n + 3) ^ (n + 3) :=
    (factorial_le_pow_self n).trans
      ((Nat.pow_le_pow_left (by omega : n ≤ n + 3) n).trans
        (Nat.pow_le_pow_right (by omega) (by omega : n ≤ n + 3)))
  have hfac_exp : (n.factorial : ℝ) ≤ Real.exp (1 * (n + 3 : ℝ) ^ 1 * Real.log (n + 3 : ℝ)) := by
    have hcast : (n.factorial : ℝ) ≤ (n + 3 : ℝ) ^ (n + 3) := by exact_mod_cast hfac_nat
    refine hcast.trans_eq ?_
    rw [rpow_nat_eq_exp_mul_log hbase_pos]
    congr 1; push_cast; ring
  have h2fac_exp : (2 : ℝ) ^ n * (n.factorial : ℝ) ≤
      Real.exp (2 * (n + 3 : ℝ) ^ 1 * Real.log (n + 3 : ℝ)) := by
    have hf : 2 ^ n * n.factorial ≤ (n + 3) ^ (2 * (n + 3)) := by
      have h1 : 2 ^ n ≤ (n + 3) ^ (n + 3) :=
        (Nat.pow_le_pow_left (by omega : 2 ≤ n + 3) n).trans
          (Nat.pow_le_pow_right (by omega) (by omega))
      calc
        2 ^ n * n.factorial ≤ (n + 3) ^ (n + 3) * (n + 3) ^ (n + 3) := Nat.mul_le_mul h1 hfac_nat
        _ = (n + 3) ^ (2 * (n + 3)) := by rw [← pow_add, two_mul]
    have hcast : (2 : ℝ) ^ n * (n.factorial : ℝ) ≤ (n + 3 : ℝ) ^ (2 * (n + 3)) := by
      exact_mod_cast hf
    refine hcast.trans_eq ?_
    rw [rpow_nat_eq_exp_mul_log hbase_pos]
    congr 1; push_cast; ring
  have hgap1_nat : (n + 3) ^ 2 + 32 * ((n + 1) * k₀) ≤ 32 * n.choose 2 := by
    have hch2 : 2 * n.choose 2 = n * (n - 1) := by
      have h := Nat.descFactorial_eq_factorial_mul_choose n 2
      simpa [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial, mul_comm] using h.symm
    have hk4 : 4 * k₀ ≤ n := Nat.mul_div_le n 4
    have hmul : 8 * ((n + 1) * k₀) ≤ 2 * (n + 1) * n := by
      calc
        8 * ((n + 1) * k₀) = 2 * (n + 1) * (4 * k₀) := by ring
        _ ≤ 2 * (n + 1) * n := Nat.mul_le_mul_left _ hk4
    have h32 : 32 * n.choose 2 = 16 * (n * (n - 1)) := by omega
    have hsub1 : n * (n - 1) + n = n ^ 2 := by
      cases n with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel]; ring
    nlinarith
  have hgap2_nat : (n + 3) ^ 2 ≤ 512 * k₀.choose 2 := by
    have hch2 : 2 * k₀.choose 2 = k₀ * (k₀ - 1) := by
      have h := Nat.descFactorial_eq_factorial_mul_choose k₀ 2
      simpa [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial, mul_comm] using h.symm
    have hmul := Nat.mul_le_mul (by omega : n + 3 ≤ 8 * k₀) (by omega : n + 3 ≤ 16 * (k₀ - 1))
    nlinarith
  have hk₀_le : k₀.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (Nat.div_le_self n 4)
  have ht1 : ((2 : ℝ) ^ ((n + 1) * k₀) * (n.factorial : ℝ)) / (2 : ℝ) ^ n.choose 2 ≤
      Real.exp (1 * (n + 3 : ℝ) ^ 1 * Real.log (n + 3 : ℝ) -
        (Real.log 2 / 32) * (n + 3 : ℝ) ^ 2) := by
    have hexp_le : (n + 1) * k₀ ≤ n.choose 2 := by omega
    have hdiv2 : (2 : ℝ) ^ ((n + 1) * k₀) / (2 : ℝ) ^ n.choose 2 =
        Real.exp (-(((n.choose 2 - (n + 1) * k₀ : ℕ) : ℝ) * Real.log 2)) := by
      have hpow_add : (2 : ℝ) ^ n.choose 2 =
          (2 : ℝ) ^ ((n + 1) * k₀) * (2 : ℝ) ^ (n.choose 2 - (n + 1) * k₀) := by
        rw [← pow_add, Nat.add_sub_of_le hexp_le]
      rw [hpow_add, div_mul_eq_div_div, div_self (by positivity), one_div, Real.exp_neg,
        rpow_nat_eq_exp_mul_log two_pos]
    have hdiff_real : (Real.log 2 / 32) * (n + 3 : ℝ) ^ 2 ≤
        ((n.choose 2 - (n + 1) * k₀ : ℕ) : ℝ) * Real.log 2 := by
      have hc : (n + 3 : ℝ) ^ 2 ≤ 32 * ((n.choose 2 - (n + 1) * k₀ : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (n + 3) ^ 2 ≤ 32 * (n.choose 2 - (n + 1) * k₀))
      have hm := mul_le_mul_of_nonneg_right hc (div_nonneg hlog2.le (by norm_num : (0 : ℝ) ≤ 32))
      linarith
    calc
      ((2 : ℝ) ^ ((n + 1) * k₀) * (n.factorial : ℝ)) / (2 : ℝ) ^ n.choose 2
          = (n.factorial : ℝ) * ((2 : ℝ) ^ ((n + 1) * k₀) / (2 : ℝ) ^ n.choose 2) := by ring
      _ ≤ Real.exp (1 * (n + 3 : ℝ) ^ 1 * Real.log (n + 3 : ℝ)) *
            Real.exp (-(((n.choose 2 - (n + 1) * k₀ : ℕ) : ℝ) * Real.log 2)) := by
          rw [hdiv2]
          exact mul_le_mul_of_nonneg_right hfac_exp (Real.exp_pos _).le
      _ = Real.exp (1 * (n + 3 : ℝ) ^ 1 * Real.log (n + 3 : ℝ) -
            ((n.choose 2 - (n + 1) * k₀ : ℕ) : ℝ) * Real.log 2) := by
          rw [← Real.exp_add, sub_eq_add_neg]
      _ ≤ Real.exp (1 * (n + 3 : ℝ) ^ 1 * Real.log (n + 3 : ℝ) -
            (Real.log 2 / 32) * (n + 3 : ℝ) ^ 2) := Real.exp_le_exp.mpr (by linarith)
  have ht2 : ((2 : ℝ) ^ n * (2 : ℝ) ^ (n.choose 2 - k₀.choose 2) * (n.factorial : ℝ)) /
        (2 : ℝ) ^ n.choose 2 ≤
      Real.exp (2 * (n + 3 : ℝ) ^ 1 * Real.log (n + 3 : ℝ) -
        (Real.log 2 / 512) * (n + 3 : ℝ) ^ 2) := by
    have hdiv2 : (2 : ℝ) ^ (n.choose 2 - k₀.choose 2) / (2 : ℝ) ^ n.choose 2 =
        Real.exp (-((k₀.choose 2 : ℝ) * Real.log 2)) := by
      have hpow_add : (2 : ℝ) ^ n.choose 2 =
          (2 : ℝ) ^ (n.choose 2 - k₀.choose 2) * (2 : ℝ) ^ k₀.choose 2 := by
        rw [← pow_add, Nat.sub_add_cancel hk₀_le]
      rw [hpow_add, div_mul_eq_div_div, div_self (by positivity), one_div, Real.exp_neg,
        rpow_nat_eq_exp_mul_log two_pos]
    have hdiff_real : (Real.log 2 / 512) * (n + 3 : ℝ) ^ 2 ≤ (k₀.choose 2 : ℝ) * Real.log 2 := by
      have hc : (n + 3 : ℝ) ^ 2 ≤ 512 * (k₀.choose 2 : ℝ) := by exact_mod_cast hgap2_nat
      have hm := mul_le_mul_of_nonneg_right hc (div_nonneg hlog2.le (by norm_num : (0 : ℝ) ≤ 512))
      linarith
    calc
      ((2 : ℝ) ^ n * (2 : ℝ) ^ (n.choose 2 - k₀.choose 2) * (n.factorial : ℝ)) /
            (2 : ℝ) ^ n.choose 2
          = ((2 : ℝ) ^ n * (n.factorial : ℝ)) *
              ((2 : ℝ) ^ (n.choose 2 - k₀.choose 2) / (2 : ℝ) ^ n.choose 2) := by ring
      _ ≤ Real.exp (2 * (n + 3 : ℝ) ^ 1 * Real.log (n + 3 : ℝ)) *
            Real.exp (-((k₀.choose 2 : ℝ) * Real.log 2)) := by
          rw [hdiv2]
          exact mul_le_mul_of_nonneg_right h2fac_exp (Real.exp_pos _).le
      _ = Real.exp (2 * (n + 3 : ℝ) ^ 1 * Real.log (n + 3 : ℝ) -
            (k₀.choose 2 : ℝ) * Real.log 2) := by
          rw [← Real.exp_add, sub_eq_add_neg]
      _ ≤ Real.exp (2 * (n + 3 : ℝ) ^ 1 * Real.log (n + 3 : ℝ) -
            (Real.log 2 / 512) * (n + 3 : ℝ) ^ 2) := Real.exp_le_exp.mpr (by linarith)
  have hsplit_real : ((uniformPolyCount 2 independencePoly n : ℝ) * (n.factorial : ℝ)) /
        (2 : ℝ) ^ n.choose 2 ≤
      ((2 : ℝ) ^ ((n + 1) * k₀) * (n.factorial : ℝ)) / (2 : ℝ) ^ n.choose 2 +
      ((2 : ℝ) ^ n * (2 : ℝ) ^ (n.choose 2 - k₀.choose 2) * (n.factorial : ℝ)) /
        (2 : ℝ) ^ n.choose 2 := by
    rw [← add_div, ← add_mul]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      (by positivity)
    exact_mod_cast hsplit
  exact hrat.trans (hsplit_real.trans (add_le_add ht1 ht2))

/-- For every rank $r \ge 2$, the ratio $\mathcal{B}_{\mathrm{Ind}}^r(n) / \mathcal{H}^r(n)$ of
distinct order-$n$ $r$-uniform independence polynomials to non-isomorphic $r$-uniform hypergraphs
of order $n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_uniformPolyCount_independence_div {r : ℕ} (hr : 2 ≤ r) :
    Tendsto
      (fun n : ℕ ↦
        (uniformPolyCount r independencePoly n : ℝ) / (unlabeledUniformCount r n : ℝ))
      atTop (nhds 0) := by
  rcases eq_or_lt_of_le hr with rfl | hr3
  · exact tendsto_uniformPolyCount_two_independence_div
  · exact tendsto_div_unlabeledUniformCount_of_quad_exp hr3 (Eventually.of_forall fun n ↦
      (uniformPolyCount_le_polyCount r independencePoly n).trans
        (polyCount_independence_le_quad_exp n))

/-- The independence polynomial $\mathrm{Ind}(H; X)$ is weakly distinguishing on hypergraphs:
$\lim_{n \to \infty} \mathcal{U}_{\mathrm{Ind}}(n) / \mathcal{H}(n) = 0$. -/
theorem isWeaklyDistinguishing_independence : IsWeaklyDistinguishing independencePoly :=
  isWeaklyDistinguishing_of_tendsto_polyCount_div tendsto_polyCount_independence_div

/-- For every rank $r \ge 2$, the independence polynomial $\mathrm{Ind}(H; X)$ is weakly
distinguishing on $r$-uniform hypergraphs:
$\lim_{n \to \infty} \mathcal{U}_{\mathrm{Ind}}^r(n) / \mathcal{H}^r(n) = 0$. -/
theorem isUniformWeaklyDistinguishing_independence {r : ℕ} (hr : 2 ≤ r) :
    IsUniformWeaklyDistinguishing r independencePoly :=
  isUniformWeaklyDistinguishing_of_tendsto_uniformPolyCount_div
    (tendsto_uniformPolyCount_independence_div hr)

end IndependenceAsymptotics

/-! ### 5. Matching Polynomial Bounds, Counterexamples, and Weak Distinguishing -/

section MatchingAsymptotics

/-- On the complete $3$-uniform hypergraph $K_6^{(3)}$ on `Fin 6`, $k_H = 3$ gives
$\binom{\lfloor 6 / k_H \rfloor}{1} = 2$, whereas the $1$-matching count is
$\mu_1(K_6^{(3)}) = \binom{6}{3} = 20$. -/
theorem matchingCount_complete_three_fin_six_gt_choose :
    (6 / minEdgeCard (TauCeti.UniformHypergraph.complete 3 (Fin 6)).toHypergraph).choose 1 <
      matchingCount (TauCeti.UniformHypergraph.complete 3 (Fin 6)).toHypergraph 1 := by
  let H := (TauCeti.UniformHypergraph.complete 3 (Fin 6)).toHypergraph
  have hm1 : matchingCount H 1 = 20 := by
    rw [matchingCount_one (Set.toFinite _), TauCeti.UniformHypergraph.toHypergraph_size,
      TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin]
    decide
  have hmin : minEdgeCard H = 3 := by
    rw [minEdgeCard_def]
    have himg : Set.ncard '' E(H) = {3} := by
      ext k
      simp only [H, Set.mem_image, TauCeti.UniformHypergraph.toHypergraph_edgeSet,
        Set.mem_singleton_iff]
      refine ⟨?_, fun hk ↦ ?_⟩
      · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
        rw [Set.ncard_coe_finset]
        exact (TauCeti.UniformHypergraph.complete 3 (Fin 6)).edge_card f hf
      · subst hk
        let f₀ : Finset (Fin 6) := {0, 1, 2}
        have hf₀ : #f₀ = 3 := by decide
        exact ⟨(f₀ : Set (Fin 6)),
          ⟨f₀, TauCeti.UniformHypergraph.mem_edges_complete.mpr hf₀, rfl⟩,
          (Set.ncard_coe_finset f₀).trans hf₀⟩
    rw [himg, csInf_singleton]
  rw [hm1, hmin]
  decide

/-- For every hypergraph $H$ on `Fin n` and every $i \in \mathbb{N}$, the number $\mu_i(H)$ of
$i$-matchings of $H$ satisfies $\mu_i(H) \le 2 (i + 1)^n$. -/
theorem matchingCount_le_two_mul_succ_pow {n : ℕ} (H : Hypergraph (Fin n)) (i : ℕ) :
    matchingCount H i ≤ 2 * (i + 1) ^ n := by
  classical
  rw [matchingCount_def, ite_eq_left (Set.toFinite _)]
  let MatchType := {m : Set (Set (Fin n)) // H.IsMatching m ∧ m.ncard = i}
  let blockEquiv : ∀ m : MatchType, ↥(m.1 \ {∅}) ≃ Fin (m.1 \ {∅}).ncard := fun m ↦
    (Nat.card_coe_set_eq (m.1 \ {∅})) ▸ Finite.equivFin ↥(m.1 \ {∅})
  have hblock_le : ∀ m : MatchType, (m.1 \ {∅}).ncard ≤ i := fun m ↦
    (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite m.1)).trans_eq m.2.2
  let col : MatchType → Fin n → Fin (i + 1) := fun m v ↦
    if h : ∃ B : ↥(m.1 \ {∅}), v ∈ B.1 then
      ⟨(blockEquiv m h.choose).1 + 1, by
        have hlt := (blockEquiv m h.choose).2
        have hle := hblock_le m
        omega⟩
    else 0
  have hfiber : ∀ (m : MatchType) (B : ↥(m.1 \ {∅})),
      {v : Fin n | col m v =
        ⟨(blockEquiv m B).1 + 1, by
          have hlt := (blockEquiv m B).2; have hle := hblock_le m; omega⟩} = B.1 := by
    intro m B
    ext v
    simp only [Set.mem_ofPred_eq, col]
    constructor
    · intro hv
      split_ifs at hv with h
      · have hv' : (blockEquiv m h.choose).1 + 1 = (blockEquiv m B).1 + 1 :=
          congrArg Fin.val hv
        have hBeq : h.choose = B := (blockEquiv m).injective (Fin.ext (by omega))
        exact hBeq ▸ h.choose_spec
      · exact absurd (congrArg Fin.val hv) (by simp)
    · intro hvB
      have hex : ∃ B' : ↥(m.1 \ {∅}), v ∈ B'.1 := ⟨B, hvB⟩
      rw [dite_eq_left hex]
      have hchoose : hex.choose = B := by
        by_contra hne
        have hdisj := m.2.1.2 hex.choose.2.1 B.2.1 (Subtype.coe_ne_coe.mpr hne)
        exact Set.disjoint_left.mp hdisj hex.choose_spec hvB
      exact Fin.ext (by simp [hchoose])
  have hrecover : ∀ m : MatchType,
      (Set.range fun c : {c : Fin (i + 1) // c ≠ 0} ↦ {v : Fin n | col m v = c.1}) \ {∅} =
        m.1 \ {∅} := by
    intro m
    ext A
    simp only [Set.mem_sdiff, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟨c, hc0⟩, hAc⟩, hAne⟩
      dsimp only at hAc
      subst hAc
      obtain ⟨v₀, hv₀⟩ := Set.nonempty_iff_ne_empty.mpr hAne
      have hv₀_eq : col m v₀ = c := hv₀
      have hex : ∃ B : ↥(m.1 \ {∅}), v₀ ∈ B.1 := by
        by_contra hno
        have hz : col m v₀ = 0 := dite_eq_right hno
        exact hc0 (hv₀_eq.symm.trans hz)
      let B₀ : ↥(m.1 \ {∅}) := hex.choose
      have hcB : c = ⟨(blockEquiv m B₀).1 + 1, by
          have hlt := (blockEquiv m B₀).2; have hle := hblock_le m; omega⟩ := by
        rw [← hv₀_eq]
        exact dite_eq_left hex
      rw [hcB, hfiber m B₀]
      exact B₀.2
    · rintro ⟨hAm, hAne⟩
      let B : ↥(m.1 \ {∅}) := ⟨A, hAm, hAne⟩
      let cB : Fin (i + 1) := ⟨(blockEquiv m B).1 + 1, by
        have hlt := (blockEquiv m B).2; have hle := hblock_le m; omega⟩
      have hcB0 : cB ≠ 0 := fun h ↦ by simpa [cB] using congrArg Fin.val h
      exact ⟨⟨⟨cB, hcB0⟩, hfiber m B⟩, hAne⟩
  let encode : MatchType → Bool × (Fin n → Fin (i + 1)) :=
    fun m ↦ (decide (∅ ∈ m.1), col m)
  have henc_inj : Function.Injective encode := by
    intro m₁ m₂ hEq
    have hb : (∅ ∈ m₁.1) ↔ (∅ ∈ m₂.1) := by simpa [encode] using congrArg Prod.fst hEq
    have hc : col m₁ = col m₂ := congrArg Prod.snd hEq
    have hdiff : m₁.1 \ {∅} = m₂.1 \ {∅} := by rw [← hrecover m₁, ← hrecover m₂, hc]
    refine Subtype.ext (Set.ext fun A ↦ ?_)
    by_cases hA0 : A = ∅
    · subst hA0; exact hb
    · have hiff : A ∈ m₁.1 \ {∅} ↔ A ∈ m₂.1 \ {∅} := by rw [hdiff]
      simpa [hA0] using hiff
  have : Finite MatchType := Subtype.finite
  calc
    Nat.card MatchType ≤ Nat.card (Bool × (Fin n → Fin (i + 1))) :=
      Nat.card_le_card_of_injective encode henc_inj
    _ = 2 * (i + 1) ^ n := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]

/-- For every $n \in \mathbb{N}$, the number $\mathcal{B}_{\mathrm{M}}(n)$ of distinct matching
polynomials of hypergraphs of order $n$ is at most $(2 (n + 2)^n + 1)^{n + 1}$. -/
theorem polyCount_matching_le (n : ℕ) :
    polyCount matchingPoly n ≤ (2 * (n + 2) ^ n + 1) ^ (n + 1) := by
  classical
  let T := Finset.Icc 1 (n + 1) → Fin (2 * (n + 2) ^ n + 1)
  let fromTuple : T → ℤ[X] := fun t ↦
    ∑ k ∈ (Finset.Icc 1 (n + 1)).attach, Polynomial.monomial k.1 ((t k).1 : ℤ)
  refine (polyCount_le_card_of_exists_preimage fromTuple fun H ↦ ?_).trans_eq ?_
  · have hVfin : V(H.1).Finite := Set.toFinite _
    have hncard : V(H.1).ncard = n := by rw [H.2, Set.ncard_univ, Nat.card_fin]
    refine ⟨fun k ↦ ⟨matchingCount H.1 k.1, Nat.lt_succ_of_le <|
      (matchingCount_le_two_mul_succ_pow H.1 k.1).trans
        (Nat.mul_le_mul_left 2
          (Nat.pow_le_pow_left (Nat.add_le_add_right (Finset.mem_Icc.mp k.2).2 1) n))⟩, ?_⟩
    rw [matchingPoly_evalPoly_of_finite hVfin, hncard,
      ← Finset.sum_attach (Finset.Icc 1 (n + 1))]
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.card_Icc]
    simp

private lemma polyCount_matching_le_quad_exp (n : ℕ) :
    polyCount matchingPoly n ≤ (n + 3) ^ ((n + 2) ^ 2) := by
  have hbase : 2 * (n + 2) ^ n + 1 ≤ (n + 3) ^ (n + 1) := by
    have hpos : 1 ≤ (n + 2) ^ n := Nat.one_le_pow n (n + 2) (by omega)
    calc
      2 * (n + 2) ^ n + 1 ≤ 3 * (n + 2) ^ n := by omega
      _ ≤ (n + 3) * (n + 3) ^ n :=
          Nat.mul_le_mul (by omega : 3 ≤ n + 3) (Nat.pow_le_pow_left (by omega) n)
      _ = (n + 3) ^ (n + 1) := (pow_succ' _ _).symm
  calc
    polyCount matchingPoly n ≤ (2 * (n + 2) ^ n + 1) ^ (n + 1) := polyCount_matching_le n
    _ ≤ ((n + 3) ^ (n + 1)) ^ (n + 1) := Nat.pow_le_pow_left hbase (n + 1)
    _ = (n + 3) ^ ((n + 1) ^ 2) := by rw [← pow_mul, sq]
    _ ≤ (n + 3) ^ ((n + 2) ^ 2) :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left (by omega) 2)

/-- At rank $r = 0$, every isomorphism class of $0$-uniform hypergraphs of order $n$ has a distinct
matching polynomial: $\mathcal{B}_{\mathrm{M}}^0(n) = \mathcal{H}^0(n) = 2$. -/
theorem uniformPolyCount_zero_matching_eq (n : ℕ) :
    uniformPolyCount 0 matchingPoly n = unlabeledUniformCount 0 n := by
  refine uniformPolyCount_zero_eq_of_ne fun hEq ↦ ?_
  have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 1) hEq
  simp only [coeff_matchingPoly, one_ne_zero, ↓reduceIte, matchingCount_one (Set.toFinite _),
    TauCeti.UniformHypergraph.toHypergraph_size, TauCeti.UniformHypergraph.edges_empty,
    Finset.card_empty, TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin,
    Nat.choose_zero_right] at hc
  omega

/-- At rank $r = 0$, the ratio $\mathcal{B}_{\mathrm{M}}^0(n) / \mathcal{H}^0(n)$ is identically
$1$ and does not converge to $0$. -/
theorem not_tendsto_uniformPolyCount_zero_matching_div :
    ¬ Tendsto
      (fun n : ℕ ↦
        (uniformPolyCount 0 matchingPoly n : ℝ) / (unlabeledUniformCount 0 n : ℝ))
      atTop (nhds 0) :=
  not_tendsto_div_zero_of_forall_eq (unlabeledUniformCount_pos 0) uniformPolyCount_zero_matching_eq

/-- At rank $r = 1$, every isomorphism class of $1$-uniform hypergraphs of order $n$ has a distinct
matching polynomial: $\mathcal{B}_{\mathrm{M}}^1(n) = \mathcal{H}^1(n) = n + 1$. -/
theorem uniformPolyCount_one_matching_eq (n : ℕ) :
    uniformPolyCount 1 matchingPoly n = unlabeledUniformCount 1 n := by
  have hle := uniformPolyCount_le_unlabeledUniformCount 1 matchingPoly n
  rw [unlabeledUniformCount_one] at hle ⊢
  let toRange : Fin (n + 1) →
      Set.range (fun H : TauCeti.UniformHypergraph 1 (Fin n) ↦
        matchingPoly.evalPoly H.toHypergraph) :=
    fun m ↦ ⟨matchingPoly.evalPoly (prefixUniformOne n m).toHypergraph,
      prefixUniformOne n m, rfl⟩
  have hinj : Function.Injective toRange := fun m₁ m₂ hEq ↦ by
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 1) (congrArg Subtype.val hEq)
    simp only [toRange, coeff_matchingPoly, one_ne_zero, ↓reduceIte,
      matchingCount_one (Set.toFinite _), TauCeti.UniformHypergraph.toHypergraph_size,
      card_edges_prefixUniformOne] at hc
    exact Fin.ext (Int.ofNat.inj hc)
  let _ : Finite (TauCeti.UniformHypergraph 1 (Fin n)) := finiteUniformHypergraph
  have : Finite (Set.range fun H : TauCeti.UniformHypergraph 1 (Fin n) ↦
      matchingPoly.evalPoly H.toHypergraph) := (Set.finite_range _).to_subtype
  have hge : n + 1 ≤ uniformPolyCount 1 matchingPoly n := by
    rw [uniformPolyCount_def]
    simpa [Nat.card_fin] using Nat.card_le_card_of_injective toRange hinj
  omega

/-- At rank $r = 1$, the ratio $\mathcal{B}_{\mathrm{M}}^1(n) / \mathcal{H}^1(n)$ is identically
$1$ and does not converge to $0$. -/
theorem not_tendsto_uniformPolyCount_one_matching_div :
    ¬ Tendsto
      (fun n : ℕ ↦
        (uniformPolyCount 1 matchingPoly n : ℝ) / (unlabeledUniformCount 1 n : ℝ))
      atTop (nhds 0) :=
  not_tendsto_div_zero_of_forall_eq (unlabeledUniformCount_pos 1) uniformPolyCount_one_matching_eq

/-- The ratio $\mathcal{B}_{\mathrm{M}}(n) / \mathcal{H}(n)$ of distinct order-$n$ matching
polynomials to non-isomorphic hypergraphs of order $n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_polyCount_matching_div :
    Tendsto (fun n : ℕ ↦ (polyCount matchingPoly n : ℝ) / (unlabeledCount n : ℝ))
      atTop (nhds 0) :=
  tendsto_div_unlabeledCount_of_quad_exp (Eventually.of_forall polyCount_matching_le_quad_exp)

/-- For every rank $r \ge 3$, the ratio $\mathcal{B}_{\mathrm{M}}^r(n) / \mathcal{H}^r(n)$ of
distinct order-$n$ $r$-uniform matching polynomials to non-isomorphic $r$-uniform hypergraphs of
order $n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_uniformPolyCount_matching_div {r : ℕ} (hr : 3 ≤ r) :
    Tendsto
      (fun n : ℕ ↦ (uniformPolyCount r matchingPoly n : ℝ) / (unlabeledUniformCount r n : ℝ))
      atTop (nhds 0) :=
  tendsto_div_unlabeledUniformCount_of_quad_exp hr (Eventually.of_forall fun n ↦
    (uniformPolyCount_le_polyCount r matchingPoly n).trans (polyCount_matching_le_quad_exp n))

/-- The matching polynomial $\mathrm{M}(H; X)$ is weakly distinguishing on hypergraphs:
$\lim_{n \to \infty} \mathcal{U}_{\mathrm{M}}(n) / \mathcal{H}(n) = 0$. -/
theorem isWeaklyDistinguishing_matching : IsWeaklyDistinguishing matchingPoly :=
  isWeaklyDistinguishing_of_tendsto_polyCount_div tendsto_polyCount_matching_div

/-- For every rank $r \ge 3$, the matching polynomial $\mathrm{M}(H; X)$ is weakly distinguishing
on $r$-uniform hypergraphs:
$\lim_{n \to \infty} \mathcal{U}_{\mathrm{M}}^r(n) / \mathcal{H}^r(n) = 0$. -/
theorem isUniformWeaklyDistinguishing_matching {r : ℕ} (hr : 3 ≤ r) :
    IsUniformWeaklyDistinguishing r matchingPoly :=
  isUniformWeaklyDistinguishing_of_tendsto_uniformPolyCount_div
    (tendsto_uniformPolyCount_matching_div hr)

end MatchingAsymptotics

/-! ### 6. Intended-Domain Non-Vacuity Witness ($r = 3$, Order $4$) -/

section NonVacuityWitness

/-- The empty $3$-uniform hypergraph on `Fin 4` is $3$-$\chi$-unique across all finite $3$-uniform
hypergraphs. -/
theorem isUniformPUnique_three_chromatic_empty_fin_four :
    IsUniformPUnique 3 chromaticPoly (TauCeti.UniformHypergraph.empty 3 (Fin 4)).toHypergraph := by
  rw [isUniformPUnique_toHypergraph_iff]
  intro m G heq
  let E₄ := TauCeti.UniformHypergraph.empty 3 (Fin 4)
  have hcard_ge_two : ∀ {n : ℕ} (F : TauCeti.UniformHypergraph 3 (Fin n))
      (e : Set (Fin n)), e ∈ E(F.toHypergraph) → 2 ≤ e.ncard := by
    intro n F e he
    rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at he
    obtain ⟨f, hf, rfl⟩ := he
    rw [Set.ncard_coe_finset, F.edge_card f hf]
    decide
  have hdegG : (chromaticPoly.evalUniform G).natDegree = m := by
    rw [HypergraphPolynomial.evalUniform_def,
      natDegree_chromaticPoly (Set.toFinite _) (hcard_ge_two G),
      G.toHypergraph_vertexSet, Set.ncard_univ, Nat.card_fin]
  have hdegE : (chromaticPoly.evalUniform E₄).natDegree = 4 := by
    rw [HypergraphPolynomial.evalUniform_def,
      natDegree_chromaticPoly (Set.toFinite _) (hcard_ge_two E₄),
      E₄.toHypergraph_vertexSet, Set.ncard_univ, Nat.card_fin]
  have hm4 : m = 4 := by rw [← hdegG, heq, hdegE]
  subst hm4
  have hev := congrArg (fun p : ℤ[X] ↦ p.eval ((1 : ℕ) : ℤ)) heq
  simp only [HypergraphPolynomial.evalUniform_def, eval_chromaticPoly_natCast (Set.toFinite _) 1,
    chromaticCount_uniform_eq_card_filter] at hev
  have hcE : #(Finset.univ.filter fun c : Fin 4 → Fin 1 ↦
      ∀ e ∈ E₄.edges, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v) = 1 := by
    rw [show E₄.edges = ∅ from TauCeti.UniformHypergraph.edges_empty]
    decide
  have hG_emp : G.edges = ∅ := by
    by_contra hne
    obtain ⟨f, hf⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hcG : #(Finset.univ.filter fun c : Fin 4 → Fin 1 ↦
        ∀ e ∈ G.edges, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v) = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _ hall
      obtain ⟨u, -, v, -, hne_col⟩ := hall f hf
      exact hne_col (Subsingleton.elim (c u) (c v))
    rw [hcE, hcG] at hev
    omega
  have hGE : G = E₄ := TauCeti.UniformHypergraph.ext
    (hG_emp.trans TauCeti.UniformHypergraph.edges_empty.symm)
  rw [hGE]
  exact TauCeti.UniformHypergraph.isIso_refl E₄

/-- Joint $3$-uniform weak-distinguishing witness across $\chi$, $\mathrm{Ind}$, and $\mathrm{M}$,
paired with order-$4$ non-vacuity $0 < \mathcal{U}_\chi^3(4) \le \mathcal{H}^3(4)$. -/
theorem uniformThreeWeaklyDistinguishing_and_orderFour_witness :
    IsUniformWeaklyDistinguishing 3 chromaticPoly ∧
    IsUniformWeaklyDistinguishing 3 independencePoly ∧
    IsUniformWeaklyDistinguishing 3 matchingPoly ∧
    0 < uniformUniqueCount 3 chromaticPoly 4 ∧
    uniformUniqueCount 3 chromaticPoly 4 ≤ unlabeledUniformCount 3 4 := by
  refine ⟨isUniformWeaklyDistinguishing_chromatic (by decide),
    isUniformWeaklyDistinguishing_independence (by decide),
    isUniformWeaklyDistinguishing_matching (by decide), ?_,
    (uniformUniqueCount_le_uniformPolyCount 3 chromaticPoly 4).trans
      (uniformPolyCount_le_unlabeledUniformCount 3 chromaticPoly 4)⟩
  rw [uniformUniqueCount_def]
  have : Nonempty {C : Quotient (uniformIsoSetoid 3 4) //
      IsClassUniformPUnique 3 chromaticPoly C} :=
    ⟨⟨Quotient.mk _ (TauCeti.UniformHypergraph.empty 3 (Fin 4)),
      isUniformPUnique_three_chromatic_empty_fin_four⟩⟩
  let _ : Finite (TauCeti.UniformHypergraph 3 (Fin 4)) := finiteUniformHypergraph
  have : Finite (Quotient (uniformIsoSetoid 3 4)) :=
    Finite.of_surjective _ Quotient.mk_surjective
  have : Finite {C : Quotient (uniformIsoSetoid 3 4) //
      IsClassUniformPUnique 3 chromaticPoly C} := Subtype.finite
  exact Nat.card_pos

end NonVacuityWitness

end Papers.arxiv_1712_07357
