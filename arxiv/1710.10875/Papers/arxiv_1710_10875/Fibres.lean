module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snehal Shekatkar, Tian An Wong, "Shifts of
   the prime divisor function of Alladi and Erd\H{o}s", arXiv:1710.10875,
   https://arxiv.org/abs/1710.10875. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.PrimeDivisorSum
public import Papers.arxiv_1710_10875.Defs

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.MaxPrimeFac
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.SmoothNumbers
import Papers.arxiv_1710_10875.SmoothFibreBounds

/-!
# Prime-Divisor Sum Fibres: Refutation and Sharp Repairs of Theorem 1.2 / Theorem 3.11

This module formalizes Section 3 (Theorem 3.11, also stated as Theorem 1.2) and the concluding
remark of Shekatkar and Wong, *Shifts of the prime divisor function of Alladi and Erdős*
(`arXiv:1710.10875v1`), entirely under standard Lean axioms, building on the elementary
smooth-number, Mertens, and prime-counting bounds in
`Papers/arxiv_1710_10875/SmoothFibreBounds.lean`.

The literal statement of Theorem 1.2 / Theorem 3.11 (`\label{EGPS}`) claims that for any fixed
function $\varepsilon(x) \to 0$ and any set $\mathscr{A}$ of at most $x^{1/2 + \varepsilon(x)}$
positive integers, $\#\{n \le x : B(n) \in \mathscr{A}\} = o_\varepsilon(x)$ uniformly in
$\mathscr{A}$. We prove that this literal claim is false for *every* $\varepsilon(x) \to 0$:
taking $\mathscr{A}(x) = [1, \lfloor x^{1/2 + \min(0, \varepsilon(x))} \rfloor]$, the preimage of
$\mathscr{A}(x)$ under $B$ (and likewise under $B_a$ for any fixed $a \in \mathbb{Z}$) contains
at least $\frac{1}{4} x$ integers $n \le x$ for all sufficiently large $x$, because the
$x^{1/2 + o(1)}$-smooth integers have positive lower density $1 - \log 2 \approx 0.3069$ while
their average value of $B(n)$ is $O(x^{1/2} / \log x)$.

We then prove two sharp repaired theorems for both $B$ and $B_a$ ($a \in \mathbb{Z}$):
1. Restricting to large values $B(n) > \sqrt{x}$ (or $B_a(n) > \sqrt{x}$), the fibre count is
   $o_\varepsilon(x)$ uniformly over all sets of size at most $x^{1/2 + \varepsilon(x)}$.
2. For subpolynomial sets $|\mathscr{A}| \le x^{\delta(x)}$ with $\delta(x) \to 0$, the full
   fibre count $\#\{n \le x : B(n) \in \mathscr{A}\}$ (and for $B_a$) is $o_\delta(x)$ uniformly
   in $\mathscr{A}$, proved via `smoothNumbersUpTo_card_le_div_log`.

## Main declarations

* `Papers.arxiv_1710_10875.LiteralEGPSFibreClaim`,
  `Papers.arxiv_1710_10875.LiteralEGPSFibreClaimStrict`,
  `Papers.arxiv_1710_10875.LiteralEGPSFibreClaimStrict_def`: faithful statements (including
  strictly positive antitone $\varepsilon$ and nonempty $\mathscr{A} \subseteq [1, x]$) of literal
  Theorem 3.11 (restated in the introduction as Theorem 1.2).
* `Papers.arxiv_1710_10875.exists_counterexample_family_theorem_3_11`,
  `Papers.arxiv_1710_10875.exists_counterexample_family_shifted_theorem_3_11`: explicit
  counterexample families achieving density $\ge 1/4$ for every $\varepsilon(x) \to 0$.
* `Papers.arxiv_1710_10875.not_theorem_3_11_EGPS`,
  `Papers.arxiv_1710_10875.not_theorem_3_11_EGPS_of_pos_eps`,
  `Papers.arxiv_1710_10875.not_theorem_3_11_EGPS_strict`: refutations of literal
  Theorem 3.11 (and its introduction restatement, Theorem 1.2).
* `Papers.arxiv_1710_10875.theorem_3_11_EGPS_hypotheses_nonvacuous`: joint non-vacuity witness
  for the standing hypotheses.
* `Papers.arxiv_1710_10875.card_sumPrimeFactors_mem_gt_sqrt_isLittleO`,
  `Papers.arxiv_1710_10875.card_sumPrimeFactors_mem_of_gt_sqrt_isLittleO`,
  `Papers.arxiv_1710_10875.card_shiftedSumPrimeFactors_mem_gt_sqrt_isLittleO`,
  `Papers.arxiv_1710_10875.card_shiftedSumPrimeFactors_mem_of_gt_sqrt_isLittleO`:
  Repaired Theorem 3.11(a) for $B$ and $B_a$.
* `Papers.arxiv_1710_10875.card_sumPrimeFactors_mem_subpoly_isLittleO`,
  `Papers.arxiv_1710_10875.card_shiftedSumPrimeFactors_mem_subpoly_isLittleO`:
  Repaired Theorem 3.11(b) for $B$ and $B_a$.
* `Papers.arxiv_1710_10875.shiftedSumPrimeFactors_five_gt_sum_properDivisors`,
  `Papers.arxiv_1710_10875.shiftedSumPrimeFactors_four_gt_sum_properDivisors`: failure of
  $B_a(n) \le s(n)$ (concluding remark).

## Source correspondence

* Section 3, Theorem 3.11 & Section 1, Theorem 1.2 (`AlladiErdos.tex`):
  `LiteralEGPSFibreClaim`, `LiteralEGPSFibreClaimStrict`, `LiteralEGPSFibreClaimStrict_def`,
  `exists_counterexample_family_theorem_3_11`,
  `exists_counterexample_family_shifted_theorem_3_11`, `not_theorem_3_11_EGPS`,
  `not_theorem_3_11_EGPS_of_pos_eps`, `not_theorem_3_11_EGPS_strict`,
  `theorem_3_11_EGPS_hypotheses_nonvacuous`,
  `card_sumPrimeFactors_mem_gt_sqrt_isLittleO`, `card_sumPrimeFactors_mem_subpoly_isLittleO`.
* Section 3, concluding remark (`AlladiErdos.tex`):
  `card_shiftedSumPrimeFactors_mem_gt_sqrt_isLittleO`,
  `card_shiftedSumPrimeFactors_mem_subpoly_isLittleO`,
  `shiftedSumPrimeFactors_five_gt_sum_properDivisors`,
  `shiftedSumPrimeFactors_four_gt_sum_properDivisors`.
-/

public section

open ArithmeticFunction Finset Filter
open scoped BigOperators Topology

namespace Papers.arxiv_1710_10875

/-! ### Disproof of Literal Theorem 1.2 / Theorem 3.11 -/

section Disproof

/-- Faithful statement of literal Theorem 1.2 / Theorem 3.11: for every function $\varepsilon(x)$
tending to $0$ as $x \to \infty$, we have $\#\{n \le x : B(n) \in \mathscr{A}\} = o_\varepsilon(x)$
uniformly over all finite sets $\mathscr{A}$ of positive integers of cardinality at most
$x^{1/2 + \varepsilon(x)}$. -/
@[expose] def LiteralEGPSFibreClaim : Prop :=
  ∀ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) →
    ∀ c : ℝ, 0 < c → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ 𝒜 : Finset ℕ, (∀ m ∈ 𝒜, 1 ≤ m) → (𝒜.card : ℝ) ≤ x ^ (1 / 2 + ε x) →
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ sumPrimeFactors n ∈ 𝒜)).card : ℝ) ≤ c * x

/-- Definitional unfolding of `LiteralEGPSFibreClaim`. -/
theorem LiteralEGPSFibreClaim_def :
    LiteralEGPSFibreClaim =
      (∀ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) →
        ∀ c : ℝ, 0 < c → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
          ∀ 𝒜 : Finset ℕ, (∀ m ∈ 𝒜, 1 ≤ m) → (𝒜.card : ℝ) ≤ x ^ (1 / 2 + ε x) →
            (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ sumPrimeFactors n ∈ 𝒜)).card : ℝ) ≤ c * x) :=
  rfl

private lemma counterexample_family_lower_bound {ε : ℝ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ x : ℝ in atTop,
      (13 / 50 : ℝ) * x ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n ↦ sumPrimeFactors n ∈ Finset.Icc 1 ⌊x ^ (1 / 2 + min 0 (ε x))⌋₊)).card : ℝ) := by
  let α : ℝ → ℝ := fun x ↦ 1 / 2 + min 0 (ε x)
  let y : ℝ → ℝ := fun x ↦ x ^ (α x)
  have hα_lim : Tendsto α atTop (𝓝 (1 / 2 : ℝ)) := by
    have hmin : Tendsto (fun x ↦ min (0 : ℝ) (ε x)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (0 : ℝ))).min hε
    simpa [α] using tendsto_const_nhds.add hmin
  have hα_ge : ∀ᶠ x : ℝ in atTop, (1 / 3 : ℝ) ≤ α x := by
    have hmem : Set.Ici (1 / 3 : ℝ) ∈ 𝓝 (1 / 2 : ℝ) :=
      Ici_mem_nhds (by norm_num : (1 / 3 : ℝ) < 1 / 2)
    exact hα_lim.eventually (mem_of_superset hmem (fun _ h ↦ h))
  have hα_le : ∀ x : ℝ, α x ≤ 1 / 2 := fun x ↦ by
    have : min (0 : ℝ) (ε x) ≤ 0 := min_le_left _ _
    dsimp [α]; linarith
  have hy_top : Tendsto y atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3))
    filter_upwards [eventually_ge_atTop (1 : ℝ), hα_ge] with x hx hα
    exact Real.rpow_le_rpow_of_exponent_le hx hα
  have hmert_lim :
      Tendsto (fun x ↦ EulerProduct.mertensSecondSum x - EulerProduct.mertensSecondSum (y x))
        atTop (𝓝 (Real.log 2)) := by
    have h1 := EulerProduct.tendsto_mertensSecondSum_sub_log_log
    have h2 := h1.comp hy_top
    have hdiff : Tendsto
        (fun x ↦ (EulerProduct.mertensSecondSum x - Real.log (Real.log x)) -
          (EulerProduct.mertensSecondSum (y x) - Real.log (Real.log (y x))))
        atTop (𝓝 0) := by
      simpa using h1.sub h2
    have hlog_diff : Tendsto (fun x ↦ -Real.log (α x)) atTop (𝓝 (Real.log 2)) := by
      have hc : Tendsto (fun x ↦ -Real.log (α x)) atTop (𝓝 (-Real.log (1 / 2 : ℝ))) :=
        ((Real.continuousAt_log (by norm_num : (1 / 2 : ℝ) ≠ 0)).tendsto.comp hα_lim).neg
      simpa [Real.log_inv] using hc
    have hsum := hdiff.add hlog_diff
    simp only [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ), hα_ge] with x hx hα
    have hα_pos : 0 < α x := by linarith
    have hlogx_pos : 0 < Real.log x := Real.log_pos hx
    have hlogy : Real.log (y x) = α x * Real.log x := Real.log_rpow (by linarith) (α x)
    have hloglogy : Real.log (Real.log (y x)) = Real.log (α x) + Real.log (Real.log x) := by
      rw [hlogy, Real.log_mul hα_pos.ne' hlogx_pos.ne']
    linarith
  have hmert_ev : ∀ᶠ x : ℝ in atTop,
      EulerProduct.mertensSecondSum x - EulerProduct.mertensSecondSum (y x) ≤
        Real.log 2 + 1 / 100 :=
    hmert_lim.eventually (ge_mem_nhds (by linarith))
  have hmarkov_ev : ∀ᶠ x : ℝ in atTop,
      2 * (Nat.primeCounting ⌊y x⌋₊ : ℝ) / (⌊y x⌋₊ : ℝ) ≤ 1 / 100 := by
    have hlim : Tendsto (fun x ↦ 2 * ((Nat.primeCounting ⌊y x⌋₊ : ℝ) / (⌊y x⌋₊ : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_primeCounting_div_floor_zero.comp hy_top).const_mul 2
    filter_upwards [hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))] with x hx
    rwa [← mul_div_assoc] at hx
  filter_upwards [eventually_ge_atTop (200 : ℝ), hy_top.eventually_ge_atTop 2, hα_ge,
    hmert_ev, hmarkov_ev] with x hx hy2 hα hmert hmarkov
  set N := ⌊x⌋₊
  set Y := ⌊y x⌋₊
  set S := Nat.smoothNumbersUpTo N (Y + 1)
  have hx_nonneg : 0 ≤ x := by linarith
  have hyx : y x ≤ x := by
    have h1 : y x ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (hα_le x)
    have h2 : x ^ (1 / 2 : ℝ) ≤ x ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    simpa using h1.trans h2
  have hsub : S.erase 1 ⊆
      (Finset.Icc 1 N).filter (fun n ↦ sumPrimeFactors n ∈ Finset.Icc 1 Y) ∪
        S.filter (fun n ↦ Y < sumPrimeFactors n) := by
    intro n hn
    simp only [S, mem_erase, Nat.mem_smoothNumbersUpTo, mem_union, mem_filter, mem_Icc] at hn ⊢
    rcases hn with ⟨hn1, hnN, hsm⟩
    have hn0 : n ≠ 0 := Nat.ne_zero_of_mem_smoothNumbers hsm
    have hn2 : 2 ≤ n := by omega
    by_cases hle : sumPrimeFactors n ≤ Y
    · exact Or.inl ⟨⟨by omega, hnN⟩, ArithmeticFunction.sumPrimeFactors_pos_of_two_le hn2, hle⟩
    · exact Or.inr ⟨⟨hnN, hsm⟩, by omega⟩
  have hcard_union : (S.card : ℝ) - 1 ≤
      (((Finset.Icc 1 N).filter (fun n ↦ sumPrimeFactors n ∈ Finset.Icc 1 Y)).card : ℝ) +
        ((S.filter (fun n ↦ Y < sumPrimeFactors n)).card : ℝ) := by
    have h1 : S.card ≤ (S.erase 1).card + 1 := by
      by_cases h1mem : 1 ∈ S
      · rw [Finset.card_erase_of_mem h1mem]
        have : 1 ≤ S.card := Finset.card_pos.mpr ⟨1, h1mem⟩
        omega
      · rw [Finset.erase_eq_of_notMem h1mem]
        omega
    have h2 : (S.erase 1).card ≤
        ((Finset.Icc 1 N).filter (fun n ↦ sumPrimeFactors n ∈ Finset.Icc 1 Y)).card +
          (S.filter (fun n ↦ Y < sumPrimeFactors n)).card :=
      (card_le_card hsub).trans (card_union_le _ _)
    have h3 : S.card ≤
        ((Finset.Icc 1 N).filter (fun n ↦ sumPrimeFactors n ∈ Finset.Icc 1 Y)).card +
          (S.filter (fun n ↦ Y < sumPrimeFactors n)).card + 1 := by omega
    have hcast : (S.card : ℝ) ≤
        (((Finset.Icc 1 N).filter (fun n ↦ sumPrimeFactors n ∈ Finset.Icc 1 Y)).card : ℝ) +
          ((S.filter (fun n ↦ Y < sumPrimeFactors n)).card : ℝ) + 1 := by exact_mod_cast h3
    linarith
  have hS_eq : (S.card : ℝ) = (N : ℝ) - ((Nat.roughNumbersUpTo N (Y + 1)).card : ℝ) := by
    have hsum := Nat.smoothNumbersUpTo_card_add_roughNumbersUpTo_card N (Y + 1)
    have hcast : (S.card : ℝ) + ((Nat.roughNumbersUpTo N (Y + 1)).card : ℝ) = (N : ℝ) := by
      exact_mod_cast hsum
    linarith
  have hN_ge : x - 1 < (N : ℝ) := Nat.sub_one_lt_floor x
  have hrough : ((Nat.roughNumbersUpTo N (Y + 1)).card : ℝ) ≤ (Real.log 2 + 1 / 100) * x := by
    have h1 := card_roughNumbersUpTo_le_mertens x (y x) hx_nonneg hyx
    have h2 : x * (EulerProduct.mertensSecondSum x - EulerProduct.mertensSecondSum (y x)) ≤
        x * (Real.log 2 + 1 / 100) := mul_le_mul_of_nonneg_left hmert hx_nonneg
    linarith
  have hmark : ((S.filter (fun n ↦ Y < sumPrimeFactors n)).card : ℝ) ≤ (1 / 100) * x := by
    have h1 := card_smooth_filter_lt_sumPrimeFactors_le x (y x) hx_nonneg hy2
    have h2 : 2 * x * (Nat.primeCounting Y : ℝ) / (Y : ℝ) =
        x * (2 * (Nat.primeCounting Y : ℝ) / (Y : ℝ)) := by ring
    have h3 : x * (2 * (Nat.primeCounting Y : ℝ) / (Y : ℝ)) ≤ x * (1 / 100) :=
      mul_le_mul_of_nonneg_left hmarkov hx_nonneg
    linarith
  have hlog2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  nlinarith

/-- Universal counterexample family to literal Theorem 1.2 / Theorem 3.11 for $B(n)$:
for *every* $\varepsilon(x) \to 0$, the interval
$\mathscr{A}(x) = [1, \lfloor x^{1/2 + \min(0, \varepsilon(x))} \rfloor]$ satisfies all hypotheses
for $x \ge 1$, yet its $B$-preimage in $[1, x]$ has size at least $\frac{1}{4} x$ eventually. -/
theorem exists_counterexample_family_theorem_3_11 {ε : ℝ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    let 𝒜 : ℝ → Finset ℕ := fun x ↦ Finset.Icc 1 ⌊x ^ (1 / 2 + min 0 (ε x))⌋₊
    (∀ x : ℝ, 1 ≤ x → ∀ m ∈ 𝒜 x, 1 ≤ m) ∧
    (∀ x : ℝ, 1 ≤ x → ((𝒜 x).card : ℝ) ≤ x ^ (1 / 2 + ε x)) ∧
    (∀ᶠ x : ℝ in atTop,
      (1 / 4 : ℝ) * x ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ sumPrimeFactors n ∈ 𝒜 x)).card : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x _ m hm
    exact (mem_Icc.mp hm).1
  · intro x hx
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
    have hnonneg : 0 ≤ x ^ (1 / 2 + min 0 (ε x)) := Real.rpow_nonneg (by linarith) _
    calc
      (⌊x ^ (1 / 2 + min 0 (ε x))⌋₊ : ℝ) ≤ x ^ (1 / 2 + min 0 (ε x)) := Nat.floor_le hnonneg
      _ ≤ x ^ (1 / 2 + ε x) :=
        Real.rpow_le_rpow_of_exponent_le hx (by linarith [min_le_right (0 : ℝ) (ε x)])
  · filter_upwards [counterexample_family_lower_bound hε,
      eventually_ge_atTop (0 : ℝ)] with x hx hx0
    linarith

/-- Universal counterexample family to the shifted version of literal Theorem 3.11 for $B_a(n)$
and any fixed shift $a \in \mathbb{Z}$. -/
theorem exists_counterexample_family_shifted_theorem_3_11 (a : ℤ) {ε : ℝ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) :
    let 𝒜 : ℝ → Finset ℤ :=
      fun x ↦ (Finset.Icc 1 ⌊x ^ (1 / 2 + min 0 (ε x))⌋₊).image Int.ofNat
    (∀ x : ℝ, 1 ≤ x → ∀ m ∈ 𝒜 x, (1 : ℤ) ≤ m) ∧
    (∀ x : ℝ, 1 ≤ x → ((𝒜 x).card : ℝ) ≤ x ^ (1 / 2 + ε x)) ∧
    (∀ᶠ x : ℝ in atTop,
      (1 / 4 : ℝ) * x ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ shiftedSumPrimeFactors a n ∈ 𝒜 x)).card : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x _ m hm
    simp only [mem_image, mem_Icc] at hm
    rcases hm with ⟨k, ⟨hk1, _⟩, rfl⟩
    exact Int.ofNat_le.mpr hk1
  · intro x hx
    have hcard : ((Finset.Icc 1 ⌊x ^ (1 / 2 + min 0 (ε x))⌋₊).image Int.ofNat).card ≤
        ⌊x ^ (1 / 2 + min 0 (ε x))⌋₊ := by
      calc
        ((Finset.Icc 1 ⌊x ^ (1 / 2 + min 0 (ε x))⌋₊).image Int.ofNat).card
          ≤ (Finset.Icc 1 ⌊x ^ (1 / 2 + min 0 (ε x))⌋₊).card := card_image_le
        _ = ⌊x ^ (1 / 2 + min 0 (ε x))⌋₊ := by simp
    have hnonneg : 0 ≤ x ^ (1 / 2 + min 0 (ε x)) := Real.rpow_nonneg (by linarith) _
    calc
      (((Finset.Icc 1 ⌊x ^ (1 / 2 + min 0 (ε x))⌋₊).image Int.ofNat).card : ℝ)
        ≤ (⌊x ^ (1 / 2 + min 0 (ε x))⌋₊ : ℝ) := by exact_mod_cast hcard
      _ ≤ x ^ (1 / 2 + min 0 (ε x)) := Nat.floor_le hnonneg
      _ ≤ x ^ (1 / 2 + ε x) :=
        Real.rpow_le_rpow_of_exponent_le hx (by linarith [min_le_right (0 : ℝ) (ε x)])
  · have hpi_ev : ∀ᶠ x : ℝ in atTop,
        (Nat.primeCounting ⌊x⌋₊ : ℝ) / x ≤ 1 / 100 :=
      tendsto_primeCounting_div_self_zero.eventually (ge_mem_nhds (by norm_num))
    filter_upwards [counterexample_family_lower_bound hε, hpi_ev,
      eventually_gt_atTop (0 : ℝ)] with x hlow hpi hx0
    set 𝒜nat := Finset.Icc 1 ⌊x ^ (1 / 2 + min 0 (ε x))⌋₊
    set 𝒜int := 𝒜nat.image Int.ofNat
    have heq : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ sumPrimeFactors n ∈ 𝒜nat) =
        (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ (sumPrimeFactors n : ℤ) ∈ 𝒜int) := by
      ext n
      simp only [mem_filter, 𝒜int, mem_image]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨h1, sumPrimeFactors n, h2, rfl⟩
      · intro ⟨h1, k, hk, heq⟩
        have : k = sumPrimeFactors n := Int.ofNat.inj heq
        exact ⟨h1, this ▸ hk⟩
    have hbridge := card_filter_unshifted_le_shifted_add_primeCounting a ⌊x⌋₊ (· ∈ 𝒜int)
    rw [← heq] at hbridge
    have hcast :
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ sumPrimeFactors n ∈ 𝒜nat)).card : ℝ) ≤
          (((Finset.Icc 1 ⌊x⌋₊).filter
            (fun n ↦ shiftedSumPrimeFactors a n ∈ 𝒜int)).card : ℝ) +
            (Nat.primeCounting ⌊x⌋₊ : ℝ) := by exact_mod_cast hbridge
    have hpi_mul : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1 / 100) * x := by
      rwa [div_le_iff₀ hx0] at hpi
    linarith

/-- Refutation of literal Theorem 1.2 / Theorem 3.11 under strictly positive $\varepsilon(x) > 0$:
even for $\varepsilon(x) = 1 / \log(x + 2)$, the uniform $o_\varepsilon(x)$ bound fails. -/
theorem not_theorem_3_11_EGPS_of_pos_eps :
    let ε : ℝ → ℝ := fun x ↦ 1 / Real.log (x + 2)
    Tendsto ε atTop (𝓝 0) ∧ (∀ x : ℝ, 0 ≤ x → 0 < ε x) ∧
    ¬ (∀ c : ℝ, 0 < c → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
        ∀ 𝒜 : Finset ℕ, (∀ m ∈ 𝒜, 1 ≤ m) → (𝒜.card : ℝ) ≤ x ^ (1 / 2 + ε x) →
          (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ sumPrimeFactors n ∈ 𝒜)).card : ℝ) ≤ c * x) := by
  let ε : ℝ → ℝ := fun x ↦ 1 / Real.log (x + 2)
  have hlog_top : Tendsto (fun x : ℝ ↦ Real.log (x + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 2 tendsto_id)
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog_top
  refine ⟨hε_lim, ?_, ?_⟩
  · intro x hx
    exact one_div_pos.mpr (Real.log_pos (by linarith))
  · intro hclaim
    rcases hclaim (1 / 5) (by norm_num) with ⟨X, hX⟩
    rcases exists_counterexample_family_theorem_3_11 hε_lim with ⟨hpos, hcard, hlow⟩
    rw [Filter.eventually_atTop] at hlow
    rcases hlow with ⟨X', hX'⟩
    set x := max (max X X') 1
    have hxX : X ≤ x := (le_max_left X X').trans (le_max_left _ _)
    have hxX' : X' ≤ x := (le_max_right X X').trans (le_max_left _ _)
    have hx1 : 1 ≤ x := le_max_right _ _
    have hupper := hX x hxX _ (hpos x hx1) (hcard x hx1)
    have hlower := hX' x hxX'
    linarith

/-- Refutation of literal Theorem 3.11 (and its introduction restatement, Theorem 1.2):
`LiteralEGPSFibreClaim` is false under standard Lean axioms. -/
theorem not_theorem_3_11_EGPS : ¬ LiteralEGPSFibreClaim := by
  intro h
  rcases not_theorem_3_11_EGPS_of_pos_eps with ⟨hε_lim, _, hnot⟩
  exact hnot (h _ hε_lim)

/-- Strengthened literal Theorem 1.2 / Theorem 3.11 (`\label{EGPS}`) restricting further
to strictly positive antitone `ε(x)` on `[0, ∞)` and nonempty subsets `𝒜 ⊆ [1, x]`. -/
@[expose] def LiteralEGPSFibreClaimStrict : Prop :=
  ∀ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) →
    (∀ x : ℝ, 0 ≤ x → 0 < ε x) → AntitoneOn ε (Set.Ici 0) →
      ∀ c : ℝ, 0 < c → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
        ∀ 𝒜 : Finset ℕ, 𝒜.Nonempty → (∀ m ∈ 𝒜, 1 ≤ m ∧ (m : ℝ) ≤ x) →
          (𝒜.card : ℝ) ≤ x ^ (1 / 2 + ε x) →
            (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ sumPrimeFactors n ∈ 𝒜)).card : ℝ) ≤ c * x

/-- Definitional unfolding of `LiteralEGPSFibreClaimStrict`. -/
theorem LiteralEGPSFibreClaimStrict_def :
    LiteralEGPSFibreClaimStrict =
      (∀ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) →
        (∀ x : ℝ, 0 ≤ x → 0 < ε x) → AntitoneOn ε (Set.Ici 0) →
          ∀ c : ℝ, 0 < c → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
            ∀ 𝒜 : Finset ℕ, 𝒜.Nonempty → (∀ m ∈ 𝒜, 1 ≤ m ∧ (m : ℝ) ≤ x) →
              (𝒜.card : ℝ) ≤ x ^ (1 / 2 + ε x) →
                (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ sumPrimeFactors n ∈ 𝒜)).card : ℝ) ≤
                  c * x) :=
  rfl

/-- Refutation of `LiteralEGPSFibreClaimStrict`: even when `ε(x) = 1 / log(x + 2)` is
strictly positive and antitone on `[0, ∞)` and `𝒜(x) = [1, ⌊√x⌋]` is nonempty in `[1, x]`,
the uniform `o_ε(x)` fibre bound fails. -/
theorem not_theorem_3_11_EGPS_strict : ¬ LiteralEGPSFibreClaimStrict := by
  intro hclaim
  let ε : ℝ → ℝ := fun x ↦ 1 / Real.log (x + 2)
  have hlog_top : Tendsto (fun x : ℝ ↦ Real.log (x + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 2 tendsto_id)
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog_top
  have hε_pos : ∀ x : ℝ, 0 ≤ x → 0 < ε x := fun x hx ↦
    one_div_pos.mpr (Real.log_pos (by linarith))
  have hε_anti : AntitoneOn ε (Set.Ici 0) := by
    intro x₁ hx₁ x₂ hx₂ hle
    have hx₁_pos : 0 < x₁ + 2 := by linarith [Set.mem_Ici.mp hx₁]
    have hlog₁ : 0 < Real.log (x₁ + 2) := Real.log_pos (by linarith [Set.mem_Ici.mp hx₁])
    exact one_div_le_one_div_of_le hlog₁ (Real.log_le_log hx₁_pos (by linarith))
  rcases hclaim ε hε_lim hε_pos hε_anti (1 / 5) (by norm_num) with ⟨X, hX⟩
  rcases exists_counterexample_family_theorem_3_11 hε_lim with ⟨hpos, hcard, hlow⟩
  rw [Filter.eventually_atTop] at hlow
  rcases hlow with ⟨X', hX'⟩
  set x := max (max X X') 1
  have hxX : X ≤ x := (le_max_left X X').trans (le_max_left _ _)
  have hxX' : X' ≤ x := (le_max_right X X').trans (le_max_left _ _)
  have hx1 : 1 ≤ x := le_max_right _ _
  have hx0 : 0 ≤ x := by linarith
  have hmin0 : min 0 (ε x) = 0 := min_eq_left (hε_pos x hx0).le
  let 𝒜 : Finset ℕ := Finset.Icc 1 ⌊x ^ (1 / 2 + min 0 (ε x))⌋₊
  have h𝒜_ne : 𝒜.Nonempty := by
    refine ⟨1, mem_Icc.mpr ⟨le_rfl, Nat.le_floor ?_⟩⟩
    simpa [hmin0] using Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h𝒜_mem : ∀ m ∈ 𝒜, 1 ≤ m ∧ (m : ℝ) ≤ x := by
    intro m hm
    refine ⟨hpos x hx1 m hm, ?_⟩
    have hm_le : (m : ℝ) ≤ (⌊x ^ (1 / 2 + min 0 (ε x))⌋₊ : ℝ) :=
      Nat.cast_le.mpr (mem_Icc.mp hm).2
    have hfl_le : (⌊x ^ (1 / 2 + min 0 (ε x))⌋₊ : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
      simpa [hmin0] using Nat.floor_le (Real.rpow_nonneg hx0 (1 / 2))
    have hpow_le : x ^ (1 / 2 : ℝ) ≤ x := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    linarith
  have hupper := hX x hxX 𝒜 h𝒜_ne h𝒜_mem (hcard x hx1)
  have hlower := hX' x hxX'
  linarith

/-- Non-vacuity of the standing hypotheses of literal Theorem 1.2 / Theorem 3.11:
there exist $\varepsilon(x) \to 0$ (with $\varepsilon(x) > 0$) and nonempty finite sets
$\mathscr{A}(x)$ of positive integers satisfying $|\mathscr{A}(x)| \le x^{1/2 + \varepsilon(x)}$
jointly for all $x \ge 1$. -/
theorem theorem_3_11_EGPS_hypotheses_nonvacuous :
    ∃ (ε : ℝ → ℝ) (𝒜 : ℝ → Finset ℕ),
      Tendsto ε atTop (𝓝 0) ∧
      (∀ x : ℝ, 1 ≤ x → 0 < ε x) ∧
      (∀ x : ℝ, 1 ≤ x → (𝒜 x).Nonempty) ∧
      (∀ x : ℝ, 1 ≤ x → ∀ m ∈ 𝒜 x, 1 ≤ m) ∧
      (∀ x : ℝ, 1 ≤ x → ((𝒜 x).card : ℝ) ≤ x ^ (1 / 2 + ε x)) := by
  refine ⟨fun x ↦ 1 / Real.log (x + 2), fun x ↦ Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ)⌋₊,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 2 tendsto_id))
  · intro x hx
    exact one_div_pos.mpr (Real.log_pos (by linarith))
  · intro x hx
    refine ⟨1, mem_Icc.mpr ⟨le_rfl, Nat.le_floor ?_⟩⟩
    simpa using Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 2)
  · intro x _ m hm
    exact (mem_Icc.mp hm).1
  · intro x hx
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
    have hε_pos : 0 < 1 / Real.log (x + 2) := one_div_pos.mpr (Real.log_pos (by linarith))
    calc
      (⌊x ^ (1 / 2 : ℝ)⌋₊ : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
        Nat.floor_le (Real.rpow_nonneg (by linarith) _)
      _ ≤ x ^ (1 / 2 + 1 / Real.log (x + 2)) :=
        Real.rpow_le_rpow_of_exponent_le hx (by linarith)

end Disproof

/-! ### Repaired Theorem 3.11(a): Restriction to Large Values $B(n) > \sqrt{x}$ -/

section RepairedLargeValues

private lemma tendsto_log_div_self_zero :
    Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

/-- Repaired Theorem 3.11(a) for $B(n)$: for any $\varepsilon(x) \to 0$, the count of integers
$n \le x$ with $B(n) > \sqrt{x}$ and $B(n) \in \mathscr{A}$ is $o_\varepsilon(x)$, uniformly over
all finite sets $\mathscr{A}$ of cardinality at most $x^{1/2 + \varepsilon(x)}$. -/
theorem card_sumPrimeFactors_mem_gt_sqrt_isLittleO {ε : ℝ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    ∀ c : ℝ, 0 < c → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ 𝒜 : Finset ℕ, (𝒜.card : ℝ) ≤ x ^ (1 / 2 + ε x) →
        (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n ↦ Real.sqrt x < (sumPrimeFactors n : ℝ) ∧ sumPrimeFactors n ∈ 𝒜)).card : ℝ) ≤
          c * x := by
  intro c hc
  let y₂ : ℝ → ℝ := fun x ↦ x ^ (1 / 2 + max 0 (ε x)) * Real.log x
  have hsqrt_top : Tendsto Real.sqrt atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun t ↦ by
      rw [← Real.sqrt_eq_rpow]
  have hy₂_ge_sqrt : ∀ᶠ x : ℝ in atTop, Real.sqrt x ≤ y₂ x := by
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hx
    have hlog1 : 1 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos 1) hx
      rwa [Real.log_exp] at this
    have hpow : Real.sqrt x ≤ x ^ (1 / 2 + max 0 (ε x)) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [le_max_left (0 : ℝ) (ε x)])
    have hsqrt_nonneg : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    calc
      Real.sqrt x = Real.sqrt x * 1 := (mul_one _).symm
      _ ≤ x ^ (1 / 2 + max 0 (ε x)) * Real.log x := by gcongr
  have hy₂_top : Tendsto y₂ atTop atTop := tendsto_atTop_mono' atTop hy₂_ge_sqrt hsqrt_top
  have hmert_zero :
      Tendsto (fun x ↦ EulerProduct.mertensSecondSum (y₂ x) -
        EulerProduct.mertensSecondSum (Real.sqrt x)) atTop (𝓝 0) := by
    have h1 := EulerProduct.tendsto_mertensSecondSum_sub_log_log.comp hy₂_top
    have h2 := EulerProduct.tendsto_mertensSecondSum_sub_log_log.comp hsqrt_top
    have hdiff : Tendsto
        (fun x ↦ (EulerProduct.mertensSecondSum (y₂ x) - Real.log (Real.log (y₂ x))) -
          (EulerProduct.mertensSecondSum (Real.sqrt x) - Real.log (Real.log (Real.sqrt x))))
        atTop (𝓝 0) := by
      simpa using h1.sub h2
    have hratio : Tendsto (fun x ↦ Real.log (y₂ x) / Real.log (Real.sqrt x)) atTop (𝓝 1) := by
      have hmax : Tendsto (fun x ↦ 2 * max (0 : ℝ) (ε x)) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := (0 : ℝ))).max hε).const_mul 2
      have hll : Tendsto (fun x ↦ 2 * (Real.log (Real.log x) / Real.log x)) atTop (𝓝 0) := by
        simpa using (tendsto_log_div_self_zero.comp Real.tendsto_log_atTop).const_mul 2
      have hsum : Tendsto
          (fun x ↦ 1 + 2 * max (0 : ℝ) (ε x) + 2 * (Real.log (Real.log x) / Real.log x))
          atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds.add hmax).add hll
      refine hsum.congr' ?_
      filter_upwards [eventually_gt_atTop (Real.exp 1)] with x hx
      have hx_pos : 0 < x := lt_trans (Real.exp_pos 1) hx
      have hlogx_pos : 0 < Real.log x := Real.log_pos
        (by linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)])
      have hpow_pos : 0 < x ^ (1 / 2 + max 0 (ε x)) := Real.rpow_pos_of_pos hx_pos _
      have hlogy₂ : Real.log (y₂ x) =
          (1 / 2 + max 0 (ε x)) * Real.log x + Real.log (Real.log x) := by
        dsimp [y₂]
        rw [Real.log_mul hpow_pos.ne' hlogx_pos.ne', Real.log_rpow hx_pos]
      have hlogsqrt : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx_pos.le
      rw [hlogy₂, hlogsqrt]
      field_simp [hlogx_pos.ne']
    have hlogratio : Tendsto (fun x ↦ Real.log (Real.log (y₂ x) / Real.log (Real.sqrt x)))
        atTop (𝓝 0) := by
      simpa [Real.log_one, Function.comp_def] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    have hcomb := hdiff.add hlogratio
    simp only [add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1), hy₂_ge_sqrt] with x hx hge
    have hx_pos : 0 < x := lt_trans (Real.exp_pos 1) hx
    have hlogx_pos : 0 < Real.log x := Real.log_pos
      (by linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)])
    have hls_pos : 0 < Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt hx_pos.le]; linarith
    have hly_pos : 0 < Real.log (y₂ x) :=
      lt_of_lt_of_le hls_pos (Real.log_le_log (Real.sqrt_pos.mpr hx_pos) hge)
    rw [Real.log_div hly_pos.ne' hls_pos.ne']
    ring
  have h1_ev : ∀ᶠ x : ℝ in atTop,
      2 * (Nat.primeCounting ⌊Real.sqrt x⌋₊ : ℝ) / (⌊Real.sqrt x⌋₊ : ℝ) ≤ c / 3 := by
    have hlim : Tendsto
        (fun x ↦ 2 * ((Nat.primeCounting ⌊Real.sqrt x⌋₊ : ℝ) / (⌊Real.sqrt x⌋₊ : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_primeCounting_div_floor_zero.comp hsqrt_top).const_mul 2
    filter_upwards [hlim.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < c / 3))] with x hx
    rw [← mul_div_assoc] at hx
    exact hx
  have h2_ev : ∀ᶠ x : ℝ in atTop,
      EulerProduct.mertensSecondSum (y₂ x) - EulerProduct.mertensSecondSum (Real.sqrt x) ≤ c / 3 :=
    hmert_zero.eventually (ge_mem_nhds (by linarith))
  have h3_ev : ∀ᶠ x : ℝ in atTop, 1 / Real.log x ≤ c / 3 :=
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).eventually (ge_mem_nhds (by linarith))
  have hev : ∀ᶠ x : ℝ in atTop,
      4 ≤ x ∧ Real.sqrt x ≤ y₂ x ∧ 2 ≤ Real.sqrt x ∧
      2 * (Nat.primeCounting ⌊Real.sqrt x⌋₊ : ℝ) / (⌊Real.sqrt x⌋₊ : ℝ) ≤ c / 3 ∧
      EulerProduct.mertensSecondSum (y₂ x) - EulerProduct.mertensSecondSum (Real.sqrt x) ≤ c / 3 ∧
      1 / Real.log x ≤ c / 3 := by
    filter_upwards [eventually_ge_atTop (4 : ℝ), hy₂_ge_sqrt, hsqrt_top.eventually_ge_atTop 2,
      h1_ev, h2_ev, h3_ev] with x hx1 hx2 hx3 hx4 hx5 hx6
    exact ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨X, hX⟩
  refine ⟨X, fun x hx 𝒜 h𝒜 ↦ ?_⟩
  rcases hX x hx with ⟨hx4, hge_sqrt, hsqrt2, hpart1, hpart2, hpart3⟩
  set N := ⌊x⌋₊
  set Y₀ := ⌊Real.sqrt x⌋₊
  set Y₂ := ⌊y₂ x⌋₊
  have hx_nonneg : 0 ≤ x := by linarith
  have hY₀_ge2 : 2 ≤ Y₀ := Nat.le_floor hsqrt2
  have hsub : (Finset.Icc 1 N).filter
      (fun n ↦ Real.sqrt x < (sumPrimeFactors n : ℝ) ∧ sumPrimeFactors n ∈ 𝒜) ⊆
      (Nat.smoothNumbersUpTo N (Y₀ + 1)).filter (fun n ↦ Y₀ < sumPrimeFactors n) ∪
      ((Finset.Icc 1 N).filter (fun n ↦ ∃ p ∈ Nat.primesLE Y₂, Y₀ < p ∧ p ∣ n) ∪
       (Finset.Icc 1 N).filter (fun n ↦ Y₂ < n.maxPrimeFac ∧ sumPrimeFactors n ∈ 𝒜)) := by
    intro n hn
    simp only [mem_filter, mem_Icc, mem_union] at hn ⊢
    rcases hn with ⟨⟨hn1, hnN⟩, hBgt, hBmem⟩
    by_cases h1 : n.maxPrimeFac ≤ Y₀
    · refine Or.inl ⟨(mem_smoothNumbersUpTo_iff_maxPrimeFac_le hn1 hnN (by omega)).mpr h1, ?_⟩
      have hY₀_le : (Y₀ : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
      exact_mod_cast (hY₀_le.trans_lt hBgt)
    · by_cases h2 : n.maxPrimeFac ≤ Y₂
      · refine Or.inr (Or.inl ⟨⟨hn1, hnN⟩, n.maxPrimeFac, ?_, by omega, Nat.maxPrimeFac_dvd⟩)
        have h1lt : 1 < n := Nat.one_lt_maxPrimeFac_iff.mp (by omega)
        exact Nat.mem_primesLE.mpr ⟨h2, Nat.prime_maxPrimeFac_of_one_lt h1lt⟩
      · exact Or.inr (Or.inr ⟨⟨hn1, hnN⟩, by omega, hBmem⟩)
  have hcard :
      (((Finset.Icc 1 N).filter
        (fun n ↦ Real.sqrt x < (sumPrimeFactors n : ℝ) ∧ sumPrimeFactors n ∈ 𝒜)).card : ℝ) ≤
      (((Nat.smoothNumbersUpTo N (Y₀ + 1)).filter (fun n ↦ Y₀ < sumPrimeFactors n)).card : ℝ) +
      (((Finset.Icc 1 N).filter (fun n ↦ ∃ p ∈ Nat.primesLE Y₂, Y₀ < p ∧ p ∣ n)).card : ℝ) +
      (((Finset.Icc 1 N).filter
        (fun n ↦ Y₂ < n.maxPrimeFac ∧ sumPrimeFactors n ∈ 𝒜)).card : ℝ) := by
    have hnat :
        ((Finset.Icc 1 N).filter
          (fun n ↦ Real.sqrt x < (sumPrimeFactors n : ℝ) ∧ sumPrimeFactors n ∈ 𝒜)).card ≤
        ((Nat.smoothNumbersUpTo N (Y₀ + 1)).filter (fun n ↦ Y₀ < sumPrimeFactors n)).card +
        (((Finset.Icc 1 N).filter (fun n ↦ ∃ p ∈ Nat.primesLE Y₂, Y₀ < p ∧ p ∣ n)).card +
         ((Finset.Icc 1 N).filter (fun n ↦ Y₂ < n.maxPrimeFac ∧ sumPrimeFactors n ∈ 𝒜)).card) :=
      (card_le_card hsub).trans
        ((card_union_le _ _).trans (add_le_add le_rfl (card_union_le _ _)))
    have hcast :
        (((Finset.Icc 1 N).filter
          (fun n ↦ Real.sqrt x < (sumPrimeFactors n : ℝ) ∧ sumPrimeFactors n ∈ 𝒜)).card : ℝ) ≤
        (((Nat.smoothNumbersUpTo N (Y₀ + 1)).filter (fun n ↦ Y₀ < sumPrimeFactors n)).card : ℝ) +
        ((((Finset.Icc 1 N).filter
          (fun n ↦ ∃ p ∈ Nat.primesLE Y₂, Y₀ < p ∧ p ∣ n)).card : ℝ) +
         (((Finset.Icc 1 N).filter
           (fun n ↦ Y₂ < n.maxPrimeFac ∧ sumPrimeFactors n ∈ 𝒜)).card : ℝ)) := by
      exact_mod_cast hnat
    linarith
  have hb1 : (((Nat.smoothNumbersUpTo N (Y₀ + 1)).filter
      (fun n ↦ Y₀ < sumPrimeFactors n)).card : ℝ) ≤ (c / 3) * x := by
    have h := card_smooth_filter_lt_sumPrimeFactors_le x (Real.sqrt x) hx_nonneg hsqrt2
    have heq : 2 * x * (Nat.primeCounting Y₀ : ℝ) / (Y₀ : ℝ) =
        (2 * (Nat.primeCounting Y₀ : ℝ) / (Y₀ : ℝ)) * x := by ring
    linarith [mul_le_mul_of_nonneg_right hpart1 hx_nonneg]
  have hb2 : (((Finset.Icc 1 N).filter
      (fun n ↦ ∃ p ∈ Nat.primesLE Y₂, Y₀ < p ∧ p ∣ n)).card : ℝ) ≤ (c / 3) * x := by
    have h := card_filter_exists_prime_dvd_le x (Real.sqrt x) (y₂ x) hx_nonneg hge_sqrt
    linarith [mul_le_mul_of_nonneg_left hpart2 hx_nonneg]
  have hb3 : (((Finset.Icc 1 N).filter
      (fun n ↦ Y₂ < n.maxPrimeFac ∧ sumPrimeFactors n ∈ 𝒜)).card : ℝ) ≤ (c / 3) * x := by
    have hy₂_ge1 : 1 ≤ y₂ x := by linarith
    have h := card_filter_maxPrimeFac_gt_and_sumPrimeFactors_mem_le x (y₂ x) hx_nonneg hy₂_ge1 𝒜
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hpow_le : x ^ (1 / 2 + ε x) ≤ x ^ (1 / 2 + max 0 (ε x)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [le_max_right (0 : ℝ) (ε x)])
    have hpow_pos : 0 < x ^ (1 / 2 + max 0 (ε x)) := Real.rpow_pos_of_pos (by linarith) _
    have hratio : (𝒜.card : ℝ) * (x / y₂ x) ≤ (1 / Real.log x) * x := by
      have h1 : (𝒜.card : ℝ) * (x / y₂ x) ≤ x ^ (1 / 2 + max 0 (ε x)) * (x / y₂ x) :=
        mul_le_mul_of_nonneg_right (h𝒜.trans hpow_le) (div_nonneg hx_nonneg (by linarith))
      have h2 : x ^ (1 / 2 + max 0 (ε x)) * (x / y₂ x) = (1 / Real.log x) * x := by
        dsimp [y₂]
        field_simp [hpow_pos.ne', hlog_pos.ne']
      linarith
    linarith [mul_le_mul_of_nonneg_right hpart3 hx_nonneg]
  linarith

/-- Corollary of Repaired Theorem 3.11(a) for $B(n)$: if every element of $\mathscr{A}$ exceeds
$\sqrt{x}$ and $|\mathscr{A}| \le x^{1/2 + \varepsilon(x)}$, then
$\#\{n \le x : B(n) \in \mathscr{A}\} = o_\varepsilon(x)$ uniformly in $\mathscr{A}$. -/
theorem card_sumPrimeFactors_mem_of_gt_sqrt_isLittleO {ε : ℝ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    ∀ c : ℝ, 0 < c → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ 𝒜 : Finset ℕ, (∀ m ∈ 𝒜, Real.sqrt x < (m : ℝ)) → (𝒜.card : ℝ) ≤ x ^ (1 / 2 + ε x) →
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ sumPrimeFactors n ∈ 𝒜)).card : ℝ) ≤ c * x := by
  intro c hc
  rcases card_sumPrimeFactors_mem_gt_sqrt_isLittleO hε c hc with ⟨X, hX⟩
  refine ⟨X, fun x hx 𝒜 hgt h𝒜 ↦ ?_⟩
  have heq : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ sumPrimeFactors n ∈ 𝒜) =
      (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ Real.sqrt x < (sumPrimeFactors n : ℝ) ∧ sumPrimeFactors n ∈ 𝒜) := by
    ext n
    simp only [mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hgt _ h2, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [heq]
  exact hX x hx 𝒜 h𝒜

/-- Repaired Theorem 3.11(a) for the shifted function $B_a(n)$ ($a \in \mathbb{Z}$):
restricting to $B_a(n) > \sqrt{x}$, the fibre count is $o_\varepsilon(x)$ uniformly over all
finite sets $\mathscr{A} \subset \mathbb{Z}$ of cardinality at most $x^{1/2 + \varepsilon(x)}$. -/
theorem card_shiftedSumPrimeFactors_mem_gt_sqrt_isLittleO (a : ℤ) {ε : ℝ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) :
    ∀ c : ℝ, 0 < c → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ 𝒜 : Finset ℤ, (𝒜.card : ℝ) ≤ x ^ (1 / 2 + ε x) →
        (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n ↦ Real.sqrt x < (shiftedSumPrimeFactors a n : ℝ) ∧
            shiftedSumPrimeFactors a n ∈ 𝒜)).card : ℝ) ≤ c * x := by
  intro c hc
  rcases card_sumPrimeFactors_mem_gt_sqrt_isLittleO hε (c / 2) (by linarith) with ⟨X₁, hX₁⟩
  have hpi := tendsto_primeCounting_div_self_zero.eventually
    (ge_mem_nhds (by linarith : (0 : ℝ) < c / 2))
  rw [Filter.eventually_atTop] at hpi
  rcases hpi with ⟨X₂, hX₂⟩
  refine ⟨max (max X₁ X₂) 1, fun x hx 𝒜 h𝒜 ↦ ?_⟩
  have hx₁ : X₁ ≤ x := ((le_max_left X₁ X₂).trans (le_max_left _ (1 : ℝ))).trans hx
  have hx₂ : X₂ ≤ x := ((le_max_right X₁ X₂).trans (le_max_left _ (1 : ℝ))).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_right _ (1 : ℝ)).trans hx)
  let 𝒜nat : Finset ℕ := 𝒜.preimage Int.ofNat (fun _ _ _ _ h ↦ Int.ofNat.inj h)
  have h𝒜nat_card : (𝒜nat.card : ℝ) ≤ x ^ (1 / 2 + ε x) := by
    have h1 : 𝒜nat.card ≤ 𝒜.card := by
      simpa [𝒜nat] using
        (Finset.card_le_card_of_injOn Int.ofNat
          (fun k hk ↦ Finset.mem_preimage.mp hk)
          (fun _ _ _ _ h ↦ Int.ofNat.inj h))
    exact (Nat.cast_le.mpr h1).trans h𝒜
  have hbridge := card_filter_shifted_le_add_primeCounting a ⌊x⌋₊
    (fun z : ℤ ↦ Real.sqrt x < (z : ℝ) ∧ z ∈ 𝒜)
  have heq : (Finset.Icc 1 ⌊x⌋₊).filter
      (fun n ↦ Real.sqrt x < ((sumPrimeFactors n : ℤ) : ℝ) ∧ (sumPrimeFactors n : ℤ) ∈ 𝒜) =
      (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ Real.sqrt x < (sumPrimeFactors n : ℝ) ∧ sumPrimeFactors n ∈ 𝒜nat) := by
    ext n
    simp only [mem_filter]
    constructor
    · rintro ⟨hn, hlt, hmem⟩
      exact ⟨hn, by exact_mod_cast hlt, Finset.mem_preimage.mpr hmem⟩
    · rintro ⟨hn, hlt, hmem⟩
      exact ⟨hn, by exact_mod_cast hlt, Finset.mem_preimage.mp hmem⟩
  rw [heq] at hbridge
  have hcast :
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ Real.sqrt x < (shiftedSumPrimeFactors a n : ℝ) ∧
          shiftedSumPrimeFactors a n ∈ 𝒜)).card : ℝ) ≤
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ Real.sqrt x < (sumPrimeFactors n : ℝ) ∧ sumPrimeFactors n ∈ 𝒜nat)).card : ℝ) +
      (Nat.primeCounting ⌊x⌋₊ : ℝ) := by exact_mod_cast hbridge
  have hb1 := hX₁ x hx₁ 𝒜nat h𝒜nat_card
  have hb2 : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (c / 2) * x := by
    have := hX₂ x hx₂
    rwa [div_le_iff₀ hx_pos] at this
  linarith

/-- Corollary of Repaired Theorem 3.11(a) for $B_a(n)$: if every element of $\mathscr{A}$ exceeds
$\sqrt{x}$ and $|\mathscr{A}| \le x^{1/2 + \varepsilon(x)}$, then
$\#\{n \le x : B_a(n) \in \mathscr{A}\} = o_\varepsilon(x)$ uniformly in $\mathscr{A}$. -/
theorem card_shiftedSumPrimeFactors_mem_of_gt_sqrt_isLittleO (a : ℤ) {ε : ℝ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) :
    ∀ c : ℝ, 0 < c → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ 𝒜 : Finset ℤ, (∀ m ∈ 𝒜, Real.sqrt x < (m : ℝ)) → (𝒜.card : ℝ) ≤ x ^ (1 / 2 + ε x) →
        (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n ↦ shiftedSumPrimeFactors a n ∈ 𝒜)).card : ℝ) ≤ c * x := by
  intro c hc
  rcases card_shiftedSumPrimeFactors_mem_gt_sqrt_isLittleO a hε c hc with ⟨X, hX⟩
  refine ⟨X, fun x hx 𝒜 hgt h𝒜 ↦ ?_⟩
  have heq : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ shiftedSumPrimeFactors a n ∈ 𝒜) =
      (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ Real.sqrt x < (shiftedSumPrimeFactors a n : ℝ) ∧
          shiftedSumPrimeFactors a n ∈ 𝒜) := by
    ext n
    simp only [mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hgt _ h2, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [heq]
  exact hX x hx 𝒜 h𝒜

end RepairedLargeValues

/-! ### Repaired Theorem 3.11(b): Subpolynomial Target Sets $|\mathscr{A}| \le x^{\delta(x)}$ -/

section RepairedSubpolynomial

/-- Repaired Theorem 3.11(b) for $B(n)$: for any $\delta(x) \to 0$, we have
$\#\{n \le x : B(n) \in \mathscr{A}\} = o_\delta(x)$ uniformly over all finite sets $\mathscr{A}$
of cardinality at most $x^{\delta(x)}$. -/
theorem card_sumPrimeFactors_mem_subpoly_isLittleO {δ : ℝ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    ∀ c : ℝ, 0 < c → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ 𝒜 : Finset ℕ, (𝒜.card : ℝ) ≤ x ^ (δ x) →
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ sumPrimeFactors n ∈ 𝒜)).card : ℝ) ≤ c * x := by
  intro c hc
  let s : ℝ → ℝ := fun x ↦ 1 / Real.sqrt (Real.log x)
  let α : ℝ → ℝ := fun x ↦ max (2 * δ x) (s x)
  let y : ℝ → ℝ := fun x ↦ x ^ (α x)
  have hsqrtlog_top : Tendsto (fun x : ℝ ↦ Real.sqrt (Real.log x)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun t ↦ by
      rw [← Real.sqrt_eq_rpow]).comp Real.tendsto_log_atTop
  have hs_zero : Tendsto s atTop (𝓝 0) := tendsto_const_nhds.div_atTop hsqrtlog_top
  have hα_zero : Tendsto α atTop (𝓝 0) := by
    simpa [α] using (hδ.const_mul 2).max hs_zero
  have hy_ge2 : ∀ᶠ x : ℝ in atTop, 2 ≤ y x := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      hsqrtlog_top.eventually_ge_atTop (Real.log 2)] with x hx hsq
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos hx
    have hsqrt_pos : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hlog_pos
    have hlogy : Real.log 2 ≤ Real.log (y x) := by
      rw [Real.log_rpow hx_pos]
      have h1 : s x ≤ α x := le_max_right _ _
      have h2 : s x * Real.log x = Real.sqrt (Real.log x) := by
        dsimp [s]
        rw [one_div_mul_eq_div, div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hlog_pos.le]
      have h3 : s x * Real.log x ≤ α x * Real.log x :=
        mul_le_mul_of_nonneg_right h1 hlog_pos.le
      linarith
    have hy_pos : 0 < y x := Real.rpow_pos_of_pos hx_pos _
    exact (Real.log_le_log_iff (by norm_num) hy_pos).mp hlogy
  have hsmooth_lim : Tendsto
      (fun x : ℝ ↦ 1 / Real.sqrt x + 2 * α x + 30 / Real.log x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun t ↦ by
          rw [← Real.sqrt_eq_rpow])
    have h2 : Tendsto (fun x : ℝ ↦ 2 * α x) atTop (𝓝 0) := by simpa using hα_zero.const_mul 2
    have h3 : Tendsto (fun x : ℝ ↦ 30 / Real.log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa using (h1.add h2).add h3
  have hexp_lim : Tendsto
      (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * Real.sqrt (Real.log x))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun x : ℝ ↦ -(1 / 2 : ℝ) * Real.sqrt (Real.log x)) atTop atBot := by
      have hhalf : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.sqrt (Real.log x)) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hsqrtlog_top
      simpa [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hhalf
    exact Real.tendsto_exp_atBot.comp hneg
  have hev : ∀ᶠ x : ℝ in atTop,
      4 ≤ x ∧ 2 ≤ y x ∧
      1 / Real.sqrt x + 2 * α x + 30 / Real.log x ≤ c / 2 ∧
      Real.exp (-(1 / 2 : ℝ) * Real.sqrt (Real.log x)) ≤ c / 2 := by
    filter_upwards [eventually_ge_atTop (4 : ℝ), hy_ge2,
      hsmooth_lim.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < c / 2)),
      hexp_lim.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < c / 2))] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨X, hX⟩
  refine ⟨X, fun x hx 𝒜 h𝒜 ↦ ?_⟩
  rcases hX x hx with ⟨hx4, hy2, hsm_bound, hexp_bound⟩
  set N := ⌊x⌋₊
  set Y := ⌊y x⌋₊
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hlog_pos
  have hY1 : 1 ≤ Y := Nat.succ_le_of_lt (Nat.floor_pos.mpr (by linarith : (1 : ℝ) ≤ y x))
  have hsub : (Finset.Icc 1 N).filter (fun n ↦ sumPrimeFactors n ∈ 𝒜) ⊆
      Nat.smoothNumbersUpTo N (Y + 1) ∪
        (Finset.Icc 1 N).filter (fun n ↦ Y < n.maxPrimeFac ∧ sumPrimeFactors n ∈ 𝒜) := by
    intro n hn
    simp only [mem_filter, mem_Icc, mem_union] at hn ⊢
    rcases hn with ⟨⟨hn1, hnN⟩, hmem⟩
    by_cases hle : n.maxPrimeFac ≤ Y
    · exact Or.inl ((mem_smoothNumbersUpTo_iff_maxPrimeFac_le hn1 hnN hY1).mpr hle)
    · exact Or.inr ⟨⟨hn1, hnN⟩, by omega, hmem⟩
  have hcard :
      (((Finset.Icc 1 N).filter (fun n ↦ sumPrimeFactors n ∈ 𝒜)).card : ℝ) ≤
        ((Nat.smoothNumbersUpTo N (Y + 1)).card : ℝ) +
          (((Finset.Icc 1 N).filter
            (fun n ↦ Y < n.maxPrimeFac ∧ sumPrimeFactors n ∈ 𝒜)).card : ℝ) := by
    have hnat := (card_le_card hsub).trans (card_union_le _ _)
    exact_mod_cast hnat
  have hb1 : ((Nat.smoothNumbersUpTo N (Y + 1)).card : ℝ) ≤ (c / 2) * x := by
    have h1 := smoothNumbersUpTo_card_le_div_log hx4 hy2
    have hlogy : Real.log (y x) = α x * Real.log x := Real.log_rpow hx_pos (α x)
    have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
    have hsqrt_id : Real.sqrt x = (1 / Real.sqrt x) * x := by
      field_simp [hs]
      exact Real.sq_sqrt hx_pos.le
    have hsimp : Real.sqrt x + 2 * x * (Real.log (y x) + 15) / Real.log x =
        (1 / Real.sqrt x + 2 * α x + 30 / Real.log x) * x := by
      rw [hlogy, hsqrt_id]
      field_simp [hlog_pos.ne', hs]
      ring_nf
      rw [Real.sq_sqrt hx_pos.le]
      ring
    rw [hsimp] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hsm_bound hx_pos.le)
  have hb2 : (((Finset.Icc 1 N).filter
      (fun n ↦ Y < n.maxPrimeFac ∧ sumPrimeFactors n ∈ 𝒜)).card : ℝ) ≤ (c / 2) * x := by
    have h1 := card_filter_maxPrimeFac_gt_and_sumPrimeFactors_mem_le x (y x) hx_pos.le
      (by linarith) 𝒜
    have hy_pos : 0 < y x := by linarith
    have hexp_le : δ x - α x ≤ -(s x / 2) := by
      have hle1 : 2 * δ x ≤ α x := le_max_left _ _
      have hle2 : s x ≤ α x := le_max_right _ _
      linarith
    have hpow : (𝒜.card : ℝ) * (x / y x) ≤
        Real.exp (-(1 / 2 : ℝ) * Real.sqrt (Real.log x)) * x := by
      have h2 : (𝒜.card : ℝ) * (x / y x) ≤ x ^ (δ x) * (x / x ^ (α x)) :=
        mul_le_mul_of_nonneg_right h𝒜 (div_nonneg hx_pos.le hy_pos.le)
      have h3 : x ^ (δ x) * (x / x ^ (α x)) = x ^ (δ x - α x) * x := by
        rw [Real.rpow_sub hx_pos]
        ring
      have h4 : x ^ (δ x - α x) ≤ x ^ (-(s x / 2)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
      have h5 : x ^ (-(s x / 2)) = Real.exp (-(1 / 2 : ℝ) * Real.sqrt (Real.log x)) := by
        rw [Real.rpow_def_of_pos hx_pos]
        congr 1
        dsimp [s]
        have : Real.log x / Real.sqrt (Real.log x) = Real.sqrt (Real.log x) := by
          rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hlog_pos.le]
        calc
          Real.log x * -(1 / Real.sqrt (Real.log x) / 2)
            = -(1 / 2 : ℝ) * (Real.log x / Real.sqrt (Real.log x)) := by ring
          _ = -(1 / 2 : ℝ) * Real.sqrt (Real.log x) := by rw [this]
      calc
        (𝒜.card : ℝ) * (x / y x) ≤ x ^ (δ x) * (x / x ^ (α x)) := h2
        _ = x ^ (δ x - α x) * x := h3
        _ ≤ x ^ (-(s x / 2)) * x := mul_le_mul_of_nonneg_right h4 hx_pos.le
        _ = Real.exp (-(1 / 2 : ℝ) * Real.sqrt (Real.log x)) * x := by rw [h5]
    exact (h1.trans hpow).trans (mul_le_mul_of_nonneg_right hexp_bound hx_pos.le)
  linarith

/-- Repaired Theorem 3.11(b) for the shifted function $B_a(n)$ ($a \in \mathbb{Z}$):
for any $\delta(x) \to 0$, we have $\#\{n \le x : B_a(n) \in \mathscr{A}\} = o_\delta(x)$
uniformly over all finite sets $\mathscr{A} \subset \mathbb{Z}$ of cardinality at most
$x^{\delta(x)}$. -/
theorem card_shiftedSumPrimeFactors_mem_subpoly_isLittleO (a : ℤ) {δ : ℝ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) :
    ∀ c : ℝ, 0 < c → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ 𝒜 : Finset ℤ, (𝒜.card : ℝ) ≤ x ^ (δ x) →
        (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n ↦ shiftedSumPrimeFactors a n ∈ 𝒜)).card : ℝ) ≤ c * x := by
  intro c hc
  rcases card_sumPrimeFactors_mem_subpoly_isLittleO hδ (c / 2) (by linarith) with ⟨X₁, hX₁⟩
  have hpi := tendsto_primeCounting_div_self_zero.eventually
    (ge_mem_nhds (by linarith : (0 : ℝ) < c / 2))
  rw [Filter.eventually_atTop] at hpi
  rcases hpi with ⟨X₂, hX₂⟩
  refine ⟨max (max X₁ X₂) 1, fun x hx 𝒜 h𝒜 ↦ ?_⟩
  have hx₁ : X₁ ≤ x := ((le_max_left X₁ X₂).trans (le_max_left _ (1 : ℝ))).trans hx
  have hx₂ : X₂ ≤ x := ((le_max_right X₁ X₂).trans (le_max_left _ (1 : ℝ))).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_right _ (1 : ℝ)).trans hx)
  let 𝒜nat : Finset ℕ := 𝒜.preimage Int.ofNat (fun _ _ _ _ h ↦ Int.ofNat.inj h)
  have h𝒜nat_card : (𝒜nat.card : ℝ) ≤ x ^ (δ x) := by
    have h1 : 𝒜nat.card ≤ 𝒜.card := by
      simpa [𝒜nat] using
        (Finset.card_le_card_of_injOn Int.ofNat
          (fun k hk ↦ Finset.mem_preimage.mp hk)
          (fun _ _ _ _ h ↦ Int.ofNat.inj h))
    exact (Nat.cast_le.mpr h1).trans h𝒜
  have hbridge := card_filter_shifted_le_add_primeCounting a ⌊x⌋₊ (· ∈ 𝒜)
  have heq : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ (sumPrimeFactors n : ℤ) ∈ 𝒜) =
      (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ sumPrimeFactors n ∈ 𝒜nat) := by
    ext n
    simp only [mem_filter]
    exact ⟨fun ⟨hn, hmem⟩ ↦ ⟨hn, Finset.mem_preimage.mpr hmem⟩,
      fun ⟨hn, hmem⟩ ↦ ⟨hn, Finset.mem_preimage.mp hmem⟩⟩
  rw [heq] at hbridge
  have hcast :
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ shiftedSumPrimeFactors a n ∈ 𝒜)).card : ℝ) ≤
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ sumPrimeFactors n ∈ 𝒜nat)).card : ℝ) +
      (Nat.primeCounting ⌊x⌋₊ : ℝ) := by exact_mod_cast hbridge
  have hb1 := hX₁ x hx₁ 𝒜nat h𝒜nat_card
  have hb2 : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (c / 2) * x := by
    have := hX₂ x hx₂
    rwa [div_le_iff₀ hx_pos] at this
  linarith

end RepairedSubpolynomial

/-! ### Concluding Remark: Failure of $B_a(n) \le s(n)$ -/

section Remark

/-- Concluding remark observation: for every $a > 1$, the inequality $B_a(n) \le s(n)$ fails
at $n = 5$, where $B_a(5) = 5 + a$ and $s(5) = 1$. -/
theorem shiftedSumPrimeFactors_five_gt_sum_properDivisors {a : ℤ} (ha : 1 < a) :
    (((Nat.properDivisors 5).sum id : ℕ) : ℤ) < shiftedSumPrimeFactors a 5 := by
  have hp : Nat.Prime 5 := by decide
  rw [hp.properDivisors, shiftedSumPrimeFactors_apply_prime a hp]
  simp only [sum_singleton, id_eq, Nat.cast_one]
  omega

/-- Even at the composite integer $n = 4$ (and for every $a \in \mathbb{Z}$, including $a = 0$),
one has $s(4) = 3 < 4 = B_a(4)$. -/
theorem shiftedSumPrimeFactors_four_gt_sum_properDivisors (a : ℤ) :
    (((Nat.properDivisors 4).sum id : ℕ) : ℤ) < shiftedSumPrimeFactors a 4 := by
  have hnp : ¬ Nat.Prime 4 := by decide
  rw [shiftedSumPrimeFactors_of_not_prime a hnp]
  have hB4 : sumPrimeFactors 4 = 4 := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    conv_lhs => rw [h4]
    rw [ArithmeticFunction.sumPrimeFactors_apply_prime_pow Nat.prime_two]
  have hs4 : (Nat.properDivisors 4).sum id = 3 := by decide
  rw [hB4, hs4]
  norm_num

end Remark

end Papers.arxiv_1710_10875
