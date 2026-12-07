module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitrofan M. Choban, Vasile Berinde, "Two
   open problems in the fixed point theory of contractive type mappings on first-countable
   quasimetric spaces", arXiv:1701.00519 (v1), https://arxiv.org/abs/1701.00519. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1701_00519.Defs

import Mathlib.Tactic

/-!
# Examples 3.1 and 3.2: Complete Non-$H$-Distance Quasimetric Spaces

This module formalizes Examples 3.1 and 3.2 from Section 3 and the accompanying dislocated
completeness counterexamples from Section 4 of Mitrofan M. Choban and Vasile Berinde, *Two open
problems in the fixed point theory of contractive type mappings on first-countable quasimetric
spaces* (`arXiv:1701.00519v1`), verified under standard Lean axioms.

## Main declarations

- `Ex31Space`, `ex31Dist`, `ex31Map`: the countable space $\{a, b\} \cup \mathbb{N}$ modeled as
  `Bool ⊕ ℕ`, its quasimetric $d$, and the fixed-point-free self-map $\varphi$ of Example 3.1.
- `ex31Dist_isT0QuasiMetric`, `ex31Dist_not_isHDistance`, `ex31Dist_isComplete`,
  `ex31Dist_not_isDislocatedComplete`: $(X, d)$ is a complete $T_0$-quasimetric space that is
  neither an $H$-distance space nor dislocated complete.
- `ex31Map_orbit_cauchy_and_converges`, `ex31Map_no_fixedPt`: every orbit $(\varphi^k(n))_{k \ge 0}$
  is Cauchy and converges simultaneously to $a$ and $b$, while $\varphi$ has no fixed points.
- `ex32Dist`, `ex32Map`: the quasimetric $d(n, m) = 2^{-m}$ ($n \ne m$) and shift map $g(n) = n + 1$
  on $\mathbb{N}$ of Example 3.2.
- `ex32Map_no_fixedPt`, `ex32_property_1`, `ex32_property_2`, `ex32_property_3`,
  `ex32_property_4`, `ex32_property_5`, `ex32Dist_not_isHDistance`,
  `ex32Dist_not_isDislocatedComplete`: Properties 1–5 of Example 3.2 (Cauchy orbits converging to
  every point, $T_0$-quasimetric structure, completeness via the four-case dichotomy, exact
  $(1/2)$-contraction identity, and cofinite compact $T_1$ topology $\mathcal{T}(d)$), together
  with failure of the $H$-distance condition and dislocated completeness.

## Source correspondence

- `main.tex`, Example 3.1 (lines 485–501) and Section 4 (line 915).
- `main.tex`, Example 3.2 (lines 503–563) and Section 4 (line 915).
-/

public section

open Filter Function PaperLib Set TopologicalSpace Topology

namespace Papers.arxiv_1701_00519

/-! ### Auxiliary Geometric-Decay Estimates -/

section Helpers

private lemma half_pow_pos (n : ℕ) : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity

private lemma half_pow_le_one (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private lemma half_pow_antitone {m n : ℕ} (hmn : m ≤ n) :
    (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn

private lemma tendsto_half_pow_atTop :
    Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private lemma exists_half_pow_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, (1 / 2 : ℝ) ^ N < ε :=
  ((tendsto_order.mp tendsto_half_pow_atTop).2 ε hε).exists

end Helpers

/-! ### Example 3.1 -/

section Example31

/-- Underlying countable set $X = \{a, b\} \cup \mathbb{N}$ of Example 3.1,
where `Sum.inl true` represents $a$, `Sum.inl false` represents $b$, and `Sum.inr n` represents
$n \in \mathbb{N}$. -/
abbrev Ex31Space := Bool ⊕ ℕ

/-- The quasimetric $d : X \times X \to \mathbb{R}_+$ of Example 3.1:
$d(x, x) = 0$, $d(m, n) = |2^{-n} - 2^{-m}|$, $d(a, n) = d(b, n) = 2^{-n}$, and
$d(n, a) = d(n, b) = d(a, b) = d(b, a) = 1$. -/
@[expose]
noncomputable def ex31Dist : Ex31Space → Ex31Space → ℝ
  | .inl b₁, .inl b₂ => if b₁ = b₂ then 0 else 1
  | .inl _, .inr n => (1 / 2 : ℝ) ^ n
  | .inr _, .inl _ => 1
  | .inr m, .inr n => |(1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ m|

/-- Definitional unfolding of `ex31Dist`. -/
lemma ex31Dist_def :
    ex31Dist = fun x y : Ex31Space ↦
      match x, y with
      | .inl b₁, .inl b₂ => if b₁ = b₂ then 0 else 1
      | .inl _, .inr n => (1 / 2 : ℝ) ^ n
      | .inr _, .inl _ => 1
      | .inr m, .inr n => |(1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ m| := rfl

@[simp, grind =]
lemma ex31Dist_self (x : Ex31Space) : ex31Dist x x = 0 := by
  cases x <;> simp [ex31Dist]

@[simp, grind =]
lemma ex31Dist_inl_inl (b₁ b₂ : Bool) :
    ex31Dist (Sum.inl b₁) (Sum.inl b₂) = if b₁ = b₂ then 0 else 1 := rfl

@[simp, grind =]
lemma ex31Dist_inl_inr (b : Bool) (n : ℕ) :
    ex31Dist (Sum.inl b) (Sum.inr n) = (1 / 2 : ℝ) ^ n := rfl

@[simp, grind =]
lemma ex31Dist_inr_inl (n : ℕ) (b : Bool) :
    ex31Dist (Sum.inr n) (Sum.inl b) = 1 := rfl

@[simp, grind =]
lemma ex31Dist_inr_inr (m n : ℕ) :
    ex31Dist (Sum.inr m) (Sum.inr n) = |(1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ m| := rfl

/-- The fixed-point-free self-map $\varphi : X \to X$ of Example 3.1, defined by
$\varphi(a) = b$, $\varphi(b) = a$, and $\varphi(n) = n + 1$. -/
@[expose]
def ex31Map : Ex31Space → Ex31Space
  | .inl b => .inl (!b)
  | .inr n => .inr (n + 1)

/-- Definitional unfolding of `ex31Map`. -/
lemma ex31Map_def :
    ex31Map = fun x : Ex31Space ↦
      match x with
      | .inl b => .inl (!b)
      | .inr n => .inr (n + 1) := rfl

@[simp, grind =]
lemma ex31Map_inl (b : Bool) : ex31Map (Sum.inl b) = Sum.inl (!b) := rfl

@[simp, grind =]
lemma ex31Map_inr (n : ℕ) : ex31Map (Sum.inr n) = Sum.inr (n + 1) := rfl

@[simp]
lemma ex31Map_iterate_inr (n k : ℕ) : ex31Map^[k] (Sum.inr n) = Sum.inr (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ex31Map_inr, Nat.add_assoc]

/-- The distance `ex31Dist` of Example 3.1 (`main.tex`, lines 485–501) is a $T_0$-quasi-metric. -/
theorem ex31Dist_isT0QuasiMetric : Metric.IsT0QuasiMetric ex31Dist := by
  rw [Metric.isT0QuasiMetric_iff]
  refine ⟨⟨⟨fun x y ↦ ?_, ex31Dist_self⟩, fun x y z ↦ ?_⟩, fun x y hxy hyx ↦ ?_⟩
  · cases x <;> cases y <;> simp
    split_ifs <;> norm_num
  · cases x with
    | inl b₁ =>
      cases y with
      | inl b₂ =>
        cases z with
        | inl b₃ =>
          by_cases h12 : b₁ = b₂ <;> by_cases h23 : b₂ = b₃ <;>
            by_cases h13 : b₁ = b₃ <;> simp_all
        | inr k =>
          simp only [ex31Dist_inl_inr, ex31Dist_inl_inl]
          split_ifs <;> linarith [half_pow_pos k]
      | inr m =>
        cases z with
        | inl b₃ =>
          simp only [ex31Dist_inl_inl, ex31Dist_inl_inr, ex31Dist_inr_inl]
          split_ifs <;> linarith [half_pow_pos m]
        | inr k =>
          simp only [ex31Dist_inl_inr, ex31Dist_inr_inr]
          linarith [le_abs_self ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ m)]
    | inr n =>
      cases y with
      | inl b₂ =>
        cases z with
        | inl b₃ =>
          simp only [ex31Dist_inr_inl, ex31Dist_inl_inl]
          split_ifs <;> norm_num
        | inr k =>
          simp only [ex31Dist_inr_inr, ex31Dist_inr_inl, ex31Dist_inl_inr]
          rw [abs_le]
          constructor <;> linarith [half_pow_pos n, half_pow_le_one n, half_pow_pos k]
      | inr m =>
        cases z with
        | inl b₃ =>
          simp only [ex31Dist_inr_inl, ex31Dist_inr_inr]
          linarith [abs_nonneg ((1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ n)]
        | inr k =>
          simp only [ex31Dist_inr_inr]
          calc
            |(1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ n|
              ≤ |(1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ m| +
                  |(1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ n| := abs_sub_le _ _ _
            _ = |(1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ n| +
                  |(1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ m| := add_comm _ _
  · cases x with
    | inl b₁ =>
      cases y with
      | inl b₂ =>
        simp only [ex31Dist_inl_inl] at hxy
        by_cases h : b₁ = b₂
        · simp [h]
        · simp [h] at hxy
      | inr n =>
        simp at hyx
    | inr m =>
      cases y with
      | inl b₂ =>
        simp at hxy
      | inr n =>
        simp only [ex31Dist_inr_inr, abs_eq_zero, sub_eq_zero] at hxy
        have hmn := (pow_right_inj₀ (by norm_num) (by norm_num)).mp hxy
        exact congrArg Sum.inr hmn.symm

/-- The quasimetric of Example 3.1 is not an $H$-distance: for $a \ne b$ and any
$\delta > 0$, $d(a, n) + d(b, n) = 2^{1 - n} < \delta$ for sufficiently large $n \in \mathbb{N}$. -/
theorem ex31Dist_not_isHDistance : ¬ IsHDistance ex31Dist := by
  rw [isHDistance_iff]
  rintro ⟨_, hH⟩
  have hne : (Sum.inl true : Ex31Space) ≠ Sum.inl false := by decide
  obtain ⟨δ, hδ, hbound⟩ := hH hne
  obtain ⟨n, hn⟩ := exists_half_pow_lt (half_pos hδ)
  have hle := hbound (Sum.inr n)
  simp only [ex31Dist_inl_inr] at hle
  linarith

/-- The quasimetric space of Example 3.1 is complete (`IsComplete ex31Dist`). -/
theorem ex31Dist_isComplete : IsComplete ex31Dist := by
  have hd : IsDistance ex31Dist :=
    @isDistance_of_isT0QuasiMetric _ _ ex31Dist_isT0QuasiMetric
  rw [isComplete_iff]
  intro u hu
  rw [isCauchySeq_iff] at hu
  obtain ⟨N₀, hN₀⟩ := hu (1 / 2 : ℝ) (by norm_num)
  cases h0 : u N₀ with
  | inl b =>
    refine ⟨Sum.inl b, (convergesTo_iff_eps hd).mpr fun ε hε ↦ ⟨N₀, fun n hn ↦ ?_⟩⟩
    have hlt := hN₀ n N₀ hn le_rfl
    rw [h0] at hlt
    have hun : u n = Sum.inl b := by
      cases hn_val : u n with
      | inl b' =>
        rw [hn_val, ex31Dist_inl_inl] at hlt
        by_cases hbb' : b' = b
        · simp [hbb']
        · simp [hbb'] at hlt
          linarith
      | inr k =>
        rw [hn_val, ex31Dist_inr_inl] at hlt
        linarith
    rw [hun, ex31Dist_self]
    exact hε
  | inr k₀ =>
    have h_inr : ∀ n ≥ N₀, ∃ a : ℕ, u n = Sum.inr a := by
      intro n hn
      have hlt := hN₀ N₀ n le_rfl hn
      rw [h0] at hlt
      cases hn_val : u n with
      | inl b =>
        rw [hn_val, ex31Dist_inr_inl] at hlt
        linarith
      | inr a => exact ⟨a, rfl⟩
    by_cases hbdd : ∃ M : ℕ, ∀ n ≥ N₀, ∀ a : ℕ, u n = Sum.inr a → a ≤ M
    · obtain ⟨M, hM⟩ := hbdd
      obtain ⟨N₁, hN₁⟩ := hu ((1 / 2 : ℝ) ^ (M + 1)) (half_pow_pos (M + 1))
      let N := max N₀ N₁
      obtain ⟨aN, haN⟩ := h_inr N (le_max_left N₀ N₁)
      refine ⟨Sum.inr aN, (convergesTo_iff_eps hd).mpr fun ε hε ↦ ⟨N, fun n hn ↦ ?_⟩⟩
      obtain ⟨an, han⟩ := h_inr n ((le_max_left N₀ N₁).trans hn)
      have haN_le : aN ≤ M := hM N (le_max_left N₀ N₁) aN haN
      have han_le : an ≤ M := hM n ((le_max_left N₀ N₁).trans hn) an han
      have hlt := hN₁ N n (le_max_right N₀ N₁) ((le_max_right N₀ N₁).trans hn)
      rw [haN, han, ex31Dist_inr_inr] at hlt
      have heq : aN = an := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt_a | hgt_a
        · have h1 : (1 / 2 : ℝ) ^ (aN + 1) ≤ (1 / 2 : ℝ) ^ aN - (1 / 2 : ℝ) ^ an := by
            have hstep : (1 / 2 : ℝ) ^ an ≤ (1 / 2 : ℝ) ^ (aN + 1) :=
              half_pow_antitone (Nat.succ_le_of_lt hlt_a)
            have hpow : (1 / 2 : ℝ) ^ aN = (1 / 2 : ℝ) ^ (aN + 1) + (1 / 2 : ℝ) ^ (aN + 1) := by
              rw [pow_succ']
              ring
            linarith
          have h2 : (1 / 2 : ℝ) ^ (M + 1) ≤ (1 / 2 : ℝ) ^ (aN + 1) :=
            half_pow_antitone (Nat.add_le_add_right haN_le 1)
          have h3 : (1 / 2 : ℝ) ^ aN - (1 / 2 : ℝ) ^ an ≤
              |(1 / 2 : ℝ) ^ an - (1 / 2 : ℝ) ^ aN| := by
            rw [abs_sub_comm]
            exact le_abs_self _
          linarith
        · have h1 : (1 / 2 : ℝ) ^ (an + 1) ≤ (1 / 2 : ℝ) ^ an - (1 / 2 : ℝ) ^ aN := by
            have hstep : (1 / 2 : ℝ) ^ aN ≤ (1 / 2 : ℝ) ^ (an + 1) :=
              half_pow_antitone (Nat.succ_le_of_lt hgt_a)
            have hpow : (1 / 2 : ℝ) ^ an = (1 / 2 : ℝ) ^ (an + 1) + (1 / 2 : ℝ) ^ (an + 1) := by
              rw [pow_succ']
              ring
            linarith
          have h2 : (1 / 2 : ℝ) ^ (M + 1) ≤ (1 / 2 : ℝ) ^ (an + 1) :=
            half_pow_antitone (Nat.add_le_add_right han_le 1)
          have h3 : (1 / 2 : ℝ) ^ an - (1 / 2 : ℝ) ^ aN ≤
              |(1 / 2 : ℝ) ^ an - (1 / 2 : ℝ) ^ aN| := le_abs_self _
          linarith
      rw [han, ← heq, ex31Dist_self]
      exact hε
    · push Not at hbdd
      refine ⟨Sum.inl true, (convergesTo_iff_eps hd).mpr fun ε hε ↦ ?_⟩
      obtain ⟨M, hM⟩ := exists_half_pow_lt (half_pos hε)
      obtain ⟨N₁, hN₁⟩ := hu (ε / 2) (half_pos hε)
      let K := max N₀ N₁
      have hex_large : ∃ n₀ ≥ K, ∃ a₀ : ℕ, u n₀ = Sum.inr a₀ ∧ M < a₀ := by
        let B := (Finset.range K).sup fun i ↦
          match u i with
          | .inl _ => 0
          | .inr a => a
        obtain ⟨n₀, hn₀_ge, a₀, ha₀, hgt⟩ := hbdd (max M B)
        refine ⟨n₀, ?_, a₀, ha₀, lt_of_le_of_lt (le_max_left M B) hgt⟩
        by_contra hlt_K
        push Not at hlt_K
        have hle_B : a₀ ≤ B := by
          have hmem : n₀ ∈ Finset.range K := Finset.mem_range.mpr hlt_K
          have hle := Finset.le_sup (f := fun i ↦
            match u i with | .inl _ => 0 | .inr a => a) hmem
          simpa [ha₀] using hle
        exact not_lt_of_ge (hle_B.trans (le_max_right M B)) hgt
      obtain ⟨n₀, hn₀K, a₀, ha₀, ha₀M⟩ := hex_large
      refine ⟨K, fun n hnK ↦ ?_⟩
      obtain ⟨an, han⟩ := h_inr n ((le_max_left N₀ N₁).trans hnK)
      have h_cauchy := hN₁ n₀ n ((le_max_right N₀ N₁).trans hn₀K) ((le_max_right N₀ N₁).trans hnK)
      rw [ha₀, han, ex31Dist_inr_inr] at h_cauchy
      have hdiff : (1 / 2 : ℝ) ^ an - (1 / 2 : ℝ) ^ a₀ ≤
          |(1 / 2 : ℝ) ^ an - (1 / 2 : ℝ) ^ a₀| := le_abs_self _
      have ha₀_lt : (1 / 2 : ℝ) ^ a₀ < ε / 2 :=
        (half_pow_antitone ha₀M.le).trans_lt hM
      rw [han, ex31Dist_inl_inr]
      linarith

/-- The quasimetric space of Example 3.1 is not dislocated complete (Section 4,
line 915): the sequence $u_n = n$ is Cauchy, yet $\lim_{n \to \infty} (d(n, x) + d(x, n)) \ne 0$
for every $x \in X$. -/
theorem ex31Dist_not_isDislocatedComplete : ¬ IsDislocatedComplete ex31Dist := by
  rw [isDislocatedComplete_iff]
  intro hdisc
  have hcauchy : IsCauchySeq ex31Dist (fun n : ℕ ↦ (Sum.inr n : Ex31Space)) := by
    rw [isCauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_half_pow_lt (half_pos hε)
    refine ⟨N, fun m n hm hn ↦ ?_⟩
    simp only [ex31Dist_inr_inr]
    have h1 : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N := half_pow_antitone hn
    have h2 : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N := half_pow_antitone hm
    rw [abs_lt]
    constructor <;> linarith [half_pow_pos n, half_pow_pos m]
  obtain ⟨x, hx⟩ := hdisc (fun n : ℕ ↦ (Sum.inr n : Ex31Space)) hcauchy
  rw [dislocatedConvergesTo_iff, Metric.tendsto_atTop] at hx
  cases x with
  | inl b =>
    obtain ⟨N, hN⟩ := hx (1 / 2 : ℝ) (by norm_num)
    have h1 := hN N le_rfl
    simp only [Metric.sumSymmetrizeDist_def, ex31Dist_inr_inl, ex31Dist_inl_inr,
      Real.dist_eq, sub_zero] at h1
    rw [abs_of_pos (by linarith [half_pow_pos N])] at h1
    linarith [half_pow_pos N]
  | inr k =>
    obtain ⟨N, hN⟩ := hx ((1 / 2 : ℝ) ^ (k + 1)) (half_pow_pos (k + 1))
    let n := max N (k + 1)
    have h1 := hN n (le_max_left N (k + 1))
    simp only [Metric.sumSymmetrizeDist_def, ex31Dist_inr_inr, Real.dist_eq, sub_zero] at h1
    have hle : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (k + 1) := half_pow_antitone (le_max_right N (k + 1))
    have hpow : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) := by
      rw [pow_succ']
      ring
    have habs_k : (1 / 2 : ℝ) ^ (k + 1) ≤ |(1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ n| := by
      have : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ n := by linarith
      exact this.trans (le_abs_self _)
    have habs_n : (1 / 2 : ℝ) ^ (k + 1) ≤ |(1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ k| := by
      rw [abs_sub_comm]
      exact habs_k
    have hnonneg : 0 ≤ |(1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ n| +
        |(1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ k| := by positivity
    rw [abs_of_nonneg hnonneg] at h1
    linarith [half_pow_pos (k + 1)]

/-- Every Picard orbit $(\varphi^k(n))_{k \ge 0}$ in Example 3.1 is a Cauchy
sequence converging simultaneously to both $a$ (`Sum.inl true`) and $b$ (`Sum.inl false`). -/
theorem ex31Map_orbit_cauchy_and_converges (n : ℕ) :
    IsCauchySeq ex31Dist (fun k ↦ ex31Map^[k] (Sum.inr n)) ∧
      ConvergesTo ex31Dist (fun k ↦ ex31Map^[k] (Sum.inr n)) (Sum.inl true) ∧
      ConvergesTo ex31Dist (fun k ↦ ex31Map^[k] (Sum.inr n)) (Sum.inl false) := by
  have hd : IsDistance ex31Dist :=
    @isDistance_of_isT0QuasiMetric _ _ ex31Dist_isT0QuasiMetric
  refine ⟨?_, ?_, ?_⟩
  · rw [isCauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_half_pow_lt (half_pos hε)
    refine ⟨N, fun j k hj hk ↦ ?_⟩
    simp only [ex31Map_iterate_inr, ex31Dist_inr_inr]
    have h1 : (1 / 2 : ℝ) ^ (n + k) ≤ (1 / 2 : ℝ) ^ N :=
      half_pow_antitone (hk.trans (Nat.le_add_left k n))
    have h2 : (1 / 2 : ℝ) ^ (n + j) ≤ (1 / 2 : ℝ) ^ N :=
      half_pow_antitone (hj.trans (Nat.le_add_left j n))
    rw [abs_lt]
    constructor <;> linarith [half_pow_pos (n + k), half_pow_pos (n + j)]
  · rw [convergesTo_iff_eps hd]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_half_pow_lt hε
    refine ⟨N, fun k hk ↦ ?_⟩
    simp only [ex31Map_iterate_inr, ex31Dist_inl_inr]
    exact (half_pow_antitone (hk.trans (Nat.le_add_left k n))).trans_lt hN
  · rw [convergesTo_iff_eps hd]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_half_pow_lt hε
    refine ⟨N, fun k hk ↦ ?_⟩
    simp only [ex31Map_iterate_inr, ex31Dist_inl_inr]
    exact (half_pow_antitone (hk.trans (Nat.le_add_left k n))).trans_lt hN

/-- The mapping $\varphi$ of Example 3.1 has no fixed points. -/
theorem ex31Map_no_fixedPt (x : Ex31Space) : ¬ Function.IsFixedPt ex31Map x := by
  cases x with
  | inl b =>
    cases b <;> simp [Function.IsFixedPt]
  | inr n =>
    simp [Function.IsFixedPt]

end Example31

/-! ### Example 3.2 -/

section Example32

/-- The quasimetric $d : \mathbb{N} \times \mathbb{N} \to \mathbb{R}_+$ of Example 3.2, given by
$d(n, n) = 0$ and $d(n, m) = 2^{-m}$ for $n \ne m$. -/
@[expose]
noncomputable def ex32Dist (n m : ℕ) : ℝ :=
  if n = m then 0 else (1 / 2 : ℝ) ^ m

/-- Definitional unfolding of `ex32Dist`. -/
lemma ex32Dist_def :
    ex32Dist = fun n m : ℕ ↦ if n = m then 0 else (1 / 2 : ℝ) ^ m := rfl

@[simp, grind =]
lemma ex32Dist_apply (n m : ℕ) :
    ex32Dist n m = if n = m then 0 else (1 / 2 : ℝ) ^ m := rfl

lemma ex32Dist_self (n : ℕ) : ex32Dist n n = 0 := by simp

lemma ex32Dist_of_ne {n m : ℕ} (hnm : n ≠ m) : ex32Dist n m = (1 / 2 : ℝ) ^ m := by simp [hnm]

/-- The successor map $g : \mathbb{N} \to \mathbb{N}$, $g(n) = n + 1$, of Example 3.2. -/
@[expose]
def ex32Map (n : ℕ) : ℕ := n + 1

/-- Definitional unfolding of `ex32Map`. -/
lemma ex32Map_def : ex32Map = fun n : ℕ ↦ n + 1 := rfl

@[simp, grind =]
lemma ex32Map_apply (n : ℕ) : ex32Map n = n + 1 := rfl

@[simp]
lemma ex32Map_iterate (n k : ℕ) : ex32Map^[k] n = n + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ex32Map_apply, Nat.add_assoc]

/-- The mapping $g(n) = n + 1$ of Example 3.2 has no fixed points. -/
theorem ex32Map_no_fixedPt (n : ℕ) : ¬ Function.IsFixedPt ex32Map n := by
  simp [Function.IsFixedPt]

/-- **Property 1** of Example 3.2 (`main.tex`, lines 517–518): for each $n \in \mathbb{N}$,
the Picard orbit $(g^k(n))_{k \ge 0}$ is a Cauchy sequence and converges to every
$m \in \mathbb{N}$. -/
theorem ex32_property_1 (n m : ℕ) :
    IsCauchySeq ex32Dist (fun k ↦ ex32Map^[k] n) ∧
      ConvergesTo ex32Dist (fun k ↦ ex32Map^[k] n) m := by
  refine ⟨?_, ?_⟩
  · rw [isCauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_half_pow_lt hε
    refine ⟨N, fun j k _ hk ↦ ?_⟩
    simp only [ex32Map_iterate, ex32Dist_apply]
    split_ifs
    · exact hε
    · exact (half_pow_antitone (hk.trans (Nat.le_add_left k n))).trans_lt hN
  · rw [convergesTo_iff]
    have hupper : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ k) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul tendsto_half_pow_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hupper (fun k ↦ ?_) (fun k ↦ ?_)
    · simp only [ex32Map_iterate, ex32Dist_apply]
      split_ifs <;> positivity
    · simp only [ex32Map_iterate, ex32Dist_apply, ← pow_add]
      split_ifs
      · positivity
      · exact le_rfl

/-- **Property 2** of Example 3.2 (`main.tex`, lines 523–526):
$(\mathbb{N}, d)$ is a $T_0$-quasimetric space. -/
theorem ex32_property_2 : Metric.IsT0QuasiMetric ex32Dist := by
  rw [Metric.isT0QuasiMetric_iff]
  refine ⟨⟨⟨fun n m ↦ ?_, ex32Dist_self⟩, fun n m k ↦ ?_⟩, fun n m hnm _ ↦ ?_⟩
  · simp only [ex32Dist_apply]
    split_ifs <;> positivity
  · by_cases hnk : n = k
    · subst hnk
      simp only [ex32Dist_self, ex32Dist_apply]
      split_ifs <;> positivity
    · rw [ex32Dist_of_ne hnk]
      by_cases hmk : m = k
      · subst hmk
        rw [ex32Dist_of_ne hnk, ex32Dist_self, add_zero]
      · rw [ex32Dist_of_ne hmk]
        simp only [ex32Dist_apply]
        split_ifs <;> linarith [half_pow_pos m]
  · by_contra hne
    rw [ex32Dist_of_ne hne] at hnm
    exact (half_pow_pos m).ne' hnm

private lemma ex32_case1 {x : ℕ → ℕ} (h1 : ∃ m : ℕ, ∀ n ≥ m, x n = x m) :
    ∃ y : ℕ, ConvergesTo ex32Dist x y := by
  obtain ⟨m, hm⟩ := h1
  have hd : IsDistance ex32Dist := @isDistance_of_isT0QuasiMetric _ _ ex32_property_2
  refine ⟨x m, (convergesTo_iff_eps hd).mpr fun ε hε ↦ ⟨m, fun n hn ↦ ?_⟩⟩
  rw [hm n hn, ex32Dist_self]
  exact hε

private lemma ex32_case2 {x : ℕ → ℕ} (hx : IsCauchySeq ex32Dist x)
    (h2 : ∃ m k : ℕ, x m ≠ x k ∧ ∀ n : ℕ, ∃ m' ≥ n, ∃ k' ≥ n, x m' = x m ∧ x k' = x k) :
    False := by
  obtain ⟨m, k, hmk, hfreq⟩ := h2
  rw [isCauchySeq_iff] at hx
  obtain ⟨N, hN⟩ := hx ((1 / 2 : ℝ) ^ x k) (half_pow_pos (x k))
  obtain ⟨m', hm'N, k', hk'N, hxm', hxk'⟩ := hfreq N
  have hlt := hN m' k' hm'N hk'N
  rw [hxm', hxk', ex32Dist_of_ne hmk] at hlt
  exact lt_irrefl _ hlt

private lemma ex32_convergesTo_of_finite_fibers {x : ℕ → ℕ} (y : ℕ)
    (hfin : ∀ w : ℕ, w ≠ y → {n : ℕ | x n = w}.Finite) :
    ConvergesTo ex32Dist x y := by
  have hd : IsDistance ex32Dist := @isDistance_of_isT0QuasiMetric _ _ ex32_property_2
  rw [convergesTo_iff_eps hd]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_half_pow_lt hε
  let S : Set ℕ := ⋃ w ∈ (Finset.range (M + 1)).filter (· ≠ y), {n : ℕ | x n = w}
  have hS_fin : S.Finite :=
    (Finset.finite_toSet _).biUnion fun w hw ↦
      hfin w (Finset.mem_filter.mp hw).2
  obtain ⟨N, hN⟩ := hS_fin.bddAbove
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  by_cases hxy : x n = y
  · rw [hxy, ex32Dist_self]
    exact hε
  · rw [ex32Dist_of_ne (Ne.symm hxy)]
    have hgt : M < x n := by
      by_contra hle
      push Not at hle
      have hnS : n ∈ S := by
        refine Set.mem_iUnion₂.mpr ⟨x n, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hxy⟩
      have := hN hnS
      omega
    exact (half_pow_antitone hgt.le).trans_lt hM

private lemma ex32_case3 {x : ℕ → ℕ}
    (h3 : ∃ m : ℕ, (∀ n : ℕ, ∃ m' ≥ n, x m' = x m) ∧
      ∀ k : ℕ, k ≠ x m → {n : ℕ | x n = k}.Finite) :
    ∃ y : ℕ, ConvergesTo ex32Dist x y := by
  obtain ⟨m, _, hfin⟩ := h3
  exact ⟨x m, ex32_convergesTo_of_finite_fibers (x m) hfin⟩

private lemma ex32_case4 {x : ℕ → ℕ} (h4 : ∀ m : ℕ, {n : ℕ | x n = m}.Finite) :
    ∃ y : ℕ, ConvergesTo ex32Dist x y :=
  ⟨0, ex32_convergesTo_of_finite_fibers 0 fun w _ ↦ h4 w⟩

/-- **Property 3** of Example 3.2 (`main.tex`, lines 528–556): $(\mathbb{N}, d)$ is a complete
quasimetric space (`IsComplete ex32Dist`), proved via the four-case fiber dichotomy. -/
theorem ex32_property_3 : IsComplete ex32Dist := by
  rw [isComplete_iff]
  intro x hx
  by_cases h1 : ∃ m : ℕ, ∀ n ≥ m, x n = x m
  · exact ex32_case1 h1
  · by_cases h4 : ∀ v : ℕ, {n : ℕ | x n = v}.Finite
    · exact ex32_case4 h4
    · push Not at h4
      obtain ⟨v, hv_inf⟩ := h4
      have hv_freq : ∀ n : ℕ, ∃ m' ≥ n, x m' = v := by
        intro n
        by_contra hno
        push Not at hno
        have hsub : {i : ℕ | x i = v} ⊆ Set.Iio n := fun i hi ↦ by
          by_contra hge
          exact hno i (Nat.not_lt.mp hge) hi
        exact hv_inf ((Set.finite_Iio n).subset hsub)
      by_cases hother : ∀ w : ℕ, w ≠ v → {n : ℕ | x n = w}.Finite
      · obtain ⟨m, _, hxm⟩ := hv_freq 0
        refine ex32_case3 ⟨m, ?_, ?_⟩
        · simpa [hxm] using hv_freq
        · simpa [hxm] using hother
      · push Not at hother
        obtain ⟨w, hwv, hw_inf⟩ := hother
        have hw_freq : ∀ n : ℕ, ∃ k' ≥ n, x k' = w := by
          intro n
          by_contra hno
          push Not at hno
          have hsub : {i : ℕ | x i = w} ⊆ Set.Iio n := fun i hi ↦ by
            by_contra hge
            exact hno i (Nat.not_lt.mp hge) hi
          exact hw_inf ((Set.finite_Iio n).subset hsub)
        obtain ⟨m, _, hxm⟩ := hv_freq 0
        obtain ⟨k, _, hxk⟩ := hw_freq 0
        refine False.elim (ex32_case2 hx ⟨m, k, ?_, fun n ↦ ?_⟩)
        · rw [hxm, hxk]
          exact hwv.symm
        · obtain ⟨m', hm'n, hxm'⟩ := hv_freq n
          obtain ⟨k', hk'n, hxk'⟩ := hw_freq n
          exact ⟨m', hm'n, k', hk'n, hxm'.trans hxm.symm, hxk'.trans hxk.symm⟩

/-- **Property 4** of Example 3.2 (`main.tex` line 560):
$d(g(x), g(y)) = 2^{-1} \cdot d(x, y)$ for all $x, y \in \mathbb{N}$. -/
theorem ex32_property_4 (x y : ℕ) :
    ex32Dist (ex32Map x) (ex32Map y) = (1 / 2 : ℝ) * ex32Dist x y := by
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [ex32Map_apply, ex32Dist_apply, Nat.add_right_cancel_iff,
      ite_eq_right_iff.mpr fun h ↦ absurd h hxy, pow_succ']

/-- **Property 5** of Example 3.2 (`main.tex` line 562):
$(\mathbb{N}, \mathcal{T}(d))$ is a compact $T_1$-space whose open sets are precisely $\emptyset$
and the cofinite subsets of $\mathbb{N}$. -/
theorem ex32_property_5 :
    @CompactSpace ℕ (Metric.weakMetricTopology ex32Dist) ∧
      @T1Space ℕ (Metric.weakMetricTopology ex32Dist) ∧
      ∀ U : Set ℕ, @IsOpen ℕ (Metric.weakMetricTopology ex32Dist) U ↔ U = ∅ ∨ Uᶜ.Finite := by
  let _ : TopologicalSpace ℕ := Metric.weakMetricTopology ex32Dist
  have hopen_iff : ∀ U : Set ℕ, IsOpen U ↔ U = ∅ ∨ Uᶜ.Finite := by
    intro U
    rw [Metric.isOpen_weakMetricTopology_iff]
    refine ⟨fun hU ↦ ?_, fun hU x hxU ↦ ?_⟩
    · by_cases hempty : U = ∅
      · exact Or.inl hempty
      · right
        obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hempty
        obtain ⟨r, hr, hball⟩ := hU x₀ hx₀
        obtain ⟨M, hM⟩ := exists_half_pow_lt hr
        have hsub : Uᶜ ⊆ Set.Iic M := by
          intro y hy
          by_contra hgt
          have hMy : M < y := Nat.not_le.mp hgt
          have hy_ball : y ∈ QuasiUniformity.forwardOpenBall ex32Dist x₀ r := by
            rw [QuasiUniformity.mem_forwardOpenBall, ex32Dist_apply]
            split_ifs
            · exact hr
            · exact (half_pow_antitone hMy.le).trans_lt hM
          exact hy (hball hy_ball)
        exact (Set.finite_Iic M).subset hsub
    · rcases hU with rfl | hfin
      · exact absurd hxU (Set.notMem_empty x)
      · obtain ⟨M, hM⟩ := hfin.bddAbove
        refine ⟨(1 / 2 : ℝ) ^ (M + 1), half_pow_pos (M + 1), fun y hy ↦ ?_⟩
        rw [QuasiUniformity.mem_forwardOpenBall, ex32Dist_apply] at hy
        by_cases hxy : x = y
        · rwa [← hxy]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy] at hy
          by_contra hyU
          have hyM : y ≤ M := hM hyU
          have hle : (1 / 2 : ℝ) ^ (M + 1) ≤ (1 / 2 : ℝ) ^ y :=
            half_pow_antitone (Nat.le_succ_of_le hyM)
          linarith
  have ht1 : T1Space ℕ := by
    rw [t1Space_iff_exists_open]
    intro x y hxy
    refine ⟨{y}ᶜ, (hopen_iff {y}ᶜ).mpr (Or.inr ?_), hxy, fun hy ↦ hy rfl⟩
    rw [compl_compl]
    exact Set.finite_singleton y
  have hcompact : CompactSpace ℕ := by
    refine ⟨isCompact_iff_finite_subcover.mpr fun U hU_open hU_cov ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hU_cov (Set.mem_univ (0 : ℕ)))
    have hfin : (U i₀)ᶜ.Finite := by
      rcases (hopen_iff (U i₀)).mp (hU_open i₀) with hempty | hfin
      · rw [hempty] at hi₀
        exact absurd hi₀ (Set.notMem_empty 0)
      · exact hfin
    have hex : ∀ y ∈ hfin.toFinset, ∃ i, y ∈ U i := fun y _ ↦
      Set.mem_iUnion.mp (hU_cov (Set.mem_univ y))
    choose f hf using hex
    classical
    refine ⟨insert i₀ (hfin.toFinset.attach.image fun y ↦ f y.1 y.2), fun x _ ↦ ?_⟩
    by_cases hx0 : x ∈ U i₀
    · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hx0⟩
    · have hxF : x ∈ hfin.toFinset := hfin.mem_toFinset.mpr hx0
      refine Set.mem_iUnion₂.mpr ⟨f x hxF, Finset.mem_insert_of_mem ?_, hf x hxF⟩
      exact Finset.mem_image.mpr ⟨⟨x, hxF⟩, Finset.mem_attach _ _, rfl⟩
  exact ⟨hcompact, ht1, hopen_iff⟩

/-- The quasimetric of Example 3.2 is not an $H$-distance: for $0 \ne 1$,
$d(0, z) + d(1, z) = 2^{1 - z} \to 0$ as $z \to \infty$. -/
theorem ex32Dist_not_isHDistance : ¬ IsHDistance ex32Dist := by
  rw [isHDistance_iff]
  rintro ⟨_, hH⟩
  obtain ⟨δ, hδ, hbound⟩ := hH (zero_ne_one (α := ℕ))
  obtain ⟨N, hN⟩ := exists_half_pow_lt (half_pos hδ)
  let z := max N 2
  have hz0 : (0 : ℕ) ≠ z := by omega
  have hz1 : (1 : ℕ) ≠ z := by omega
  have hle := hbound z
  rw [ex32Dist_of_ne hz0, ex32Dist_of_ne hz1] at hle
  have hpow : (1 / 2 : ℝ) ^ z ≤ (1 / 2 : ℝ) ^ N := half_pow_antitone (le_max_left N 2)
  linarith

/-- The quasimetric space of Example 3.2 is not dislocated complete (Section 4,
line 915): the sequence $u_n = n$ is Cauchy, yet $d(n, x) + d(x, n) \ge 2^{-x}$ for all
$n > x$. -/
theorem ex32Dist_not_isDislocatedComplete : ¬ IsDislocatedComplete ex32Dist := by
  rw [isDislocatedComplete_iff]
  intro hdisc
  have hcauchy : IsCauchySeq ex32Dist (fun n : ℕ ↦ n) := by
    rw [isCauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_half_pow_lt hε
    refine ⟨N, fun m n _ hn ↦ ?_⟩
    simp only [ex32Dist_apply]
    split_ifs
    · exact hε
    · exact (half_pow_antitone hn).trans_lt hN
  obtain ⟨x, hx⟩ := hdisc (fun n : ℕ ↦ n) hcauchy
  rw [dislocatedConvergesTo_iff, Metric.tendsto_atTop] at hx
  obtain ⟨N, hN⟩ := hx ((1 / 2 : ℝ) ^ (x + 1)) (half_pow_pos (x + 1))
  let n := max N (x + 1)
  have hnx : n ≠ x := by omega
  have h1 := hN n (le_max_left N (x + 1))
  simp only [Metric.sumSymmetrizeDist_def, ex32Dist_of_ne hnx, ex32Dist_of_ne hnx.symm,
    Real.dist_eq, sub_zero] at h1
  have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ x + (1 / 2 : ℝ) ^ n := by positivity
  rw [abs_of_nonneg hnonneg] at h1
  have hpow : (1 / 2 : ℝ) ^ x = (1 / 2 : ℝ) ^ (x + 1) + (1 / 2 : ℝ) ^ (x + 1) := by
    rw [pow_succ']
    ring
  linarith [half_pow_pos n, half_pow_pos (x + 1)]

end Example32

end Papers.arxiv_1701_00519
