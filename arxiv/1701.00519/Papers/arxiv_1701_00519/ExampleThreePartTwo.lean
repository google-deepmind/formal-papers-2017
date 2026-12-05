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

public import Papers.arxiv_1701_00519.ExampleThree
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Tactic

/-!
# Example 3.3 (Part II): Continuity, Metrizability, and Non-Convergent Picard Orbits

This module completes the formalization of Example 3.3 (`\label{E3.3}`, lines 730–757) from
Mitrofan M. Choban and Vasile Berinde, *Two open problems in the fixed point theory of
contractive type mappings on first-countable quasimetric spaces* (`arXiv:1701.00519v1`),
verified under standard Lean axioms.

## Main declarations

- `ex33_property_3`: $\varphi$ is $\mathcal{T}(d)$-continuous, $2$-Lipschitzian, nonexpansive on
  $\mathbb{N}_+$, and strictly contractive on distinct points of $\mathbb{N}_+$ with
  $d(\varphi(x), \varphi(y)) < 1$.
- `ex33_property_4`: $\lim_{n \to \infty} d(\varphi^n(x), \varphi^{n+1}(x)) = 0$ for all
  $x \in X$.
- `ex33_property_5`: $(X, \mathcal{T}(d))$ is completely metrizable (`MetrizableSpace` and
  `PolishSpace`).
- `ex33_property_6`: existence of a strictly increasing closed discrete sequence in
  $(X, \mathcal{T}(d))$.
- `ex33_property_7`: both $\mu$ and $\nu$ are accumulation points of every Picard orbit
  $O(m, \varphi)$ ($m \in \mathbb{N}_+$).
- `ex33_property_8`: the Picard orbit $O(1, \varphi)$ is not convergent in $(X, d)$.

## Source correspondence

- `main.tex`, Example 3.3 (`\label{E3.3}`, Properties 3–8,
  lines 730–757).
-/

public section

open Filter Function PaperLib Set TopologicalSpace Topology

namespace Papers.arxiv_1701_00519

/-! ### Properties 3–8: Continuity, Metrizability, Closed Discrete Sequence, and Orbits -/

section PropertiesThreeToEight

private lemma ex33Dist_mu_succ_le_two_mul (m : ℕ+) :
    ex33Dist (Sum.inl true) (Sum.inr (m + 1)) ≤ 2 * ex33Dist (Sum.inl true) (Sum.inr m) := by
  let n := ex33Block m; let k := ex33K n
  have hlo := ex33I_ex33Block_le m; have hhi := lt_ex33I_ex33Block_succ m
  have hcast : ((m + 1 : ℕ+) : ℕ) = (m : ℕ) + 1 := rfl
  rcases lt_trichotomy (m : ℕ) k with hlt | heq | hgt
  · rw [ex33Dist_mu_of_lt hlt]
    have hge_inv : ((m : ℝ)⁻¹) ≤ min 1 (harmonicPartial (ex33I n) m) :=
      le_min (inv_le_one_of_one_le₀ (by exact_mod_cast m.2))
        ((harmonicPartial_self (m : ℕ)).symm.trans_le (harmonicPartial_anti_left hlo))
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hm1_eq | hm1_lt
    · have hblk1 : ex33Block (m + 1) = n :=
        ex33Block_eq_of_mem (by dsimp [n] at *; omega)
          (by have := ex33K_lt_ex33I_succ n; dsimp [n, k] at *; simp; omega)
      rw [ex33Dist_mu_of_eq (by rw [hblk1, hcast]; dsimp [k] at *; omega)]
      rw [show (m : ℕ) = k - 1 by omega, min_eq_left (one_le_harmonicPartial_I_K_sub_one n)]
      norm_num
    · have hblk1 : ex33Block (m + 1) = n :=
        ex33Block_eq_of_mem (by rw [hcast]; dsimp [n] at *; omega)
          (by have := ex33K_lt_ex33I_succ n; rw [hcast]; dsimp [n, k] at *; omega)
      rw [ex33Dist_mu_of_lt (by rw [hblk1, hcast]; dsimp [n, k] at *; omega), hblk1, hcast,
        harmonicPartial_succ_right (by dsimp [n] at *; omega : ex33I n ≤ (m : ℕ) + 1)]
      have hinv_le : (((m : ℕ) + 1 : ℕ) : ℝ)⁻¹ ≤ ((m : ℝ)⁻¹) :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_succ (m : ℕ))
      have hterm_le : (((m : ℕ) + 1 : ℕ) : ℝ)⁻¹ ≤ harmonicPartial (ex33I n) m :=
        hinv_le.trans ((harmonicPartial_self (m : ℕ)).symm.trans_le (harmonicPartial_anti_left hlo))
      exact (min_one_le_min_one_add (add_nonneg (harmonicPartial_nonneg _ _) (by positivity))
        (harmonicPartial_nonneg _ _) (harmonicPartial_nonneg _ _)
        (Or.inl (add_le_add_right hterm_le _))).trans (by linarith)
  · rw [ex33Dist_mu_of_eq heq]; linarith [ex33Dist_le_one (Sum.inl true) (Sum.inr (m + 1))]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hhi) with hm1_eq | hm1_lt
    · have hblk1 : ex33Block (m + 1) = n + 1 := ex33Block_eq_of_mem
        (by dsimp [n] at *; omega)
        (by have := ex33I_strictMono (Nat.lt_succ_self (n + 1)); dsimp [n] at *; omega)
      have hlt_k1 : ((m + 1 : ℕ+) : ℕ) < ex33K (ex33Block (m + 1)) := by
        rw [hblk1, hcast]; have := ex33I_lt_ex33K (n + 1); dsimp [n] at *; omega
      have heq1 : (m : ℕ) + 1 = ex33I (ex33Block m + 1) := by omega
      rw [ex33Dist_mu_of_gt hgt, ex33Dist_mu_of_lt hlt_k1, hblk1, hcast, ← heq1]
      linarith [le_min (zero_le_one (α := ℝ))
        (harmonicPartial_nonneg ((m : ℕ) + 1) ((m : ℕ) + 1))]
    · have hm1_lt' : (m : ℕ) + 1 < ex33I (n + 1) := hm1_lt
      have hblk1 : ex33Block (m + 1) = n :=
        ex33Block_eq_of_mem (by dsimp [n] at *; omega) (by dsimp [n] at *; omega)
      rw [ex33Dist_mu_of_gt hgt,
        ex33Dist_mu_of_gt (by rw [hblk1, hcast]; dsimp [k] at hgt; dsimp [n] at *; omega),
        hblk1, hcast]
      refine (min_le_min_left 1
        (harmonicPartial_anti_left (c := ex33I (n + 1)) (Nat.le_succ _))).trans ?_
      linarith [le_min (zero_le_one (α := ℝ))
        (harmonicPartial_nonneg ((m : ℕ) + 1) (ex33I (n + 1)))]

private lemma ex33Dist_nu_succ_le_two_mul (m : ℕ+) :
    ex33Dist (Sum.inl false) (Sum.inr (m + 1)) ≤ 2 * ex33Dist (Sum.inl false) (Sum.inr m) := by
  let n := ex33Block m; let k := ex33K n
  have hlo := ex33I_ex33Block_le m; have hhi := lt_ex33I_ex33Block_succ m
  have hcast : ((m + 1 : ℕ+) : ℕ) = (m : ℕ) + 1 := rfl
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr
    (by have := one_le_ex33I n; have := ex33I_lt_ex33K n; dsimp [k]; omega)
  rcases lt_trichotomy (m : ℕ) k with hlt | heq | hgt
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hm1_eq | hm1_lt
    · have hblk1 : ex33Block (m + 1) = n := ex33Block_eq_of_mem
        (by dsimp [n] at *; omega)
        (by have := ex33K_lt_ex33I_succ n; dsimp [n, k] at *; simp; omega)
      rw [ex33Dist_nu_of_lt hlt,
        ex33Dist_nu_of_eq (by rw [hblk1, hcast]; dsimp [k] at hlt; dsimp [n] at *; omega),
        hblk1, show (m : ℕ) + 1 = k by omega, harmonicPartial_self,
        min_eq_right (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k)))]
      linarith [inv_pos.mpr hk_pos]
    · have hblk1 : ex33Block (m + 1) = n :=
        ex33Block_eq_of_mem (by rw [hcast]; dsimp [n] at *; omega)
          (by have := ex33K_lt_ex33I_succ n; rw [hcast]; dsimp [n, k] at *; omega)
      rw [ex33Dist_nu_of_lt hlt,
        ex33Dist_nu_of_lt (by rw [hblk1, hcast]; dsimp [k] at hlt; dsimp [n] at *; omega),
        hblk1, hcast]
      refine (min_le_min_left 1 (harmonicPartial_anti_left (c := k) (Nat.le_succ _))).trans ?_
      linarith [le_min (zero_le_one (α := ℝ)) (harmonicPartial_nonneg ((m : ℕ) + 1) k)]
  · have hblk1 : ex33Block (m + 1) = n := ex33Block_eq_of_mem
      (by rw [hcast]; dsimp [n] at *; omega)
      (by rw [hcast, heq]; exact ex33K_add_one_lt_ex33I_succ n)
    rw [ex33Dist_nu_of_eq heq,
      ex33Dist_nu_of_gt (by rw [hblk1, hcast]; dsimp [k] at heq; dsimp [n] at *; omega),
      hblk1, hcast, show (m : ℕ) + 1 = k + 1 by omega, harmonicPartial_succ_right (by omega),
      harmonicPartial_self]
    have hinv_le : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ ((k : ℝ)⁻¹) :=
      inv_anti₀ hk_pos (by exact_mod_cast Nat.le_succ k)
    exact (min_le_right _ _).trans (by linarith)
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hhi) with hm1_eq | hm1_lt
    · rw [ex33Dist_nu_of_gt hgt]
      have hm_eq : (m : ℕ) = ex33I (n + 1) - 1 := by dsimp [n] at *; omega
      have hge1 : 1 ≤ harmonicPartial k m := by
        have hsplit : harmonicPartial k (ex33I (n + 1)) =
            harmonicPartial k (ex33I (n + 1) - 1) + ((ex33I (n + 1) : ℝ)⁻¹) := by
          have hs : (ex33I (n + 1) - 1) + 1 = ex33I (n + 1) := by
            have := one_le_ex33I (n + 1); omega
          conv_lhs => rw [← hs]
          rw [harmonicPartial_succ_right (by dsimp [k]; have := ex33K_lt_ex33I_succ n; omega), hs]
        have hsplit2 : harmonicPartial k (ex33I (n + 1)) =
            ((k : ℝ)⁻¹) + harmonicPartial (k + 1) (ex33I (n + 1)) :=
          harmonicPartial_succ_left (by dsimp [k]; exact (ex33K_lt_ex33I_succ n).le)
        have hinv : ((ex33I (n + 1) : ℝ)⁻¹) < ((k : ℝ)⁻¹) := inv_strictAnti₀
          (Nat.cast_pos.mpr
            (by have := one_le_ex33I n; have := ex33I_lt_ex33K n; dsimp [k]; omega))
          (by exact_mod_cast ex33K_lt_ex33I_succ n)
        have h1 := one_le_harmonicPartial_K_add_one_I_succ n
        rw [hm_eq]; linarith
      rw [min_eq_left hge1]; linarith [ex33Dist_le_one (Sum.inl false) (Sum.inr (m + 1))]
    · have hm1_lt' : (m : ℕ) + 1 < ex33I (n + 1) := hm1_lt
      have hblk1 : ex33Block (m + 1) = n :=
        ex33Block_eq_of_mem (by dsimp [n] at *; omega) (by dsimp [n] at *; omega)
      rw [ex33Dist_nu_of_gt hgt,
        ex33Dist_nu_of_gt (by rw [hblk1, hcast]; dsimp [k] at hgt; dsimp [n] at *; omega),
        hblk1, hcast, harmonicPartial_succ_right (by dsimp [k] at hgt; dsimp [n] at *; omega)]
      have hinv_le : (((m : ℕ) + 1 : ℕ) : ℝ)⁻¹ ≤ ((m : ℝ)⁻¹) :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_succ (m : ℕ))
      have hterm_le : (((m : ℕ) + 1 : ℕ) : ℝ)⁻¹ ≤ harmonicPartial k m :=
        hinv_le.trans
          ((harmonicPartial_self (m : ℕ)).symm.trans_le (harmonicPartial_anti_left hgt.le))
      exact (min_one_le_min_one_add (add_nonneg (harmonicPartial_nonneg _ _) (by positivity))
        (harmonicPartial_nonneg k m) (harmonicPartial_nonneg k m)
        (Or.inl (add_le_add_right hterm_le _))).trans (by linarith)

private lemma harmonicPartial_succ_shift_lt {a b : ℕ} (hab : a < b) :
    harmonicPartial (a + 2) (b + 1) < harmonicPartial (a + 1) b := by
  have h1 : harmonicPartial (a + 1) (b + 1) =
      ((a + 1 : ℕ) : ℝ)⁻¹ + harmonicPartial (a + 2) (b + 1) := harmonicPartial_succ_left (by omega)
  have h2 : harmonicPartial (a + 1) (b + 1) =
      harmonicPartial (a + 1) b + ((b + 1 : ℕ) : ℝ)⁻¹ := harmonicPartial_succ_right (by omega)
  have hinv : ((b + 1 : ℕ) : ℝ)⁻¹ < ((a + 1 : ℕ) : ℝ)⁻¹ :=
    inv_strictAnti₀ (by positivity) (by exact_mod_cast (by omega : a + 1 < b + 1))
  linarith

/-- **Property 3** of Example 3.3 (`\label{E3.3}`, lines 730–734): $\varphi$ is
$\mathcal{T}(d)$-continuous, $2$-Lipschitzian, and strictly contractive on $\mathbb{N}_+$
whenever $d(\varphi(x), \varphi(y)) < 1$ (and nonexpansive everywhere on $\mathbb{N}_+$). -/
theorem ex33_property_3 :
    @Continuous Ex33Space Ex33Space (Metric.weakMetricTopology ex33Dist)
        (Metric.weakMetricTopology ex33Dist) ex33Map ∧
      IsLipschitzWith ex33Dist 2 ex33Map ∧
      (∀ x y : ℕ+, x ≠ y →
        ex33Dist (ex33Map (Sum.inr x)) (ex33Map (Sum.inr y)) ≤
          ex33Dist (Sum.inr x) (Sum.inr y)) ∧
      (∀ x y : ℕ+, x ≠ y →
        ex33Dist (ex33Map (Sum.inr x)) (ex33Map (Sum.inr y)) < 1 →
        ex33Dist (ex33Map (Sum.inr x)) (ex33Map (Sum.inr y)) <
          ex33Dist (Sum.inr x) (Sum.inr y)) := by
  have hsymm : ∀ u v : ℕ+, ex33Dist (Sum.inr u) (Sum.inr v) = ex33Dist (Sum.inr v) (Sum.inr u) :=
    fun u v ↦ by simp [ex33Dist_inr_inr, abs_sub_comm]
  have hnonexp : ∀ x y : ℕ+, x ≠ y →
      ex33Dist (ex33Map (Sum.inr x)) (ex33Map (Sum.inr y)) ≤
        ex33Dist (Sum.inr x) (Sum.inr y) := by
    intro x y hxy
    wlog hlt : (x : ℕ) < (y : ℕ) generalizing x y
    · have hgt : (y : ℕ) < (x : ℕ) :=
        lt_of_le_of_ne (Nat.not_lt.mp hlt) fun h ↦ hxy (Subtype.ext h.symm)
      simpa [ex33Map_inr, hsymm] using this y x hxy.symm hgt
    simp only [ex33Map_inr]
    rw [ex33Dist_inr_inr_of_lt (by change (x : ℕ) + 1 < (y : ℕ) + 1; omega),
      ex33Dist_inr_inr_of_lt hlt]
    exact min_le_min_left 1
      (by simpa [Nat.add_assoc] using (harmonicPartial_succ_shift_lt hlt).le)
  have hstrict : ∀ x y : ℕ+, x ≠ y →
      ex33Dist (ex33Map (Sum.inr x)) (ex33Map (Sum.inr y)) < 1 →
      ex33Dist (ex33Map (Sum.inr x)) (ex33Map (Sum.inr y)) <
        ex33Dist (Sum.inr x) (Sum.inr y) := by
    intro x y hxy hlt1
    wlog hlt : (x : ℕ) < (y : ℕ) generalizing x y
    · have hgt : (y : ℕ) < (x : ℕ) :=
        lt_of_le_of_ne (Nat.not_lt.mp hlt) fun h ↦ hxy (Subtype.ext h.symm)
      simpa [ex33Map_inr, hsymm] using
        this y x hxy.symm (by simpa [ex33Map_inr, hsymm] using hlt1) hgt
    simp only [ex33Map_inr] at hlt1 ⊢
    rw [ex33Dist_inr_inr_of_lt (by change (x : ℕ) + 1 < (y : ℕ) + 1; omega)] at hlt1 ⊢
    rw [ex33Dist_inr_inr_of_lt hlt]
    have hs : harmonicPartial (((x + 1 : ℕ+) : ℕ) + 1) ((y + 1 : ℕ+) : ℕ) < 1 := by
      by_contra hge; push Not at hge; rw [min_eq_left hge] at hlt1; exact lt_irrefl 1 hlt1
    rw [min_eq_right hs.le]
    exact lt_min hs (by simpa [Nat.add_assoc] using harmonicPartial_succ_shift_lt hlt)
  have hlip : IsLipschitzWith ex33Dist 2 ex33Map := by
    rw [isLipschitzWith_iff]; refine ⟨by norm_num, fun x y ↦ ?_⟩
    cases x with
    | inl b₁ =>
      cases y with
      | inl b₂ =>
        simp only [ex33Map_inl]; linarith [ex33Dist_nonneg (Sum.inl b₁) (Sum.inl b₂)]
      | inr m =>
        simp only [ex33Map_inl, ex33Map_inr]
        cases b₁
        · exact ex33Dist_nu_succ_le_two_mul m
        · exact ex33Dist_mu_succ_le_two_mul m
    | inr a =>
      cases y with
      | inl _ => simp only [ex33Map_inr, ex33Map_inl, ex33Dist_inr_inl]; norm_num
      | inr b =>
        by_cases hab : a = b; · subst hab; simp
        · linarith [hnonexp a b hab, ex33Dist_nonneg (Sum.inr a) (Sum.inr b)]
  exact ⟨hlip.continuous_weakMetricTopology ex33Dist_isHDistance.isDistance, hlip, hnonexp, hstrict⟩

/-- **Property 4** of Example 3.3 (`\label{E3.3}`, line 736):
$\lim_{n \to \infty} d(\varphi^n(x), \varphi^{n+1}(x)) = 0$ for every $x \in X$. -/
theorem ex33_property_4 (x : Ex33Space) :
    Tendsto (fun n ↦ ex33Dist (ex33Map^[n] x) (ex33Map^[n + 1] x)) atTop (nhds 0) := by
  cases x with
  | inl b => simp [ex33Map_iterate_inl]
  | inr m =>
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ ex33Dist_nonneg _ _) (fun n ↦ ?_)
    simp only [ex33Map_iterate_inr]
    rw [ex33Dist_inr_inr_of_lt (by simp)]
    refine (min_le_right _ _).trans ?_
    have heq : ((ex33AddNat m n : ℕ+) : ℕ) + 1 = ((ex33AddNat m (n + 1) : ℕ+) : ℕ) := rfl
    rw [heq, harmonicPartial_self, one_div]
    exact inv_anti₀ (by positivity) (by exact_mod_cast (by simp : n + 1 ≤ (m : ℕ) + n + 1))

private noncomputable def ex33Scale (b : Bool) (m : ℕ+) : ℝ :=
  min 1 (2 * ex33Dist (Sum.inl b) (Sum.inr m))

private lemma ex33Scale_pos (b : Bool) (m : ℕ+) : 0 < ex33Scale b m :=
  lt_min zero_lt_one (mul_pos zero_lt_two
    ((by positivity : (0 : ℝ) < (((m : ℕ) + 1 : ℕ) : ℝ)⁻¹).trans_le
      (inv_add_one_le_ex33Dist_inl_inr b m)))

private lemma ex33Scale_le_one (b : Bool) (m : ℕ+) : ex33Scale b m ≤ 1 := min_le_left _ _

private lemma ex33Scale_true_or_false_eq_one (m : ℕ+) :
    ex33Scale true m = 1 ∨ ex33Scale false m = 1 := by
  have hsum := one_le_ex33Dist_mu_add_nu m
  rcases le_total (1 / 2 : ℝ) (ex33Dist (Sum.inl true) (Sum.inr m)) with ht | hf
  · exact Or.inl (min_eq_left (by linarith))
  · exact Or.inr (min_eq_left (by linarith))

private noncomputable def ex33Comp : Ex33Space → Fin 3
  | .inl true => 0 | .inl false => 1
  | .inr m => if ex33Scale true m < 1 then 0 else if ex33Scale false m < 1 then 1 else 2

private noncomputable def ex33Rad : Ex33Space → ℝ
  | .inl _ => 0
  | .inr m => if ex33Scale true m < 1 then ex33Scale true m
              else if ex33Scale false m < 1 then ex33Scale false m else 1

private lemma ex33Rad_nonneg (x : Ex33Space) : 0 ≤ ex33Rad x := by
  cases x with | inl _ => simp [ex33Rad] | inr m =>
    simp only [ex33Rad]; split_ifs <;> first | exact (ex33Scale_pos _ _).le | exact zero_le_one

private lemma ex33Rad_pos_of_inr (m : ℕ+) : 0 < ex33Rad (Sum.inr m) := by
  simp only [ex33Rad]; split_ifs <;> first | exact ex33Scale_pos _ _ | exact zero_lt_one

private lemma ex33Rad_le_one (x : Ex33Space) : ex33Rad x ≤ 1 := by
  cases x with | inl _ => simp [ex33Rad] | inr m =>
    simp only [ex33Rad]; split_ifs <;> first | exact ex33Scale_le_one _ _ | exact le_rfl

private noncomputable def ex33Metric (x y : Ex33Space) : ℝ :=
  if x = y then 0 else if ex33Comp x = ex33Comp y then max (ex33Rad x) (ex33Rad y) else 1

private lemma ex33Metric_self (x : Ex33Space) : ex33Metric x x = 0 := by simp [ex33Metric]

private lemma ex33Metric_comm (x y : Ex33Space) : ex33Metric x y = ex33Metric y x := by
  by_cases hxy : x = y; · subst hxy; simp
  simp only [ex33Metric, ite_eq_right_iff.mpr fun h ↦ absurd h hxy, eq_comm, max_comm]

private lemma ex33Metric_nonneg (x y : Ex33Space) : 0 ≤ ex33Metric x y := by
  simp only [ex33Metric]; split_ifs <;> first
    | exact le_rfl | exact le_max_of_le_left (ex33Rad_nonneg _) | exact zero_le_one

private lemma ex33Metric_triangle (x y z : Ex33Space) :
    ex33Metric x z ≤ ex33Metric x y + ex33Metric y z := by
  by_cases hxy : x = y; · subst hxy; simp [ex33Metric_self]
  by_cases hyz : y = z; · subst hyz; simp [ex33Metric_self]
  by_cases hxz : x = z
  · subst hxz; rw [ex33Metric_self]
    exact add_nonneg (ex33Metric_nonneg _ _) (ex33Metric_nonneg _ _)
  simp only [ex33Metric, ite_eq_right_iff.mpr fun h ↦ absurd h hxy,
    ite_eq_right_iff.mpr fun h ↦ absurd h hyz, ite_eq_right_iff.mpr fun h ↦ absurd h hxz]
  by_cases hc1 : ex33Comp x = ex33Comp y
  · by_cases hc2 : ex33Comp y = ex33Comp z
    · simp only [hc1, hc2, ↓reduceIte]
      exact (max_le ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_right _ _).trans (le_max_right _ _))).trans
        (max_le_add_of_nonneg (le_max_of_le_left (ex33Rad_nonneg x))
          (le_max_of_le_left (ex33Rad_nonneg y)))
    · simp only [hc2, ↓reduceIte]; split_ifs
      · linarith [max_le (ex33Rad_le_one x) (ex33Rad_le_one z),
          (ex33Rad_nonneg y).trans (le_max_right (ex33Rad x) (ex33Rad y))]
      · linarith [(ex33Rad_nonneg y).trans (le_max_right (ex33Rad x) (ex33Rad y))]
  · simp only [hc1, ↓reduceIte]; split_ifs
    · linarith [max_le (ex33Rad_le_one x) (ex33Rad_le_one z),
        (ex33Rad_nonneg z).trans (le_max_right (ex33Rad y) (ex33Rad z))]
    · linarith [max_le (ex33Rad_le_one x) (ex33Rad_le_one z)]
    · linarith [(ex33Rad_nonneg z).trans (le_max_right (ex33Rad y) (ex33Rad z))]
    · norm_num

private lemma ex33Metric_eq_zero (x y : Ex33Space) (h : ex33Metric x y = 0) : x = y := by
  by_contra hne
  simp only [ex33Metric, ite_eq_right_iff.mpr fun e ↦ absurd e hne] at h
  split_ifs at h
  · cases x with
    | inl b => cases y with
      | inl b' => cases b <;> cases b' <;> simp [ex33Comp] at *
      | inr m =>
        linarith [ex33Rad_pos_of_inr m, le_max_right (ex33Rad (Sum.inl b)) (ex33Rad (Sum.inr m))]
    | inr m => linarith [ex33Rad_pos_of_inr m, le_max_left (ex33Rad (Sum.inr m)) (ex33Rad y)]
  · norm_num at h

@[instance_reducible]
private noncomputable def ex33MetricSpace : MetricSpace Ex33Space :=
  let _ : TopologicalSpace Ex33Space := Metric.weakMetricTopology ex33Dist
  MetricSpace.ofDistTopology ex33Metric ex33Metric_self ex33Metric_comm
    ex33Metric_triangle (fun s ↦ by
      rw [Metric.isOpen_weakMetricTopology_iff]
      refine ⟨fun hs x hx ↦ ?_, fun hs x hx ↦ ?_⟩
      · obtain ⟨r, hr, hball⟩ := hs x hx
        cases x with
        | inl b =>
          refine ⟨min 1 (2 * r), lt_min zero_lt_one (by linarith), fun y hy ↦ hball ?_⟩
          rw [QuasiUniformity.mem_forwardOpenBall]
          by_cases hxy : Sum.inl b = y; · subst hxy; simp [hr]
          simp only [ex33Metric, ite_eq_right_iff.mpr fun h ↦ absurd h hxy] at hy
          have hc : ex33Comp (Sum.inl b) = ex33Comp y := by
            by_contra hne; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hy
            linarith [min_le_left (1 : ℝ) (2 * r)]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h] at hy
          cases y with
          | inl b' => cases b <;> cases b' <;> simp [ex33Comp] at hc hxy
          | inr m =>
            have hlt1 : ex33Scale b m < 1 := by
              cases b <;> dsimp [ex33Comp] at hc <;> split_ifs at hc <;> simp_all
            have hrad : ex33Rad (Sum.inr m) = ex33Scale b m := by
              cases b <;> dsimp [ex33Comp, ex33Rad] at hc ⊢ <;> split_ifs at hc ⊢ <;> simp_all
            have hsc : ex33Scale b m < 2 * r := by
              rw [← hrad]; simp only [ex33Rad] at hy
              exact (le_max_right _ _).trans_lt (hy.trans_le (min_le_right (1 : ℝ) (2 * r)))
            have h2d : 2 * ex33Dist (Sum.inl b) (Sum.inr m) < 1 := by
              rw [ex33Scale, min_lt_iff] at hlt1; rcases hlt1 with h1 | h2
              · exact absurd h1 (lt_irrefl 1)
              · exact h2
            rw [ex33Scale, min_eq_right h2d.le] at hsc; linarith
        | inr m =>
          refine ⟨ex33Rad (Sum.inr m), ex33Rad_pos_of_inr m, fun y hy ↦ ?_⟩
          have hy_eq : Sum.inr m = y := by
            by_contra hne
            simp only [ex33Metric, ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hy
            split_ifs at hy
            · linarith [le_max_left (ex33Rad (Sum.inr m)) (ex33Rad y)]
            · linarith [ex33Rad_le_one (Sum.inr m)]
          rwa [← hy_eq]
      · obtain ⟨ε, hε, hball⟩ := hs x hx
        cases x with
        | inl b =>
          refine ⟨min (1 / 2 : ℝ) (ε / 2), lt_min (by norm_num) (half_pos hε),
            fun y hy ↦ hball y ?_⟩
          rw [QuasiUniformity.mem_forwardOpenBall] at hy
          by_cases hxy : Sum.inl b = y; · subst hxy; simpa [ex33Metric_self] using hε
          simp only [ex33Metric, ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
          cases y with
          | inl b' =>
            have hb : b ≠ b' := fun h ↦ hxy (congrArg Sum.inl h)
            simp only [ex33Dist_inl_inl, ite_eq_right_iff.mpr fun h ↦ absurd h hb] at hy
            linarith [min_le_left (1 / 2 : ℝ) (ε / 2)]
          | inr m =>
            have hlt1 : ex33Scale b m < 1 := by
              rw [ex33Scale, min_lt_iff]; right
              linarith [hy.trans_le (min_le_left (1 / 2 : ℝ) (ε / 2))]
            have hsc_lt : ex33Scale b m < ε := (min_le_right _ _).trans_lt
              (by linarith [hy.trans_le (min_le_right (1 / 2 : ℝ) (ε / 2))])
            cases b
            · have hnot : ¬ ex33Scale true m < 1 := by
                rcases ex33Scale_true_or_false_eq_one m with ht | hf <;> linarith
              simp [ex33Comp, ex33Rad, hlt1, hnot, hsc_lt, hε]
            · simp [ex33Comp, ex33Rad, hlt1, hsc_lt, hε]
        | inr m =>
          refine ⟨(((m : ℕ) + 1 : ℕ) : ℝ)⁻¹, by positivity, fun y hy ↦ hball y ?_⟩
          rw [QuasiUniformity.mem_forwardOpenBall] at hy
          have hy_eq : y = Sum.inr m := by
            cases y with
            | inl _ =>
              simp only [ex33Dist_inr_inl] at hy
              have h1 : (((m : ℕ) + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
                inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ (m : ℕ) + 1))
              linarith
            | inr m' =>
              by_contra hne
              linarith [inv_add_one_le_ex33Dist_inr_of_ne (fun e ↦ hne (congrArg Sum.inr e.symm))]
          rw [hy_eq, ex33Metric_self]; exact hε) ex33Metric_eq_zero

private lemma ex33MetricSpace_complete :
    @CompleteSpace Ex33Space ex33MetricSpace.toUniformSpace := by
  let _ : MetricSpace Ex33Space := ex33MetricSpace
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨N₀, hN₀⟩ := hu (1 / 2 : ℝ) (by norm_num)
  have hcomp : ∀ n ≥ N₀, ex33Comp (u n) = ex33Comp (u N₀) := fun n hn ↦ by
    by_cases heq : u N₀ = u n; · rw [heq]
    have hlt : ex33Metric (u N₀) (u n) < 1 / 2 := hN₀ N₀ le_rfl n hn
    simp only [ex33Metric, ite_eq_right_iff.mpr fun h ↦ absurd h heq] at hlt
    by_contra hne; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne] at hlt; linarith
  by_cases hev_const : ∃ y : Ex33Space, ∃ N ≥ N₀, ∀ n ≥ N, u n = y
  · obtain ⟨y, N, _, hN⟩ := hev_const
    exact ⟨y, Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨N, fun n hn ↦ by simpa [hN n hn] using hε⟩⟩
  · push Not at hev_const
    have hrad_tendsto : Tendsto (fun n ↦ ex33Rad (u n)) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N₁, hN₁⟩ := hu ε hε
      refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
      obtain ⟨q, hqN, hq_ne⟩ := hev_const (u n) (max n (max N₀ N₁))
        (((le_max_left N₀ N₁).trans hn).trans (le_max_left n (max N₀ N₁)))
      have hlt : ex33Metric (u n) (u q) < ε := hN₁ n ((le_max_right N₀ N₁).trans hn)
        q ((le_max_right N₀ N₁).trans ((le_max_right n (max N₀ N₁)).trans hqN))
      have hcq : ex33Comp (u n) = ex33Comp (u q) :=
        (hcomp n ((le_max_left N₀ N₁).trans hn)).trans
          (hcomp q ((le_max_left N₀ N₁).trans ((le_max_right n (max N₀ N₁)).trans hqN))).symm
      simp only [ex33Metric, ite_eq_right_iff.mpr fun h ↦ absurd h hq_ne.symm,
        hcq, ↓reduceIte] at hlt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ex33Rad_nonneg _)]
      exact (le_max_left _ _).trans_lt hlt
    have hex_b : ∃ b : Bool, ex33Comp (u N₀) = ex33Comp (Sum.inl b) := by
      have hne2 : ex33Comp (u N₀) ≠ 2 := by
        intro h2; rw [Metric.tendsto_atTop] at hrad_tendsto
        obtain ⟨N, hN⟩ := hrad_tendsto (1 / 2 : ℝ) (by norm_num)
        let M := max N₀ N; have hcM := hcomp M (le_max_left N₀ N); rw [h2] at hcM
        have hrad1 : ex33Rad (u M) = 1 := by
          cases hval : u M with
          | inl b => rw [hval] at hcM; cases b <;> simp [ex33Comp] at hcM
          | inr m =>
            rw [hval] at hcM; simp only [ex33Comp, ex33Rad] at hcM ⊢
            split_ifs at hcM ⊢ <;> simp_all
        have h1 := hN M (le_max_right N₀ N)
        rw [hrad1, Real.dist_eq, sub_zero, abs_of_pos zero_lt_one] at h1; linarith
      match hval : ex33Comp (u N₀) with
      | 0 => exact ⟨true, rfl⟩
      | 1 => exact ⟨false, rfl⟩
      | 2 => exact absurd hval hne2
    obtain ⟨b, hb⟩ := hex_b
    refine ⟨Sum.inl b, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    rw [Metric.tendsto_atTop] at hrad_tendsto; obtain ⟨N₁, hN₁⟩ := hrad_tendsto ε hε
    refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
    by_cases hun : Sum.inl b = u n; · simpa [← hun] using hε
    have hcn : ex33Comp (Sum.inl b) = ex33Comp (u n) :=
      hb.symm.trans (hcomp n ((le_max_left N₀ N₁).trans hn)).symm
    rw [dist_comm]; change ex33Metric (Sum.inl b) (u n) < ε
    simp only [ex33Metric, ite_eq_right_iff.mpr fun h ↦ absurd h hun, hcn, ↓reduceIte]
    rw [show ex33Rad (Sum.inl b) = 0 from rfl, max_eq_right (ex33Rad_nonneg (u n))]
    have h1 := hN₁ n ((le_max_right N₀ N₁).trans hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (ex33Rad_nonneg _)] at h1

/-- **Property 5** of Example 3.3 (`\label{E3.3}`, lines 739–743): $(X, \mathcal{T}(d))$ is
completely metrizable (`MetrizableSpace` and `PolishSpace`). -/
theorem ex33_property_5 :
    @TopologicalSpace.MetrizableSpace Ex33Space (Metric.weakMetricTopology ex33Dist) ∧
      @PolishSpace Ex33Space (Metric.weakMetricTopology ex33Dist) := by
  let _ : MetricSpace Ex33Space := ex33MetricSpace
  have : CompleteSpace Ex33Space := ex33MetricSpace_complete
  exact ⟨inferInstance, inferInstance⟩

private lemma seven_add_le_ex33I_add_two (n : ℕ) : 7 + n ≤ ex33I (n + 2) := by
  have hk0 : 2 ≤ ex33K 0 := by have := ex33I_lt_ex33K 0; rw [ex33I_zero] at this; omega
  have hi1 : 4 ≤ ex33I 1 := by
    have h := ex33K_add_one_lt_ex33I_succ 0; change ex33K 0 + 1 < ex33I 1 at h; omega
  have hk1 : 5 ≤ ex33K 1 := by have := ex33I_lt_ex33K 1; omega
  have hi2 : 7 ≤ ex33I 2 := by
    have h := ex33K_add_one_lt_ex33I_succ 1; change ex33K 1 + 1 < ex33I 2 at h; omega
  induction n with
  | zero => exact hi2
  | succ n ih =>
    have hstep : ex33I (n + 2) < ex33I (n + 1 + 2) := ex33I_strictMono (Nat.lt_succ_self (n + 2))
    omega

private lemma exists_ex33_mid_element (n : ℕ) :
    ∃ x : ℕ+, ex33I (n + 2) ≤ (x : ℕ) ∧ (x : ℕ) < ex33K (n + 2) ∧
      1 / 4 ≤ ex33Dist (Sum.inl true) (Sum.inr x) ∧
      1 / 4 ≤ ex33Dist (Sum.inl false) (Sum.inr x) := by
  let a := ex33I (n + 2); let k := ex33K (n + 2)
  have ha7 : 7 ≤ a := by have := seven_add_le_ex33I_add_two n; dsimp [a]; omega
  have hex : ∃ c : ℕ, a ≤ c ∧ 1 / 4 ≤ harmonicPartial a c :=
    ⟨k - 1, by have := ex33I_lt_ex33K (n + 2); dsimp [a, k]; omega,
      (by norm_num : (1 / 4 : ℝ) ≤ 1).trans (one_le_harmonicPartial_I_K_sub_one (n + 2))⟩
  let c := Nat.find hex
  have hc_ge : a ≤ c := (Nat.find_spec hex).1
  have hc_sum : 1 / 4 ≤ harmonicPartial a c := (Nat.find_spec hex).2
  have hc_le_k1 : c ≤ k - 1 :=
    Nat.find_min' hex ⟨by have := ex33I_lt_ex33K (n + 2); dsimp [a, k]; omega,
      (by norm_num : (1 / 4 : ℝ) ≤ 1).trans (one_le_harmonicPartial_I_K_sub_one (n + 2))⟩
  have ha_lt_c : a < c := by
    refine lt_of_le_of_ne hc_ge fun heq ↦ ?_
    have ha_inv : (a : ℝ)⁻¹ ≤ 1 / 7 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast ha7)
    have h1 := hc_sum; rw [← heq, harmonicPartial_self] at h1; linarith
  have hc_lt_k : c < k := by have := ex33I_lt_ex33K (n + 2); dsimp [a, k] at *; omega
  have hprev : harmonicPartial a (c - 1) < 1 / 4 := by
    by_contra hge; push Not at hge; exact Nat.find_min hex (by omega : c - 1 < c) ⟨by omega, hge⟩
  have hc_upper : harmonicPartial a c < 3 / 4 := by
    have hs : (c - 1) + 1 = c := by omega
    have hsp : harmonicPartial a c = harmonicPartial a (c - 1) + (c : ℝ)⁻¹ := by
      conv_lhs => rw [← hs]
      rw [harmonicPartial_succ_right (by omega), hs]
    have hc_inv : (c : ℝ)⁻¹ ≤ 1 / 7 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 7 ≤ c))
    linarith
  let x : ℕ+ := ⟨c, by omega⟩
  have hblk : ex33Block x = n + 2 :=
    ex33Block_eq_of_mem hc_ge (hc_lt_k.trans (ex33K_lt_ex33I_succ (n + 2)))
  refine ⟨x, hc_ge, hc_lt_k, ?_, ?_⟩
  · rw [ex33Dist_mu_of_lt (by dsimp [x, k] at *; rw [hblk]; exact hc_lt_k), hblk]
    exact le_min (by norm_num) hc_sum
  · rw [ex33Dist_nu_of_lt (by dsimp [x, k] at *; rw [hblk]; exact hc_lt_k), hblk]
    have htot := harmonicPartial_add_adjacent (by omega : a ≤ c + 1) hc_lt_k.le
    have hk_ge : 1 ≤ harmonicPartial a k :=
      (one_le_harmonicPartial_I_K_sub_one (n + 2)).trans (harmonicPartial_mono_right (by omega))
    dsimp [x, a, k] at *; exact le_min (by norm_num) (by linarith)

/-- **Property 6** of Example 3.3 (`\label{E3.3}`, lines 745–748): there exists a strictly
increasing closed discrete sequence $(x_n)_{n \ge 0}$ in $(X, \mathcal{T}(d))$. -/
theorem ex33_property_6 :
    ∃ x : ℕ → ℕ+, StrictMono x ∧
      @IsClosed Ex33Space (Metric.weakMetricTopology ex33Dist) (Set.range (fun n ↦ Sum.inr (x n))) ∧
      @DiscreteTopology ℕ
        (TopologicalSpace.induced (fun n ↦ Sum.inr (x n))
          (Metric.weakMetricTopology ex33Dist)) := by
  let _ : TopologicalSpace Ex33Space := Metric.weakMetricTopology ex33Dist
  have hqp : QuasiUniformity.IsQuasiPseudometric ex33Dist :=
    ⟨ex33Dist_isHDistance.isDistance.isPremetric,
      @Metric.IsT0QuasiMetric.triangle _ ex33Dist ex33_property_2⟩
  choose x hx_lo hx_hi hx_mu hx_nu using exists_ex33_mid_element
  have hmono : StrictMono x := strictMono_nat_of_lt_succ fun n ↦ by
    have h1 := hx_hi n; have h2 : ex33K (n + 2) < ex33I (n + 3) := ex33K_lt_ex33I_succ (n + 2)
    have h3 : ex33I (n + 3) ≤ (x (n + 1) : ℕ) := hx_lo (n + 1)
    exact_mod_cast (by omega : (x n : ℕ) < (x (n + 1) : ℕ))
  refine ⟨x, hmono, ?_, ?_⟩
  · rw [← isOpen_compl_iff, Metric.isOpen_weakMetricTopology_iff]
    intro y hy
    cases y with
    | inl b =>
      refine ⟨1 / 4, by norm_num, fun z hz hzr ↦ ?_⟩
      obtain ⟨n, rfl⟩ := hzr; rw [QuasiUniformity.mem_forwardOpenBall] at hz
      cases b
      · linarith [hx_nu n]
      · linarith [hx_mu n]
    | inr m =>
      refine ⟨(((m : ℕ) + 1 : ℕ) : ℝ)⁻¹, by positivity, fun z hz hzr ↦ ?_⟩
      rw [QuasiUniformity.mem_forwardOpenBall] at hz
      cases z with
      | inl _ =>
        simp only [ex33Dist_inr_inl] at hz
        have h1 : (((m : ℕ) + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ (m : ℕ) + 1))
        linarith
      | inr m' =>
        by_cases hmm' : m = m'; · subst hmm'; exact hy hzr
        linarith [inv_add_one_le_ex33Dist_inr_of_ne hmm']
  · let _ : TopologicalSpace ℕ :=
      TopologicalSpace.induced (fun n ↦ Sum.inr (x n)) (Metric.weakMetricTopology ex33Dist)
    refine discreteTopology_iff_singleton_mem_nhds.mpr fun n ↦
      IsOpen.mem_nhds (isOpen_induced_iff.mpr ?_) rfl
    refine ⟨QuasiUniformity.forwardOpenBall ex33Dist (Sum.inr (x n)) (((x n : ℕ) + 1 : ℕ) : ℝ)⁻¹,
      Metric.isOpen_forwardOpenBall_weakMetricTopology hqp _ _, ?_⟩
    ext k; simp only [Set.mem_preimage, QuasiUniformity.mem_forwardOpenBall, Set.mem_singleton_iff]
    refine ⟨fun hlt ↦ ?_, fun hk ↦ by
      subst hk; simp only [ex33Dist_self, Nat.cast_add, Nat.cast_one, inv_pos]; positivity⟩
    by_contra hkn; linarith [inv_add_one_le_ex33Dist_inr_of_ne (hmono.injective.ne (Ne.symm hkn))]

/-- **Property 7** of Example 3.3 (`\label{E3.3}`, lines 752–753): for every $m \in \mathbb{N}_+$,
both $\mu$ and $\nu$ are accumulation points of the Picard orbit $O(m, \varphi)$. -/
theorem ex33_property_7 (m : ℕ+) :
    @MapClusterPt Ex33Space (Metric.weakMetricTopology ex33Dist) ℕ (Sum.inl true) Filter.atTop
        (fun n ↦ ex33Map^[n] (Sum.inr m)) ∧
      @MapClusterPt Ex33Space (Metric.weakMetricTopology ex33Dist) ℕ (Sum.inl false) Filter.atTop
        (fun n ↦ ex33Map^[n] (Sum.inr m)) := by
  let _ : TopologicalSpace Ex33Space := Metric.weakMetricTopology ex33Dist
  have hqp : QuasiUniformity.IsQuasiPseudometric ex33Dist :=
    ⟨ex33Dist_isHDistance.isDistance.isPremetric,
      @Metric.IsT0QuasiMetric.triangle _ ex33Dist ex33_property_2⟩
  refine ⟨mapClusterPt_iff_frequently.mpr fun U hU ↦ ?_,
    mapClusterPt_iff_frequently.mpr fun U hU ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := (Metric.mem_nhds_weakMetricTopology_iff hqp).mp hU
    rw [Filter.frequently_atTop]; intro N
    let p := max ((m : ℕ) + N) (Nat.ceil r⁻¹ + 1)
    have hp_ge : (m : ℕ) + N ≤ ex33I p :=
      (le_max_left ((m : ℕ) + N) (Nat.ceil r⁻¹ + 1)).trans (by have := add_one_le_ex33I p; omega)
    let n := ex33I p - (m : ℕ)
    refine ⟨n, by omega, hball ?_⟩
    rw [QuasiUniformity.mem_forwardOpenBall, ex33Map_iterate_inr]
    have heq_i : ((ex33AddNat m n : ℕ+) : ℕ) = ex33I p := by change (m : ℕ) + n = ex33I p; omega
    have hblk : ex33Block (ex33AddNat m n) = p :=
      ex33Block_eq_of_mem (by omega) (by rw [heq_i]; exact ex33I_strictMono (Nat.lt_succ_self p))
    rw [ex33Dist_mu_of_lt (by rw [heq_i, hblk]; exact ex33I_lt_ex33K p), hblk, heq_i,
      harmonicPartial_self]
    refine (min_le_right _ _).trans_lt ?_
    have hr_lt : r⁻¹ < (ex33I p : ℝ) := by
      have hceil : r⁻¹ ≤ (Nat.ceil r⁻¹ : ℝ) := Nat.le_ceil r⁻¹
      have hp_real : ((Nat.ceil r⁻¹ + 1 : ℕ) : ℝ) ≤ (ex33I p : ℝ) := by
        exact_mod_cast (le_max_right ((m : ℕ) + N) (Nat.ceil r⁻¹ + 1)).trans
          (by have := add_one_le_ex33I p; omega)
      push_cast at hp_real; linarith
    exact inv_lt_of_inv_lt₀ hr hr_lt
  · obtain ⟨r, hr, hball⟩ := (Metric.mem_nhds_weakMetricTopology_iff hqp).mp hU
    rw [Filter.frequently_atTop]; intro N
    let p := max ((m : ℕ) + N) (Nat.ceil r⁻¹ + 1)
    have hp_ge : (m : ℕ) + N ≤ ex33K p :=
      ((le_max_left ((m : ℕ) + N) (Nat.ceil r⁻¹ + 1)).trans
        (by have := add_one_le_ex33I p; omega)).trans (ex33I_lt_ex33K p).le
    let n := ex33K p - (m : ℕ)
    refine ⟨n, by omega, hball ?_⟩
    rw [QuasiUniformity.mem_forwardOpenBall, ex33Map_iterate_inr]
    have heq_k : ((ex33AddNat m n : ℕ+) : ℕ) = ex33K p := by change (m : ℕ) + n = ex33K p; omega
    have hblk : ex33Block (ex33AddNat m n) = p :=
      ex33Block_eq_of_mem (by rw [heq_k]; exact (ex33I_lt_ex33K p).le)
        (by rw [heq_k]; exact ex33K_lt_ex33I_succ p)
    rw [ex33Dist_nu_of_eq (by rw [heq_k, hblk]), hblk]
    have hr_lt : r⁻¹ < (ex33K p : ℝ) := by
      have hceil : r⁻¹ ≤ (Nat.ceil r⁻¹ : ℝ) := Nat.le_ceil r⁻¹
      have hp_real : ((Nat.ceil r⁻¹ + 1 : ℕ) : ℝ) ≤ (ex33K p : ℝ) := by
        exact_mod_cast ((le_max_right ((m : ℕ) + N) (Nat.ceil r⁻¹ + 1)).trans
          (by have := add_one_le_ex33I p; omega)).trans (ex33I_lt_ex33K p).le
      push_cast at hp_real; linarith
    exact inv_lt_of_inv_lt₀ hr hr_lt

/-- **Property 8** of Example 3.3 (`\label{E3.3}`, line 756): the Picard orbit $O(1, \varphi)$
is not convergent in $(X, d)$. -/
theorem ex33_property_8 (x : Ex33Space) :
    ¬ ConvergesTo ex33Dist (fun n ↦ ex33Map^[n] (Sum.inr 1)) x := by
  intro hx
  let _ : TopologicalSpace Ex33Space := Metric.weakMetricTopology ex33Dist
  have _ : TopologicalSpace.MetrizableSpace Ex33Space := ex33_property_5.1
  have htend : Tendsto (fun n ↦ ex33Map^[n] (Sum.inr 1)) atTop (nhds x) :=
    hx.tendsto_weakMetricTopology
  have hcl_true : ClusterPt (Sum.inl true) (nhds x) := ClusterPt.mono (ex33_property_7 1).1 htend
  have hcl_false : ClusterPt (Sum.inl false) (nhds x) := ClusterPt.mono (ex33_property_7 1).2 htend
  have h1 : (Sum.inl true : Ex33Space) = x := eq_of_nhds_neBot hcl_true
  have h2 : (Sum.inl false : Ex33Space) = x := eq_of_nhds_neBot hcl_false
  cases h1.trans h2.symm

end PropertiesThreeToEight

end Papers.arxiv_1701_00519
