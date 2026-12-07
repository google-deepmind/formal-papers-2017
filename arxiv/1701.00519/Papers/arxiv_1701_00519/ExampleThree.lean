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

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Example 3.3 (Part I): Construction, $H$-Distance, Completeness, and Quasimetric Axioms

This module formalizes the harmonic-sum partition construction, the space
$X = \{\mu, \nu\} \cup \mathbb{N}_+$, the quasimetric $d$, the shift self-map $\varphi$, the
$H$-distance property, and Properties 1–2 of Example 3.3 (`main.tex`, lines 565–727) from
Mitrofan M. Choban and Vasile Berinde, *Two open problems in the fixed point theory of contractive
type mappings on first-countable quasimetric spaces* (`arXiv:1701.00519v1`),
verified under standard Lean axioms.

## Main declarations

- `harmonicPartial`, `ex33Seq`, `ex33I`, `ex33K`, `ex33Block`: harmonic partial sums
  $f(n) = \sum_{m=1}^n m^{-1}$, block-partition sequences $(i_n), (k_n)$ satisfying `(a)` and
  `(b)`, and the block index function.
- `Ex33Space`, `ex33Dist`, `ex33Map`, `ex33Map_fixedPt_iff`: the space
  $X = \{\mu, \nu\} \cup \mathbb{N}_+$ (`Bool ⊕ ℕ+`), the quasimetric $d$ of `(C1)`–`(C5)`, and
  the shift map $\varphi$ with $\mathrm{Fix}(\varphi) = \{\mu, \nu\}$.
- `ex33Dist_isHDistance`: $(X, d)$ is an $H$-distance space.
- `ex33_property_1`, `ex33_property_2`: completeness (`IsComplete ex33Dist`) and the
  $T_0$-quasimetric axioms (`Metric.IsT0QuasiMetric ex33Dist`, Cases 1–15).

## Source correspondence

- `main.tex`, Example 3.3 (lines 565–727).
-/

public section

open Filter Function PaperLib Set TopologicalSpace Topology

namespace Papers.arxiv_1701_00519

/-! ### Harmonic Partial Sums and Partition Sequences `(i_n), (k_n)` -/

section HarmonicPartition

/-- Partial harmonic sum $\sum_{m = a}^{b} m^{-1}$. -/
@[expose]
noncomputable def harmonicPartial (a b : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc a b, ((m : ℕ) : ℝ)⁻¹

/-- Definitional unfolding of `harmonicPartial`. -/
lemma harmonicPartial_def (a b : ℕ) :
    harmonicPartial a b = ∑ m ∈ Finset.Icc a b, ((m : ℕ) : ℝ)⁻¹ := rfl

lemma harmonicPartial_self (a : ℕ) : harmonicPartial a a = ((a : ℕ) : ℝ)⁻¹ := by
  simp [harmonicPartial_def]

lemma harmonicPartial_eq_zero_of_lt {a b : ℕ} (h : b < a) : harmonicPartial a b = 0 := by
  simp [harmonicPartial_def, Finset.Icc_eq_empty_of_lt h]

lemma harmonicPartial_nonneg (a b : ℕ) : 0 ≤ harmonicPartial a b :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

lemma harmonicPartial_mono_right {a b c : ℕ} (hbc : b ≤ c) :
    harmonicPartial a b ≤ harmonicPartial a c :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hbc) fun _ _ _ ↦ by positivity

lemma harmonicPartial_anti_left {a b c : ℕ} (hab : a ≤ b) :
    harmonicPartial b c ≤ harmonicPartial a c :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hab) fun _ _ _ ↦ by positivity

lemma harmonicPartial_add_adjacent {a b c : ℕ} (hab : a ≤ b + 1) (hbc : b ≤ c) :
    harmonicPartial a b + harmonicPartial (b + 1) c = harmonicPartial a c := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [harmonicPartial_eq_zero_of_lt (Nat.lt_succ_self b)]
  · have hunion : Finset.Icc a b ∪ Finset.Icc (b + 1) c = Finset.Icc a c := by
      ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [Finset.mem_Icc] at hm1 hm2; omega
    simp only [harmonicPartial_def, ← Finset.sum_union hdisj, hunion]

lemma harmonicPartial_succ_right {a b : ℕ} (hab : a ≤ b + 1) :
    harmonicPartial a (b + 1) = harmonicPartial a b + ((b + 1 : ℕ) : ℝ)⁻¹ := by
  rw [← harmonicPartial_add_adjacent (b := b) (c := b + 1) hab (Nat.le_succ b),
    harmonicPartial_self (b + 1)]

lemma harmonicPartial_succ_left {a b : ℕ} (hab : a ≤ b) :
    harmonicPartial a b = ((a : ℕ) : ℝ)⁻¹ + harmonicPartial (a + 1) b := by
  rw [← harmonicPartial_add_adjacent (a := a) (b := a) (c := b) (Nat.le_succ a) hab,
    harmonicPartial_self a]

lemma half_mul_le_harmonicPartial_two_pow (k : ℕ) :
    (k : ℝ) / 2 ≤ harmonicPartial 1 (2 ^ k) := by
  induction k with
  | zero => simp [harmonicPartial_self]
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have hsplit := harmonicPartial_add_adjacent (by omega : 1 ≤ 2 ^ k + 1)
      (by omega : 2 ^ k ≤ 2 ^ (k + 1))
    have hblock : (1 / 2 : ℝ) ≤ harmonicPartial (2 ^ k + 1) (2 ^ (k + 1)) := by
      have hcard : (Finset.Icc (2 ^ k + 1) (2 ^ (k + 1))).card = 2 ^ k := by
        rw [Nat.card_Icc]; omega
      have hterm : ∀ m ∈ Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)),
          ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ≤ ((m : ℕ) : ℝ)⁻¹ := fun m hm ↦
        inv_anti₀ (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hm).1; omega))
          (by exact_mod_cast (Finset.mem_Icc.mp hm).2)
      calc (1 / 2 : ℝ) = ((2 ^ k : ℕ) : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
            push_cast [pow_succ]; field_simp
        _ = ∑ _m ∈ Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)), ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ harmonicPartial (2 ^ k + 1) (2 ^ (k + 1)) := Finset.sum_le_sum hterm
    push_cast at ih ⊢; linarith

/-- Divergence of every harmonic tail $\sum_{m = a}^b m^{-1}$ for $a \ge 1$. -/
theorem exists_harmonicPartial_ge_one (a : ℕ) (ha : 1 ≤ a) :
    ∃ b : ℕ, a ≤ b ∧ 1 ≤ harmonicPartial a b := by
  let K := 2 * (Nat.ceil (harmonicPartial 1 (a - 1)) + 1) + a
  have haK : a ≤ 2 ^ K := le_trans (Nat.le_of_lt (Nat.lt_two_pow_self))
    (Nat.pow_le_pow_right (by norm_num) (by omega : a ≤ K))
  have hpowK : (K : ℝ) / 2 ≤ harmonicPartial 1 (2 ^ K) := half_mul_le_harmonicPartial_two_pow K
  have hceil : harmonicPartial 1 (a - 1) ≤ (Nat.ceil (harmonicPartial 1 (a - 1)) : ℝ) :=
    Nat.le_ceil _
  have hsplit := harmonicPartial_add_adjacent (by omega : 1 ≤ (a - 1) + 1)
    (by omega : a - 1 ≤ 2 ^ K)
  rw [Nat.sub_add_cancel ha] at hsplit
  have hK_real : ((2 * (Nat.ceil (harmonicPartial 1 (a - 1)) + 1) : ℕ) : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (by omega : 2 * (Nat.ceil (harmonicPartial 1 (a - 1)) + 1) ≤ K)
  push_cast at hK_real
  exact ⟨2 ^ K, haK, by linarith⟩

/-- Least integer $b \ge a$ such that $\sum_{m = a}^b m^{-1} \ge 1$. -/
@[expose]
noncomputable def nextHarmonicCut (a : ℕ) (ha : 1 ≤ a) : ℕ :=
  Nat.find (exists_harmonicPartial_ge_one a ha)

lemma le_nextHarmonicCut (a : ℕ) (ha : 1 ≤ a) : a ≤ nextHarmonicCut a ha :=
  (Nat.find_spec (exists_harmonicPartial_ge_one a ha)).1

private lemma one_le_harmonicPartial_nextHarmonicCut (a : ℕ) (ha : 1 ≤ a) :
    1 ≤ harmonicPartial a (nextHarmonicCut a ha) :=
  (Nat.find_spec (exists_harmonicPartial_ge_one a ha)).2

private lemma harmonicPartial_lt_one_of_lt_nextHarmonicCut {a c : ℕ} (ha : 1 ≤ a)
    (hac : a ≤ c) (hcb : c < nextHarmonicCut a ha) : harmonicPartial a c < 1 := by
  by_contra hge; push Not at hge
  exact Nat.find_min (exists_harmonicPartial_ge_one a ha) hcb ⟨hac, hge⟩

private lemma lt_nextHarmonicCut_of_two_le {a : ℕ} (ha : 2 ≤ a) :
    a < nextHarmonicCut a (by omega) := by
  refine lt_of_le_of_ne (le_nextHarmonicCut a (by omega)) fun heq ↦ ?_
  have h1 := one_le_harmonicPartial_nextHarmonicCut a (by omega)
  rw [← heq, harmonicPartial_self] at h1
  have hinv : ((a : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast ha)
  linarith

/-- Inductive construction of $(i_n, k_n)_{n \ge 0}$ in Example 3.3 (`main.tex`, lines 566–572),
with $i_0 = 1$. -/
@[expose]
noncomputable def ex33Seq : ℕ → {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 < p.2}
  | 0 => ⟨(1, nextHarmonicCut 1 le_rfl + 1), le_rfl,
      Nat.lt_succ_of_le (le_nextHarmonicCut 1 le_rfl)⟩
  | n + 1 =>
    let prev := ex33Seq n
    have hprev1 : 1 ≤ prev.1.1 := prev.2.1
    have hprev2 : prev.1.1 < prev.1.2 := prev.2.2
    have hk : 1 ≤ prev.1.2 + 1 := by omega
    let iNext := nextHarmonicCut (prev.1.2 + 1) hk
    have hiNext : prev.1.2 + 1 ≤ iNext := le_nextHarmonicCut (prev.1.2 + 1) hk
    ⟨(iNext, nextHarmonicCut iNext (by omega) + 1), by omega,
      Nat.lt_succ_of_le (le_nextHarmonicCut iNext (by omega))⟩

/-- Sequence $(i_n)_{n \ge 0}$ partitioning $\mathbb{N}_+$ in Example 3.3. -/
@[expose]
noncomputable def ex33I (n : ℕ) : ℕ := (ex33Seq n).1.1

/-- Midpoint sequence $(k_n)_{n \ge 0}$ in Example 3.3. -/
@[expose]
noncomputable def ex33K (n : ℕ) : ℕ := (ex33Seq n).1.2

lemma ex33I_zero : ex33I 0 = 1 := rfl
lemma one_le_ex33I (n : ℕ) : 1 ≤ ex33I n := (ex33Seq n).2.1
lemma ex33I_lt_ex33K (n : ℕ) : ex33I n < ex33K n := (ex33Seq n).2.2

private lemma ex33I_succ_eq (n : ℕ) :
    ex33I (n + 1) = nextHarmonicCut (ex33K n + 1) (by omega) := rfl

private lemma ex33K_eq (n : ℕ) :
    ex33K n = nextHarmonicCut (ex33I n) (one_le_ex33I n) + 1 := by
  cases n <;> rfl

lemma ex33K_add_one_lt_ex33I_succ (n : ℕ) : ex33K n + 1 < ex33I (n + 1) := by
  have := one_le_ex33I n; have := ex33I_lt_ex33K n
  rw [ex33I_succ_eq]; exact lt_nextHarmonicCut_of_two_le (by omega)

lemma ex33K_lt_ex33I_succ (n : ℕ) : ex33K n < ex33I (n + 1) := by
  have := ex33K_add_one_lt_ex33I_succ n; omega

lemma ex33I_strictMono : StrictMono ex33I :=
  strictMono_nat_of_lt_succ fun n ↦ (ex33I_lt_ex33K n).trans (ex33K_lt_ex33I_succ n)

lemma add_one_le_ex33I (n : ℕ) : n + 1 ≤ ex33I n := by
  induction n with
  | zero => simp [ex33I_zero]
  | succ n ih =>
    have hstep : ex33I n < ex33I (n + 1) := ex33I_strictMono (Nat.lt_add_one n)
    omega

lemma harmonicPartial_I_K_sub_two_lt_one (n : ℕ) :
    harmonicPartial (ex33I n) (ex33K n - 2) < 1 := by
  have hi := one_le_ex33I n
  rcases eq_or_lt_of_le hi with hi1 | hi2
  · have hi_eq : ex33I n = 1 := hi1.symm
    have hc : nextHarmonicCut 1 le_rfl = 1 :=
      le_antisymm (Nat.find_min' _ ⟨le_rfl, by simp [harmonicPartial_self]⟩)
        (le_nextHarmonicCut 1 le_rfl)
    simp [ex33K_eq, hi_eq, hc, harmonicPartial_eq_zero_of_lt]
  · set c := nextHarmonicCut (ex33I n) hi
    have hlt_c : ex33I n < c := lt_nextHarmonicCut_of_two_le hi2
    have hk_c : ex33K n = c + 1 := ex33K_eq n
    rw [hk_c, show c + 1 - 2 = c - 1 by omega]
    exact harmonicPartial_lt_one_of_lt_nextHarmonicCut hi (by omega) (by omega)

lemma one_le_harmonicPartial_I_K_sub_one (n : ℕ) :
    1 ≤ harmonicPartial (ex33I n) (ex33K n - 1) := by
  rw [ex33K_eq, Nat.add_sub_cancel]
  exact one_le_harmonicPartial_nextHarmonicCut (ex33I n) (one_le_ex33I n)

lemma one_le_harmonicPartial_K_add_one_I_succ (n : ℕ) :
    1 ≤ harmonicPartial (ex33K n + 1) (ex33I (n + 1)) := by
  rw [ex33I_succ_eq]; exact one_le_harmonicPartial_nextHarmonicCut (ex33K n + 1) (by omega)

lemma harmonicPartial_K_add_two_I_succ_lt_one (n : ℕ) :
    harmonicPartial (ex33K n + 2) (ex33I (n + 1)) < 1 := by
  have hlt := ex33K_add_one_lt_ex33I_succ n
  set c := nextHarmonicCut (ex33K n + 1) (by omega)
  have hi_c : ex33I (n + 1) = c := ex33I_succ_eq n
  have hmin : harmonicPartial (ex33K n + 1) (c - 1) < 1 :=
    harmonicPartial_lt_one_of_lt_nextHarmonicCut (by omega) (by omega) (by omega)
  have hsplit1 : harmonicPartial (ex33K n + 1) c =
      ((ex33K n + 1 : ℕ) : ℝ)⁻¹ + harmonicPartial (ex33K n + 2) c :=
    harmonicPartial_succ_left (by omega)
  have hsplit2 : harmonicPartial (ex33K n + 1) c =
      harmonicPartial (ex33K n + 1) (c - 1) + ((c : ℕ) : ℝ)⁻¹ := by
    have hs : (c - 1) + 1 = c := by omega
    conv_lhs => rw [← hs]
    rw [harmonicPartial_succ_right (by omega), hs]
  have hinv : ((c : ℕ) : ℝ)⁻¹ < ((ex33K n + 1 : ℕ) : ℝ)⁻¹ :=
    inv_strictAnti₀ (by positivity) (by exact_mod_cast (by omega : ex33K n + 1 < c))
  rw [hi_c]; linarith

lemma exists_ex33Block (m : ℕ+) : ∃ n : ℕ, (m : ℕ) < ex33I (n + 1) := by
  refine ⟨(m : ℕ), ?_⟩
  have h1 : (m : ℕ) < ex33I (m : ℕ) :=
    lt_of_lt_of_le (Nat.lt_add_one (m : ℕ)) (add_one_le_ex33I (m : ℕ))
  exact h1.trans (ex33I_strictMono (Nat.lt_add_one (m : ℕ)))

/-- Unique block index $n \in \mathbb{N}$ such that $i_n \le m < i_{n+1}$. -/
@[expose]
noncomputable def ex33Block (m : ℕ+) : ℕ :=
  Nat.find (exists_ex33Block m)

lemma lt_ex33I_ex33Block_succ (m : ℕ+) : (m : ℕ) < ex33I (ex33Block m + 1) :=
  Nat.find_spec (exists_ex33Block m)

lemma ex33I_ex33Block_le (m : ℕ+) : ex33I (ex33Block m) ≤ (m : ℕ) := by
  cases hb : ex33Block m with
  | zero => rw [ex33I_zero]; exact m.2
  | succ n =>
    by_contra hgt; push Not at hgt
    have hfind : Nat.find (exists_ex33Block m) ≤ n := Nat.find_min' (exists_ex33Block m) hgt
    change ex33Block m ≤ n at hfind
    omega

lemma ex33Block_eq_of_mem {m : ℕ+} {n : ℕ} (hlo : ex33I n ≤ (m : ℕ))
    (hhi : (m : ℕ) < ex33I (n + 1)) : ex33Block m = n := by
  apply le_antisymm
  · exact Nat.find_min' (exists_ex33Block m) hhi
  · by_contra hlt; push Not at hlt
    have hle : ex33I (ex33Block m + 1) ≤ ex33I n :=
      ex33I_strictMono.monotone (Nat.succ_le_of_lt hlt)
    have := lt_ex33I_ex33Block_succ m; omega

end HarmonicPartition

/-! ### Space, Quasimetric `ex33Dist`, and Self-Map `ex33Map` -/

section SpaceAndDistance

/-- Underlying space $X = \{\mu, \nu\} \cup \mathbb{N}_+$ of Example 3.3, where
`Sum.inl true` represents $\mu$, `Sum.inl false` represents $\nu$, and `Sum.inr m` represents
$m \in \mathbb{N}_+$. -/
abbrev Ex33Space := Bool ⊕ ℕ+

/-- Unclamped harmonic distance formula from $\mu$ to $m \in \mathbb{N}_+$ in `(C3)`–`(C5)`. -/
@[expose]
noncomputable def ex33RawMu (m : ℕ+) : ℝ :=
  let n := ex33Block m; let k := ex33K n
  if (m : ℕ) < k then harmonicPartial (ex33I n) m
  else if (m : ℕ) = k then 1 else harmonicPartial (m + 1) (ex33I (n + 1))

/-- Unclamped harmonic distance formula from $\nu$ to $m \in \mathbb{N}_+$ in `(C3)`–`(C5)`. -/
@[expose]
noncomputable def ex33RawNu (m : ℕ+) : ℝ :=
  let n := ex33Block m; let k := ex33K n
  if (m : ℕ) < k then harmonicPartial (m + 1) k
  else if (m : ℕ) = k then ((k : ℕ) : ℝ)⁻¹ else harmonicPartial k m

/-- The quasimetric $d : X \times X \to \mathbb{R}_+$ of Example 3.3 (`main.tex`, lines 583–598,
conditions `(C1)`–`(C5)`). -/
@[expose]
noncomputable def ex33Dist : Ex33Space → Ex33Space → ℝ
  | .inl b₁, .inl b₂ => if b₁ = b₂ then 0 else 1
  | .inl true, .inr m => min 1 (ex33RawMu m)
  | .inl false, .inr m => min 1 (ex33RawNu m)
  | .inr _, .inl _ => 1
  | .inr a, .inr b => min 1 |harmonicPartial 1 a - harmonicPartial 1 b|

/-- Definitional unfolding of `ex33Dist`. -/
lemma ex33Dist_def :
    ex33Dist = fun x y : Ex33Space ↦
      match x, y with
      | .inl b₁, .inl b₂ => if b₁ = b₂ then 0 else 1
      | .inl true, .inr m => min 1 (ex33RawMu m)
      | .inl false, .inr m => min 1 (ex33RawNu m)
      | .inr _, .inl _ => 1
      | .inr a, .inr b => min 1 |harmonicPartial 1 a - harmonicPartial 1 b| := rfl

@[simp, grind =]
lemma ex33Dist_self (x : Ex33Space) : ex33Dist x x = 0 := by cases x <;> simp [ex33Dist_def]

@[simp, grind =]
lemma ex33Dist_inl_inl (b₁ b₂ : Bool) :
    ex33Dist (Sum.inl b₁) (Sum.inl b₂) = if b₁ = b₂ then 0 else 1 := by simp [ex33Dist_def]

@[simp, grind =]
lemma ex33Dist_inr_inl (m : ℕ+) (b : Bool) : ex33Dist (Sum.inr m) (Sum.inl b) = 1 := by
  simp [ex33Dist_def]

@[simp, grind =]
lemma ex33Dist_inr_inr (a b : ℕ+) :
    ex33Dist (Sum.inr a) (Sum.inr b) = min 1 |harmonicPartial 1 a - harmonicPartial 1 b| := by
  simp [ex33Dist_def]

lemma ex33RawMu_of_lt {m : ℕ+} (h : (m : ℕ) < ex33K (ex33Block m)) :
    ex33RawMu m = harmonicPartial (ex33I (ex33Block m)) m := by simp [ex33RawMu, h]

lemma ex33RawMu_of_eq {m : ℕ+} (h : (m : ℕ) = ex33K (ex33Block m)) :
    ex33RawMu m = 1 := by simp [ex33RawMu, h]

lemma ex33RawMu_of_gt {m : ℕ+} (h : ex33K (ex33Block m) < (m : ℕ)) :
    ex33RawMu m = harmonicPartial (m + 1) (ex33I (ex33Block m + 1)) := by
  simp [ex33RawMu, Nat.not_lt.mpr h.le, h.ne']

lemma ex33RawNu_of_lt {m : ℕ+} (h : (m : ℕ) < ex33K (ex33Block m)) :
    ex33RawNu m = harmonicPartial (m + 1) (ex33K (ex33Block m)) := by simp [ex33RawNu, h]

lemma ex33RawNu_of_eq {m : ℕ+} (h : (m : ℕ) = ex33K (ex33Block m)) :
    ex33RawNu m = ((ex33K (ex33Block m) : ℕ) : ℝ)⁻¹ := by simp [ex33RawNu, h]

lemma ex33RawNu_of_gt {m : ℕ+} (h : ex33K (ex33Block m) < (m : ℕ)) :
    ex33RawNu m = harmonicPartial (ex33K (ex33Block m)) m := by
  simp [ex33RawNu, Nat.not_lt.mpr h.le, h.ne']

lemma ex33Dist_mu_of_lt {m : ℕ+} (h : (m : ℕ) < ex33K (ex33Block m)) :
    ex33Dist (Sum.inl true) (Sum.inr m) = min 1 (harmonicPartial (ex33I (ex33Block m)) m) := by
  rw [ex33Dist_def]; dsimp only; rw [ex33RawMu_of_lt h]

lemma ex33Dist_mu_of_eq {m : ℕ+} (h : (m : ℕ) = ex33K (ex33Block m)) :
    ex33Dist (Sum.inl true) (Sum.inr m) = 1 := by
  rw [ex33Dist_def]; dsimp only; rw [ex33RawMu_of_eq h, min_self]

lemma ex33Dist_mu_of_gt {m : ℕ+} (h : ex33K (ex33Block m) < (m : ℕ)) :
    ex33Dist (Sum.inl true) (Sum.inr m) =
      min 1 (harmonicPartial (m + 1) (ex33I (ex33Block m + 1))) := by
  rw [ex33Dist_def]; dsimp only; rw [ex33RawMu_of_gt h]

lemma ex33Dist_nu_of_lt {m : ℕ+} (h : (m : ℕ) < ex33K (ex33Block m)) :
    ex33Dist (Sum.inl false) (Sum.inr m) =
      min 1 (harmonicPartial (m + 1) (ex33K (ex33Block m))) := by
  rw [ex33Dist_def]; dsimp only; rw [ex33RawNu_of_lt h]

lemma ex33Dist_nu_of_eq {m : ℕ+} (h : (m : ℕ) = ex33K (ex33Block m)) :
    ex33Dist (Sum.inl false) (Sum.inr m) = ((ex33K (ex33Block m) : ℕ) : ℝ)⁻¹ := by
  have hk1 : 1 ≤ ex33K (ex33Block m) := by
    have := one_le_ex33I (ex33Block m); have := ex33I_lt_ex33K (ex33Block m); omega
  have hle1 : ((ex33K (ex33Block m) : ℕ) : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast hk1)
  rw [ex33Dist_def]; dsimp only; rw [ex33RawNu_of_eq h, min_eq_right hle1]

lemma ex33Dist_nu_of_gt {m : ℕ+} (h : ex33K (ex33Block m) < (m : ℕ)) :
    ex33Dist (Sum.inl false) (Sum.inr m) = min 1 (harmonicPartial (ex33K (ex33Block m)) m) := by
  rw [ex33Dist_def]; dsimp only; rw [ex33RawNu_of_gt h]

/-- The self-map $\varphi : X \to X$ of Example 3.3 (`main.tex`, line 602):
$\varphi(\mu) = \mu$, $\varphi(\nu) = \nu$, and $\varphi(m) = m + 1$. -/
@[expose]
def ex33Map : Ex33Space → Ex33Space
  | .inl b => .inl b
  | .inr m => .inr (m + 1)

/-- Definitional unfolding of `ex33Map`. -/
lemma ex33Map_def :
    ex33Map = fun x : Ex33Space ↦ match x with | .inl b => .inl b | .inr m => .inr (m + 1) := rfl

@[simp, grind =] lemma ex33Map_inl (b : Bool) : ex33Map (Sum.inl b) = Sum.inl b := rfl
@[simp, grind =] lemma ex33Map_inr (m : ℕ+) : ex33Map (Sum.inr m) = Sum.inr (m + 1) := rfl

/-- Shift of a positive natural number $m \in \mathbb{N}_+$ by $n \in \mathbb{N}$. -/
@[expose]
def ex33AddNat (m : ℕ+) (n : ℕ) : ℕ+ :=
  ⟨(m : ℕ) + n, Nat.add_pos_left m.2 n⟩

@[simp, grind =]
lemma coe_ex33AddNat (m : ℕ+) (n : ℕ) : ((ex33AddNat m n : ℕ+) : ℕ) = (m : ℕ) + n := rfl

@[simp]
lemma ex33Map_iterate_inl (b : Bool) (n : ℕ) : ex33Map^[n] (Sum.inl b) = Sum.inl b := by
  induction n with | zero => simp | succ n ih => rw [Function.iterate_succ_apply', ih, ex33Map_inl]

@[simp]
lemma ex33Map_iterate_inr (m : ℕ+) (n : ℕ) :
    ex33Map^[n] (Sum.inr m) = Sum.inr (ex33AddNat m n) := by
  induction n with
  | zero => exact congrArg Sum.inr (Subtype.ext (Nat.add_zero m).symm)
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ex33Map_inr]
    exact congrArg Sum.inr (Subtype.ext (Nat.add_assoc (m : ℕ) n 1))

/-- The fixed point set of $\varphi$ is $\{\mu, \nu\}$ (`main.tex`, line 603). -/
theorem ex33Map_fixedPt_iff (x : Ex33Space) :
    Function.IsFixedPt ex33Map x ↔ x = Sum.inl true ∨ x = Sum.inl false := by
  cases x with
  | inl b => cases b <;> simp [Function.IsFixedPt]
  | inr m =>
    simp only [Function.IsFixedPt, ex33Map_inr, Sum.inr.injEq, reduceCtorEq, or_self, iff_false]
    intro h
    have hval := congrArg PNat.val h
    simp only [PNat.add_coe, PNat.val_ofNat] at hval
    omega

end SpaceAndDistance

/-! ### Basic Bounds, `min 1` Triangle Helper, and $H$-Distance Property -/

section BoundsAndHDistance

lemma ex33RawMu_nonneg (m : ℕ+) : 0 ≤ ex33RawMu m := by
  simp only [ex33RawMu]; split_ifs <;> first | exact harmonicPartial_nonneg _ _ | exact zero_le_one

lemma ex33RawNu_nonneg (m : ℕ+) : 0 ≤ ex33RawNu m := by
  simp only [ex33RawNu]; split_ifs <;> first | exact harmonicPartial_nonneg _ _ | positivity

lemma ex33Dist_nonneg (x y : Ex33Space) : 0 ≤ ex33Dist x y := by
  cases x with
  | inl b =>
    cases y with
    | inl _ => simp only [ex33Dist_inl_inl]; split_ifs <;> norm_num
    | inr m =>
      cases b
      · exact le_min zero_le_one (ex33RawNu_nonneg m)
      · exact le_min zero_le_one (ex33RawMu_nonneg m)
  | inr _ => cases y with | inl _ => simp | inr _ => exact le_min zero_le_one (abs_nonneg _)

lemma ex33Dist_le_one (x y : Ex33Space) : ex33Dist x y ≤ 1 := by
  cases x with
  | inl b =>
    cases y with
    | inl _ => simp only [ex33Dist_inl_inl]; split_ifs <;> norm_num
    | inr _ => cases b <;> exact min_le_left _ _
  | inr _ => cases y with | inl _ => simp | inr _ => exact min_le_left _ _

lemma min_one_le_min_one_add {u v w : ℝ} (_hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : u ≤ v + w ∨ 1 ≤ v + w) : min 1 u ≤ min 1 v + min 1 w := by
  rcases le_total 1 v with hv1 | hv1
  · rw [min_eq_left hv1]; linarith [min_le_left (1 : ℝ) u, le_min zero_le_one hw]
  · rcases le_total 1 w with hw1 | hw1
    · rw [min_eq_left hw1]; linarith [min_le_left (1 : ℝ) u, le_min zero_le_one hv]
    · rw [min_eq_right hv1, min_eq_right hw1]
      rcases h with hle | h1
      · exact (min_le_right _ _).trans hle
      · exact (min_le_left _ _).trans h1

lemma abs_harmonicPartial_sub_eq_of_lt {a b : ℕ} (hab : a < b) :
    |harmonicPartial 1 a - harmonicPartial 1 b| = harmonicPartial (a + 1) b := by
  rw [← harmonicPartial_add_adjacent (by omega : 1 ≤ a + 1) hab.le, sub_add_cancel_left,
    abs_neg, abs_of_nonneg (harmonicPartial_nonneg _ _)]

lemma ex33Dist_inr_inr_of_lt {a b : ℕ+} (hab : (a : ℕ) < (b : ℕ)) :
    ex33Dist (Sum.inr a) (Sum.inr b) = min 1 (harmonicPartial (a + 1) b) := by
  rw [ex33Dist_inr_inr, abs_harmonicPartial_sub_eq_of_lt hab]

lemma inv_add_one_le_ex33Dist_inr_of_ne {a b : ℕ+} (hab : a ≠ b) :
    (((a : ℕ) + 1 : ℕ) : ℝ)⁻¹ ≤ ex33Dist (Sum.inr a) (Sum.inr b) := by
  have hne : (a : ℕ) ≠ (b : ℕ) := fun h ↦ hab (Subtype.ext h)
  have h1 : (((a : ℕ) + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ (a : ℕ) + 1))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [ex33Dist_inr_inr_of_lt hlt]
    exact le_min h1 ((harmonicPartial_self ((a : ℕ) + 1)).symm.trans_le
      (harmonicPartial_mono_right hlt))
  · rw [ex33Dist_inr_inr, abs_sub_comm, abs_harmonicPartial_sub_eq_of_lt hgt]
    refine le_min h1 (((harmonicPartial_self ((b : ℕ) + 1)).symm.trans_le
      (harmonicPartial_mono_right hgt)).trans' ?_)
    exact inv_anti₀ (by positivity) (by exact_mod_cast (by omega : (b : ℕ) + 1 ≤ (a : ℕ) + 1))

lemma inv_add_one_le_ex33Dist_inl_inr (b : Bool) (m : ℕ+) :
    (((m : ℕ) + 1 : ℕ) : ℝ)⁻¹ ≤ ex33Dist (Sum.inl b) (Sum.inr m) := by
  have h1 : (((m : ℕ) + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ (m : ℕ) + 1))
  have hk_pos : (0 : ℝ) < ((ex33K (ex33Block m) : ℕ) : ℝ) := Nat.cast_pos.mpr
    (by have := one_le_ex33I (ex33Block m); have := ex33I_lt_ex33K (ex33Block m); omega)
  cases b
  · rcases lt_trichotomy (m : ℕ) (ex33K (ex33Block m)) with hlt | heq | hgt
    · rw [ex33Dist_nu_of_lt hlt]
      exact le_min h1 ((harmonicPartial_self ((m : ℕ) + 1)).symm.trans_le
        (harmonicPartial_mono_right hlt))
    · rw [ex33Dist_nu_of_eq heq]
      exact inv_anti₀ hk_pos (by exact_mod_cast (by omega : ex33K (ex33Block m) ≤ (m : ℕ) + 1))
    · rw [ex33Dist_nu_of_gt hgt]
      refine le_min h1 (((harmonicPartial_self (m : ℕ)).symm.trans_le
        (harmonicPartial_anti_left hgt.le)).trans' ?_)
      exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_succ (m : ℕ))
  · rcases lt_trichotomy (m : ℕ) (ex33K (ex33Block m)) with hlt | heq | hgt
    · rw [ex33Dist_mu_of_lt hlt]
      refine le_min h1 (((harmonicPartial_self (m : ℕ)).symm.trans_le
        (harmonicPartial_anti_left (ex33I_ex33Block_le m))).trans' ?_)
      exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_succ (m : ℕ))
    · rw [ex33Dist_mu_of_eq heq]; exact h1
    · rw [ex33Dist_mu_of_gt hgt]
      exact le_min h1 ((harmonicPartial_self ((m : ℕ) + 1)).symm.trans_le
        (harmonicPartial_mono_right (by have := lt_ex33I_ex33Block_succ m; omega)))

lemma one_le_ex33Dist_mu_add_nu (m : ℕ+) :
    1 ≤ ex33Dist (Sum.inl true) (Sum.inr m) + ex33Dist (Sum.inl false) (Sum.inr m) := by
  rcases lt_trichotomy (m : ℕ) (ex33K (ex33Block m)) with hlt | heq | hgt
  · rw [ex33Dist_mu_of_lt hlt, ex33Dist_nu_of_lt hlt]
    have hlo := ex33I_ex33Block_le m
    have hsum := harmonicPartial_add_adjacent (by omega : ex33I (ex33Block m) ≤ (m : ℕ) + 1) hlt.le
    have hk_ge : 1 ≤ harmonicPartial (ex33I (ex33Block m)) (ex33K (ex33Block m)) :=
      (one_le_harmonicPartial_I_K_sub_one (ex33Block m)).trans
        (harmonicPartial_mono_right (by omega))
    simpa using min_one_le_min_one_add zero_le_one (harmonicPartial_nonneg _ _)
      (harmonicPartial_nonneg _ _) (Or.inr (by linarith))
  · rw [ex33Dist_mu_of_eq heq, ex33Dist_nu_of_eq heq]
    have hk_pos : (0 : ℝ) < ((ex33K (ex33Block m) : ℕ) : ℝ) := Nat.cast_pos.mpr
      (by have := one_le_ex33I (ex33Block m); have := ex33I_lt_ex33K (ex33Block m); omega)
    linarith [inv_pos.mpr hk_pos]
  · rw [ex33Dist_mu_of_gt hgt, ex33Dist_nu_of_gt hgt]
    have hhi := lt_ex33I_ex33Block_succ m
    have hsum := @harmonicPartial_add_adjacent (ex33K (ex33Block m)) (m : ℕ)
      (ex33I (ex33Block m + 1)) (by omega) (by omega)
    have hk_ge : 1 ≤ harmonicPartial (ex33K (ex33Block m)) (ex33I (ex33Block m + 1)) :=
      (one_le_harmonicPartial_K_add_one_I_succ (ex33Block m)).trans
        (harmonicPartial_anti_left (by omega))
    have hmin := min_one_le_min_one_add zero_le_one
      (harmonicPartial_nonneg (ex33K (ex33Block m)) (m : ℕ))
      (harmonicPartial_nonneg ((m : ℕ) + 1) (ex33I (ex33Block m + 1)))
      (Or.inr (by linarith))
    simpa [add_comm] using hmin

/-- The quasimetric of Example 3.3 is an $H$-distance (`IsHDistance ex33Dist`). -/
theorem ex33Dist_isHDistance : IsHDistance ex33Dist := by
  refine ⟨⟨⟨ex33Dist_nonneg, ex33Dist_self⟩, fun x y hxy hyx ↦ ?_⟩, fun x y hxy ↦ ?_⟩
  · cases x with
    | inl b₁ =>
      cases y with
      | inl b₂ =>
        by_cases h : b₁ = b₂
        · simp [h]
        · simp [h] at hxy
      | inr _ => simp at hyx
    | inr a =>
      cases y with
      | inl _ => simp at hxy
      | inr b =>
        by_contra hne
        have hne' : a ≠ b := fun h ↦ hne (congrArg Sum.inr h)
        have hpos := inv_add_one_le_ex33Dist_inr_of_ne hne'
        rw [hxy] at hpos
        linarith [(by positivity : (0 : ℝ) < (((a : ℕ) + 1 : ℕ) : ℝ)⁻¹)]
  · cases x with
    | inl b₁ =>
      cases y with
      | inl b₂ =>
        have hb : b₂ = !b₁ := by cases b₁ <;> cases b₂ <;> simp_all
        refine ⟨1, zero_lt_one, fun z ↦ ?_⟩
        cases z with
        | inl b₃ => cases b₁ <;> cases b₃ <;> simp [hb]
        | inr m => cases b₁ <;> [rw [hb, add_comm]; rw [hb]] <;> exact one_le_ex33Dist_mu_add_nu m
      | inr m =>
        refine ⟨(((m : ℕ) + 1 : ℕ) : ℝ)⁻¹, by positivity, fun z ↦ ?_⟩
        cases z with
        | inl b₂ =>
          rw [ex33Dist_inr_inl]
          linarith [ex33Dist_nonneg (Sum.inl b₁) (Sum.inl b₂),
            inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ (m : ℕ) + 1) :
              (1 : ℝ) ≤ ((m : ℕ) + 1 : ℕ))]
        | inr k =>
          by_cases hmk : m = k
          · subst hmk; rw [ex33Dist_self, add_zero]; exact inv_add_one_le_ex33Dist_inl_inr b₁ m
          · linarith [inv_add_one_le_ex33Dist_inr_of_ne hmk,
              ex33Dist_nonneg (Sum.inl b₁) (Sum.inr k)]
    | inr m =>
      refine ⟨(((m : ℕ) + 1 : ℕ) : ℝ)⁻¹, by positivity, fun z ↦ ?_⟩
      cases z with
      | inl b =>
        rw [ex33Dist_inr_inl]
        linarith [ex33Dist_nonneg y (Sum.inl b),
          inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ (m : ℕ) + 1) :
            (1 : ℝ) ≤ ((m : ℕ) + 1 : ℕ))]
      | inr k =>
        by_cases hmk : m = k
        · subst hmk; rw [ex33Dist_self, zero_add]
          cases y with
          | inl b => exact inv_add_one_le_ex33Dist_inl_inr b m
          | inr a =>
            have hsymm : ex33Dist (Sum.inr a) (Sum.inr m) = ex33Dist (Sum.inr m) (Sum.inr a) := by
              simp [ex33Dist_inr_inr, abs_sub_comm]
            rw [hsymm]; exact inv_add_one_le_ex33Dist_inr_of_ne fun h ↦ hxy (congrArg Sum.inr h)
        · linarith [inv_add_one_le_ex33Dist_inr_of_ne hmk, ex33Dist_nonneg y (Sum.inr k)]

end BoundsAndHDistance

/-! ### Properties 1 and 2: Completeness and Quasimetric Triangle Inequality -/

section PropertiesOneTwo

/-- **Property 1** of Example 3.3 (`main.tex`, lines 605–608): every Cauchy sequence in
$(X, d)$ is eventually constant, hence $(X, d)$ is complete (`IsComplete ex33Dist`). -/
theorem ex33_property_1 : IsComplete ex33Dist := by
  have hd : IsDistance ex33Dist := ex33Dist_isHDistance.isDistance
  rw [isComplete_iff]; intro u hu; rw [isCauchySeq_iff] at hu
  obtain ⟨N₀, hN₀⟩ := hu (1 / 2 : ℝ) (by norm_num)
  cases h0 : u N₀ with
  | inl b =>
    refine ⟨Sum.inl b, (convergesTo_iff_eps hd).mpr fun ε hε ↦ ⟨N₀, fun n hn ↦ ?_⟩⟩
    have hlt := hN₀ n N₀ hn le_rfl; rw [h0] at hlt
    have hun : u n = Sum.inl b := by
      cases hval : u n with
      | inl b' =>
        rw [hval, ex33Dist_inl_inl] at hlt
        by_cases hbb' : b' = b
        · simp [hbb']
        · simp [hbb'] at hlt; linarith
      | inr _ => rw [hval, ex33Dist_inr_inl] at hlt; linarith
    rw [hun, ex33Dist_self]; exact hε
  | inr a₀ =>
    let K := 2 * (Nat.ceil (harmonicPartial 1 a₀) + 1)
    let B := 2 ^ K
    have hB : ∀ n ≥ B, harmonicPartial 1 a₀ + 1 ≤ harmonicPartial 1 n := fun n hn ↦ by
      have hpowK : (K : ℝ) / 2 ≤ harmonicPartial 1 B := half_mul_le_harmonicPartial_two_pow K
      have hceil : harmonicPartial 1 a₀ ≤ (Nat.ceil (harmonicPartial 1 a₀) : ℝ) := Nat.le_ceil _
      have hK_real : ((2 * (Nat.ceil (harmonicPartial 1 a₀) + 1) : ℕ) : ℝ) ≤ (K : ℝ) := le_rfl
      push_cast at hK_real
      have hmono : harmonicPartial 1 B ≤ harmonicPartial 1 n := harmonicPartial_mono_right hn
      linarith
    have hbound : ∀ n ≥ N₀, ∃ an : ℕ+, u n = Sum.inr an ∧ (an : ℕ) < B := fun n hn ↦ by
      have hlt := hN₀ N₀ n le_rfl hn; rw [h0] at hlt
      cases hval : u n with
      | inl _ => rw [hval, ex33Dist_inr_inl] at hlt; linarith
      | inr an =>
        refine ⟨an, rfl, ?_⟩
        by_contra hge; push Not at hge
        have hsum := hB (an : ℕ) hge
        rw [hval, ex33Dist_inr_inr] at hlt
        have habs : 1 ≤ |harmonicPartial 1 a₀ - harmonicPartial 1 an| := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith [harmonicPartial_nonneg 1 a₀])]
          linarith
        rw [min_eq_left habs] at hlt; linarith
    obtain ⟨N₁, hN₁⟩ := hu (min (1 / 2 : ℝ) ((B + 1 : ℕ) : ℝ)⁻¹)
      (lt_min (by norm_num) (by positivity))
    let M := max N₀ N₁
    obtain ⟨aM, haM, haM_lt⟩ := hbound M (le_max_left N₀ N₁)
    have h_eq : ∀ n ≥ M, u n = Sum.inr aM := fun n hn ↦ by
      have hlt := hN₁ M n (le_max_right N₀ N₁) ((le_max_right N₀ N₁).trans hn); rw [haM] at hlt
      cases hval : u n with
      | inl _ =>
        rw [hval, ex33Dist_inr_inl] at hlt
        have := hlt.trans_le (min_le_left _ _); linarith
      | inr an =>
        rw [hval] at hlt
        by_cases hne : aM = an
        · rw [hne]
        · have hinv1 := inv_add_one_le_ex33Dist_inr_of_ne hne
          have hinv2 : ((B + 1 : ℕ) : ℝ)⁻¹ ≤ (((aM : ℕ) + 1 : ℕ) : ℝ)⁻¹ :=
            inv_anti₀ (by positivity) (by exact_mod_cast (by omega : (aM : ℕ) + 1 ≤ B + 1))
          have := hlt.trans_le (min_le_right _ _); linarith
    refine ⟨Sum.inr aM, (convergesTo_iff_eps hd).mpr fun ε hε ↦ ⟨M, fun n hn ↦ ?_⟩⟩
    rw [h_eq n hn, ex33Dist_self]; exact hε

private lemma ex33Dist_mu_triangle (a c : ℕ+) (hac : a ≠ c) :
    ex33Dist (Sum.inl true) (Sum.inr c) ≤
      ex33Dist (Sum.inl true) (Sum.inr a) + ex33Dist (Sum.inr a) (Sum.inr c) := by
  have hne : (a : ℕ) ≠ (c : ℕ) := fun h ↦ hac (Subtype.ext h)
  rcases lt_trichotomy (a : ℕ) (ex33K (ex33Block a)) with ha_lt | ha_eq | ha_gt
  · rw [ex33Dist_mu_of_lt ha_lt, ex33Dist_inr_inr, ex33Dist_def]
    refine min_one_le_min_one_add (ex33RawMu_nonneg c) (harmonicPartial_nonneg _ _)
      (abs_nonneg _) ?_
    rcases lt_or_gt_of_ne hne with hac_lt | hca_lt
    · rw [abs_harmonicPartial_sub_eq_of_lt hac_lt,
        harmonicPartial_add_adjacent (by have := ex33I_ex33Block_le a; omega) hac_lt.le]
      by_cases hck : (c : ℕ) < ex33K (ex33Block a)
      · left; have hblk := ex33Block_eq_of_mem
          ((ex33I_ex33Block_le a).trans hac_lt.le) (hck.trans (ex33K_lt_ex33I_succ (ex33Block a)))
        rw [ex33RawMu_of_lt (by rw [hblk]; exact hck), hblk]
      · right; exact (one_le_harmonicPartial_I_K_sub_one (ex33Block a)).trans
          (harmonicPartial_mono_right (by omega))
    · rw [abs_sub_comm, abs_harmonicPartial_sub_eq_of_lt hca_lt]
      by_cases hci : ex33I (ex33Block a) ≤ (c : ℕ)
      · left; have hblk := ex33Block_eq_of_mem hci (hca_lt.trans (lt_ex33I_ex33Block_succ a))
        rw [ex33RawMu_of_lt (by rw [hblk]; exact hca_lt.trans ha_lt), hblk]
        linarith [harmonicPartial_mono_right (a := ex33I (ex33Block a)) hca_lt.le,
          harmonicPartial_nonneg ((c : ℕ) + 1) a]
      · have hn_pos : 1 ≤ ex33Block a := by
          by_contra hn0; have hn0' : ex33Block a = 0 := by omega
          exact hci (by rw [hn0', ex33I_zero]; exact c.2)
        let n' := ex33Block a - 1; have hn'_succ : n' + 1 = ex33Block a := Nat.sub_add_cancel hn_pos
        by_cases hck' : ex33K n' < (c : ℕ)
        · left; have hblk := ex33Block_eq_of_mem
            ((ex33I_lt_ex33K n').le.trans hck'.le) (by simpa [hn'_succ] using Nat.not_le.mp hci)
          rw [ex33RawMu_of_gt (by rw [hblk]; exact hck'), hblk, hn'_succ]
          linarith [harmonicPartial_mono_right (a := (c : ℕ) + 1) (ex33I_ex33Block_le a),
            harmonicPartial_nonneg (ex33I (ex33Block a)) a]
        · right; have h1' := one_le_harmonicPartial_K_add_one_I_succ n'; rw [hn'_succ] at h1'
          have hle_c : (c : ℕ) + 1 ≤ ex33K n' + 1 := by omega
          linarith [h1'.trans ((harmonicPartial_anti_left hle_c).trans
            (harmonicPartial_mono_right (ex33I_ex33Block_le a))),
            harmonicPartial_nonneg (ex33I (ex33Block a)) a]
  · rw [ex33Dist_mu_of_eq ha_eq]; linarith [ex33Dist_le_one (Sum.inl true) (Sum.inr c),
      ex33Dist_nonneg (Sum.inr a) (Sum.inr c)]
  · rw [ex33Dist_mu_of_gt ha_gt, ex33Dist_inr_inr, ex33Dist_def]
    refine min_one_le_min_one_add (ex33RawMu_nonneg c) (harmonicPartial_nonneg _ _)
      (abs_nonneg _) ?_
    rcases lt_or_gt_of_ne hne with hac_lt | hca_lt
    · rw [abs_harmonicPartial_sub_eq_of_lt hac_lt]
      by_cases hci : (c : ℕ) < ex33I (ex33Block a + 1)
      · left; have hblk := ex33Block_eq_of_mem ((ex33I_ex33Block_le a).trans hac_lt.le) hci
        rw [ex33RawMu_of_gt (by rw [hblk]; exact ha_gt.trans hac_lt), hblk]
        linarith [harmonicPartial_anti_left (c := ex33I (ex33Block a + 1))
            (Nat.add_le_add_right hac_lt.le 1),
          harmonicPartial_nonneg ((a : ℕ) + 1) c]
      · by_cases hck1 : (c : ℕ) < ex33K (ex33Block a + 1)
        · left; have hblk := ex33Block_eq_of_mem
            (Nat.not_lt.mp hci) (hck1.trans (ex33K_lt_ex33I_succ (ex33Block a + 1)))
          rw [ex33RawMu_of_lt (by rw [hblk]; exact hck1), hblk]
          have ha_le_i1 : (a : ℕ) + 1 ≤ ex33I (ex33Block a + 1) := by
            have := lt_ex33I_ex33Block_succ a; omega
          linarith [harmonicPartial_anti_left (c := c) ha_le_i1,
            harmonicPartial_nonneg ((a : ℕ) + 1) (ex33I (ex33Block a + 1))]
        · right; have h1' : 1 ≤ harmonicPartial ((a : ℕ) + 1) c :=
            (one_le_harmonicPartial_I_K_sub_one (ex33Block a + 1)).trans
              ((harmonicPartial_anti_left (by have := lt_ex33I_ex33Block_succ a; omega)).trans
                (harmonicPartial_mono_right (by have := Nat.not_lt.mp hck1; omega)))
          linarith [harmonicPartial_nonneg ((a : ℕ) + 1) (ex33I (ex33Block a + 1))]
    · rw [abs_sub_comm, abs_harmonicPartial_sub_eq_of_lt hca_lt, add_comm,
        harmonicPartial_add_adjacent (by omega) (by have := lt_ex33I_ex33Block_succ a; omega)]
      by_cases hkc : ex33K (ex33Block a) < (c : ℕ)
      · left; have hblk := ex33Block_eq_of_mem ((ex33I_lt_ex33K (ex33Block a)).le.trans hkc.le)
          (hca_lt.trans (lt_ex33I_ex33Block_succ a))
        rw [ex33RawMu_of_gt (by rw [hblk]; exact hkc), hblk]
      · right; exact (one_le_harmonicPartial_K_add_one_I_succ (ex33Block a)).trans
          (harmonicPartial_anti_left (by omega))

private lemma ex33Dist_nu_triangle (a c : ℕ+) (hac : a ≠ c) :
    ex33Dist (Sum.inl false) (Sum.inr c) ≤
      ex33Dist (Sum.inl false) (Sum.inr a) + ex33Dist (Sum.inr a) (Sum.inr c) := by
  have hne : (a : ℕ) ≠ (c : ℕ) := fun h ↦ hac (Subtype.ext h)
  rcases lt_trichotomy (a : ℕ) (ex33K (ex33Block a)) with ha_lt | ha_eq | ha_gt
  · rw [ex33Dist_nu_of_lt ha_lt, ex33Dist_inr_inr, ex33Dist_def]
    refine min_one_le_min_one_add (ex33RawNu_nonneg c) (harmonicPartial_nonneg _ _)
      (abs_nonneg _) ?_
    rcases lt_or_gt_of_ne hne with hac_lt | hca_lt
    · rw [abs_harmonicPartial_sub_eq_of_lt hac_lt]
      by_cases hck : (c : ℕ) < ex33K (ex33Block a)
      · left; have hblk := ex33Block_eq_of_mem
          ((ex33I_ex33Block_le a).trans hac_lt.le) (hck.trans (ex33K_lt_ex33I_succ (ex33Block a)))
        rw [ex33RawNu_of_lt (by rw [hblk]; exact hck), hblk]
        linarith [harmonicPartial_anti_left (c := ex33K (ex33Block a))
            (Nat.add_le_add_right hac_lt.le 1),
          harmonicPartial_nonneg ((a : ℕ) + 1) c]
      · have hge_k : ex33K (ex33Block a) ≤ (c : ℕ) := Nat.not_lt.mp hck
        have hsplit_ac := @harmonicPartial_add_adjacent ((a : ℕ) + 1) (ex33K (ex33Block a))
          (c : ℕ) (by omega) hge_k
        rw [← hsplit_ac]
        by_cases hci : (c : ℕ) < ex33I (ex33Block a + 1)
        · left; have hblk := ex33Block_eq_of_mem ((ex33I_ex33Block_le a).trans hac_lt.le) hci
          have hle_k : ((ex33K (ex33Block a) : ℕ) : ℝ)⁻¹ ≤
              harmonicPartial ((a : ℕ) + 1) (ex33K (ex33Block a)) :=
            (harmonicPartial_self (ex33K (ex33Block a))).symm.trans_le
              (harmonicPartial_anti_left (Nat.succ_le_of_lt ha_lt))
          rcases eq_or_lt_of_le hge_k with heq_k | hgt_k
          · rw [ex33RawNu_of_eq (by rw [hblk]; exact heq_k.symm), hblk]
            linarith [harmonicPartial_nonneg ((a : ℕ) + 1) (ex33K (ex33Block a)),
              harmonicPartial_nonneg (ex33K (ex33Block a) + 1) (c : ℕ)]
          · rw [ex33RawNu_of_gt (by rw [hblk]; exact hgt_k), hblk,
              harmonicPartial_succ_left hgt_k.le]
            linarith [harmonicPartial_nonneg ((a : ℕ) + 1) (ex33K (ex33Block a))]
        · right; linarith [one_le_harmonicPartial_K_add_one_I_succ (ex33Block a),
            harmonicPartial_mono_right (a := ex33K (ex33Block a) + 1) (Nat.not_lt.mp hci),
            harmonicPartial_nonneg ((a : ℕ) + 1) (ex33K (ex33Block a))]
    · rw [abs_sub_comm, abs_harmonicPartial_sub_eq_of_lt hca_lt, add_comm,
        harmonicPartial_add_adjacent (by omega) ha_lt.le]
      by_cases hci : ex33I (ex33Block a) ≤ (c : ℕ)
      · left; have hblk := ex33Block_eq_of_mem hci (hca_lt.trans (lt_ex33I_ex33Block_succ a))
        rw [ex33RawNu_of_lt (by rw [hblk]; exact hca_lt.trans ha_lt), hblk]
      · right; exact (one_le_harmonicPartial_I_K_sub_one (ex33Block a)).trans
          ((harmonicPartial_anti_left (by omega)).trans (harmonicPartial_mono_right (by omega)))
  · have hk1 : 1 ≤ ex33K (ex33Block a) := by
      have := one_le_ex33I (ex33Block a); have := ex33I_lt_ex33K (ex33Block a); omega
    have hk_pos : (0 : ℝ) < ((ex33K (ex33Block a) : ℕ) : ℝ) := Nat.cast_pos.mpr hk1
    rw [ex33Dist_nu_of_eq ha_eq, ← min_eq_right (inv_le_one_of_one_le₀ (by exact_mod_cast hk1)),
      ex33Dist_inr_inr, ex33Dist_def]
    refine min_one_le_min_one_add (ex33RawNu_nonneg c) (inv_nonneg.mpr hk_pos.le)
      (abs_nonneg _) ?_
    rcases lt_or_gt_of_ne hne with hac_lt | hca_lt
    · rw [abs_harmonicPartial_sub_eq_of_lt hac_lt]
      have hk_lt_c : ex33K (ex33Block a) < (c : ℕ) := ha_eq ▸ hac_lt
      by_cases hci : (c : ℕ) < ex33I (ex33Block a + 1)
      · left; have hblk := ex33Block_eq_of_mem ((ex33I_ex33Block_le a).trans hac_lt.le) hci
        rw [ex33RawNu_of_gt (by rw [hblk]; exact hk_lt_c), hblk,
          harmonicPartial_succ_left hk_lt_c.le, ha_eq]
      · right; have h1' : 1 ≤ harmonicPartial ((a : ℕ) + 1) c := by
          rw [ha_eq]; exact (one_le_harmonicPartial_K_add_one_I_succ (ex33Block a)).trans
            (harmonicPartial_mono_right (Nat.not_lt.mp hci))
        linarith [inv_pos.mpr hk_pos]
    · rw [abs_sub_comm, abs_harmonicPartial_sub_eq_of_lt hca_lt]
      have hc_lt_k : (c : ℕ) < ex33K (ex33Block a) := ha_eq ▸ hca_lt
      by_cases hci : ex33I (ex33Block a) ≤ (c : ℕ)
      · left; have hblk := ex33Block_eq_of_mem hci (hca_lt.trans (lt_ex33I_ex33Block_succ a))
        rw [ex33RawNu_of_lt (by rw [hblk]; exact hc_lt_k), hblk]
        have hs : ex33K (ex33Block a) - 1 + 1 = ex33K (ex33Block a) := by omega
        have hsplit : harmonicPartial ((c : ℕ) + 1) (ex33K (ex33Block a)) =
            harmonicPartial ((c : ℕ) + 1) (ex33K (ex33Block a) - 1) +
              ((ex33K (ex33Block a) : ℕ) : ℝ)⁻¹ := by
          conv_lhs => rw [← hs]
          rw [harmonicPartial_succ_right (by omega), hs]
        have hle_sub : harmonicPartial ((c : ℕ) + 1) (ex33K (ex33Block a) - 1) ≤
            harmonicPartial ((c : ℕ) + 1) (ex33K (ex33Block a)) :=
          harmonicPartial_mono_right (Nat.sub_le _ _)
        rw [ha_eq]
        linarith
      · right; have h1' : 1 ≤ harmonicPartial ((c : ℕ) + 1) a := by
          rw [ha_eq]; exact (one_le_harmonicPartial_I_K_sub_one (ex33Block a)).trans
            ((harmonicPartial_anti_left (by omega)).trans (harmonicPartial_mono_right (by omega)))
        linarith [inv_pos.mpr hk_pos]
  · rw [ex33Dist_nu_of_gt ha_gt, ex33Dist_inr_inr, ex33Dist_def]
    refine min_one_le_min_one_add (ex33RawNu_nonneg c) (harmonicPartial_nonneg _ _)
      (abs_nonneg _) ?_
    rcases lt_or_gt_of_ne hne with hac_lt | hca_lt
    · rw [abs_harmonicPartial_sub_eq_of_lt hac_lt,
        harmonicPartial_add_adjacent (by omega) hac_lt.le]
      by_cases hci : (c : ℕ) < ex33I (ex33Block a + 1)
      · left; have hblk := ex33Block_eq_of_mem ((ex33I_ex33Block_le a).trans hac_lt.le) hci
        rw [ex33RawNu_of_gt (by rw [hblk]; exact ha_gt.trans hac_lt), hblk]
      · right; exact (one_le_harmonicPartial_K_add_one_I_succ (ex33Block a)).trans
          ((harmonicPartial_anti_left (Nat.le_succ _)).trans
            (harmonicPartial_mono_right (Nat.not_lt.mp hci)))
    · rw [abs_sub_comm, abs_harmonicPartial_sub_eq_of_lt hca_lt]
      by_cases hkc : ex33K (ex33Block a) ≤ (c : ℕ)
      · left; have hblk := ex33Block_eq_of_mem
          ((ex33I_lt_ex33K (ex33Block a)).le.trans hkc) (hca_lt.trans (lt_ex33I_ex33Block_succ a))
        have hle_k : ((ex33K (ex33Block a) : ℕ) : ℝ)⁻¹ ≤
            harmonicPartial (ex33K (ex33Block a)) a :=
          (harmonicPartial_self (ex33K (ex33Block a))).symm.trans_le
            (harmonicPartial_mono_right ha_gt.le)
        rcases eq_or_lt_of_le hkc with heq_k | hgt_k
        · rw [ex33RawNu_of_eq (by rw [hblk]; exact heq_k.symm), hblk]
          linarith [harmonicPartial_nonneg ((c : ℕ) + 1) a]
        · rw [ex33RawNu_of_gt (by rw [hblk]; exact hgt_k), hblk]
          linarith [harmonicPartial_mono_right (a := ex33K (ex33Block a)) hca_lt.le,
            harmonicPartial_nonneg ((c : ℕ) + 1) a]
      · have hc_lt_k : (c : ℕ) < ex33K (ex33Block a) := Nat.not_le.mp hkc
        by_cases hci : ex33I (ex33Block a) ≤ (c : ℕ)
        · left; have hblk := ex33Block_eq_of_mem hci (hca_lt.trans (lt_ex33I_ex33Block_succ a))
          rw [ex33RawNu_of_lt (by rw [hblk]; exact hc_lt_k), hblk]
          linarith [harmonicPartial_mono_right (a := (c : ℕ) + 1) ha_gt.le,
            harmonicPartial_nonneg (ex33K (ex33Block a)) a]
        · right; have h1' : 1 ≤ harmonicPartial ((c : ℕ) + 1) a :=
            (one_le_harmonicPartial_I_K_sub_one (ex33Block a)).trans
              ((harmonicPartial_anti_left (by omega)).trans (harmonicPartial_mono_right (by omega)))
          linarith [harmonicPartial_nonneg (ex33K (ex33Block a)) a]

/-- **Property 2** of Example 3.3 (`main.tex` lines 610–727): $(X, d)$ is a
$T_0$-quasimetric space (`Metric.IsT0QuasiMetric ex33Dist`). -/
theorem ex33_property_2 : Metric.IsT0QuasiMetric ex33Dist := by
  rw [Metric.isT0QuasiMetric_iff]
  refine ⟨⟨⟨ex33Dist_nonneg, ex33Dist_self⟩, fun x y z ↦ ?_⟩, ex33Dist_isHDistance.isDistance.2⟩
  by_cases hxy : x = y; · subst hxy; simp
  by_cases hyz : y = z; · subst hyz; simp
  by_cases hxz : x = z
  · subst hxz; rw [ex33Dist_self]; exact add_nonneg (ex33Dist_nonneg _ _) (ex33Dist_nonneg _ _)
  cases x with
  | inl b₁ =>
    cases y with
    | inl b₂ =>
      have hb : b₁ ≠ b₂ := fun h ↦ hxy (congrArg Sum.inl h)
      simp only [ex33Dist_inl_inl, ite_eq_right_iff.mpr fun h ↦ absurd h hb]
      linarith [ex33Dist_le_one (Sum.inl b₁) z, ex33Dist_nonneg (Sum.inl b₂) z]
    | inr a =>
      cases z with
      | inl b₃ =>
        have hb : b₁ ≠ b₃ := fun h ↦ hxz (congrArg Sum.inl h)
        simp only [ex33Dist_inl_inl, ite_eq_right_iff.mpr fun h ↦ absurd h hb, ex33Dist_inr_inl]
        linarith [ex33Dist_nonneg (Sum.inl b₁) (Sum.inr a)]
      | inr c =>
        have hac : a ≠ c := fun h ↦ hyz (congrArg Sum.inr h)
        cases b₁
        · exact ex33Dist_nu_triangle a c hac
        · exact ex33Dist_mu_triangle a c hac
  | inr a =>
    cases y with
    | inl b₂ =>
      simp only [ex33Dist_inr_inl]
      linarith [ex33Dist_le_one (Sum.inr a) z, ex33Dist_nonneg (Sum.inl b₂) z]
    | inr b =>
      cases z with
      | inl _ => simp only [ex33Dist_inr_inl]; linarith [ex33Dist_nonneg (Sum.inr a) (Sum.inr b)]
      | inr c =>
        simp only [ex33Dist_inr_inr]
        exact min_one_le_min_one_add (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
          (Or.inl (abs_sub_le _ _ _))

end PropertiesOneTwo

end Papers.arxiv_1701_00519
