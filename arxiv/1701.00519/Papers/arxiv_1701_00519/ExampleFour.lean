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
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Topology.Metrizable.Urysohn

import Mathlib.Tactic

/-!
# Example 3.4: Complete Non-$H$-Distance Quasimetric Space on Countable Ordinals

This module formalizes Example 3.4 (`\label{E3.4}`, lines 761–888) of Mitrofan M. Choban and
Vasile Berinde, *Two open problems in the fixed point theory of contractive type mappings on
first-countable quasimetric spaces* (`arXiv:1701.00519v1`), verified under standard Lean axioms.

## Main declarations

- `CountableOrdinal`, `ordLimitPart`, `ordFinitePart`, `ordNextLimit`: countable ordinals
  $X = \{\alpha : \alpha < \omega_1\}$ and the unique Cantor normal-form remainder decomposition
  $\alpha = l(\alpha) + i(\alpha)$ with $l(\alpha)$ a prelimit ordinal and $i(\alpha) \in \omega$,
  together with the next-limit operation $l'(\alpha) = l(\alpha) + \omega$.
- `ex34Map`, `ex34Map_no_fixedPt`: the successor self-map $g(\alpha) = \alpha + 1$ on $X$,
  satisfying $\mathrm{Fix}(g) = \emptyset$, $l(g(\alpha)) = l(\alpha)$, and
  $i(g(\alpha)) = i(\alpha) + 1$.
- `ex34Dist`: the quasimetric $d$ on $X$ defined by $d(\alpha, \alpha) = 0$,
  $d(\alpha, \beta) = |2^{-i(\alpha)} - 2^{-i(\beta)}|$ when $l(\alpha) = l(\beta)$,
  $d(\alpha, \beta) = 2^{-i(\beta)}$ when $l(\beta) < l(\alpha)$, and
  $d(\alpha, \beta) = 1 + 2^{-i(\beta)}$ when $l(\alpha) < l(\beta)$.
- `ex34_property_1`, `ex34_property_2`, `ex34_property_3`, `ex34_property_4`, `ex34_property_5`,
  `ex34Dist_not_isHDistance`: Properties 1–5 of Example 3.4, establishing that $(X, d)$ is a
  complete $T_0$-quasimetric space that is not an $H$-distance space, $g$ is a strict Edelstein
  contraction ($d(g(x), g(y)) < d(x, y)$ for $x \ne y$) without fixed points, and each level
  set $X_n = \{\alpha \in X : i(\alpha) \le n\}$ is a closed, discrete, metrizable,
  $2^{-n}$-separated subspace whose complement is open (while isolated at finite ordinals).

## Source correspondence

- `main.tex`, Example 3.4 (`\label{E3.4}`, lines 761–888).

## Formalization notes

See `README.md` (`## Formalization Notes`) regarding Property 2(1)–(2) for non-Cauchy /
single-block convergent sequences (`ex34_property_2_part1_counterexample`,
`ex34_property_2_part2_counterexample`) and Property 5 (`ex34_property_5_compl_not_dense`, where
finite ordinals $k < \omega$ are isolated points of $(X, \mathcal{T}(d))$).
-/

@[expose] public section

open Filter Function PaperLib Set TopologicalSpace Topology
open scoped Ordinal

namespace Papers.arxiv_1701_00519

/-! ### Auxiliary Geometric-Decay and Ordinal Helpers -/

section Helpers

private lemma half_pow_pos (n : ℕ) : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity

private lemma half_pow_le_one (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private lemma half_pow_antitone {m n : ℕ} (hmn : m ≤ n) :
    (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn

private lemma abs_half_pow_sub_le_one (m n : ℕ) :
    |(1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ n| ≤ 1 := by
  rw [abs_sub_le_iff]
  constructor <;> linarith [half_pow_pos m, half_pow_pos n, half_pow_le_one m, half_pow_le_one n]

private lemma half_pow_le_abs_sub_of_ne {m n k : ℕ} (hm : m ≤ k) (hn : n ≤ k) (hmn : m ≠ n) :
    (1 / 2 : ℝ) ^ k ≤ |(1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ n| := by
  rcases lt_or_gt_of_ne hmn with h | h
  · have hm1 : m + 1 ≤ n := h
    have h1 : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (m + 1) := half_pow_antitone hm1
    have h2 : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ n := half_pow_antitone hn
    have h3 : (1 / 2 : ℝ) ^ m = 2 * (1 / 2 : ℝ) ^ (m + 1) := by ring
    have h4 : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ n := by linarith
    exact h4.trans (le_abs_self _)
  · have hn1 : n + 1 ≤ m := h
    have h1 : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (n + 1) := half_pow_antitone hn1
    have h2 : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ m := half_pow_antitone hm
    have h3 : (1 / 2 : ℝ) ^ n = 2 * (1 / 2 : ℝ) ^ (n + 1) := by ring
    have h4 : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ m := by linarith
    rw [abs_sub_comm]
    exact h4.trans (le_abs_self _)

private lemma half_pow_succ_le_abs_sub_of_ne {m n : ℕ} (hmn : m ≠ n) :
    (1 / 2 : ℝ) ^ (m + 1) ≤ |(1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ n| := by
  rcases le_or_gt n m with hle | hgt
  · exact (half_pow_antitone (Nat.le_succ m)).trans
      (half_pow_le_abs_sub_of_ne le_rfl hle hmn)
  · have h1 : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (m + 1) := half_pow_antitone hgt
    have h2 : (1 / 2 : ℝ) ^ m = 2 * (1 / 2 : ℝ) ^ (m + 1) := by ring
    have h3 : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ n := by linarith
    exact h3.trans (le_abs_self _)

private lemma tendsto_half_pow_atTop :
    Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private lemma exists_half_pow_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, (1 / 2 : ℝ) ^ N < ε :=
  ((tendsto_order.mp tendsto_half_pow_atTop).2 ε hε).exists

private lemma isSuccPrelimit_iSup_of_isSuccPrelimit {f : ℕ → Ordinal.{0}}
    (hbdd : BddAbove (Set.range f)) (hf : ∀ n : ℕ, Order.IsSuccPrelimit (f n)) :
    Order.IsSuccPrelimit (⨆ n, f n) := by
  rw [Order.isSuccPrelimit_iff_succ_lt]
  intro x hx
  obtain ⟨n, hxn⟩ := (lt_ciSup_iff hbdd).mp hx
  exact ((Order.isSuccPrelimit_iff_succ_lt.mp (hf n)) x hxn).trans_le (le_ciSup hbdd n)

private lemma add_lt_omega_one {a b : Ordinal.{0}} (ha : a < ω₁) (hb : b < ω₁) :
    a + b < ω₁ := by
  have hinit : Ordinal.IsInitial ω₁ := Ordinal.isInitial_omega 1
  rw [← hinit.card_lt_card] at ha hb ⊢
  rw [Ordinal.card_add]
  rw [Ordinal.card_omega] at ha hb ⊢
  exact Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1) ha hb

end Helpers

/-! ### Countable Ordinals and Limit/Finite Decomposition -/

section OrdinalDecomposition

/-- The set $X = \{\alpha : \alpha < \omega_1\}$ of all countable ordinals. -/
abbrev CountableOrdinal := {α : Ordinal.{0} // α < ω₁}

/-- The limit part $l(\alpha) = \omega \cdot (\alpha / \omega)$ of an ordinal $\alpha$. -/
noncomputable def ordLimitPart (α : Ordinal.{0}) : Ordinal.{0} :=
  Ordinal.omega0 * (α / Ordinal.omega0)

/-- Definitional unfolding of `ordLimitPart`. -/
lemma ordLimitPart_def (α : Ordinal.{0}) :
    ordLimitPart α = Ordinal.omega0 * (α / Ordinal.omega0) := rfl

/-- The finite remainder $i(\alpha) \in \omega$ of an ordinal $\alpha$ modulo $\omega$. -/
noncomputable def ordFinitePart (α : Ordinal.{0}) : ℕ :=
  (α % Ordinal.omega0).card.toNat

/-- Definitional unfolding of `ordFinitePart`. -/
lemma ordFinitePart_def (α : Ordinal.{0}) :
    ordFinitePart α = (α % Ordinal.omega0).card.toNat := rfl

/-- The next limit ordinal $l'(\alpha) = l(\alpha) + \omega$ strictly above $\alpha$. -/
noncomputable def ordNextLimit (α : Ordinal.{0}) : Ordinal.{0} :=
  ordLimitPart α + Ordinal.omega0

/-- Definitional unfolding of `ordNextLimit`. -/
lemma ordNextLimit_def (α : Ordinal.{0}) :
    ordNextLimit α = ordLimitPart α + Ordinal.omega0 := rfl

lemma ordLimitPart_le (α : Ordinal.{0}) : ordLimitPart α ≤ α :=
  Ordinal.mul_div_le α Ordinal.omega0

lemma isSuccPrelimit_ordLimitPart (α : Ordinal.{0}) :
    Order.IsSuccPrelimit (ordLimitPart α) :=
  Ordinal.isSuccPrelimit_iff_omega0_dvd.mpr ⟨α / Ordinal.omega0, rfl⟩

lemma isSuccLimit_ordNextLimit (α : Ordinal.{0}) :
    Order.IsSuccLimit (ordNextLimit α) :=
  Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0

lemma natCast_ordFinitePart_eq_mod (α : Ordinal.{0}) :
    (ordFinitePart α : Ordinal.{0}) = α % Ordinal.omega0 := by
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (Ordinal.mod_lt α Ordinal.omega0_ne_zero)
  simp [ordFinitePart, hn]

/-- Every ordinal $\alpha$ decomposes as $\alpha = l(\alpha) + i(\alpha)$. -/
theorem ordLimitPart_add_ordFinitePart (α : Ordinal.{0}) :
    ordLimitPart α + (ordFinitePart α : Ordinal.{0}) = α := by
  rw [ordLimitPart_def, natCast_ordFinitePart_eq_mod, Ordinal.div_add_mod]

/-- Uniqueness of the decomposition $\alpha = l + n$ with $l$ a prelimit ordinal and $n \in \omega$.
-/
theorem eq_ordLimitPart_and_ordFinitePart {α l : Ordinal.{0}} {n : ℕ}
    (hl : Order.IsSuccPrelimit l) (h : l + (n : Ordinal.{0}) = α) :
    l = ordLimitPart α ∧ n = ordFinitePart α := by
  obtain ⟨q, rfl⟩ := Ordinal.isSuccPrelimit_iff_omega0_dvd.mp hl
  have hn : (n : Ordinal.{0}) < Ordinal.omega0 := Ordinal.natCast_lt_omega0 n
  have hdiv : α / Ordinal.omega0 = q := by
    rw [← h, Ordinal.mul_add_div q Ordinal.omega0_ne_zero, Ordinal.div_eq_zero_of_lt hn, add_zero]
  have hmod : α % Ordinal.omega0 = n := by
    rw [← h, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hn]
  refine ⟨?_, ?_⟩
  · rw [ordLimitPart_def, hdiv]
  · simp [ordFinitePart_def, hmod]

@[simp, grind =]
lemma ordLimitPart_add_natCast {l : Ordinal.{0}} (hl : Order.IsSuccPrelimit l) (n : ℕ) :
    ordLimitPart (l + (n : Ordinal.{0})) = l :=
  (eq_ordLimitPart_and_ordFinitePart hl rfl).1.symm

@[simp, grind =]
lemma ordFinitePart_add_natCast {l : Ordinal.{0}} (hl : Order.IsSuccPrelimit l) (n : ℕ) :
    ordFinitePart (l + (n : Ordinal.{0})) = n :=
  (eq_ordLimitPart_and_ordFinitePart hl rfl).2.symm

@[simp, grind =]
lemma ordLimitPart_zero : ordLimitPart 0 = 0 := by
  simpa using ordLimitPart_add_natCast Ordinal.isSuccPrelimit_zero 0

@[simp, grind =]
lemma ordFinitePart_zero : ordFinitePart 0 = 0 := by
  simpa using ordFinitePart_add_natCast Ordinal.isSuccPrelimit_zero 0

@[simp, grind =]
lemma ordLimitPart_natCast (n : ℕ) : ordLimitPart (n : Ordinal.{0}) = 0 := by
  simpa using ordLimitPart_add_natCast Ordinal.isSuccPrelimit_zero n

@[simp, grind =]
lemma ordFinitePart_natCast (n : ℕ) : ordFinitePart (n : Ordinal.{0}) = n := by
  simpa using ordFinitePart_add_natCast Ordinal.isSuccPrelimit_zero n

@[simp, grind =]
lemma ordLimitPart_ordLimitPart (α : Ordinal.{0}) :
    ordLimitPart (ordLimitPart α) = ordLimitPart α := by
  simpa using ordLimitPart_add_natCast (isSuccPrelimit_ordLimitPart α) 0

@[simp, grind =]
lemma ordFinitePart_ordLimitPart (α : Ordinal.{0}) :
    ordFinitePart (ordLimitPart α) = 0 := by
  simpa using ordFinitePart_add_natCast (isSuccPrelimit_ordLimitPart α) 0

lemma ordLimitPart_eq_self_iff {α : Ordinal.{0}} :
    ordLimitPart α = α ↔ Order.IsSuccPrelimit α := by
  refine ⟨fun h ↦ h ▸ isSuccPrelimit_ordLimitPart α, fun h ↦ ?_⟩
  simpa using ordLimitPart_add_natCast h 0

lemma ordLimitPart_mono : Monotone ordLimitPart := fun _ _ hab ↦
  mul_le_mul_right (Ordinal.div_le_left hab Ordinal.omega0) _

lemma lt_ordNextLimit (α : Ordinal.{0}) : α < ordNextLimit α := by
  calc α = ordLimitPart α + (ordFinitePart α : Ordinal.{0}) :=
      (ordLimitPart_add_ordFinitePart α).symm
    _ < ordLimitPart α + Ordinal.omega0 :=
      (Ordinal.isNormal_add_right _).strictMono (Ordinal.natCast_lt_omega0 _)
    _ = ordNextLimit α := rfl

lemma ordLimitPart_lt_iff_ordNextLimit_le {α β : Ordinal.{0}} :
    ordLimitPart α < ordLimitPart β ↔ ordNextLimit α ≤ ordLimitPart β := by
  refine ⟨fun hlt ↦ ?_, fun hle ↦ (lt_ordNextLimit α).trans_le' (ordLimitPart_le α) |>.trans_le hle⟩
  have hq : α / Ordinal.omega0 < β / Ordinal.omega0 := by
    by_contra! hle
    exact hlt.not_ge (mul_le_mul_right hle _)
  have hq1 : α / Ordinal.omega0 + 1 ≤ β / Ordinal.omega0 := Order.add_one_le_iff.mpr hq
  calc ordNextLimit α = Ordinal.omega0 * (α / Ordinal.omega0) + Ordinal.omega0 := rfl
    _ = Ordinal.omega0 * (α / Ordinal.omega0 + 1) := by rw [mul_add, mul_one]
    _ ≤ Ordinal.omega0 * (β / Ordinal.omega0) := mul_le_mul_right hq1 _
    _ = ordLimitPart β := rfl

lemma ordLimitPart_lt_iff_lt_ordLimitPart {α β : Ordinal.{0}} :
    ordLimitPart α < ordLimitPart β ↔ α < ordLimitPart β := by
  refine ⟨fun hlt ↦ (lt_ordNextLimit α).trans_le (ordLimitPart_lt_iff_ordNextLimit_le.mp hlt),
    fun hlt ↦ ?_⟩
  by_contra! hle
  exact hlt.not_ge (hle.trans (ordLimitPart_le α))

lemma ordNextLimit_lt_omega_one {α : Ordinal.{0}} (hα : α < ω₁) :
    ordNextLimit α < ω₁ :=
  add_lt_omega_one ((ordLimitPart_le α).trans_lt hα) Ordinal.omega0_lt_omega_one

end OrdinalDecomposition

/-! ### Self-Map $g(\alpha) = \alpha + 1$ and Quasimetric $d$ -/

section MapAndDistance

/-- The successor self-map $g(\alpha) = \alpha + 1$ on countable ordinals. -/
def ex34Map (x : CountableOrdinal) : CountableOrdinal :=
  ⟨x.1 + 1, (Cardinal.isSuccLimit_omega 1).add_one_lt x.2⟩

/-- Definitional unfolding of `ex34Map`. -/
lemma ex34Map_def :
    ex34Map = fun x : CountableOrdinal ↦
      (⟨x.1 + 1, (Cardinal.isSuccLimit_omega 1).add_one_lt x.2⟩ : CountableOrdinal) :=
  rfl

@[simp, grind =]
lemma ex34Map_val (x : CountableOrdinal) : (ex34Map x).1 = x.1 + 1 := rfl

/-- The successor self-map $g$ has no fixed points on $X$. -/
theorem ex34Map_no_fixedPt (x : CountableOrdinal) : ¬ Function.IsFixedPt ex34Map x := by
  intro h
  have hval : x.1 + 1 = x.1 := congrArg Subtype.val h
  exact (Order.lt_succ x.1).ne' hval

lemma ordLimitPart_ex34Map (x : CountableOrdinal) :
    ordLimitPart (ex34Map x).1 = ordLimitPart x.1 := by
  have h1 : (ex34Map x).1 = ordLimitPart x.1 + ((ordFinitePart x.1 + 1 : ℕ) : Ordinal.{0}) := by
    rw [ex34Map_val]
    nth_rw 1 [← ordLimitPart_add_ordFinitePart x.1]
    push_cast
    rw [add_assoc]
  rw [h1, ordLimitPart_add_natCast (isSuccPrelimit_ordLimitPart x.1)]

lemma ordFinitePart_ex34Map (x : CountableOrdinal) :
    ordFinitePart (ex34Map x).1 = ordFinitePart x.1 + 1 := by
  have h1 : (ex34Map x).1 = ordLimitPart x.1 + ((ordFinitePart x.1 + 1 : ℕ) : Ordinal.{0}) := by
    rw [ex34Map_val]
    nth_rw 1 [← ordLimitPart_add_ordFinitePart x.1]
    push_cast
    rw [add_assoc]
  rw [h1, ordFinitePart_add_natCast (isSuccPrelimit_ordLimitPart x.1)]

@[simp, grind =]
lemma ex34Map_iterate_val (x : CountableOrdinal) (n : ℕ) :
    (ex34Map^[n] x).1 = x.1 + (n : Ordinal.{0}) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ex34Map_val, ih]
    push_cast
    rw [add_assoc]

lemma ordLimitPart_ex34Map_iterate (x : CountableOrdinal) (n : ℕ) :
    ordLimitPart (ex34Map^[n] x).1 = ordLimitPart x.1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ordLimitPart_ex34Map, ih]

lemma ordFinitePart_ex34Map_iterate (x : CountableOrdinal) (n : ℕ) :
    ordFinitePart (ex34Map^[n] x).1 = ordFinitePart x.1 + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ordFinitePart_ex34Map, ih, Nat.add_assoc]

/-- If $\alpha < \beta$ and $l(\beta) = l(\alpha)$, then $\beta = g^{n+1}(\alpha)$ lies in the
positive Picard orbit $O(\alpha, g)$. -/
theorem mem_orbit_of_lt_of_ordLimitPart_eq {x y : CountableOrdinal}
    (hxy : x.1 < y.1) (hl : ordLimitPart y.1 = ordLimitPart x.1) :
    y ∈ Set.range (fun n : ℕ ↦ ex34Map^[n + 1] x) := by
  have hlt : ordFinitePart x.1 < ordFinitePart y.1 := by
    by_contra! hle
    have hyx : y.1 ≤ x.1 := by
      calc y.1 = ordLimitPart y.1 + (ordFinitePart y.1 : Ordinal.{0}) :=
            (ordLimitPart_add_ordFinitePart y.1).symm
        _ ≤ ordLimitPart x.1 + (ordFinitePart x.1 : Ordinal.{0}) := by
            rw [hl]
            exact add_le_add_right (Nat.cast_le.mpr hle) _
        _ = x.1 := ordLimitPart_add_ordFinitePart x.1
    exact hxy.not_ge hyx
  refine ⟨ordFinitePart y.1 - ordFinitePart x.1 - 1, Subtype.ext ?_⟩
  have hk : ordFinitePart x.1 + (ordFinitePart y.1 - ordFinitePart x.1 - 1 + 1) =
      ordFinitePart y.1 := by omega
  calc (ex34Map^[ordFinitePart y.1 - ordFinitePart x.1 - 1 + 1] x).1
      = x.1 + ((ordFinitePart y.1 - ordFinitePart x.1 - 1 + 1 : ℕ) : Ordinal.{0}) :=
        ex34Map_iterate_val x _
    _ = ordLimitPart x.1 + (ordFinitePart x.1 : Ordinal.{0}) +
          ((ordFinitePart y.1 - ordFinitePart x.1 - 1 + 1 : ℕ) : Ordinal.{0}) := by
        rw [ordLimitPart_add_ordFinitePart]
    _ = ordLimitPart x.1 +
          ((ordFinitePart x.1 + (ordFinitePart y.1 - ordFinitePart x.1 - 1 + 1) : ℕ) :
            Ordinal.{0}) := by
        push_cast
        rw [add_assoc]
    _ = ordLimitPart y.1 + (ordFinitePart y.1 : Ordinal.{0}) := by
        rw [hk, hl]
    _ = y.1 := ordLimitPart_add_ordFinitePart y.1

/-- The quasimetric $d : X \times X \to \mathbb{R}_+$ on countable ordinals. -/
noncomputable def ex34Dist (x y : CountableOrdinal) : ℝ :=
  if x = y then 0
  else if ordLimitPart x.1 = ordLimitPart y.1 then
    |(1 / 2 : ℝ) ^ ordFinitePart x.1 - (1 / 2 : ℝ) ^ ordFinitePart y.1|
  else if ordLimitPart y.1 < ordLimitPart x.1 then
    (1 / 2 : ℝ) ^ ordFinitePart y.1
  else
    1 + (1 / 2 : ℝ) ^ ordFinitePart y.1

/-- Definitional unfolding of `ex34Dist`. -/
lemma ex34Dist_def :
    ex34Dist = fun x y : CountableOrdinal ↦
      if x = y then 0
      else if ordLimitPart x.1 = ordLimitPart y.1 then
        |(1 / 2 : ℝ) ^ ordFinitePart x.1 - (1 / 2 : ℝ) ^ ordFinitePart y.1|
      else if ordLimitPart y.1 < ordLimitPart x.1 then
        (1 / 2 : ℝ) ^ ordFinitePart y.1
      else
        1 + (1 / 2 : ℝ) ^ ordFinitePart y.1 := rfl

@[simp, grind =]
lemma ex34Dist_self (x : CountableOrdinal) : ex34Dist x x = 0 := by
  simp [ex34Dist]

lemma ex34Dist_eq_of_ordLimitPart_eq {x y : CountableOrdinal}
    (hl : ordLimitPart x.1 = ordLimitPart y.1) :
    ex34Dist x y = |(1 / 2 : ℝ) ^ ordFinitePart x.1 - (1 / 2 : ℝ) ^ ordFinitePart y.1| := by
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [ex34Dist, hxy, hl]

lemma ex34Dist_eq_of_ordLimitPart_lt {x y : CountableOrdinal}
    (hl : ordLimitPart y.1 < ordLimitPart x.1) :
    ex34Dist x y = (1 / 2 : ℝ) ^ ordFinitePart y.1 := by
  have hxy : x ≠ y := fun h ↦ by subst h; exact lt_irrefl _ hl
  simp [ex34Dist, hxy, hl.ne', hl]

lemma ex34Dist_eq_of_lt_ordLimitPart {x y : CountableOrdinal}
    (hl : ordLimitPart x.1 < ordLimitPart y.1) :
    ex34Dist x y = 1 + (1 / 2 : ℝ) ^ ordFinitePart y.1 := by
  have hxy : x ≠ y := fun h ↦ by subst h; exact lt_irrefl _ hl
  simp [ex34Dist, hxy, hl.ne, hl.not_gt]

lemma ex34Dist_nonneg (x y : CountableOrdinal) : 0 ≤ ex34Dist x y := by
  rcases lt_trichotomy (ordLimitPart x.1) (ordLimitPart y.1) with hl | hl | hl
  · rw [ex34Dist_eq_of_lt_ordLimitPart hl]; positivity
  · rw [ex34Dist_eq_of_ordLimitPart_eq hl]; exact abs_nonneg _
  · rw [ex34Dist_eq_of_ordLimitPart_lt hl]; positivity

private lemma countableOrdinal_ext_of_parts {x y : CountableOrdinal}
    (hl : ordLimitPart x.1 = ordLimitPart y.1) (hi : ordFinitePart x.1 = ordFinitePart y.1) :
    x = y := by
  apply Subtype.ext
  calc x.1 = ordLimitPart x.1 + (ordFinitePart x.1 : Ordinal.{0}) :=
        (ordLimitPart_add_ordFinitePart x.1).symm
    _ = ordLimitPart y.1 + (ordFinitePart y.1 : Ordinal.{0}) := by rw [hl, hi]
    _ = y.1 := ordLimitPart_add_ordFinitePart y.1

lemma ex34Dist_eq_zero_iff {x y : CountableOrdinal} :
    ex34Dist x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ ex34Dist_self x⟩
  rcases lt_trichotomy (ordLimitPart x.1) (ordLimitPart y.1) with hl | hl | hl
  · rw [ex34Dist_eq_of_lt_ordLimitPart hl] at h0
    linarith [half_pow_pos (ordFinitePart y.1)]
  · rw [ex34Dist_eq_of_ordLimitPart_eq hl, abs_eq_zero, sub_eq_zero] at h0
    exact countableOrdinal_ext_of_parts hl
      (pow_right_injective₀ (by norm_num) (by norm_num) h0)
  · rw [ex34Dist_eq_of_ordLimitPart_lt hl] at h0
    exact absurd h0 (half_pow_pos _).ne'

end MapAndDistance

/-! ### Properties 1–5 of Example 3.4 -/

section Properties

/-- **Property 1 of Example 3.4** (`\label{E3.4}`, lines 789–799):
1. $d$ is symmetric on the orbit $O(\alpha, g)$ and $d(g(x), g(y)) = 2^{-1} d(x, y)$ on
   $O(\alpha, g)$;
2. $(g^n(\alpha))_{n \ge 0}$ is a Cauchy sequence in $(X, d)$;
3. If $\alpha < \beta$ and $l(\beta) \ge l'(\alpha)$, then $\beta$ is a limit point of
   $(g^n(\alpha))$;
4. If $l(\beta) = l(\alpha)$, then $\beta$ is not a limit point of $(g^n(\alpha))$. -/
theorem ex34_property_1 (α : CountableOrdinal) :
    (∀ x ∈ Set.range (fun n : ℕ ↦ ex34Map^[n] α),
      ∀ y ∈ Set.range (fun n : ℕ ↦ ex34Map^[n] α),
        ex34Dist x y = ex34Dist y x ∧
          ex34Dist (ex34Map x) (ex34Map y) = (1 / 2 : ℝ) * ex34Dist x y) ∧
    IsCauchySeq ex34Dist (fun n ↦ ex34Map^[n] α) ∧
    (∀ β : CountableOrdinal, α.1 < β.1 → ordNextLimit α.1 ≤ ordLimitPart β.1 →
      ConvergesTo ex34Dist (fun n ↦ ex34Map^[n] α) β) ∧
    (∀ β : CountableOrdinal, ordLimitPart β.1 = ordLimitPart α.1 →
      ¬ ConvergesTo ex34Dist (fun n ↦ ex34Map^[n] α) β) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    have hm : ordLimitPart (ex34Map^[m] α).1 = ordLimitPart α.1 :=
      ordLimitPart_ex34Map_iterate α m
    have hn : ordLimitPart (ex34Map^[n] α).1 = ordLimitPart α.1 :=
      ordLimitPart_ex34Map_iterate α n
    have h1 : ex34Dist (ex34Map^[m] α) (ex34Map^[n] α) =
        ex34Dist (ex34Map^[n] α) (ex34Map^[m] α) := by
      rw [ex34Dist_eq_of_ordLimitPart_eq (hm.trans hn.symm),
        ex34Dist_eq_of_ordLimitPart_eq (hn.trans hm.symm), abs_sub_comm]
    have h2 : ex34Dist (ex34Map (ex34Map^[m] α)) (ex34Map (ex34Map^[n] α)) =
        (1 / 2 : ℝ) * ex34Dist (ex34Map^[m] α) (ex34Map^[n] α) := by
      have hmn_map : ordLimitPart (ex34Map (ex34Map^[m] α)).1 =
          ordLimitPart (ex34Map (ex34Map^[n] α)).1 := by
        rw [ordLimitPart_ex34Map, ordLimitPart_ex34Map, hm, hn]
      rw [ex34Dist_eq_of_ordLimitPart_eq hmn_map,
        ex34Dist_eq_of_ordLimitPart_eq (hm.trans hn.symm)]
      simp only [ordFinitePart_ex34Map, pow_succ', ← mul_sub, abs_mul,
        abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
    exact ⟨h1, h2⟩
  · rw [isCauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_half_pow_lt (half_pos hε)
    refine ⟨N, fun m n hm hn ↦ ?_⟩
    rw [ex34Dist_eq_of_ordLimitPart_eq
      ((ordLimitPart_ex34Map_iterate α m).trans (ordLimitPart_ex34Map_iterate α n).symm)]
    simp only [ordFinitePart_ex34Map_iterate]
    have h1 : |(1 / 2 : ℝ) ^ (ordFinitePart α.1 + m) - (1 / 2 : ℝ) ^ (ordFinitePart α.1 + n)| ≤
        (1 / 2 : ℝ) ^ (ordFinitePart α.1 + m) + (1 / 2 : ℝ) ^ (ordFinitePart α.1 + n) := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [half_pow_pos (ordFinitePart α.1 + m),
        half_pow_pos (ordFinitePart α.1 + n)]
    have h2 : (1 / 2 : ℝ) ^ (ordFinitePart α.1 + m) ≤ (1 / 2 : ℝ) ^ N :=
      half_pow_antitone (hm.trans (Nat.le_add_left m _))
    have h3 : (1 / 2 : ℝ) ^ (ordFinitePart α.1 + n) ≤ (1 / 2 : ℝ) ^ N :=
      half_pow_antitone (hn.trans (Nat.le_add_left n _))
    linarith
  · intro β _ hl
    rw [convergesTo_iff]
    have heq : (fun n ↦ ex34Dist β (ex34Map^[n] α)) =
        fun n ↦ (1 / 2 : ℝ) ^ (ordFinitePart α.1 + n) := by
      ext n
      have hlt : ordLimitPart (ex34Map^[n] α).1 < ordLimitPart β.1 := by
        rw [ordLimitPart_ex34Map_iterate]
        exact (ordLimitPart_lt_iff_ordNextLimit_le).mpr hl
      rw [ex34Dist_eq_of_ordLimitPart_lt hlt, ordFinitePart_ex34Map_iterate]
    rw [heq]
    have hshift : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + ordFinitePart α.1)) atTop (nhds 0) :=
      (tendsto_add_atTop_iff_nat (ordFinitePart α.1)).mpr tendsto_half_pow_atTop
    simpa [Nat.add_comm] using hshift
  · intro β hl hconv
    rw [convergesTo_iff] at hconv
    have heq : (fun n ↦ ex34Dist β (ex34Map^[n] α)) =
        fun n ↦ |(1 / 2 : ℝ) ^ ordFinitePart β.1 - (1 / 2 : ℝ) ^ (ordFinitePart α.1 + n)| := by
      ext n
      rw [ex34Dist_eq_of_ordLimitPart_eq (hl.trans (ordLimitPart_ex34Map_iterate α n).symm),
        ordFinitePart_ex34Map_iterate]
    rw [heq] at hconv
    have hshift : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (ordFinitePart α.1 + n)) atTop (nhds 0) := by
      simpa [Nat.add_comm] using
        (tendsto_add_atTop_iff_nat (ordFinitePart α.1)).mpr tendsto_half_pow_atTop
    have hlim : Tendsto
        (fun n : ℕ ↦ |(1 / 2 : ℝ) ^ ordFinitePart β.1 - (1 / 2 : ℝ) ^ (ordFinitePart α.1 + n)|)
        atTop (nhds |(1 / 2 : ℝ) ^ ordFinitePart β.1 - 0|) :=
      (tendsto_const_nhds.sub hshift).abs
    have h0 := tendsto_nhds_unique hconv hlim
    simp only [sub_zero, abs_of_pos (half_pow_pos _)] at h0
    exact (half_pow_pos (ordFinitePart β.1)).ne' h0.symm

private lemma exists_bdd_of_convergesTo {u : ℕ → CountableOrdinal} {γ : CountableOrdinal}
    (hu : ConvergesTo ex34Dist u γ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ordLimitPart (u n).1 ≤ ordLimitPart γ.1 := by
  rw [convergesTo_iff, Metric.tendsto_atTop] at hu
  obtain ⟨N₀, hN₀⟩ := hu 1 zero_lt_one
  refine ⟨N₀, fun n hn ↦ ?_⟩
  by_contra! hlt
  have h1 := hN₀ n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ex34Dist_nonneg γ (u n)),
    ex34Dist_eq_of_lt_ordLimitPart hlt] at h1
  linarith [half_pow_pos (ordFinitePart (u n).1)]

private lemma iSup_le_of_eventually_le {f : ℕ → Ordinal.{0}} {c : Ordinal.{0}}
    (hstrict : ∀ n : ℕ, f n < ⨆ m, f m)
    {N₀ : ℕ} (hev : ∀ n ≥ N₀, f n ≤ c) :
    (⨆ n, f n) ≤ c := by
  refine ciSup_le fun n ↦ ?_
  by_cases hn : N₀ ≤ n
  · exact hev n hn
  · have hex : ∃ m ≥ N₀, f n < f m := by
      by_contra! hmax
      have h0 : 0 < N₀ := Nat.pos_of_ne_zero (by omega)
      have hfin : ((Finset.range N₀).image f).Nonempty :=
        ⟨f 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr h0)⟩
      let M : Ordinal.{0} := ((Finset.range N₀).image f).max' hfin
      have hM : ∀ k : ℕ, f k ≤ M := by
        intro k
        by_cases hk : k < N₀
        · exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk))
        · exact (hmax k (Nat.not_lt.mp hk)).trans
            (Finset.le_max' _ _ (Finset.mem_image_of_mem _
              (Finset.mem_range.mpr (Nat.not_le.mp hn))))
      obtain ⟨k, _, hkM⟩ := Finset.mem_image.mp (Finset.max'_mem _ hfin)
      dsimp only [M] at hM
      rw [← hkM] at hM
      exact (hstrict k).not_ge (ciSup_le hM)
    obtain ⟨m, hmN, hnm⟩ := hex
    exact hnm.le.trans (hev m hmN)

/-- **Property 2(3) of Example 3.4** (`\label{E3.4}`, line 810): whenever
$\check{\alpha} = \vec{\alpha}$, $i(\alpha_n) \to \infty$ and the minimum limit point equals
$\vec{\alpha}$. -/
theorem ex34_property_2_part3 {u : ℕ → CountableOrdinal} (hu : ∃ γ, ConvergesTo ex34Dist u γ)
    (heq : (⨆ n, ordLimitPart (u n).1) = ⨆ n, ordNextLimit (u n).1) :
    Tendsto (fun n ↦ ordFinitePart (u n).1) atTop atTop ∧
      ∀ γ : CountableOrdinal, ConvergesTo ex34Dist u γ →
        (⨆ n, ordNextLimit (u n).1) ≤ γ.1 ∧
          ConvergesTo ex34Dist u ⟨⨆ n, ordNextLimit (u n).1,
            Ordinal.iSup_lt_omega_one (fun n ↦ ordNextLimit_lt_omega_one (u n).2)⟩ := by
  have hbdd₀ : BddAbove (Set.range (fun n ↦ ordLimitPart (u n).1)) :=
    ⟨ω₁, by rintro _ ⟨n, rfl⟩; exact ((ordLimitPart_le _).trans_lt (u n).2).le⟩
  have hbdd₁ : BddAbove (Set.range (fun n ↦ ordNextLimit (u n).1)) :=
    ⟨ω₁, by rintro _ ⟨n, rfl⟩; exact (ordNextLimit_lt_omega_one (u n).2).le⟩
  set l₀ := ⨆ n, ordLimitPart (u n).1
  set l₁ := ⨆ n, ordNextLimit (u n).1
  have hl₁_lt : l₁ < ω₁ := Ordinal.iSup_lt_omega_one (fun n ↦ ordNextLimit_lt_omega_one (u n).2)
  have hstrict : ∀ n : ℕ, ordLimitPart (u n).1 < l₁ := by
    intro n
    have h1 : ordLimitPart (u n).1 < ordNextLimit (u n).1 := by
      rw [ordNextLimit_def]
      exact lt_add_of_pos_right _ Ordinal.omega0_pos
    exact h1.trans_le (le_ciSup hbdd₁ n)
  have hstrict₀ : ∀ n : ℕ, ordLimitPart (u n).1 < ⨆ m, ordLimitPart (u m).1 := by
    intro n
    change ordLimitPart (u n).1 < l₀
    rw [heq]
    exact hstrict n
  have hl₁_pre : Order.IsSuccPrelimit l₁ := by
    rw [← heq]
    exact isSuccPrelimit_iSup_of_isSuccPrelimit hbdd₀ (fun n ↦ isSuccPrelimit_ordLimitPart _)
  obtain ⟨γ₀, hγ₀⟩ := hu
  have ht₀ : Tendsto (fun n ↦ ordFinitePart (u n).1) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    obtain ⟨N₀, hN₀⟩ := exists_bdd_of_convergesTo hγ₀
    have hl₁_le : l₁ ≤ ordLimitPart γ₀.1 := by
      rw [← heq]
      exact iSup_le_of_eventually_le hstrict₀ hN₀
    rw [convergesTo_iff, Metric.tendsto_atTop] at hγ₀
    obtain ⟨N₁, hN₁⟩ := hγ₀ ((1 / 2 : ℝ) ^ B) (half_pow_pos B)
    rw [Filter.eventually_atTop]
    refine ⟨N₁, fun n hn ↦ ?_⟩
    have hdist := hN₁ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ex34Dist_nonneg γ₀ (u n)),
      ex34Dist_eq_of_ordLimitPart_lt ((hstrict n).trans_le hl₁_le)] at hdist
    by_contra! hlt
    exact hdist.not_ge (half_pow_antitone hlt.le)
  refine ⟨ht₀, fun γ hγ ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_bdd_of_convergesTo hγ
  have hl₁_le : l₁ ≤ ordLimitPart γ.1 := by
    rw [← heq]
    exact iSup_le_of_eventually_le hstrict₀ hN₀
  refine ⟨hl₁_le.trans (ordLimitPart_le γ.1), ?_⟩
  rw [convergesTo_iff]
  have heq_dist : (fun n ↦ ex34Dist ⟨l₁, hl₁_lt⟩ (u n)) =
      fun n ↦ (1 / 2 : ℝ) ^ ordFinitePart (u n).1 := by
    ext n
    have hlt : ordLimitPart (u n).1 < ordLimitPart (⟨l₁, hl₁_lt⟩ : CountableOrdinal).1 := by
      rw [ordLimitPart_eq_self_iff.mpr hl₁_pre]
      exact hstrict n
    exact ex34Dist_eq_of_ordLimitPart_lt hlt
  rw [heq_dist]
  exact tendsto_half_pow_atTop.comp ht₀

/-- **Property 2 of Example 3.4** (`\label{E3.4}`, lines 801–810, sharp form): for any
convergent Cauchy sequence $(u_n)$ in $(X, d)$ with $\check{\alpha} = \sup_n l(u_n)$ and
$\vec{\alpha} = \sup_n l'(u_n)$:
1. Either $i(u_n) \to b$ for some $b \in \mathbb{N}$ or $i(u_n) \to \infty$;
2. When $i(u_n) \to b \in \mathbb{N}$ and no initial term exceeds the strict tail supremum
   ($\forall n,\, l(u_n) \le \sup_k l(u_{k+n+1})$), $\{n : l(u_n) \ne \check{\alpha}\}$ is finite
   and the minimum limit point $\alpha_{\min}$ satisfies $l(\alpha_{\min}) = \check{\alpha}$;
3. When $\check{\alpha} = \vec{\alpha}$, $i(u_n) \to \infty$ and $\alpha_{\min} = \vec{\alpha}$. -/
theorem ex34_property_2 {u : ℕ → CountableOrdinal} (hu : ∃ γ, ConvergesTo ex34Dist u γ)
    (hc : IsCauchySeq ex34Dist u) :
    ((∃ b : ℕ, Tendsto (fun n ↦ ordFinitePart (u n).1) atTop (nhds b)) ∨
      Tendsto (fun n ↦ ordFinitePart (u n).1) atTop atTop) ∧
    ((∃ b : ℕ, Tendsto (fun n ↦ ordFinitePart (u n).1) atTop (nhds b)) →
      (∀ n : ℕ, ordLimitPart (u n).1 ≤ ⨆ k, ordLimitPart (u (k + n + 1)).1) →
        {n : ℕ | ordLimitPart (u n).1 ≠ ⨆ m, ordLimitPart (u m).1}.Finite ∧
          ∃ α_min : CountableOrdinal,
            ConvergesTo ex34Dist u α_min ∧
            (∀ γ : CountableOrdinal, ConvergesTo ex34Dist u γ → α_min ≤ γ) ∧
            ordLimitPart α_min.1 = ⨆ m, ordLimitPart (u m).1) ∧
    ((⨆ n, ordLimitPart (u n).1) = (⨆ n, ordNextLimit (u n).1) →
      Tendsto (fun n ↦ ordFinitePart (u n).1) atTop atTop ∧
        ∃ α_min : CountableOrdinal,
          ConvergesTo ex34Dist u α_min ∧
          (∀ γ : CountableOrdinal, ConvergesTo ex34Dist u γ → α_min ≤ γ) ∧
          α_min.1 = ⨆ m, ordNextLimit (u m).1) := by
  obtain ⟨N₀, hN₀⟩ := hc 1 zero_lt_one
  have hL_const : ∀ m ≥ N₀, ∀ n ≥ N₀, ordLimitPart (u m).1 = ordLimitPart (u n).1 := by
    intro m hm n hn
    rcases lt_trichotomy (ordLimitPart (u m).1) (ordLimitPart (u n).1) with hlt | heq | hgt
    · have h1 := hN₀ m n hm hn
      rw [ex34Dist_eq_of_lt_ordLimitPart hlt] at h1
      linarith [half_pow_pos (ordFinitePart (u n).1)]
    · exact heq
    · have h1 := hN₀ n m hn hm
      rw [ex34Dist_eq_of_lt_ordLimitPart hgt] at h1
      linarith [half_pow_pos (ordFinitePart (u m).1)]
  set L := ordLimitPart (u N₀).1
  have hL_ev : ∀ n ≥ N₀, ordLimitPart (u n).1 = L := fun n hn ↦ hL_const n hn N₀ le_rfl
  have hreal_cauchy : CauchySeq (fun n : ℕ ↦ (1 / 2 : ℝ) ^ ordFinitePart (u (n + N₀)).1) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hc ε hε
    refine ⟨N₁, fun m hm n hn ↦ ?_⟩
    have hm' : N₀ ≤ m + N₀ := Nat.le_add_left N₀ m
    have hn' : N₀ ≤ n + N₀ := Nat.le_add_left N₀ n
    have hdist := hN₁ (m + N₀) (n + N₀) (hm.trans (Nat.le_add_right m N₀))
      (hn.trans (Nat.le_add_right n N₀))
    rw [ex34Dist_eq_of_ordLimitPart_eq ((hL_ev _ hm').trans (hL_ev _ hn').symm)] at hdist
    simpa [Real.dist_eq] using hdist
  obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete hreal_cauchy
  have hr_dichotomy :
      (∃ b : ℕ, Tendsto (fun n ↦ ordFinitePart (u n).1) atTop (nhds b)) ∨
        Tendsto (fun n ↦ ordFinitePart (u n).1) atTop atTop := by
    by_cases hr0 : r = 0
    · right
      rw [hr0, Metric.tendsto_atTop] at hr
      rw [Filter.tendsto_atTop]
      intro B
      obtain ⟨M, hM⟩ := hr ((1 / 2 : ℝ) ^ B) (half_pow_pos B)
      rw [Filter.eventually_atTop]
      refine ⟨M + N₀, fun n hn ↦ ?_⟩
      have hsub : M ≤ n - N₀ := Nat.le_sub_of_add_le hn
      have hadd : n - N₀ + N₀ = n := Nat.sub_add_cancel (Nat.le_of_add_left_le hn)
      have h1 := hM (n - N₀) hsub
      rw [hadd, Real.dist_eq, sub_zero, abs_of_pos (half_pow_pos _)] at h1
      by_contra! hlt
      exact h1.not_ge (half_pow_antitone hlt.le)
    · left
      have hr_pos : 0 < r := lt_of_le_of_ne
        (ge_of_tendsto' hr fun n ↦ (half_pow_pos _).le) (Ne.symm hr0)
      obtain ⟨K, hK⟩ := exists_half_pow_lt (half_pos hr_pos)
      rw [Metric.tendsto_atTop] at hr
      obtain ⟨M₁, hM₁⟩ := hr (r / 2) (half_pos hr_pos)
      obtain ⟨M₂, hM₂⟩ := hr ((1 / 2 : ℝ) ^ (K + 1) / 2) (half_pos (half_pow_pos _))
      set M := max M₁ M₂
      set b := ordFinitePart (u (M + N₀)).1
      have hb_le : b ≤ K := by
        have h1 := hM₁ M (le_max_left M₁ M₂)
        rw [Real.dist_eq, abs_lt] at h1
        by_contra! hgt
        have h2 : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ K := half_pow_antitone hgt.le
        linarith
      refine ⟨b, tendsto_atTop_nhds.mpr fun U hbU hU ↦ ?_⟩
      refine ⟨M + N₀, fun n hn ↦ ?_⟩
      have hn' : M ≤ n - N₀ := Nat.le_sub_of_add_le hn
      have hadd : n - N₀ + N₀ = n := Nat.sub_add_cancel (Nat.le_of_add_left_le hn)
      have h1 := hM₂ M (le_max_right M₁ M₂)
      have h2 := hM₂ (n - N₀) ((le_max_right M₁ M₂).trans hn')
      rw [hadd] at h2
      rw [Real.dist_eq] at h1 h2
      have hfi : ordFinitePart (u n).1 = b := by
        by_contra hne
        have hsep : (1 / 2 : ℝ) ^ (K + 1) ≤
            |(1 / 2 : ℝ) ^ b - (1 / 2 : ℝ) ^ ordFinitePart (u n).1| :=
          (half_pow_antitone (Nat.add_le_add_right hb_le 1)).trans
            (half_pow_succ_le_abs_sub_of_ne (Ne.symm hne))
        have htri : |(1 / 2 : ℝ) ^ b - (1 / 2 : ℝ) ^ ordFinitePart (u n).1| ≤
            |(1 / 2 : ℝ) ^ b - r| + |(1 / 2 : ℝ) ^ ordFinitePart (u n).1 - r| := by
          rw [abs_sub_le_iff]
          constructor <;> linarith [le_abs_self ((1 / 2 : ℝ) ^ b - r),
            neg_le_abs ((1 / 2 : ℝ) ^ b - r),
            le_abs_self ((1 / 2 : ℝ) ^ ordFinitePart (u n).1 - r),
            neg_le_abs ((1 / 2 : ℝ) ^ ordFinitePart (u n).1 - r)]
        linarith
      rw [hfi]
      exact hbU
  refine ⟨hr_dichotomy, ?_, ?_⟩
  · rintro ⟨b, hb⟩ htail
    have hbdd : BddAbove (Set.range (fun n ↦ ordLimitPart (u n).1)) :=
      ⟨ω₁, by rintro _ ⟨n, rfl⟩; exact ((ordLimitPart_le _).trans_lt (u n).2).le⟩
    have hle_L : ∀ d n : ℕ, N₀ ≤ n + d → ordLimitPart (u n).1 ≤ L := by
      intro d
      induction d with
      | zero => intro n hn; exact (hL_ev n (by omega)).le
      | succ d ih =>
        intro n hn
        have hbdd_shift : BddAbove (Set.range (fun k ↦ ordLimitPart (u (k + n + 1)).1)) :=
          ⟨ω₁, by rintro _ ⟨k, rfl⟩; exact ((ordLimitPart_le _).trans_lt (u _).2).le⟩
        exact (htail n).trans (ciSup_le fun k ↦ ih (k + n + 1) (by omega))
    have hl₀_eq : (⨆ n, ordLimitPart (u n).1) = L :=
      le_antisymm (ciSup_le fun n ↦ hle_L N₀ n (by omega)) (hL_ev N₀ le_rfl ▸ le_ciSup hbdd N₀)
    have hfin_set : {n : ℕ | ordLimitPart (u n).1 ≠ ⨆ m, ordLimitPart (u m).1}.Finite := by
      rw [hl₀_eq]
      refine (Set.finite_Iio N₀).subset fun n hn ↦ ?_
      by_contra hge
      rw [Set.mem_Iio, not_lt] at hge
      exact hn (hL_ev n hge)
    have hev_b : ∃ N₁ : ℕ, ∀ n ≥ N₁, ordFinitePart (u n).1 = b := by
      have hopen : IsOpen ({b} : Set ℕ) := isOpen_discrete _
      obtain ⟨N₁, hN₁⟩ := tendsto_atTop_nhds.mp hb {b} rfl hopen
      exact ⟨N₁, fun n hn ↦ hN₁ n hn⟩
    obtain ⟨N₁, hN₁⟩ := hev_b
    set M := max N₀ N₁
    have hu_const : ∀ n ≥ M, u n = u M := by
      intro n hn
      apply Subtype.ext
      calc (u n).1 = ordLimitPart (u n).1 + (ordFinitePart (u n).1 : Ordinal.{0}) :=
            (ordLimitPart_add_ordFinitePart (u n).1).symm
        _ = L + (b : Ordinal.{0}) := by
            rw [hL_ev n ((le_max_left N₀ N₁).trans hn), hN₁ n ((le_max_right N₀ N₁).trans hn)]
        _ = ordLimitPart (u M).1 + (ordFinitePart (u M).1 : Ordinal.{0}) := by
            rw [hL_ev M (le_max_left N₀ N₁), hN₁ M (le_max_right N₀ N₁)]
        _ = (u M).1 := ordLimitPart_add_ordFinitePart (u M).1
    refine ⟨hfin_set, u M, ?_, ?_, ?_⟩
    · rw [convergesTo_iff, Metric.tendsto_atTop]
      intro ε hε
      refine ⟨M, fun n hn ↦ ?_⟩
      rw [hu_const n hn, ex34Dist_self, dist_self]
      exact hε
    · intro γ hγ
      rw [convergesTo_iff, Metric.tendsto_atTop] at hγ
      have hzero : ex34Dist γ (u M) = 0 := by
        refine le_antisymm (le_of_not_gt fun hpos ↦ ?_) (ex34Dist_nonneg γ (u M))
        obtain ⟨N₂, hN₂⟩ := hγ (ex34Dist γ (u M)) hpos
        have h1 := hN₂ (max M N₂) (le_max_right M N₂)
        rw [hu_const (max M N₂) (le_max_left M N₂), Real.dist_eq, sub_zero,
          abs_of_nonneg (ex34Dist_nonneg γ (u M))] at h1
        exact lt_irrefl _ h1
      rw [ex34Dist_eq_zero_iff.mp hzero]
    · rw [hl₀_eq]
      exact hL_ev M (le_max_left N₀ N₁)
  · intro heq
    obtain ⟨ht_top, hmin⟩ := ex34_property_2_part3 hu heq
    have hl₁_lt : (⨆ m, ordNextLimit (u m).1) < ω₁ :=
      Ordinal.iSup_lt_omega_one (fun m ↦ ordNextLimit_lt_omega_one (u m).2)
    refine ⟨ht_top, ⟨⨆ m, ordNextLimit (u m).1, hl₁_lt⟩, ?_, ?_, rfl⟩
    · obtain ⟨γ₀, hγ₀⟩ := hu
      exact (hmin γ₀ hγ₀).2
    · intro γ hγ
      exact (hmin γ hγ).1

/-- Counterexample showing that for a convergent non-Cauchy sequence $(u_n)$ in $(X, d)$, the
finite remainder $i(u_n)$ need not converge in $\mathbb{N} \cup \{\infty\}$ (see `README.md`,
`## Formalization Notes`): take $u_{2k} = \omega$ and $u_{2k+1} = k$. -/
theorem ex34_property_2_part1_counterexample :
    ∃ (u : ℕ → CountableOrdinal) (γ : CountableOrdinal),
      ConvergesTo ex34Dist u γ ∧
      ¬ (∃ b : ℕ, Tendsto (fun n ↦ ordFinitePart (u n).1) atTop (nhds b)) ∧
      ¬ Tendsto (fun n ↦ ordFinitePart (u n).1) atTop atTop := by
  have hw : Ordinal.omega0 < ω₁ := Ordinal.omega0_lt_omega_one
  let γ : CountableOrdinal := ⟨Ordinal.omega0, hw⟩
  let u : ℕ → CountableOrdinal := fun n ↦
    if Even n then γ else ⟨((n / 2 : ℕ) : Ordinal.{0}), (Ordinal.natCast_lt_omega0 _).trans hw⟩
  have hγ_lim : ordLimitPart γ.1 = Ordinal.omega0 :=
    ordLimitPart_eq_self_iff.mpr Ordinal.isSuccLimit_omega0.isSuccPrelimit
  have hγ0 : ordFinitePart γ.1 = 0 := by
    have h1 := ordFinitePart_ordLimitPart Ordinal.omega0
    rwa [hγ_lim] at h1
  have hconv : ConvergesTo ex34Dist u γ := by
    rw [convergesTo_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_half_pow_lt hε
    refine ⟨2 * N + 1, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ex34Dist_nonneg γ (u n))]
    by_cases hev : Even n
    · simp [u, hev, hε]
    · have hlt : ordLimitPart (u n).1 < ordLimitPart γ.1 := by
        simp only [u, hev, ↓reduceIte, ordLimitPart_natCast, hγ_lim, Ordinal.omega0_pos]
      rw [ex34Dist_eq_of_ordLimitPart_lt hlt]
      have hfi : ordFinitePart (u n).1 = n / 2 := by
        simp only [u, hev, ↓reduceIte, ordFinitePart_natCast]
      rw [hfi]
      exact (half_pow_antitone (by omega)).trans_lt hN
  refine ⟨u, γ, hconv, ?_, ?_⟩
  · rintro ⟨b, hb⟩
    have hopen : IsOpen ({b} : Set ℕ) := isOpen_discrete _
    obtain ⟨N, hN⟩ := tendsto_atTop_nhds.mp hb {b} rfl hopen
    have h1 := hN (2 * (N + b + 1)) (by omega)
    have h2 := hN (2 * (N + b + 1) + 1) (by omega)
    have hev1 : Even (2 * (N + b + 1)) := ⟨N + b + 1, by ring⟩
    have hodd2 : ¬ Even (2 * (N + b + 1) + 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨N + b + 1, rfl⟩
    simp only [u, hev1, ↓reduceIte, mem_singleton_iff] at h1
    simp only [u, hodd2, ↓reduceIte, ordFinitePart_natCast, mem_singleton_iff] at h2
    omega
  · intro htop
    rw [Filter.tendsto_atTop] at htop
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htop 1)
    have h1 := hN (2 * N) (by omega)
    have hev1 : Even (2 * N) := ⟨N, by ring⟩
    simp only [u, hev1, ↓reduceIte, hγ0] at h1
    omega

/-- Counterexample showing that $\check{\alpha} < \vec{\alpha}$ does not force $b < \omega$ or
$l(\alpha_{\min}) = \check{\alpha}$ in Property 2(2) (see `README.md`,
`## Formalization Notes`): for $u_n = n \in \omega$, $(u_n)$ is Cauchy and converges to $\omega$,
$\check{\alpha} = 0 < \omega = \vec{\alpha}$, yet $i(u_n) = n \to \infty$ and
$\alpha_{\min} = \omega \notin O(0, g)$. -/
theorem ex34_property_2_part2_counterexample :
    ∃ u : ℕ → CountableOrdinal,
      IsCauchySeq ex34Dist u ∧
      (∃ γ, ConvergesTo ex34Dist u γ) ∧
      (⨆ n, ordLimitPart (u n).1) < (⨆ n, ordNextLimit (u n).1) ∧
      Tendsto (fun n ↦ ordFinitePart (u n).1) atTop atTop ∧
      ∀ γ : CountableOrdinal, ConvergesTo ex34Dist u γ →
        ordLimitPart γ.1 ≠ ⨆ n, ordLimitPart (u n).1 := by
  have hw : Ordinal.omega0 < ω₁ := Ordinal.omega0_lt_omega_one
  let z0 : CountableOrdinal := ⟨0, Ordinal.omega_pos 1⟩
  let u : ℕ → CountableOrdinal := fun n ↦ ex34Map^[n] z0
  have hl_eq : ∀ n : ℕ, ordLimitPart (u n).1 = 0 := fun n ↦ by
    simp [u, z0]
  have hnext_eq : ∀ n : ℕ, ordNextLimit (u n).1 = Ordinal.omega0 := fun n ↦ by
    simp [ordNextLimit_def, hl_eq n]
  have hsup0 : (⨆ n, ordLimitPart (u n).1) = 0 := by
    simp [hl_eq]
  have hsup1 : (⨆ n, ordNextLimit (u n).1) = Ordinal.omega0 := by
    simp [hnext_eq]
  refine ⟨u, (ex34_property_1 z0).2.1, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨Ordinal.omega0, hw⟩, ?_⟩
    have hlt : z0.1 < Ordinal.omega0 := Ordinal.omega0_pos
    have hle : ordNextLimit z0.1 ≤ ordLimitPart Ordinal.omega0 := by
      rw [ordNextLimit_def,
        ordLimitPart_eq_self_iff.mpr Ordinal.isSuccLimit_omega0.isSuccPrelimit]
      simp [z0]
    exact (ex34_property_1 z0).2.2.1 ⟨Ordinal.omega0, hw⟩ hlt hle
  · rw [hsup0, hsup1]
    exact Ordinal.omega0_pos
  · have hfin : (fun n ↦ ordFinitePart (u n).1) = fun n ↦ n := by
      ext n
      simp [u, z0]
    rw [hfin]
    exact tendsto_natCast_atTop_atTop
  · intro γ hγ hlim0
    rw [hsup0] at hlim0
    have hlim_z0 : ordLimitPart γ.1 = ordLimitPart z0.1 := by simp [z0, hlim0]
    exact (ex34_property_1 z0).2.2.2 γ hlim_z0 hγ

/-- **Property 3 of Example 3.4** (`\label{E3.4}`, lines 813–881): $(X, d)$ is a complete
$T_0$-quasimetric space. -/
theorem ex34_property_3 : Metric.IsT0QuasiMetric ex34Dist ∧ IsComplete ex34Dist := by
  have hq : Metric.IsT0QuasiMetric ex34Dist := by
    rw [Metric.isT0QuasiMetric_iff]
    refine ⟨⟨⟨ex34Dist_nonneg, ex34Dist_self⟩, fun x y z ↦ ?_⟩,
      fun x y hxy _ ↦ ex34Dist_eq_zero_iff.mp hxy⟩
    rcases lt_trichotomy (ordLimitPart x.1) (ordLimitPart y.1) with hxy | hxy | hyx <;>
      rcases lt_trichotomy (ordLimitPart y.1) (ordLimitPart z.1) with hyz | hyz | hzy
    · -- Case 8: l(x) < l(y) < l(z)
      rw [ex34Dist_eq_of_lt_ordLimitPart (hxy.trans hyz),
        ex34Dist_eq_of_lt_ordLimitPart hxy, ex34Dist_eq_of_lt_ordLimitPart hyz]
      linarith [half_pow_pos (ordFinitePart y.1)]
    · -- Case 6: l(x) < l(y) = l(z)
      rw [ex34Dist_eq_of_lt_ordLimitPart (hyz ▸ hxy),
        ex34Dist_eq_of_lt_ordLimitPart hxy, ex34Dist_eq_of_ordLimitPart_eq hyz]
      linarith [neg_le_abs ((1 / 2 : ℝ) ^ ordFinitePart y.1 - (1 / 2 : ℝ) ^ ordFinitePart z.1)]
    · -- Cases 4, 9, 10: l(x) < l(y) and l(z) < l(y)
      rcases lt_trichotomy (ordLimitPart x.1) (ordLimitPart z.1) with hxz | hxz | hzx
      · -- Case 9: l(x) < l(z) < l(y)
        rw [ex34Dist_eq_of_lt_ordLimitPart hxz,
          ex34Dist_eq_of_lt_ordLimitPart hxy, ex34Dist_eq_of_ordLimitPart_lt hzy]
        linarith [half_pow_pos (ordFinitePart y.1)]
      · -- Case 4: l(x) = l(z) < l(y)
        rw [ex34Dist_eq_of_ordLimitPart_eq hxz,
          ex34Dist_eq_of_lt_ordLimitPart hxy, ex34Dist_eq_of_ordLimitPart_lt hzy]
        linarith [abs_half_pow_sub_le_one (ordFinitePart x.1) (ordFinitePart z.1),
          half_pow_pos (ordFinitePart y.1), half_pow_pos (ordFinitePart z.1)]
      · -- Case 10: l(z) < l(x) < l(y)
        rw [ex34Dist_eq_of_ordLimitPart_lt hzx,
          ex34Dist_eq_of_lt_ordLimitPart hxy, ex34Dist_eq_of_ordLimitPart_lt hzy]
        linarith [half_pow_pos (ordFinitePart y.1)]
    · -- Case 2: l(x) = l(y) < l(z)
      rw [ex34Dist_eq_of_lt_ordLimitPart (hxy.symm ▸ hyz),
        ex34Dist_eq_of_ordLimitPart_eq hxy, ex34Dist_eq_of_lt_ordLimitPart hyz]
      linarith [abs_nonneg ((1 / 2 : ℝ) ^ ordFinitePart x.1 - (1 / 2 : ℝ) ^ ordFinitePart y.1)]
    · -- Case 1: l(x) = l(y) = l(z)
      rw [ex34Dist_eq_of_ordLimitPart_eq (hxy.trans hyz),
        ex34Dist_eq_of_ordLimitPart_eq hxy, ex34Dist_eq_of_ordLimitPart_eq hyz]
      exact abs_sub_le _ _ _
    · -- Case 3: l(z) < l(x) = l(y)
      rw [ex34Dist_eq_of_ordLimitPart_lt (hxy.symm ▸ hzy),
        ex34Dist_eq_of_ordLimitPart_eq hxy, ex34Dist_eq_of_ordLimitPart_lt hzy]
      linarith [abs_nonneg ((1 / 2 : ℝ) ^ ordFinitePart x.1 - (1 / 2 : ℝ) ^ ordFinitePart y.1)]
    · -- Cases 5, 11, 12: l(y) < l(x) and l(y) < l(z)
      rcases lt_trichotomy (ordLimitPart x.1) (ordLimitPart z.1) with hxz | hxz | hzx
      · -- Case 11: l(y) < l(x) < l(z)
        rw [ex34Dist_eq_of_lt_ordLimitPart hxz,
          ex34Dist_eq_of_ordLimitPart_lt hyx, ex34Dist_eq_of_lt_ordLimitPart hyz]
        linarith [half_pow_pos (ordFinitePart y.1)]
      · -- Case 5: l(y) < l(x) = l(z)
        rw [ex34Dist_eq_of_ordLimitPart_eq hxz,
          ex34Dist_eq_of_ordLimitPart_lt hyx, ex34Dist_eq_of_lt_ordLimitPart hyz]
        linarith [abs_half_pow_sub_le_one (ordFinitePart x.1) (ordFinitePart z.1),
          half_pow_pos (ordFinitePart y.1), half_pow_pos (ordFinitePart z.1)]
      · -- Case 12: l(y) < l(z) < l(x)
        rw [ex34Dist_eq_of_ordLimitPart_lt hzx,
          ex34Dist_eq_of_ordLimitPart_lt hyx, ex34Dist_eq_of_lt_ordLimitPart hyz]
        linarith [half_pow_le_one (ordFinitePart z.1), half_pow_pos (ordFinitePart y.1)]
    · -- Case 7: l(y) = l(z) < l(x)
      rw [ex34Dist_eq_of_ordLimitPart_lt (hyz ▸ hyx),
        ex34Dist_eq_of_ordLimitPart_lt hyx, ex34Dist_eq_of_ordLimitPart_eq hyz]
      linarith [neg_le_abs ((1 / 2 : ℝ) ^ ordFinitePart y.1 - (1 / 2 : ℝ) ^ ordFinitePart z.1)]
    · -- Case 13: l(z) < l(y) < l(x)
      rw [ex34Dist_eq_of_ordLimitPart_lt (hzy.trans hyx),
        ex34Dist_eq_of_ordLimitPart_lt hyx, ex34Dist_eq_of_ordLimitPart_lt hzy]
      linarith [half_pow_pos (ordFinitePart y.1)]
  refine ⟨hq, ?_⟩
  rw [isComplete_iff]
  intro u hc
  obtain ⟨N₀, hN₀⟩ := hc 1 zero_lt_one
  have hL_const : ∀ m ≥ N₀, ∀ n ≥ N₀, ordLimitPart (u m).1 = ordLimitPart (u n).1 := by
    intro m hm n hn
    rcases lt_trichotomy (ordLimitPart (u m).1) (ordLimitPart (u n).1) with hlt | heq | hgt
    · have h1 := hN₀ m n hm hn
      rw [ex34Dist_eq_of_lt_ordLimitPart hlt] at h1
      linarith [half_pow_pos (ordFinitePart (u n).1)]
    · exact heq
    · have h1 := hN₀ n m hn hm
      rw [ex34Dist_eq_of_lt_ordLimitPart hgt] at h1
      linarith [half_pow_pos (ordFinitePart (u m).1)]
  set L := ordLimitPart (u N₀).1
  have hL_ev : ∀ n ≥ N₀, ordLimitPart (u n).1 = L := fun n hn ↦ hL_const n hn N₀ le_rfl
  have hreal_cauchy : CauchySeq (fun n : ℕ ↦ (1 / 2 : ℝ) ^ ordFinitePart (u (n + N₀)).1) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hc ε hε
    refine ⟨N₁, fun m hm n hn ↦ ?_⟩
    have hdist := hN₁ (m + N₀) (n + N₀) (hm.trans (Nat.le_add_right m N₀))
      (hn.trans (Nat.le_add_right n N₀))
    rw [ex34Dist_eq_of_ordLimitPart_eq ((hL_ev _ (Nat.le_add_left N₀ m)).trans
      (hL_ev _ (Nat.le_add_left N₀ n)).symm)] at hdist
    simpa [Real.dist_eq] using hdist
  obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete hreal_cauchy
  by_cases hr0 : r = 0
  · refine ⟨⟨ordNextLimit (u N₀).1, ordNextLimit_lt_omega_one (u N₀).2⟩, ?_⟩
    rw [convergesTo_iff, Metric.tendsto_atTop]
    rw [hr0, Metric.tendsto_atTop] at hr
    intro ε hε
    obtain ⟨M, hM⟩ := hr ε hε
    refine ⟨M + N₀, fun n hn ↦ ?_⟩
    have hlt : ordLimitPart (u n).1 <
        ordLimitPart (⟨ordNextLimit (u N₀).1, ordNextLimit_lt_omega_one (u N₀).2⟩ :
          CountableOrdinal).1 := by
      rw [ordLimitPart_eq_self_iff.mpr (isSuccLimit_ordNextLimit (u N₀).1).isSuccPrelimit,
        hL_ev n (Nat.le_of_add_left_le hn), ordNextLimit_def]
      exact lt_add_of_pos_right _ Ordinal.omega0_pos
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ex34Dist_nonneg _ _),
      ex34Dist_eq_of_ordLimitPart_lt hlt]
    have h1 := hM (n - N₀) (Nat.le_sub_of_add_le hn)
    rw [Nat.sub_add_cancel (Nat.le_of_add_left_le hn), Real.dist_eq, sub_zero,
      abs_of_pos (half_pow_pos _)] at h1
    exact h1
  · have hr_pos : 0 < r := lt_of_le_of_ne
      (ge_of_tendsto' hr fun n ↦ (half_pow_pos _).le) (Ne.symm hr0)
    obtain ⟨K, hK⟩ := exists_half_pow_lt (half_pos hr_pos)
    rw [Metric.tendsto_atTop] at hr
    obtain ⟨M₁, hM₁⟩ := hr (r / 2) (half_pos hr_pos)
    obtain ⟨M₂, hM₂⟩ := hr ((1 / 2 : ℝ) ^ (K + 1) / 2) (half_pos (half_pow_pos _))
    set M := max M₁ M₂
    set b := ordFinitePart (u (M + N₀)).1
    have hb_le : b ≤ K := by
      have h1 := hM₁ M (le_max_left M₁ M₂)
      rw [Real.dist_eq, abs_lt] at h1
      by_contra! hgt
      have h2 : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ K := half_pow_antitone hgt.le
      linarith
    refine ⟨u (M + N₀), ?_⟩
    rw [convergesTo_iff, Metric.tendsto_atTop]
    intro ε hε
    refine ⟨M + N₀, fun n hn ↦ ?_⟩
    have hadd : n - N₀ + N₀ = n := Nat.sub_add_cancel (Nat.le_of_add_left_le hn)
    have h1 := hM₂ M (le_max_right M₁ M₂)
    have h2 := hM₂ (n - N₀) ((le_max_right M₁ M₂).trans (Nat.le_sub_of_add_le hn))
    rw [hadd] at h2
    rw [Real.dist_eq] at h1 h2
    have hfi : ordFinitePart (u n).1 = b := by
      by_contra hne
      have hsep : (1 / 2 : ℝ) ^ (K + 1) ≤
          |(1 / 2 : ℝ) ^ b - (1 / 2 : ℝ) ^ ordFinitePart (u n).1| :=
        (half_pow_antitone (Nat.add_le_add_right hb_le 1)).trans
          (half_pow_succ_le_abs_sub_of_ne (Ne.symm hne))
      have htri : |(1 / 2 : ℝ) ^ b - (1 / 2 : ℝ) ^ ordFinitePart (u n).1| ≤
          |(1 / 2 : ℝ) ^ b - r| + |(1 / 2 : ℝ) ^ ordFinitePart (u n).1 - r| := by
        rw [abs_sub_le_iff]
        constructor <;> linarith [le_abs_self ((1 / 2 : ℝ) ^ b - r),
          neg_le_abs ((1 / 2 : ℝ) ^ b - r),
          le_abs_self ((1 / 2 : ℝ) ^ ordFinitePart (u n).1 - r),
          neg_le_abs ((1 / 2 : ℝ) ^ ordFinitePart (u n).1 - r)]
      linarith
    have heq_u : u n = u (M + N₀) := by
      apply Subtype.ext
      calc (u n).1 = ordLimitPart (u n).1 + (ordFinitePart (u n).1 : Ordinal.{0}) :=
            (ordLimitPart_add_ordFinitePart (u n).1).symm
        _ = ordLimitPart (u (M + N₀)).1 + (ordFinitePart (u (M + N₀)).1 : Ordinal.{0}) := by
            rw [hL_ev n (Nat.le_of_add_left_le hn), hL_ev (M + N₀) (Nat.le_add_left N₀ M), hfi]
        _ = (u (M + N₀)).1 := ordLimitPart_add_ordFinitePart _
    rw [heq_u, ex34Dist_self, dist_self]
    exact hε

/-- **Property 4 of Example 3.4** (`\label{E3.4}`, line 883): $d(g(x), g(y)) < d(x, y)$ for all
distinct $x, y \in X$. -/
theorem ex34_property_4 {x y : CountableOrdinal} (hxy : x ≠ y) :
    ex34Dist (ex34Map x) (ex34Map y) < ex34Dist x y := by
  have hl_map : ∀ z : CountableOrdinal, ordLimitPart (ex34Map z).1 = ordLimitPart z.1 :=
    ordLimitPart_ex34Map
  rcases lt_trichotomy (ordLimitPart x.1) (ordLimitPart y.1) with hl | hl | hl
  · rw [ex34Dist_eq_of_lt_ordLimitPart (by rwa [hl_map, hl_map]),
      ex34Dist_eq_of_lt_ordLimitPart hl, ordFinitePart_ex34Map]
    linarith [half_pow_strictAnti_succ (ordFinitePart y.1)]
  · rw [ex34Dist_eq_of_ordLimitPart_eq (by rwa [hl_map, hl_map]),
      ex34Dist_eq_of_ordLimitPart_eq hl, ordFinitePart_ex34Map, ordFinitePart_ex34Map]
    have hne_i : ordFinitePart x.1 ≠ ordFinitePart y.1 :=
      fun hi ↦ hxy (countableOrdinal_ext_of_parts hl hi)
    have hpos : 0 < |(1 / 2 : ℝ) ^ ordFinitePart x.1 - (1 / 2 : ℝ) ^ ordFinitePart y.1| :=
      lt_of_lt_of_le (half_pow_pos _) (half_pow_succ_le_abs_sub_of_ne hne_i)
    have hhalf : |(1 / 2 : ℝ) ^ (ordFinitePart x.1 + 1) - (1 / 2 : ℝ) ^ (ordFinitePart y.1 + 1)| =
        (1 / 2 : ℝ) * |(1 / 2 : ℝ) ^ ordFinitePart x.1 - (1 / 2 : ℝ) ^ ordFinitePart y.1| := by
      simp only [pow_succ', ← mul_sub, abs_mul,
        abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
    linarith
  · rw [ex34Dist_eq_of_ordLimitPart_lt (by rwa [hl_map, hl_map]),
      ex34Dist_eq_of_ordLimitPart_lt hl, ordFinitePart_ex34Map]
    exact half_pow_strictAnti_succ (ordFinitePart y.1)
where
  half_pow_strictAnti_succ (k : ℕ) : (1 / 2 : ℝ) ^ (k + 1) < (1 / 2 : ℝ) ^ k := by
    have h1 : (1 / 2 : ℝ) ^ k = 2 * (1 / 2 : ℝ) ^ (k + 1) := by ring
    linarith [half_pow_pos (k + 1)]

/-- **Property 5 of Example 3.4** (`\label{E3.4}`, lines 885–887): for every $n \in \omega$,
$X_n = \{\alpha \in X : i(\alpha) \le n\}$ is a closed, discrete, metrizable subspace of
$(X, \mathcal{T}(d))$ satisfying $d(x, y) \ge 2^{-n}$ for all distinct $x, y \in X_n$, and
$X \setminus X_n$ is open. -/
theorem ex34_property_5 (n : ℕ) :
    let X_n : Set CountableOrdinal := {x : CountableOrdinal | ordFinitePart x.1 ≤ n}
    @IsClosed CountableOrdinal (Metric.weakMetricTopology ex34Dist) X_n ∧
    @DiscreteTopology X_n
      (TopologicalSpace.induced Subtype.val (Metric.weakMetricTopology ex34Dist)) ∧
    @TopologicalSpace.MetrizableSpace X_n
      (TopologicalSpace.induced Subtype.val (Metric.weakMetricTopology ex34Dist)) ∧
    (∀ x ∈ X_n, ∀ y ∈ X_n, x ≠ y → (1 / 2 : ℝ) ^ n ≤ ex34Dist x y) ∧
    @IsOpen CountableOrdinal (Metric.weakMetricTopology ex34Dist) X_nᶜ := by
  intro X_n
  let _ : TopologicalSpace CountableOrdinal := Metric.weakMetricTopology ex34Dist
  have hopen_compl : IsOpen X_nᶜ := by
    rw [Metric.isOpen_weakMetricTopology_iff]
    intro x hx
    simp only [mem_compl_iff, mem_ofPred_eq, not_le, X_n] at hx
    refine ⟨(1 / 2 : ℝ) ^ (ordFinitePart x.1 + 1), half_pow_pos _, fun y hy ↦ ?_⟩
    rw [QuasiUniformity.mem_forwardOpenBall] at hy
    simp only [mem_compl_iff, mem_ofPred_eq, not_le, X_n]
    by_contra! hyn
    rcases lt_trichotomy (ordLimitPart x.1) (ordLimitPart y.1) with hl | hl | hl
    · rw [ex34Dist_eq_of_lt_ordLimitPart hl] at hy
      linarith [half_pow_pos (ordFinitePart y.1), half_pow_le_one (ordFinitePart x.1 + 1)]
    · rw [ex34Dist_eq_of_ordLimitPart_eq hl] at hy
      have hge : (1 / 2 : ℝ) ^ (ordFinitePart x.1 + 1) ≤
          |(1 / 2 : ℝ) ^ ordFinitePart x.1 - (1 / 2 : ℝ) ^ ordFinitePart y.1| :=
        half_pow_succ_le_abs_sub_of_ne (by omega)
      linarith
    · rw [ex34Dist_eq_of_ordLimitPart_lt hl] at hy
      have hge : (1 / 2 : ℝ) ^ (ordFinitePart x.1 + 1) ≤ (1 / 2 : ℝ) ^ ordFinitePart y.1 :=
        half_pow_antitone (by omega)
      linarith
  have hclosed : IsClosed X_n := isOpen_compl_iff.mp hopen_compl
  have hsep : ∀ x ∈ X_n, ∀ y ∈ X_n, x ≠ y → (1 / 2 : ℝ) ^ n ≤ ex34Dist x y := by
    intro x hx y hy hxy
    simp only [mem_ofPred_eq, X_n] at hx hy
    rcases lt_trichotomy (ordLimitPart x.1) (ordLimitPart y.1) with hl | hl | hl
    · rw [ex34Dist_eq_of_lt_ordLimitPart hl]
      linarith [half_pow_pos (ordFinitePart y.1), half_pow_le_one n]
    · rw [ex34Dist_eq_of_ordLimitPart_eq hl]
      have hne_i : ordFinitePart x.1 ≠ ordFinitePart y.1 :=
        fun hi ↦ hxy (countableOrdinal_ext_of_parts hl hi)
      exact half_pow_le_abs_sub_of_ne hx hy hne_i
    · rw [ex34Dist_eq_of_ordLimitPart_lt hl]
      exact half_pow_antitone hy
  have hdisc : DiscreteTopology X_n := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro ⟨x, hx⟩
    rw [isOpen_induced_iff]
    refine ⟨QuasiUniformity.forwardOpenBall ex34Dist x ((1 / 2 : ℝ) ^ (n + 1)),
      Metric.isOpen_forwardOpenBall_weakMetricTopology
        (Metric.isT0QuasiMetric_iff.mp ex34_property_3.1).1 _ _,
      ?_⟩
    ext ⟨y, hy⟩
    simp only [mem_preimage, QuasiUniformity.mem_forwardOpenBall, mem_singleton_iff,
      Subtype.mk.injEq]
    refine ⟨fun hlt ↦ ?_, fun h ↦ by subst h; simp⟩
    by_contra hne
    have hge := hsep x hx y hy (Ne.symm hne)
    have hlt2 : (1 / 2 : ℝ) ^ (n + 1) < (1 / 2 : ℝ) ^ n := by
      have h1 : (1 / 2 : ℝ) ^ n = 2 * (1 / 2 : ℝ) ^ (n + 1) := by ring
      linarith [half_pow_pos (n + 1)]
    linarith
  have hmetr : @TopologicalSpace.MetrizableSpace X_n
      (TopologicalSpace.induced Subtype.val (Metric.weakMetricTopology ex34Dist)) :=
    @DiscreteTopology.metrizableSpace X_n _ hdisc
  exact ⟨hclosed, hdisc, hmetr, hsep, hopen_compl⟩

/-- In Property 5, $X \setminus X_n$ fails to be dense in the whole space $X$ because every
finite ordinal $k < \omega$ (in particular $0 \in X_n$) is an isolated point of
$(X, \mathcal{T}(d))$ (see `README.md`, `## Formalization Notes`). -/
theorem ex34_property_5_compl_not_dense (n : ℕ) :
    ¬ @Dense CountableOrdinal (Metric.weakMetricTopology ex34Dist)
      {x : CountableOrdinal | ordFinitePart x.1 ≤ n}ᶜ := by
  let _ : TopologicalSpace CountableOrdinal := Metric.weakMetricTopology ex34Dist
  let z0 : CountableOrdinal := ⟨0, Ordinal.omega_pos 1⟩
  have hz0_open : IsOpen ({z0} : Set CountableOrdinal) := by
    rw [Metric.isOpen_weakMetricTopology_iff]
    intro z hz
    rw [mem_singleton_iff] at hz
    subst hz
    refine ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩
    rw [QuasiUniformity.mem_forwardOpenBall] at hy
    rw [mem_singleton_iff]
    by_contra hne
    rcases lt_trichotomy (ordLimitPart z0.1) (ordLimitPart y.1) with hl | hl | hl
    · rw [ex34Dist_eq_of_lt_ordLimitPart hl] at hy
      linarith [half_pow_pos (ordFinitePart y.1)]
    · rw [ex34Dist_eq_of_ordLimitPart_eq hl] at hy
      simp only [z0, ordFinitePart_zero, pow_zero] at hy
      have hy_pos : 1 ≤ ordFinitePart y.1 := by
        by_contra! h0
        have hy0 : ordFinitePart y.1 = 0 := Nat.lt_one_iff.mp h0
        apply hne
        apply Subtype.ext
        calc y.1 = ordLimitPart y.1 + (ordFinitePart y.1 : Ordinal.{0}) :=
              (ordLimitPart_add_ordFinitePart y.1).symm
          _ = 0 := by simp [← hl, z0, hy0]
          _ = z0.1 := rfl
      have h1 : (1 / 2 : ℝ) ^ ordFinitePart y.1 ≤ 1 / 2 := by
        simpa using half_pow_antitone hy_pos
      have hge : 1 / 2 ≤ |1 - (1 / 2 : ℝ) ^ ordFinitePart y.1| :=
        (by linarith : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ ordFinitePart y.1).trans (le_abs_self _)
      linarith
    · simp [z0] at hl
  intro hdense
  obtain ⟨y, hy_sing, hy_compl⟩ :=
    dense_iff_inter_open.mp hdense {z0} hz0_open ⟨z0, rfl⟩
  rw [mem_singleton_iff] at hy_sing
  subst hy_sing
  simp [z0] at hy_compl

/-- $(X, d)$ in Example 3.4 is not an $H$-distance space: $\omega$ and $\omega \cdot 2$ are
distinct points whose distances from $k \in \omega$ both equal $2^{-k} \to 0$. -/
theorem ex34Dist_not_isHDistance : ¬ IsHDistance ex34Dist := by
  intro hH
  have hw1 : Ordinal.omega0 < ω₁ := Ordinal.omega0_lt_omega_one
  have hw2 : Ordinal.omega0 + Ordinal.omega0 < ω₁ := add_lt_omega_one hw1 hw1
  let x : CountableOrdinal := ⟨Ordinal.omega0, hw1⟩
  let y : CountableOrdinal := ⟨Ordinal.omega0 + Ordinal.omega0, hw2⟩
  have hxy : x ≠ y := by
    intro h
    have hval : Ordinal.omega0 = Ordinal.omega0 + Ordinal.omega0 := congrArg Subtype.val h
    exact (lt_add_of_pos_right Ordinal.omega0 Ordinal.omega0_pos).ne hval
  obtain ⟨δ, hδ, hsum⟩ := (isHDistance_iff.mp hH).2 hxy
  obtain ⟨k, hk⟩ := exists_half_pow_lt (half_pos hδ)
  let zk : CountableOrdinal := ⟨(k : Ordinal.{0}), (Ordinal.natCast_lt_omega0 k).trans hw1⟩
  have hxk : ordLimitPart zk.1 < ordLimitPart x.1 := by
    have hx_lim : ordLimitPart x.1 = Ordinal.omega0 :=
      ordLimitPart_eq_self_iff.mpr Ordinal.isSuccLimit_omega0.isSuccPrelimit
    simp [zk, hx_lim]
  have hyk : ordLimitPart zk.1 < ordLimitPart y.1 := by
    have hy_lim : ordLimitPart y.1 = Ordinal.omega0 + Ordinal.omega0 :=
      ordLimitPart_eq_self_iff.mpr
        (Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0).isSuccPrelimit
    simp only [zk, ordLimitPart_natCast, hy_lim]
    exact Ordinal.omega0_pos.trans (lt_add_of_pos_right _ Ordinal.omega0_pos)
  have h1 := hsum zk
  rw [ex34Dist_eq_of_ordLimitPart_lt hxk, ex34Dist_eq_of_ordLimitPart_lt hyk] at h1
  simp only [zk, ordFinitePart_natCast] at h1
  linarith

end Properties

end Papers.arxiv_1701_00519
