module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo and Rosario Maggistro,
"Hybrid thermostatic approximations of junctions for some optimal control problems on networks",
arXiv:1710.07160 (v1), https://arxiv.org/abs/1710.07160. Original paper copyright (c) 2017 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1710_07160.Defs

/-!
# Delayed Thermostatic Switching Trajectories and Value Functions

This module formalizes the two-branch (`Bool`) and three-branch cyclic (`Fin 3`) delayed
thermostatic approximations of Bagagiolo and Maggistro (`arXiv:1710.07160v1`) on top of
`Papers.«arxiv-1710.07160».Defs`:

1. **Two-branch delayed thermostat (`Bool`)**: switching step and recursive epoch schedule
   (`twoThermStep`, `twoThermEpoch`), monotonicity and non-Zeno
   completeness (`twoThermEpoch_nonZeno`, `twoThermActiveIdx_spec`),
   hybrid state-mode trajectory (`twoThermTraj`), first-switch tail renewal and
   discounted-cost splitting identities (`twoThermTraj_tail_of_firstSwitch`,
   `twoThermRunningCost_discountedCost_split`), and thermostatic value functions
   (`twoThermostatVal`, `tildeThermostatVal`).
2. **Three-branch cyclic delayed thermostat (`Fin 3`)**: switching step and recursive epoch
   schedule (`threeThermStep`, `threeThermEpoch`), monotonicity and
   non-Zeno completeness (`threeThermEpoch_nonZeno`,
   `threeThermActiveIdx_spec`), hybrid trajectory (`threeThermTraj`),
   first-switch tail renewal and discounted-cost splitting identities, and thermostatic value
   functions (`threeThermostatVal`, `threeThermostatExtVal`).

## Main declarations

* `twoThermStep`, `twoThermEpoch`,
  `twoThermEpoch_nonZeno`, `twoThermActiveIdx`,
  `twoThermActiveIdx_spec`, `twoThermTraj`,
  `twoThermTraj_tail_of_firstSwitch`, `twoThermRunningCost`,
  `twoThermRunningCost_discountedCost_split`, `twoThermostatVal`,
  `tildeThermostatVal`
* `threeThermStep`, `threeThermEpoch`,
  `threeThermEpoch_nonZeno`, `threeThermActiveIdx`,
  `threeThermActiveIdx_spec`, `threeThermTraj`,
  `threeThermTraj_tail_of_firstSwitch`, `threeThermRunningCost`,
  `threeThermRunningCost_discountedCost_split`,
  `threeThermostatVal`, `threeThermostatExtVal`

## Source correspondence

* `\label{sec:3}`, `\label{s2}`, `\label{th:sistemapprox}`, `\label{eq:[4]}`, `\label{s1}`:
  `twoThermEpoch`, `twoThermEpoch_nonZeno`,
  `twoThermTraj`, `twoThermostatVal`,
  `tildeThermostatVal`.
* `\label{sec:4}`, `\label{s4}`, `\label{s5}`, `\label{Approx3}`, `\label{RO}`:
  `threeThermEpoch`, `threeThermEpoch_nonZeno`,
  `threeThermTraj`, `threeThermostatVal`,
  `threeThermostatExtVal`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1710_07160

section DelayedThermostats

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]

private lemma measurableSet_withTop_le (u : WithTop ℝ) :
    MeasurableSet {t : ℝ | u ≤ (t : WithTop ℝ)} := by
  cases u with
  | top =>
    have : {t : ℝ | (⊤ : WithTop ℝ) ≤ (t : WithTop ℝ)} = ∅ := by ext t; simp
    rw [this]; exact MeasurableSet.empty
  | coe T =>
    have : {t : ℝ | (T : WithTop ℝ) ≤ (t : WithTop ℝ)} = Ici T := by ext t; simp
    rw [this]; exact measurableSet_Ici

private lemma measurableSet_lt_withTop (u : WithTop ℝ) :
    MeasurableSet {t : ℝ | (t : WithTop ℝ) < u} := by
  cases u with
  | top =>
    have : {t : ℝ | (t : WithTop ℝ) < (⊤ : WithTop ℝ)} = univ := by ext t; simp
    rw [this]; exact MeasurableSet.univ
  | coe T =>
    have : {t : ℝ | (t : WithTop ℝ) < (T : WithTop ℝ)} = Iio T := by ext t; simp
    rw [this]; exact measurableSet_Iio

/-! ### Section 1: Two-Branch Delayed Thermostat (`Bool`) -/

/-- Single switching step for the two-branch delayed thermostat (`true` = branch `+1` on
`[-ε, ∞)`, `false` = branch `-1` on `(-∞, ε]`). -/
def twoThermStep (ε : ℝ) (f₁ f₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (s : WithTop ℝ × ℝ × Bool) : WithTop ℝ × ℝ × Bool :=
  match s.1 with
  | ⊤ => s
  | (T : ℝ) =>
      if s.2.2 then
        let τ := firstExitIci (-ε)
          (branchTraj f₁ hf₁ (shiftControl T α) (measurable_shiftControl T hα) s.2.1)
        ((T : WithTop ℝ) + τ, -ε, false)
      else
        let τ := firstExitIic ε
          (branchTraj f₂ hf₂ (shiftControl T α) (measurable_shiftControl T hα) s.2.1)
        ((T : WithTop ℝ) + τ, ε, true)

private lemma twoThermStep_top (ε : ℝ) (f₁ f₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (x : ℝ) (b : Bool) :
    twoThermStep ε f₁ f₂ hf₁ hf₂ α hα (⊤, x, b) = (⊤, x, b) := rfl

private lemma twoThermStep_coe_true (ε : ℝ) (f₁ f₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (T x : ℝ) :
    twoThermStep ε f₁ f₂ hf₁ hf₂ α hα ((T : WithTop ℝ), x, true) =
      ((T : WithTop ℝ) + firstExitIci (-ε)
        (branchTraj f₁ hf₁ (shiftControl T α) (measurable_shiftControl T hα) x), -ε, false) := by
  rw [twoThermStep]; simp

private lemma twoThermStep_coe_false (ε : ℝ) (f₁ f₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (T x : ℝ) :
    twoThermStep ε f₁ f₂ hf₁ hf₂ α hα ((T : WithTop ℝ), x, false) =
      ((T : WithTop ℝ) + firstExitIic ε
        (branchTraj f₂ hf₂ (shiftControl T α) (measurable_shiftControl T hα) x), ε, true) := by
  rw [twoThermStep]; simp

/-- Switching epoch schedule `(t_n, x_n, b_n)` (`n : ℕ`) of the two-branch delayed thermostat. -/
def twoThermEpoch (ε : ℝ) (f₁ f₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) : ℕ → WithTop ℝ × ℝ × Bool
  | 0 => (((0 : ℝ) : WithTop ℝ), x₀, b₀)
  | n + 1 => twoThermStep ε f₁ f₂ hf₁ hf₂ α hα (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ n)

theorem twoThermEpoch_def (ε : ℝ) (f₁ f₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) (n : ℕ) :
    twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ n =
      match n with
      | 0 => (((0 : ℝ) : WithTop ℝ), x₀, b₀)
      | m + 1 =>
          twoThermStep ε f₁ f₂ hf₁ hf₂ α hα (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ m) := by
  cases n <;> rfl

@[simp, grind =]
theorem twoThermEpoch_zero (ε : ℝ) (f₁ f₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) :
    twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ 0 = (((0 : ℝ) : WithTop ℝ), x₀, b₀) := by
  rw [twoThermEpoch_def]

theorem twoThermEpoch_one (ε : ℝ) (f₁ f₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) :
    twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ 1 =
      if b₀ then (firstExitIci (-ε) (branchTraj f₁ hf₁ α hα x₀), -ε, false)
      else (firstExitIic ε (branchTraj f₂ hf₂ α hα x₀), ε, true) := by
  cases b₀
  · change twoThermStep ε f₁ f₂ hf₁ hf₂ α hα (((0 : ℝ) : WithTop ℝ), x₀, false) = _
    rw [twoThermStep_coe_false, WithTop.coe_zero, zero_add, branchTraj_shiftControl_zero hf₂ hα x₀]
    simp
  · change twoThermStep ε f₁ f₂ hf₁ hf₂ α hα (((0 : ℝ) : WithTop ℝ), x₀, true) = _
    rw [twoThermStep_coe_true, WithTop.coe_zero, zero_add, branchTraj_shiftControl_zero hf₁ hα x₀]
    simp

private lemma twoThermStep_fst_mono (ε : ℝ) (f₁ f₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (s : WithTop ℝ × ℝ × Bool) :
    s.1 ≤ (twoThermStep ε f₁ f₂ hf₁ hf₂ α hα s).1 := by
  rcases s with ⟨t, x, b⟩
  cases t with
  | top => rw [twoThermStep_top]
  | coe T =>
    cases b
    · rw [twoThermStep_coe_false]
      exact le_add_of_le_of_nonneg le_rfl (zero_le_firstExitIic _ _)
    · rw [twoThermStep_coe_true]
      exact le_add_of_le_of_nonneg le_rfl (zero_le_firstExitIci _ _)

theorem twoThermEpoch_fst_mono (ε : ℝ) (f₁ f₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) :
    Monotone fun n ↦ (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ n).1 :=
  monotone_nat_of_le_succ fun _ ↦ twoThermStep_fst_mono ε f₁ f₂ hf₁ hf₂ α hα _

theorem zero_le_twoThermEpoch_fst (ε : ℝ) (f₁ f₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) (n : ℕ) :
    ((0 : ℝ) : WithTop ℝ) ≤ (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ n).1 :=
  twoThermEpoch_fst_mono ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ (Nat.zero_le n)

private lemma twoThermStep_state {ε : ℝ} {f₁ f₂ : ℝ → A → ℝ}
    {hf₁ : IsBranchDynamics f₁} {hf₂ : IsBranchDynamics f₂}
    {α : ℝ → A} {hα : Measurable α} {s : WithTop ℝ × ℝ × Bool} {T : ℝ}
    (hT : (twoThermStep ε f₁ f₂ hf₁ hf₂ α hα s).1 = (T : WithTop ℝ)) :
    (twoThermStep ε f₁ f₂ hf₁ hf₂ α hα s).2 =
      if (twoThermStep ε f₁ f₂ hf₁ hf₂ α hα s).2.2 then (ε, true) else (-ε, false) := by
  rcases s with ⟨t, x, b⟩
  cases t with
  | top => rw [twoThermStep_top] at hT; exact absurd hT WithTop.top_ne_coe
  | coe T₀ =>
    cases b
    · rw [twoThermStep_coe_false]; simp
    · rw [twoThermStep_coe_true]; simp

private lemma branchTraj_shiftControl_add (f : ℝ → A → ℝ) (hf : IsBranchDynamics f)
    {α : ℝ → A} (hα : Measurable α) (T S x : ℝ) :
    branchTraj f hf (shiftControl (T + S) α) (measurable_shiftControl (T + S) hα) x =
      branchTraj f hf (shiftControl S (shiftControl T α))
        (measurable_shiftControl S (measurable_shiftControl T hα)) x := by
  ext t
  rcases le_total t 0 with ht | ht
  · rw [branchTraj_of_nonpos hf _ x ht, branchTraj_of_nonpos hf _ x ht]
  · exact branchTraj_congr hf _ _ x ht
      (fun r _ ↦ (congrFun (shiftControl_shiftControl T S α) r).symm) t ⟨ht, le_rfl⟩

/-- Non-Zeno lower bound for the two-branch delayed thermostat (`0 < ε`). -/
theorem twoThermEpoch_nonZeno {ε : ℝ} (_hε : 0 < ε) (f₁ f₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) (n : ℕ) :
    (((n : ℝ) * (2 * ε / max hf₁.bound hf₂.bound) : ℝ) : WithTop ℝ) ≤
      (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ (n + 1)).1 := by
  set M := max hf₁.bound hf₂.bound
  have hM : 0 < M := lt_of_lt_of_le hf₁.bound_pos (le_max_left _ _)
  set Δ := 2 * ε / M
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, zero_mul] using
      zero_le_twoThermEpoch_fst ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ 1
  | succ k ih =>
    set ep := twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ (k + 1)
    change _ ≤ (twoThermStep ε f₁ f₂ hf₁ hf₂ α hα ep).1
    rcases h_ep : ep with ⟨t1, x, b⟩
    cases hfst : t1 with
    | top => rw [twoThermStep_top]; exact le_top
    | coe T =>
      have hfst' : (twoThermStep ε f₁ f₂ hf₁ hf₂ α hα
          (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ k)).1 = (T : WithTop ℝ) := by
        have h1 := congrArg Prod.fst h_ep; simpa [ep, twoThermEpoch, hfst] using h1
      have hst := twoThermStep_state hfst'
      have hTk : (k : ℝ) * Δ ≤ T := WithTop.coe_le_coe.mp (by
        rwa [show ep.1 = (T : WithTop ℝ) by rw [h_ep, hfst]] at ih)
      cases b
      · have hx : x = -ε := by
          have h2 := congrArg (fun p ↦ p.2.1) h_ep
          have h3 := congrArg (fun p ↦ p.2.2) h_ep
          dsimp only at h2 h3
          have hb : (twoThermStep ε f₁ f₂ hf₁ hf₂ α hα
              (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ k)).2.2 = false := by
            change ep.2.2 = false; exact h3
          have hst' := congrArg Prod.fst hst
          rw [hb] at hst'
          change ep.2.1 = _ at hst'
          exact h2.symm.trans hst'
        rw [hx, twoThermStep_coe_false]
        have hstep : (Δ : WithTop ℝ) ≤ firstExitIic ε
            (branchTraj f₂ hf₂ (shiftControl T α) (measurable_shiftControl T hα) (-ε)) := by
          have hd := div_le_firstExitIic_of_lipschitz (b := ε) (M := M)
            (y := branchTraj f₂ hf₂ (shiftControl T α) (measurable_shiftControl T hα) (-ε))
            hM fun t ht ↦ by
              have hsub := abs_branchTraj_sub_le hf₂ (measurable_shiftControl T hα) (-ε)
                (fun z a ↦ (hf₂.abs_le_bound z a).trans (le_max_right hf₁.bound hf₂.bound))
                ht le_rfl
              rw [branchTraj_zero] at hsub ⊢
              simpa only [sub_zero, abs_of_nonneg ht] using hsub
          rwa [branchTraj_zero, show ε - -ε = 2 * ε by ring] at hd
        calc ((((k + 1 : ℕ) : ℝ) * Δ : ℝ) : WithTop ℝ)
            ≤ ((T + Δ : ℝ) : WithTop ℝ) := by rw [WithTop.coe_le_coe]; push_cast; linarith
          _ = (T : WithTop ℝ) + (Δ : WithTop ℝ) := WithTop.coe_add T Δ
          _ ≤ (T : WithTop ℝ) + firstExitIic ε
              (branchTraj f₂ hf₂ (shiftControl T α) (measurable_shiftControl T hα) (-ε)) :=
            add_le_add_right hstep (T : WithTop ℝ)
      · have hx : x = ε := by
          have h2 := congrArg (fun p ↦ p.2.1) h_ep
          have h3 := congrArg (fun p ↦ p.2.2) h_ep
          dsimp only at h2 h3
          have hb : (twoThermStep ε f₁ f₂ hf₁ hf₂ α hα
              (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ k)).2.2 = true := by
            change ep.2.2 = true; exact h3
          have hst' := congrArg Prod.fst hst
          rw [hb] at hst'
          change ep.2.1 = _ at hst'
          exact h2.symm.trans hst'
        rw [hx, twoThermStep_coe_true]
        have hstep : (Δ : WithTop ℝ) ≤ firstExitIci (-ε)
            (branchTraj f₁ hf₁ (shiftControl T α) (measurable_shiftControl T hα) ε) := by
          have hd := div_le_firstExitIci_of_lipschitz (a := -ε) (M := M)
            (y := branchTraj f₁ hf₁ (shiftControl T α) (measurable_shiftControl T hα) ε)
            hM fun t ht ↦ by
              have hsub := abs_branchTraj_sub_le hf₁ (measurable_shiftControl T hα) ε
                (fun z a ↦ (hf₁.abs_le_bound z a).trans (le_max_left hf₁.bound hf₂.bound))
                ht le_rfl
              rw [branchTraj_zero] at hsub ⊢
              simpa only [sub_zero, abs_of_nonneg ht] using hsub
          rwa [branchTraj_zero, show ε - -ε = 2 * ε by ring] at hd
        calc ((((k + 1 : ℕ) : ℝ) * Δ : ℝ) : WithTop ℝ)
            ≤ ((T + Δ : ℝ) : WithTop ℝ) := by rw [WithTop.coe_le_coe]; push_cast; linarith
          _ = (T : WithTop ℝ) + (Δ : WithTop ℝ) := WithTop.coe_add T Δ
          _ ≤ (T : WithTop ℝ) + firstExitIci (-ε)
              (branchTraj f₁ hf₁ (shiftControl T α) (measurable_shiftControl T hα) ε) :=
            add_le_add_right hstep (T : WithTop ℝ)

/-- Active switching epoch index `sup {n : ℕ | t_n ≤ t}` for `twoThermEpoch`. -/
def twoThermActiveIdx (ε : ℝ) (f₁ f₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) (t : ℝ) : ℕ :=
  sSup {n : ℕ | (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ n).1 ≤ (t : WithTop ℝ)}

private lemma twoThermActiveIdx_bddAbove {ε : ℝ} (hε : 0 < ε) (f₁ f₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) (t : ℝ) :
    BddAbove {n : ℕ | (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ n).1 ≤ (t : WithTop ℝ)} := by
  set M := max hf₁.bound hf₂.bound
  have hM : 0 < M := lt_of_lt_of_le hf₁.bound_pos (le_max_left _ _)
  set Δ := 2 * ε / M
  have hΔ : 0 < Δ := div_pos (by positivity) hM
  refine ⟨⌊max t 0 / Δ⌋₊ + 1, fun n hn ↦ ?_⟩
  rcases n with _ | k
  · exact Nat.zero_le _
  · have hnz := (twoThermEpoch_nonZeno hε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ k).trans hn
    have hk : (k : ℝ) * Δ ≤ max t 0 := (WithTop.coe_le_coe.mp hnz).trans (le_max_left t 0)
    exact Nat.succ_le_succ (Nat.le_floor ((le_div_iff₀ hΔ).mpr hk))

/-- Non-Zeno completeness of `twoThermEpoch`: for `0 < ε` and `0 ≤ t`,
`n = twoThermActiveIdx ... t` satisfies `t_n ≤ (t : WithTop ℝ) < t_{n + 1}`. -/
theorem twoThermActiveIdx_spec {ε : ℝ} (hε : 0 < ε) (f₁ f₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let n := twoThermActiveIdx ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ t
    (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ n).1 ≤ (t : WithTop ℝ) ∧
      (t : WithTop ℝ) < (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ (n + 1)).1 := by
  let S := {n : ℕ | (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ n).1 ≤ (t : WithTop ℝ)}
  have h0 : 0 ∈ S := by simp [S, ht]
  have hbdd := twoThermActiveIdx_bddAbove hε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ t
  refine ⟨Nat.sSup_mem ⟨0, h0⟩ hbdd, ?_⟩
  by_contra! hle
  exact Nat.not_succ_le_self (sSup S) (le_csSup hbdd hle)

theorem twoThermActiveIdx_unique {ε : ℝ} (f₁ f₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) {t : ℝ} {n : ℕ}
    (hle : (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ n).1 ≤ (t : WithTop ℝ))
    (hlt : (t : WithTop ℝ) < (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ (n + 1)).1) :
    twoThermActiveIdx ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ t = n := by
  have hmono := twoThermEpoch_fst_mono ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀
  have hbdd : BddAbove {m : ℕ | (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ m).1 ≤ (t : WithTop ℝ)} :=
    ⟨n, fun m hm ↦ by
      by_contra! hgt
      exact not_le_of_gt hlt ((hmono (Nat.succ_le_of_lt hgt)).trans hm)⟩
  exact le_antisymm
    (csSup_le ⟨n, hle⟩ fun m hm ↦ by
      by_contra! hgt
      exact not_le_of_gt hlt ((hmono (Nat.succ_le_of_lt hgt)).trans hm))
    (le_csSup hbdd hle)

/-- Evaluate a single epoch `(T_n, x_n, b_n)` at time `t`. -/
def evalTwoThermEpoch (f₁ f₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (ep : WithTop ℝ × ℝ × Bool) (t : ℝ) : ℝ × Bool :=
  match ep.1 with
  | ⊤ => ep.2
  | (T : ℝ) =>
      if ep.2.2 then
        (branchTraj f₁ hf₁ (shiftControl T α) (measurable_shiftControl T hα) ep.2.1 (t - T), true)
      else
        (branchTraj f₂ hf₂ (shiftControl T α) (measurable_shiftControl T hα) ep.2.1 (t - T), false)

/-- Hybrid state-mode trajectory `(x(t), i(t)) : ℝ × Bool` of the two-branch delayed thermostat. -/
def twoThermTraj (ε : ℝ) (f₁ f₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) (t : ℝ) : ℝ × Bool :=
  if t ≤ 0 then (x₀, b₀)
  else evalTwoThermEpoch f₁ f₂ hf₁ hf₂ α hα
    (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀
      (twoThermActiveIdx ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ t)) t

theorem twoThermTraj_def (ε : ℝ) (f₁ f₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ t : ℝ) :
    twoThermTraj ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ t =
      if t ≤ 0 then (x₀, b₀)
      else evalTwoThermEpoch f₁ f₂ hf₁ hf₂ α hα
        (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀
          (twoThermActiveIdx ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ t)) t := by
  rw [twoThermTraj]

@[simp, grind =]
theorem twoThermTraj_zero (ε : ℝ) (f₁ f₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) :
    twoThermTraj ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ 0 = (x₀, b₀) := by
  rw [twoThermTraj_def, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]

/-- Before the first switch (`0 ≤ t`, `(t : WithTop ℝ) < t₁`), `twoThermTraj` follows the initial
branch trajectory with constant mode `b₀`. -/
theorem twoThermTraj_of_lt_firstSwitch {ε : ℝ} (f₁ f₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (hlt : (t : WithTop ℝ) < (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ 1).1) :
    twoThermTraj ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ t =
      (if b₀ then branchTraj f₁ hf₁ α hα x₀ t else branchTraj f₂ hf₂ α hα x₀ t, b₀) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · cases b₀ <;> simp
  · have hidx : twoThermActiveIdx ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ t = 0 :=
      twoThermActiveIdx_unique f₁ f₂ hf₁ hf₂ α hα b₀ x₀ (by simp [ht0]) hlt
    rw [twoThermTraj_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ht_pos h).elim, hidx]
    cases b₀ <;> simp [evalTwoThermEpoch, sub_zero]

private lemma twoThermEpoch_shift_succ (ε : ℝ) (f₁ f₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) {T : ℝ}
    (hT : (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ 1).1 = (T : WithTop ℝ)) (k : ℕ) :
    let x₁ := if b₀ then -ε else ε
    let ep' := twoThermEpoch ε f₁ f₂ hf₁ hf₂
      (shiftControl T α) (measurable_shiftControl T hα) (!b₀) x₁ k
    twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ (k + 1) = ((T : WithTop ℝ) + ep'.1, ep'.2) := by
  induction k with
  | zero =>
    cases b₀
    · rw [twoThermEpoch_one] at hT ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hT ⊢
      rw [hT, twoThermEpoch_zero]; simp
    · rw [twoThermEpoch_one] at hT ⊢; simp only [↓reduceIte] at hT ⊢
      rw [hT, twoThermEpoch_zero]; simp
  | succ m ih =>
    dsimp only at ih ⊢
    change twoThermStep ε f₁ f₂ hf₁ hf₂ α hα (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ (m + 1)) =
      let r := twoThermStep ε f₁ f₂ hf₁ hf₂ (shiftControl T α) (measurable_shiftControl T hα)
        (twoThermEpoch ε f₁ f₂ hf₁ hf₂ (shiftControl T α) (measurable_shiftControl T hα)
          (!b₀) (if b₀ then -ε else ε) m)
      ((T : WithTop ℝ) + r.1, r.2)
    rw [ih]
    set ep' := twoThermEpoch ε f₁ f₂ hf₁ hf₂ (shiftControl T α) (measurable_shiftControl T hα)
      (!b₀) (if b₀ then -ε else ε) m
    rcases ep' with ⟨t', x, b⟩
    cases t' with
    | top => simp [twoThermStep_top]
    | coe S =>
      cases b
      · change twoThermStep ε f₁ f₂ hf₁ hf₂ α hα ((T : WithTop ℝ) + (S : WithTop ℝ), x, false) = _
        rw [← WithTop.coe_add, twoThermStep_coe_false, twoThermStep_coe_false,
          WithTop.coe_add, add_assoc, branchTraj_shiftControl_add f₂ hf₂ hα]
      · change twoThermStep ε f₁ f₂ hf₁ hf₂ α hα ((T : WithTop ℝ) + (S : WithTop ℝ), x, true) = _
        rw [← WithTop.coe_add, twoThermStep_coe_true, twoThermStep_coe_true,
          WithTop.coe_add, add_assoc, branchTraj_shiftControl_add f₁ hf₁ hα]

/-- **First-Switch Tail Renewal Identity (Two-Branch Delayed Thermostat)**. -/
theorem twoThermTraj_tail_of_firstSwitch {ε : ℝ} (hε : 0 < ε) (f₁ f₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) {T s : ℝ}
    (hT : (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ 1).1 = (T : WithTop ℝ)) (hs : 0 < s) :
    twoThermTraj ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ (T + s) =
      twoThermTraj ε f₁ f₂ hf₁ hf₂ (shiftControl T α) (measurable_shiftControl T hα)
        (!b₀) (if b₀ then -ε else ε) s := by
  have hT0 : 0 ≤ T := WithTop.coe_le_coe.mp
    (by rw [← hT]; exact zero_le_twoThermEpoch_fst ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ 1)
  have hTs_pos : 0 < T + s := by linarith
  set x₁ := if b₀ then -ε else ε
  set m := twoThermActiveIdx ε f₁ f₂ hf₁ hf₂ (shiftControl T α) (measurable_shiftControl T hα)
    (!b₀) x₁ s
  have hm_spec := twoThermActiveIdx_spec hε f₁ f₂ hf₁ hf₂ (shiftControl T α)
    (measurable_shiftControl T hα) (!b₀) x₁ hs.le
  have hsh_m := twoThermEpoch_shift_succ ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ hT m
  have hsh_m1 := twoThermEpoch_shift_succ ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ hT (m + 1)
  have hle_m1 : (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ (m + 1)).1 ≤
      ((T + s : ℝ) : WithTop ℝ) := by
    rw [hsh_m, WithTop.coe_add]; exact add_le_add_right hm_spec.1 (T : WithTop ℝ)
  have hlt_m2 : ((T + s : ℝ) : WithTop ℝ) <
      (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ (m + 2)).1 := by
    rw [hsh_m1, WithTop.coe_add]
    cases hu : (twoThermEpoch ε f₁ f₂ hf₁ hf₂ (shiftControl T α) (measurable_shiftControl T hα)
        (!b₀) x₁ (m + 1)).1 with
    | top => exact WithTop.coe_lt_top _
    | coe U =>
      have hm2 : (s : WithTop ℝ) < (U : WithTop ℝ) := by
        have h2 := hm_spec.2
        change (s : WithTop ℝ) < (twoThermEpoch ε f₁ f₂ hf₁ hf₂ (shiftControl T α)
          (measurable_shiftControl T hα) (!b₀) x₁ (m + 1)).1 at h2
        rwa [hu] at h2
      change ((T + s : ℝ) : WithTop ℝ) < ((T : WithTop ℝ) + (U : WithTop ℝ))
      rw [← WithTop.coe_add, WithTop.coe_lt_coe]
      exact add_lt_add_right (WithTop.coe_lt_coe.mp hm2) T
  have hidx_Ts : twoThermActiveIdx ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ (T + s) = m + 1 :=
    twoThermActiveIdx_unique f₁ f₂ hf₁ hf₂ α hα b₀ x₀ hle_m1 hlt_m2
  rw [twoThermTraj_def, twoThermTraj_def,
    ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hTs_pos h).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hs h).elim, hidx_Ts, hsh_m]
  set ep_m := twoThermEpoch ε f₁ f₂ hf₁ hf₂ (shiftControl T α) (measurable_shiftControl T hα)
    (!b₀) x₁ m
  rcases h_epm : ep_m with ⟨t', x, b⟩
  cases ht' : t' with
  | top =>
    have hm1 : ep_m.1 = ⊤ := by rw [h_epm, ht']
    have hle := hm_spec.1
    change ep_m.1 ≤ (s : WithTop ℝ) at hle
    rw [hm1] at hle
    exact absurd hle (not_le_of_gt (WithTop.coe_lt_top s))
  | coe S =>
    dsimp only [evalTwoThermEpoch]
    rw [← WithTop.coe_add]
    cases b <;> dsimp only <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · congr 1; rw [show T + s - (T + S) = s - S by ring]; congr 1; ext r; simp [add_assoc]
    · congr 1; rw [show T + s - (T + S) = s - S by ring]; congr 1; ext r; simp [add_assoc]

/-- Running cost along a two-branch thermostatic trajectory. -/
def twoThermRunningCost (ε : ℝ) (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) (t : ℝ) : ℝ :=
  let z := twoThermTraj ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ t
  if z.2 then ℓ₁ z.1 (α t) else ℓ₂ z.1 (α t)

theorem twoThermRunningCost_def (ε : ℝ) (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ t : ℝ) :
    twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα b₀ x₀ t =
      if (twoThermTraj ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ t).2 then
        ℓ₁ (twoThermTraj ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ t).1 (α t)
      else ℓ₂ (twoThermTraj ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ t).1 (α t) := by
  rw [twoThermRunningCost]

private lemma measurable_evalTwoThermEpoch (f₁ f₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (α : ℝ → A) (hα : Measurable α) (ep : WithTop ℝ × ℝ × Bool) :
    Measurable (evalTwoThermEpoch f₁ f₂ hf₁ hf₂ α hα ep) := by
  rcases ep with ⟨t', x, b⟩
  cases t' with
  | top => exact measurable_const
  | coe T =>
    cases b
    · change Measurable fun t ↦
        (branchTraj f₂ hf₂ (shiftControl T α) (measurable_shiftControl T hα) x (t - T), false)
      exact (((continuous_branchTraj hf₂ (measurable_shiftControl T hα) x).comp
        (continuous_id.sub continuous_const)).measurable).prodMk measurable_const
    · change Measurable fun t ↦
        (branchTraj f₁ hf₁ (shiftControl T α) (measurable_shiftControl T hα) x (t - T), true)
      exact (((continuous_branchTraj hf₁ (measurable_shiftControl T hα) x).comp
        (continuous_id.sub continuous_const)).measurable).prodMk measurable_const

/-- Measurability of `twoThermRunningCost` (`0 < ε`). -/
theorem measurable_twoThermRunningCost {ε : ℝ} (hε : 0 < ε) (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) :
    Measurable (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα b₀ x₀) := by
  let g : ℕ → ℝ → ℝ := fun n t ↦
    let z := evalTwoThermEpoch f₁ f₂ hf₁ hf₂ α hα (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ n) t
    if z.2 then ℓ₁ z.1 (α t) else ℓ₂ z.1 (α t)
  have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n ↦ by
    have hz := measurable_evalTwoThermEpoch f₁ f₂ hf₁ hf₂ α hα
      (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ n)
    exact Measurable.ite (hz.snd (measurableSet_singleton true))
      (hℓ₁.continuous_uncurry.measurable.comp (hz.fst.prodMk hα))
      (hℓ₂.continuous_uncurry.measurable.comp (hz.fst.prodMk hα))
  let E : ℕ → Set ℝ := fun n ↦ {t : ℝ | 0 < t ∧
    (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ n).1 ≤ (t : WithTop ℝ) ∧
    (t : WithTop ℝ) < (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ (n + 1)).1}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦ measurableSet_Ioi.inter
    ((measurableSet_withTop_le _).inter (measurableSet_lt_withTop _))
  let S : ℕ → ℝ → ℝ := fun N t ↦ ∑ n ∈ Finset.range (N + 1), (E n).indicator (g n) t
  have hS_meas : ∀ N, Measurable (S N) := fun N ↦
    Finset.measurable_sum _ fun n _ ↦ (hg_meas n).indicator (hE_meas n)
  have htend : ∀ t : ℝ, Tendsto (fun N ↦ S N t) atTop
      (𝓝 (if t ≤ 0 then 0 else twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα b₀ x₀ t)) := by
    intro t
    by_cases ht : t ≤ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
      refine tendsto_const_nhds.congr fun N ↦ ?_
      symm; refine Finset.sum_eq_zero fun n _ ↦ ?_
      exact Set.indicator_of_notMem (f := g n) fun (hm : t ∈ E n) ↦ not_lt.mpr ht hm.1
    · push Not at ht
      rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ht h).elim]
      set n₀ := twoThermActiveIdx ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ t
      have hspec := twoThermActiveIdx_spec hε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ ht.le
      refine tendsto_atTop_of_eventually_const (i₀ := n₀) fun N hN ↦ ?_
      dsimp only [S]
      rw [Finset.sum_eq_single n₀]
      · rw [Set.indicator_of_mem (s := E n₀) ⟨ht, hspec.1, hspec.2⟩]
        simp only [twoThermRunningCost_def, twoThermTraj,
          ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ht h).elim, g, n₀]
      · intro m _ hm
        exact Set.indicator_of_notMem (f := g m) fun (hmE : t ∈ E m) ↦
          hm (twoThermActiveIdx_unique f₁ f₂ hf₁ hf₂ α hα b₀ x₀ hmE.2.1 hmE.2.2).symm
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  have hpos_meas : Measurable fun t ↦
      if t ≤ 0 then 0 else twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα b₀ x₀ t :=
    measurable_of_tendsto_metrizable hS_meas (tendsto_pi_nhds.mpr htend)
  have heq : twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα b₀ x₀ = fun t ↦
      if t ≤ 0 then (if b₀ then ℓ₁ x₀ (α t) else ℓ₂ x₀ (α t))
      else (if t ≤ 0 then 0 else twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα b₀ x₀ t) := by
    ext t
    by_cases ht : t ≤ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim, twoThermRunningCost_def, twoThermTraj_def,
        ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
    · rw [ite_eq_right_iff.mpr fun h ↦ (ht h).elim, ite_eq_right_iff.mpr fun h ↦ (ht h).elim]
  rw [heq]
  refine Measurable.ite measurableSet_Iic ?_ hpos_meas
  cases b₀
  · exact (hℓ₂.continuous_right x₀).measurable.comp hα
  · exact (hℓ₁.continuous_right x₀).measurable.comp hα

/-- **First-Switch Discounted-Cost Splitting Identity (Two-Branch Delayed Thermostat)**. -/
theorem twoThermRunningCost_discountedCost_split {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    (α : ℝ → A) (hα : Measurable α) (b₀ : Bool) (x₀ : ℝ) :
    discountedCost lam (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα b₀ x₀) =
      match (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ 1).1 with
      | ⊤ =>
          discountedCost lam (fun t ↦
            if b₀ then ℓ₁ (branchTraj f₁ hf₁ α hα x₀ t) (α t)
            else ℓ₂ (branchTraj f₂ hf₂ α hα x₀ t) (α t))
      | (T : ℝ) =>
          (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) *
            (if b₀ then ℓ₁ (branchTraj f₁ hf₁ α hα x₀ t) (α t)
             else ℓ₂ (branchTraj f₂ hf₂ α hα x₀ t) (α t))) +
          Real.exp (-lam * T) * discountedCost lam
            (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂
              (shiftControl T α) (measurable_shiftControl T hα) (!b₀) (if b₀ then -ε else ε)) := by
  let c := twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα b₀ x₀
  rcases hℓ₁.exists_bound with ⟨M₁, _, hM₁⟩
  rcases hℓ₂.exists_bound with ⟨M₂, _, hM₂⟩
  have hc_bdd : ∀ t > 0, |c t| ≤ max M₁ M₂ := fun t _ ↦ by
    dsimp only [c]; rw [twoThermRunningCost_def]
    split_ifs with hb
    · rw [abs_of_nonneg (hℓ₁.nonneg _ _)]; exact (hM₁ _ _).trans (le_max_left _ _)
    · rw [abs_of_nonneg (hℓ₂.nonneg _ _)]; exact (hM₂ _ _).trans (le_max_right _ _)
  have hint := integrableOn_exp_neg_mul_of_bdd hlam
    (measurable_twoThermRunningCost hε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ hℓ₁ hℓ₂ α hα b₀ x₀).aestronglyMeasurable
    hc_bdd
  cases h1 : (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ 1).1 with
  | top =>
    rw [discountedCost_def, discountedCost_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    congr 1; change c t = _
    rw [show c t = twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα b₀ x₀ t from rfl,
      twoThermRunningCost_def, twoThermTraj_of_lt_firstSwitch f₁ f₂ hf₁ hf₂ α hα b₀ x₀ ht.le
      (by rw [h1]; exact WithTop.coe_lt_top t)]
    cases b₀ <;> simp
  | coe T =>
    have hT0 : 0 ≤ T := WithTop.coe_le_coe.mp
      (by rw [← h1]; exact zero_le_twoThermEpoch_fst ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ 1)
    rw [discountedCost_split hT0 hint]
    congr 1
    · have hne : ∀ᵐ t : ℝ ∂volume, t ≠ T := by simp [ae_iff]
      refine intervalIntegral.integral_congr_ae (hne.mono fun t htT ht ↦ ?_)
      rw [uIoc_of_le hT0] at ht
      have hlt : (t : WithTop ℝ) < (twoThermEpoch ε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ 1).1 := by
        rw [h1]; exact WithTop.coe_lt_coe.mpr (lt_of_le_of_ne ht.2 htT)
      congr 1; change c t = _
      rw [show c t = twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα b₀ x₀ t from rfl,
        twoThermRunningCost_def,
        twoThermTraj_of_lt_firstSwitch f₁ f₂ hf₁ hf₂ α hα b₀ x₀ ht.1.le hlt]
      cases b₀ <;> simp
    · congr 1; rw [discountedCost_def, discountedCost_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      congr 1; change c (T + s) = _
      rw [show c (T + s) = twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα b₀ x₀ (T + s) from rfl,
        twoThermRunningCost_def, twoThermRunningCost_def,
        twoThermTraj_tail_of_firstSwitch hε f₁ f₂ hf₁ hf₂ α hα b₀ x₀ h1 hs, shiftControl_apply]

/-- Value function `V_ε(x₀, b₀)` of the two-branch delayed thermostatic optimal control problem. -/
def twoThermostatVal (lam ε : ℝ) (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (b₀ : Bool) (x₀ : ℝ) : ℝ :=
  sInf {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
    J = discountedCost lam (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα b₀ x₀)}

theorem twoThermostatVal_def (lam ε : ℝ) (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (b₀ : Bool) (x₀ : ℝ) :
    twoThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ b₀ x₀ =
      sInf {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
        J = discountedCost lam (twoThermRunningCost ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ α hα b₀ x₀)} := by
  rw [twoThermostatVal]

/-- Constancy-extended two-junction thermostatic approximation `\tilde{V}_ε(x)` on `ℝ`: evaluates
mode `true` (`+1`) for `0 ≤ x` and mode `false` (`-1`) for `x < 0`. -/
def tildeThermostatVal (lam ε : ℝ) (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂) (x : ℝ) : ℝ :=
  if 0 ≤ x then
    twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂) (extendRight0 ℓ₁) (extendLeft0 ℓ₂)
      hf₁.extendRight0 hf₂.extendLeft0 true x
  else
    twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂) (extendRight0 ℓ₁) (extendLeft0 ℓ₂)
      hf₁.extendRight0 hf₂.extendLeft0 false x

theorem tildeThermostatVal_def (lam ε : ℝ) (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂) (x : ℝ) :
    tildeThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ x =
      if 0 ≤ x then
        twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂) (extendRight0 ℓ₁) (extendLeft0 ℓ₂)
          hf₁.extendRight0 hf₂.extendLeft0 true x
      else
        twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂) (extendRight0 ℓ₁) (extendLeft0 ℓ₂)
          hf₁.extendRight0 hf₂.extendLeft0 false x := by rw [tildeThermostatVal]

@[simp, grind =]
theorem tildeThermostatVal_of_nonneg (lam ε : ℝ) (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂) {x : ℝ} (hx : 0 ≤ x) :
    tildeThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ x =
      twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂) (extendRight0 ℓ₁) (extendLeft0 ℓ₂)
        hf₁.extendRight0 hf₂.extendLeft0 true x := by
  rw [tildeThermostatVal_def, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]

@[simp, grind =]
theorem tildeThermostatVal_of_neg (lam ε : ℝ) (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ)
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂) {x : ℝ} (hx : x < 0) :
    tildeThermostatVal lam ε f₁ f₂ ℓ₁ ℓ₂ hf₁ hf₂ x =
      twoThermostatVal lam ε (extendRight0 f₁) (extendLeft0 f₂) (extendRight0 ℓ₁) (extendLeft0 ℓ₂)
        hf₁.extendRight0 hf₂.extendLeft0 false x := by
  rw [tildeThermostatVal_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hx h).elim]

/-! ### Section 2: Three-Branch Cyclic Delayed Thermostat (`Fin 3`) -/

/-- Single switching step for the three-branch cyclic delayed thermostat: mode `i : Fin 3` evolves
on `[-ε i, ∞)` and jumps from `-ε i` to `(+ε (i + 1), i + 1)`. -/
def threeThermStep (ε : Fin 3 → ℝ) (f : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (α : ℝ → A) (hα : Measurable α)
    (s : WithTop ℝ × ℝ × Fin 3) : WithTop ℝ × ℝ × Fin 3 :=
  match s.1 with
  | ⊤ => s
  | (T : ℝ) =>
      let τ := firstExitIci (-ε s.2.2)
        (branchTraj (f s.2.2) (hf s.2.2) (shiftControl T α) (measurable_shiftControl T hα) s.2.1)
      ((T : WithTop ℝ) + τ, ε (s.2.2 + 1), s.2.2 + 1)

private lemma threeThermStep_top (ε : Fin 3 → ℝ) (f : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (α : ℝ → A) (hα : Measurable α) (x : ℝ) (i : Fin 3) :
    threeThermStep ε f hf α hα (⊤, x, i) = (⊤, x, i) := rfl

private lemma threeThermStep_coe (ε : Fin 3 → ℝ) (f : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (α : ℝ → A) (hα : Measurable α)
    (T x : ℝ) (i : Fin 3) :
    threeThermStep ε f hf α hα ((T : WithTop ℝ), x, i) =
      ((T : WithTop ℝ) + firstExitIci (-ε i)
        (branchTraj (f i) (hf i) (shiftControl T α) (measurable_shiftControl T hα) x),
        ε (i + 1), i + 1) := rfl

/-- Switching epoch schedule `(t_n, x_n, i_n)` (`n : ℕ`) of the three-branch cyclic delayed
thermostat. -/
def threeThermEpoch (ε : Fin 3 → ℝ) (f : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (α : ℝ → A) (hα : Measurable α)
    (i₀ : Fin 3) (x₀ : ℝ) : ℕ → WithTop ℝ × ℝ × Fin 3
  | 0 => (((0 : ℝ) : WithTop ℝ), x₀, i₀)
  | n + 1 => threeThermStep ε f hf α hα (threeThermEpoch ε f hf α hα i₀ x₀ n)

theorem threeThermEpoch_def (ε : Fin 3 → ℝ) (f : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (α : ℝ → A) (hα : Measurable α)
    (i₀ : Fin 3) (x₀ : ℝ) (n : ℕ) :
    threeThermEpoch ε f hf α hα i₀ x₀ n =
      match n with
      | 0 => (((0 : ℝ) : WithTop ℝ), x₀, i₀)
      | m + 1 => threeThermStep ε f hf α hα (threeThermEpoch ε f hf α hα i₀ x₀ m) := by
  cases n <;> rfl

@[simp, grind =]
theorem threeThermEpoch_zero (ε : Fin 3 → ℝ) (f : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (α : ℝ → A) (hα : Measurable α)
    (i₀ : Fin 3) (x₀ : ℝ) :
    threeThermEpoch ε f hf α hα i₀ x₀ 0 = (((0 : ℝ) : WithTop ℝ), x₀, i₀) := by
  rw [threeThermEpoch_def]

theorem threeThermEpoch_one (ε : Fin 3 → ℝ) (f : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (α : ℝ → A) (hα : Measurable α)
    (i₀ : Fin 3) (x₀ : ℝ) :
    threeThermEpoch ε f hf α hα i₀ x₀ 1 =
      (firstExitIci (-ε i₀) (branchTraj (f i₀) (hf i₀) α hα x₀), ε (i₀ + 1), i₀ + 1) := by
  change threeThermStep ε f hf α hα (((0 : ℝ) : WithTop ℝ), x₀, i₀) = _
  rw [threeThermStep_coe, WithTop.coe_zero, zero_add,
    branchTraj_shiftControl_zero (hf i₀) hα x₀]

theorem threeThermEpoch_fst_mono (ε : Fin 3 → ℝ) (f : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (α : ℝ → A) (hα : Measurable α)
    (i₀ : Fin 3) (x₀ : ℝ) :
    Monotone fun n ↦ (threeThermEpoch ε f hf α hα i₀ x₀ n).1 :=
  monotone_nat_of_le_succ fun n ↦ by
    change (threeThermEpoch ε f hf α hα i₀ x₀ n).1 ≤
      (threeThermStep ε f hf α hα (threeThermEpoch ε f hf α hα i₀ x₀ n)).1
    rcases threeThermEpoch ε f hf α hα i₀ x₀ n with ⟨t, x, i⟩
    cases t with
    | top => rw [threeThermStep_top]
    | coe T =>
      rw [threeThermStep_coe]
      exact le_add_of_le_of_nonneg le_rfl (zero_le_firstExitIci _ _)

theorem zero_le_threeThermEpoch_fst (ε : Fin 3 → ℝ) (f : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (α : ℝ → A) (hα : Measurable α)
    (i₀ : Fin 3) (x₀ : ℝ) (n : ℕ) :
    ((0 : ℝ) : WithTop ℝ) ≤ (threeThermEpoch ε f hf α hα i₀ x₀ n).1 :=
  threeThermEpoch_fst_mono ε f hf α hα i₀ x₀ (Nat.zero_le n)

private lemma threeThermStep_state {ε : Fin 3 → ℝ} {f : Fin 3 → ℝ → A → ℝ}
    {hf : ∀ i, IsBranchDynamics (f i)} {α : ℝ → A} {hα : Measurable α}
    {s : WithTop ℝ × ℝ × Fin 3} {T : ℝ}
    (hT : (threeThermStep ε f hf α hα s).1 = (T : WithTop ℝ)) :
    (threeThermStep ε f hf α hα s).2.1 = ε (threeThermStep ε f hf α hα s).2.2 := by
  rcases s with ⟨t, x, i⟩
  cases t with
  | top => rw [threeThermStep_top] at hT; exact absurd hT WithTop.top_ne_coe
  | coe T₀ => rw [threeThermStep_coe]

private def threeMinEps (ε : Fin 3 → ℝ) : ℝ := min (ε 0) (min (ε 1) (ε 2))

private lemma threeMinEps_pos {ε : Fin 3 → ℝ} (hε : ∀ i, 0 < ε i) : 0 < threeMinEps ε :=
  lt_min (hε 0) (lt_min (hε 1) (hε 2))

private lemma threeMinEps_le (ε : Fin 3 → ℝ) (i : Fin 3) : threeMinEps ε ≤ ε i := by
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

private def threeMaxBound (f : Fin 3 → ℝ → A → ℝ) (hf : ∀ i, IsBranchDynamics (f i)) : ℝ :=
  max (hf 0).bound (max (hf 1).bound (hf 2).bound)

omit [MeasurableSpace A] [OpensMeasurableSpace A] in
private lemma threeMaxBound_pos (f : Fin 3 → ℝ → A → ℝ) (hf : ∀ i, IsBranchDynamics (f i)) :
    0 < threeMaxBound f hf :=
  lt_of_lt_of_le (hf 0).bound_pos (le_max_left _ _)

omit [MeasurableSpace A] [OpensMeasurableSpace A] in
private lemma le_threeMaxBound (f : Fin 3 → ℝ → A → ℝ) (hf : ∀ i, IsBranchDynamics (f i))
    (i : Fin 3) : (hf i).bound ≤ threeMaxBound f hf := by
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- Non-Zeno lower bound for the three-branch cyclic delayed thermostat (`∀ i, 0 < ε i`). -/
theorem threeThermEpoch_nonZeno {ε : Fin 3 → ℝ} (_hε : ∀ i, 0 < ε i)
    (f : Fin 3 → ℝ → A → ℝ) (hf : ∀ i, IsBranchDynamics (f i))
    (α : ℝ → A) (hα : Measurable α) (i₀ : Fin 3) (x₀ : ℝ) (n : ℕ) :
    (((n : ℝ) * (2 * min (ε 0) (min (ε 1) (ε 2)) /
      max (hf 0).bound (max (hf 1).bound (hf 2).bound)) : ℝ) : WithTop ℝ) ≤
      (threeThermEpoch ε f hf α hα i₀ x₀ (n + 1)).1 := by
  set ε_min := threeMinEps ε
  set M := threeMaxBound f hf
  have hM : 0 < M := threeMaxBound_pos f hf
  set Δ := 2 * ε_min / M
  change (((n : ℝ) * Δ : ℝ) : WithTop ℝ) ≤ (threeThermEpoch ε f hf α hα i₀ x₀ (n + 1)).1
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, zero_mul] using zero_le_threeThermEpoch_fst ε f hf α hα i₀ x₀ 1
  | succ k ih =>
    set ep := threeThermEpoch ε f hf α hα i₀ x₀ (k + 1)
    change _ ≤ (threeThermStep ε f hf α hα ep).1
    rcases h_ep : ep with ⟨t1, x, i⟩
    cases hfst : t1 with
    | top => rw [threeThermStep_top]; exact le_top
    | coe T =>
      have hfst' : (threeThermEpoch ε f hf α hα i₀ x₀ (k + 1)).1 = (T : WithTop ℝ) := by
        have h1 := congrArg Prod.fst h_ep; simpa [ep, hfst] using h1
      have hst := threeThermStep_state hfst'
      have hTk : (k : ℝ) * Δ ≤ T := WithTop.coe_le_coe.mp (hfst' ▸ ih)
      have hxe : x = ε i := by
        have h2 := congrArg (fun p ↦ p.2.1) h_ep
        have h3 := congrArg (fun p ↦ p.2.2) h_ep
        dsimp only at h2 h3
        rw [← h2, ← h3]; exact hst
      rw [hxe, threeThermStep_coe]
      have hstep : (Δ : WithTop ℝ) ≤ firstExitIci (-ε i)
          (branchTraj (f i) (hf i) (shiftControl T α) (measurable_shiftControl T hα) (ε i)) := by
        have hd := div_le_firstExitIci_of_lipschitz (a := -ε i) (M := M)
          (y := branchTraj (f i) (hf i) (shiftControl T α) (measurable_shiftControl T hα) (ε i))
          hM fun t ht ↦ by
            have hsub := abs_branchTraj_sub_le (hf i) (measurable_shiftControl T hα) (ε i)
              (fun z a ↦ ((hf i).abs_le_bound z a).trans (le_threeMaxBound f hf i)) ht le_rfl
            rw [branchTraj_zero] at hsub ⊢
            simpa only [sub_zero, abs_of_nonneg ht] using hsub
        rw [branchTraj_zero, show ε i - -ε i = 2 * ε i by ring] at hd
        refine le_trans ?_ hd
        rw [WithTop.coe_le_coe]
        exact div_le_div_of_nonneg_right (by linarith [threeMinEps_le ε i]) hM.le
      calc ((((k + 1 : ℕ) : ℝ) * Δ : ℝ) : WithTop ℝ)
          ≤ ((T + Δ : ℝ) : WithTop ℝ) := by rw [WithTop.coe_le_coe]; push_cast; linarith
        _ = (T : WithTop ℝ) + (Δ : WithTop ℝ) := WithTop.coe_add T Δ
        _ ≤ (T : WithTop ℝ) + firstExitIci (-ε i)
            (branchTraj (f i) (hf i) (shiftControl T α) (measurable_shiftControl T hα) (ε i)) :=
          add_le_add_right hstep (T : WithTop ℝ)

/-- Active switching epoch index `sup {n : ℕ | t_n ≤ t}` for `threeThermEpoch`. -/
def threeThermActiveIdx (ε : Fin 3 → ℝ) (f : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (α : ℝ → A) (hα : Measurable α)
    (i₀ : Fin 3) (x₀ : ℝ) (t : ℝ) : ℕ :=
  sSup {n : ℕ | (threeThermEpoch ε f hf α hα i₀ x₀ n).1 ≤ (t : WithTop ℝ)}

private lemma threeThermActiveIdx_bddAbove {ε : Fin 3 → ℝ} (hε : ∀ i, 0 < ε i)
    (f : Fin 3 → ℝ → A → ℝ) (hf : ∀ i, IsBranchDynamics (f i))
    (α : ℝ → A) (hα : Measurable α) (i₀ : Fin 3) (x₀ : ℝ) (t : ℝ) :
    BddAbove {n : ℕ | (threeThermEpoch ε f hf α hα i₀ x₀ n).1 ≤ (t : WithTop ℝ)} := by
  set Δ := 2 * threeMinEps ε / threeMaxBound f hf
  have hΔ : 0 < Δ := div_pos (mul_pos (by norm_num) (threeMinEps_pos hε)) (threeMaxBound_pos f hf)
  refine ⟨⌊max t 0 / Δ⌋₊ + 1, fun n hn ↦ ?_⟩
  rcases n with _ | k
  · exact Nat.zero_le _
  · have hnz := (threeThermEpoch_nonZeno hε f hf α hα i₀ x₀ k).trans hn
    have hk : (k : ℝ) * Δ ≤ max t 0 := (WithTop.coe_le_coe.mp hnz).trans (le_max_left t 0)
    exact Nat.succ_le_succ (Nat.le_floor ((le_div_iff₀ hΔ).mpr hk))

/-- Non-Zeno completeness of `threeThermEpoch`: for `∀ i, 0 < ε i` and `0 ≤ t`,
`n = threeThermActiveIdx ... t` satisfies `t_n ≤ (t : WithTop ℝ) < t_{n + 1}`. -/
theorem threeThermActiveIdx_spec {ε : Fin 3 → ℝ} (hε : ∀ i, 0 < ε i)
    (f : Fin 3 → ℝ → A → ℝ) (hf : ∀ i, IsBranchDynamics (f i))
    (α : ℝ → A) (hα : Measurable α) (i₀ : Fin 3) (x₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let n := threeThermActiveIdx ε f hf α hα i₀ x₀ t
    (threeThermEpoch ε f hf α hα i₀ x₀ n).1 ≤ (t : WithTop ℝ) ∧
      (t : WithTop ℝ) < (threeThermEpoch ε f hf α hα i₀ x₀ (n + 1)).1 := by
  let S := {n : ℕ | (threeThermEpoch ε f hf α hα i₀ x₀ n).1 ≤ (t : WithTop ℝ)}
  have h0 : 0 ∈ S := by simp [S, ht]
  have hbdd := threeThermActiveIdx_bddAbove hε f hf α hα i₀ x₀ t
  refine ⟨Nat.sSup_mem ⟨0, h0⟩ hbdd, ?_⟩
  by_contra! hle
  exact Nat.not_succ_le_self (sSup S) (le_csSup hbdd hle)

theorem threeThermActiveIdx_unique (ε : Fin 3 → ℝ) (f : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (α : ℝ → A) (hα : Measurable α)
    (i₀ : Fin 3) (x₀ : ℝ) {t : ℝ} {n : ℕ}
    (hle : (threeThermEpoch ε f hf α hα i₀ x₀ n).1 ≤ (t : WithTop ℝ))
    (hlt : (t : WithTop ℝ) < (threeThermEpoch ε f hf α hα i₀ x₀ (n + 1)).1) :
    threeThermActiveIdx ε f hf α hα i₀ x₀ t = n := by
  have hmono := threeThermEpoch_fst_mono ε f hf α hα i₀ x₀
  have hbdd : BddAbove {m : ℕ | (threeThermEpoch ε f hf α hα i₀ x₀ m).1 ≤ (t : WithTop ℝ)} :=
    ⟨n, fun m hm ↦ by
      by_contra! hgt
      exact not_le_of_gt hlt ((hmono (Nat.succ_le_of_lt hgt)).trans hm)⟩
  exact le_antisymm
    (csSup_le ⟨n, hle⟩ fun m hm ↦ by
      by_contra! hgt
      exact not_le_of_gt hlt ((hmono (Nat.succ_le_of_lt hgt)).trans hm))
    (le_csSup hbdd hle)

/-- Evaluate a single three-branch epoch `(T_n, x_n, i_n)` at time `t`. -/
def evalThreeThermEpoch (f : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (α : ℝ → A) (hα : Measurable α)
    (ep : WithTop ℝ × ℝ × Fin 3) (t : ℝ) : ℝ × Fin 3 :=
  match ep.1 with
  | ⊤ => ep.2
  | (T : ℝ) =>
      (branchTraj (f ep.2.2) (hf ep.2.2) (shiftControl T α) (measurable_shiftControl T hα)
        ep.2.1 (t - T), ep.2.2)

/-- Hybrid state-mode trajectory `(x(t), i(t)) : ℝ × Fin 3` of the three-branch cyclic delayed
thermostat. -/
def threeThermTraj (ε : Fin 3 → ℝ) (f : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (α : ℝ → A) (hα : Measurable α)
    (i₀ : Fin 3) (x₀ : ℝ) (t : ℝ) : ℝ × Fin 3 :=
  if t ≤ 0 then (x₀, i₀)
  else evalThreeThermEpoch f hf α hα
    (threeThermEpoch ε f hf α hα i₀ x₀ (threeThermActiveIdx ε f hf α hα i₀ x₀ t)) t

theorem threeThermTraj_def (ε : Fin 3 → ℝ) (f : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (α : ℝ → A) (hα : Measurable α)
    (i₀ : Fin 3) (x₀ t : ℝ) :
    threeThermTraj ε f hf α hα i₀ x₀ t =
      if t ≤ 0 then (x₀, i₀)
      else evalThreeThermEpoch f hf α hα
        (threeThermEpoch ε f hf α hα i₀ x₀ (threeThermActiveIdx ε f hf α hα i₀ x₀ t)) t := by
  rw [threeThermTraj]

@[simp, grind =]
theorem threeThermTraj_zero (ε : Fin 3 → ℝ) (f : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (α : ℝ → A) (hα : Measurable α)
    (i₀ : Fin 3) (x₀ : ℝ) :
    threeThermTraj ε f hf α hα i₀ x₀ 0 = (x₀, i₀) := by
  rw [threeThermTraj_def, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]

theorem threeThermTraj_of_lt_firstSwitch (ε : Fin 3 → ℝ) (f : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (α : ℝ → A) (hα : Measurable α)
    (i₀ : Fin 3) (x₀ : ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (hlt : (t : WithTop ℝ) < (threeThermEpoch ε f hf α hα i₀ x₀ 1).1) :
    threeThermTraj ε f hf α hα i₀ x₀ t = (branchTraj (f i₀) (hf i₀) α hα x₀ t, i₀) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  · have hidx := threeThermActiveIdx_unique ε f hf α hα i₀ x₀ (by simp [ht0]) hlt
    rw [threeThermTraj_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ht_pos h).elim, hidx]
    simp [evalThreeThermEpoch, sub_zero]

private lemma threeThermEpoch_shift_succ (ε : Fin 3 → ℝ) (f : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (α : ℝ → A) (hα : Measurable α)
    (i₀ : Fin 3) (x₀ : ℝ) {T : ℝ}
    (hT : (threeThermEpoch ε f hf α hα i₀ x₀ 1).1 = (T : WithTop ℝ)) (k : ℕ) :
    let ep' := threeThermEpoch ε f hf (shiftControl T α) (measurable_shiftControl T hα)
      (i₀ + 1) (ε (i₀ + 1)) k
    threeThermEpoch ε f hf α hα i₀ x₀ (k + 1) = ((T : WithTop ℝ) + ep'.1, ep'.2) := by
  induction k with
  | zero =>
    rw [threeThermEpoch_one] at hT ⊢; dsimp only at hT ⊢
    rw [hT, threeThermEpoch_zero]; simp
  | succ m ih =>
    dsimp only at ih ⊢
    change threeThermStep ε f hf α hα (threeThermEpoch ε f hf α hα i₀ x₀ (m + 1)) =
      let r := threeThermStep ε f hf (shiftControl T α) (measurable_shiftControl T hα)
        (threeThermEpoch ε f hf (shiftControl T α) (measurable_shiftControl T hα)
          (i₀ + 1) (ε (i₀ + 1)) m)
      ((T : WithTop ℝ) + r.1, r.2)
    rw [ih]
    set ep' := threeThermEpoch ε f hf (shiftControl T α) (measurable_shiftControl T hα)
      (i₀ + 1) (ε (i₀ + 1)) m
    rcases ep' with ⟨t', x, i⟩
    cases t' with
    | top => simp [threeThermStep_top]
    | coe S =>
      change threeThermStep ε f hf α hα ((T : WithTop ℝ) + (S : WithTop ℝ), x, i) = _
      rw [← WithTop.coe_add, threeThermStep_coe, threeThermStep_coe,
        WithTop.coe_add, add_assoc, branchTraj_shiftControl_add (f i) (hf i) hα]

/-- **First-Switch Tail Renewal Identity (Three-Branch Cyclic Delayed Thermostat)**. -/
theorem threeThermTraj_tail_of_firstSwitch {ε : Fin 3 → ℝ} (hε : ∀ i, 0 < ε i)
    (f : Fin 3 → ℝ → A → ℝ) (hf : ∀ i, IsBranchDynamics (f i))
    (α : ℝ → A) (hα : Measurable α) (i₀ : Fin 3) (x₀ : ℝ) {T s : ℝ}
    (hT : (threeThermEpoch ε f hf α hα i₀ x₀ 1).1 = (T : WithTop ℝ)) (hs : 0 < s) :
    threeThermTraj ε f hf α hα i₀ x₀ (T + s) =
      threeThermTraj ε f hf (shiftControl T α) (measurable_shiftControl T hα)
        (i₀ + 1) (ε (i₀ + 1)) s := by
  have hT0 : 0 ≤ T := WithTop.coe_le_coe.mp
    (by rw [← hT]; exact zero_le_threeThermEpoch_fst ε f hf α hα i₀ x₀ 1)
  have hTs_pos : 0 < T + s := by linarith
  set m := threeThermActiveIdx ε f hf (shiftControl T α) (measurable_shiftControl T hα)
    (i₀ + 1) (ε (i₀ + 1)) s
  have hm_spec := threeThermActiveIdx_spec hε f hf (shiftControl T α)
    (measurable_shiftControl T hα) (i₀ + 1) (ε (i₀ + 1)) hs.le
  have hsh_m := threeThermEpoch_shift_succ ε f hf α hα i₀ x₀ hT m
  have hsh_m1 := threeThermEpoch_shift_succ ε f hf α hα i₀ x₀ hT (m + 1)
  have hle_m1 : (threeThermEpoch ε f hf α hα i₀ x₀ (m + 1)).1 ≤
      ((T + s : ℝ) : WithTop ℝ) := by
    rw [hsh_m, WithTop.coe_add]; exact add_le_add_right hm_spec.1 (T : WithTop ℝ)
  have hlt_m2 : ((T + s : ℝ) : WithTop ℝ) < (threeThermEpoch ε f hf α hα i₀ x₀ (m + 2)).1 := by
    rw [hsh_m1, WithTop.coe_add]
    cases hu : (threeThermEpoch ε f hf (shiftControl T α) (measurable_shiftControl T hα)
        (i₀ + 1) (ε (i₀ + 1)) (m + 1)).1 with
    | top => exact WithTop.coe_lt_top _
    | coe U =>
      have hm2 : (s : WithTop ℝ) < (U : WithTop ℝ) := by
        have h2 := hm_spec.2
        change (s : WithTop ℝ) < (threeThermEpoch ε f hf (shiftControl T α)
          (measurable_shiftControl T hα) (i₀ + 1) (ε (i₀ + 1)) (m + 1)).1 at h2
        rwa [hu] at h2
      change ((T + s : ℝ) : WithTop ℝ) < ((T : WithTop ℝ) + (U : WithTop ℝ))
      rw [← WithTop.coe_add, WithTop.coe_lt_coe]
      exact add_lt_add_right (WithTop.coe_lt_coe.mp hm2) T
  have hidx_Ts : threeThermActiveIdx ε f hf α hα i₀ x₀ (T + s) = m + 1 :=
    threeThermActiveIdx_unique ε f hf α hα i₀ x₀ hle_m1 hlt_m2
  rw [threeThermTraj_def, threeThermTraj_def,
    ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hTs_pos h).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hs h).elim, hidx_Ts, hsh_m]
  set ep_m := threeThermEpoch ε f hf (shiftControl T α) (measurable_shiftControl T hα)
    (i₀ + 1) (ε (i₀ + 1)) m
  rcases h_epm : ep_m with ⟨t', x, i⟩
  cases ht' : t' with
  | top =>
    have hm1 : ep_m.1 = ⊤ := by rw [h_epm, ht']
    have hle := hm_spec.1
    change ep_m.1 ≤ (s : WithTop ℝ) at hle
    rw [hm1] at hle
    exact absurd hle (not_le_of_gt (WithTop.coe_lt_top s))
  | coe S =>
    dsimp only [evalThreeThermEpoch]
    rw [← WithTop.coe_add]
    change (branchTraj (f i) (hf i) (shiftControl (T + S) α)
        (measurable_shiftControl (T + S) hα) x (T + s - (T + S)), i) =
      (branchTraj (f i) (hf i) (shiftControl S (shiftControl T α))
        (measurable_shiftControl S (measurable_shiftControl T hα)) x (s - S), i)
    congr 1; rw [show T + s - (T + S) = s - S by ring]; congr 1; ext r; simp [add_assoc]

/-- Running cost along a three-branch cyclic thermostatic trajectory. -/
def threeThermRunningCost (ε : Fin 3 → ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (α : ℝ → A) (hα : Measurable α)
    (i₀ : Fin 3) (x₀ : ℝ) (t : ℝ) : ℝ :=
  let z := threeThermTraj ε f hf α hα i₀ x₀ t
  ℓ z.2 z.1 (α t)

theorem threeThermRunningCost_def (ε : Fin 3 → ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (α : ℝ → A) (hα : Measurable α)
    (i₀ : Fin 3) (x₀ t : ℝ) :
    threeThermRunningCost ε f ℓ hf α hα i₀ x₀ t =
      ℓ (threeThermTraj ε f hf α hα i₀ x₀ t).2 (threeThermTraj ε f hf α hα i₀ x₀ t).1 (α t) := by
  rw [threeThermRunningCost]

private lemma measurable_evalThreeThermEpoch (f : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (α : ℝ → A) (hα : Measurable α)
    (ep : WithTop ℝ × ℝ × Fin 3) :
    Measurable (evalThreeThermEpoch f hf α hα ep) := by
  rcases ep with ⟨t', x, i⟩
  cases t' with
  | top => exact measurable_const
  | coe T =>
    change Measurable fun t ↦
      (branchTraj (f i) (hf i) (shiftControl T α) (measurable_shiftControl T hα) x (t - T), i)
    exact (((continuous_branchTraj (hf i) (measurable_shiftControl T hα) x).comp
      (continuous_id.sub continuous_const)).measurable).prodMk measurable_const

/-- Measurability of `threeThermRunningCost` (`∀ i, 0 < ε i`). -/
theorem measurable_threeThermRunningCost {ε : Fin 3 → ℝ} (hε : ∀ i, 0 < ε i)
    (f ℓ : Fin 3 → ℝ → A → ℝ) (hf : ∀ i, IsBranchDynamics (f i))
    (hℓ : ∀ i, IsBranchCost (ℓ i)) (α : ℝ → A) (hα : Measurable α)
    (i₀ : Fin 3) (x₀ : ℝ) :
    Measurable (threeThermRunningCost ε f ℓ hf α hα i₀ x₀) := by
  let g : ℕ → ℝ → ℝ := fun n t ↦
    let z := evalThreeThermEpoch f hf α hα (threeThermEpoch ε f hf α hα i₀ x₀ n) t
    ℓ z.2 z.1 (α t)
  have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n ↦ by
    dsimp only [g]
    rcases hep : threeThermEpoch ε f hf α hα i₀ x₀ n with ⟨t', x, i⟩
    cases t' with
    | top =>
      change Measurable fun t ↦ ℓ i x (α t)
      exact ((hℓ i).continuous_right x).measurable.comp hα
    | coe T =>
      change Measurable fun t ↦
        ℓ i (branchTraj (f i) (hf i) (shiftControl T α) (measurable_shiftControl T hα) x (t - T))
          (α t)
      exact (hℓ i).continuous_uncurry.measurable.comp
        ((((continuous_branchTraj (hf i) (measurable_shiftControl T hα) x).comp
          (continuous_id.sub continuous_const)).measurable).prodMk hα)
  let E : ℕ → Set ℝ := fun n ↦ {t : ℝ | 0 < t ∧
    (threeThermEpoch ε f hf α hα i₀ x₀ n).1 ≤ (t : WithTop ℝ) ∧
    (t : WithTop ℝ) < (threeThermEpoch ε f hf α hα i₀ x₀ (n + 1)).1}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦ measurableSet_Ioi.inter
    ((measurableSet_withTop_le _).inter (measurableSet_lt_withTop _))
  let S : ℕ → ℝ → ℝ := fun N t ↦ ∑ n ∈ Finset.range (N + 1), (E n).indicator (g n) t
  have hS_meas : ∀ N, Measurable (S N) := fun N ↦
    Finset.measurable_sum _ fun n _ ↦ (hg_meas n).indicator (hE_meas n)
  have htend : ∀ t : ℝ, Tendsto (fun N ↦ S N t) atTop
      (𝓝 (if t ≤ 0 then 0 else threeThermRunningCost ε f ℓ hf α hα i₀ x₀ t)) := by
    intro t
    by_cases ht : t ≤ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
      refine tendsto_const_nhds.congr fun N ↦ ?_
      symm; refine Finset.sum_eq_zero fun n _ ↦ ?_
      exact Set.indicator_of_notMem (f := g n) fun (hm : t ∈ E n) ↦ not_lt.mpr ht hm.1
    · push Not at ht
      rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ht h).elim]
      set n₀ := threeThermActiveIdx ε f hf α hα i₀ x₀ t
      have hspec := threeThermActiveIdx_spec hε f hf α hα i₀ x₀ ht.le
      refine tendsto_atTop_of_eventually_const (i₀ := n₀) fun N hN ↦ ?_
      dsimp only [S]
      rw [Finset.sum_eq_single n₀]
      · rw [Set.indicator_of_mem (s := E n₀) ⟨ht, hspec.1, hspec.2⟩]
        simp only [threeThermRunningCost_def, threeThermTraj,
          ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ht h).elim, g, n₀]
      · intro m _ hm
        exact Set.indicator_of_notMem (f := g m) fun (hmE : t ∈ E m) ↦
          hm (threeThermActiveIdx_unique ε f hf α hα i₀ x₀ hmE.2.1 hmE.2.2).symm
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  have hpos_meas : Measurable fun t ↦
      if t ≤ 0 then 0 else threeThermRunningCost ε f ℓ hf α hα i₀ x₀ t :=
    measurable_of_tendsto_metrizable hS_meas (tendsto_pi_nhds.mpr htend)
  have heq : threeThermRunningCost ε f ℓ hf α hα i₀ x₀ = fun t ↦
      if t ≤ 0 then ℓ i₀ x₀ (α t)
      else (if t ≤ 0 then 0 else threeThermRunningCost ε f ℓ hf α hα i₀ x₀ t) := by
    ext t
    by_cases ht : t ≤ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim, threeThermRunningCost_def, threeThermTraj_def,
        ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
    · rw [ite_eq_right_iff.mpr fun h ↦ (ht h).elim, ite_eq_right_iff.mpr fun h ↦ (ht h).elim]
  rw [heq]
  exact Measurable.ite measurableSet_Iic
    (((hℓ i₀).continuous_right x₀).measurable.comp hα) hpos_meas

/-- **First-Switch Discounted-Cost Splitting Identity (Three-Branch Cyclic Delayed Thermostat)**. -/
theorem threeThermRunningCost_discountedCost_split {lam : ℝ} {ε : Fin 3 → ℝ}
    (hlam : 0 < lam) (hε : ∀ i, 0 < ε i)
    (f ℓ : Fin 3 → ℝ → A → ℝ) (hf : ∀ i, IsBranchDynamics (f i))
    (hℓ : ∀ i, IsBranchCost (ℓ i)) (α : ℝ → A) (hα : Measurable α)
    (i₀ : Fin 3) (x₀ : ℝ) :
    discountedCost lam (threeThermRunningCost ε f ℓ hf α hα i₀ x₀) =
      match (threeThermEpoch ε f hf α hα i₀ x₀ 1).1 with
      | ⊤ => discountedCost lam (fun t ↦ ℓ i₀ (branchTraj (f i₀) (hf i₀) α hα x₀ t) (α t))
      | (T : ℝ) =>
          (∫ t in (0 : ℝ)..T,
            Real.exp (-lam * t) * ℓ i₀ (branchTraj (f i₀) (hf i₀) α hα x₀ t) (α t)) +
          Real.exp (-lam * T) * discountedCost lam
            (threeThermRunningCost ε f ℓ hf (shiftControl T α) (measurable_shiftControl T hα)
              (i₀ + 1) (ε (i₀ + 1))) := by
  let c := threeThermRunningCost ε f ℓ hf α hα i₀ x₀
  choose Mℓ _ hMℓ using fun i ↦ (hℓ i).exists_bound
  set M_top := max (Mℓ 0) (max (Mℓ 1) (Mℓ 2))
  have hc_bdd : ∀ t > 0, |c t| ≤ M_top := fun t _ ↦ by
    dsimp only [c]; rw [threeThermRunningCost_def]
    set z := threeThermTraj ε f hf α hα i₀ x₀ t
    rw [abs_of_nonneg ((hℓ z.2).nonneg _ _)]
    have hj := hMℓ z.2 z.1 (α t)
    have hMle : Mℓ z.2 ≤ M_top := by
      rcases z.2 with ⟨k, hk⟩
      match k, hk with
      | 0, _ => exact le_max_left _ _
      | 1, _ => exact (le_max_left _ _).trans (le_max_right _ _)
      | 2, _ => exact (le_max_right _ _).trans (le_max_right _ _)
    exact hj.trans hMle
  have hint := integrableOn_exp_neg_mul_of_bdd hlam
    (measurable_threeThermRunningCost hε f ℓ hf hℓ α hα i₀ x₀).aestronglyMeasurable hc_bdd
  cases h1 : (threeThermEpoch ε f hf α hα i₀ x₀ 1).1 with
  | top =>
    rw [discountedCost_def, discountedCost_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    congr 1; change c t = _
    rw [show c t = threeThermRunningCost ε f ℓ hf α hα i₀ x₀ t from rfl,
      threeThermRunningCost_def, threeThermTraj_of_lt_firstSwitch ε f hf α hα i₀ x₀ ht.le
      (by rw [h1]; exact WithTop.coe_lt_top t)]
  | coe T =>
    have hT0 : 0 ≤ T := WithTop.coe_le_coe.mp
      (by rw [← h1]; exact zero_le_threeThermEpoch_fst ε f hf α hα i₀ x₀ 1)
    rw [discountedCost_split hT0 hint]
    congr 1
    · have hne : ∀ᵐ t : ℝ ∂volume, t ≠ T := by simp [ae_iff]
      refine intervalIntegral.integral_congr_ae (hne.mono fun t htT ht ↦ ?_)
      rw [uIoc_of_le hT0] at ht
      have hlt : (t : WithTop ℝ) < (threeThermEpoch ε f hf α hα i₀ x₀ 1).1 := by
        rw [h1]; exact WithTop.coe_lt_coe.mpr (lt_of_le_of_ne ht.2 htT)
      congr 1; change c t = _
      rw [show c t = threeThermRunningCost ε f ℓ hf α hα i₀ x₀ t from rfl,
        threeThermRunningCost_def,
        threeThermTraj_of_lt_firstSwitch ε f hf α hα i₀ x₀ ht.1.le hlt]
    · congr 1; rw [discountedCost_def, discountedCost_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      congr 1; change c (T + s) = _
      rw [show c (T + s) = threeThermRunningCost ε f ℓ hf α hα i₀ x₀ (T + s) from rfl,
        threeThermRunningCost_def, threeThermRunningCost_def,
        threeThermTraj_tail_of_firstSwitch hε f hf α hα i₀ x₀ h1 hs, shiftControl_apply]

/-- Value function `V_{ε₁, ε₂, ε₃}(x₀, i₀)` of the three-branch cyclic delayed thermostatic
optimal control problem. -/
def threeThermostatVal (lam : ℝ) (ε : Fin 3 → ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (i₀ : Fin 3) (x₀ : ℝ) : ℝ :=
  sInf {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
    J = discountedCost lam (threeThermRunningCost ε f ℓ hf α hα i₀ x₀)}

theorem threeThermostatVal_def (lam : ℝ) (ε : Fin 3 → ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (i₀ : Fin 3) (x₀ : ℝ) :
    threeThermostatVal lam ε f ℓ hf i₀ x₀ =
      sInf {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α),
        J = discountedCost lam (threeThermRunningCost ε f ℓ hf α hα i₀ x₀)} := by
  rw [threeThermostatVal]

/-- Constancy-extended three-branch cyclic thermostatic value function applying `extendRight0` to
`f i` and `ℓ i` on every branch `i : Fin 3`. -/
def threeThermostatExtVal (lam : ℝ) (ε : Fin 3 → ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (i₀ : Fin 3) (x₀ : ℝ) : ℝ :=
  threeThermostatVal lam ε (fun i ↦ extendRight0 (f i)) (fun i ↦ extendRight0 (ℓ i))
    (fun i ↦ (hf i).extendRight0) i₀ x₀

theorem threeThermostatExtVal_def (lam : ℝ) (ε : Fin 3 → ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (i₀ : Fin 3) (x₀ : ℝ) :
    threeThermostatExtVal lam ε f ℓ hf i₀ x₀ =
      threeThermostatVal lam ε (fun i ↦ extendRight0 (f i)) (fun i ↦ extendRight0 (ℓ i))
        (fun i ↦ (hf i).extendRight0) i₀ x₀ := by
  rw [threeThermostatExtVal]

end DelayedThermostats

end Papers.arxiv_1710_07160

