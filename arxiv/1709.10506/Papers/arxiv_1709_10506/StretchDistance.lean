module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel R. Figueiredo, Giulio Iacobelli,
   Roberto I. Oliveira, Bruce Reed, Rodrigo Ribeiro, "Building your path to escape from home",
   arXiv:1709.10506, https://arxiv.org/abs/1709.10506. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1709_10506.AppendixStochDom
public import Papers.arxiv_1709_10506.Model
public import Papers.arxiv_1709_10506.StretchDistanceBase

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_1709_10506.ModelLocalization

/-!
# Polylogarithmic Stretch Distance from Any Initial Vertex

Formalizes (under standard Lean axioms) the bootstrap and main stretch-distance results of
Section 3 of Figueiredo, Iacobelli, Oliveira, Reed, and Ribeiro (`arXiv:1709.10506`): the
stopping times `σ_j` and indicators `I_j` of Section 3.3, the consecutive-ones implication
(Observation 3.1), the admissibility bootstrap `M ↦ M + 1 / 2` (Proposition 3.2), admissibility
and polylogarithmic stretch distance for all `M > 0` on finite and general locally finite trees
(Lemma 3.1, both pointwise and uniform in `p ∈ [p₀, 1]`), and the verbatim `log n`-denominator
form of Claim 3.1.

## Source correspondence

- `nontrivialdistance_giulio.tex` (`arXiv:1709.10506`, §3):
  - `\label{obs:consecutive}` (lines 304–305): `obs_consecutive_distNat_ge`.
  - `\label{prop:harderpart}` (line 33 & §3.3, lines 206–360): `isUniformAdmissible_add_one_half`,
    `isAdmissible_add_one_half`.
  - `\label{lem:stretchdistance}` (lines 8–11): `isUniformAdmissible_of_pos`,
    `isAdmissible_of_pos`, `exists_stretch_distance_finite`, `exists_stretch_distance_uniform`,
    `exists_stretch_distance`.
  - `\label{claim:growby1}` (lines 42–44): `claim_growby1`.
-/

public section

namespace Papers.arxiv_1709_10506

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Bootstrap step `M ↦ M + 1 / 2` (Observation 3.1 and Proposition 3.2) -/

section HarderPart

private lemma mSet_nat {α : Type*} {m : MeasurableSpace α} {f : α → ℕ} (hf : Measurable[m] f)
    (P : ℕ → Prop) : MeasurableSet[m] {x | P (f x)} :=
  hf (MeasurableSet.of_discrete (s := {n : ℕ | P n}))

private lemma mSet_nat₂ {α : Type*} {m : MeasurableSpace α} {f g : α → ℕ}
    (hf : Measurable[m] f) (hg : Measurable[m] g) (R : ℕ → ℕ → Prop) :
    MeasurableSet[m] {x | R (f x) (g x)} :=
  (hf.prodMk hg) (MeasurableSet.of_discrete (s := {p : ℕ × ℕ | R p.1 p.2}))

private lemma fAdapt {t r : ℕ} (htr : t ≤ r) :
    Measurable[bgrwFiltration r] (fun ω : ℕ → BGRWState ↦ ω t) :=
  (adapted_bgrwFiltration t).mono (bgrwFiltration.mono htr) le_rfl

private lemma one_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  exact Real.exp_one_lt_three.le.trans (by exact_mod_cast hn)

private lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

private lemma nat_div_cast_ge (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    (a : ℝ) / (b : ℝ) - 1 ≤ ((a / b : ℕ) : ℝ) := by
  have hlt : (a : ℝ) ≤ ((a / b : ℕ) + 1 : ℝ) * (b : ℝ) := by
    exact_mod_cast (show a ≤ (a / b + 1) * b by
      simpa [Nat.add_mul] using (Nat.lt_div_mul_add hb (a := a)).le)
  exact sub_le_iff_le_add.mpr ((div_le_iff₀ (by positivity)).mpr hlt)

private lemma log_le_rpow_div {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Real.log x ≤ x ^ a / a := by
  rw [le_div_iff₀ ha, mul_comm, ← Real.log_rpow hx]
  exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx a)).trans (by linarith)

private lemma eventually_exp_neg_rpow_le {γ : ℝ} (K : ℝ) {C : ℝ} (hγ : 0 < γ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ) ^ γ) ≤ 1 / (C * (n : ℝ) ^ K) := by
  let m : ℕ := ⌈K / γ⌉₊
  have hx_top := (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    hx_top.eventually_ge_atTop (C * ((Nat.factorial (m + 1) : ℕ) : ℝ))] with n hn1 hx_ge
  let x : ℝ := (n : ℝ) ^ γ
  have hx_pos : 0 < x := by positivity
  have hxm : (n : ℝ) ^ K ≤ x ^ m :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
      ((div_le_iff₀ hγ).mp (Nat.le_ceil _))).trans_eq
      (by rw [mul_comm, Real.rpow_mul (Nat.cast_nonneg n), Real.rpow_natCast])
  have hdiv : C ≤ x / ((Nat.factorial (m + 1) : ℕ) : ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mpr hx_ge
  have hexp_ge : C * (n : ℝ) ^ K ≤ Real.exp x := by
    calc C * (n : ℝ) ^ K ≤ C * x ^ m := mul_le_mul_of_nonneg_left hxm hC.le
      _ ≤ (x / ((Nat.factorial (m + 1) : ℕ) : ℝ)) * x ^ m :=
          mul_le_mul_of_nonneg_right hdiv (pow_nonneg hx_pos.le m)
      _ = x ^ (m + 1) / ((Nat.factorial (m + 1) : ℕ) : ℝ) := by rw [pow_succ]; ring
      _ ≤ Real.exp x := Real.pow_div_factorial_le_exp x hx_pos.le (m + 1)
  rw [Real.exp_neg, one_div]; exact inv_anti₀ (mul_pos hC (by positivity)) hexp_ge

private lemma nat_find_or_eq_iff (P : ℕ → Prop) (lStar : ℕ)
    {inst : DecidablePred (fun m ↦ P m ∨ m = lStar)} :
    P (@Nat.find _ inst ⟨lStar, Or.inr rfl⟩) ↔ ∃ m ≤ lStar, P m := by
  let h : ∃ m, P m ∨ m = lStar := ⟨lStar, Or.inr rfl⟩
  refine ⟨fun hp ↦ ⟨_, @Nat.find_min' _ inst h lStar (Or.inr rfl), hp⟩,
    fun ⟨m, hml, hpm⟩ ↦ ?_⟩
  have hle := @Nat.find_min' _ inst h m (Or.inl hpm)
  rcases @Nat.find_spec _ inst h with hp | heq
  · exact hp
  · rwa [show @Nat.find _ inst h = m by omega]

private lemma nat_find_or_eq_eq_iff (P : ℕ → Prop) {lStar d : ℕ}
    {inst : DecidablePred (fun m ↦ P m ∨ m = lStar)} (hd : d ≤ lStar) :
    @Nat.find _ inst ⟨lStar, Or.inr rfl⟩ = d ↔ (P d ∨ d = lStar) ∧ ∀ m < d, ¬P m := by
  let h : ∃ m, P m ∨ m = lStar := ⟨lStar, Or.inr rfl⟩
  refine ⟨fun heq ↦ ?_, fun ⟨hpd, hmin⟩ ↦ ?_⟩
  · subst heq
    exact ⟨@Nat.find_spec _ inst h,
      fun m hm hpm ↦ @Nat.find_min _ inst h m hm (Or.inl hpm)⟩
  · refine le_antisymm (@Nat.find_min' _ inst h d hpd) ?_
    by_contra! hlt
    rcases @Nat.find_spec _ inst h with hp | heq
    · exact hmin _ hlt hp
    · omega

private noncomputable def stepDelta (thresh : ℝ) (lStar y : ℕ) (η : ℕ → BGRWState) : ℕ :=
  @ite _ (((η 0).distNat (η 0).posNat y : ℝ) < thresh) (Classical.dec _)
    (@Nat.find _ (Classical.decPred _)
      (⟨lStar, Or.inr rfl⟩ : ∃ m, thresh ≤ ((η m).distNat (η m).posNat y : ℝ) ∨ m = lStar))
    (@Nat.find _ (Classical.decPred _)
      (⟨lStar, Or.inr rfl⟩ :
        ∃ m, (η m).distNat (η m).posNat y = (η 0).distNat (η 0).posNat y + 1 ∨ m = lStar))

private lemma stepDelta_le (thresh : ℝ) (lStar y : ℕ) (η : ℕ → BGRWState) :
    stepDelta thresh lStar y η ≤ lStar := by
  dsimp only [stepDelta]; split_ifs <;>
    exact @Nat.find_min' _ (Classical.decPred _) _ lStar (Or.inr rfl)

/-- Stopping times `σ_j` of Section 3.3: `σ_0 = 0`, and `σ_{j+1}` stops after at most `lStar`
steps once the distance to `y` reaches `thresh` (when `dist(σ_j) < thresh`) or increases by `1`
(when `dist(σ_j) ≥ thresh`). -/
noncomputable def harderStopTime (thresh : ℝ) (lStar y : ℕ) : ℕ → (ℕ → BGRWState) → ℕ
  | 0, _ => 0
  | i + 1, ω =>
    let prev := harderStopTime thresh lStar y i ω
    prev + stepDelta thresh lStar y (fun m ↦ ω (prev + m))

@[simp, grind =] theorem harderStopTime_zero (thresh : ℝ) (lStar y : ℕ) (ω : ℕ → BGRWState) :
    harderStopTime thresh lStar y 0 ω = 0 := by rfl

/-- Success indicators `I_j` of Section 3.3 associated with `harderStopTime`. -/
noncomputable def harderIndicator (thresh : ℝ) (lStar y : ℕ) : ℕ → (ℕ → BGRWState) → ℝ
  | 0, _ => 0
  | i + 1, ω =>
    let prev := harderStopTime thresh lStar y i ω
    let next := harderStopTime thresh lStar y (i + 1) ω
    @ite _ (((ω prev).distNat (ω prev).posNat y : ℝ) < thresh) (Classical.dec _)
      (@ite _ (thresh ≤ ((ω next).distNat (ω next).posNat y : ℝ)) (Classical.dec _) 1 0)
      (@ite _ ((ω next).distNat (ω next).posNat y = (ω prev).distNat (ω prev).posNat y + 1)
        (Classical.dec _) 1 0)

@[simp, grind =] theorem harderIndicator_zero (thresh : ℝ) (lStar y : ℕ) (ω : ℕ → BGRWState) :
    harderIndicator thresh lStar y 0 ω = 0 := by rfl

theorem harderStopTime_mono (thresh : ℝ) (lStar y i : ℕ) (ω : ℕ → BGRWState) :
    harderStopTime thresh lStar y i ω ≤ harderStopTime thresh lStar y (i + 1) ω :=
  Nat.le_add_right _ _

theorem harderStopTime_le_mul (thresh : ℝ) (lStar y j : ℕ) (ω : ℕ → BGRWState) :
    harderStopTime thresh lStar y j ω ≤ j * lStar := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [harderStopTime, Nat.succ_mul]
    exact Nat.add_le_add ih (stepDelta_le thresh lStar y _)

/-- **Observation 3.1** (`\label{obs:consecutive}`): if `(harderIndicator thresh lStar y j)` has a
run of `⌈(log n) ^ (M + 1 / 2)⌉₊ + 1` consecutive ones up to index `n / lStar`, then `ω` reaches
distance at least `⌈(log n) ^ (M + 1 / 2)⌉₊ ≥ (log n) ^ (M + 1 / 2)` from `y` by time `n`. -/
theorem obs_consecutive_distNat_ge (thresh : ℝ) (lStar y n : ℕ) (M : ℝ) {ω : ℕ → BGRWState}
    (h : ω ∈ HasConsecutiveOnes (harderIndicator thresh lStar y)
      (⌈(Real.log (n : ℝ)) ^ (M + 1 / 2)⌉₊ + 1) (n / lStar)) :
    ∃ t ≤ n, ⌈(Real.log (n : ℝ)) ^ (M + 1 / 2)⌉₊ ≤ (ω t).distNat (ω t).posNat y ∧
      (Real.log (n : ℝ)) ^ (M + 1 / 2) ≤ ((ω t).distNat (ω t).posNat y : ℝ) := by
  set tStar := ⌈(Real.log (n : ℝ)) ^ (M + 1 / 2)⌉₊
  rcases mem_hasConsecutiveOnes_iff.mp h with ⟨j₀, hj₀1, hj₀n, hrun⟩
  let σ := harderStopTime thresh lStar y
  have hbase : thresh ≤ ((ω (σ j₀ ω)).distNat (ω (σ j₀ ω)).posNat y : ℝ) := by
    have h1 := hrun j₀ le_rfl (by omega)
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j₀ ≠ 0) with ⟨i₀, rfl⟩
    dsimp only [harderIndicator] at h1
    split_ifs at h1 with hlt hge heq
    · exact hge
    · norm_num at h1
    · change thresh ≤ ((ω (σ (i₀ + 1) ω)).distNat (ω (σ (i₀ + 1) ω)).posNat y : ℝ)
      rw [heq]; push_cast; linarith [not_lt.mp hlt]
    · norm_num at h1
  have hstep_run : ∀ m ≤ tStar,
      thresh ≤ ((ω (σ (j₀ + m) ω)).distNat (ω (σ (j₀ + m) ω)).posNat y : ℝ) ∧
        (ω (σ (j₀ + m) ω)).distNat (ω (σ (j₀ + m) ω)).posNat y =
          (ω (σ j₀ ω)).distNat (ω (σ j₀ ω)).posNat y + m := fun m ↦ by
    induction m with
    | zero => intro _; exact ⟨hbase, by simp⟩
    | succ m ih =>
      intro hmt; obtain ⟨hth_m, hd_m⟩ := ih (by omega)
      have h1 := hrun (j₀ + m + 1) (by omega) (by omega)
      change harderIndicator thresh lStar y ((j₀ + m) + 1) ω = 1 at h1
      dsimp only [harderIndicator] at h1
      have hnot_lt : ¬(((ω (σ (j₀ + m) ω)).distNat (ω (σ (j₀ + m) ω)).posNat y : ℝ) < thresh) :=
        not_lt.mpr hth_m
      rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hnot_lt] at h1
      split_ifs at h1 with heq
      · change (ω (σ (j₀ + (m + 1)) ω)).distNat (ω (σ (j₀ + (m + 1)) ω)).posNat y = _ at heq
        dsimp only [σ] at hd_m heq ⊢
        refine ⟨by rw [heq]; push_cast; linarith, by omega⟩
      · norm_num at h1
  have hd_end := (hstep_run tStar le_rfl).2
  have ht_le : σ (j₀ + tStar) ω ≤ n :=
    (harderStopTime_le_mul thresh lStar y (j₀ + tStar) ω).trans
      ((Nat.mul_le_mul_right lStar (by omega : j₀ + tStar ≤ n / lStar)).trans
        (Nat.div_mul_le_self n lStar))
  have hd_ge : tStar ≤ (ω (σ (j₀ + tStar) ω)).distNat (ω (σ (j₀ + tStar) ω)).posNat y := by omega
  exact ⟨σ (j₀ + tStar) ω, ht_le, hd_ge, (Nat.le_ceil _).trans (by exact_mod_cast hd_ge)⟩

private lemma measurableSet_harderStopTime (thresh : ℝ) (lStar y j : ℕ) :
    ∀ k : ℕ, MeasurableSet[bgrwFiltration k] {ω | harderStopTime thresh lStar y j ω = k} := by
  induction j with
  | zero =>
    intro k; rcases eq_or_ne k 0 with rfl | hk0
    · rw [show {ω | harderStopTime thresh lStar y 0 ω = 0} = univ by ext; simp]
      exact @MeasurableSet.univ _ (bgrwFiltration 0)
    · rw [show {ω | harderStopTime thresh lStar y 0 ω = k} = ∅ by ext; simp [hk0.symm]]
      exact @MeasurableSet.empty _ (bgrwFiltration k)
  | succ i ih =>
    intro k
    rw [show {ω | harderStopTime thresh lStar y (i + 1) ω = k} =
        ⋃ r ∈ Finset.range (k + 1), {ω | harderStopTime thresh lStar y i ω = r} ∩
          {ω | stepDelta thresh lStar y (fun m ↦ ω (r + m)) = k - r} by
      ext ω
      simp only [harderStopTime, mem_ofPred_eq, mem_iUnion, Finset.mem_range, mem_inter_iff]
      exact ⟨fun h ↦ ⟨_, Nat.lt_succ_of_le (h ▸ Nat.le_add_right _ _), rfl, by omega⟩,
        fun ⟨r, hr, h1, h2⟩ ↦ by subst h1; omega⟩]
    refine Finset.measurableSet_biUnion _ fun r hr ↦
      (bgrwFiltration.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) _ (ih r)).inter ?_
    set d := k - r
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hrd : r + d = k := Nat.add_sub_of_le hrk
    by_cases hdl : d ≤ lStar
    · have hd_const : MeasurableSet[bgrwFiltration k] {ω : ℕ → BGRWState | d = lStar} := by
        by_cases he : d = lStar
        · rw [show {ω : ℕ → BGRWState | d = lStar} = univ by ext; simp [he]]
          exact @MeasurableSet.univ _ (bgrwFiltration k)
        · rw [show {ω : ℕ → BGRWState | d = lStar} = ∅ by ext; simp [he]]
          exact @MeasurableSet.empty _ (bgrwFiltration k)
      have hclose1 : MeasurableSet[bgrwFiltration k]
          {ω : ℕ → BGRWState | thresh ≤ ((ω (r + d)).distNat (ω (r + d)).posNat y : ℝ)} :=
        mSet_nat ((measurable_distNat_posNat y).comp (fAdapt (t := r + d) hrd.le))
          (fun v ↦ thresh ≤ (v : ℝ))
      have hclose2 : MeasurableSet[bgrwFiltration k]
          (⋂ m ∈ Finset.range d,
            {ω : ℕ → BGRWState | ¬thresh ≤ ((ω (r + m)).distNat (ω (r + m)).posNat y : ℝ)}) :=
        Finset.measurableSet_biInter (Finset.range d) fun m hm ↦
          mSet_nat ((measurable_distNat_posNat y).comp
            (fAdapt (t := r + m) (by linarith [Finset.mem_range.mp hm])))
            (fun v ↦ ¬thresh ≤ (v : ℝ))
      have hfar1 : MeasurableSet[bgrwFiltration k]
          {ω : ℕ → BGRWState |
            (ω (r + d)).distNat (ω (r + d)).posNat y = (ω r).distNat (ω r).posNat y + 1} :=
        mSet_nat₂ ((measurable_distNat_posNat y).comp (fAdapt (t := r + d) hrd.le))
          ((measurable_distNat_posNat y).comp (fAdapt (t := r) hrk)) (fun a b ↦ a = b + 1)
      have hfar2 : MeasurableSet[bgrwFiltration k]
          (⋂ m ∈ Finset.range d, {ω : ℕ → BGRWState |
            (ω (r + m)).distNat (ω (r + m)).posNat y ≠ (ω r).distNat (ω r).posNat y + 1}) :=
        Finset.measurableSet_biInter (Finset.range d) fun m hm ↦
          mSet_nat₂ ((measurable_distNat_posNat y).comp
            (fAdapt (t := r + m) (by linarith [Finset.mem_range.mp hm])))
            ((measurable_distNat_posNat y).comp (fAdapt (t := r) hrk)) (fun a b ↦ a ≠ b + 1)
      have hlt_m : MeasurableSet[bgrwFiltration k]
          {ω : ℕ → BGRWState | ((ω r).distNat (ω r).posNat y : ℝ) < thresh} :=
        mSet_nat ((measurable_distNat_posNat y).comp (fAdapt (t := r) hrk))
          (fun v ↦ (v : ℝ) < thresh)
      rw [show {ω : ℕ → BGRWState | stepDelta thresh lStar y (fun m ↦ ω (r + m)) = d} =
          ({ω | ((ω r).distNat (ω r).posNat y : ℝ) < thresh} ∩
            (({ω | thresh ≤ ((ω (r + d)).distNat (ω (r + d)).posNat y : ℝ)} ∪ {ω | d = lStar}) ∩
              ⋂ m ∈ Finset.range d,
                {ω | ¬thresh ≤ ((ω (r + m)).distNat (ω (r + m)).posNat y : ℝ)})) ∪
          ({ω | ((ω r).distNat (ω r).posNat y : ℝ) < thresh}ᶜ ∩
            (({ω | (ω (r + d)).distNat (ω (r + d)).posNat y =
                  (ω r).distNat (ω r).posNat y + 1} ∪ {ω | d = lStar}) ∩
              ⋂ m ∈ Finset.range d, {ω | (ω (r + m)).distNat (ω (r + m)).posNat y ≠
                (ω r).distNat (ω r).posNat y + 1})) by
        ext ω; dsimp only [stepDelta]
        by_cases hc : ((ω r).distNat (ω r).posNat y : ℝ) < thresh
        · simp only [add_zero, hc, ↓reduceIte, mem_ofPred_eq, mem_union, mem_inter_iff,
            mem_compl_iff, not_true_eq_false, false_and, or_false, true_and, mem_iInter,
            Finset.mem_range]
          exact nat_find_or_eq_eq_iff
            (fun m ↦ thresh ≤ ((ω (r + m)).distNat (ω (r + m)).posNat y : ℝ)) hdl
        · simp only [add_zero, hc, ↓reduceIte, mem_ofPred_eq, mem_union, mem_inter_iff,
            mem_compl_iff, not_false_eq_true, false_and, false_or, true_and, mem_iInter,
            Finset.mem_range]
          exact nat_find_or_eq_eq_iff
            (fun m ↦ (ω (r + m)).distNat (ω (r + m)).posNat y =
              (ω r).distNat (ω r).posNat y + 1) hdl]
      exact (hlt_m.inter ((hclose1.union hd_const).inter hclose2)).union
        ((MeasurableSet.compl (m := bgrwFiltration k) hlt_m).inter
          ((hfar1.union hd_const).inter hfar2))
    · rw [show {ω : ℕ → BGRWState | stepDelta thresh lStar y (fun m ↦ ω (r + m)) = d} = ∅ by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        have := stepDelta_le thresh lStar y (fun m ↦ ω (r + m)); omega]
      exact @MeasurableSet.empty _ (bgrwFiltration k)

private lemma exists_harderpart_bound {M : ℝ} (hM : 1 / 2 ≤ M) (n_adm n_clm : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      let lStar := ⌊Real.sqrt (n : ℝ)⌋₊
      let tStar := ⌈(Real.log (n : ℝ)) ^ (M + 1 / 2)⌉₊
      let u := Real.log (n : ℝ)
      let ε := 2 * (3 : ℝ) ^ M * (Real.log u) ^ 2 / u ^ M
      n_adm ≤ lStar ∧ n_clm ≤ lStar ∧ 1 ≤ n / lStar ∧ 0 ≤ 1 - ε ∧
        Real.exp (-(lStar : ℝ) ^ ((1 : ℝ) / 4)) ≤ ε ∧
        2 * (Real.log (Real.log (lStar : ℝ))) ^ 2 / (Real.log (lStar : ℝ)) ^ M ≤ ε ∧
        (1 - (1 - ε) ^ (tStar + 1)) ^ ((n / lStar) / (tStar + 1)) ≤
          Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 4)) := by
  have hu_top := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlu_top := Real.tendsto_log_atTop.comp hu_top
  have hu4_top := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hu_top
  have hx32_top :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 32)).comp tendsto_natCast_atTop_atTop
  have hlo := (isLittleO_log_rpow_rpow_atTop (M + 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 32)).comp_tendsto tendsto_natCast_atTop_atTop
  let N_l : ℕ := max (max n_adm n_clm) 3
  have hev : ∀ᶠ n : ℕ in atTop, 3 ≤ n ∧ ((N_l + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) ∧
      4 ≤ (n : ℝ) ^ ((1 : ℝ) / 32) ∧ 8 ≤ Real.log (n : ℝ) ∧ 3 ≤ Real.log (Real.log (n : ℝ)) ∧
      768 * (3 : ℝ) ^ M ≤ (1 / 8 : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) ∧
      Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 12)) ≤ 1 / (1 * (n : ℝ) ^ M) ∧
      (Real.log (n : ℝ)) ^ (M + 1 / 2) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 32) := by
    have hx2_top :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 3, hx2_top.eventually_ge_atTop ((N_l + 1 : ℕ) : ℝ),
      hx32_top.eventually_ge_atTop 4, hu_top.eventually_ge_atTop 8, hlu_top.eventually_ge_atTop 3,
      hu4_top.eventually_ge_atTop (8 * (768 * (3 : ℝ) ^ M)),
      eventually_exp_neg_rpow_le M (by norm_num : (0 : ℝ) < 1 / 12) one_pos,
      hlo.bound (by norm_num : (0 : ℝ) < 1 / 2)] with n h1 h2 h3 h4 h5 h6 h7 h8
    dsimp only [Function.comp_def] at h2 h3 h4 h5 h6 h8
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h8
    exact ⟨h1, h2, h3, h4, h5, by linarith only [h6], h7, h8⟩
  obtain ⟨n₀, hn₀⟩ := hev.exists_forall_of_atTop
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨hn3, hNl, hx32, hu8, hlu3, hu4, hexp12, hlo_t⟩ := hn₀ n hn
  intro lStar tStar u ε
  have hsqrt_eq : Real.sqrt (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
  have hl_ub : (lStar : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
    hsqrt_eq ▸ Nat.floor_le (Real.sqrt_nonneg _)
  have hl_gt : (n : ℝ) ^ ((1 : ℝ) / 2) - 1 < (lStar : ℝ) := hsqrt_eq ▸ Nat.sub_one_lt_floor _
  have hNl_le : N_l ≤ lStar := by
    have : (N_l : ℝ) < (lStar : ℝ) := by push_cast at hNl; linarith only [hNl, hl_gt]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast (show (N_l : ℝ) < (lStar : ℝ) + 1 by linarith))
  have hl3 : 3 ≤ lStar := le_trans (le_max_right _ _) hNl_le
  have hl_le_n : lStar ≤ n := by
    have hn_r : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
        (by norm_num : (1 : ℝ) / 2 ≤ 1)
    exact_mod_cast hl_ub.trans hn_r
  have hx6_ge4 : 4 ≤ (n : ℝ) ^ ((1 : ℝ) / 6) :=
    hx32.trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
  have hl_ge_n3 : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (lStar : ℝ) := by
    have h13 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    have hprod : (n : ℝ) ^ ((1 : ℝ) / 2) =
        (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    have h4_n3 : (n : ℝ) ^ ((1 : ℝ) / 3) * 4 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
      (mul_le_mul_of_nonneg_left hx6_ge4 (by positivity)).trans_eq hprod.symm
    linarith only [hl_gt, h13, h4_n3]
  have hexp_l : Real.exp (-(lStar : ℝ) ^ ((1 : ℝ) / 4)) ≤ ε := by
    have h12 : (n : ℝ) ^ ((1 : ℝ) / 12) ≤ (lStar : ℝ) ^ ((1 : ℝ) / 4) :=
      (show (n : ℝ) ^ ((1 : ℝ) / 12) = ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ ((1 : ℝ) / 4) by
        rw [← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num) ▸
        Real.rpow_le_rpow (by positivity) hl_ge_n3 (by norm_num)
    have hum_le : u ^ M ≤ (n : ℝ) ^ M := Real.rpow_le_rpow (by linarith only [hu8])
      ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)) (by linarith only [hM])
    have h3m : 1 ≤ (3 : ℝ) ^ M := Real.one_le_rpow (by norm_num) (by linarith only [hM])
    have hlu_sq : 1 ≤ (Real.log u) ^ 2 := by
      calc (1 : ℝ) ≤ 3 ^ 2 := by norm_num
        _ ≤ (Real.log u) ^ 2 := pow_le_pow_left₀ (by norm_num) hlu3 2
    have hnum_ge1 : 1 ≤ 2 * (3 : ℝ) ^ M * (Real.log u) ^ 2 := by
      calc (1 : ℝ) ≤ (2 * 1) * 1 := by norm_num
        _ ≤ (2 * (3 : ℝ) ^ M) * (Real.log u) ^ 2 :=
          mul_le_mul (by linarith only [h3m]) hlu_sq zero_le_one (by positivity)
    calc Real.exp (-(lStar : ℝ) ^ ((1 : ℝ) / 4)) ≤ Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 12)) :=
          Real.exp_le_exp.mpr (by linarith only [h12])
      _ ≤ 1 / (1 * (n : ℝ) ^ M) := hexp12
      _ ≤ 1 / u ^ M := by rw [one_mul]; exact one_div_le_one_div_of_le (by positivity) hum_le
      _ ≤ ε := div_le_div_of_nonneg_right hnum_ge1 (by positivity)
  have hclm_l : 2 * (Real.log (Real.log (lStar : ℝ))) ^ 2 / (Real.log (lStar : ℝ)) ^ M ≤ ε := by
    have hlog_l1 : 1 ≤ Real.log (lStar : ℝ) := one_le_log_of_three_le hl3
    have hlog_le : Real.log (lStar : ℝ) ≤ u :=
      Real.log_le_log (by positivity) (by exact_mod_cast hl_le_n)
    have hll_le : Real.log (Real.log (lStar : ℝ)) ≤ Real.log u :=
      Real.log_le_log (by linarith only [hlog_l1]) hlog_le
    have hll_nn : 0 ≤ Real.log (Real.log (lStar : ℝ)) := Real.log_nonneg hlog_l1
    have hll_sq : (Real.log (Real.log (lStar : ℝ))) ^ 2 ≤ (Real.log u) ^ 2 :=
      pow_le_pow_left₀ hll_nn hll_le 2
    have hlog_ge : u / 3 ≤ Real.log (lStar : ℝ) := by
      have := Real.log_le_log (by positivity) hl_ge_n3
      rwa [Real.log_rpow (by positivity), show (1 : ℝ) / 3 * u = u / 3 by ring] at this
    have hrpow_ge : u ^ M / (3 : ℝ) ^ M ≤ (Real.log (lStar : ℝ)) ^ M :=
      (Real.div_rpow (by linarith only [hu8]) (by norm_num) M).symm.trans_le
        (Real.rpow_le_rpow (by positivity) hlog_ge (by linarith only [hM]))
    calc 2 * (Real.log (Real.log (lStar : ℝ))) ^ 2 / (Real.log (lStar : ℝ)) ^ M
        ≤ 2 * (Real.log u) ^ 2 / (u ^ M / (3 : ℝ) ^ M) :=
          div_le_div₀ (by positivity) (by linarith only [hll_sq]) (by positivity) hrpow_ge
      _ = ε := by dsimp only [ε]; rw [div_div_eq_mul_div]; ring
  have ht_ub : (tStar + 1 : ℝ) ≤ 3 * u ^ (M + 1 / 2) := by
    have h1 : (1 : ℝ) ≤ u ^ (M + 1 / 2) :=
      Real.one_le_rpow (by linarith only [hu8]) (by linarith only [hM])
    have h2 : (tStar : ℝ) ≤ u ^ (M + 1 / 2) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    linarith only [h1, h2]
  have h2tε : 2 * (tStar + 1 : ℝ) * ε ≤ u / 8 := by
    have hlu_ub : (Real.log u) ^ 2 ≤ 64 * u ^ ((1 : ℝ) / 4) := by
      have h1 : Real.log u ≤ 8 * u ^ ((1 : ℝ) / 8) := by
        linarith [log_le_rpow_div (by norm_num : (0 : ℝ) < 1 / 8)
          (by linarith only [hu8] : 0 < u)]
      have h2 : 0 ≤ Real.log u := by linarith only [hlu3]
      calc (Real.log u) ^ 2 ≤ (8 * u ^ ((1 : ℝ) / 8)) ^ 2 := pow_le_pow_left₀ h2 h1 2
        _ = 64 * u ^ ((1 : ℝ) / 4) := by
            rw [mul_pow, ← Real.rpow_natCast (u ^ _),
              ← Real.rpow_mul (by linarith only [hu8])]; norm_num
    have hmul_u : u ^ (M + 1 / 2) / u ^ M = u ^ ((1 : ℝ) / 2) := by
      rw [Real.rpow_add (by linarith only [hu8] : 0 < u) M (1 / 2),
        mul_div_cancel_left₀ _ (by positivity)]
    have hprod_u : u ^ ((1 : ℝ) / 2) * u ^ ((1 : ℝ) / 4) = u ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add (by linarith only [hu8])]; norm_num
    have hu_split : u ^ ((3 : ℝ) / 4) * u ^ ((1 : ℝ) / 4) = u := by
      rw [← Real.rpow_add (by linarith only [hu8]),
        show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one]
    have hstep1 :
        2 * (tStar + 1 : ℝ) * ε ≤ 12 * (3 : ℝ) ^ M * u ^ ((1 : ℝ) / 2) * (Real.log u) ^ 2 := by
      have := mul_le_mul_of_nonneg_right ht_ub (show 0 ≤ 2 * ε by dsimp only [ε]; positivity)
      calc 2 * (tStar + 1 : ℝ) * ε = (tStar + 1 : ℝ) * (2 * ε) := by ring
        _ ≤ 3 * u ^ (M + 1 / 2) * (2 * ε) := this
        _ = 12 * (3 : ℝ) ^ M * (u ^ (M + 1 / 2) / u ^ M) * (Real.log u) ^ 2 := by
            dsimp only [ε]; ring
        _ = 12 * (3 : ℝ) ^ M * u ^ ((1 : ℝ) / 2) * (Real.log u) ^ 2 := by rw [hmul_u]
    have hstep2 : 12 * (3 : ℝ) ^ M * u ^ ((1 : ℝ) / 2) * (Real.log u) ^ 2 ≤
        768 * (3 : ℝ) ^ M * u ^ ((3 : ℝ) / 4) := by
      calc 12 * (3 : ℝ) ^ M * u ^ ((1 : ℝ) / 2) * (Real.log u) ^ 2
          ≤ 12 * (3 : ℝ) ^ M * u ^ ((1 : ℝ) / 2) * (64 * u ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hlu_ub (by positivity)
        _ = 768 * (3 : ℝ) ^ M * (u ^ ((1 : ℝ) / 2) * u ^ ((1 : ℝ) / 4)) := by ring
        _ = 768 * (3 : ℝ) ^ M * u ^ ((3 : ℝ) / 4) := by rw [hprod_u]
    have hstep3 : 768 * (3 : ℝ) ^ M * u ^ ((3 : ℝ) / 4) ≤ u / 8 := by
      calc 768 * (3 : ℝ) ^ M * u ^ ((3 : ℝ) / 4)
          ≤ (1 / 8 : ℝ) * u ^ ((1 : ℝ) / 4) * u ^ ((3 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right hu4 (by positivity)
        _ = (u ^ ((3 : ℝ) / 4) * u ^ ((1 : ℝ) / 4)) / 8 := by ring
        _ = u / 8 := by rw [hu_split]
    exact hstep1.trans (hstep2.trans hstep3)
  have hε_nn : 0 ≤ ε := by dsimp only [ε]; positivity
  have hε_half : ε ≤ 1 / 2 := by
    have hut : u ≤ (tStar + 1 : ℝ) := by
      have : u ≤ u ^ (M + 1 / 2) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith only [hu8] : 1 ≤ u)
          (by linarith only [hM] : 1 ≤ M + 1 / 2)
      linarith [Nat.le_ceil (u ^ (M + 1 / 2))]
    have h2uε : 2 * u * ε ≤ u / 8 :=
      (mul_le_mul_of_nonneg_right (by linarith only [hut] : 2 * u ≤ 2 * (tStar + 1 : ℝ))
        hε_nn).trans h2tε
    have hu_mul : u * (2 * ε) ≤ u * 1 := by linarith only [h2uε, hu8]
    have h2ε : 2 * ε ≤ 1 := le_of_mul_le_mul_left hu_mul (by linarith only [hu8])
    linarith only [h2ε]
  have hμ_pow : (n : ℝ) ^ (-(1 : ℝ) / 8) ≤ (1 - ε) ^ (tStar + 1) := by
    have hexp_μ : Real.exp (-2 * ε) ≤ 1 - ε := by
      have h1 : 1 ≤ (1 + 2 * ε) * (1 - ε) := by
        calc (1 : ℝ) ≤ 1 + ε * (1 - 2 * ε) :=
              le_add_of_nonneg_right (mul_nonneg hε_nn (by linarith only [hε_half]))
          _ = (1 + 2 * ε) * (1 - ε) := by ring
      have h2 : 1 ≤ Real.exp (2 * ε) * (1 - ε) :=
        h1.trans (mul_le_mul_of_nonneg_right
          (by linarith only [Real.add_one_le_exp (2 * ε)]) (by linarith only [hε_half]))
      calc Real.exp (-2 * ε) = 1 / Real.exp (2 * ε) := by rw [neg_mul, Real.exp_neg, one_div]
        _ ≤ (Real.exp (2 * ε) * (1 - ε)) / Real.exp (2 * ε) :=
            div_le_div_of_nonneg_right h2 (Real.exp_nonneg _)
        _ = 1 - ε := mul_div_cancel_left₀ _ (Real.exp_ne_zero _)
    calc (n : ℝ) ^ (-(1 : ℝ) / 8) = Real.exp (-u / 8) := by
          rw [Real.rpow_def_of_pos (by positivity)]; dsimp only [u]; ring_nf
      _ ≤ Real.exp (-(2 * (tStar + 1 : ℝ) * ε)) := Real.exp_le_exp.mpr (by linarith only [h2tε])
      _ = (Real.exp (-2 * ε)) ^ (tStar + 1) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ (1 - ε) ^ (tStar + 1) := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_μ _
  have hQ_ge : (n : ℝ) ^ ((3 : ℝ) / 8) ≤ (((n / lStar) / (tStar + 1) : ℕ) : ℝ) := by
    have ht_n32 : (tStar + 1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 32) := by
      have hceil := (Nat.ceil_lt_add_one (show 0 ≤ u ^ (M + 1 / 2) by positivity)).le
      have h132 : (2 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 32) := by linarith only [hx32]
      linarith only [hceil, hlo_t, h132]
    have hnl_ge : (n : ℝ) ^ ((15 : ℝ) / 32) ≤ ((n / lStar : ℕ) : ℝ) := by
      have h1 := nat_div_cast_ge n (by omega : 1 ≤ lStar)
      have h2 : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) / (lStar : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_left hl_ub (by positivity)).trans_eq
          (by rw [← Real.rpow_add (by positivity), show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num,
            Real.rpow_one])
      have h15_1 : (1 : ℝ) ≤ (n : ℝ) ^ ((15 : ℝ) / 32) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      have hp15 : (n : ℝ) ^ ((1 : ℝ) / 2) =
          (n : ℝ) ^ ((15 : ℝ) / 32) * (n : ℝ) ^ ((1 : ℝ) / 32) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      have h4_15 : (n : ℝ) ^ ((15 : ℝ) / 32) * 4 ≤ (n : ℝ) / (lStar : ℝ) :=
        ((mul_le_mul_of_nonneg_left hx32 (by positivity)).trans_eq hp15.symm).trans h2
      linarith only [h1, h15_1, h4_15]
    have hq1 := nat_div_cast_ge (n / lStar) (by omega : 1 ≤ tStar + 1)
    have hq2 : (n : ℝ) ^ ((7 : ℝ) / 16) ≤ ((n / lStar : ℕ) : ℝ) / ((tStar + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      calc (n : ℝ) ^ ((7 : ℝ) / 16) * ((tStar + 1 : ℕ) : ℝ)
          ≤ (n : ℝ) ^ ((7 : ℝ) / 16) * (n : ℝ) ^ ((1 : ℝ) / 32) := by
            push_cast; exact mul_le_mul_of_nonneg_left ht_n32 (by positivity)
        _ = (n : ℝ) ^ ((15 : ℝ) / 32) := by
            rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
        _ ≤ ((n / lStar : ℕ) : ℝ) := hnl_ge
    have h38_1 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    have hx16 : 4 ≤ (n : ℝ) ^ ((1 : ℝ) / 16) := hx32.trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
    have hp7 : (n : ℝ) ^ ((7 : ℝ) / 16) =
        (n : ℝ) ^ ((3 : ℝ) / 8) * (n : ℝ) ^ ((1 : ℝ) / 16) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    have h4_38 : (n : ℝ) ^ ((3 : ℝ) / 8) * 4 ≤
        ((n / lStar : ℕ) : ℝ) / ((tStar + 1 : ℕ) : ℝ) :=
      ((mul_le_mul_of_nonneg_left hx16 (by positivity)).trans_eq hp7.symm).trans hq2
    linarith only [hq1, h38_1, h4_38]
  have hprod : (n : ℝ) ^ ((1 : ℝ) / 4) ≤
      (((n / lStar) / (tStar + 1) : ℕ) : ℝ) * (1 - ε) ^ (tStar + 1) :=
    (show (n : ℝ) ^ ((1 : ℝ) / 4) = (n : ℝ) ^ ((3 : ℝ) / 8) * (n : ℝ) ^ (-(1 : ℝ) / 8) by
      rw [← Real.rpow_add (by positivity)]; norm_num) ▸
      mul_le_mul hQ_ge hμ_pow (by positivity) (by positivity)
  refine ⟨le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hNl_le),
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hNl_le),
    Nat.div_pos hl_le_n (by omega), by linarith only [hε_half], hexp_l, hclm_l, ?_⟩
  calc (1 - (1 - ε) ^ (tStar + 1)) ^ ((n / lStar) / (tStar + 1))
      ≤ (Real.exp (-(1 - ε) ^ (tStar + 1))) ^ ((n / lStar) / (tStar + 1)) :=
        pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ (by linarith only [hε_half])
          (by linarith only [hε_nn]))) (one_sub_le_exp_neg _) _
    _ = Real.exp (-((((n / lStar) / (tStar + 1) : ℕ) : ℝ) * (1 - ε) ^ (tStar + 1))) := by
        rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 4)) := Real.exp_le_exp.mpr (by linarith only [hprod])

private lemma isAdmissible_add_one_half_aux {M : ℝ} (hM_ge : 1 / 2 ≤ M) (n_adm n_clm : ℕ) :
    ∃ n₀ : ℕ, ∀ (p : ℝ) (n : ℕ), n₀ ≤ n →
      (∀ T : BGRWState, IsFiniteBGRW T → ∀ y₀ ∈ T.verts,
        1 - Real.exp (-(⌊Real.sqrt (n : ℝ)⌋₊ : ℝ) ^ ((1 : ℝ) / 4)) ≤
          (bgrwStateLaw T p).real {η | ∃ m ≤ ⌊Real.sqrt (n : ℝ)⌋₊,
            (Real.log (⌊Real.sqrt (n : ℝ)⌋₊ : ℝ)) ^ M ≤ ((η m).distNat (η m).posNat y₀ : ℝ)}) →
      (∀ T : BGRWState, IsFiniteBGRW T → ∀ y₀ ∈ T.verts,
        (Real.log (⌊Real.sqrt (n : ℝ)⌋₊ : ℝ)) ^ M ≤ (T.distNat T.posNat y₀ : ℝ) →
        1 - 2 * (Real.log (Real.log (⌊Real.sqrt (n : ℝ)⌋₊ : ℝ))) ^ 2 /
            (Real.log (⌊Real.sqrt (n : ℝ)⌋₊ : ℝ)) ^ M ≤
          (bgrwStateLaw T p).real {η | ∃ m ≤ ⌊Real.sqrt (n : ℝ)⌋₊,
            (η m).distNat (η m).posNat y₀ = T.distNat T.posNat y₀ + 1}) →
      ∀ s₀ : BGRWState, IsFiniteBGRW s₀ → ∀ y ∈ s₀.verts,
        1 - Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 4)) ≤ (bgrwStateLaw s₀ p).real
          {ω | ∃ m ≤ n, (Real.log (n : ℝ)) ^ (M + 1 / 2) ≤ ((ω m).distNat (ω m).posNat y : ℝ)} ∧
        n_adm ≤ ⌊Real.sqrt (n : ℝ)⌋₊ ∧ n_clm ≤ ⌊Real.sqrt (n : ℝ)⌋₊ := by
  obtain ⟨n₀, hn₀⟩ := exists_harderpart_bound hM_ge n_adm n_clm
  refine ⟨n₀, fun p n hn hadm_l hclm_l' s₀ hs₀ y hy ↦ ?_⟩
  obtain ⟨hl_adm, hl_clm, hdiv_pos, hμ_nn, hexp_l, hclm_l, htail⟩ := hn₀ n hn
  refine ⟨?_, hl_adm, hl_clm⟩
  set lStar := ⌊Real.sqrt (n : ℝ)⌋₊
  set tStar := ⌈(Real.log (n : ℝ)) ^ (M + 1 / 2)⌉₊
  let thresh := (Real.log (lStar : ℝ)) ^ M
  let μ := 1 - 2 * (3 : ℝ) ^ M * (Real.log (Real.log (n : ℝ))) ^ 2 / (Real.log (n : ℝ)) ^ M
  set σ := harderStopTime thresh lStar y; set I := harderIndicator thresh lStar y
  let ℱ : Filtration ℕ inferInstance :=
    { seq := fun j ↦ natStoppedSigma (σ j) (measurableSet_harderStopTime thresh lStar y j)
      mono' := fun i j hij ↦ natStoppedSigma_mono _ _ fun ω ↦ by
        induction hij with
        | refl => exact le_rfl
        | step _ ih => exact ih.trans (harderStopTime_mono thresh lStar y _ ω)
      le' := fun j ↦ natStoppedSigma_le _ }
  have hI_ind : ∀ j : ℕ, 1 ≤ j → ∀ ω : ℕ → BGRWState, I j ω = 0 ∨ I j ω = 1 := fun j hj ω ↦ by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨i, rfl⟩
    dsimp only [I, harderIndicator]; split_ifs <;> simp
  have hI_meas : ∀ j : ℕ, 1 ≤ j → Measurable[ℱ j] (I j) := fun j hj ↦ by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨i, rfl⟩
    have hS : MeasurableSet[ℱ (i + 1)] {ω | I (i + 1) ω = 1} := by
      rw [show ℱ (i + 1) = natStoppedSigma (σ (i + 1))
            (measurableSet_harderStopTime thresh lStar y (i + 1)) from rfl,
        measurableSet_natStoppedSigma_iff]
      intro k
      rw [show {ω | I (i + 1) ω = 1} ∩ {ω | σ (i + 1) ω = k} = ⋃ r ∈ Finset.range (k + 1),
          ({ω | σ i ω = r} ∩ {ω | σ (i + 1) ω = k}) ∩
            (({ω | ((ω r).distNat (ω r).posNat y : ℝ) < thresh} ∩
                {ω | thresh ≤ ((ω k).distNat (ω k).posNat y : ℝ)}) ∪
              ({ω | ¬((ω r).distNat (ω r).posNat y : ℝ) < thresh} ∩
                {ω | (ω k).distNat (ω k).posNat y = (ω r).distNat (ω r).posNat y + 1})) by
        ext ω; simp only [I, harderIndicator, mem_inter_iff, mem_ofPred_eq, mem_iUnion,
          Finset.mem_range, mem_union]
        refine ⟨fun ⟨hI1, hsk⟩ ↦ ?_, fun ⟨r, _, ⟨hsr, hsk⟩, hbr⟩ ↦ ⟨?_, hsk⟩⟩
        · have hrk : σ i ω ≤ k := hsk ▸ harderStopTime_mono thresh lStar y i ω
          refine ⟨σ i ω, Nat.lt_succ_of_le hrk, ⟨rfl, hsk⟩, ?_⟩
          dsimp only [σ] at hsk; rw [hsk] at hI1; split_ifs at hI1 with hc h1 h2
          · exact Or.inl ⟨hc, h1⟩
          · norm_num at hI1
          · exact Or.inr ⟨hc, h2⟩
          · norm_num at hI1
        · dsimp only [σ] at hsr hsk; rw [hsr, hsk]
          rcases hbr with ⟨hc, h1⟩ | ⟨hc, h2⟩
          · simp [hc, h1]
          · simp [hc, h2]]
      refine Finset.measurableSet_biUnion _ fun r hr ↦ ?_
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      exact ((bgrwFiltration.mono hrk _ (measurableSet_harderStopTime thresh lStar y i r)).inter
        (measurableSet_harderStopTime thresh lStar y (i + 1) k)).inter
        (((mSet_nat ((measurable_distNat_posNat y).comp (fAdapt hrk))
            (fun v ↦ (v : ℝ) < thresh)).inter
          (mSet_nat ((measurable_distNat_posNat y).comp (fAdapt le_rfl))
            (fun v ↦ thresh ≤ (v : ℝ)))).union
        ((mSet_nat ((measurable_distNat_posNat y).comp (fAdapt hrk))
            (fun v ↦ ¬(v : ℝ) < thresh)).inter
          (mSet_nat₂ ((measurable_distNat_posNat y).comp (fAdapt le_rfl))
            ((measurable_distNat_posNat y).comp (fAdapt hrk)) (fun a b ↦ a = b + 1))))
    have heq : I (i + 1) = fun ω ↦ @ite _ (ω ∈ {ω | I (i + 1) ω = 1}) (Classical.dec _) 1 0 :=
      funext fun ω ↦ by
        rcases hI_ind (i + 1) (by omega) ω with h0 | h1
        · simp [h0]
        · simp [h1]
    exact heq ▸ Measurable.ite hS measurable_const measurable_const
  have hcond : ∀ j : ℕ, 1 ≤ j → ∀ A : Set (ℕ → BGRWState), MeasurableSet[ℱ (j - 1)] A →
      μ * (bgrwStateLaw s₀ p).real A ≤ (bgrwStateLaw s₀ p).real (A ∩ {ω | I j ω = 1}) := by
    intro j hj A hA; rcases j with _ | i; · exact absurd hj (by omega)
    rw [Nat.add_sub_cancel, show ℱ i =
        natStoppedSigma (σ i) (measurableSet_harderStopTime thresh lStar y i) from rfl,
      measurableSet_natStoppedSigma_iff] at hA
    let Bc : Set (ℕ → BGRWState) :=
      {η | ∃ m ≤ lStar, thresh ≤ ((η m).distNat (η m).posNat y : ℝ)}
    let Bf : Set (ℕ → BGRWState) :=
      {η | ∃ m ≤ lStar, (η m).distNat (η m).posNat y = (η 0).distNat (η 0).posNat y + 1}
    let Bh : Set (ℕ → BGRWState) :=
      ({η | ((η 0).distNat (η 0).posNat y : ℝ) < thresh} ∩ Bc) ∪
        ({η | ¬((η 0).distNat (η 0).posNat y : ℝ) < thresh} ∩ Bf)
    have hBc_m : MeasurableSet Bc := by
      rw [show Bc = ⋃ m ∈ Finset.range (lStar + 1),
          {η | thresh ≤ ((η m).distNat (η m).posNat y : ℝ)} by ext η; simp [Bc]]
      exact Finset.measurableSet_biUnion _ fun m _ ↦
        mSet_nat ((measurable_distNat_posNat y).comp (measurable_pi_apply m))
          (fun v ↦ thresh ≤ (v : ℝ))
    have hBf_m : MeasurableSet Bf := by
      rw [show Bf = ⋃ m ∈ Finset.range (lStar + 1),
          {η | (η m).distNat (η m).posNat y = (η 0).distNat (η 0).posNat y + 1} by
        ext η; simp [Bf]]
      exact Finset.measurableSet_biUnion _ fun m _ ↦ mSet_nat₂
        ((measurable_distNat_posNat y).comp (measurable_pi_apply m))
        ((measurable_distNat_posNat y).comp (measurable_pi_apply 0)) (fun a b ↦ a = b + 1)
    have hBh_m : MeasurableSet Bh :=
      ((mSet_nat ((measurable_distNat_posNat y).comp (measurable_pi_apply 0))
          (fun v ↦ (v : ℝ) < thresh)).inter hBc_m).union
        ((mSet_nat ((measurable_distNat_posNat y).comp (measurable_pi_apply 0))
            (fun v ↦ ¬(v : ℝ) < thresh)).inter hBf_m)
    have hI_eq : {ω | I (i + 1) ω = 1} = {ω | (fun m ↦ ω (σ i ω + m)) ∈ Bh} := by
      ext ω; simp only [I, harderIndicator, harderStopTime, Bh, Bc, Bf, mem_ofPred_eq,
        mem_union, mem_inter_iff]
      by_cases hc : ((ω (harderStopTime thresh lStar y i ω)).distNat
          (ω (harderStopTime thresh lStar y i ω)).posNat y : ℝ) < thresh
      · simp only [σ, add_zero, hc, ↓reduceIte, stepDelta, ite_eq_left_iff, zero_ne_one,
          imp_false, Decidable.not_not, true_and, not_true_eq_false, false_and, or_false]
        exact nat_find_or_eq_iff (fun m ↦ thresh ≤
          ((ω (harderStopTime thresh lStar y i ω + m)).distNat
            (ω (harderStopTime thresh lStar y i ω + m)).posNat y : ℝ)) lStar
      · simp only [σ, add_zero, hc, ↓reduceIte, stepDelta, ite_eq_left_iff, zero_ne_one,
          imp_false, Decidable.not_not, false_and, false_or, not_false_eq_true, true_and]
        exact nat_find_or_eq_iff (fun m ↦
          (ω (harderStopTime thresh lStar y i ω + m)).distNat
            (ω (harderStopTime thresh lStar y i ω + m)).posNat y =
          (ω (harderStopTime thresh lStar y i ω)).distNat
            (ω (harderStopTime thresh lStar y i ω)).posNat y + 1) lStar
    have hae_μ : ∀ᵐ ω ∂bgrwStateLaw s₀ p, ω ∈ A →
        μ ≤ (bgrwStateLaw (ω (σ i ω)) p).real Bh := by
      filter_upwards [ae_bgrwStateLaw_verts_mono s₀ p] with ω ⟨_, _, hsub, hfin⟩ _
      set T := ω (σ i ω)
      have hT_fin : IsFiniteBGRW T := hfin hs₀ (σ i ω); have hyT : y ∈ T.verts := hsub (σ i ω) hy
      by_cases hlt : (T.distNat T.posNat y : ℝ) < thresh
      · have hae_c : Bh =ᵐ[bgrwStateLaw T p] Bc := by
          filter_upwards [bgrwStateLaw_ae_zero T p] with η hη; simp [Bh, hη, hlt]
        rw [measureReal_congr hae_c]
        have := hadm_l T hT_fin y hyT; dsimp only [Bc, thresh, μ]; linarith
      · have hae_f : Bh =ᵐ[bgrwStateLaw T p]
            {η | ∃ m ≤ lStar, (η m).distNat (η m).posNat y = T.distNat T.posNat y + 1} := by
          filter_upwards [bgrwStateLaw_ae_zero T p] with η hη
          simp [Bh, Bf, hη, not_lt.mp hlt]
        rw [measureReal_congr hae_f]
        have := hclm_l' T hT_fin y hyT (not_lt.mp hlt); dsimp only [μ]; linarith
    rw [hI_eq]; exact bgrwStateLaw_real_inter_shift_stopping_ge s₀ p hA hBh_m hae_μ
  have hdom := measureReal_hasConsecutiveOnes_ge_of_filtration (P := bgrwStateLaw s₀ p)
    hI_meas hI_ind hμ_nn hcond (by omega : 1 ≤ tStar + 1) hdiv_pos
  have hsub : HasConsecutiveOnes I (tStar + 1) (n / lStar) ⊆
      {ω | ∃ m ≤ n, (Real.log (n : ℝ)) ^ (M + 1 / 2) ≤ ((ω m).distNat (ω m).posNat y : ℝ)} :=
    fun ω hcons ↦ let ⟨t, htn, _, hge⟩ := obs_consecutive_distNat_ge thresh lStar y n M hcons
      ⟨t, htn, hge⟩
  linarith [htail, hdom, measureReal_mono hsub (μ := bgrwStateLaw s₀ p)]

/-- Bootstrap step `M ↦ M + 1 / 2` for `IsUniformAdmissible` (Proposition 3.2, uniform form). -/
theorem isUniformAdmissible_add_one_half {M : ℝ} (hM_ge : 1 / 2 ≤ M)
    (hM : IsUniformAdmissible M) : IsUniformAdmissible (M + 1 / 2) := by
  rw [isUniformAdmissible_iff]
  refine ⟨by linarith, fun p₀ hp₀ ↦ ?_⟩
  obtain ⟨n_adm, hn_adm⟩ := (isUniformAdmissible_iff.mp hM).2 p₀ hp₀
  obtain ⟨n_clm, hn_clm⟩ := exists_distNat_eq_add_one_ge_pow_uniform hM_ge hM hp₀
  obtain ⟨n₀, hn_l⟩ := exists_harderpart_bound hM_ge n_adm n_clm
  obtain ⟨n₁, haux⟩ := isAdmissible_add_one_half_aux hM_ge n_adm n_clm
  exact ⟨max n₀ n₁, fun p hp hp1 n hn s₀ hs₀ y hy ↦
    (haux p n (le_of_max_le_right hn)
      (hn_adm p hp hp1 _ (hn_l n (le_of_max_le_left hn)).1)
      (hn_clm p hp hp1 _ (hn_l n (le_of_max_le_left hn)).2.1) s₀ hs₀ y hy).1⟩

/-- Bootstrap step `M ↦ M + 1 / 2` for `IsAdmissible` (Proposition 3.2): if `M ≥ 1 / 2` is
admissible, then `M + 1 / 2` is admissible. -/
theorem isAdmissible_add_one_half {M : ℝ} (hM_ge : 1 / 2 ≤ M) (hM : IsAdmissible M) :
    IsAdmissible (M + 1 / 2) := by
  rw [isAdmissible_iff]
  refine ⟨by linarith, fun p hp0 hp1 ↦ ?_⟩
  obtain ⟨n_adm, hn_adm⟩ := (isAdmissible_iff.mp hM).2 p hp0 hp1
  obtain ⟨n_clm, hn_clm⟩ := exists_distNat_eq_add_one_ge_pow hM_ge hM hp0 hp1
  obtain ⟨n₀, hn_l⟩ := exists_harderpart_bound hM_ge n_adm n_clm
  obtain ⟨n₁, haux⟩ := isAdmissible_add_one_half_aux hM_ge n_adm n_clm
  exact ⟨max n₀ n₁, fun n hn s₀ hs₀ y hy ↦
    (haux p n (le_of_max_le_right hn)
      (hn_adm _ (hn_l n (le_of_max_le_left hn)).1)
      (hn_clm _ (hn_l n (le_of_max_le_left hn)).2.1) s₀ hs₀ y hy).1⟩

end HarderPart

/-! ### 2. Stretch distance for all `M > 0` and verbatim Claim 3.1 (Lemma 3.1) -/

section StretchDistance

/-- Every positive exponent `M > 0` is uniformly admissible. -/
theorem isUniformAdmissible_of_pos {M : ℝ} (hM : 0 < M) : IsUniformAdmissible M := by
  have hgrid : ∀ k : ℕ, IsUniformAdmissible (((k + 1 : ℕ) : ℝ) / 2) := fun k ↦ by
    induction k with
    | zero => simpa using isUniformAdmissible_one_half
    | succ k ih =>
      have heq : (((k + 1 + 1 : ℕ) : ℝ) / 2) = (((k + 1 : ℕ) : ℝ) / 2) + 1 / 2 := by
        push_cast; ring
      exact heq ▸ isUniformAdmissible_add_one_half
        (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith) ih
  refine (hgrid ⌈2 * M⌉₊).mono hM ?_
  have := Nat.le_ceil (2 * M); push_cast; linarith

/-- Every positive exponent `M > 0` is admissible (Lemma 3.1, `IsAdmissible` form). -/
theorem isAdmissible_of_pos {M : ℝ} (hM : 0 < M) : IsAdmissible M :=
  (isUniformAdmissible_of_pos hM).isAdmissible

/-- **Lemma 3.1** (`\label{lem:stretchdistance}`, finite trees): for any `M > 0` and `0 < p ≤ 1`,
there exists `n₀` such that for all `n ≥ n₀`, every finite BGRW state `s₀`, and every
`y ∈ s₀.verts`, `ℙ(∃ m ≤ n, (log n) ^ M ≤ dist(X_m, y)) ≥ 1 - exp (-n ^ (1 / 4))`. -/
theorem exists_stretch_distance_finite {M p : ℝ} (hM : 0 < M) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s₀ : BGRWState, IsFiniteBGRW s₀ → ∀ y ∈ s₀.verts,
      1 - Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 4)) ≤ (bgrwStateLaw s₀ p).real
        {ω | ∃ m ≤ n, (Real.log (n : ℝ)) ^ M ≤ ((ω m).distNat (ω m).posNat y : ℝ)} :=
  (isAdmissible_iff.mp (isAdmissible_of_pos hM)).2 p hp0 hp1

/-- Uniform-in-`p` polylogarithmic stretch-distance bound for all (not necessarily finite) locally
finite BGRW states `s₀` and all `y ∈ s₀.verts`. -/
theorem exists_stretch_distance_uniform {M p₀ : ℝ} (hM : 0 < M) (hp₀ : 0 < p₀) :
    ∃ n₀ : ℕ, ∀ p : ℝ, p₀ ≤ p → p ≤ 1 → ∀ n ≥ n₀, ∀ s₀ : BGRWState, ∀ y ∈ s₀.verts,
      1 - Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 4)) ≤ (bgrwStateLaw s₀ p).real
        {ω | ∃ m ≤ n, (Real.log (n : ℝ)) ^ M ≤ ((ω m).distNat (ω m).posNat y : ℝ)} := by
  obtain ⟨n₁, hn₁⟩ := (isUniformAdmissible_iff.mp (isUniformAdmissible_of_pos hM)).2 p₀ hp₀
  have hlo := (isLittleO_log_rpow_rpow_atTop M one_pos).comp_tendsto tendsto_natCast_atTop_atTop
  obtain ⟨n₂, hn₂⟩ := (hlo.bound one_pos).exists_forall_of_atTop
  refine ⟨max n₁ n₂, fun p hp hp1 n hn s₀ y hy ↦ ?_⟩
  by_cases hdy : s₀.distNat s₀.posNat y ≤ n
  · let S : Set (Fin (n + 1) → ℕ) := {f | ∃ i : Fin (n + 1), (Real.log (n : ℝ)) ^ M ≤ (f i : ℝ)}
    have heq : ∀ s : BGRWState,
        {ω : ℕ → BGRWState | ∃ m ≤ n, (Real.log (n : ℝ)) ^ M ≤
          ((ω m).distNat (ω m).posNat y : ℝ)} =
        (fun ω (i : Fin (n + 1)) ↦ (ω i.1).distNat (ω i.1).posNat y) ⁻¹' S := fun _ ↦ by
      ext ω; simp [S, Fin.exists_iff]
    have hlaw := bgrwStateLaw_eq_truncateToFiniteBall p le_rfl s₀ hy hdy S
    rw [heq s₀, Measure.real, hlaw, ← Measure.real, ← heq (truncateToFiniteBall s₀ n)]
    let yb : s₀.graph.closedBallSet s₀.pos n := ⟨⟨y, hy⟩, by
      rw [mem_closedBallSet, ← (s₀.isTree.connected s₀.pos ⟨y, hy⟩).coe_dist_eq_edist,
        Nat.cast_le, ← s₀.distNat_coe s₀.pos ⟨y, hy⟩, ← BGRWState.posNat_def]
      exact hdy⟩
    have hy_tr : y ∈ (truncateToFiniteBall s₀ n).verts := by
      have hmem := (truncateToFiniteBallClosedBallIso s₀ n yb).1.2
      rwa [truncateToFiniteBallClosedBallIso_val] at hmem
    exact hn₁ p hp hp1 n (le_of_max_le_left hn) (truncateToFiniteBall s₀ n)
      (isFiniteBGRW_truncateToFiniteBall s₀ n) y hy_tr
  · have hlog_le : (Real.log (n : ℝ)) ^ M ≤ (n : ℝ) := by
      have h := hn₂ n (le_of_max_le_right hn)
      dsimp only [Function.comp_def] at h
      rwa [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        one_mul, Real.rpow_one] at h
    have hae : ({ω : ℕ → BGRWState | ∃ m ≤ n,
        (Real.log (n : ℝ)) ^ M ≤ ((ω m).distNat (ω m).posNat y : ℝ)} : Set (ℕ → BGRWState)) =ᵐ[
        bgrwStateLaw s₀ p] univ := by
      filter_upwards [bgrwStateLaw_ae_zero s₀ p] with ω h0
      simp only [mem_univ, iff_true]
      exact ⟨0, Nat.zero_le n, h0 ▸ hlog_le.trans (by exact_mod_cast (not_le.mp hdy).le)⟩
    rw [measureReal_congr hae, probReal_univ]; linarith [Real.exp_pos (-(n : ℝ) ^ ((1 : ℝ) / 4))]

/-- **Lemma 3.1** (`\label{lem:stretchdistance}`, general locally finite trees): for any `M > 0`
and `0 < p ≤ 1`, there exists `n₀` such that for all `n ≥ n₀`, every locally finite BGRW state
`s₀`, and every `y ∈ s₀.verts`,
`ℙ(∃ m ≤ n, (log n) ^ M ≤ dist(X_m, y)) ≥ 1 - exp (-n ^ (1 / 4))`. -/
theorem exists_stretch_distance {M p : ℝ} (hM : 0 < M) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s₀ : BGRWState, ∀ y ∈ s₀.verts,
      1 - Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 4)) ≤ (bgrwStateLaw s₀ p).real
        {ω | ∃ m ≤ n, (Real.log (n : ℝ)) ^ M ≤ ((ω m).distNat (ω m).posNat y : ℝ)} :=
  let ⟨n₀, hn₀⟩ := exists_stretch_distance_uniform hM hp0
  ⟨n₀, hn₀ p le_rfl hp1⟩

/-- Verbatim **Claim 3.1** (`\label{claim:growby1}`): assuming `1 / 2 ≤ M` and `IsAdmissible M`,
for every `0 < p ≤ 1` there exists `n₁` such that for all `n ≥ n₁`, every finite BGRW state `s`,
and every `y ∈ s.verts` with `(log n) ^ M ≤ dist(x, y)`,
`ℙ(∃ t ≤ n, dist(X_t, y) = dist(x, y) + 1) ≥ 1 - 2 * (log log n) ^ 2 / log n`. -/
theorem claim_growby1 {M : ℝ} (hM_ge : 1 / 2 ≤ M) (hM : IsAdmissible M) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ s : BGRWState, IsFiniteBGRW s →
      ∀ y ∈ s.verts, (Real.log (n : ℝ)) ^ M ≤ (s.distNat s.posNat y : ℝ) →
        1 - 2 * (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ) ≤
          (bgrwStateLaw s p).real
            {ω | ∃ t ≤ n, (ω t).distNat (ω t).posNat y = s.distNat s.posNat y + 1} := by
  have h1 : IsAdmissible 1 :=
    (isAdmissible_add_one_half hM_ge hM).mono one_pos (by linarith)
  have h2 : IsAdmissible 2 :=
    (isAdmissible_add_one_half (by norm_num)
      (isAdmissible_add_one_half (by norm_num) h1)).mono two_pos (by norm_num)
  obtain ⟨nc, hnc⟩ := exists_distNat_eq_add_one_ge_pow (by norm_num : (1 : ℝ) / 2 ≤ 1) h1 hp0 hp1
  obtain ⟨na, hna⟩ := (isAdmissible_iff.mp h2).2 p hp0 hp1
  have hlu_top :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨ne, hne⟩ := ((hlu_top.eventually_ge_atTop 1).and
    (eventually_exp_neg_rpow_le 1 (by norm_num : (0 : ℝ) < 1 / 4) one_pos)).exists_forall_of_atTop
  refine ⟨max (max nc na) (max ne 3), fun n hn s hs y hy hdist ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
  have hu1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn3
  rcases le_or_gt 1 M with hM1 | _
  · have hd1 : (Real.log (n : ℝ)) ^ (1 : ℝ) ≤ (s.distNat s.posNat y : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hu1 hM1).trans hdist
    have h := hnc n (le_trans (le_max_left _ _) (le_of_max_le_left hn)) s hs y hy hd1
    rwa [Real.rpow_one] at h
  · by_cases hd_ge : Real.log (n : ℝ) ≤ (s.distNat s.posNat y : ℝ)
    · have h := hnc n (le_trans (le_max_left _ _) (le_of_max_le_left hn)) s hs y hy
        (by rwa [Real.rpow_one])
      rwa [Real.rpow_one] at h
    · have hae_ivt : ∀ᵐ ω ∂bgrwStateLaw s p,
          (∃ m ≤ n, (Real.log (n : ℝ)) ^ (2 : ℝ) ≤ ((ω m).distNat (ω m).posNat y : ℝ)) →
            ∃ t ≤ n, (ω t).distNat (ω t).posNat y = s.distNat s.posNat y + 1 := by
        filter_upwards [bgrwStateLaw_ae_zero s p, ae_bgrwStateLaw_abs_distNat_sub_le_one s p hy]
          with ω h0 habs ⟨m, hmn, hm2⟩
        have hlt_m : s.distNat s.posNat y < (ω m).distNat (ω m).posNat y := by
          have hsq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ (2 : ℝ) := by
            simpa using Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num : (1 : ℝ) ≤ 2)
          exact_mod_cast (not_le.mp hd_ge).trans_le (hsq.trans hm2)
        have hivt : ∀ r : ℕ, s.distNat s.posNat y < (ω r).distNat (ω r).posNat y →
            ∃ t ≤ r, (ω t).distNat (ω t).posNat y = s.distNat s.posNat y + 1 := fun r ↦ by
          induction r with
          | zero => intro hlt; rw [h0] at hlt; exact absurd hlt (lt_irrefl _)
          | succ r ih =>
            intro hlt
            by_cases hprev : s.distNat s.posNat y < (ω r).distNat (ω r).posNat y
            · obtain ⟨t, htr, ht⟩ := ih hprev; exact ⟨t, Nat.le_succ_of_le htr, ht⟩
            · have hstep := habs r; rw [abs_le] at hstep
              exact ⟨r + 1, le_rfl, by omega⟩
        obtain ⟨t, htm, ht⟩ := hivt m hlt_m
        exact ⟨t, htm.trans hmn, ht⟩
      let GoalSet : Set (ℕ → BGRWState) :=
        {ω | ∃ t ≤ n, (ω t).distNat (ω t).posNat y = s.distNat s.posNat y + 1}
      have hprob := (hna n (le_trans (le_max_right _ _) (le_of_max_le_left hn)) s hs y hy).trans
        (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (t := GoalSet) hae_ivt))
      rw [← Measure.real] at hprob
      obtain ⟨hll1, hexp⟩ := hne n (le_trans (le_max_left _ _) (le_of_max_le_right hn))
      dsimp only [Function.comp_def] at hll1
      have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hexp_le : Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 4)) ≤
          2 * (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ) := by
        calc Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 4)) ≤ 1 / (1 * (n : ℝ) ^ (1 : ℝ)) := hexp
          _ = 1 / (n : ℝ) := by rw [one_mul, Real.rpow_one]
          _ ≤ 1 / Real.log (n : ℝ) := one_div_le_one_div_of_le (by linarith) hlog_le_n
          _ ≤ 2 * (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ) :=
              div_le_div_of_nonneg_right (by nlinarith) (by linarith)
      dsimp only [GoalSet] at hprob
      linarith

end StretchDistance

end Papers.arxiv_1709_10506
