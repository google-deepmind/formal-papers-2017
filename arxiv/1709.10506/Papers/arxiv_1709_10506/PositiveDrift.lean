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

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_1709_10506.BackboneCoupling
public import Papers.arxiv_1709_10506.StretchDistance

import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Positive Drift, Biased Random Walk Coupling, and Transience (Section 5.1)

Formalizes (under standard Lean axioms) Section 5.1 of Figueiredo, Iacobelli, Oliveira, Reed,
and Ribeiro (`arXiv:1709.10506`, `positivedrift.tex`, lines 1–144): stopping times
`driftStopTime` (`σ^{(r)}_k`), **Claim 5.1** (`\label{claim:q}`), **Lemma 5.1**
(`\label{lema:couplingsk}`), and **Proposition 5.12** (`\label{prop:liminf}`).

## Source correspondence
- `positivedrift.tex` (`arXiv:1709.10506`, §5.1):
  - Stopping times `σ^{(r)}_k` (lines 12–26): `driftMaxStep`, `DriftStopCond`, `driftStep`,
    `driftStopTime`.
  - Claim 5.1 (`\label{claim:q}`, lines 35–61): `exists_driftSuccProb_gt_uniform`,
    `exists_driftSuccProb_gt`, `exists_driftStopTime_succ_gt_uniform`,
    `exists_driftStopTime_succ_gt`.
  - Lemma 5.1 (`\label{lema:couplingsk}`, lines 27–107): `coupledBGRWSRWLaw`, `srwIncrement`,
    `coupledSRW`, `coupledBGRWSRWLaw_map_srwIncrement`, `exists_coupled_biased_srw_uniform`,
    `exists_coupled_biased_srw`.
  - Proposition 5.12 (`\label{prop:liminf}`, lines 109–144):
    `exists_liminf_distNat_div_ge_uniform`, `exists_liminf_distNat_div_ge`,
    `ae_tendsto_distNat_atTop`.
-/

public section

namespace Papers.arxiv_1709_10506

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Multi-scale stopping times `σ^{(r)}_k` (`driftStopTime`) -/

section DriftStopTime

/-- Deterministic block horizon `⌊e^{√r}⌋₊` for stopping condition (3). -/
noncomputable def driftMaxStep (r : ℕ) : ℕ := ⌊Real.exp (Real.sqrt (r : ℝ))⌋₊

theorem driftMaxStep_def (r : ℕ) : driftMaxStep r = ⌊Real.exp (Real.sqrt (r : ℝ))⌋₊ := by rfl
theorem one_le_driftMaxStep (r : ℕ) : 1 ≤ driftMaxStep r := Nat.le_floor (by simp)
theorem cast_driftMaxStep_le (r : ℕ) : (driftMaxStep r : ℝ) ≤ Real.exp (Real.sqrt (r : ℝ)) :=
  Nat.floor_le (Real.exp_pos _).le

/-- Stopping conditions (1)–(3) after `t ≥ 1` steps starting from time `m` along `ω`. -/
def DriftStopCond (r root : ℕ) (ω : ℕ → BGRWState) (m t : ℕ) : Prop :=
  let d₀ := (ω m).distNat (ω m).posNat root
  let dt := (ω (m + t)).distNat (ω (m + t)).posNat root
  1 ≤ t ∧ (dt = d₀ + r ∨ (r ≤ d₀ ∧ dt + r = d₀) ∨ t = driftMaxStep r)

theorem driftStopCond_def (r root : ℕ) (ω : ℕ → BGRWState) (m t : ℕ) :
    DriftStopCond r root ω m t ↔ 1 ≤ t ∧
      ((ω (m + t)).distNat (ω (m + t)).posNat root = (ω m).distNat (ω m).posNat root + r ∨
        (r ≤ (ω m).distNat (ω m).posNat root ∧
          (ω (m + t)).distNat (ω (m + t)).posNat root + r = (ω m).distNat (ω m).posNat root) ∨
        t = driftMaxStep r) := Iff.rfl

theorem driftStopCond_driftMaxStep (r root : ℕ) (ω : ℕ → BGRWState) (m : ℕ) :
    DriftStopCond r root ω m (driftMaxStep r) := ⟨one_le_driftMaxStep r, Or.inr (Or.inr rfl)⟩

/-- Increment `σ_{k+1} - σ_k` when `σ_k = m`: first `t ≥ 1` where `DriftStopCond` holds. -/
noncomputable def driftStep (r root : ℕ) (ω : ℕ → BGRWState) (m : ℕ) : ℕ :=
  @Nat.find (DriftStopCond r root ω m) (Classical.decPred _)
    ⟨driftMaxStep r, driftStopCond_driftMaxStep r root ω m⟩

theorem driftStep_spec (r root : ℕ) (ω : ℕ → BGRWState) (m : ℕ) :
    DriftStopCond r root ω m (driftStep r root ω m) :=
  @Nat.find_spec (DriftStopCond r root ω m) (Classical.decPred _) _

theorem driftStep_min {r root : ℕ} {ω : ℕ → BGRWState} {m t : ℕ}
    (ht : t < driftStep r root ω m) : ¬DriftStopCond r root ω m t :=
  @Nat.find_min (DriftStopCond r root ω m) (Classical.decPred _) _ t ht

theorem driftStep_le_of_cond {r root : ℕ} {ω : ℕ → BGRWState} {m t : ℕ}
    (ht : DriftStopCond r root ω m t) : driftStep r root ω m ≤ t :=
  @Nat.find_min' (DriftStopCond r root ω m) (Classical.decPred _) _ t ht

theorem one_le_driftStep (r root : ℕ) (ω : ℕ → BGRWState) (m : ℕ) : 1 ≤ driftStep r root ω m :=
  (driftStep_spec r root ω m).1

theorem driftStep_le_driftMaxStep (r root : ℕ) (ω : ℕ → BGRWState) (m : ℕ) :
    driftStep r root ω m ≤ driftMaxStep r :=
  driftStep_le_of_cond (driftStopCond_driftMaxStep r root ω m)

private lemma driftStep_shift (r root : ℕ) (ω : ℕ → BGRWState) (m : ℕ) :
    driftStep r root (fun s ↦ ω (m + s)) 0 = driftStep r root ω m := by
  have hsh : ∀ t, DriftStopCond r root (fun s ↦ ω (m + s)) 0 t ↔ DriftStopCond r root ω m t :=
    fun _ ↦ by simp only [DriftStopCond, Nat.zero_add, Nat.add_zero]
  exact le_antisymm (driftStep_le_of_cond ((hsh _).mpr (driftStep_spec r root ω m)))
    (driftStep_le_of_cond ((hsh _).mp (driftStep_spec r root (fun s ↦ ω (m + s)) 0)))

/-- Sequence of stopping times `σ^{(r)}_k` (`positivedrift.tex:20-25`). -/
noncomputable def driftStopTime (r root : ℕ) : ℕ → (ℕ → BGRWState) → ℕ
  | 0, _ => 0
  | k + 1, ω => driftStopTime r root k ω + driftStep r root ω (driftStopTime r root k ω)

@[simp] theorem driftStopTime_zero (r root : ℕ) (ω : ℕ → BGRWState) :
    driftStopTime r root 0 ω = 0 := by rfl

theorem driftStopTime_succ (r root k : ℕ) (ω : ℕ → BGRWState) : driftStopTime r root (k + 1) ω =
    driftStopTime r root k ω + driftStep r root ω (driftStopTime r root k ω) := by rfl

theorem driftStopTime_one (r root : ℕ) (ω : ℕ → BGRWState) :
    driftStopTime r root 1 ω = driftStep r root ω 0 := Nat.zero_add _

theorem driftStopTime_succ_eq_add_one_shift (r root k : ℕ) (ω : ℕ → BGRWState) :
    driftStopTime r root (k + 1) ω = driftStopTime r root k ω +
      driftStopTime r root 1 (fun s ↦ ω (driftStopTime r root k ω + s)) := by
  rw [driftStopTime_succ, driftStopTime_one, driftStep_shift]

theorem one_le_driftStopTime_sub (r root k : ℕ) (ω : ℕ → BGRWState) :
    1 ≤ driftStopTime r root (k + 1) ω - driftStopTime r root k ω := by
  rw [driftStopTime_succ, Nat.add_sub_cancel_left]; exact one_le_driftStep r root ω _

theorem driftStopTime_sub_le_driftMaxStep (r root k : ℕ) (ω : ℕ → BGRWState) :
    driftStopTime r root (k + 1) ω - driftStopTime r root k ω ≤ driftMaxStep r := by
  rw [driftStopTime_succ, Nat.add_sub_cancel_left]; exact driftStep_le_driftMaxStep r root ω _

theorem driftStopTime_strictMono (r root : ℕ) (ω : ℕ → BGRWState) :
    StrictMono (fun k ↦ driftStopTime r root k ω) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have := one_le_driftStep r root ω (driftStopTime r root k ω); rw [driftStopTime_succ]; omega

theorem driftStopTime_mono (r root : ℕ) (ω : ℕ → BGRWState) :
    Monotone (fun k ↦ driftStopTime r root k ω) := (driftStopTime_strictMono r root ω).monotone

theorem le_driftStopTime (r root k : ℕ) (ω : ℕ → BGRWState) : k ≤ driftStopTime r root k ω :=
  (driftStopTime_strictMono r root ω).id_le k

theorem driftStopTime_le_mul (r root k : ℕ) (ω : ℕ → BGRWState) :
    driftStopTime r root k ω ≤ driftMaxStep r * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := driftStep_le_driftMaxStep r root ω (driftStopTime r root k ω)
    rw [driftStopTime_succ, Nat.mul_succ]; omega

private lemma measurableSet_driftStopCond (r root m t n : ℕ) (hmt : m + t ≤ n) :
    MeasurableSet[bgrwFiltration n] {ω | DriftStopCond r root ω m t} := by
  have hm0 : Measurable[bgrwFiltration n] (fun ω : ℕ → BGRWState ↦
      (ω m).distNat (ω m).posNat root) := (measurable_distNat_posNat root).comp
    ((adapted_bgrwFiltration m).mono (bgrwFiltration.mono (by omega)) le_rfl)
  have hmt0 : Measurable[bgrwFiltration n] (fun ω : ℕ → BGRWState ↦
      (ω (m + t)).distNat (ω (m + t)).posNat root) := (measurable_distNat_posNat root).comp
    ((adapted_bgrwFiltration (m + t)).mono (bgrwFiltration.mono hmt) le_rfl)
  exact (hm0.prodMk hmt0) (MeasurableSet.of_discrete (s :=
    {p : ℕ × ℕ | 1 ≤ t ∧ (p.2 = p.1 + r ∨ (r ≤ p.1 ∧ p.2 + r = p.1) ∨ t = driftMaxStep r)}))

private lemma measurableSet_driftStep_eq (r root m t : ℕ) :
    MeasurableSet[bgrwFiltration (m + t)] {ω | driftStep r root ω m = t} := by
  by_cases ht1 : 1 ≤ t
  · rw [show {ω : ℕ → BGRWState | driftStep r root ω m = t} = {ω | DriftStopCond r root ω m t} ∩
        ⋂ s ∈ Finset.Ico 1 t, {ω | DriftStopCond r root ω m s}ᶜ by
      ext ω; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_Ico, mem_compl_iff]
      refine ⟨fun h ↦ ⟨h ▸ driftStep_spec r root ω m, fun s hs ↦ driftStep_min (h ▸ hs.2)⟩,
        fun ⟨hc, hno⟩ ↦ le_antisymm (driftStep_le_of_cond hc) ?_⟩
      by_contra! hlt; exact hno _ ⟨one_le_driftStep r root ω m, hlt⟩ (driftStep_spec r root ω m)]
    exact (measurableSet_driftStopCond r root m t (m + t) le_rfl).inter
      (Finset.measurableSet_biInter _ fun s hs ↦ (measurableSet_driftStopCond r root m s (m + t)
        (by have := (Finset.mem_Ico.mp hs).2; omega)).compl)
  · rw [show {ω : ℕ → BGRWState | driftStep r root ω m = t} = ∅ by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      have := one_le_driftStep r root ω m; omega]
    exact @MeasurableSet.empty _ (bgrwFiltration (m + t))

/-- Stopping-time measurability of `driftStopTime r root k` in `bgrwFiltration`. -/
theorem measurableSet_driftStopTime_eq (r root k : ℕ) :
    ∀ n : ℕ, MeasurableSet[bgrwFiltration n] {ω | driftStopTime r root k ω = n} := by
  induction k with
  | zero => intro n; by_cases hn : n = 0 <;> simp [hn]
  | succ k ih =>
    intro n
    rw [show {ω : ℕ → BGRWState | driftStopTime r root (k + 1) ω = n} = ⋃ m ∈ Finset.range n,
        {ω | driftStopTime r root k ω = m} ∩ {ω | driftStep r root ω m = n - m} by
      ext ω; simp only [driftStopTime_succ, mem_ofPred_eq, mem_iUnion, Finset.mem_range,
        mem_inter_iff, exists_prop]
      refine ⟨fun h ↦ ?_, fun ⟨m, _, hm, _⟩ ↦ by subst hm; omega⟩
      have := one_le_driftStep r root ω (driftStopTime r root k ω)
      exact ⟨driftStopTime r root k ω, by omega, rfl, by omega⟩]
    refine Finset.measurableSet_biUnion _ fun m hm ↦ ?_
    have hmn : m < n := Finset.mem_range.mp hm
    have hs2 := measurableSet_driftStep_eq r root m (n - m)
    rw [Nat.add_sub_of_le hmn.le] at hs2
    exact (bgrwFiltration.mono hmn.le _ (ih m)).inter hs2

@[fun_prop] theorem measurable_driftStopTime (r root k : ℕ) :
    Measurable (driftStopTime r root k) :=
  measurable_to_countable' fun n ↦
    bgrwFiltration.le n _ (measurableSet_driftStopTime_eq r root k n)

/-- Strict distance excursion bound `< r` strictly before `σ_{k+1}` along step-1-Lipschitz
paths. -/
theorem abs_distNat_sub_lt_of_lt_driftStopTime {r root k : ℕ} (hr : 1 ≤ r) {ω : ℕ → BGRWState}
    (hlip : ∀ t : ℕ, |((ω (t + 1)).distNat (ω (t + 1)).posNat root : ℤ) -
      ((ω t).distNat (ω t).posNat root : ℤ)| ≤ 1)
    {t : ℕ} (hge : driftStopTime r root k ω ≤ t) (hlt : t < driftStopTime r root (k + 1) ω) :
    |((ω t).distNat (ω t).posNat root : ℤ) -
      ((ω (driftStopTime r root k ω)).distNat (ω (driftStopTime r root k ω)).posNat root : ℤ)| <
        (r : ℤ) := by
  have hs_lt : t - driftStopTime r root k ω < driftStep r root ω (driftStopTime r root k ω) := by
    rw [driftStopTime_succ] at hlt; omega
  suffices hall : ∀ (m s : ℕ), s < driftStep r root ω m →
      |((ω (m + s)).distNat (ω (m + s)).posNat root : ℤ) -
        ((ω m).distNat (ω m).posNat root : ℤ)| < (r : ℤ) from
    Nat.add_sub_of_le hge ▸ hall (driftStopTime r root k ω) _ hs_lt
  intro m s; induction s with
  | zero => intro _; simp; omega
  | succ s ih =>
    intro hs1
    have ihs := ih (Nat.lt_of_succ_lt hs1); have hstep := hlip (m + s)
    have hadd : m + (s + 1) = m + s + 1 := by omega
    rw [hadd]
    have hle : |((ω (m + s + 1)).distNat (ω (m + s + 1)).posNat root : ℤ) -
        ((ω m).distNat (ω m).posNat root : ℤ)| ≤ (r : ℤ) := by
      rw [abs_lt] at ihs; rw [abs_le] at hstep ⊢; omega
    rcases lt_or_eq_of_le hle with hlt' | heq
    · exact hlt'
    · exfalso; apply driftStep_min hs1; rw [driftStopCond_def, hadd]; refine ⟨by omega, ?_⟩
      rcases abs_eq (by positivity : (0 : ℤ) ≤ r) |>.mp heq with _ | _
      exacts [Or.inl (by omega), Or.inr (Or.inl ⟨by omega, by omega⟩)]

/-- Distance excursion bound `≤ r` on `[σ_k, σ_{k+1}]` along step-1-Lipschitz paths. -/
theorem abs_distNat_sub_le_of_mem_driftBlock {r root k : ℕ} (hr : 1 ≤ r) {ω : ℕ → BGRWState}
    (hlip : ∀ t : ℕ, |((ω (t + 1)).distNat (ω (t + 1)).posNat root : ℤ) -
      ((ω t).distNat (ω t).posNat root : ℤ)| ≤ 1)
    {t : ℕ} (hge : driftStopTime r root k ω ≤ t) (hle : t ≤ driftStopTime r root (k + 1) ω) :
    |((ω t).distNat (ω t).posNat root : ℤ) -
      ((ω (driftStopTime r root k ω)).distNat (ω (driftStopTime r root k ω)).posNat root : ℤ)| ≤
        (r : ℤ) := by
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact (abs_distNat_sub_lt_of_lt_driftStopTime hr hlip hge hlt).le
  · have hΔ1 := one_le_driftStep r root ω (driftStopTime r root k ω)
    have hprev := abs_distNat_sub_lt_of_lt_driftStopTime (k := k) hr hlip
      (t := driftStopTime r root k ω + (driftStep r root ω (driftStopTime r root k ω) - 1))
      (by omega) (by rw [driftStopTime_succ]; omega)
    have hstep := hlip
      (driftStopTime r root k ω + (driftStep r root ω (driftStopTime r root k ω) - 1))
    rw [driftStopTime_succ, show driftStopTime r root k ω +
        driftStep r root ω (driftStopTime r root k ω) =
        driftStopTime r root k ω +
          (driftStep r root ω (driftStopTime r root k ω) - 1) + 1 by omega]
    rw [abs_lt] at hprev; rw [abs_le] at hstep ⊢; omega

/-- If `(ω t).distNat (ω t).posNat root = 0` for some `t ∈ (σ_k, σ_{k+1}]` along a
step-1-Lipschitz path and `(r : ℤ) * S_j ≤ dist(X_{σ_j}, root)` with `S_{k+1} ≤ S_k + 1`, then
`S_{k+1} ≤ 1`. -/
theorem driftBlock_zero_imp_le_one {r root k : ℕ} (hr : 1 ≤ r) {ω : ℕ → BGRWState}
    (hlip : ∀ t : ℕ, |((ω (t + 1)).distNat (ω (t + 1)).posNat root : ℤ) -
      ((ω t).distNat (ω t).posNat root : ℤ)| ≤ 1)
    {sPrev sCurr : ℤ}
    (hdomPrev : (r : ℤ) * sPrev ≤
      ((ω (driftStopTime r root k ω)).distNat (ω (driftStopTime r root k ω)).posNat root : ℤ))
    (hdomCurr : (r : ℤ) * sCurr ≤
      ((ω (driftStopTime r root (k + 1) ω)).distNat
        (ω (driftStopTime r root (k + 1) ω)).posNat root : ℤ))
    (hinc : sCurr ≤ sPrev + 1)
    {t : ℕ} (ht_gt : driftStopTime r root k ω < t) (ht_le : t ≤ driftStopTime r root (k + 1) ω)
    (ht0 : (ω t).distNat (ω t).posNat root = 0) : sCurr ≤ 1 := by
  have hex := abs_distNat_sub_le_of_mem_driftBlock hr hlip ht_gt.le ht_le; rw [ht0] at hex
  have hd₀_le : (ω (driftStopTime r root k ω)).distNat
      (ω (driftStopTime r root k ω)).posNat root ≤ r := by rw [abs_le] at hex; omega
  rcases lt_or_eq_of_le hd₀_le with hd₀_lt | hd₀_eq
  · by_contra! hs_gt
    have : (r : ℤ) * 1 ≤ (r : ℤ) * sPrev := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    omega
  · have hle_step : driftStep r root ω (driftStopTime r root k ω) ≤
        t - driftStopTime r root k ω := driftStep_le_of_cond <| by
      rw [driftStopCond_def, Nat.add_sub_of_le ht_gt.le, ht0]
      exact ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
    have ht_eq : t = driftStopTime r root (k + 1) ω := by
      rw [driftStopTime_succ] at ht_le ⊢; omega
    rw [← ht_eq, ht0] at hdomCurr; by_contra! hs_gt
    have : (r : ℤ) * 2 ≤ (r : ℤ) * sCurr := mul_le_mul_of_nonneg_left hs_gt (by positivity)
    omega

end DriftStopTime

/-! ### 2. Claim 5.1: uniform lower bound on `+r` block increments (`\label{claim:q}`) -/

section Claim51

private lemma measurable_stopped_bgrwState {τ : (ℕ → BGRWState) → ℕ}
    (hτ : ∀ n : ℕ, MeasurableSet[bgrwFiltration n] {ω | τ ω = n}) :
    Measurable[natStoppedSigma τ hτ] (fun ω ↦ ω (τ ω)) := by
  intro E hE; rw [measurableSet_natStoppedSigma_iff]; intro n
  rw [show ((fun ω : ℕ → BGRWState ↦ ω (τ ω)) ⁻¹' E) ∩ {ω | τ ω = n} =
      ((fun ω ↦ ω n) ⁻¹' E) ∩ {ω | τ ω = n} by
    ext ω; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    exact ⟨fun ⟨h, hn⟩ ↦ ⟨hn ▸ h, hn⟩, fun ⟨h, hn⟩ ↦ ⟨hn.symm ▸ h, hn⟩⟩]
  exact ((adapted_bgrwFiltration n) hE).inter (hτ n)

private lemma measurable_eval_driftStopTime (r root k : ℕ) :
    Measurable (fun ω : ℕ → BGRWState ↦ ω (driftStopTime r root k ω)) :=
  (measurable_stopped_bgrwState (measurableSet_driftStopTime_eq r root k)).mono
    (natStoppedSigma_le _) le_rfl

/-- Event that stopping time `σ^{(r)}_1` stops via condition (1): `d_1 = d_0 + r`. -/
def driftSuccEvent (r root : ℕ) : Set (ℕ → BGRWState) :=
  {η | (η (driftStopTime r root 1 η)).distNat (η (driftStopTime r root 1 η)).posNat root =
    (η 0).distNat (η 0).posNat root + r}

theorem mem_driftSuccEvent_iff {r root : ℕ} {η : ℕ → BGRWState} : η ∈ driftSuccEvent r root ↔
    (η (driftStopTime r root 1 η)).distNat (η (driftStopTime r root 1 η)).posNat root =
      (η 0).distNat (η 0).posNat root + r := Iff.rfl

theorem measurableSet_driftSuccEvent (r root : ℕ) : MeasurableSet (driftSuccEvent r root) :=
  (((measurable_distNat_posNat root).comp (measurable_eval_driftStopTime r root 1)).prodMk
    ((measurable_distNat_posNat root).comp (measurable_pi_apply 0)))
    (MeasurableSet.of_discrete (s := {p : ℕ × ℕ | p.1 = p.2 + r}))

private lemma shift_mem_driftSuccEvent_iff (r root k : ℕ) (ω : ℕ → BGRWState) :
    (fun s ↦ ω (driftStopTime r root k ω + s)) ∈ driftSuccEvent r root ↔
      (ω (driftStopTime r root (k + 1) ω)).distNat
        (ω (driftStopTime r root (k + 1) ω)).posNat root =
      (ω (driftStopTime r root k ω)).distNat (ω (driftStopTime r root k ω)).posNat root + r := by
  simp only [driftSuccEvent, mem_ofPred_eq, Nat.add_zero, ← driftStopTime_succ_eq_add_one_shift]

private lemma measurableSet_shift_driftSuccEvent_stopped {r root j m : ℕ} (hjm : j < m) :
    MeasurableSet[natStoppedSigma (driftStopTime r root m)
      (measurableSet_driftStopTime_eq r root m)]
      {ω : ℕ → BGRWState |
        (fun s ↦ ω (driftStopTime r root j ω + s)) ∈ driftSuccEvent r root} := by
  let m₁ := natStoppedSigma (driftStopTime r root m) (measurableSet_driftStopTime_eq r root m)
  have hm_j : Measurable[m₁] (fun ω ↦ ω (driftStopTime r root j ω)) :=
    (measurable_stopped_bgrwState (measurableSet_driftStopTime_eq r root j)).mono
      (natStoppedSigma_mono _ _ fun ω ↦ driftStopTime_mono r root ω hjm.le) le_rfl
  have hm_j1 : Measurable[m₁] (fun ω ↦ ω (driftStopTime r root (j + 1) ω)) :=
    (measurable_stopped_bgrwState (measurableSet_driftStopTime_eq r root (j + 1))).mono
      (natStoppedSigma_mono _ _ fun ω ↦ driftStopTime_mono r root ω hjm) le_rfl
  simp_rw [shift_mem_driftSuccEvent_iff]
  exact (((measurable_distNat_posNat root).comp hm_j1).prodMk
    ((measurable_distNat_posNat root).comp hm_j))
    (MeasurableSet.of_discrete (s := {q : ℕ × ℕ | q.1 = q.2 + r}))

private lemma measurableSet_shift_driftSuccEvent (r root j : ℕ) :
    MeasurableSet {ω : ℕ → BGRWState |
      (fun s ↦ ω (driftStopTime r root j ω + s)) ∈ driftSuccEvent r root} :=
  natStoppedSigma_le (measurableSet_driftStopTime_eq r root (j + 1)) _
    (measurableSet_shift_driftSuccEvent_stopped (Nat.lt_succ_self j))

/-- One-block success probability `Q(s) = ℙ_{s, p}(Δ d_1 = r)`. -/
noncomputable def driftSuccProb (r root : ℕ) (p : ℝ) (s : BGRWState) : ℝ :=
  (bgrwStateLaw s p).real (driftSuccEvent r root)

theorem driftSuccProb_def (r root : ℕ) (p : ℝ) (s : BGRWState) :
    driftSuccProb r root p s = (bgrwStateLaw s p).real (driftSuccEvent r root) := by rfl

@[fun_prop] theorem measurable_driftSuccProb (r root : ℕ) (p : ℝ) :
    Measurable (driftSuccProb r root p) := by
  have heq : (fun s ↦ bgrwStateLaw s p (driftSuccEvent r root)) =
      fun s ↦ (bgrwKernel p).markovChainKernel s (driftSuccEvent r root) :=
    funext fun s ↦ by simp [bgrwStateLaw_def, bgrwLaw_def]
  exact ENNReal.measurable_toReal.comp
    (heq ▸ Kernel.measurable_coe _ (measurableSet_driftSuccEvent r root))

theorem driftSuccProb_nonneg (r root : ℕ) (p : ℝ) (s : BGRWState) :
    0 ≤ driftSuccProb r root p s := measureReal_nonneg

theorem driftSuccProb_le_one (r root : ℕ) (p : ℝ) (s : BGRWState) :
    driftSuccProb r root p s ≤ 1 :=
  (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one

private def PathCutGood {ℓ : ℕ} (v : Fin (ℓ + 1) → ℕ) (s : BGRWState) : Prop :=
  IsTreePath s v ∧ pathProj s v s.posNat = Fin.last ℓ

private lemma measurableSet_pathCutGood {ℓ : ℕ} {v : Fin (ℓ + 1) → ℕ}
    (hv_inj : Function.Injective v) : MeasurableSet {s' : BGRWState | PathCutGood v s'} := by
  have hm_path : MeasurableSet {s' : BGRWState | IsTreePath s' v} := by
    rw [show {s' : BGRWState | IsTreePath s' v} = (⋂ j : Fin (ℓ + 1), {s' | v j ∈ s'.verts}) ∩
        ⋂ j : Fin ℓ, {s' | s'.adjNat (v j.castSucc) (v j.succ)} by
      ext s'; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun h ↦ ⟨h.mem, h.adj⟩, fun ⟨hm, ha⟩ ↦ ⟨hm, hv_inj, ha⟩⟩]
    exact (MeasurableSet.iInter fun j ↦ measurableSet_mem_verts (v j)).inter
      (MeasurableSet.iInter fun _ ↦ measurableSet_adjNat _ _)
  rw [show {s' : BGRWState | PathCutGood v s'} = {s' | IsTreePath s' v} ∩
      ⋂ j : Fin (ℓ + 1), {s' | s'.distNat s'.posNat (v j) =
        s'.distNat s'.posNat (v (Fin.last ℓ)) + (ℓ - j.1)} by
    ext s'; simp only [PathCutGood, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    refine ⟨fun ⟨ht, hp⟩ ↦ ⟨ht, fun j ↦ ?_⟩, fun ⟨ht, hd⟩ ↦ ⟨ht, ?_⟩⟩
    · have h := (pathProj_eq_iff ht s'.posNat_mem_verts).mp hp j
      rwa [Fin.val_last, show max (ℓ - j.1) (j.1 - ℓ) = ℓ - j.1 by
        have := Nat.lt_succ_iff.mp j.2; omega] at h
    · rw [pathProj_eq_iff ht s'.posNat_mem_verts]; intro j
      rw [Fin.val_last, show max (ℓ - j.1) (j.1 - ℓ) = ℓ - j.1 by
        have := Nat.lt_succ_iff.mp j.2; omega]; exact hd j]
  exact hm_path.inter (.iInter fun j ↦
    ((measurable_distNat_posNat (v j)).prodMk (measurable_distNat_posNat (v (Fin.last ℓ))))
      (MeasurableSet.of_discrete (s := {q : ℕ × ℕ | q.1 = q.2 + (ℓ - j.1)})))

private lemma bgrwKernel_not_pathCutGood {ℓ : ℕ} (v : Fin (ℓ + 1) → ℕ) (p : ℝ) (s : BGRWState)
    (hgood : PathCutGood v s) (hne : s.posNat ≠ v (Fin.last ℓ)) :
    bgrwKernel p s {s' | PathCutGood v s'}ᶜ = 0 := by
  rcases hgood with ⟨hv, hproj⟩
  have hnot_im : s.posNat ∉ Set.range v := fun ⟨j, hj⟩ ↦
    hne ((by rw [← hproj, ← hj, pathProj_apply_path hv j] : j = Fin.last ℓ) ▸ hj).symm
  have hstep_leaf : ∀ w ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
      PathCutGood v (s.addLeafAtPos.jumpTo w) := fun w hw ↦ by
    have hadj := s.addLeafAtPos.mem_neighborFinsetNat.mp hw
    refine ⟨hv.addLeafAtPos.jumpTo w, ?_⟩
    rw [s.addLeafAtPos.posNat_jumpTo_of_mem (s.addLeafAtPos.adjNat_mem_right hadj),
      pathProj_jumpTo]
    exact (pathProj_eq_of_adjNat_not_mem_range hv.addLeafAtPos hnot_im hadj).trans
      ((pathProj_addLeafAtPos_of_mem hv s.posNat_mem_verts).trans hproj)
  have hstep_stay : ∀ w ∈ s.neighborFinsetNat s.posNat, PathCutGood v (s.jumpTo w) :=
    fun w hw ↦ by
    have hadj := s.mem_neighborFinsetNat.mp hw
    refine ⟨hv.jumpTo w, ?_⟩
    rw [s.posNat_jumpTo_of_mem (s.adjNat_mem_right hadj), pathProj_jumpTo]
    exact (pathProj_eq_of_adjNat_not_mem_range hv hnot_im hadj).trans hproj
  rw [← lintegral_indicator_one (measurableSet_pathCutGood hv.inj).compl, lintegral_bgrwKernel,
    Finset.sum_eq_zero fun w hw ↦ by simp [hstep_leaf w hw], zero_add]
  split_ifs
  · simp [show PathCutGood v s from ⟨hv, hproj⟩]
  · exact Finset.sum_eq_zero fun w hw ↦ by simp [hstep_stay w hw]

private lemma ae_distNat_eq_add_before_hit {ℓ : ℕ} (s : BGRWState) (p : ℝ)
    (v : Fin (ℓ + 1) → ℕ) (hv : IsTreePath s v) (hproj : pathProj s v s.posNat = Fin.last ℓ)
    (hne0 : s.posNat ≠ v (Fin.last ℓ)) :
    ∀ᵐ η ∂bgrwStateLaw s p, ∀ m : ℕ,
      (∀ t : ℕ, 1 ≤ t → t < m → (η t).posNat ≠ v (Fin.last ℓ)) →
        (η m).distNat (η m).posNat (v 0) = (η m).distNat (η m).posNat (v (Fin.last ℓ)) + ℓ := by
  have hm_good := measurableSet_pathCutGood hv.inj
  have hstep_ae : ∀ t : ℕ, ∀ᵐ η ∂bgrwStateLaw s p,
      PathCutGood v (η t) ∧ (η t).posNat ≠ v (Fin.last ℓ) →
        PathCutGood v (η (t + 1)) := fun t ↦ by
    let A : Set (ℕ → BGRWState) := {η | PathCutGood v (η t)} ∩ {η | (η t).posNat ≠ v (Fin.last ℓ)}
    have hne_m : MeasurableSet {s' : BGRWState | s'.posNat ≠ v (Fin.last ℓ)} :=
      (measurable_posNat (measurableSet_singleton _)).compl
    have hA : MeasurableSet[bgrwFiltration t] A :=
      (hm_good.preimage (adapted_bgrwFiltration t)).inter
        (hne_m.preimage (adapted_bgrwFiltration t))
    rw [ae_iff, show {η : ℕ → BGRWState |
        ¬(PathCutGood v (η t) ∧ (η t).posNat ≠ v (Fin.last ℓ) → PathCutGood v (η (t + 1)))} =
        A ∩ (fun η ↦ η (t + 1)) ⁻¹' {s' | PathCutGood v s'}ᶜ by
          ext η; simp [A, not_imp, and_assoc],
      bgrwStateLaw_def, bgrwLaw_inter_eval_succ (Measure.dirac s) p t hA hm_good.compl]
    exact (setLIntegral_congr_fun (bgrwFiltration.le t _ hA) fun η hη ↦
      bgrwKernel_not_pathCutGood v p (η t) hη.1 hη.2).trans lintegral_zero
  filter_upwards [bgrwStateLaw_ae_zero s p, ae_all_iff.mpr hstep_ae] with η h0 hstep m hno
  have hgood_m : PathCutGood v (η m) := by
    induction m with
    | zero => exact h0.symm ▸ ⟨hv, hproj⟩
    | succ k ih =>
      refine hstep k ⟨ih fun t ht1 htk ↦ hno t ht1 (Nat.lt_succ_of_lt htk), ?_⟩
      rcases k with _ | k'; exacts [h0.symm ▸ hne0, hno (k' + 1) (by omega) (by omega)]
  have hd := distNat_eq_add_pathProj hgood_m.1 (η m).posNat_mem_verts 0
  rw [hgood_m.2, Fin.val_last, Fin.val_zero] at hd; simpa using hd

private lemma asymp_bounds_of_ge_64 {r : ℕ} (hr : 64 ≤ r) :
    2 * (r : ℝ) ≤ (Real.log (driftMaxStep r : ℝ)) ^ (5 : ℝ) ∧
      Real.exp (-(driftMaxStep r : ℝ) ^ ((1 : ℝ) / 4)) ≤ 4 / Real.sqrt (r : ℝ) := by
  have hr_r : (64 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsq8 : (8 : ℝ) ≤ Real.sqrt (r : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hexp_le_floor : Real.exp (Real.sqrt (r : ℝ) - 1) ≤ (driftMaxStep r : ℝ) := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hex1 : (1 : ℝ) ≤ Real.exp (Real.sqrt (r : ℝ) - 1) := by
      linarith [Real.add_one_le_exp (Real.sqrt (r : ℝ) - 1)]
    have h2 : Real.exp (Real.sqrt (r : ℝ) - 1) + 1 ≤ Real.exp (Real.sqrt (r : ℝ)) :=
      calc Real.exp (Real.sqrt (r : ℝ) - 1) + 1
        _ ≤ 2 * Real.exp (Real.sqrt (r : ℝ) - 1) := by linarith
        _ ≤ Real.exp 1 * Real.exp (Real.sqrt (r : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
        _ = Real.exp (Real.sqrt (r : ℝ)) := by rw [← Real.exp_add]; ring_nf
    rw [driftMaxStep_def]; linarith [Nat.lt_floor_add_one (Real.exp (Real.sqrt (r : ℝ)))]
  have hlog_ge : Real.sqrt (r : ℝ) / 2 ≤ Real.log (driftMaxStep r : ℝ) := by
    have := (Real.log_exp (Real.sqrt (r : ℝ) - 1)) ▸
      Real.log_le_log (Real.exp_pos _) hexp_le_floor
    linarith
  refine ⟨?_, ?_⟩
  · have h5 := pow_le_pow_left₀ (by linarith) hlog_ge 5
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hsq_eq := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (r : ℝ))
    refine (?_ : 2 * (r : ℝ) ≤ (Real.sqrt (r : ℝ) / 2) ^ (5 : ℕ)).trans h5
    rw [show (Real.sqrt (r : ℝ) / 2) ^ (5 : ℕ) = (Real.sqrt (r : ℝ) / 32) *
      ((Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ)) * (Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ))) by ring,
      hsq_eq]; nlinarith
  · have hrpow_ge : Real.sqrt (r : ℝ) / 4 ≤ (driftMaxStep r : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 := Real.rpow_le_rpow (Real.exp_pos _).le hexp_le_floor
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.exp_mul, show (Real.sqrt (r : ℝ) - 1) * (1 / 4) =
        (Real.sqrt (r : ℝ) - 1) / 4 by ring] at h1
      linarith [Real.add_one_le_exp ((Real.sqrt (r : ℝ) - 1) / 4)]
    refine (Real.exp_le_exp.mpr (by linarith :
      -(driftMaxStep r : ℝ) ^ ((1 : ℝ) / 4) ≤ -(Real.sqrt (r : ℝ) / 4))).trans ?_
    rw [Real.exp_neg, show 4 / Real.sqrt (r : ℝ) = (Real.sqrt (r : ℝ) / 4)⁻¹ by field_simp]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (Real.sqrt (r : ℝ) / 4)])

private lemma distNat_lt_of_stop_at_maxStep {r root : ℕ} (hr1 : 1 ≤ r) {s : BGRWState}
    {η : ℕ → BGRWState} (h0 : η 0 = s)
    (hlip : ∀ t : ℕ, |((η (t + 1)).distNat (η (t + 1)).posNat root : ℤ) -
      ((η t).distNat (η t).posNat root : ℤ)| ≤ 1)
    (hnot1 : η ∈ (driftSuccEvent r root)ᶜ) (hσ_eq : driftStopTime r root 1 η = driftMaxStep r)
    {m : ℕ} (hmn : m ≤ driftMaxStep r) :
    (η m).distNat (η m).posNat root < s.distNat s.posNat root + r := by
  rcases lt_or_eq_of_le hmn with hlt_n | rfl
  · have hex := abs_distNat_sub_lt_of_lt_driftStopTime hr1 hlip (k := 0)
      (Nat.zero_le m) (by simpa [hσ_eq] using hlt_n)
    simp only [driftStopTime_zero, h0] at hex; rw [abs_lt] at hex; omega
  · have hex := abs_distNat_sub_le_of_mem_driftBlock hr1 hlip (k := 0)
      (Nat.zero_le (driftMaxStep r)) (by simp [hσ_eq])
    simp only [driftStopTime_zero, h0] at hex; rw [abs_le] at hex
    have hne : (η (driftMaxStep r)).distNat (η (driftMaxStep r)).posNat root ≠
        s.distNat s.posNat root + r := fun he ↦ hnot1 (by simp [driftSuccEvent, hσ_eq, h0, he])
    omega

/-- **Claim 5.1 (`arXiv:1709.10506`, `\label{claim:q}`)**, uniform 1-block form. -/
theorem exists_driftSuccProb_gt_uniform {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1) :
    ∃ r₀ : ℕ, ∃ C : ℝ, 1 ≤ r₀ ∧ 0 < C ∧
      ∀ {r : ℕ}, r₀ ≤ r → ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 →
        ∀ (s : BGRWState) {root : ℕ}, root ∈ s.verts →
          1 - C / Real.sqrt (r : ℝ) < driftSuccProb r root p s := by
  obtain ⟨C₁, hC₁, heta⟩ := exists_bgrwStateLaw_etaHit_le_exp_sqrt_le_uniform hp₀ hp₁
  obtain ⟨n₀, hstr⟩ := exists_stretch_distance_uniform (show (0 : ℝ) < 5 by norm_num) hp₀
  refine ⟨max 64 (n₀ * n₀ + 1), C₁ + 5, by omega, by positivity,
    fun {r} hr {p} hp_ge hp1 s {root} hroot ↦ ?_⟩
  have hr64 : 64 ≤ r := le_trans (le_max_left _ _) hr
  have hr1 : 1 ≤ r := by omega
  have hsqrt_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hr1)
  have hn_ge : n₀ ≤ driftMaxStep r := by
    have hr_gt : (n₀ : ℝ) ^ 2 < (r : ℝ) := by
      simpa [sq] using (show ((n₀ * n₀ : ℕ) : ℝ) < (r : ℝ) by
        exact_mod_cast Nat.lt_of_succ_le (le_trans (le_max_right _ _) hr))
    have hsq_gt : (n₀ : ℝ) < Real.sqrt (r : ℝ) :=
      (Real.sqrt_sq (Nat.cast_nonneg n₀)) ▸ Real.sqrt_lt_sqrt (by positivity) hr_gt
    have hlt_nat : (n₀ : ℝ) < (driftMaxStep r : ℝ) := by
      rw [driftMaxStep_def]; linarith [Real.add_one_le_exp (Real.sqrt (r : ℝ)),
        Nat.lt_floor_add_one (Real.exp (Real.sqrt (r : ℝ)))]
    exact (Nat.cast_lt.mp hlt_nat).le
  obtain ⟨hlog5, hexp4⟩ := asymp_bounds_of_ge_64 hr64
  let P := bgrwStateLaw s p
  suffices hcompl : P.real (driftSuccEvent r root)ᶜ ≤ (C₁ + 4) / Real.sqrt (r : ℝ) by
    rw [driftSuccProb_def]
    have hsum : P.real (driftSuccEvent r root) + P.real (driftSuccEvent r root)ᶜ = 1 := by
      rw [probReal_compl_eq_one_sub (measurableSet_driftSuccEvent r root)]; ring
    linarith [div_lt_div_of_pos_right (by linarith : C₁ + 4 < C₁ + 5) hsqrt_pos]
  have hsmall_prob : ∀ z ∈ s.verts, P.real {η | ∀ m ≤ driftMaxStep r,
      ((η m).distNat (η m).posNat z : ℝ) < (Real.log (driftMaxStep r : ℝ)) ^ (5 : ℝ)} ≤
      4 / Real.sqrt (r : ℝ) := fun z hz ↦ by
    let Sm : Set (ℕ → BGRWState) := {η | ∀ m ≤ driftMaxStep r,
      ((η m).distNat (η m).posNat z : ℝ) < (Real.log (driftMaxStep r : ℝ)) ^ (5 : ℝ)}
    have hSm : MeasurableSet Sm := by
      rw [show Sm = (⋃ m ∈ Finset.range (driftMaxStep r + 1), {η : ℕ → BGRWState |
        (Real.log (driftMaxStep r : ℝ)) ^ (5 : ℝ) ≤ ((η m).distNat (η m).posNat z : ℝ)})ᶜ by
          ext η; simp [Sm, Finset.mem_range]]
      exact (Finset.measurableSet_biUnion _ fun m _ ↦
        ((measurable_distNat_posNat z).comp (measurable_pi_apply m))
          (MeasurableSet.of_discrete (s := {d : ℕ | _ ≤ (d : ℝ)}))).compl
    have hst := hstr p hp_ge hp1 (driftMaxStep r) hn_ge s z hz
    have hcomp : P.real Sm + P.real Smᶜ = 1 := by rw [probReal_compl_eq_one_sub hSm]; ring
    have hc_eq : Smᶜ = {η | ∃ m ≤ driftMaxStep r,
        (Real.log (driftMaxStep r : ℝ)) ^ (5 : ℝ) ≤ ((η m).distNat (η m).posNat z : ℝ)} := by
      ext η; simp [Sm]
    rw [hc_eq] at hcomp; dsimp only [P] at hcomp ⊢; linarith
  by_cases hrd : r ≤ s.distNat root s.posNat
  · let g := geodesicPath s hroot; have hg : IsTreePath s g := isTreePath_geodesicPath s hroot
    let ℓ := s.distNat root s.posNat - r
    let v : Fin (ℓ + 1) → ℕ := fun j ↦ g ⟨j.1, by dsimp only [ℓ]; omega⟩
    have hv : IsTreePath s v := ⟨fun j ↦ hg.mem ⟨j.1, by dsimp only [ℓ]; omega⟩,
      fun a b hab ↦ Fin.ext (Fin.mk.inj (hg.inj hab)),
      fun j ↦ hg.adj ⟨j.1, by dsimp only [ℓ]; omega⟩⟩
    have hv0 : v 0 = root := geodesicPath_zero s hroot
    let z := v (Fin.last ℓ); have hz_mem : z ∈ s.verts := hv.mem (Fin.last ℓ)
    have hpos_g : s.posNat = g (Fin.last (s.distNat root s.posNat)) :=
      (geodesicPath_last s hroot).symm
    have hdz : s.distNat z s.posNat = r := by
      have hd := hg.distNat_eq ⟨ℓ, by dsimp only [ℓ]; omega⟩ (Fin.last (s.distNat root s.posNat))
      rw [← hpos_g] at hd; change s.distNat (g ⟨ℓ, _⟩) s.posNat = r
      rw [hd]; simp only [Fin.val_last]; dsimp only [ℓ]; omega
    have hne0 : s.posNat ≠ z := fun heq ↦ by rw [heq, s.distNat_self] at hdz; omega
    have hproj : pathProj s v s.posNat = Fin.last ℓ := by
      rw [pathProj_eq_iff hv s.posNat_mem_verts]; intro j
      have hd1 :=
        hg.distNat_eq (Fin.last (s.distNat root s.posNat)) ⟨j.1, by dsimp only [ℓ]; omega⟩
      have hd2 :=
        hg.distNat_eq (Fin.last (s.distNat root s.posNat)) ⟨ℓ, by dsimp only [ℓ]; omega⟩
      rw [← hpos_g] at hd1 hd2
      change s.distNat s.posNat (g ⟨j.1, _⟩) =
        s.distNat s.posNat (g ⟨ℓ, _⟩) + max (ℓ - j.1) (j.1 - ℓ)
      rw [hd1, hd2]; simp only [Fin.val_last]; have := Nat.lt_succ_iff.mp j.2
      dsimp only [ℓ] at *; omega
    let HitZ : Set (ℕ → BGRWState) :=
      {η | ENat.toENNReal (etaHit z η) ≤ ENNReal.ofReal (Real.exp (Real.sqrt (r : ℝ)))}
    let SmallZ : Set (ℕ → BGRWState) := {η | ∀ m ≤ driftMaxStep r,
      ((η m).distNat (η m).posNat z : ℝ) < (Real.log (driftMaxStep r : ℝ)) ^ (5 : ℝ)}
    have hae_sub : ∀ᵐ η ∂P, η ∈ (driftSuccEvent r root)ᶜ → η ∈ HitZ ∪ SmallZ := by
      filter_upwards [bgrwStateLaw_ae_zero s p, ae_bgrwStateLaw_verts_mono s p,
        ae_bgrwStateLaw_abs_distNat_sub_le_one s p hroot,
        ae_distNat_eq_add_before_hit s p v hv hproj hne0] with η h0 hmono hlip hcut hnot1
      by_cases hhit : ∃ t : ℕ, 1 ≤ t ∧ t ≤ driftMaxStep r ∧ (η t).posNat = z
      · left; obtain ⟨t, ht1, htn, htz⟩ := hhit
        rw [mem_ofPred_eq, etaHit_toENNReal_le_ofReal_iff (Real.exp_pos _).le]
        exact ⟨t, ht1, (show (t : ℝ) ≤ (driftMaxStep r : ℝ) by exact_mod_cast htn).trans
          (cast_driftMaxStep_le r), htz⟩
      · right; push Not at hhit; intro m hmn
        have hcut_m : (η m).distNat (η m).posNat root = (η m).distNat (η m).posNat z + ℓ := by
          simpa [hv0] using hcut m fun t ht1 htm ↦ hhit t ht1 (htm.le.trans hmn)
        have hσ_eq : driftStopTime r root 1 η = driftMaxStep r := by
          have hsp := driftStep_spec r root η 0
          rcases hsp.2 with hc1 | ⟨_, hc2⟩ | hc3
          · exact (hnot1 (by simpa [mem_driftSuccEvent_iff, driftStopTime_one] using hc1)).elim
          · exfalso; have hσ_le := driftStep_le_driftMaxStep r root η 0
            have hcm : (η (driftStep r root η 0)).distNat (η (driftStep r root η 0)).posNat root =
                (η (driftStep r root η 0)).distNat (η (driftStep r root η 0)).posNat z + ℓ := by
              simpa [hv0] using hcut (driftStep r root η 0) fun t ht1 hlt ↦
                hhit t ht1 (hlt.le.trans hσ_le)
            simp only [Nat.zero_add, h0] at hc2; have hd_comm := s.distNat_comm root s.posNat
            have hdz0 : (η (driftStep r root η 0)).distNat
                (η (driftStep r root η 0)).posNat z = 0 := by dsimp only [ℓ] at hcm; omega
            exact hhit _ hsp.1 hσ_le (((η _).distNat_eq_zero_iff (η _).posNat_mem_verts
              (hmono.2.2.1 _ hz_mem)).mp hdz0)
          · rw [driftStopTime_one]; exact hc3
        have hd_lt := distNat_lt_of_stop_at_maxStep hr1 h0 hlip hnot1 hσ_eq hmn
        have hd_comm := s.distNat_comm root s.posNat
        have hdz_lt : ((η m).distNat (η m).posNat z : ℝ) < 2 * (r : ℝ) := by
          exact_mod_cast (by dsimp only [ℓ] at hcut_m; omega :
            (η m).distNat (η m).posNat z < 2 * r)
        exact hdz_lt.trans_le hlog5
    have hP_le : P.real (driftSuccEvent r root)ᶜ ≤ P.real HitZ + P.real SmallZ :=
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)).trans
        (measureReal_union_le HitZ SmallZ)
    have hP_hit : P.real HitZ ≤ C₁ / Real.sqrt (r : ℝ) := by
      have hh := heta s hz_mem (hdz ▸ hr1) hp_ge hp1; rwa [hdz] at hh
    linarith [hP_le.trans (add_le_add hP_hit (hsmall_prob z hz_mem)),
      show C₁ / Real.sqrt (r : ℝ) + 4 / Real.sqrt (r : ℝ) = (C₁ + 4) / Real.sqrt (r : ℝ) by ring]
  · let SmallR : Set (ℕ → BGRWState) := {η | ∀ m ≤ driftMaxStep r,
      ((η m).distNat (η m).posNat root : ℝ) < (Real.log (driftMaxStep r : ℝ)) ^ (5 : ℝ)}
    have hae_sub : ∀ᵐ η ∂P, η ∈ (driftSuccEvent r root)ᶜ → η ∈ SmallR := by
      filter_upwards [bgrwStateLaw_ae_zero s p,
        ae_bgrwStateLaw_abs_distNat_sub_le_one s p hroot] with η h0 hlip hnot1 m hmn
      have hd_comm := s.distNat_comm root s.posNat
      have hσ_eq : driftStopTime r root 1 η = driftMaxStep r := by
        rcases (driftStep_spec r root η 0).2 with hc1 | ⟨hge, _⟩ | hc3
        · exact (hnot1 (by simpa [mem_driftSuccEvent_iff, driftStopTime_one] using hc1)).elim
        · rw [h0, ← hd_comm] at hge; exact (hrd hge).elim
        · rw [driftStopTime_one]; exact hc3
      have hd_lt := distNat_lt_of_stop_at_maxStep hr1 h0 hlip hnot1 hσ_eq hmn
      exact (show ((η m).distNat (η m).posNat root : ℝ) < 2 * (r : ℝ) by
        exact_mod_cast (by omega : (η m).distNat (η m).posNat root < 2 * r)).trans_le hlog5
    exact ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)).trans
      (hsmall_prob root hroot)).trans (div_le_div_of_nonneg_right (by linarith) hsqrt_pos.le)

/-- **Claim 5.1 (`arXiv:1709.10506`, `\label{claim:q}`)**, fixed-`p` 1-block form. -/
theorem exists_driftSuccProb_gt {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ r₀ : ℕ, ∃ C : ℝ, 1 ≤ r₀ ∧ 0 < C ∧
      ∀ {r : ℕ}, r₀ ≤ r → ∀ (s : BGRWState) {root : ℕ}, root ∈ s.verts →
        1 - C / Real.sqrt (r : ℝ) < driftSuccProb r root p s := by
  obtain ⟨r₀, C, hr₀, hC, h⟩ := exists_driftSuccProb_gt_uniform hp0 hp1
  exact ⟨r₀, C, hr₀, hC, fun {r} hr s {_} hroot ↦ h hr le_rfl hp1 s hroot⟩

/-- **Claim 5.1 (`arXiv:1709.10506`, `\label{claim:q}`)**, `k`-step stopped-filtration form. -/
theorem exists_driftStopTime_succ_gt_uniform {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1) :
    ∃ r₀ : ℕ, ∃ C : ℝ, 1 ≤ r₀ ∧ 0 < C ∧
      ∀ {r : ℕ}, r₀ ≤ r → ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 →
        ∀ (s₀ : BGRWState) {root : ℕ}, root ∈ s₀.verts → ∀ (k : ℕ) {A : Set (ℕ → BGRWState)},
          MeasurableSet[natStoppedSigma (driftStopTime r root k)
            (measurableSet_driftStopTime_eq r root k)] A →
          (1 - C / Real.sqrt (r : ℝ)) * (bgrwStateLaw s₀ p).real A ≤
            (bgrwStateLaw s₀ p).real (A ∩ {ω |
              (ω (driftStopTime r root (k + 1) ω)).distNat
                (ω (driftStopTime r root (k + 1) ω)).posNat root =
              (ω (driftStopTime r root k ω)).distNat
                (ω (driftStopTime r root k ω)).posNat root + r}) := by
  obtain ⟨r₀, C, hr₀, hC, h1⟩ := exists_driftSuccProb_gt_uniform hp₀ hp₁
  refine ⟨r₀, C, hr₀, hC, fun {r} hr {p} hp_ge hp1 s₀ {root} hroot k {A} hA ↦ ?_⟩
  simp_rw [← shift_mem_driftSuccEvent_iff]
  refine bgrwStateLaw_real_inter_shift_stopping_ge s₀ p
    ((measurableSet_natStoppedSigma_iff _).mp hA) (measurableSet_driftSuccEvent r root) ?_
  filter_upwards [ae_bgrwStateLaw_verts_mono s₀ p] with ω hmono _
  exact (h1 hr hp_ge hp1 (ω (driftStopTime r root k ω)) (hmono.2.2.1 _ hroot)).le

/-- **Claim 5.1 (`arXiv:1709.10506`, `\label{claim:q}`)**, fixed-`p` stopped-filtration form. -/
theorem exists_driftStopTime_succ_gt {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ r₀ : ℕ, ∃ C : ℝ, 1 ≤ r₀ ∧ 0 < C ∧
      ∀ {r : ℕ}, r₀ ≤ r → ∀ (s₀ : BGRWState) {root : ℕ}, root ∈ s₀.verts →
        ∀ (k : ℕ) {A : Set (ℕ → BGRWState)},
          MeasurableSet[natStoppedSigma (driftStopTime r root k)
            (measurableSet_driftStopTime_eq r root k)] A →
          (1 - C / Real.sqrt (r : ℝ)) * (bgrwStateLaw s₀ p).real A ≤
            (bgrwStateLaw s₀ p).real (A ∩ {ω |
              (ω (driftStopTime r root (k + 1) ω)).distNat
                (ω (driftStopTime r root (k + 1) ω)).posNat root =
              (ω (driftStopTime r root k ω)).distNat
                (ω (driftStopTime r root k ω)).posNat root + r}) := by
  obtain ⟨r₀, C, hr₀, hC, h⟩ := exists_driftStopTime_succ_gt_uniform hp0 hp1
  exact ⟨r₀, C, hr₀, hC, fun {r} hr s₀ {_} hroot k {_} hA ↦ h hr le_rfl hp1 s₀ hroot k hA⟩

end Claim51

/-! ### 3. Lemma 5.1: coupling with a right-biased simple random walk
(`\label{lema:couplingsk}`) -/

section Lemma51

/-- Uniform probability measure on `[0, 1]`. -/
noncomputable def unifIcc : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance instIsProbabilityMeasureUnifIcc : IsProbabilityMeasure unifIcc :=
  ⟨by rw [unifIcc, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

private lemma unifIcc_Iic {θ : ℝ} (_h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    unifIcc (Set.Iic θ) = ENNReal.ofReal θ := by
  rw [unifIcc, Measure.restrict_apply measurableSet_Iic, show Set.Iic θ ∩ Set.Icc (0 : ℝ) 1 =
    Set.Icc 0 θ by ext x; exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans h1⟩⟩,
    Real.volume_Icc, sub_zero]

/-- Law of an i.i.d. sequence `(U_k)_{k ≥ 0}` of `Uniform[0, 1]` random variables. -/
noncomputable def unifSeqLaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ unifIcc

instance instIsProbabilityMeasureUnifSeqLaw : IsProbabilityMeasure unifSeqLaw := by
  rw [show unifSeqLaw = Measure.infinitePi fun _ : ℕ ↦ unifIcc from rfl]; infer_instance

/-- Augmented probability space law `ℙ_{s₀, p} ⊗ 𝓤_{[0, 1]^ℕ}` for Lemma 5.1. -/
noncomputable def coupledBGRWSRWLaw (s₀ : BGRWState) (p : ℝ) :
    Measure ((ℕ → BGRWState) × (ℕ → ℝ)) := (bgrwStateLaw s₀ p).prod unifSeqLaw

theorem coupledBGRWSRWLaw_def (s₀ : BGRWState) (p : ℝ) :
    coupledBGRWSRWLaw s₀ p = (bgrwStateLaw s₀ p).prod unifSeqLaw := by rfl

instance instIsProbabilityMeasureCoupledBGRWSRWLaw (s₀ : BGRWState) (p : ℝ) :
    IsProbabilityMeasure (coupledBGRWSRWLaw s₀ p) := by rw [coupledBGRWSRWLaw_def]; infer_instance

theorem coupledBGRWSRWLaw_map_fst (s₀ : BGRWState) (p : ℝ) :
    (coupledBGRWSRWLaw s₀ p).map Prod.fst = bgrwStateLaw s₀ p := by
  rw [coupledBGRWSRWLaw_def, Measure.map_fst_prod, measure_univ, one_smul]

/-- Probability measure on `ℤ` assigning mass `clampProb q` to `1` and `1 - clampProb q` to
`-1`. -/
noncomputable def bernoulliPM1 (q : ℝ) : Measure ℤ :=
  ENNReal.ofReal (clampProb q) • Measure.dirac (1 : ℤ) +
    ENNReal.ofReal (1 - clampProb q) • Measure.dirac (-1 : ℤ)

theorem bernoulliPM1_def (q : ℝ) : bernoulliPM1 q =
    ENNReal.ofReal (clampProb q) • Measure.dirac (1 : ℤ) +
      ENNReal.ofReal (1 - clampProb q) • Measure.dirac (-1 : ℤ) := by rfl

theorem bernoulliPM1_apply (q : ℝ) (S : Set ℤ) : bernoulliPM1 q S =
    (@ite _ ((1 : ℤ) ∈ S) (Classical.dec _) (ENNReal.ofReal (clampProb q)) 0) +
      (@ite _ ((-1 : ℤ) ∈ S) (Classical.dec _) (ENNReal.ofReal (1 - clampProb q)) 0) := by
  rw [bernoulliPM1_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ .of_discrete, Measure.dirac_apply' _ .of_discrete]
  by_cases h1 : (1 : ℤ) ∈ S <;> by_cases hm1 : (-1 : ℤ) ∈ S <;> simp [h1, hm1]

instance instIsProbabilityMeasureBernoulliPM1 (q : ℝ) : IsProbabilityMeasure (bernoulliPM1 q) :=
  ⟨by rw [bernoulliPM1_apply]; simp only [mem_univ, ↓reduceIte]
      rw [← ENNReal.ofReal_add (clampProb_nonneg q) (one_sub_clampProb_nonneg q),
        add_sub_cancel, ENNReal.ofReal_one]⟩

/-- Canonical trajectory law of a right-biased simple random walk on `ℤ` started at `sInit`. -/
noncomputable def biasedSRWLaw (q : ℝ) (sInit : ℤ) : Measure (ℕ → ℤ) :=
  (Measure.infinitePi fun _ : ℕ ↦ bernoulliPM1 q).map
    fun ξ : ℕ → ℤ ↦ fun k : ℕ ↦ sInit + ∑ j ∈ Finset.range k, ξ j

theorem biasedSRWLaw_def (q : ℝ) (sInit : ℤ) : biasedSRWLaw q sInit =
    (Measure.infinitePi fun _ : ℕ ↦ bernoulliPM1 q).map
      fun ξ : ℕ → ℤ ↦ fun k : ℕ ↦ sInit + ∑ j ∈ Finset.range k, ξ j := by rfl

instance instIsProbabilityMeasureBiasedSRWLaw (q : ℝ) (sInit : ℤ) :
    IsProbabilityMeasure (biasedSRWLaw q sInit) := ⟨by
  have hm : Measurable (fun ξ : ℕ → ℤ ↦ fun k : ℕ ↦ sInit + ∑ j ∈ Finset.range k, ξ j) :=
    Measurable.of_eval fun k ↦ measurable_const.add
      (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
  rw [biasedSRWLaw_def, Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- Event `{Δ S_k = +1}` in the thinned coupling (`positivedrift.tex:78-84`). -/
def srwPlusEvent (r root : ℕ) (p q : ℝ) (k : ℕ) : Set ((ℕ → BGRWState) × (ℕ → ℝ)) :=
  {z | (fun s ↦ z.1 (driftStopTime r root k z.1 + s)) ∈ driftSuccEvent r root ∧
    z.2 k ≤ clampProb q /
      max (clampProb q) (driftSuccProb r root p (z.1 (driftStopTime r root k z.1)))}

/-- Thinned `{+1, -1}`-valued increment `Δ S_{k+1}` (`srwIncrement r root p q k`). -/
noncomputable def srwIncrement (r root : ℕ) (p q : ℝ) (k : ℕ)
    (z : (ℕ → BGRWState) × (ℕ → ℝ)) : ℤ :=
  @ite _ (z ∈ srwPlusEvent r root p q k) (Classical.dec _) 1 (-1)

theorem srwIncrement_def (r root : ℕ) (p q : ℝ) (k : ℕ) (z : (ℕ → BGRWState) × (ℕ → ℝ)) :
    srwIncrement r root p q k z =
      @ite _ (z ∈ srwPlusEvent r root p q k) (Classical.dec _) 1 (-1) := by rfl

theorem srwIncrement_le_one (r root : ℕ) (p q : ℝ) (k : ℕ) (z : (ℕ → BGRWState) × (ℕ → ℝ)) :
    srwIncrement r root p q k z ≤ 1 := by rw [srwIncrement_def]; split_ifs <;> omega

theorem neg_one_le_srwIncrement (r root : ℕ) (p q : ℝ) (k : ℕ)
    (z : (ℕ → BGRWState) × (ℕ → ℝ)) : -1 ≤ srwIncrement r root p q k z := by
  rw [srwIncrement_def]; split_ifs <;> omega

/-- Coupled simple random walk `S_k` started at `⌊dist(x₀, root) / r⌋`. -/
noncomputable def coupledSRW (r root : ℕ) (p q : ℝ) (s₀ : BGRWState) (k : ℕ)
    (z : (ℕ → BGRWState) × (ℕ → ℝ)) : ℤ :=
  ((s₀.distNat s₀.posNat root / r : ℕ) : ℤ) + ∑ j ∈ Finset.range k, srwIncrement r root p q j z

theorem coupledSRW_def (r root : ℕ) (p q : ℝ) (s₀ : BGRWState) (k : ℕ)
    (z : (ℕ → BGRWState) × (ℕ → ℝ)) : coupledSRW r root p q s₀ k z =
    ((s₀.distNat s₀.posNat root / r : ℕ) : ℤ) +
      ∑ j ∈ Finset.range k, srwIncrement r root p q j z := by rfl

@[simp] theorem coupledSRW_zero (r root : ℕ) (p q : ℝ) (s₀ : BGRWState)
    (z : (ℕ → BGRWState) × (ℕ → ℝ)) :
    coupledSRW r root p q s₀ 0 z =
      ((s₀.distNat s₀.posNat root / r : ℕ) : ℤ) := by simp [coupledSRW]

theorem coupledSRW_succ (r root : ℕ) (p q : ℝ) (s₀ : BGRWState) (k : ℕ)
    (z : (ℕ → BGRWState) × (ℕ → ℝ)) :
    coupledSRW r root p q s₀ (k + 1) z =
      coupledSRW r root p q s₀ k z + srwIncrement r root p q k z := by
  rw [coupledSRW_def, coupledSRW_def, Finset.sum_range_succ, add_assoc]

@[fun_prop] theorem measurable_srwIncrement (r root : ℕ) (p q : ℝ) (k : ℕ) :
    Measurable (srwIncrement r root p q k) :=
  Measurable.ite (((measurableSet_shift_driftSuccEvent r root k).preimage measurable_fst).inter <|
    measurableSet_le ((measurable_pi_apply k).comp measurable_snd) (measurable_const.div
      (measurable_const.max ((measurable_driftSuccProb r root p).comp
        ((measurable_eval_driftStopTime r root k).comp measurable_fst)))))
    measurable_const measurable_const

@[fun_prop] theorem measurable_coupledSRW (r root : ℕ) (p q : ℝ) (s₀ : BGRWState) (k : ℕ) :
    Measurable (coupledSRW r root p q s₀ k) :=
  measurable_const.add (Finset.measurable_sum _ fun j _ ↦ measurable_srwIncrement r root p q j)

private lemma lintegral_mul_shift_stopping_nat (s₀ : BGRWState) (p : ℝ)
    {τ : (ℕ → BGRWState) → ℕ} (hτ : ∀ n : ℕ, MeasurableSet[bgrwFiltration n] {ω | τ ω = n})
    {F : (ℕ → BGRWState) → ℝ≥0∞} (hF : Measurable[natStoppedSigma τ hτ] F)
    {B : Set (ℕ → BGRWState)} (hB : MeasurableSet B) :
    (∫⁻ ω, F ω * {ω' | (fun s ↦ ω' (τ ω' + s)) ∈ B}.indicator 1 ω ∂bgrwStateLaw s₀ p) =
      ∫⁻ ω, F ω * bgrwStateLaw (ω (τ ω)) p B ∂bgrwStateLaw s₀ p := by
  let S : Set (ℕ → BGRWState) := {ω | (fun s ↦ ω (τ ω + s)) ∈ B}
  have hS : MeasurableSet S := by
    rw [show S = ⋃ n : ℕ, {ω | τ ω = n} ∩ (fun ω s ↦ ω (n + s)) ⁻¹' B by
      ext ω; simp only [S, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
      exact ⟨fun h ↦ ⟨τ ω, rfl, h⟩, fun ⟨n, hn, h⟩ ↦ hn.symm ▸ h⟩]
    exact .iUnion fun n ↦ (bgrwFiltration.le n _ (hτ n)).inter
      (hB.preimage (Measurable.of_eval fun s ↦ measurable_pi_apply (n + s)))
  have hm_rhs : Measurable (fun ω : ℕ → BGRWState ↦ bgrwStateLaw (ω (τ ω)) p B) := by
    have heq : (fun s ↦ bgrwStateLaw s p B) = fun s ↦ (bgrwKernel p).markovChainKernel s B :=
      funext fun s ↦ by simp [bgrwStateLaw_def, bgrwLaw_def]
    exact (heq ▸ Kernel.measurable_coe _ hB).comp
      ((measurable_stopped_bgrwState hτ).mono (natStoppedSigma_le hτ) le_rfl)
  refine @Measurable.ennreal_induction _ (natStoppedSigma τ hτ)
    (fun F ↦ (∫⁻ ω, F ω * S.indicator 1 ω ∂bgrwStateLaw s₀ p) =
      ∫⁻ ω, F ω * bgrwStateLaw (ω (τ ω)) p B ∂bgrwStateLaw s₀ p)
    (fun c A hA ↦ ?_) (fun f g _ hf _ ihf ihg ↦ ?_) (fun f hf hmono ih ↦ ?_) F hF
  · have hAm : MeasurableSet A := natStoppedSigma_le hτ A hA
    rw [show (fun ω ↦ A.indicator (fun _ ↦ c) ω * S.indicator 1 ω) =
          (A ∩ S).indicator (fun _ ↦ c) by
        ext ω; by_cases ha : ω ∈ A <;> by_cases hs : ω ∈ S <;> simp [ha, hs],
      lintegral_indicator_const (hAm.inter hS),
      show (fun ω ↦ A.indicator (fun _ ↦ c) ω * bgrwStateLaw (ω (τ ω)) p B) =
          A.indicator (fun ω ↦ c * bgrwStateLaw (ω (τ ω)) p B) by
        ext ω; by_cases ha : ω ∈ A <;> simp [ha],
      lintegral_indicator hAm, lintegral_const_mul c hm_rhs]
    congr 1; rw [bgrwStateLaw_def, bgrwLaw_inter_shift_stopping_nat (Measure.dirac s₀) p
      ((measurableSet_natStoppedSigma_iff hτ).mp hA) hB, ← bgrwStateLaw_def]
  · simp only [Pi.add_apply, add_mul]
    have hf1 : Measurable (fun ω ↦ f ω * S.indicator 1 ω) :=
      (hf.mono (natStoppedSigma_le hτ) le_rfl).mul (measurable_const.indicator hS)
    have hf2 : Measurable (fun ω ↦ f ω * bgrwStateLaw (ω (τ ω)) p B) :=
      (hf.mono (natStoppedSigma_le hτ) le_rfl).mul hm_rhs
    rw [lintegral_add_left hf1, lintegral_add_left hf2, ihf, ihg]
  · simp only [ENNReal.iSup_mul]
    have hf1 : ∀ n, Measurable (fun ω ↦ f n ω * S.indicator 1 ω) := fun n ↦
      ((hf n).mono (natStoppedSigma_le hτ) le_rfl).mul (measurable_const.indicator hS)
    have hf2 : ∀ n, Measurable (fun ω ↦ f n ω * bgrwStateLaw (ω (τ ω)) p B) := fun n ↦
      ((hf n).mono (natStoppedSigma_le hτ) le_rfl).mul hm_rhs
    rw [lintegral_iSup hf1
          (fun i j hij ω ↦ mul_le_mul_of_nonneg_right (hmono hij ω) (by positivity)),
        lintegral_iSup hf2
          (fun i j hij ω ↦ mul_le_mul_of_nonneg_right (hmono hij ω) (by positivity))]
    exact iSup_congr ih

/-- Joint law of the thinned increments `(srwIncrement r root p q k)_{k ≥ 0}` under
`coupledBGRWSRWLaw s₀ p` equals `Measure.infinitePi (fun _ ↦ bernoulliPM1 q)`. -/
theorem coupledBGRWSRWLaw_map_srwIncrement {r root : ℕ} {p q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {s₀ : BGRWState} (hroot : root ∈ s₀.verts)
    (hQ : ∀ s : BGRWState, root ∈ s.verts → q ≤ driftSuccProb r root p s) :
    (coupledBGRWSRWLaw s₀ p).map (fun z k ↦ srwIncrement r root p q k z) =
      Measure.infinitePi fun _ : ℕ ↦ bernoulliPM1 q := by
  have hcq : clampProb q = q := clampProb_eq_self hq0.le hq1
  have hm_seq : Measurable (fun z : (ℕ → BGRWState) × (ℕ → ℝ) ↦
      fun k : ℕ ↦ srwIncrement r root p q k z) :=
    Measurable.of_eval fun k ↦ measurable_srwIncrement r root p q k
  let θ : BGRWState → ℝ := fun s ↦ q / max q (driftSuccProb r root p s)
  have hθ0 : ∀ s, 0 ≤ θ s := fun s ↦ div_nonneg hq0.le (le_max_of_le_left hq0.le)
  have hθ1 : ∀ s, θ s ≤ 1 := fun s ↦
    div_le_one_of_le₀ (le_max_left _ _) (le_max_of_le_left hq0.le)
  let G (j : ℕ) (ω : ℕ → BGRWState) : ℝ≥0∞ :=
    ENNReal.ofReal (θ (ω (driftStopTime r root j ω))) *
      {ω' : ℕ → BGRWState |
        (fun s ↦ ω' (driftStopTime r root j ω' + s)) ∈ driftSuccEvent r root}.indicator 1 ω
  have hG_le1 : ∀ j ω, G j ω ≤ 1 := fun j ω ↦ by
    dsimp only [G]
    calc ENNReal.ofReal (θ _) * _
      _ ≤ ENNReal.ofReal 1 * 1 := mul_le_mul' (ENNReal.ofReal_le_ofReal (hθ1 _))
          (by by_cases hs :
            (fun s ↦ ω (driftStopTime r root j ω + s)) ∈ driftSuccEvent r root <;> simp [hs])
      _ = 1 := by simp
  have hmG_stopped : ∀ {j m : ℕ}, j < m →
      Measurable[natStoppedSigma (driftStopTime r root m)
        (measurableSet_driftStopTime_eq r root m)] (G j) := fun {j m} hjm ↦ by
    let m₁ := natStoppedSigma (driftStopTime r root m) (measurableSet_driftStopTime_eq r root m)
    have hm_j : Measurable[m₁] (fun ω ↦ ω (driftStopTime r root j ω)) :=
      (measurable_stopped_bgrwState (measurableSet_driftStopTime_eq r root j)).mono
        (natStoppedSigma_mono _ _ fun ω ↦ driftStopTime_mono r root ω hjm.le) le_rfl
    exact (ENNReal.measurable_ofReal.comp
      ((measurable_const.div (measurable_const.max (measurable_driftSuccProb r root p))).comp
        hm_j)).mul ((@measurable_const ℝ≥0∞ (ℕ → BGRWState) _ m₁ 1).indicator
          (measurableSet_shift_driftSuccEvent_stopped hjm))
  let uSet (t : ℕ → Set ℤ) (j : ℕ) (ω : ℕ → BGRWState) : Set ℝ :=
    (fun x : ℝ ↦ @ite _ ((fun s ↦ ω (driftStopTime r root j ω + s)) ∈ driftSuccEvent r root ∧
      x ≤ θ (ω (driftStopTime r root j ω))) (Classical.dec _) (1 : ℤ) (-1)) ⁻¹' (t j)
  have huSet_m : ∀ t j ω, MeasurableSet (uSet t j ω) := fun t j ω ↦ by
    let hsP := (fun s ↦ ω (driftStopTime r root j ω + s)) ∈ driftSuccEvent r root
    let θ₀ := θ (ω (driftStopTime r root j ω))
    have hm_cond : MeasurableSet {x : ℝ | hsP ∧ x ≤ θ₀} := by
      by_cases hs : hsP
      · rw [show {x : ℝ | hsP ∧ x ≤ θ₀} = Set.Iic θ₀ by ext x; simp [hs]]; exact measurableSet_Iic
      · rw [show {x : ℝ | hsP ∧ x ≤ θ₀} = ∅ by ext x; simp [hs]]; exact MeasurableSet.empty
    exact (Measurable.ite hm_cond measurable_const measurable_const) .of_discrete
  have huSet_eq : ∀ (t : ℕ → Set ℤ) (j : ℕ) (ω : ℕ → BGRWState), unifIcc (uSet t j ω) =
      @ite _ ((1 : ℤ) ∈ t j) (Classical.dec _)
        (@ite _ ((-1 : ℤ) ∈ t j) (Classical.dec _) 1 (G j ω))
        (@ite _ ((-1 : ℤ) ∈ t j) (Classical.dec _) (1 - G j ω) 0) := fun t j ω ↦ by
    let hsP := (fun s ↦ ω (driftStopTime r root j ω + s)) ∈ driftSuccEvent r root
    let θ₀ := θ (ω (driftStopTime r root j ω))
    by_cases h1 : (1 : ℤ) ∈ t j <;> by_cases hm1 : (-1 : ℤ) ∈ t j <;>
      simp only [h1, hm1, ↓reduceIte]
    · rw [show uSet t j ω = Set.univ by
        ext x; simp only [uSet, mem_preimage, mem_univ, iff_true]; split_ifs <;> assumption]
      exact measure_univ
    · by_cases hs : hsP
      · rw [show uSet t j ω = Set.Iic θ₀ by
          ext x; simp only [uSet, mem_preimage, mem_Iic]
          by_cases hx : x ≤ θ₀ <;> simp [hs, hx, h1, hm1, hsP, θ₀]]
        simp [G, hs, hsP, θ₀, unifIcc_Iic (hθ0 _) (hθ1 _)]
      · rw [show uSet t j ω = ∅ by ext x; simp [uSet, hs, hm1, hsP]]; simp [G, hs, hsP]
    · by_cases hs : hsP
      · rw [show uSet t j ω = (Set.Iic θ₀)ᶜ by
          ext x; simp only [uSet, mem_preimage, mem_compl_iff, mem_Iic]
          by_cases hx : x ≤ θ₀ <;> simp [hs, hx, h1, hm1, hsP, θ₀]]
        rw [measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
          unifIcc_Iic (hθ0 _) (hθ1 _)]; simp [G, hs, hsP]
      · rw [show uSet t j ω = Set.univ by ext x; simp [uSet, hs, hm1, hsP]]; simp [G, hs, hsP]
    · rw [show uSet t j ω = ∅ by
        ext x; simp only [uSet, mem_preimage, mem_empty_iff_false, iff_false]
        split_ifs <;> assumption]; exact measure_empty
  have hm_uval : ∀ (t : ℕ → Set ℤ) {j m : ℕ}, j < m →
      Measurable[natStoppedSigma (driftStopTime r root m)
        (measurableSet_driftStopTime_eq r root m)]
        (fun ω ↦ unifIcc (uSet t j ω)) := fun t {j m} hjm ↦ by
    simp_rw [huSet_eq t j]
    by_cases h1 : (1 : ℤ) ∈ t j <;> by_cases hm1 : (-1 : ℤ) ∈ t j <;>
      simp only [h1, hm1, ↓reduceIte]
    exacts [measurable_const, hmG_stopped hjm, measurable_const.sub (hmG_stopped hjm),
      measurable_const]
  have hrange : ∀ (m : ℕ) (t : ℕ → Set ℤ),
      coupledBGRWSRWLaw s₀ p (⋂ j ∈ Finset.range m, srwIncrement r root p q j ⁻¹' (t j)) =
        ∏ j ∈ Finset.range m, bernoulliPM1 q (t j) := by
    intro m t
    have hsec_eq : ∀ (n : ℕ) (ω : ℕ → BGRWState),
        unifSeqLaw (Prod.mk ω ⁻¹' (⋂ j ∈ Finset.range n, srwIncrement r root p q j ⁻¹' (t j))) =
          ∏ j ∈ Finset.range n, unifIcc (uSet t j ω) := fun n ω ↦ by
      have hpi : Prod.mk ω ⁻¹' (⋂ j ∈ Finset.range n, srwIncrement r root p q j ⁻¹' (t j)) =
          Set.pi (Finset.range n : Set ℕ) (fun j ↦ uSet t j ω) := by
        ext u; simp only [mem_preimage, mem_iInter, Finset.mem_range, Set.mem_pi, Finset.mem_coe,
          srwIncrement_def, uSet]
        exact forall₂_congr fun j _ ↦ by
          have hm : (ω, u) ∈ srwPlusEvent r root p q j ↔
              (fun s ↦ ω (driftStopTime r root j ω + s)) ∈ driftSuccEvent r root ∧
                u j ≤ θ (ω (driftStopTime r root j ω)) := by simp [srwPlusEvent, hcq, θ]
          by_cases h : (ω, u) ∈ srwPlusEvent r root p q j
          · simp [h, hm.mp h]
          · simp [h, mt hm.mpr h]
      rw [hpi, unifSeqLaw,
        Measure.infinitePi_pi (μ := fun _ : ℕ ↦ unifIcc) fun j _ ↦ huSet_m t j ω]
    rw [coupledBGRWSRWLaw_def, Measure.prod_apply (Finset.measurableSet_biInter _ fun j _ ↦
      (measurable_srwIncrement r root p q j) .of_discrete)]
    simp_rw [hsec_eq m]; induction m with
    | zero => simp
    | succ m ih =>
      simp_rw [Finset.prod_range_succ]; rw [← ih]
      let F : (ℕ → BGRWState) → ℝ≥0∞ := fun ω ↦ ∏ j ∈ Finset.range m, unifIcc (uSet t j ω)
      have hτm := measurableSet_driftStopTime_eq r root m
      have hF_m : Measurable[natStoppedSigma (driftStopTime r root m) hτm] F :=
        Finset.measurable_prod _ fun j hj ↦ hm_uval t (Finset.mem_range.mp hj)
      have hF_amb : Measurable F := hF_m.mono (natStoppedSigma_le hτm) le_rfl
      have hkey : (∫⁻ ω, F ω * G m ω ∂bgrwStateLaw s₀ p) =
          (∫⁻ ω, F ω ∂bgrwStateLaw s₀ p) * ENNReal.ofReal q := by
        dsimp only [G]; simp_rw [← mul_assoc]
        have hm_Fθ : Measurable[natStoppedSigma (driftStopTime r root m) hτm]
            (fun ω ↦ F ω * ENNReal.ofReal (θ (ω (driftStopTime r root m ω)))) :=
          hF_m.mul (ENNReal.measurable_ofReal.comp <|
            (measurable_const.div (measurable_const.max (measurable_driftSuccProb r root p))).comp
              (measurable_stopped_bgrwState hτm))
        rw [lintegral_mul_shift_stopping_nat s₀ p hτm hm_Fθ (measurableSet_driftSuccEvent r root)]
        have hae : ∀ᵐ ω ∂bgrwStateLaw s₀ p,
            F ω * ENNReal.ofReal (θ (ω (driftStopTime r root m ω))) *
              bgrwStateLaw (ω (driftStopTime r root m ω)) p (driftSuccEvent r root) =
            F ω * ENNReal.ofReal q := by
          filter_upwards [ae_bgrwStateLaw_verts_mono s₀ p] with ω hmono
          let s_m := ω (driftStopTime r root m ω)
          have hq_le : q ≤ driftSuccProb r root p s_m := hQ s_m (hmono.2.2.1 _ hroot)
          rw [mul_assoc, show bgrwStateLaw s_m p (driftSuccEvent r root) =
            ENNReal.ofReal (driftSuccProb r root p s_m) by
              rw [driftSuccProb_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)],
            ← ENNReal.ofReal_mul (hθ0 s_m)]
          congr 2; dsimp only [θ, s_m]
          rw [max_eq_right hq_le, div_mul_cancel₀ _ (hq0.trans_le hq_le).ne']
        rw [lintegral_congr_ae hae, lintegral_mul_const _ hF_amb]
      simp_rw [huSet_eq t m]; rw [bernoulliPM1_apply, hcq]
      by_cases h1 : (1 : ℤ) ∈ t m <;> by_cases hm1 : (-1 : ℤ) ∈ t m <;>
        simp only [h1, hm1, ↓reduceIte, add_zero, zero_add, mul_one, mul_zero, lintegral_zero]
      · rw [← ENNReal.ofReal_add hq0.le (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one,
          mul_one]
      · exact hkey
      · have hF_lt : ∫⁻ ω, F ω ∂bgrwStateLaw s₀ p < ⊤ :=
          (lintegral_mono fun ω ↦ Finset.prod_le_one fun _ _ ↦ prob_le_one).trans_lt (by simp)
        have hmFG_amb : Measurable (fun ω ↦ F ω * G m ω) :=
          hF_amb.mul ((hmG_stopped (Nat.lt_succ_self m)).mono
            (natStoppedSigma_le (measurableSet_driftStopTime_eq r root (m + 1))) le_rfl)
        have hadd : (∫⁻ ω, F ω * G m ω ∂bgrwStateLaw s₀ p) +
            (∫⁻ ω, F ω * (1 - G m ω) ∂bgrwStateLaw s₀ p) = ∫⁻ ω, F ω ∂bgrwStateLaw s₀ p := by
          rw [← lintegral_add_left hmFG_amb]
          exact lintegral_congr fun ω ↦ by
            rw [← mul_add, add_tsub_cancel_of_le (hG_le1 m ω), mul_one]
        have htot : (∫⁻ ω, F ω ∂bgrwStateLaw s₀ p) * ENNReal.ofReal q +
            (∫⁻ ω, F ω ∂bgrwStateLaw s₀ p) * ENNReal.ofReal (1 - q) =
            ∫⁻ ω, F ω ∂bgrwStateLaw s₀ p := by
          rw [← mul_add, ← ENNReal.ofReal_add hq0.le (sub_nonneg.mpr hq1),
            add_sub_cancel, ENNReal.ofReal_one, mul_one]
        rw [hkey] at hadd
        exact (ENNReal.add_right_inj (ENNReal.mul_ne_top hF_lt.ne ENNReal.ofReal_ne_top)).mp
          (hadd.trans htot.symm)
  apply Measure.eq_infinitePi; intro s t _
  rw [Measure.map_apply hm_seq (MeasurableSet.pi s.countable_toSet fun _ _ ↦ .of_discrete)]
  let m := s.sup id + 1
  have hsub : s ⊆ Finset.range m := fun j hj ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  let t' : ℕ → Set ℤ := fun j ↦ @ite _ (j ∈ s) (Classical.dec _) (t j) Set.univ
  have hpre : (fun z k ↦ srwIncrement r root p q k z) ⁻¹' Set.pi (s : Set ℕ) t =
      ⋂ j ∈ Finset.range m, srwIncrement r root p q j ⁻¹' (t' j) := by
    ext z; simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_iInter, Finset.mem_range, t']
    exact ⟨fun h j _ ↦ by by_cases hjs : j ∈ s <;> simp [hjs, h j],
      fun h j hjs ↦ by simpa [hjs] using h j (Finset.mem_range.mp (hsub hjs))⟩
  rw [hpre, hrange m t', ← Finset.prod_subset hsub]
  · exact Finset.prod_congr rfl fun j hj ↦ by simp [t', hj]
  · intro j _ hjs; simp [t', hjs]

theorem hasLaw_srwIncrement {r root : ℕ} {p q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {s₀ : BGRWState} (hroot : root ∈ s₀.verts)
    (hQ : ∀ s : BGRWState, root ∈ s.verts → q ≤ driftSuccProb r root p s) (k : ℕ) :
    HasLaw (srwIncrement r root p q k) (bernoulliPM1 q) (coupledBGRWSRWLaw s₀ p) where
  aemeasurable := (measurable_srwIncrement r root p q k).aemeasurable
  map_eq := by
    have hm_seq : Measurable (fun z : (ℕ → BGRWState) × (ℕ → ℝ) ↦
        fun j : ℕ ↦ srwIncrement r root p q j z) :=
      Measurable.of_eval fun j ↦ measurable_srwIncrement r root p q j
    rw [← Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ bernoulliPM1 q) k,
      ← coupledBGRWSRWLaw_map_srwIncrement hq0 hq1 hroot hQ,
      Measure.map_map (measurable_pi_apply k) hm_seq]; rfl

theorem iIndepFun_srwIncrement {r root : ℕ} {p q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {s₀ : BGRWState} (hroot : root ∈ s₀.verts)
    (hQ : ∀ s : BGRWState, root ∈ s.verts → q ≤ driftSuccProb r root p s) :
    iIndepFun (fun k z ↦ srwIncrement r root p q k z) (coupledBGRWSRWLaw s₀ p) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
  have hm_seq : Measurable (fun z : (ℕ → BGRWState) × (ℕ → ℝ) ↦
      fun k : ℕ ↦ srwIncrement r root p q k z) :=
    Measurable.of_eval fun k ↦ measurable_srwIncrement r root p q k
  rw [show (⋂ i ∈ S, srwIncrement r root p q i ⁻¹' sets i) =
      (fun z k ↦ srwIncrement r root p q k z) ⁻¹' Set.pi (S : Set ℕ) sets by
        ext; simp [Set.mem_pi],
    ← Measure.map_apply hm_seq (MeasurableSet.pi S.countable_toSet fun _ _ ↦ .of_discrete),
    coupledBGRWSRWLaw_map_srwIncrement hq0 hq1 hroot hQ,
    Measure.infinitePi_pi (μ := fun _ : ℕ ↦ bernoulliPM1 q) fun _ _ ↦ .of_discrete]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← (hasLaw_srwIncrement hq0 hq1 hroot hQ i).map_eq,
      Measure.map_apply (measurable_srwIncrement r root p q i) .of_discrete]

theorem identDistrib_srwIncrement {r root : ℕ} {p q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {s₀ : BGRWState} (hroot : root ∈ s₀.verts)
    (hQ : ∀ s : BGRWState, root ∈ s.verts → q ≤ driftSuccProb r root p s) (i j : ℕ) :
    IdentDistrib (srwIncrement r root p q i) (srwIncrement r root p q j)
      (coupledBGRWSRWLaw s₀ p) (coupledBGRWSRWLaw s₀ p) :=
  (hasLaw_srwIncrement hq0 hq1 hroot hQ i).identDistrib (hasLaw_srwIncrement hq0 hq1 hroot hQ j)

theorem coupledBGRWSRWLaw_map_coupledSRW {r root : ℕ} {p q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {s₀ : BGRWState} (hroot : root ∈ s₀.verts)
    (hQ : ∀ s : BGRWState, root ∈ s.verts → q ≤ driftSuccProb r root p s) :
    (coupledBGRWSRWLaw s₀ p).map (fun z k ↦ coupledSRW r root p q s₀ k z) =
      biasedSRWLaw q ((s₀.distNat s₀.posNat root / r : ℕ) : ℤ) := by
  have hm_ps : Measurable (fun ξ : ℕ → ℤ ↦
      fun k : ℕ ↦ ((s₀.distNat s₀.posNat root / r : ℕ) : ℤ) + ∑ j ∈ Finset.range k, ξ j) :=
    Measurable.of_eval fun k ↦ measurable_const.add
      (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
  rw [biasedSRWLaw_def, ← coupledBGRWSRWLaw_map_srwIncrement hq0 hq1 hroot hQ,
    Measure.map_map hm_ps (Measurable.of_eval fun j ↦ measurable_srwIncrement r root p q j)]; rfl

/-- Almost-sure pathwise domination `r * S_k ≤ dist(X_{σ_k}, root)` for all `k ≥ 0`. -/
theorem ae_coupledBGRWSRWLaw_mul_coupledSRW_le_distNat {r root : ℕ} (hr : 1 ≤ r)
    (p q : ℝ) {s₀ : BGRWState} (hroot : root ∈ s₀.verts) :
    ∀ᵐ z ∂coupledBGRWSRWLaw s₀ p, ∀ k : ℕ,
      (r : ℤ) * coupledSRW r root p q s₀ k z ≤
        ((z.1 (driftStopTime r root k z.1)).distNat
          (z.1 (driftStopTime r root k z.1)).posNat root : ℤ) := by
  have hae : ∀ᵐ z ∂coupledBGRWSRWLaw s₀ p, z.1 0 = s₀ ∧
      ∀ t : ℕ, |((z.1 (t + 1)).distNat (z.1 (t + 1)).posNat root : ℤ) -
        ((z.1 t).distNat (z.1 t).posNat root : ℤ)| ≤ 1 := by
    rw [coupledBGRWSRWLaw_def]; exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      ((bgrwStateLaw_ae_zero s₀ p).and (ae_bgrwStateLaw_abs_distNat_sub_le_one s₀ p hroot))
  filter_upwards [hae] with z ⟨h0, hlip⟩ k
  induction k with
  | zero =>
    simp only [coupledSRW_zero, driftStopTime_zero, h0]
    exact_mod_cast Nat.mul_div_le (s₀.distNat s₀.posNat root) r
  | succ k ih =>
    rw [coupledSRW_succ, mul_add]
    by_cases hplus : z ∈ srwPlusEvent r root p q k
    · have hinc : srwIncrement r root p q k z = 1 := by simp [srwIncrement, hplus]
      have hd_eq := (shift_mem_driftSuccEvent_iff r root k z.1).mp hplus.1
      rw [hinc, mul_one]; omega
    · have hinc : srwIncrement r root p q k z = -1 := by simp [srwIncrement, hplus]
      have hmono_k : driftStopTime r root k z.1 ≤ driftStopTime r root (k + 1) z.1 :=
        driftStopTime_mono r root z.1 (Nat.le_succ k)
      have hex := abs_distNat_sub_le_of_mem_driftBlock (k := k) hr hlip hmono_k le_rfl
      rw [hinc]; rw [abs_le] at hex; omega

/-- Uniform scale selector: for every `0 < p₀ ≤ 1` and `q < 1`, there exists `r ≥ 1` depending
only on `(p₀, q)` such that `q ≤ driftSuccProb r root p s` for all `p ∈ [p₀, 1]`. -/
theorem exists_uniform_srw_coupling_scale {p₀ q : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1)
    (hq1 : q < 1) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 →
      ∀ (s : BGRWState) {root : ℕ}, root ∈ s.verts → q ≤ driftSuccProb r root p s := by
  obtain ⟨r₀, C, hr₀, hC, hclaim⟩ := exists_driftSuccProb_gt_uniform hp₀ hp₁
  obtain ⟨r₁, hr₁⟩ := exists_nat_gt ((C / (1 - q)) ^ 2)
  refine ⟨max r₀ r₁, le_trans hr₀ (le_max_left _ _), fun {p} hp_ge hp1 s {root} hroot ↦ ?_⟩
  have hsq_gt : C / (1 - q) < Real.sqrt (max r₀ r₁ : ℕ) :=
    (Real.sqrt_sq (div_pos hC (sub_pos.mpr hq1)).le) ▸
      Real.sqrt_lt_sqrt (by positivity) (hr₁.trans_le (by exact_mod_cast le_max_right r₀ r₁))
  have hdiv_lt : C / Real.sqrt (max r₀ r₁ : ℕ) < 1 - q := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have := (div_lt_iff₀ (sub_pos.mpr hq1)).mp hsq_gt; linarith
  linarith [hclaim (le_max_left r₀ r₁) hp_ge hp1 s hroot]

/-- **Lemma 5.1 (`arXiv:1709.10506`, `\label{lema:couplingsk}`)**, uniform coupling form. -/
theorem exists_coupled_biased_srw_uniform {p₀ q : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1)
    (hq_half : 1 / 2 < q) (hq1 : q < 1) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 →
      ∀ (s₀ : BGRWState) {root : ℕ}, root ∈ s₀.verts →
        ∃ π : Measure ((ℕ → BGRWState) × (ℕ → ℤ)),
          IsProbabilityMeasure π ∧
          π.map Prod.fst = bgrwStateLaw s₀ p ∧
          π.map Prod.snd = biasedSRWLaw q ((s₀.distNat s₀.posNat root / r : ℕ) : ℤ) ∧
          π {w | ∀ k : ℕ, (r : ℤ) * w.2 k ≤
            ((w.1 (driftStopTime r root k w.1)).distNat
              (w.1 (driftStopTime r root k w.1)).posNat root : ℤ)} = 1 := by
  obtain ⟨r, hr1, hQ⟩ := exists_uniform_srw_coupling_scale hp₀ hp₁ hq1
  refine ⟨r, hr1, fun {p} hp_ge hp1 s₀ {root} hroot ↦ ?_⟩
  have hq0 : 0 < q := by linarith
  let Φ : ((ℕ → BGRWState) × (ℕ → ℝ)) → ((ℕ → BGRWState) × (ℕ → ℤ)) :=
    fun z ↦ (z.1, fun k ↦ coupledSRW r root p q s₀ k z)
  have hΦ : Measurable Φ :=
    measurable_fst.prodMk (Measurable.of_eval fun k ↦ measurable_coupledSRW r root p q s₀ k)
  let π := (coupledBGRWSRWLaw s₀ p).map Φ
  have hprob : IsProbabilityMeasure π := ⟨by
    rw [Measure.map_apply hΦ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let Good : Set ((ℕ → BGRWState) × (ℕ → ℤ)) := {w | ∀ k : ℕ, (r : ℤ) * w.2 k ≤
    ((w.1 (driftStopTime r root k w.1)).distNat
      (w.1 (driftStopTime r root k w.1)).posNat root : ℤ)}
  have hGood_m : MeasurableSet Good := by
    rw [show Good = ⋂ k : ℕ, {w | (r : ℤ) * w.2 k ≤
        ((w.1 (driftStopTime r root k w.1)).distNat
          (w.1 (driftStopTime r root k w.1)).posNat root : ℤ)} by ext; simp [Good]]
    exact .iInter fun k ↦ measurableSet_le
      (measurable_const.mul ((measurable_pi_apply k).comp measurable_snd))
      ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℤ))).comp
        ((measurable_distNat_posNat root).comp
          ((measurable_eval_driftStopTime r root k).comp measurable_fst)))
  have hzero : coupledBGRWSRWLaw s₀ p (Φ ⁻¹' Good)ᶜ = 0 :=
    ae_iff.mp (ae_coupledBGRWSRWLaw_mul_coupledSRW_le_distNat hr1 p q hroot)
  refine ⟨π, hprob,
    by rw [Measure.map_map measurable_fst hΦ]; exact coupledBGRWSRWLaw_map_fst s₀ p,
    by rw [Measure.map_map measurable_snd hΦ]; exact
      coupledBGRWSRWLaw_map_coupledSRW hq0 hq1.le hroot (fun s hs ↦ hQ hp_ge hp1 s hs), ?_⟩
  rw [Measure.map_apply hΦ hGood_m, ← compl_compl (Φ ⁻¹' Good),
    measure_compl (hGood_m.preimage hΦ).compl (measure_ne_top _ _), hzero, tsub_zero,
    measure_univ]

/-- **Lemma 5.1 (`arXiv:1709.10506`, `\label{lema:couplingsk}`)**, fixed-`p` form. -/
theorem exists_coupled_biased_srw {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ (r : ℕ) (q : ℝ), 1 ≤ r ∧ 1 / 2 < q ∧ q < 1 ∧
      ∀ (s₀ : BGRWState) {root : ℕ}, root ∈ s₀.verts →
        ∃ π : Measure ((ℕ → BGRWState) × (ℕ → ℤ)),
          IsProbabilityMeasure π ∧
          π.map Prod.fst = bgrwStateLaw s₀ p ∧
          π.map Prod.snd = biasedSRWLaw q ((s₀.distNat s₀.posNat root / r : ℕ) : ℤ) ∧
          π {w | ∀ k : ℕ, (r : ℤ) * w.2 k ≤
            ((w.1 (driftStopTime r root k w.1)).distNat
              (w.1 (driftStopTime r root k w.1)).posNat root : ℤ)} = 1 := by
  obtain ⟨r, hr1, h⟩ := exists_coupled_biased_srw_uniform hp0 hp1
    (show (1 : ℝ) / 2 < 2 / 3 by norm_num) (show (2 : ℝ) / 3 < 1 by norm_num)
  exact ⟨r, 2 / 3, hr1, by norm_num, by norm_num, fun s₀ {_} hroot ↦ h le_rfl hp1 s₀ hroot⟩

end Lemma51

/-! ### 4. Proposition 5.12: positive drift and transience (`\label{prop:liminf}`) -/

section Proposition51

/-- Projecting an a.s. property depending only on `z.1` from `coupledBGRWSRWLaw s₀ p` to
`bgrwStateLaw s₀ p` (without requiring measurability of `P`). -/
theorem ae_bgrwStateLaw_of_ae_coupledBGRWSRWLaw {s₀ : BGRWState} {p : ℝ}
    {P : (ℕ → BGRWState) → Prop}
    (h : ∀ᵐ z ∂coupledBGRWSRWLaw s₀ p, P z.1) : ∀ᵐ ω ∂bgrwStateLaw s₀ p, P ω := by
  rw [coupledBGRWSRWLaw_def, ae_iff] at h
  let N := toMeasurable ((bgrwStateLaw s₀ p).prod unifSeqLaw) {z | ¬P z.1}
  have hN_m : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN_sub : {z : (ℕ → BGRWState) × (ℕ → ℝ) | ¬P z.1} ⊆ N := subset_toMeasurable _ _
  have hN_zero : ((bgrwStateLaw s₀ p).prod unifSeqLaw) N = 0 := (measure_toMeasurable _).trans h
  rw [Measure.prod_apply hN_m] at hN_zero
  have hm_sec : Measurable (fun ω : ℕ → BGRWState ↦ unifSeqLaw (Prod.mk ω ⁻¹' N)) := by
    have hsec_eq : ∀ ω, unifSeqLaw (Prod.mk ω ⁻¹' N) =
        ∫⁻ y, N.indicator 1 (ω, y) ∂unifSeqLaw := fun ω ↦ by
      rw [← lintegral_indicator_one (hN_m.preimage measurable_prodMk_left)]; rfl
    simp_rw [hsec_eq]
    exact (measurable_const.indicator hN_m).lintegral_prod_right' (ν := unifSeqLaw)
  filter_upwards [(lintegral_eq_zero_iff hm_sec).mp hN_zero] with ω hω
  by_contra hnot
  have huniv : Prod.mk ω ⁻¹' N = Set.univ := eq_univ_of_forall fun y ↦ hN_sub hnot
  rw [huniv, measure_univ] at hω; exact one_ne_zero hω

private lemma integral_bernoulliPM1_cast (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∫ a : ℤ, (a : ℝ) ∂bernoulliPM1 q = 2 * q - 1 := by
  have hi : Integrable (fun a : ℤ ↦ (a : ℝ)) (Measure.dirac (1 : ℤ)) := integrable_dirac (by simp)
  have hi' : Integrable (fun a : ℤ ↦ (a : ℝ)) (Measure.dirac (-1 : ℤ)) :=
    integrable_dirac (by simp)
  rw [bernoulliPM1_def, clampProb_eq_self hq0 hq1,
    integral_add_measure (hi.smul_measure ENNReal.ofReal_ne_top)
      (hi'.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]; simp; ring

/-- Uniform eventually-linear positive drift bound (`c * n ≤ dist_{T_n}(X_n, root)`
eventually). -/
theorem exists_eventually_distNat_ge_linear_uniform {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 →
      ∀ (s₀ : BGRWState) {root : ℕ}, root ∈ s₀.verts →
        ∀ᵐ ω ∂bgrwStateLaw s₀ p,
          ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ ((ω n).distNat (ω n).posNat root : ℝ) := by
  obtain ⟨r, hr1, hQ⟩ := exists_uniform_srw_coupling_scale (q := 2 / 3) hp₀ hp₁ (by norm_num)
  let M := driftMaxStep r; have hM1 : 1 ≤ M := one_le_driftMaxStep r
  let c : ℝ := (r : ℝ) / (12 * (M : ℝ)); have hc_pos : 0 < c := by dsimp only [c]; positivity
  refine ⟨c, hc_pos, fun {p} hp_ge hp1 s₀ {root} hroot ↦ ?_⟩
  let P := coupledBGRWSRWLaw s₀ p
  let X : ℕ → ((ℕ → BGRWState) × (ℕ → ℝ)) → ℝ := fun k z ↦ (srwIncrement r root p (2 / 3) k z : ℝ)
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦
    (Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
      (measurable_srwIncrement r root p (2 / 3) k)
  have hX0_int : Integrable (X 0) P :=
    Integrable.of_bound (hX_meas 0).aestronglyMeasurable 1 <| ae_of_all _ fun z ↦ by
      dsimp only [X, srwIncrement]; split_ifs <;> norm_num
  have hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) X) := fun i j hij ↦
    ((iIndepFun_srwIncrement (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 : ℝ) / 3 ≤ 1) hroot
      (fun s hs ↦ hQ hp_ge hp1 s hs)).comp (fun _ ↦ (Int.cast : ℤ → ℝ))
      fun _ ↦ Measurable.of_discrete).indepFun hij
  have hident : ∀ k, IdentDistrib (X k) (X 0) P P := fun k ↦
    (identDistrib_srwIncrement (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 : ℝ) / 3 ≤ 1)
      hroot (fun s hs ↦ hQ hp_ge hp1 s hs) k 0).comp
      (Measurable.of_discrete (f := (Int.cast : ℤ → ℝ)))
  have hmean : ∫ z, X 0 z ∂P = 1 / 3 := by
    rw [← integral_map (measurable_srwIncrement r root p (2 / 3) 0).aemeasurable
        (Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).aestronglyMeasurable,
      (hasLaw_srwIncrement (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 : ℝ) / 3 ≤ 1) hroot
        (fun s hs ↦ hQ hp_ge hp1 s hs) 0).map_eq,
      integral_bernoulliPM1_cast (2 / 3) (by norm_num) (by norm_num)]; norm_num
  have hslln := ProbabilityTheory.strong_law_ae_real X hX0_int hindep hident; rw [hmean] at hslln
  have hae_lip : ∀ᵐ z ∂P, ∀ t : ℕ, |((z.1 (t + 1)).distNat (z.1 (t + 1)).posNat root : ℤ) -
      ((z.1 t).distNat (z.1 t).posNat root : ℤ)| ≤ 1 := by
    dsimp only [P]; rw [coupledBGRWSRWLaw_def]
    exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_bgrwStateLaw_abs_distNat_sub_le_one s₀ p hroot)
  refine ae_bgrwStateLaw_of_ae_coupledBGRWSRWLaw ?_
  filter_upwards [hslln, ae_coupledBGRWSRWLaw_mul_coupledSRW_le_distNat hr1 p (2 / 3) hroot,
    hae_lip] with z hlim hdom hlip
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (hlim.eventually (Ici_mem_nhds (show (1 : ℝ) / 6 < 1 / 3 by norm_num)))
  let K := max K₀ 13; rw [eventually_atTop]
  refine ⟨driftStopTime r root K z.1 + 1, fun n hn ↦ ?_⟩
  have hex_k : ∃ j : ℕ, n < driftStopTime r root j z.1 :=
    ⟨n + 1, (Nat.lt_succ_self n).trans_le (le_driftStopTime r root (n + 1) z.1)⟩
  let j := Nat.find hex_k; have hj_gt : n < driftStopTime r root j z.1 := Nat.find_spec hex_k
  have hj_pos : 1 ≤ j := by
    by_contra! hj0; have hj_eq : j = 0 := by omega
    simp [hj_eq] at hj_gt
  let k := j - 1
  have hk_le_n : driftStopTime r root k z.1 ≤ n :=
    not_lt.mp (Nat.find_min hex_k (by omega : k < j))
  have hn_lt_k1 : n < driftStopTime r root (k + 1) z.1 := by
    simpa [show k + 1 = j by omega] using hj_gt
  have hK_le_k : K ≤ k := by
    by_contra! hlt
    have : driftStopTime r root (k + 1) z.1 ≤ driftStopTime r root K z.1 :=
      driftStopTime_mono r root z.1 (by omega)
    omega
  have hk13_r : (13 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hK_le_k
  have hSk_ge : (k : ℝ) / 6 ≤ (coupledSRW r root p (2 / 3) s₀ k z : ℝ) := by
    have hdiv := hK₀ k (le_trans (le_max_left _ _) hK_le_k)
    have hsum_ge : (k : ℝ) / 6 ≤ ∑ i ∈ Finset.range k, X i z := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))).mp hdiv; linarith
    rw [coupledSRW_def, Int.cast_add, Int.cast_sum]
    exact hsum_ge.trans (le_add_of_nonneg_left (by exact_mod_cast Nat.zero_le _))
  have hd_σk : (r : ℝ) * ((k : ℝ) / 6) ≤
      ((z.1 (driftStopTime r root k z.1)).distNat
        (z.1 (driftStopTime r root k z.1)).posNat root : ℝ) := by
    have hd_z : ((r : ℤ) * coupledSRW r root p (2 / 3) s₀ k z : ℝ) ≤
        ((z.1 (driftStopTime r root k z.1)).distNat
          (z.1 (driftStopTime r root k z.1)).posNat root : ℝ) := by exact_mod_cast hdom k
    push_cast at hd_z; exact (mul_le_mul_of_nonneg_left hSk_ge (Nat.cast_nonneg r)).trans hd_z
  have hex := abs_distNat_sub_le_of_mem_driftBlock hr1 hlip hk_le_n hn_lt_k1.le
  have hd_n : ((z.1 (driftStopTime r root k z.1)).distNat
      (z.1 (driftStopTime r root k z.1)).posNat root : ℝ) - (r : ℝ) ≤
      ((z.1 n).distNat (z.1 n).posNat root : ℝ) := by
    rw [abs_le] at hex
    exact_mod_cast (by omega : ((z.1 (driftStopTime r root k z.1)).distNat
      (z.1 (driftStopTime r root k z.1)).posNat root : ℤ) - (r : ℤ) ≤
        ((z.1 n).distNat (z.1 n).posNat root : ℤ))
  have hn_le_M : (n : ℝ) ≤ (M : ℝ) * ((k : ℝ) + 1) := by
    simpa [Nat.cast_mul, Nat.cast_add] using (show (n : ℝ) ≤ ((M * (k + 1) : ℕ) : ℝ) by
      exact_mod_cast hn_lt_k1.le.trans (driftStopTime_le_mul r root (k + 1) z.1))
  have hlin : ((r : ℝ) / 12) * ((k : ℝ) + 1) ≤ (r : ℝ) * ((k : ℝ) / 6) - (r : ℝ) := by
    have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; nlinarith
  calc c * (n : ℝ) ≤ ((r : ℝ) / (12 * (M : ℝ))) * ((M : ℝ) * ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hn_le_M hc_pos.le
    _ = ((r : ℝ) / 12) * ((k : ℝ) + 1) := by
        have hM_ne : (M : ℝ) ≠ 0 := by positivity
        field_simp
    _ ≤ ((z.1 n).distNat (z.1 n).posNat root : ℝ) := by linarith

/-- **Proposition 5.12 (`arXiv:1709.10506`, `\label{prop:liminf}`)**, uniform-in-`p ∈ [p₀, 1]`
form. -/
theorem exists_liminf_distNat_div_ge_uniform {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 →
      ∀ (s₀ : BGRWState) {root : ℕ}, root ∈ s₀.verts →
        ∀ᵐ ω ∂bgrwStateLaw s₀ p,
          c ≤ Filter.liminf
            (fun n : ℕ ↦ ((ω n).distNat (ω n).posNat root : ℝ) / (n : ℝ)) Filter.atTop := by
  obtain ⟨c, hc, hev⟩ := exists_eventually_distNat_ge_linear_uniform hp₀ hp₁
  refine ⟨c, hc, fun {p} hp_ge hp1 s₀ {root} hroot ↦ ?_⟩
  filter_upwards [hev hp_ge hp1 s₀ hroot, bgrwStateLaw_ae_zero s₀ p,
    ae_bgrwStateLaw_abs_distNat_sub_le_one s₀ p hroot] with ω hlin h0 hlip
  have hupper : ∀ n : ℕ, (ω n).distNat (ω n).posNat root ≤ s₀.distNat s₀.posNat root + n := by
    intro n; induction n with
    | zero => simp [h0]
    | succ n ih => have hs := hlip n; rw [abs_le] at hs; omega
  refine Filter.le_liminf_of_eventually_mem_Icc (b := (s₀.distNat s₀.posNat root : ℝ) + 1) ?_
  filter_upwards [hlin, eventually_ge_atTop 1] with n hn_ge hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  refine ⟨(le_div_iff₀ hn_pos).mpr hn_ge, (div_le_iff₀ hn_pos).mpr ?_⟩
  have hub : ((ω n).distNat (ω n).posNat root : ℝ) ≤
      (s₀.distNat s₀.posNat root : ℝ) + (n : ℝ) := by exact_mod_cast hupper n
  have hd_nn : (0 : ℝ) ≤ (s₀.distNat s₀.posNat root : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **Proposition 5.12 (`arXiv:1709.10506`, `\label{prop:liminf}`)**, fixed-`p` form. -/
theorem exists_liminf_distNat_div_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (s₀ : BGRWState) {root : ℕ}, root ∈ s₀.verts →
      ∀ᵐ ω ∂bgrwStateLaw s₀ p,
        c ≤ Filter.liminf
          (fun n : ℕ ↦ ((ω n).distNat (ω n).posNat root : ℝ) / (n : ℝ)) Filter.atTop := by
  obtain ⟨c, hc, h⟩ := exists_liminf_distNat_div_ge_uniform hp0 hp1
  exact ⟨c, hc, fun s₀ {_} hroot ↦ h le_rfl hp1 s₀ hroot⟩

/-- Almost-sure transience of the walker (`positivedrift.tex:5-6`). -/
theorem ae_tendsto_distNat_atTop {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (s₀ : BGRWState)
    {root : ℕ} (hroot : root ∈ s₀.verts) :
    ∀ᵐ ω ∂bgrwStateLaw s₀ p,
      Tendsto (fun n : ℕ ↦ (ω n).distNat (ω n).posNat root) atTop atTop := by
  obtain ⟨c, hc, hev⟩ := exists_eventually_distNat_ge_linear_uniform hp0 hp1
  filter_upwards [hev le_rfl hp1 s₀ hroot] with ω hlin
  rw [tendsto_atTop_atTop]; intro B
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hlin
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((B : ℝ) / c)
  refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  have h1 := hN₀ n (le_trans (le_max_left _ _) hn)
  have h2 : (B : ℝ) < c * (n : ℝ) := by
    have : (B : ℝ) / c < (n : ℝ) :=
      hN₁.trans_le (by exact_mod_cast le_trans (le_max_right _ _) hn)
    rw [mul_comm]; exact (div_lt_iff₀ hc).mp this
  exact_mod_cast (h2.trans_le h1).le

end Proposition51

end Papers.arxiv_1709_10506
