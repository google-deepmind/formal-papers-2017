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
public import Papers.arxiv_1709_10506.Model

import PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_1709_10506.AppendixStochDom

/-!
# BGRW Trajectory Invariants, Admissible Exponents, and One-Unit Growth

Formalizes (under standard Lean axioms) the foundational half of Section 3 of Figueiredo,
Iacobelli, Oliveira, Reed, and Ribeiro (`arXiv:1709.10506`): almost-sure trajectory invariants
and stopped-filtration helpers for `bgrwStateLaw`, admissible polylogarithmic stretch exponents
`M > 0` (Definition 3.1), base-case admissibility `M = 1 / 2` (Proposition 3.1), and the core
`(log n) ^ M`-denominator one-unit distance growth estimate from polylogarithmic distance via
geodesic projection harmonicity (Claim 3.1).

## Source correspondence

- `nontrivialdistance_giulio.tex` (`arXiv:1709.10506`, §3):
  - `\label{def:admissible}` (lines 21–24): `IsAdmissible`, `IsUniformAdmissible`.
  - `\label{prop:easypart}` (line 32 & §3.1, lines 57–107): `isUniformAdmissible_one_half`,
    `isAdmissible_one_half`.
  - `\label{claim:growby1}` (§3.2, lines 113–200): `exists_distNat_eq_add_one_ge_pow_uniform`,
    `exists_distNat_eq_add_one_ge_pow`.
-/

public section

namespace Papers.arxiv_1709_10506

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Trajectory invariants and stopped filtration on `bgrwStateLaw` -/

section TrajectoryInvariants

private lemma mSet_nat {α : Type*} {m : MeasurableSpace α} {f : α → ℕ} (hf : Measurable[m] f)
    (P : ℕ → Prop) : MeasurableSet[m] {x | P (f x)} :=
  hf (MeasurableSet.of_discrete (s := {n : ℕ | P n}))
private lemma mSet_nat₂ {α : Type*} {m : MeasurableSpace α} {f g : α → ℕ}
    (hf : Measurable[m] f) (hg : Measurable[m] g) (R : ℕ → ℕ → Prop) :
    MeasurableSet[m] {x | R (f x) (g x)} :=
  (hf.prodMk hg) (MeasurableSet.of_discrete (s := {p : ℕ × ℕ | R p.1 p.2}))
private def BGRWStep (s s' : BGRWState) : Prop :=
  s.verts ⊆ s'.verts ∧ s'.verts ⊆ insert s.freshVertex s.verts ∧
    (∀ u ∈ s.verts, ∀ v ∈ s.verts, s'.distNat u v = s.distNat u v) ∧
    (s'.posNat = s.posNat ∨ s'.adjNat s.posNat s'.posNat)
private lemma measurableSet_bgrwStep_pair {α : Type*} [MeasurableSpace α]
    {f g : α → BGRWState} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | BGRWStep (f x) (g x)} := by
  have mV : ∀ u, MeasurableSet {x | u ∈ (f x).verts} ∧ MeasurableSet {x | u ∈ (g x).verts} :=
    fun u ↦ ⟨(measurableSet_mem_verts u).preimage hf, (measurableSet_mem_verts u).preimage hg⟩
  have h1 : MeasurableSet {x | (f x).verts ⊆ (g x).verts} :=
    (show {x | (f x).verts ⊆ (g x).verts} = ⋂ u, {x | u ∈ (f x).verts}ᶜ ∪ {x | u ∈ (g x).verts}
      by ext x; simp [Set.subset_def, imp_iff_not_or]) ▸
      .iInter fun u ↦ (mV u).1.compl.union (mV u).2
  have h2 : MeasurableSet {x | (g x).verts ⊆ insert (f x).freshVertex (f x).verts} :=
    (show {x | (g x).verts ⊆ insert (f x).freshVertex (f x).verts} = ⋂ u,
        {x | u ∈ (g x).verts}ᶜ ∪ ({x | (f x).freshVertex = u} ∪ {x | u ∈ (f x).verts}) by
      ext x; simp [Set.subset_def, imp_iff_not_or, eq_comm]) ▸ .iInter fun u ↦
        (mV u).2.compl.union ((mSet_nat (measurable_freshVertex.comp hf) (· = u)).union (mV u).1)
  have h3 : MeasurableSet {x | ∀ u ∈ (f x).verts, ∀ v ∈ (f x).verts,
      (g x).distNat u v = (f x).distNat u v} := by
    rw [show {x | ∀ u ∈ (f x).verts, ∀ v ∈ (f x).verts, (g x).distNat u v = (f x).distNat u v} =
        ⋂ u, ⋂ v, ({x | u ∈ (f x).verts} ∩ {x | v ∈ (f x).verts})ᶜ ∪
          {x | (g x).distNat u v = (f x).distNat u v} by
      ext x; simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_inter_iff]
      exact ⟨fun h u v ↦ imp_iff_not_or.mp fun ⟨hu, hv⟩ ↦ h u hu v hv,
        fun h u hu v hv ↦ (h u v).resolve_left (not_not.mpr ⟨hu, hv⟩)⟩]
    exact .iInter fun u ↦ .iInter fun v ↦ ((mV u).1.inter (mV v).1).compl.union
      (mSet_nat₂ ((measurable_distNat u v).comp hg) ((measurable_distNat u v).comp hf) (· = ·))
  have h4 : MeasurableSet {x | (g x).posNat = (f x).posNat ∨
      (g x).adjNat (f x).posNat (g x).posNat} := by
    rw [show {x | (g x).posNat = (f x).posNat ∨ (g x).adjNat (f x).posNat (g x).posNat} =
        {x | (g x).posNat = (f x).posNat} ∪ ⋃ u, ⋃ v,
          ({x | (f x).posNat = u} ∩ {x | (g x).posNat = v}) ∩ {x | (g x).adjNat u v} by
      ext x; simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff]
      exact ⟨fun h ↦ h.elim Or.inl fun ha ↦ Or.inr ⟨_, _, ⟨rfl, rfl⟩, ha⟩,
        fun h ↦ h.elim Or.inl fun ⟨_, _, ⟨h1, h2⟩, ha⟩ ↦ Or.inr (h1 ▸ h2 ▸ ha)⟩]
    exact (mSet_nat₂ (measurable_posNat.comp hg) (measurable_posNat.comp hf) (· = ·)).union
      (.iUnion fun u ↦ .iUnion fun v ↦ ((mSet_nat (measurable_posNat.comp hf) (· = u)).inter
        (mSet_nat (measurable_posNat.comp hg) (· = v))).inter
        ((measurableSet_adjNat u v).preimage hg))
  exact (show {x | BGRWStep (f x) (g x)} = ({x | (f x).verts ⊆ (g x).verts} ∩
      {x | (g x).verts ⊆ insert (f x).freshVertex (f x).verts}) ∩
      ({x | ∀ u ∈ (f x).verts, ∀ v ∈ (f x).verts, (g x).distNat u v = (f x).distNat u v} ∩
        {x | (g x).posNat = (f x).posNat ∨ (g x).adjNat (f x).posNat (g x).posNat}) by
    ext x; simp [BGRWStep, and_assoc]) ▸ (h1.inter h2).inter (h3.inter h4)
private lemma bgrwKernel_not_bgrwStep (p : ℝ) (s : BGRWState) :
    bgrwKernel p s {s' | ¬BGRWStep s s'} = 0 := by
  let Bad : Set BGRWState := {s' | ¬BGRWStep s s'}
  have hm : MeasurableSet Bad :=
    (measurableSet_bgrwStep_pair measurable_const measurable_id).compl
  have hleaf : ∀ z ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
      BGRWStep s (s.addLeafAtPos.jumpTo z) := fun z hz ↦
    ⟨by rw [BGRWState.verts_jumpTo, s.verts_addLeafAtPos]; exact subset_insert _ _,
     by rw [BGRWState.verts_jumpTo, s.verts_addLeafAtPos],
     fun u hu v hv ↦ by rw [BGRWState.distNat_jumpTo, s.distNat_addLeafAtPos_of_mem hu hv],
     Or.inr (by rw [s.addLeafAtPos.posNat_jumpTo_of_mem
       (s.addLeafAtPos.mem_of_mem_neighborFinsetNat hz), BGRWState.adjNat_jumpTo]; exact
       s.addLeafAtPos.mem_neighborFinsetNat.mp hz)⟩
  rw [← lintegral_indicator_one hm, lintegral_bgrwKernel,
    Finset.sum_eq_zero fun z hz ↦ by simp [Bad, hleaf z hz], zero_add]
  split_ifs
  · simp [Bad,
      show BGRWStep s s from ⟨Subset.rfl, subset_insert _ _, fun _ _ _ _ ↦ rfl, .inl rfl⟩]
  · exact Finset.sum_eq_zero fun z hz ↦ by
      have hs : BGRWStep s (s.jumpTo z) := ⟨by simp, by simp [subset_insert],
        fun _ _ _ _ ↦ by simp, Or.inr (by
          rw [s.posNat_jumpTo_of_mem (s.mem_of_mem_neighborFinsetNat hz), BGRWState.adjNat_jumpTo]
          exact s.mem_neighborFinsetNat.mp hz)⟩
      simp [Bad, hs]
private lemma ae_bgrwStateLaw_bgrwStep (s₀ : BGRWState) (p : ℝ) :
    ∀ᵐ ω ∂bgrwStateLaw s₀ p, ω 0 = s₀ ∧ ∀ t : ℕ, BGRWStep (ω t) (ω (t + 1)) := by
  let B : Set (ℕ → BGRWState) := {η | ¬BGRWStep (η 0) (η 1)}
  have hB : MeasurableSet B :=
    (measurableSet_bgrwStep_pair (measurable_pi_apply 0) (measurable_pi_apply 1)).compl
  have h01 : ∀ s : BGRWState, bgrwStateLaw s p B = 0 := fun s ↦ by
    let C : Set BGRWState := {s' | ¬BGRWStep s s'}
    have hC : MeasurableSet C :=
      (measurableSet_bgrwStep_pair measurable_const measurable_id).compl
    have hae : B =ᵐ[bgrwStateLaw s p] (univ ∩ (fun η ↦ η 1) ⁻¹' C) := by
      filter_upwards [bgrwStateLaw_ae_zero s p] with η hη; simp [B, C, hη]
    rw [measure_congr hae, bgrwStateLaw_def,
      bgrwLaw_inter_eval_succ (Measure.dirac s) p 0 .univ hC, Measure.restrict_univ,
      ← bgrwStateLaw_def, lintegral_congr_ae (g := fun _ ↦ 0) (by
        filter_upwards [bgrwStateLaw_ae_zero s p] with η hη
        rw [hη]; exact bgrwKernel_not_bgrwStep p s), lintegral_zero]
  have hall : ∀ᵐ ω ∂bgrwStateLaw s₀ p, ∀ t : ℕ, BGRWStep (ω t) (ω (t + 1)) := by
    rw [ae_all_iff]; intro t; rw [ae_iff, show {ω : ℕ → BGRWState | ¬BGRWStep (ω t) (ω (t + 1))} =
        univ ∩ (fun ω k ↦ ω (t + k)) ⁻¹' B by ext ω; simp [B], bgrwStateLaw_def,
      bgrwLaw_inter_shift_eq_setLIntegral (Measure.dirac s₀) p t .univ hB, Measure.restrict_univ]
    simp_rw [h01]; exact lintegral_zero
  filter_upwards [bgrwStateLaw_ae_zero s₀ p, hall] with ω h0 ht using ⟨h0, ht⟩
private lemma bgrwStep_abs_distNat_sub_le_one {s s' : BGRWState} (h : BGRWStep s s') {y : ℕ}
    (hy : y ∈ s.verts) : |(s'.distNat s'.posNat y : ℤ) - (s.distNat s.posNat y : ℤ)| ≤ 1 := by
  have hy' := h.1 hy; have hp' := h.1 s.posNat_mem_verts
  rw [← h.2.2.1 s.posNat s.posNat_mem_verts y hy]
  rcases h.2.2.2 with heq | hadj; · simp [heq]
  have := s'.distNat_triangle (s'.adjNat_mem_right hadj) hp' hy'
  have := s'.distNat_triangle hp' (s'.adjNat_mem_right hadj) hy'
  have := s'.distNat_eq_one_iff_adjNat.mpr hadj
  have := s'.distNat_eq_one_iff_adjNat.mpr (BGRWState.adjNat_symm hadj)
  rw [abs_le]; omega
private lemma verts_subset_of_steps {ω : ℕ → BGRWState}
    (hstep : ∀ t : ℕ, BGRWStep (ω t) (ω (t + 1))) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (ω t₁).verts ⊆ (ω t₂).verts := by
  induction hle with | refl => exact Subset.rfl | step _ ih => exact ih.trans (hstep _).1
private lemma steps_distNat_eq {ω : ℕ → BGRWState}
    (hstep : ∀ t : ℕ, BGRWStep (ω t) (ω (t + 1))) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) {u v : ℕ}
    (hu : u ∈ (ω t₁).verts) (hv : v ∈ (ω t₁).verts) :
    (ω t₂).distNat u v = (ω t₁).distNat u v := by
  induction hle with
  | refl => rfl
  | @step m hle' ih => rw [(hstep m).2.2.1 _ (verts_subset_of_steps hstep hle' hu)
      _ (verts_subset_of_steps hstep hle' hv), ih]

/-- Almost surely under `bgrwStateLaw s₀ p`, `ω 0 = s₀`, vertex sets grow monotonically along
the trajectory, and finiteness of `s₀` is preserved at all times. -/
theorem ae_bgrwStateLaw_verts_mono (s₀ : BGRWState) (p : ℝ) :
    ∀ᵐ ω ∂bgrwStateLaw s₀ p, ω 0 = s₀ ∧ (∀ t : ℕ, (ω t).verts ⊆ (ω (t + 1)).verts) ∧
      (∀ t : ℕ, s₀.verts ⊆ (ω t).verts) ∧ (IsFiniteBGRW s₀ → ∀ t : ℕ, IsFiniteBGRW (ω t)) := by
  filter_upwards [ae_bgrwStateLaw_bgrwStep s₀ p] with ω ⟨h0, hstep⟩
  refine ⟨h0, fun t ↦ (hstep t).1,
    fun t ↦ h0 ▸ verts_subset_of_steps hstep (Nat.zero_le t), fun hfin t ↦ ?_⟩
  induction t with
  | zero => exact h0.symm ▸ hfin
  | succ t ih => exact (ih.insert (ω t).freshVertex).subset (hstep t).2.1

/-- Almost surely under `bgrwStateLaw s₀ p`, pairwise distances between existing vertices of `s₀`
remain invariant at all times `t : ℕ`. -/
theorem ae_bgrwStateLaw_distNat_eq (s₀ : BGRWState) (p : ℝ) :
    ∀ᵐ ω ∂bgrwStateLaw s₀ p,
      ∀ (t : ℕ) {u v : ℕ}, u ∈ s₀.verts → v ∈ s₀.verts → (ω t).distNat u v = s₀.distNat u v := by
  filter_upwards [ae_bgrwStateLaw_bgrwStep s₀ p] with ω ⟨h0, hstep⟩ t u v hu hv
  have h := steps_distNat_eq hstep (Nat.zero_le t) (h0.symm ▸ hu) (h0.symm ▸ hv); rwa [h0] at h

/-- Almost surely under `bgrwStateLaw s₀ p`, for any vertex `y ∈ s₀.verts`, the walker's graph
distance to `y` changes by at most `1` at every step `t → t + 1`. -/
theorem ae_bgrwStateLaw_abs_distNat_sub_le_one (s₀ : BGRWState) (p : ℝ) {y : ℕ}
    (hy : y ∈ s₀.verts) : ∀ᵐ ω ∂bgrwStateLaw s₀ p, ∀ t : ℕ,
      |((ω (t + 1)).distNat (ω (t + 1)).posNat y : ℤ) -
        ((ω t).distNat (ω t).posNat y : ℤ)| ≤ 1 := by
  filter_upwards [ae_bgrwStateLaw_bgrwStep s₀ p] with ω ⟨h0, hstep⟩ t
  exact bgrwStep_abs_distNat_sub_le_one (hstep t)
    (verts_subset_of_steps hstep (Nat.zero_le t) (h0.symm ▸ hy))

private lemma fAdapt {t r : ℕ} (htr : t ≤ r) :
    Measurable[bgrwFiltration r] (fun ω : ℕ → BGRWState ↦ ω t) :=
  (adapted_bgrwFiltration t).mono (bgrwFiltration.mono htr) le_rfl

/-- Stopped `σ`-algebra associated with a finite `ℕ`-valued stopping time `τ` of
`bgrwFiltration`. -/
@[instance_reducible]
def natStoppedSigma (τ : (ℕ → BGRWState) → ℕ)
    (hτ : ∀ k : ℕ, MeasurableSet[bgrwFiltration k] {ω | τ ω = k}) :
    MeasurableSpace (ℕ → BGRWState) where
  MeasurableSet' A := ∀ k : ℕ, MeasurableSet[bgrwFiltration k] (A ∩ {ω | τ ω = k})
  measurableSet_empty k := by simp
  measurableSet_compl A hA k := by
    rw [show Aᶜ ∩ {ω | τ ω = k} = {ω | τ ω = k} \ (A ∩ {ω | τ ω = k}) by
      ext ω; simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]; tauto]
    exact (hτ k).diff (hA k)
  measurableSet_iUnion f hf k := by rw [iUnion_inter]; exact .iUnion fun i ↦ hf i k

@[simp] theorem measurableSet_natStoppedSigma_iff {τ : (ℕ → BGRWState) → ℕ}
    (hτ : ∀ k : ℕ, MeasurableSet[bgrwFiltration k] {ω | τ ω = k}) {A : Set (ℕ → BGRWState)} :
    MeasurableSet[natStoppedSigma τ hτ] A ↔
      ∀ k : ℕ, MeasurableSet[bgrwFiltration k] (A ∩ {ω | τ ω = k}) := by rfl

/-- Every `natStoppedSigma τ hτ`-measurable event is measurable in the ambient product
`σ`-algebra. -/
theorem natStoppedSigma_le {τ : (ℕ → BGRWState) → ℕ}
    (hτ : ∀ k : ℕ, MeasurableSet[bgrwFiltration k] {ω | τ ω = k}) :
    natStoppedSigma τ hτ ≤ (inferInstance : MeasurableSpace (ℕ → BGRWState)) := fun A hA ↦
  (show A = ⋃ k, A ∩ {ω | τ ω = k} by ext ω; simp) ▸ .iUnion fun k ↦ bgrwFiltration.le k _ (hA k)

/-- Monotonicity of `natStoppedSigma` under pointwise dominance `τ₁ ≤ τ₂` of stopping times. -/
theorem natStoppedSigma_mono {τ₁ τ₂ : (ℕ → BGRWState) → ℕ}
    (hτ₁ : ∀ k : ℕ, MeasurableSet[bgrwFiltration k] {ω | τ₁ ω = k})
    (hτ₂ : ∀ k : ℕ, MeasurableSet[bgrwFiltration k] {ω | τ₂ ω = k})
    (hle : ∀ ω, τ₁ ω ≤ τ₂ ω) : natStoppedSigma τ₁ hτ₁ ≤ natStoppedSigma τ₂ hτ₂ := fun A hA k ↦ by
  rw [show A ∩ {ω | τ₂ ω = k} =
      (⋃ r ∈ Finset.range (k + 1), A ∩ {ω | τ₁ ω = r}) ∩ {ω | τ₂ ω = k} by
    ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, Finset.mem_range]
    exact ⟨fun ⟨ha, hk⟩ ↦ ⟨⟨τ₁ ω, Nat.lt_succ_of_le (hk ▸ hle ω), ha, rfl⟩, hk⟩,
      fun ⟨⟨_, _, ha, _⟩, hk⟩ ↦ ⟨ha, hk⟩⟩]
  exact (Finset.measurableSet_biUnion _ fun r hr ↦
    bgrwFiltration.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) _ (hA r)).inter (hτ₂ k)

/-- Upper strong-Markov bound for `ℕ`-valued stopping times on `bgrwStateLaw`. -/
theorem bgrwStateLaw_real_inter_shift_stopping_le (s₀ : BGRWState) (p : ℝ)
    {τ : (ℕ → BGRWState) → ℕ} {A : Set (ℕ → BGRWState)}
    (hA : ∀ k : ℕ, MeasurableSet[bgrwFiltration k] (A ∩ {ω | τ ω = k}))
    {B : Set (ℕ → BGRWState)} (hB : MeasurableSet B) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ᵐ ω ∂bgrwStateLaw s₀ p, ω ∈ A → (bgrwStateLaw (ω (τ ω)) p).real B ≤ c) :
    (bgrwStateLaw s₀ p).real (A ∩ {ω | (fun k ↦ ω (τ ω + k)) ∈ B}) ≤
      c * (bgrwStateLaw s₀ p).real A := by
  have hAm : MeasurableSet A := (show A = ⋃ k, A ∩ {ω | τ ω = k} by ext ω; simp) ▸
    .iUnion fun k ↦ bgrwFiltration.le k _ (hA k)
  have htr := ENNReal.toReal_mono (by finiteness) (show bgrwStateLaw s₀ p
      (A ∩ {ω | (fun k ↦ ω (τ ω + k)) ∈ B}) ≤ ENNReal.ofReal c * bgrwStateLaw s₀ p A by
    rw [bgrwStateLaw_def, bgrwLaw_inter_shift_stopping_nat (Measure.dirac s₀) p hA hB,
      ← bgrwStateLaw_def, ← setLIntegral_const]
    refine lintegral_mono_ae ((ae_restrict_iff' hAm).mpr ?_)
    filter_upwards [hc] with ω hω hωA
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ B)]; exact ENNReal.ofReal_le_ofReal (hω hωA))
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0, ← Measure.real, ← Measure.real] at htr

/-- Lower strong-Markov bound for `ℕ`-valued stopping times on `bgrwStateLaw`. -/
theorem bgrwStateLaw_real_inter_shift_stopping_ge (s₀ : BGRWState) (p : ℝ)
    {τ : (ℕ → BGRWState) → ℕ} {A : Set (ℕ → BGRWState)}
    (hA : ∀ k : ℕ, MeasurableSet[bgrwFiltration k] (A ∩ {ω | τ ω = k}))
    {B : Set (ℕ → BGRWState)} (hB : MeasurableSet B) {c : ℝ}
    (hc : ∀ᵐ ω ∂bgrwStateLaw s₀ p, ω ∈ A → c ≤ (bgrwStateLaw (ω (τ ω)) p).real B) :
    c * (bgrwStateLaw s₀ p).real A ≤
      (bgrwStateLaw s₀ p).real (A ∩ {ω | (fun k ↦ ω (τ ω + k)) ∈ B}) := by
  by_cases hc0 : 0 ≤ c
  · have hAm : MeasurableSet A := (show A = ⋃ k, A ∩ {ω | τ ω = k} by ext ω; simp) ▸
      .iUnion fun k ↦ bgrwFiltration.le k _ (hA k)
    have htr := ENNReal.toReal_mono (measure_ne_top _ _) (show ENNReal.ofReal c *
        bgrwStateLaw s₀ p A ≤ bgrwStateLaw s₀ p (A ∩ {ω | (fun k ↦ ω (τ ω + k)) ∈ B}) by
      rw [bgrwStateLaw_def, bgrwLaw_inter_shift_stopping_nat (Measure.dirac s₀) p hA hB,
        ← bgrwStateLaw_def, ← setLIntegral_const]
      refine lintegral_mono_ae ((ae_restrict_iff' hAm).mpr ?_)
      filter_upwards [hc] with ω hω hωA
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ B)]; exact ENNReal.ofReal_le_ofReal (hω hωA))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0, ← Measure.real, ← Measure.real] at htr
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc0) measureReal_nonneg).trans
      measureReal_nonneg

private lemma bgrwStateLaw_real_step_distNat_add_one_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (s : BGRWState) {y : ℕ} (hys : y ∈ s.verts) : p / 2 ≤ (bgrwStateLaw s p).real
      {η | (η 1).distNat (η 1).posNat y = s.distNat s.posNat y + 1} := by
  let C : Set BGRWState := {s' | s'.distNat s'.posNat y = s.distNat s.posNat y + 1}
  have hC : MeasurableSet C :=
    mSet_nat (measurable_distNat_posNat y) (· = s.distNat s.posNat y + 1)
  have hm : bgrwStateLaw s p ((fun η : ℕ → BGRWState ↦ η 1) ⁻¹' C) = bgrwKernel p s C := by
    rw [← univ_inter ((fun η : ℕ → BGRWState ↦ η 1) ⁻¹' C), bgrwStateLaw_def,
      bgrwLaw_inter_eval_succ (Measure.dirac s) p 0 .univ hC, Measure.restrict_univ,
      ← bgrwStateLaw_def, lintegral_congr_ae (by
        filter_upwards [bgrwStateLaw_ae_zero s p] with η hη using by rw [hη]),
      lintegral_const, measure_univ, mul_one]
  change p / 2 ≤ (bgrwStateLaw s p).real ((fun η : ℕ → BGRWState ↦ η 1) ⁻¹' C)
  rw [show (bgrwStateLaw s p).real ((fun η : ℕ → BGRWState ↦ η 1) ⁻¹' C) = (bgrwKernel p s).real C
    by simp [Measure.real, hm]]
  exact bgrwKernel_real_distNat_eq_add_one_ge hp0 hp1 s hys

end TrajectoryInvariants

/-! ### 2. Admissible polylogarithmic stretch exponents (Definition 3.1) -/

section Admissible

/-- An exponent `M : ℝ` is **admissible** (Definition 3.1) if `0 < M` and for every `0 < p ≤ 1`
there exists `n₀ : ℕ` such that for all `n ≥ n₀`, finite `s₀ : BGRWState`, and `y ∈ s₀.verts`,
`ℙ(∃ m ≤ n, (log n) ^ M ≤ dist(X_m, y)) ≥ 1 - exp (-n ^ (1 / 4))`. -/
def IsAdmissible (M : ℝ) : Prop :=
  0 < M ∧ ∀ p : ℝ, 0 < p → p ≤ 1 → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s₀ : BGRWState, IsFiniteBGRW s₀ →
    ∀ y ∈ s₀.verts, 1 - Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 4)) ≤
      (bgrwStateLaw s₀ p).real
        {ω | ∃ m ≤ n, (Real.log (n : ℝ)) ^ M ≤ ((ω m).distNat (ω m).posNat y : ℝ)}

theorem isAdmissible_def (M : ℝ) :
    IsAdmissible M = (0 < M ∧ ∀ p : ℝ, 0 < p → p ≤ 1 → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s₀ : BGRWState,
      IsFiniteBGRW s₀ → ∀ y ∈ s₀.verts, 1 - Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 4)) ≤
        (bgrwStateLaw s₀ p).real
          {ω | ∃ m ≤ n, (Real.log (n : ℝ)) ^ M ≤ ((ω m).distNat (ω m).posNat y : ℝ)}) := by rfl

@[simp, grind =] theorem isAdmissible_iff {M : ℝ} :
    IsAdmissible M ↔ 0 < M ∧ ∀ p : ℝ, 0 < p → p ≤ 1 → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s₀ : BGRWState,
      IsFiniteBGRW s₀ → ∀ y ∈ s₀.verts, 1 - Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 4)) ≤
        (bgrwStateLaw s₀ p).real
          {ω | ∃ m ≤ n, (Real.log (n : ℝ)) ^ M ≤ ((ω m).distNat (ω m).posNat y : ℝ)} := by rfl

theorem IsAdmissible.pos {M : ℝ} (hM : IsAdmissible M) : 0 < M := hM.1

/-- Uniform-in-`p` admissibility: for every `p₀ > 0`, a single threshold `n₀` serves all
`p ∈ [p₀, 1]` simultaneously (reflecting that `n₀(p, M)` is non-increasing in `p`). -/
def IsUniformAdmissible (M : ℝ) : Prop :=
  0 < M ∧ ∀ p₀ : ℝ, 0 < p₀ → ∃ n₀ : ℕ, ∀ p : ℝ, p₀ ≤ p → p ≤ 1 → ∀ n ≥ n₀,
    ∀ s₀ : BGRWState, IsFiniteBGRW s₀ → ∀ y ∈ s₀.verts, 1 - Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 4)) ≤
      (bgrwStateLaw s₀ p).real
        {ω | ∃ m ≤ n, (Real.log (n : ℝ)) ^ M ≤ ((ω m).distNat (ω m).posNat y : ℝ)}

theorem isUniformAdmissible_def (M : ℝ) :
    IsUniformAdmissible M = (0 < M ∧ ∀ p₀ : ℝ, 0 < p₀ → ∃ n₀ : ℕ, ∀ p : ℝ, p₀ ≤ p → p ≤ 1 →
      ∀ n ≥ n₀, ∀ s₀ : BGRWState, IsFiniteBGRW s₀ → ∀ y ∈ s₀.verts,
        1 - Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 4)) ≤ (bgrwStateLaw s₀ p).real
          {ω | ∃ m ≤ n, (Real.log (n : ℝ)) ^ M ≤ ((ω m).distNat (ω m).posNat y : ℝ)}) := by rfl

@[simp, grind =] theorem isUniformAdmissible_iff {M : ℝ} :
    IsUniformAdmissible M ↔ 0 < M ∧ ∀ p₀ : ℝ, 0 < p₀ → ∃ n₀ : ℕ, ∀ p : ℝ, p₀ ≤ p → p ≤ 1 →
      ∀ n ≥ n₀, ∀ s₀ : BGRWState, IsFiniteBGRW s₀ → ∀ y ∈ s₀.verts,
        1 - Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 4)) ≤ (bgrwStateLaw s₀ p).real
          {ω | ∃ m ≤ n, (Real.log (n : ℝ)) ^ M ≤ ((ω m).distNat (ω m).posNat y : ℝ)} := by rfl

theorem IsUniformAdmissible.pos {M : ℝ} (h : IsUniformAdmissible M) : 0 < M := h.1

/-- Every uniformly admissible exponent is admissible. -/
theorem IsUniformAdmissible.isAdmissible {M : ℝ} (h : IsUniformAdmissible M) : IsAdmissible M :=
  ⟨h.1, fun p hp0 hp1 ↦ let ⟨n₀, hn₀⟩ := h.2 p hp0; ⟨n₀, hn₀ p le_rfl hp1⟩⟩

private lemma one_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  exact Real.exp_one_lt_three.le.trans (by exact_mod_cast hn)

/-- Downward monotonicity of `IsUniformAdmissible` on `(0, M]`. -/
theorem IsUniformAdmissible.mono {M M' : ℝ} (hM : IsUniformAdmissible M) (hM'0 : 0 < M')
    (hMM' : M' ≤ M) : IsUniformAdmissible M' := by
  refine ⟨hM'0, fun p₀ hp₀ ↦ let ⟨n₀, hn₀⟩ := hM.2 p₀ hp₀; ⟨max n₀ 3,
    fun p hp hp1 n hn s₀ hs y hy ↦ (hn₀ p hp hp1 n (le_of_max_le_left hn) s₀ hs y hy).trans
      (measureReal_mono fun ω ⟨m, hm, hd⟩ ↦ ⟨m, hm, (Real.rpow_le_rpow_of_exponent_le
        (one_le_log_of_three_le (le_of_max_le_right hn)) hMM').trans hd⟩)⟩⟩

/-- Downward monotonicity of `IsAdmissible` on `(0, M]`. -/
theorem IsAdmissible.mono {M M' : ℝ} (hM : IsAdmissible M) (hM'0 : 0 < M') (hMM' : M' ≤ M) :
    IsAdmissible M' := by
  refine ⟨hM'0, fun p hp0 hp1 ↦ let ⟨n₀, hn₀⟩ := hM.2 p hp0 hp1; ⟨max n₀ 3, fun n hn s₀ hs y hy ↦
    (hn₀ n (le_of_max_le_left hn) s₀ hs y hy).trans (measureReal_mono fun ω ⟨m, hm, hd⟩ ↦
      ⟨m, hm, (Real.rpow_le_rpow_of_exponent_le
        (one_le_log_of_three_le (le_of_max_le_right hn)) hMM').trans hd⟩)⟩⟩

end Admissible

/-! ### 3. Base-case admissibility `M = 1 / 2` (Proposition 3.1) -/

section EasyPart

private lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]
private lemma nat_div_cast_ge (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    (a : ℝ) / (b : ℝ) - 1 ≤ ((a / b : ℕ) : ℝ) :=
  sub_le_iff_le_add.mpr <| (div_le_iff₀ (by positivity)).mpr <| by
    exact_mod_cast (show a ≤ (a / b + 1) * b by
      simpa [Nat.add_mul] using (Nat.lt_div_mul_add hb (a := a)).le)
private lemma log_le_rpow_div {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : Real.log x ≤ x ^ a / a := by
  rw [le_div_iff₀ ha, mul_comm, ← Real.log_rpow hx]
  exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx a)).trans (by linarith)
private lemma eventually_exp_neg_rpow_le {γ : ℝ} (K : ℝ) {C : ℝ} (hγ : 0 < γ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ) ^ γ) ≤ 1 / (C * (n : ℝ) ^ K) := by
  let m : ℕ := ⌈K / γ⌉₊; have hx_top := (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    hx_top.eventually_ge_atTop (C * ((Nat.factorial (m + 1) : ℕ) : ℝ))] with n hn1 hx_ge
  let x : ℝ := (n : ℝ) ^ γ; have hx_pos : 0 < x := by positivity
  have hxm : (n : ℝ) ^ K ≤ x ^ m :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
      ((div_le_iff₀ hγ).mp (Nat.le_ceil _))).trans_eq
      (by rw [mul_comm, Real.rpow_mul (Nat.cast_nonneg n), Real.rpow_natCast])
  have hdiv : C ≤ x / ((Nat.factorial (m + 1) : ℕ) : ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mpr hx_ge
  rw [Real.exp_neg, one_div]; refine inv_anti₀ (mul_pos hC (by positivity)) ?_
  calc C * (n : ℝ) ^ K ≤ C * x ^ m := mul_le_mul_of_nonneg_left hxm hC.le
    _ ≤ (x / ((Nat.factorial (m + 1) : ℕ) : ℝ)) * x ^ m :=
        mul_le_mul_of_nonneg_right hdiv (pow_nonneg hx_pos.le m)
    _ = x ^ (m + 1) / ((Nat.factorial (m + 1) : ℕ) : ℝ) := by rw [pow_succ]; ring
    _ ≤ Real.exp x := Real.pow_div_factorial_le_exp x hx_pos.le (m + 1)

private lemma exists_easypart_bound {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₀1 : p₀ ≤ 1) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n ≥ n₀, let k := ⌈(Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)⌉₊
      1 ≤ k ∧ 1 ≤ n ∧ (1 - (p₀ / 2) ^ k) ^ (n / k) ≤ Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 4)) := by
  let C : ℝ := Real.log (2 / p₀)
  have hC : 0 < C := Real.log_pos (by rw [one_lt_div hp₀]; linarith)
  have hu_top := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hx_top :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n₀, hn₀⟩ := (eventually_ge_atTop 3 |>.and
    (hu_top.eventually_ge_atTop (max (4 * C) (16 * C ^ 2)) |>.and
      (hx_top.eventually_ge_atTop 12))).exists_forall_of_atTop
  refine ⟨max n₀ 3, le_max_right _ _, fun n hn ↦ ?_⟩
  obtain ⟨hn3, hu_ge, hx12⟩ := hn₀ n (le_of_max_le_left hn)
  dsimp only [Function.comp_def] at hu_ge hx12
  intro k; let u := Real.log (n : ℝ); have hu1 : 1 ≤ u := one_le_log_of_three_le hn3
  have hk_pos : 1 ≤ k := Nat.ceil_pos.mpr (by positivity)
  have hk_ub : (k : ℝ) ≤ Real.sqrt u + 1 := by
    rw [Real.sqrt_eq_rpow]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hex : C * (Real.sqrt u + 1) ≤ u / 2 := by
    have h4C : 4 * C ≤ u := (le_max_left _ _).trans hu_ge
    have h16 : 16 * C ^ 2 ≤ u := (le_max_right _ _).trans hu_ge
    have hsq : (4 * C * Real.sqrt u) ^ 2 ≤ u ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
    linarith [le_of_pow_le_pow_left₀ (by omega) (by linarith) hsq]
  have hk_n8 : (k : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := by
    have hlog8 : u ≤ 8 * (n : ℝ) ^ ((1 : ℝ) / 8) := by
      linarith [log_le_rpow_div (by norm_num : (0 : ℝ) < 1 / 8) (by positivity : (0 : ℝ) < n)]
    have hsq : (Real.sqrt u) ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / 8) - 1) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; nlinarith
    linarith [le_of_pow_le_pow_left₀ (by omega) (by linarith) hsq]
  have hdiv_ge : (n : ℝ) ^ ((3 : ℝ) / 4) ≤ ((n / k : ℕ) : ℝ) := by
    have h1 := nat_div_cast_ge n hk_pos
    have h2 : (n : ℝ) ^ ((7 : ℝ) / 8) ≤ (n : ℝ) / (k : ℝ) := (le_div_iff₀ (by positivity)).mpr <|
      (mul_le_mul_of_nonneg_left hk_n8 (by positivity)).trans_eq
        (by rw [← Real.rpow_add (by positivity), show (7 : ℝ) / 8 + 1 / 8 = 1 by norm_num,
          Real.rpow_one])
    have h34 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    have h78 : (n : ℝ) ^ ((7 : ℝ) / 8) =
        (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 8) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    nlinarith
  have hp_ge : (n : ℝ) ^ (-(1 : ℝ) / 2) ≤ (p₀ / 2) ^ k := by
    rw [show (p₀ / 2) ^ k = Real.exp ((k : ℝ) * (-C)) by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity),
        show Real.log (p₀ / 2) = -C by dsimp only [C]; rw [← Real.log_inv, inv_div], mul_comm],
      show (n : ℝ) ^ (-(1 : ℝ) / 2) = Real.exp (-u / 2) by
        rw [Real.rpow_def_of_pos (by positivity)]; dsimp only [u]; ring_nf]
    exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hk_ub hC.le])
  have hprod : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ ((n / k : ℕ) : ℝ) * (p₀ / 2) ^ k :=
    (show (n : ℝ) ^ ((1 : ℝ) / 4) = (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ (-(1 : ℝ) / 2) by
      rw [← Real.rpow_add (by positivity)]; norm_num) ▸
      mul_le_mul hdiv_ge hp_ge (by positivity) (by positivity)
  refine ⟨hk_pos, by omega, ?_⟩
  calc (1 - (p₀ / 2) ^ k) ^ (n / k)
      ≤ (Real.exp (-(p₀ / 2) ^ k)) ^ (n / k) := pow_le_pow_left₀
          (sub_nonneg.mpr (pow_le_one₀ (by positivity) (by linarith))) (one_sub_le_exp_neg _) _
    _ = Real.exp (-(((n / k : ℕ) : ℝ) * (p₀ / 2) ^ k)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 4)) := Real.exp_le_exp.mpr (by linarith)

/-- `M = 1 / 2` is uniformly admissible (Proposition 3.1, uniform form). -/
theorem isUniformAdmissible_one_half : IsUniformAdmissible (1 / 2) := by
  classical
  refine ⟨by norm_num, fun p₀ hp₀ ↦ ?_⟩
  by_cases hp₀1 : p₀ ≤ 1
  · obtain ⟨n₀, _, hn₀⟩ := exists_easypart_bound hp₀ hp₀1
    refine ⟨n₀, fun p hp hp1 n hn s₀ _ y hy ↦ ?_⟩
    obtain ⟨hk_pos, hn_pos, hbound⟩ := hn₀ n hn
    set k := ⌈(Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)⌉₊; have hp_pos : 0 < p := lt_of_lt_of_le hp₀ hp
    let I : ℕ → (ℕ → BGRWState) → ℝ := fun t ω ↦
      if (ω t).distNat (ω t).posNat y = (ω (t - 1)).distNat (ω (t - 1)).posNat y + 1 then 1 else 0
    have hI_meas : ∀ j : ℕ, 1 ≤ j → Measurable[bgrwFiltration j] (I j) := fun j _ ↦
      Measurable.ite (mSet_nat₂ ((measurable_distNat_posNat y).comp (fAdapt le_rfl))
        ((measurable_distNat_posNat y).comp (fAdapt (Nat.sub_le j 1))) (fun a b ↦ a = b + 1))
        measurable_const measurable_const
    have hI_ind : ∀ j : ℕ, 1 ≤ j → ∀ ω, I j ω = 0 ∨ I j ω = 1 := fun _ _ _ ↦ by
      dsimp only [I]; split_ifs <;> simp
    have hcond : ∀ j : ℕ, 1 ≤ j → ∀ A : Set (ℕ → BGRWState),
        MeasurableSet[bgrwFiltration (j - 1)] A → (p₀ / 2) * (bgrwStateLaw s₀ p).real A ≤
          (bgrwStateLaw s₀ p).real (A ∩ {ω | I j ω = 1}) := by
      intro j hj A hA; rcases j with _ | r; · exact absurd hj (by omega)
      change MeasurableSet[bgrwFiltration r] A at hA
      let B : Set (ℕ → BGRWState) :=
        {η | (η 1).distNat (η 1).posNat y = (η 0).distNat (η 0).posNat y + 1}
      have hB : MeasurableSet B := mSet_nat₂ ((measurable_distNat_posNat y).comp
        (measurable_pi_apply 1)) ((measurable_distNat_posNat y).comp (measurable_pi_apply 0))
        (fun a b ↦ a = b + 1)
      have hA_stop : ∀ m : ℕ, MeasurableSet[bgrwFiltration m] (A ∩ {ω | r = m}) := fun m ↦ by
        rcases eq_or_ne r m with rfl | hne; · simpa using hA
        rw [show A ∩ {ω : ℕ → BGRWState | r = m} = ∅ by ext; simp [hne]]
        exact @MeasurableSet.empty _ (bgrwFiltration m)
      have hae : ∀ᵐ ω ∂bgrwStateLaw s₀ p, ω ∈ A → p₀ / 2 ≤ (bgrwStateLaw (ω r) p).real B := by
        filter_upwards [ae_bgrwStateLaw_verts_mono s₀ p] with ω ⟨_, _, hsub, _⟩ _
        have haeB : B =ᵐ[bgrwStateLaw (ω r) p]
            {η | (η 1).distNat (η 1).posNat y = (ω r).distNat (ω r).posNat y + 1} := by
          filter_upwards [bgrwStateLaw_ae_zero (ω r) p] with η hη; simp [B, hη]
        rw [measureReal_congr haeB]
        exact (by linarith : p₀ / 2 ≤ p / 2).trans
          (bgrwStateLaw_real_step_distNat_add_one_ge hp_pos hp1 (ω r) (hsub r hy))
      have hge := bgrwStateLaw_real_inter_shift_stopping_ge s₀ p (τ := fun _ ↦ r) hA_stop hB hae
      rwa [show A ∩ {ω : ℕ → BGRWState | (fun m ↦ ω (r + m)) ∈ B} = A ∩ {ω | I (r + 1) ω = 1} by
        ext ω; simp [I, B]] at hge
    have hdom := measureReal_hasConsecutiveOnes_ge_of_filtration (P := bgrwStateLaw s₀ p)
      hI_meas hI_ind (by positivity) hcond hk_pos hn_pos
    have hsub : HasConsecutiveOnes I k n ⊆ {ω | ∃ m ≤ n,
        (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) ≤ ((ω m).distNat (ω m).posNat y : ℝ)} := by
      intro ω hcons; rcases mem_hasConsecutiveOnes_iff.mp hcons with ⟨j, hj1, hjn, hrun⟩
      have hind : ∀ d ≤ k, d ≤ (ω (j - 1 + d)).distNat (ω (j - 1 + d)).posNat y := fun d ↦ by
        induction d with
        | zero => intro _; exact Nat.zero_le _
        | succ d ih =>
          intro hdk; have h1 := hrun (j + d) (by omega) (by omega)
          dsimp only [I] at h1; rw [show j + d - 1 = j - 1 + d by omega] at h1
          split_ifs at h1 with heq
          · rw [show j - 1 + (d + 1) = j + d by omega, heq]
            exact Nat.succ_le_succ (ih (by omega))
          · norm_num at h1
      exact ⟨j - 1 + k, by omega, (Nat.le_ceil _).trans (by exact_mod_cast hind k le_rfl)⟩
    linarith [hbound, hdom, measureReal_mono hsub (μ := bgrwStateLaw s₀ p)]
  · exact ⟨0, fun p hp hp1 ↦ absurd (hp.trans hp1) hp₀1⟩

/-- `M = 1 / 2` is admissible (Proposition 3.1). -/
theorem isAdmissible_one_half : IsAdmissible (1 / 2) := isUniformAdmissible_one_half.isAdmissible

end EasyPart

/-! ### 4. Small growth in distance from polylogarithmic distance (Claim 3.1) -/

section Claim3_1

private lemma tree_walk_length_eq_dist {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) {a b : V}
    (r : G.Walk a b) (hr : r.IsPath) : r.length = G.dist a b := by
  obtain ⟨w, hw_p, hw_l⟩ := hT.connected.exists_path_of_dist a b
  exact (congrArg Walk.length
    (Subtype.mk.inj ((hT.isAcyclic.subsingleton_path a b).elim ⟨r, hr⟩ ⟨w, hw_p⟩))).trans hw_l

private lemma tree_dist_of_adj {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) {u v : V}
    (huv : u ≠ v) : ∃ w₀ : V, G.Adj u w₀ ∧ G.dist w₀ v + 1 = G.dist u v ∧
      ∀ z : V, G.Adj u z → z ≠ w₀ → G.dist z v = G.dist u v + 1 := by
  obtain ⟨q, hq_p, hq_l⟩ := hT.connected.exists_path_of_dist u v
  cases q with
  | nil => exact absurd rfl huv
  | @cons _ w₀ _ hadj₀ q' =>
    refine ⟨w₀, hadj₀, by
      have := tree_walk_length_eq_dist hT q' hq_p.of_cons; rw [Walk.length_cons] at hq_l; omega,
      fun z huz hzw ↦ by
        rw [← tree_walk_length_eq_dist hT _ ((Walk.cons_isPath_iff huz.symm _).mpr ⟨hq_p,
          fun hs ↦ hzw (by simpa using hT.isAcyclic.eq_snd_of_adj_start hq_p huz hs)⟩),
          Walk.length_cons, hq_l]⟩

private lemma bgrw_sum_distNat_neighbors (t : BGRWState) {x : ℕ} (hx : x ∈ t.verts)
    (hpx : t.posNat ≠ x) : ∑ z ∈ t.neighborFinsetNat t.posNat, (t.distNat z x : ℝ) =
      (t.degAtPos : ℝ) * (t.distNat t.posNat x : ℝ) + (t.degAtPos : ℝ) - 2 := by
  classical
  obtain ⟨w₀, hw₀_adj, hw₀_d, hw₀_other⟩ :=
    tree_dist_of_adj t.isTree (show t.pos ≠ (⟨x, hx⟩ : t.verts) from fun h ↦ hpx (congrArg _ h))
  have hw₀_mem : w₀.1 ∈ t.neighborFinsetNat t.posNat :=
    t.mem_neighborFinsetNat.mpr ((t.adjNat_coe t.pos w₀).mpr hw₀_adj)
  have hdeg_pos : 1 ≤ t.degAtPos :=
    t.card_neighborFinsetNat_posNat ▸ Finset.card_pos.mpr ⟨w₀.1, hw₀_mem⟩
  have hw₀_nat : t.distNat w₀.1 x + 1 = t.distNat t.posNat x := by
    rwa [t.distNat_coe w₀ ⟨x, hx⟩, BGRWState.posNat_def, t.distNat_coe t.pos ⟨x, hx⟩]
  rw [← Finset.add_sum_erase _ _ hw₀_mem,
    Finset.sum_congr rfl fun z hz ↦ show (t.distNat z x : ℝ) = (t.distNat t.posNat x : ℝ) + 1 by
      rcases Finset.mem_erase.mp hz with ⟨hzw, hz_nb⟩
      have hzv := t.mem_of_mem_neighborFinsetNat hz_nb
      rw [t.distNat_of_mem hzv hx, BGRWState.posNat_def, t.distNat_coe t.pos ⟨x, hx⟩]
      exact_mod_cast hw₀_other ⟨z, hzv⟩ ((t.adjNat_coe t.pos ⟨z, hzv⟩).mp
        (t.mem_neighborFinsetNat.mp hz_nb)) (fun h ↦ hzw (congrArg Subtype.val h)),
    Finset.sum_const, Finset.card_erase_of_mem hw₀_mem, t.card_neighborFinsetNat_posNat,
    nsmul_eq_mul, Nat.cast_sub hdeg_pos, Nat.cast_one,
    show (t.distNat w₀.1 x : ℝ) = (t.distNat t.posNat x : ℝ) - 1 by
      have : (t.distNat w₀.1 x : ℝ) + 1 = (t.distNat t.posNat x : ℝ) := by exact_mod_cast hw₀_nat
      linarith]
  ring

private lemma tree_proj_harmonic_step (T : BGRWState) {x yStar : ℕ} (hx : x ∈ T.verts)
    (hyS : yStar ∈ T.verts) (L : ℕ) (p : ℝ) (hpx : T.posNat ≠ x) (hpy : T.posNat ≠ yStar) :
    ∫ T', (((T'.distNat T'.posNat x : ℝ) - (T'.distNat T'.posNat yStar : ℝ) + L) / 2)
      ∂bgrwKernel p T =
      (((T.distNat T.posNat x : ℝ) - (T.distNat T.posNat yStar : ℝ) + L) / 2) := by
  obtain ⟨w₀, hw₀_adj, _, _⟩ :=
    tree_dist_of_adj T.isTree (show T.pos ≠ (⟨x, hx⟩ : T.verts) from fun h ↦ hpx (congrArg _ h))
  have hdeg_ne : T.degAtPos ≠ 0 := T.card_neighborFinsetNat_posNat ▸
    Finset.card_ne_zero.mpr ⟨w₀.1, T.mem_neighborFinsetNat.mpr ((T.adjNat_coe _ _).mpr hw₀_adj)⟩
  let f : BGRWState → ℝ :=
    fun T' ↦ ((T'.distNat T'.posNat x : ℝ) - (T'.distNat T'.posNat yStar : ℝ) + L) / 2
  have havg : ∀ (S : BGRWState), x ∈ S.verts → yStar ∈ S.verts → S.posNat ≠ x → S.posNat ≠ yStar →
      ∑ z ∈ S.neighborFinsetNat S.posNat, f (S.jumpTo z) = (S.degAtPos : ℝ) * f S :=
    fun S hxS hySS hpxS hpyS ↦ by
      rw [Finset.sum_congr rfl fun z hz ↦ show f (S.jumpTo z) =
          (1 / 2 : ℝ) * (S.distNat z x : ℝ) - (1 / 2 : ℝ) * (S.distNat z yStar : ℝ) +
            (L : ℝ) / 2 by
        simp [f, S.posNat_jumpTo_of_mem (S.mem_of_mem_neighborFinsetNat hz)]; ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        bgrw_sum_distNat_neighbors S hxS hpxS, bgrw_sum_distNat_neighbors S hySS hpyS,
        Finset.sum_const, S.card_neighborFinsetNat_posNat, nsmul_eq_mul]
      dsimp only [f]; ring
  change ∫ T', f T' ∂bgrwKernel p T = f T
  rw [integral_bgrwKernel, ite_eq_right_iff.mpr fun h ↦ absurd h hdeg_ne]
  simp only [smul_eq_mul, ← Finset.mul_sum]
  have hL_avg := havg T.addLeafAtPos (T.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ hx)
    (T.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ hyS) (by simpa using hpx)
    (by simpa using hpy)
  simp only [BGRWState.posNat_addLeafAtPos, BGRWState.degAtPos_def,
    T.degNat_addLeafAtPos_posNat, Nat.cast_add, Nat.cast_one] at hL_avg
  have hd_pos : (0 : ℝ) < T.degNat T.posNat :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (T.degAtPos_def ▸ hdeg_ne))
  rw [hL_avg, show f T.addLeafAtPos = f T by
    simp [f, T.distNat_addLeafAtPos_of_mem T.posNat_mem_verts hx,
      T.distNat_addLeafAtPos_of_mem T.posNat_mem_verts hyS],
    havg T hx hyS hpx hpy, BGRWState.degAtPos_def]
  field_simp [hd_pos.ne', (by positivity : (T.degNat T.posNat : ℝ) + 1 ≠ 0)]; ring

private lemma exists_yStar_on_geodesic (s : BGRWState) {y : ℕ} (hy : y ∈ s.verts) {L : ℕ}
    (hL : L ≤ s.distNat s.posNat y) : ∃ yStar ∈ s.verts, s.distNat s.posNat yStar = L ∧
      s.distNat s.posNat y = L + s.distNat yStar y := by
  classical
  obtain ⟨p0, hp0_p, hp0_l⟩ := s.isTree.connected.exists_path_of_dist s.pos ⟨y, hy⟩
  have hL_len : L ≤ p0.length := by
    rwa [hp0_l, ← s.distNat_coe s.pos ⟨y, hy⟩, ← BGRWState.posNat_def]
  let yS : s.verts := p0.getVert L; have hyS_m : yS ∈ p0.support := p0.getVert_mem_support L
  have htake : (p0.takeUntil yS hyS_m).length = L :=
    hp0_p.getVert_injOn (p0.length_takeUntil_le_length hyS_m) hL_len
      (p0.getVert_length_takeUntil hyS_m)
  have hsum : (p0.takeUntil yS hyS_m).length + (p0.dropUntil yS hyS_m).length = p0.length := by
    rw [← Walk.length_append, Walk.take_spec]
  exact ⟨yS.1, yS.2, by rw [BGRWState.posNat_def, s.distNat_coe s.pos yS,
      ← tree_walk_length_eq_dist s.isTree _ (hp0_p.takeUntil hyS_m), htake],
    by rw [BGRWState.posNat_def, s.distNat_coe s.pos ⟨y, hy⟩, s.distNat_coe yS ⟨y, hy⟩, ← hp0_l,
      ← tree_walk_length_eq_dist s.isTree _ (hp0_p.dropUntil hyS_m)]; omega⟩

private lemma bgrwStep_dist_yStar_inv {s s' : BGRWState} (h : BGRWStep s s') {yS y : ℕ}
    (hyS : yS ∈ s.verts) (hy : y ∈ s.verts) (hne : s.posNat ≠ yS)
    (heq : s.distNat s.posNat y = s.distNat s.posNat yS + s.distNat yS y) :
    s'.distNat s'.posNat y = s'.distNat s'.posNat yS + s'.distNat yS y := by
  have hp' := h.1 s.posNat_mem_verts; have hyS' := h.1 hyS; have hy' := h.1 hy
  have heq' : s'.distNat s.posNat y = s'.distNat s.posNat yS + s'.distNat yS y := by
    rwa [h.2.2.1 _ s.posNat_mem_verts _ hy, h.2.2.1 _ s.posNat_mem_verts _ hyS,
      h.2.2.1 _ hyS _ hy]
  rcases h.2.2.2 with heqp | hadj; · rwa [heqp]
  let u : s'.verts := ⟨s.posNat, hp'⟩
  let vS : s'.verts := ⟨yS, hyS'⟩; let vy : s'.verts := ⟨y, hy'⟩
  have hd_pos : 1 ≤ s'.distNat s.posNat yS :=
    Nat.pos_of_ne_zero fun h0 ↦ hne ((s'.distNat_eq_zero_iff hp' hyS').mp h0)
  have hney : s.posNat ≠ y := fun h0 ↦ by
    rw [h0] at heq' hd_pos; rw [s'.distNat_self] at heq'; omega
  obtain ⟨w₁, hw₁_a, hw₁_d, hw₁_o⟩ :=
    tree_dist_of_adj s'.isTree (show u ≠ vS from fun h0 ↦ hne (congrArg Subtype.val h0))
  obtain ⟨w₂, hw₂_a, hw₂_d, hw₂_o⟩ :=
    tree_dist_of_adj s'.isTree (show u ≠ vy from fun h0 ↦ hney (congrArg Subtype.val h0))
  have heq_g : s'.graph.dist u vy = s'.graph.dist u vS + s'.graph.dist vS vy := by
    rwa [← s'.distNat_coe u vy, ← s'.distNat_coe u vS, ← s'.distNat_coe vS vy]
  have hw_eq : w₁ = w₂ := by
    by_contra hne_w; have := hw₂_o w₁ hw₁_a hne_w
    have := s'.isTree.connected.dist_triangle (u := w₁) (v := vS) (w := vy); omega
  subst hw_eq; have hadj_g : s'.graph.Adj u s'.pos := (s'.adjNat_coe u s'.pos).mp hadj
  rw [BGRWState.posNat_def, s'.distNat_coe s'.pos vy, s'.distNat_coe s'.pos vS,
    s'.distNat_coe vS vy]
  by_cases hzw : s'.pos = w₁; · subst hzw; omega
  have := hw₁_o s'.pos hadj_g hzw; have := hw₂_o s'.pos hadj_g hzw; omega

private lemma excursion_hit_before_le {x yStar L : ℕ} (hL : 1 ≤ L) (p : ℝ) (T₀ : BGRWState)
    (hx0 : x ∈ T₀.verts) (hyS0 : yStar ∈ T₀.verts) (hd0 : T₀.distNat x yStar = L)
    (hp0 : T₀.posNat = x) (n : ℕ) : (bgrwStateLaw T₀ p).real
      {η | ∃ m, 1 ≤ m ∧ m ≤ n ∧ (η m).posNat = yStar ∧ ∀ r, 1 ≤ r → r < m → (η r).posNat ≠ x} ≤
      1 / (L : ℝ) := by
  classical
  have hxy : x ≠ yStar := fun h ↦ by rw [h, T₀.distNat_self] at hd0; omega
  let B : Set BGRWState := {T | T.posNat = yStar}; let C : Set BGRWState := {T | T.posNat = x}
  have hB : MeasurableSet B := mSet_nat measurable_posNat (· = yStar)
  have hC : MeasurableSet C := mSet_nat measurable_posNat (· = x)
  let Good : Set BGRWState :=
    ({T | x ∈ T.verts} ∩ {T | yStar ∈ T.verts}) ∩ {T | T.distNat x yStar = L}
  have hGood : MeasurableSet Good := ((measurableSet_mem_verts x).inter
    (measurableSet_mem_verts yStar)).inter (mSet_nat (measurable_distNat x yStar) (· = L))
  let proj : BGRWState → ℝ :=
    fun T ↦ ((T.distNat T.posNat x : ℝ) - (T.distNat T.posNat yStar : ℝ) + L) / (2 * (L : ℝ))
  have hproj_m : Measurable proj := ((((measurable_of_countable _).comp
    (measurable_distNat_posNat x)).sub ((measurable_of_countable _).comp
    (measurable_distNat_posNat yStar))).add measurable_const).div_const _
  let g : BGRWState → ℝ≥0∞ := fun T ↦ if T ∈ Good then ENNReal.ofReal (proj T) else 1
  have hg_m : Measurable g := Measurable.ite hGood hproj_m.ennreal_ofReal measurable_const
  have hproj_bds : ∀ T ∈ Good, 0 ≤ proj T ∧ proj T ≤ 1 := fun T ⟨⟨hxT, hyST⟩, hdT⟩ ↦ by
    have h1 : (T.distNat T.posNat yStar : ℝ) ≤ (T.distNat T.posNat x : ℝ) + L := by
      exact_mod_cast (hdT ▸ T.distNat_triangle T.posNat_mem_verts hxT hyST)
    have h2 : (T.distNat T.posNat x : ℝ) ≤ (T.distNat T.posNat yStar : ℝ) + L := by
      have := T.distNat_triangle T.posNat_mem_verts hyST hxT
      rw [T.distNat_comm yStar x, hdT] at this; exact_mod_cast this
    exact ⟨div_nonneg (by linarith) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith)⟩
  have hB_ge : ∀ T ∈ B \ C, 1 ≤ g T := fun T ⟨hTB, _⟩ ↦ by
    dsimp only [g]; split_ifs with hG; swap; · exact le_rfl
    have hpT : T.posNat = yStar := hTB
    rw [show proj T = 1 by
      dsimp only [proj]; rw [hpT, T.distNat_comm yStar x, hG.2, T.distNat_self]
      field_simp [(by positivity : (L : ℝ) ≠ 0)]; push_cast; ring, ENNReal.ofReal_one]
  have hGood_step : ∀ {T T' : BGRWState}, T ∈ Good → BGRWStep T T' → T' ∈ Good :=
    fun ⟨⟨hxT, hyST⟩, hdT⟩ hs ↦ ⟨⟨hs.1 hxT, hs.1 hyST⟩, (hs.2.2.1 _ hxT _ hyST).trans hdT⟩
  have hstep : ∀ T ∉ B ∪ C, ∫⁻ T', g T' ∂bgrwKernel p T ≤ g T := fun T hTBC ↦ by
    by_cases hG : T ∈ Good
    · have hae : g =ᵐ[bgrwKernel p T] fun T' ↦ ENNReal.ofReal (proj T') := by
        refine ae_iff.mpr (measure_mono_null ?_ (bgrwKernel_not_bgrwStep p T))
        intro T' hne hst; exact hne (ite_eq_left_iff.mpr fun hn ↦ absurd (hGood_step hG hst) hn)
      have hae_nn : 0 ≤ᵐ[bgrwKernel p T] proj := by
        refine ae_iff.mpr (measure_mono_null ?_ (bgrwKernel_not_bgrwStep p T))
        intro T' hlt hst; exact hlt (hproj_bds T' (hGood_step hG hst)).1
      rw [lintegral_congr_ae hae,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_bgrwKernel p T proj) hae_nn]
      rcases hG with ⟨⟨hxT, hyST⟩, hdT⟩
      simp only [g, show T ∈ Good from ⟨⟨hxT, hyST⟩, hdT⟩, ↓reduceIte]
      rw [show proj = fun T' ↦
          (((T'.distNat T'.posNat x : ℝ) - (T'.distNat T'.posNat yStar : ℝ) + L) / 2) / L from
        funext fun _ ↦ by dsimp only [proj]; ring, integral_div,
        tree_proj_harmonic_step T hxT hyST L p (fun h ↦ hTBC (.inr h)) (fun h ↦ hTBC (.inl h))]
    · simp only [g, hG, ↓reduceIte]; exact (lintegral_mono fun T' ↦ by
        dsimp only [g]; split_ifs with h'
        · exact ENNReal.ofReal_le_one.mpr (hproj_bds T' h').2
        · exact le_rfl).trans (by simp)
  have hsuper := (bgrwKernel p).ennrealHitBeforeProb_le_of_superharmonic hB hC hg_m hB_ge hstep
  have hsub_shift : {η : ℕ → BGRWState | ∃ m, 1 ≤ m ∧ m ≤ n ∧ (η m).posNat = yStar ∧
      ∀ r, 1 ≤ r → r < m → (η r).posNat ≠ x} ⊆ (fun η k ↦ η (1 + k)) ⁻¹' hitBeforeEvent B C := by
    rintro η ⟨m, hm1, _, hmy, hno⟩; rw [mem_preimage, mem_hitBeforeEvent_iff]
    have hmB : (fun k ↦ η (1 + k)) (m - 1) ∈ B := by
      change (η (1 + (m - 1))).posNat = yStar; rwa [show 1 + (m - 1) = m by omega]
    refine (hittingAfter_le_of_mem (Nat.zero_le _) hmB : _ ≤ WithTop.some (m - 1)).trans_lt ?_
    by_contra! hleC; obtain ⟨j, ⟨_, hjm⟩, hjC⟩ := hittingAfter_le_iff.mp hleC
    change (η (1 + j)).posNat = x at hjC
    rcases (show 1 + j < m ∨ 1 + j = m by omega) with hlt | heq
    · exact hno (1 + j) (by omega) hlt hjC
    · rw [heq] at hjC; exact hxy (hjC.symm.trans hmy)
  have hae_step1 : ∀ᵐ T₁ ∂bgrwKernel p T₀,
      (bgrwKernel p).ennrealHitBeforeProb B C T₁ ≤ ENNReal.ofReal (1 / (L : ℝ)) := by
    refine ae_iff.mpr (measure_mono_null ?_ (bgrwKernel_not_bgrwStep p T₀))
    intro T₁ hgt hst; apply hgt; rcases hst.2.2.2 with heq_p | hadj_p
    · rw [(bgrwKernel p).ennrealHitBeforeProb_of_mem_right hC (heq_p.trans hp0)]; exact zero_le
    · have hG1 : T₁ ∈ Good := hGood_step ⟨⟨hx0, hyS0⟩, hd0⟩ hst
      refine (hsuper T₁).trans ?_; simp only [g, hG1, ↓reduceIte]
      have hd1 : T₁.distNat T₁.posNat x = 1 :=
        T₁.distNat_eq_one_iff_adjNat.mpr (BGRWState.adjNat_symm (hp0 ▸ hadj_p))
      have htri : (L : ℝ) ≤ 1 + (T₁.distNat T₁.posNat yStar : ℝ) := by
        have := hG1.2 ▸ T₁.distNat_triangle hG1.1.1 T₁.posNat_mem_verts hG1.1.2
        rw [T₁.distNat_comm x T₁.posNat, hd1] at this; exact_mod_cast this
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [proj]; rw [hd1, Nat.cast_one, div_le_iff₀ (by positivity)]
      have : 1 / (L : ℝ) * (2 * (L : ℝ)) = 2 := by field_simp [(by positivity : (L : ℝ) ≠ 0)]
      linarith
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub_shift).trans ?_)
  rw [bgrwStateLaw_shift_one T₀ p (measurableSet_hitBeforeEvent hB hC),
    show (fun s' ↦ bgrwStateLaw s' p (hitBeforeEvent B C)) =
      fun s' ↦ (bgrwKernel p).ennrealHitBeforeProb B C s' from
      funext fun _ ↦ by rw [bgrwStateLaw_def, bgrwLaw_def, Kernel.ennrealHitBeforeProb_def]]
  exact (lintegral_mono_ae hae_step1).trans (by simp)
private noncomputable def tauYStar (yStar n : ℕ) (ω : ℕ → BGRWState) : ℕ :=
  @dite _ (∃ t ≤ n, (ω t).posNat = yStar) (Classical.dec _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ n + 1)
private noncomputable def retTime (x n : ℕ) : ℕ → (ℕ → BGRWState) → ℕ
  | 0, _ => 0
  | i + 1, ω => let prev := retTime x n i ω
    @dite _ (∃ t, prev < t ∧ t ≤ n ∧ (ω t).posNat = x) (Classical.dec _)
      (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ n + 1)
private lemma tauYStar_le_iff {yStar n k : ℕ} (hk : k ≤ n) {ω : ℕ → BGRWState} :
    tauYStar yStar n ω = k ↔ (ω k).posNat = yStar ∧ ∀ j < k, (ω j).posNat ≠ yStar := by
  dsimp only [tauYStar]; split_ifs with h
  · refine ⟨fun heq ↦ ?_, fun ⟨hy, hm⟩ ↦ ?_⟩
    · subst heq; exact ⟨(@Nat.find_spec _ (Classical.decPred _) h).2,
        fun j hj hjy ↦ @Nat.find_min _ (Classical.decPred _) h j hj
          ⟨hj.le.trans (@Nat.find_spec _ (Classical.decPred _) h).1, hjy⟩⟩
    · refine le_antisymm (@Nat.find_min' _ (Classical.decPred _) h k ⟨hk, hy⟩) ?_
      by_contra! hlt; exact hm _ hlt (@Nat.find_spec _ (Classical.decPred _) h).2
  · exact ⟨fun _ ↦ by omega, fun ⟨hy, _⟩ ↦ absurd ⟨k, hk, hy⟩ h⟩
private lemma tauYStar_gt_n_iff {yStar n : ℕ} {ω : ℕ → BGRWState} :
    n < tauYStar yStar n ω ↔ ∀ t ≤ n, (ω t).posNat ≠ yStar := by
  dsimp only [tauYStar]; split_ifs with h
  · have hle := (@Nat.find_spec _ (Classical.decPred _) h).1
    exact ⟨fun _ ↦ by omega, fun hall ↦ let ⟨t, htn, ht⟩ := h; absurd ht (hall t htn)⟩
  · push Not at h; exact ⟨fun _ ↦ h, fun _ ↦ by omega⟩
private lemma retTime_le_succ (x n i : ℕ) (ω : ℕ → BGRWState) : retTime x n i ω ≤ n + 1 := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    dsimp only [retTime]; split_ifs with h
    · exact ((@Nat.find_spec _ (Classical.decPred _) h).2.1).trans (Nat.le_succ n)
    · exact le_rfl
private lemma retTime_succ_eq_of_le {x n i k : ℕ} (hk : k ≤ n) {ω : ℕ → BGRWState} :
    retTime x n (i + 1) ω = k ↔ retTime x n i ω < k ∧ (ω k).posNat = x ∧
      ∀ t, retTime x n i ω < t → t < k → (ω t).posNat ≠ x := by
  dsimp only [retTime]; split_ifs with h
  · refine ⟨fun heq ↦ ?_, fun ⟨hlt, hx, hm⟩ ↦ ?_⟩
    · subst heq; have hsp := @Nat.find_spec _ (Classical.decPred _) h
      exact ⟨hsp.1, hsp.2.2, fun t h1 h2 htx ↦
        @Nat.find_min _ (Classical.decPred _) h t h2 ⟨h1, h2.le.trans hsp.2.1, htx⟩⟩
    · refine le_antisymm (@Nat.find_min' _ (Classical.decPred _) h k ⟨hlt, hk, hx⟩) ?_
      by_contra! hlt2; have hsp := @Nat.find_spec _ (Classical.decPred _) h
      exact hm _ hsp.1 hlt2 hsp.2.2
  · exact ⟨fun _ ↦ by omega, fun ⟨hlt, hx, _⟩ ↦ absurd ⟨k, hlt, hk, hx⟩ h⟩
private lemma measurableSet_retTime (x n i : ℕ) :
    ∀ k : ℕ, MeasurableSet[bgrwFiltration k] {ω | retTime x n i ω = k} := by
  induction i with
  | zero =>
    intro k; rcases eq_or_ne k 0 with rfl | hk0
    · rw [show {ω | retTime x n 0 ω = 0} = univ by ext; simp [retTime]]
      exact @MeasurableSet.univ _ (bgrwFiltration 0)
    · rw [show {ω | retTime x n 0 ω = k} = ∅ by ext; simp [retTime, hk0.symm]]
      exact @MeasurableSet.empty _ (bgrwFiltration k)
  | succ i ih =>
    have hle_case : ∀ r ≤ n, MeasurableSet[bgrwFiltration r] {ω | retTime x n (i + 1) ω = r} :=
      fun r hrn ↦ by
        rw [show {ω | retTime x n (i + 1) ω = r} = ⋃ prev ∈ Finset.range r,
            ({ω | retTime x n i ω = prev} ∩ {ω | (ω r).posNat = x}) ∩
              ⋂ t ∈ Finset.Ioo prev r, {ω | (ω t).posNat ≠ x} by
          ext ω; simp only [mem_ofPred_eq, retTime_succ_eq_of_le hrn, mem_iUnion,
            Finset.mem_range, mem_inter_iff, mem_iInter, Finset.mem_Ioo]
          exact ⟨fun ⟨hp, hx, hall⟩ ↦ ⟨_, hp, ⟨rfl, hx⟩, fun t ⟨h1, h2⟩ ↦ hall t h1 h2⟩,
            fun ⟨_, hp, ⟨rfl, hx⟩, hall⟩ ↦ ⟨hp, hx, fun t h1 h2 ↦ hall t ⟨h1, h2⟩⟩⟩]
        exact Finset.measurableSet_biUnion _ fun prev hprev ↦
          ((bgrwFiltration.mono (Finset.mem_range.mp hprev).le _ (ih prev)).inter
            (mSet_nat (measurable_posNat.comp (fAdapt le_rfl)) (· = x))).inter
            (Finset.measurableSet_biInter (Finset.Ioo prev r) fun t ht ↦
              mSet_nat (measurable_posNat.comp (fAdapt (Finset.mem_Ioo.mp ht).2.le)) (· ≠ x))
    intro k; rcases lt_trichotomy k (n + 1) with hlt | rfl | hgt
    · exact hle_case k (Nat.lt_succ_iff.mp hlt)
    · rw [show {ω | retTime x n (i + 1) ω = n + 1} =
          (⋃ r ∈ Finset.range (n + 1), {ω | retTime x n (i + 1) ω = r})ᶜ by
        ext ω; simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, Finset.mem_range]
        have := retTime_le_succ x n (i + 1) ω
        exact ⟨fun _ ⟨_, _, _⟩ ↦ by omega, fun h ↦ by by_contra hne; exact h ⟨_, by omega, rfl⟩⟩]
      exact MeasurableSet.compl (m := bgrwFiltration (n + 1)) <| Finset.measurableSet_biUnion _
        fun r hr ↦ bgrwFiltration.mono (by linarith [Finset.mem_range.mp hr]) _
          (hle_case r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
    · rw [show {ω | retTime x n (i + 1) ω = k} = ∅ by
        ext ω; have := retTime_le_succ x n (i + 1) ω; simp; omega]
      exact @MeasurableSet.empty _ (bgrwFiltration k)

private lemma exists_claim31_asymptotic {M p₀ : ℝ} (hM : 1 / 2 ≤ M) (hp₀ : 0 < p₀)
    (hp₀1 : p₀ ≤ 1) (n₀ : ℕ) : ∃ n₁ : ℕ, n₀ ≤ n₁ ∧ 3 ≤ n₁ ∧ ∀ n ≥ n₁,
      let u := Real.log (n : ℝ); let k := ⌈(Real.log u) ^ 2⌉₊; let L := ⌈u ^ M⌉₊ - 1
      1 ≤ k ∧ 1 ≤ L ∧ Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 4)) + (1 - p₀ / 2) ^ k + (k : ℝ) / (L : ℝ) ≤
        2 * (Real.log u) ^ 2 / u ^ M := by
  have hu_top := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlu_top := Real.tendsto_log_atTop.comp hu_top
  have hum_top := (tendsto_rpow_atTop (by linarith : 0 < M)).comp hu_top
  have hev : ∀ᶠ n : ℕ in atTop, n₀ ≤ n ∧ 3 ≤ n ∧ 4 ≤ (Real.log (n : ℝ)) ^ M ∧
      max 3 (2 * (M + Real.log 6) / p₀ + 1) ≤ Real.log (Real.log (n : ℝ)) ∧
      Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 4)) ≤ 1 / (6 * (n : ℝ) ^ M) := by
    filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop 3, hum_top.eventually_ge_atTop 4,
      hlu_top.eventually_ge_atTop (max 3 (2 * (M + Real.log 6) / p₀ + 1)),
      eventually_exp_neg_rpow_le M (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 6)]
      with n h1 h2 h3 h4 h5
    dsimp only [Function.comp_def] at h3 h4; exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨n₁, hn₁⟩ := hev.exists_forall_of_atTop
  refine ⟨max n₁ (max n₀ 3), (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _), fun n hn ↦ ?_⟩
  obtain ⟨_, hn3, hum4, hv_ge, hexp1⟩ := hn₁ n (le_of_max_le_left hn)
  intro u k L; have hu1 : 1 ≤ u := one_le_log_of_three_le hn3
  have hv3 : 3 ≤ Real.log u := (le_max_left _ _).trans hv_ge
  have hv_p : 2 * (M + Real.log 6) / p₀ + 1 ≤ Real.log u := (le_max_right _ _).trans hv_ge
  have hk_pos : 1 ≤ k := Nat.ceil_pos.mpr (by positivity)
  have hceil4 : 4 ≤ ⌈u ^ M⌉₊ := by exact_mod_cast hum4.trans (Nat.le_ceil _)
  have hL_ge : (3 / 4 : ℝ) * u ^ M ≤ (L : ℝ) := by
    have : u ^ M - 1 ≤ (L : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ ⌈u ^ M⌉₊), Nat.cast_one]; linarith [Nat.le_ceil (u ^ M)]
    linarith
  have hk_le : (k : ℝ) ≤ (5 / 4 : ℝ) * (Real.log u) ^ 2 := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ (Real.log u) ^ 2 by positivity)).le; nlinarith
  have hterm3 : (k : ℝ) / (L : ℝ) ≤ (5 / 3 : ℝ) * (Real.log u) ^ 2 / u ^ M := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hL_ge
      (show 0 ≤ (5 / 3 : ℝ) * (Real.log u) ^ 2 / u ^ M by positivity)
    have : (5 / 3 : ℝ) * (Real.log u) ^ 2 / u ^ M * ((3 / 4 : ℝ) * u ^ M) =
        (5 / 4 : ℝ) * (Real.log u) ^ 2 := by field_simp [(by positivity : u ^ M ≠ 0)]
    linarith
  have h16_ub : (1 / 6 : ℝ) / u ^ M ≤ (1 / 6 : ℝ) * (Real.log u) ^ 2 / u ^ M :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hterm2 : (1 - p₀ / 2) ^ k ≤ (1 / 6 : ℝ) * (Real.log u) ^ 2 / u ^ M := by
    have hk_ge : (Real.log u) ^ 2 ≤ (k : ℝ) := Nat.le_ceil _
    have hp_exp : (1 - p₀ / 2) ^ k ≤ Real.exp (-(p₀ / 2) * (Real.log u) ^ 2) :=
      (pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg _) k).trans <|
        (Real.exp_nat_mul _ k).symm.trans_le (Real.exp_le_exp.mpr (by nlinarith))
    have hexp_le : -(p₀ / 2) * (Real.log u) ^ 2 ≤ -(M * Real.log u + Real.log 6) := by
      have := (div_le_iff₀ hp₀).mp (by linarith : 2 * (M + Real.log 6) / p₀ ≤ Real.log u)
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6); nlinarith
    refine (hp_exp.trans (Real.exp_le_exp.mpr hexp_le)).trans ?_
    rwa [Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 6),
      mul_comm M, ← Real.rpow_def_of_pos (by linarith),
      show (u ^ M * 6)⁻¹ = (1 / 6 : ℝ) / u ^ M by ring]
  have hterm1 : Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 4)) ≤
      (1 / 6 : ℝ) * (Real.log u) ^ 2 / u ^ M :=
    (hexp1.trans (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) ((Real.log_le_sub_one_of_pos (by positivity)).trans
        (by linarith)) (by linarith)) (by norm_num)))).trans
      ((by ring : 1 / (6 * u ^ M) = (1 / 6 : ℝ) / u ^ M).trans_le h16_ub)
  have hsum : (1 / 6 : ℝ) * (Real.log u) ^ 2 / u ^ M + (1 / 6 : ℝ) * (Real.log u) ^ 2 / u ^ M +
      (5 / 3 : ℝ) * (Real.log u) ^ 2 / u ^ M = 2 * (Real.log u) ^ 2 / u ^ M := by ring
  exact ⟨hk_pos, by omega, by linarith⟩
private lemma exists_distNat_eq_add_one_ge_pow_aux {M p₀ : ℝ} (hM_ge : 1 / 2 ≤ M)
    (hp₀ : 0 < p₀) (hp₀1 : p₀ ≤ 1) (n₀ : ℕ) :
    ∃ n₁ : ℕ, n₀ ≤ n₁ ∧ ∀ p : ℝ, p₀ ≤ p → p ≤ 1 → ∀ n ≥ n₁,
      (∀ s₀ : BGRWState, IsFiniteBGRW s₀ → ∀ y₀ ∈ s₀.verts,
        1 - Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 4)) ≤ (bgrwStateLaw s₀ p).real
          {ω | ∃ m ≤ n, (Real.log (n : ℝ)) ^ M ≤ ((ω m).distNat (ω m).posNat y₀ : ℝ)}) →
      ∀ s : BGRWState, IsFiniteBGRW s → ∀ y ∈ s.verts,
        (Real.log (n : ℝ)) ^ M ≤ (s.distNat s.posNat y : ℝ) →
        1 - 2 * (Real.log (Real.log (n : ℝ))) ^ 2 / (Real.log (n : ℝ)) ^ M ≤
          (bgrwStateLaw s p).real
            {ω | ∃ t ≤ n, (ω t).distNat (ω t).posNat y = s.distNat s.posNat y + 1} := by
  obtain ⟨n₁, hn₀_le, _, hasym⟩ := exists_claim31_asymptotic hM_ge hp₀ hp₀1 n₀
  refine ⟨n₁, hn₀_le, fun p hp hp1 n hn hadm s hs y hy hdist ↦ ?_⟩
  have hp_pos : 0 < p := lt_of_lt_of_le hp₀ hp; obtain ⟨hk_pos, hL_pos, hsum_asym⟩ := hasym n hn
  set u := Real.log (n : ℝ); set k := ⌈(Real.log u) ^ 2⌉₊; set L := ⌈u ^ M⌉₊ - 1
  obtain ⟨yStar, hyS, hd_xS, hd_xy⟩ :=
    exists_yStar_on_geodesic s hy ((Nat.sub_le _ 1).trans (Nat.ceil_le.mpr hdist))
  set x := s.posNat; set d := s.distNat x y
  have hxyS : x ≠ yStar := fun h ↦ by rw [h, s.distNat_self] at hd_xS; omega
  let Succ : Set (ℕ → BGRWState) := {ω | ∃ t ≤ n, (ω t).distNat (ω t).posNat y = d + 1}
  have hSucc_m : MeasurableSet Succ :=
    (show Succ = ⋃ t ∈ Finset.range (n + 1), {ω | (ω t).distNat (ω t).posNat y = d + 1} by
      ext ω; simp [Succ]) ▸ Finset.measurableSet_biUnion _ fun t _ ↦
        mSet_nat ((measurable_distNat_posNat y).comp (measurable_pi_apply t)) (· = d + 1)
  let E₁ : Set (ℕ → BGRWState) := Succᶜ ∩ {ω | n < tauYStar yStar n ω}
  let A : ℕ → Set (ℕ → BGRWState) := fun i ↦
    {ω | retTime x n i ω ≤ n ∧ ∀ t ≤ retTime x n i ω, (ω t).distNat (ω t).posNat y ≠ d + 1}
  let Ex : ℕ → Set (ℕ → BGRWState) := fun i ↦ {ω | retTime x n i ω < tauYStar yStar n ω ∧
    tauYStar yStar n ω ≤ n ∧ tauYStar yStar n ω < retTime x n (i + 1) ω}
  let E₃ : Set (ℕ → BGRWState) := ⋃ i ∈ Finset.range k, Ex i
  have hae_cov : ∀ᵐ ω ∂bgrwStateLaw s p, ω ∈ Succᶜ → ω ∈ (E₁ ∪ A k) ∪ E₃ := by
    filter_upwards [bgrwStateLaw_ae_zero s p] with ω h0 hfail
    by_cases hgt : n < tauYStar yStar n ω; · exact .inl (.inl ⟨hfail, hgt⟩)
    have hty_le : tauYStar yStar n ω ≤ n := not_lt.mp hgt
    have hty_eq := (tauYStar_le_iff hty_le).mp rfl
    by_cases hrk : retTime x n k ω ≤ n
    · exact .inl (.inr ⟨hrk, fun t ht heq ↦ hfail ⟨t, ht.trans hrk, heq⟩⟩)
    · have hr0 : retTime x n 0 ω < tauYStar yStar n ω := Nat.pos_of_ne_zero fun h0_eq ↦
        hxyS (by have hy0 : (ω 0).posNat = yStar := (h0_eq ▸ hty_eq).1; rwa [h0] at hy0)
      have hex_i : ∀ m : ℕ, tauYStar yStar n ω < retTime x n m ω →
          ∃ i < m, retTime x n i ω ≤ tauYStar yStar n ω ∧
            tauYStar yStar n ω < retTime x n (i + 1) ω := fun m ↦ by
        induction m with
        | zero => intro h; exact absurd h (not_lt_of_ge hr0.le)
        | succ m ih =>
          intro hm; by_cases hle : retTime x n m ω ≤ tauYStar yStar n ω
          · exact ⟨m, Nat.lt_succ_self m, hle, hm⟩
          · obtain ⟨i, him, h1, h2⟩ := ih (not_le.mp hle)
            exact ⟨i, Nat.lt_succ_of_lt him, h1, h2⟩
      obtain ⟨i, hik, h1, h2⟩ := hex_i k (by omega)
      have hlt1 : retTime x n i ω < tauYStar yStar n ω := by
        rcases i with _ | i'; · exact hr0
        exact lt_of_le_of_ne h1 fun heq_r ↦
          hxyS (((retTime_succ_eq_of_le hty_le).mp heq_r).2.1.symm.trans hty_eq.1)
      exact .inr (mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hik, hlt1, hty_le, h2⟩)
  have hb_E₁ : (bgrwStateLaw s p).real E₁ ≤ Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 4)) := by
    let AdmS : Set (ℕ → BGRWState) :=
      {ω | ∃ m ≤ n, u ^ M ≤ ((ω m).distNat (ω m).posNat yStar : ℝ)}
    have hAdm_m : MeasurableSet AdmS :=
      (show AdmS = ⋃ m ∈ Finset.range (n + 1),
          {ω | u ^ M ≤ ((ω m).distNat (ω m).posNat yStar : ℝ)} by ext ω; simp [AdmS]) ▸
        Finset.measurableSet_biUnion _ fun m _ ↦ mSet_nat
          ((measurable_distNat_posNat yStar).comp (measurable_pi_apply m))
          (fun r ↦ u ^ M ≤ (r : ℝ))
    have hae_sub1 : ∀ᵐ ω ∂bgrwStateLaw s p, ω ∈ E₁ → ω ∈ AdmSᶜ := by
      filter_upwards [ae_bgrwStateLaw_bgrwStep s p,
        ae_bgrwStateLaw_abs_distNat_sub_le_one s p hy] with ω ⟨h0, hstep⟩ habs ⟨hfail, hgt⟩
      change n < tauYStar yStar n ω at hgt; rw [tauYStar_gt_n_iff] at hgt
      have hd_le : ∀ t ≤ n, (ω t).distNat (ω t).posNat y ≤ d := fun t ↦ by
        induction t with
        | zero => intro _; rw [h0]
        | succ t ih =>
          intro htn; have := ih (by omega); have h1 := abs_le.mp (habs t)
          have : (ω (t + 1)).distNat (ω (t + 1)).posNat y ≠ d + 1 :=
            fun he ↦ hfail ⟨t + 1, htn, he⟩
          omega
      have hinv : ∀ t ≤ n, (ω t).distNat (ω t).posNat y =
          (ω t).distNat (ω t).posNat yStar + (ω t).distNat yStar y := fun t ↦ by
        induction t with
        | zero => intro _; rw [h0]; change d = s.distNat x yStar + s.distNat yStar y; omega
        | succ t ih =>
          intro htn; exact bgrwStep_dist_yStar_inv (hstep t)
            (verts_subset_of_steps hstep (Nat.zero_le t) (h0.symm ▸ hyS))
            (verts_subset_of_steps hstep (Nat.zero_le t) (h0.symm ▸ hy))
            (hgt t (by omega)) (ih (by omega))
      rintro ⟨m, hmn, hm_ge⟩; have hdm_y := hd_le m hmn; have hdm_inv := hinv m hmn
      have hdyS : (ω m).distNat yStar y = s.distNat yStar y := by
        have := steps_distNat_eq hstep (Nat.zero_le m) (h0.symm ▸ hyS) (h0.symm ▸ hy)
        rwa [h0] at this
      have hm_r : ((ω m).distNat (ω m).posNat yStar : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast (show (ω m).distNat (ω m).posNat yStar ≤ L by omega)
      have hL_lt : (L : ℝ) < u ^ M := by
        dsimp only [L]; rw [Nat.cast_sub (by omega : 1 ≤ ⌈u ^ M⌉₊), Nat.cast_one]
        linarith [Nat.ceil_lt_add_one (show 0 ≤ u ^ M by positivity)]
      linarith
    have hle1 : (bgrwStateLaw s p).real E₁ ≤ (bgrwStateLaw s p).real AdmSᶜ :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (t := AdmSᶜ) hae_sub1)
    rw [probReal_compl_eq_one_sub hAdm_m] at hle1; linarith [hadm s hs yStar hyS]
  have hpos_ret : ∀ {i} {ω : ℕ → BGRWState}, ω 0 = s → retTime x n i ω ≤ n →
      (ω (retTime x n i ω)).posNat = x := by
    intro i ω h0 hle; rcases i with _ | i'; · change (ω 0).posNat = x; rw [h0]
    exact ((retTime_succ_eq_of_le hle).mp rfl).2.1
  have hb_A : ∀ i : ℕ, (bgrwStateLaw s p).real (A i) ≤ (1 - p / 2) ^ i := fun i ↦ by
    induction i with
    | zero => simp [measureReal_le_one]
    | succ i ih =>
      let Bbad : Set (ℕ → BGRWState) := {η | (η 1).distNat (η 1).posNat y ≠ d + 1}
      have hBbad_m : MeasurableSet Bbad :=
        mSet_nat ((measurable_distNat_posNat y).comp (measurable_pi_apply 1)) (· ≠ d + 1)
      have hAi_stop :
          ∀ r : ℕ, MeasurableSet[bgrwFiltration r] (A i ∩ {ω | retTime x n i ω = r}) := fun r ↦ by
        by_cases hrn : r ≤ n
        · rw [show A i ∩ {ω | retTime x n i ω = r} = {ω | retTime x n i ω = r} ∩
              ⋂ t ∈ Finset.range (r + 1), {ω | (ω t).distNat (ω t).posNat y ≠ d + 1} by
            ext ω; simp only [A, mem_inter_iff, mem_ofPred_eq, mem_iInter, Finset.mem_range,
              Nat.lt_succ_iff]
            exact ⟨fun ⟨⟨_, hall⟩, hreq⟩ ↦ ⟨hreq, fun t ht ↦ hall t (hreq ▸ ht)⟩,
              fun ⟨hreq, hall⟩ ↦ ⟨⟨hreq ▸ hrn, fun t ht ↦ hall t (hreq ▸ ht)⟩, hreq⟩⟩]
          exact (measurableSet_retTime x n i r).inter
            (Finset.measurableSet_biInter (Finset.range (r + 1)) fun t ht ↦ mSet_nat
              ((measurable_distNat_posNat y).comp
                (fAdapt (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)))) (· ≠ d + 1))
        · rw [show A i ∩ {ω | retTime x n i ω = r} = ∅ by ext ω; simp [A]; omega]
          exact @MeasurableSet.empty _ (bgrwFiltration r)
      have hsub_A : A (i + 1) ⊆ A i ∩ {ω | (fun m ↦ ω (retTime x n i ω + m)) ∈ Bbad} :=
        fun ω ⟨hret_le, hall⟩ ↦ by
          have := ((retTime_succ_eq_of_le hret_le).mp rfl).1
          exact ⟨⟨by omega, fun t ht ↦ hall t (by omega)⟩, hall _ (by omega)⟩
      have hae_bad : ∀ᵐ ω ∂bgrwStateLaw s p, ω ∈ A i →
          (bgrwStateLaw (ω (retTime x n i ω)) p).real Bbad ≤ 1 - p / 2 := by
        filter_upwards [ae_bgrwStateLaw_verts_mono s p, ae_bgrwStateLaw_distNat_eq s p]
          with ω ⟨h0, _, hsub, _⟩ hdeq ⟨hri_le, _⟩
        set T := ω (retTime x n i ω)
        have hdT : T.distNat T.posNat y = d := by
          rw [hpos_ret h0 hri_le, hdeq _ s.posNat_mem_verts hy]
        let Sinc : Set (ℕ → BGRWState) :=
          {η | (η 1).distNat (η 1).posNat y = T.distNat T.posNat y + 1}
        have hSinc_m : MeasurableSet Sinc := mSet_nat
          ((measurable_distNat_posNat y).comp (measurable_pi_apply 1))
          (· = T.distNat T.posNat y + 1)
        rw [show Bbad = Sincᶜ by ext η; simp [Bbad, Sinc, hdT], probReal_compl_eq_one_sub hSinc_m]
        linarith [bgrwStateLaw_real_step_distNat_add_one_ge hp_pos hp1 T (hsub _ hy)]
      exact ((measureReal_mono hsub_A).trans
        (bgrwStateLaw_real_inter_shift_stopping_le s p hAi_stop hBbad_m (by linarith)
          hae_bad)).trans ((mul_le_mul_of_nonneg_left ih (by linarith)).trans_eq (by ring))
  have hb_E₂ : (bgrwStateLaw s p).real (A k) ≤ (1 - p₀ / 2) ^ k :=
    (hb_A k).trans (pow_le_pow_left₀ (by linarith) (by linarith) k)
  have hb_Ex : ∀ i < k, (bgrwStateLaw s p).real (Ex i) ≤ 1 / (L : ℝ) := fun i _ ↦ by
    let Hi : Set (ℕ → BGRWState) := {ω | retTime x n i ω ≤ n}
    let Bexc : Set (ℕ → BGRWState) :=
      {η | ∃ m, 1 ≤ m ∧ m ≤ n ∧ (η m).posNat = yStar ∧ ∀ r, 1 ≤ r → r < m → (η r).posNat ≠ x}
    have hBexc_m : MeasurableSet Bexc := by
      rw [show Bexc = ⋃ m ∈ Finset.Icc 1 n, ({η | (η m).posNat = yStar} ∩
          ⋂ r ∈ Finset.Ico 1 m, {η | (η r).posNat ≠ x}) by
        ext η; simp only [Bexc, mem_ofPred_eq, mem_iUnion, Finset.mem_Icc, mem_inter_iff,
          mem_iInter, Finset.mem_Ico]
        exact ⟨fun ⟨m, h1, h2, hy1, ha⟩ ↦ ⟨m, ⟨h1, h2⟩, hy1, fun r ⟨hr1, hr2⟩ ↦ ha r hr1 hr2⟩,
          fun ⟨m, ⟨h1, h2⟩, hy1, ha⟩ ↦ ⟨m, h1, h2, hy1, fun r hr1 hr2 ↦ ha r ⟨hr1, hr2⟩⟩⟩]
      exact Finset.measurableSet_biUnion _ fun m _ ↦
        (mSet_nat (measurable_posNat.comp (measurable_pi_apply m)) (· = yStar)).inter
          (Finset.measurableSet_biInter _ fun r _ ↦
            mSet_nat (measurable_posNat.comp (measurable_pi_apply r)) (· ≠ x))
    have hHi_stop :
        ∀ r : ℕ, MeasurableSet[bgrwFiltration r] (Hi ∩ {ω | retTime x n i ω = r}) := fun r ↦ by
      by_cases hrn : r ≤ n
      · rw [show Hi ∩ {ω | retTime x n i ω = r} = {ω | retTime x n i ω = r} by
          ext ω; simp [Hi]; omega]
        exact measurableSet_retTime x n i r
      · rw [show Hi ∩ {ω | retTime x n i ω = r} = ∅ by ext ω; simp [Hi]; omega]
        exact @MeasurableSet.empty _ (bgrwFiltration r)
    have hsub_Ex : Ex i ⊆ Hi ∩ {ω | (fun m ↦ ω (retTime x n i ω + m)) ∈ Bexc} :=
      fun ω ⟨hlt1, hty_le, hlt2⟩ ↦ by
        set ri := retTime x n i ω; set ty := tauYStar yStar n ω
        refine ⟨show ri ≤ n by omega, ty - ri, by omega, by omega, ?_, ?_⟩
        · change (ω (ri + (ty - ri))).posNat = yStar
          rw [show ri + (ty - ri) = ty by omega]; exact ((tauYStar_le_iff hty_le).mp rfl).1
        · intro r hr1 hrm hrx; change (ω (ri + r)).posNat = x at hrx
          have hret_next : retTime x n (i + 1) ω ≤ ri + r := by
            dsimp only [retTime]; split_ifs with hcand'
            · exact @Nat.find_min' _ (Classical.decPred _) hcand' _ ⟨by omega, by omega, hrx⟩
            · exact absurd ⟨ri + r, by omega, by omega, hrx⟩ hcand'
          omega
    have hae_exc : ∀ᵐ ω ∂bgrwStateLaw s p, ω ∈ Hi →
        (bgrwStateLaw (ω (retTime x n i ω)) p).real Bexc ≤ 1 / (L : ℝ) := by
      filter_upwards [ae_bgrwStateLaw_verts_mono s p, ae_bgrwStateLaw_distNat_eq s p]
        with ω ⟨h0, _, hsub, _⟩ hdeq hri_le
      exact excursion_hit_before_le hL_pos p _ (hsub _ s.posNat_mem_verts) (hsub _ hyS)
        ((hdeq _ s.posNat_mem_verts hyS).trans hd_xS) (hpos_ret h0 hri_le) n
    exact ((measureReal_mono hsub_Ex).trans
      (bgrwStateLaw_real_inter_shift_stopping_le s p hHi_stop hBexc_m (by positivity)
        hae_exc)).trans ((mul_le_mul_of_nonneg_left measureReal_le_one (by positivity)).trans_eq
          (mul_one _))
  have hb_E₃ : (bgrwStateLaw s p).real E₃ ≤ (k : ℝ) / (L : ℝ) :=
    (measureReal_biUnion_finset_le _ _).trans <|
      (Finset.sum_le_sum fun i hi ↦ hb_Ex i (Finset.mem_range.mp hi)).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
  have hfail_le : (bgrwStateLaw s p).real Succᶜ ≤
      (bgrwStateLaw s p).real E₁ + (bgrwStateLaw s p).real (A k) + (bgrwStateLaw s p).real E₃ :=
    ((ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono_ae (t := (E₁ ∪ A k) ∪ E₃) hae_cov)).trans
      (measureReal_union_le _ _)).trans (add_le_add (measureReal_union_le E₁ (A k)) le_rfl)
  have hcompl := probReal_compl_eq_one_sub hSucc_m (μ := bgrwStateLaw s p)
  linarith

/-- Uniform-in-`p` one-unit distance growth from distance at least `(log n) ^ M` (Claim 3.1,
uniform form). -/
theorem exists_distNat_eq_add_one_ge_pow_uniform {M : ℝ} (hM_ge : 1 / 2 ≤ M)
    (hM : IsUniformAdmissible M) {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ∃ n₁ : ℕ, ∀ p : ℝ, p₀ ≤ p → p ≤ 1 → ∀ n ≥ n₁, ∀ s : BGRWState, IsFiniteBGRW s →
      ∀ y ∈ s.verts, (Real.log (n : ℝ)) ^ M ≤ (s.distNat s.posNat y : ℝ) →
        1 - 2 * (Real.log (Real.log (n : ℝ))) ^ 2 / (Real.log (n : ℝ)) ^ M ≤
          (bgrwStateLaw s p).real
            {ω | ∃ t ≤ n, (ω t).distNat (ω t).posNat y = s.distNat s.posNat y + 1} := by
  by_cases hp₀1 : p₀ ≤ 1
  · obtain ⟨n₀, hn₀⟩ := hM.2 p₀ hp₀
    obtain ⟨n₁, hn₀_le, haux⟩ := exists_distNat_eq_add_one_ge_pow_aux hM_ge hp₀ hp₀1 n₀
    exact ⟨n₁, fun p hp hp1 n hn ↦ haux p hp hp1 n hn (hn₀ p hp hp1 n (hn₀_le.trans hn))⟩
  · exact ⟨0, fun p hp hp1 ↦ absurd (hp.trans hp1) hp₀1⟩

/-- One-unit distance growth from distance at least `(log n) ^ M` (Claim 3.1, exponent-`M`
form). -/
theorem exists_distNat_eq_add_one_ge_pow {M : ℝ} (hM_ge : 1 / 2 ≤ M) (hM : IsAdmissible M)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ s : BGRWState, IsFiniteBGRW s →
      ∀ y ∈ s.verts, (Real.log (n : ℝ)) ^ M ≤ (s.distNat s.posNat y : ℝ) →
        1 - 2 * (Real.log (Real.log (n : ℝ))) ^ 2 / (Real.log (n : ℝ)) ^ M ≤
          (bgrwStateLaw s p).real
            {ω | ∃ t ≤ n, (ω t).distNat (ω t).posNat y = s.distNat s.posNat y + 1} := by
  obtain ⟨n₀, hn₀⟩ := hM.2 p hp0 hp1
  obtain ⟨n₁, hn₀_le, haux⟩ := exists_distNat_eq_add_one_ge_pow_aux hM_ge hp0 hp1 n₀
  exact ⟨n₁, fun n hn ↦ haux p le_rfl hp1 n hn (hn₀ n (hn₀_le.trans hn))⟩

end Claim3_1

end Papers.arxiv_1709_10506
