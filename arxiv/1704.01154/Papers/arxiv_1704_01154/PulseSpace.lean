module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Lamport, Richard Palais, "On the
   Glitch Phenomenon", arXiv:1704.01154 (v1), https://arxiv.org/abs/1704.01154v1. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_1704_01154.CompactOpenMetric
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Shifted Pulse Waveforms and Path-Connectedness of Decision Pulse Spaces

This module formalizes the pulse-waveform model and path-connectedness analysis of output pulse
spaces in the compact-open topology on `C(ℝ, ℝ)` from `arXiv:1704.01154v1` (lines 291–312 and
378–420):

- Compactly supported, nonnegative, nontrivial continuous pulse waveforms `PulseShape` and their
  time-shifts `p.shift s : C(ℝ, ℝ)` defined by `t ↦ p.toFun (t - s)`.
- Continuity of `s ↦ p.shift s` into `C(ℝ, ℝ)` with the compact-open topology, and convergence
  `p.shift s → 0` as `s → +∞`.
- Exact decision pulse sets `decidedPulseSet p r` (`𝒰_r`, `0 < s ≤ r`) and unbounded decision
  pulse sets `allPulseSet p` (`𝒰_∞`, including the zero hang-up output `0`).
- Non-path-connectedness of `decidedPulseSet p r` for every `r > 0` (and absence of a path from
  `p.shift 1` to `-p.shift 1` in `decidedPulseSet p r` for `r ≥ 1`, in particular `r = 100`),
  contrasted with path-connectedness of `allPulseSet p` via the repaired piecewise path
  `repairedPulsePath p`.
- Extension to approximate pulse neighborhoods `approxDecidedPulseSet p r ε` (non-path-connected
  for sufficiently small `ε > 0`) and `approxAllPulseSet p ε` (path-connected for all `ε > 0`).

## Main declarations

- `Papers.arxiv_1704_01154.PulseShape`: compactly supported nonnegative nontrivial pulse.
- `Papers.arxiv_1704_01154.standardPulse`: concrete triangular pulse witness from `tentSeq 1`.
- `Papers.arxiv_1704_01154.PulseShape.shift`: shifted pulse `t ↦ p.toFun (t - s)`.
- `Papers.arxiv_1704_01154.PulseShape.continuous_shift`: continuity of `p.shift`.
- `Papers.arxiv_1704_01154.PulseShape.tendsto_shift_atTop`: `p.shift s → 0` as `s → +∞`.
- `Papers.arxiv_1704_01154.decidedPulseSet`, `Papers.arxiv_1704_01154.allPulseSet`: the
  output pulse families `𝒰_r` and `𝒰_∞`.
- `Papers.arxiv_1704_01154.not_isPathConnected_decidedPulseSet`: `𝒰_r` is not path-connected
  for any `r > 0`.
- `Papers.arxiv_1704_01154.repairedPulsePath`,
  `Papers.arxiv_1704_01154.isPathConnected_allPulseSet`: repaired path from `p.shift 1` to
  `-p.shift 1` and path-connectedness of `𝒰_∞`.
- `Papers.arxiv_1704_01154.approxDecidedPulseSet`,
  `Papers.arxiv_1704_01154.approxAllPulseSet`,
  `Papers.arxiv_1704_01154.not_isPathConnected_approxDecidedPulseSet`,
  `Papers.arxiv_1704_01154.isPathConnected_approxAllPulseSet`: approximate-pulse analogues.

## Source correspondence

- `main.tex` (`arXiv:1704.01154v1`), lines 291–312 and 378–420.

## Formalization Notes

- In `main.tex` (`arXiv:1704.01154v1`), lines 408–413, the path `π : [0, 1] → 𝒰_∞` is
  described in prose with `π(1) = p_1` instead of `π(1) = -p_1`, and the third branch for
  `1/2 < s ≤ 1` omits the minus sign (`p_{1/(2s-1)}` instead of `-p_{1/(2s-1)}`, and writes
  `1/2 ≤ s ≤ 1` overlapping `s = 1/2`). We formalize the repaired path `repairedPulsePath` with
  `-p.shift (1 / (2 * s - 1))` on `1/2 < s` and record `literalThirdBranch_ne_neg_shift_one`.
-/

@[expose] public section

namespace Papers.arxiv_1704_01154

open Filter Set Topology

section PulseShapeDefs

/-- A compactly supported, nonnegative, nontrivial continuous pulse waveform `p : C(ℝ, ℝ)`
supported in `[0, p.supportBound]` (`arXiv:1704.01154v1`, lines 299–303 and 378–381). -/
structure PulseShape where
  /-- Underlying continuous waveform. -/
  toFun : C(ℝ, ℝ)
  /-- Nonnegativity of the pulse waveform. -/
  nonneg : ∀ t : ℝ, 0 ≤ toFun t
  /-- Upper endpoint of the support interval `[0, supportBound]`. -/
  supportBound : ℝ
  /-- Positivity of the support bound. -/
  supportBound_pos : 0 < supportBound
  /-- The waveform vanishes outside `[0, supportBound]`. -/
  eq_zero_of_not_mem_Icc : ∀ t : ℝ, t ∉ Icc 0 supportBound → toFun t = 0
  /-- Existence of a point where the pulse is strictly positive. -/
  pos_witness : ∃ t₀ : ℝ, 0 < toFun t₀

/-- Any point where `p.toFun t > 0` lies in `[0, p.supportBound]`. -/
lemma PulseShape.mem_Icc_of_pos (p : PulseShape) {t : ℝ} (ht : 0 < p.toFun t) :
    t ∈ Icc 0 p.supportBound := by
  by_contra hnot
  exact ht.ne' (p.eq_zero_of_not_mem_Icc t hnot)

/-- Concrete triangular pulse witness built from `tentSeq 1` on `[0, 2]`. -/
noncomputable def standardPulse : PulseShape where
  toFun := tentSeq 1
  nonneg := tentSeq_nonneg 1
  supportBound := 2
  supportBound_pos := by norm_num
  eq_zero_of_not_mem_Icc t ht := by
    rw [tentSeq_apply]
    simp only [Nat.cast_one, one_mul, mem_Icc, not_and_or, not_le] at ht ⊢
    rcases ht with hlt | hgt
    · exact max_eq_left (le_trans (min_le_left _ _) hlt.le)
    · exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
  pos_witness := ⟨1, by rw [tentSeq_apply]; norm_num⟩

instance : Nonempty PulseShape := ⟨standardPulse⟩

@[simp]
lemma standardPulse_toFun : standardPulse.toFun = tentSeq 1 :=
  rfl

@[simp]
lemma standardPulse_supportBound : standardPulse.supportBound = 2 :=
  rfl

/-- The shifted pulse `p_s(t) = p(t - s)` starting at time `s` (`arXiv:1704.01154v1`,
lines 300–303). -/
def PulseShape.shift (p : PulseShape) (s : ℝ) : C(ℝ, ℝ) where
  toFun t := p.toFun (t - s)
  continuous_toFun := p.toFun.continuous.comp (continuous_id.sub continuous_const)

@[simp]
lemma PulseShape.shift_apply (p : PulseShape) (s t : ℝ) :
    p.shift s t = p.toFun (t - s) :=
  rfl

lemma PulseShape.shift_nonneg (p : PulseShape) (s t : ℝ) :
    0 ≤ p.shift s t :=
  p.nonneg (t - s)

/-- Translation covariance `p_{s + ε}(t) = p_s(t - ε)` (`arXiv:1704.01154v1`, line 303). -/
lemma PulseShape.shift_add (p : PulseShape) (s ε t : ℝ) :
    p.shift (s + ε) t = p.shift s (t - ε) := by
  simp only [PulseShape.shift_apply]; congr 1; ring

/-- `p.shift s t = 0` for all times `t < s`. -/
lemma PulseShape.shift_eq_zero_of_lt (p : PulseShape) {s t : ℝ} (ht : t < s) :
    p.shift s t = 0 :=
  p.eq_zero_of_not_mem_Icc (t - s) (fun h ↦ by linarith [h.1])

/-- `p.shift s t = 0` for all times `t > s + p.supportBound`. -/
lemma PulseShape.shift_eq_zero_of_gt (p : PulseShape) {s t : ℝ} (ht : s + p.supportBound < t) :
    p.shift s t = 0 :=
  p.eq_zero_of_not_mem_Icc (t - s) (fun h ↦ by linarith [h.2])

/-- If `0 ≤ r < s`, then `intervalSupDist r (p.shift s) 0 = 0` (`arXiv:1704.01154v1`,
line 386). -/
lemma PulseShape.intervalSupDist_shift_zero_of_lt (p : PulseShape) {r s : ℝ}
    (hr : 0 ≤ r) (hrs : r < s) :
    intervalSupDist r (p.shift s) 0 = 0 := by
  apply le_antisymm _ (intervalSupDist_nonneg r (p.shift s) 0)
  rw [intervalSupDist_le_iff hr]
  intro t ht
  rw [p.shift_eq_zero_of_lt (lt_of_le_of_lt ht.2 hrs), ContinuousMap.zero_apply, dist_self]

/-- The shift map `s ↦ p.shift s` is continuous into `C(ℝ, ℝ)` equipped with the compact-open
topology (`arXiv:1704.01154v1`, lines 380–383). -/
theorem PulseShape.continuous_shift (p : PulseShape) :
    Continuous p.shift := by
  rw [continuous_compactOpen_iff_intervalSupDist]
  intro s₀ r hr
  rw [Metric.tendsto_nhds]
  intro ε hε
  set R : ℝ := r + |s₀| + 1
  have hK : IsCompact (Icc (-R) R) := isCompact_Icc
  have huc : UniformContinuousOn p.toFun (Icc (-R) R) :=
    hK.uniformContinuousOn_of_continuous p.toFun.continuous.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  rw [Metric.nhds_basis_ball.eventually_iff]
  refine ⟨min 1 δ, lt_min zero_lt_one hδ_pos, fun s hs ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalSupDist_nonneg r (p.shift s) (p.shift s₀))]
  have hle : intervalSupDist r (p.shift s) (p.shift s₀) ≤ ε / 2 := by
    rw [intervalSupDist_le_iff hr.le]
    intro t ht
    have ht_abs : |t| ≤ r := abs_le.mpr ht
    have hs_abs : |s| ≤ |s₀| + 1 := by
      linarith [abs_sub_abs_le_abs_sub s s₀, lt_of_lt_of_le hs (min_le_left _ _)]
    have hts : t - s ∈ Icc (-R) R := abs_le.mp <|
      le_trans (abs_sub t s) (by linarith [add_le_add ht_abs hs_abs])
    have hts₀ : t - s₀ ∈ Icc (-R) R := abs_le.mp <|
      le_trans (abs_sub t s₀) (by linarith [add_le_add_left ht_abs |s₀|])
    have hdist_arg : dist (t - s) (t - s₀) < δ := by
      rw [Real.dist_eq, show (t - s) - (t - s₀) = -(s - s₀) by ring, abs_neg]
      exact lt_of_lt_of_le hs (min_le_right _ _)
    exact (hδ (t - s) hts (t - s₀) hts₀ hdist_arg).le
  linarith

/-- As `s → +∞`, `p.shift s → 0` in the compact-open topology on `C(ℝ, ℝ)`
(`arXiv:1704.01154v1`, lines 384–386). -/
theorem PulseShape.tendsto_shift_atTop (p : PulseShape) :
    Tendsto p.shift atTop (𝓝 0) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  filter_upwards [eventually_gt_atTop R] with s hs t ht
  have hdist : |t| ≤ R := by simpa [Real.dist_eq] using hR ht
  rw [ContinuousMap.zero_apply, dist_comm,
    p.shift_eq_zero_of_lt (lt_of_le_of_lt ((abs_le.mp hdist).2) hs), dist_self]
  exact hε

end PulseShapeDefs

section IntervalSignedSup

private noncomputable def intervalSupVal (R : ℝ) (f : C(ℝ, ℝ)) : ℝ :=
  sSup (f '' Icc (-R) R)

private lemma intervalSupVal_bddAbove (R : ℝ) (f : C(ℝ, ℝ)) :
    BddAbove (f '' Icc (-R) R) :=
  (isCompact_Icc.image f.continuous).bddAbove

private lemma intervalSupVal_nonempty {R : ℝ} (hR : 0 ≤ R) (f : C(ℝ, ℝ)) :
    (f '' Icc (-R) R).Nonempty :=
  ⟨f 0, 0, ⟨by linarith, hR⟩, rfl⟩

private lemma le_intervalSupVal {R t : ℝ} (ht : t ∈ Icc (-R) R) (f : C(ℝ, ℝ)) :
    f t ≤ intervalSupVal R f :=
  le_csSup (intervalSupVal_bddAbove R f) ⟨t, ht, rfl⟩

private lemma intervalSupVal_le_iff {R C : ℝ} (hR : 0 ≤ R) (f : C(ℝ, ℝ)) :
    intervalSupVal R f ≤ C ↔ ∀ t ∈ Icc (-R) R, f t ≤ C := by
  refine ⟨fun h t ht ↦ le_trans (le_intervalSupVal ht f) h, fun h ↦ ?_⟩
  refine csSup_le (intervalSupVal_nonempty hR f) ?_
  rintro _ ⟨t, ht, rfl⟩; exact h t ht

private lemma intervalSupVal_sub_le {R : ℝ} (hR : 0 ≤ R) (f g : C(ℝ, ℝ)) :
    intervalSupVal R f - intervalSupVal R g ≤ intervalSupDist R f g := by
  suffices h : intervalSupVal R f ≤ intervalSupVal R g + intervalSupDist R f g by linarith
  rw [intervalSupVal_le_iff hR]
  intro t ht
  have hd : f t - g t ≤ intervalSupDist R f g :=
    le_trans (le_abs_self _) (by simpa [Real.dist_eq] using dist_le_intervalSupDist ht f g)
  linarith [le_intervalSupVal ht g]

private lemma abs_intervalSupVal_sub_le {R : ℝ} (hR : 0 ≤ R) (f g : C(ℝ, ℝ)) :
    |intervalSupVal R f - intervalSupVal R g| ≤ intervalSupDist R f g := by
  refine abs_le.mpr ⟨?_, intervalSupVal_sub_le hR f g⟩
  have := intervalSupVal_sub_le hR g f
  rw [intervalSupDist_comm] at this
  linarith

private lemma continuous_intervalSupVal {R : ℝ} (hR : 0 < R) :
    Continuous (intervalSupVal R) := by
  rw [continuous_iff_continuousAt]
  intro f₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hlim := Metric.tendsto_nhds.mp
    ((continuous_compactOpen_iff_intervalSupDist.mp continuous_id) f₀ R hR) ε hε
  filter_upwards [hlim] with f hf
  dsimp only [id_eq] at hf
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalSupDist_nonneg R f f₀)] at hf
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_intervalSupVal_sub_le hR.le f f₀) hf

private noncomputable def signedPulseAmp (R : ℝ) (f : C(ℝ, ℝ)) : ℝ :=
  intervalSupVal R f - intervalSupVal R (-f)

private lemma continuous_signedPulseAmp {R : ℝ} (hR : 0 < R) :
    Continuous (signedPulseAmp R) :=
  (continuous_intervalSupVal hR).sub ((continuous_intervalSupVal hR).comp continuous_neg)

private lemma signedPulseAmp_shift_ge (p : PulseShape) {r s : ℝ}
    (hs : s ∈ Ioc 0 r) {t₀ : ℝ} (ht₀ : 0 < p.toFun t₀) :
    p.toFun t₀ ≤ signedPulseAmp (r + p.supportBound) (p.shift s) := by
  set R : ℝ := r + p.supportBound
  have hR : 0 < R := by linarith [hs.1, hs.2, p.supportBound_pos]
  have ht₀_mem := p.mem_Icc_of_pos ht₀
  have hmem : s + t₀ ∈ Icc (-R) R :=
    ⟨by linarith [hs.1, ht₀_mem.1], by linarith [hs.2, ht₀_mem.2]⟩
  have hpos : p.toFun t₀ ≤ intervalSupVal R (p.shift s) :=
    (by simp [PulseShape.shift_apply] : (p.shift s) (s + t₀) = p.toFun t₀) ▸
      le_intervalSupVal hmem (p.shift s)
  have hneg : intervalSupVal R (-p.shift s) ≤ 0 := by
    rw [intervalSupVal_le_iff hR.le]
    intro t _
    simp only [ContinuousMap.neg_apply, Left.neg_nonpos_iff]
    exact p.shift_nonneg s t
  unfold signedPulseAmp
  linarith

private lemma signedPulseAmp_neg_shift_le (p : PulseShape) {r s : ℝ}
    (hs : s ∈ Ioc 0 r) {t₀ : ℝ} (ht₀ : 0 < p.toFun t₀) :
    signedPulseAmp (r + p.supportBound) (-p.shift s) ≤ -p.toFun t₀ := by
  have h := signedPulseAmp_shift_ge p hs ht₀
  unfold signedPulseAmp at h ⊢
  rw [neg_neg]
  linarith

end IntervalSignedSup

section PulseSpaces

/-- The set `𝒰_r = {± p_s | 0 < s ≤ r}` of output pulses decided by time `r`
(`arXiv:1704.01154v1`, lines 402–404). -/
def decidedPulseSet (p : PulseShape) (r : ℝ) : Set C(ℝ, ℝ) :=
  {f | ∃ s ∈ Ioc 0 r, f = p.shift s ∨ f = -p.shift s}

@[simp]
lemma mem_decidedPulseSet_iff (p : PulseShape) (r : ℝ) (f : C(ℝ, ℝ)) :
    f ∈ decidedPulseSet p r ↔ ∃ s ∈ Ioc 0 r, f = p.shift s ∨ f = -p.shift s :=
  Iff.rfl

lemma shift_mem_decidedPulseSet (p : PulseShape) {r s : ℝ} (hs : s ∈ Ioc 0 r) :
    p.shift s ∈ decidedPulseSet p r :=
  ⟨s, hs, Or.inl rfl⟩

lemma neg_shift_mem_decidedPulseSet (p : PulseShape) {r s : ℝ} (hs : s ∈ Ioc 0 r) :
    -p.shift s ∈ decidedPulseSet p r :=
  ⟨s, hs, Or.inr rfl⟩

/-- The unbounded decision pulse set `𝒰_∞ = {± p_s | 0 < s} ∪ {0}` including the zero
hang-up output (`arXiv:1704.01154v1`, lines 403–404). -/
def allPulseSet (p : PulseShape) : Set C(ℝ, ℝ) :=
  {f | ∃ s : ℝ, 0 < s ∧ (f = p.shift s ∨ f = -p.shift s)} ∪ {0}

@[simp]
lemma mem_allPulseSet_iff (p : PulseShape) (f : C(ℝ, ℝ)) :
    f ∈ allPulseSet p ↔ (∃ s : ℝ, 0 < s ∧ (f = p.shift s ∨ f = -p.shift s)) ∨ f = 0 :=
  Iff.rfl

lemma shift_mem_allPulseSet (p : PulseShape) {s : ℝ} (hs : 0 < s) :
    p.shift s ∈ allPulseSet p :=
  Or.inl ⟨s, hs, Or.inl rfl⟩

lemma neg_shift_mem_allPulseSet (p : PulseShape) {s : ℝ} (hs : 0 < s) :
    -p.shift s ∈ allPulseSet p :=
  Or.inl ⟨s, hs, Or.inr rfl⟩

lemma zero_mem_allPulseSet (p : PulseShape) :
    (0 : C(ℝ, ℝ)) ∈ allPulseSet p :=
  Or.inr rfl

lemma decidedPulseSet_subset_allPulseSet (p : PulseShape) (r : ℝ) :
    decidedPulseSet p r ⊆ allPulseSet p :=
  fun _ ⟨s, hs, h⟩ ↦ Or.inl ⟨s, hs.1, h⟩

private lemma neg_mem_allPulseSet {p : PulseShape} {f : C(ℝ, ℝ)} (hf : f ∈ allPulseSet p) :
    -f ∈ allPulseSet p := by
  rcases hf with ⟨s, hs, rfl | rfl⟩ | rfl
  · exact neg_shift_mem_allPulseSet p hs
  · rw [neg_neg]; exact shift_mem_allPulseSet p hs
  · rw [neg_zero]; exact zero_mem_allPulseSet p

private lemma signedPulseAmp_ne_zero_of_mem_decidedPulseSet (p : PulseShape) {r : ℝ}
    {f : C(ℝ, ℝ)} (hf : f ∈ decidedPulseSet p r) :
    signedPulseAmp (r + p.supportBound) f ≠ 0 := by
  obtain ⟨t₀, ht₀⟩ := p.pos_witness
  rcases hf with ⟨s, hs, rfl | rfl⟩
  · linarith [signedPulseAmp_shift_ge p hs ht₀]
  · linarith [signedPulseAmp_neg_shift_le p hs ht₀]

/-- For any `u₀, u₁ ∈ (0, r]`, there is no path in `decidedPulseSet p r` joining `p.shift u₀`
to `-p.shift u₁`. -/
theorem not_joinedIn_decidedPulseSet_of_pos_neg (p : PulseShape) {r u₀ u₁ : ℝ}
    (hu₀ : u₀ ∈ Ioc 0 r) (hu₁ : u₁ ∈ Ioc 0 r) :
    ¬ JoinedIn (decidedPulseSet p r) (p.shift u₀) (-p.shift u₁) := by
  rintro ⟨γ, hγ⟩
  obtain ⟨t₀, ht₀⟩ := p.pos_witness
  have hR : 0 < r + p.supportBound := by linarith [hu₀.1, hu₀.2, p.supportBound_pos]
  have hg_cont : Continuous (fun τ : unitInterval ↦ signedPulseAmp (r + p.supportBound) (γ τ)) :=
    (continuous_signedPulseAmp hR).comp γ.continuous
  have hg0 : 0 < signedPulseAmp (r + p.supportBound) (γ 0) := by
    rw [γ.source]; linarith [signedPulseAmp_shift_ge p hu₀ ht₀]
  have hg1 : signedPulseAmp (r + p.supportBound) (γ 1) < 0 := by
    rw [γ.target]; linarith [signedPulseAmp_neg_shift_le p hu₁ ht₀]
  obtain ⟨τ, _, hτ⟩ := intermediate_value_Icc' zero_le_one hg_cont.continuousOn ⟨hg1.le, hg0.le⟩
  exact signedPulseAmp_ne_zero_of_mem_decidedPulseSet p (hγ τ) hτ

/-- Whenever `1 ≤ r`, there is no continuous path in `decidedPulseSet p r` from `p.shift 1` to
`-p.shift 1` (`arXiv:1704.01154v1`, lines 405–407). -/
theorem not_joinedIn_decidedPulseSet_one (p : PulseShape) {r : ℝ} (hr : 1 ≤ r) :
    ¬ JoinedIn (decidedPulseSet p r) (p.shift 1) (-p.shift 1) :=
  not_joinedIn_decidedPulseSet_of_pos_neg p ⟨zero_lt_one, hr⟩ ⟨zero_lt_one, hr⟩

/-- Special case `r = 100`: there is no continuous path in `decidedPulseSet p 100` from
`p.shift 1` to `-p.shift 1` (`arXiv:1704.01154v1`, lines 405–407). -/
theorem not_joinedIn_decidedPulseSet_hundred (p : PulseShape) :
    ¬ JoinedIn (decidedPulseSet p 100) (p.shift 1) (-p.shift 1) :=
  not_joinedIn_decidedPulseSet_one p (by norm_num)

/-- For every `r > 0`, `decidedPulseSet p r` is not path-connected (`arXiv:1704.01154v1`,
lines 404–407). -/
theorem not_isPathConnected_decidedPulseSet (p : PulseShape) {r : ℝ} (hr : 0 < r) :
    ¬ IsPathConnected (decidedPulseSet p r) := fun hconn ↦
  not_joinedIn_decidedPulseSet_of_pos_neg p ⟨hr, le_rfl⟩ ⟨hr, le_rfl⟩
    (hconn.joinedIn (p.shift r) (shift_mem_decidedPulseSet p ⟨hr, le_rfl⟩)
      (-p.shift r) (neg_shift_mem_decidedPulseSet p ⟨hr, le_rfl⟩))

private lemma tendsto_shift_recip_nhdsWithin {S : Set unitInterval} {s₀ : unitInterval}
    (p : PulseShape) (a b : ℝ) (hab : a * (s₀ : ℝ) + b = 0)
    (hpos : ∀ s ∈ S, 0 < a * (s : ℝ) + b) :
    Tendsto (fun s : unitInterval ↦ p.shift (1 / (a * (s : ℝ) + b))) (𝓝[S] s₀) (𝓝 0) := by
  let m : MetricSpace C(ℝ, ℝ) := frechetMetricSpace
  have hlim := (@Metric.tendsto_nhds C(ℝ, ℝ) ℝ m.toPseudoMetricSpace atTop p.shift 0).mp
    p.tendsto_shift_atTop
  rw [@Metric.tendsto_nhds C(ℝ, ℝ) unitInterval m.toPseudoMetricSpace]
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim ε hε)
  set δ : ℝ := 1 / max M 1
  have hmax_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hlin : Tendsto (fun s : unitInterval ↦ a * (s : ℝ) + b) (𝓝[S] s₀) (𝓝 0) := by
    rw [← hab]
    exact ((tendsto_const_nhds.mul continuous_subtype_val.continuousWithinAt).add
      tendsto_const_nhds)
  have hev_ball := (Metric.tendsto_nhds.mp hlin) δ (div_pos zero_lt_one hmax_pos)
  filter_upwards [hev_ball, self_mem_nhdsWithin] with s hs_ball hsS
  have hy_pos : 0 < a * (s : ℝ) + b := hpos s hsS
  rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos] at hs_ball
  have hbig : M ≤ 1 / (a * (s : ℝ) + b) := by
    have h1 : max M 1 ≤ 1 / (a * (s : ℝ) + b) := by
      rw [le_div_iff₀ hy_pos]
      have := (lt_div_iff₀ hmax_pos).mp hs_ball
      linarith
    exact le_trans (le_max_left M 1) h1
  exact hM (1 / (a * (s : ℝ) + b)) hbig

/-- The repaired continuous path in `allPulseSet p` from `p.shift 1` to `-p.shift 1`,
correcting the sign slip on the third branch of `arXiv:1704.01154v1`, lines 411–413. -/
noncomputable def repairedPulsePath (p : PulseShape) : Path (p.shift 1) (-p.shift 1) where
  toFun s :=
    if (s : ℝ) < 1 / 2 then p.shift (1 / (1 - 2 * (s : ℝ)))
    else if (s : ℝ) = 1 / 2 then 0
    else -p.shift (1 / (2 * (s : ℝ) - 1))
  continuous_toFun := by
    let f : unitInterval → C(ℝ, ℝ) := fun s ↦
      if (s : ℝ) < 1 / 2 then p.shift (1 / (1 - 2 * (s : ℝ)))
      else if (s : ℝ) = 1 / 2 then 0
      else -p.shift (1 / (2 * (s : ℝ) - 1))
    change Continuous f
    rw [continuous_iff_continuousAt]
    intro s₀
    by_cases hlt : (s₀ : ℝ) < 1 / 2
    · have hopen : {s : unitInterval | (s : ℝ) < 1 / 2} ∈ 𝓝 s₀ :=
        (isOpen_lt continuous_subtype_val continuous_const).mem_nhds hlt
      have hcongr : f =ᶠ[𝓝 s₀] fun s : unitInterval ↦ p.shift (1 / (1 - 2 * (s : ℝ))) := by
        filter_upwards [hopen] with s hs
        exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h hs))
      refine ContinuousAt.congr ?_ hcongr.symm
      have harg : ContinuousAt (fun s : unitInterval ↦ 1 / (1 - 2 * (s : ℝ))) s₀ :=
        continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul
          continuous_subtype_val.continuousAt)) (by linarith)
      exact p.continuous_shift.continuousAt.comp harg
    · push Not at hlt
      by_cases heq : (s₀ : ℝ) = 1 / 2
      · rw [ContinuousAt]
        have hs₀_zero : f s₀ = 0 := by
          dsimp only [f]
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr heq.ge h)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h heq))]
        rw [hs₀_zero]
        set S₁ : Set unitInterval := {s | (s : ℝ) < 1 / 2}
        set S₂ : Set unitInterval := {s | (s : ℝ) = 1 / 2}
        set S₃ : Set unitInterval := {s | 1 / 2 < (s : ℝ)}
        have huniv : S₁ ∪ S₂ ∪ S₃ = univ := by
          ext s; simp only [S₁, S₂, S₃, mem_union, mem_ofPred_eq, mem_univ, iff_true]
          rcases lt_trichotomy (s : ℝ) (1 / 2) with h1 | h2 | h3
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h2)
          · exact Or.inr h3
        have ht₁ : Tendsto f (𝓝[S₁] s₀) (𝓝 0) := by
          have hcongr : f =ᶠ[𝓝[S₁] s₀] fun s : unitInterval ↦ p.shift (1 / (-2 * (s : ℝ) + 1)) := by
            filter_upwards [self_mem_nhdsWithin] with s hs
            have hs' : (s : ℝ) < 1 / 2 := hs
            dsimp only [f]
            rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hs'))]
            congr 2; ring
          exact Tendsto.congr' hcongr.symm
            (tendsto_shift_recip_nhdsWithin p (-2) 1 (by linarith) (fun s hs ↦ by
              have : (s : ℝ) < 1 / 2 := hs; linarith))
        have ht₂ : Tendsto f (𝓝[S₂] s₀) (𝓝 0) := by
          have hcongr : f =ᶠ[𝓝[S₂] s₀] fun _ ↦ (0 : C(ℝ, ℝ)) := by
            filter_upwards [self_mem_nhdsWithin] with s hs
            have hs' : (s : ℝ) = 1 / 2 := hs
            dsimp only [f]
            rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr hs'.ge h)),
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h hs'))]
          exact tendsto_const_nhds.congr' hcongr.symm
        have ht₃ : Tendsto f (𝓝[S₃] s₀) (𝓝 0) := by
          have hcongr : f =ᶠ[𝓝[S₃] s₀]
              fun s : unitInterval ↦ -p.shift (1 / (2 * (s : ℝ) + (-1))) := by
            filter_upwards [self_mem_nhdsWithin] with s hs
            have hs' : 1 / 2 < (s : ℝ) := hs
            dsimp only [f]
            rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr hs'.le h)),
              ite_eq_right_iff.mpr (fun h ↦ False.elim (hs'.ne' h))]
            congr 2
          have hneg0 : -(0 : C(ℝ, ℝ)) = 0 := neg_zero
          refine Tendsto.congr' hcongr.symm (hneg0 ▸
            (tendsto_shift_recip_nhdsWithin p 2 (-1) (by linarith) (fun s hs ↦ by
              have : 1 / 2 < (s : ℝ) := hs; linarith)).neg)
        have hall := (ht₁.sup ht₂).sup ht₃
        rwa [← nhdsWithin_union, ← nhdsWithin_union, huniv, nhdsWithin_univ] at hall
      · have hgt : 1 / 2 < (s₀ : ℝ) := lt_of_le_of_ne hlt (Ne.symm heq)
        have hopen : {s : unitInterval | 1 / 2 < (s : ℝ)} ∈ 𝓝 s₀ :=
          (isOpen_lt continuous_const continuous_subtype_val).mem_nhds hgt
        have hcongr : f =ᶠ[𝓝 s₀] fun s : unitInterval ↦ -p.shift (1 / (2 * (s : ℝ) - 1)) := by
          filter_upwards [hopen] with s hs
          dsimp only [f]
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr hs.le h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hs.ne' h))]
        refine ContinuousAt.congr ?_ hcongr.symm
        have harg : ContinuousAt (fun s : unitInterval ↦ 1 / (2 * (s : ℝ) - 1)) s₀ :=
          continuousAt_const.div ((continuousAt_const.mul continuous_subtype_val.continuousAt).sub
            continuousAt_const) (by linarith)
        exact (p.continuous_shift.continuousAt.comp harg).neg
  source' := by
    have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by linarith))), h0]; norm_num
  target' := by
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith)), h1]; norm_num

lemma repairedPulsePath_apply_of_lt (p : PulseShape) {s : unitInterval} (hs : (s : ℝ) < 1 / 2) :
    repairedPulsePath p s = p.shift (1 / (1 - 2 * (s : ℝ))) := by
  dsimp only [repairedPulsePath, Path.coe_mk_mk]
  exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h hs))

lemma repairedPulsePath_apply_half (p : PulseShape) {s : unitInterval} (hs : (s : ℝ) = 1 / 2) :
    repairedPulsePath p s = 0 := by
  dsimp only [repairedPulsePath, Path.coe_mk_mk]
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr hs.ge h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hs))]

lemma repairedPulsePath_apply_of_gt (p : PulseShape) {s : unitInterval} (hs : 1 / 2 < (s : ℝ)) :
    repairedPulsePath p s = -p.shift (1 / (2 * (s : ℝ) - 1)) := by
  dsimp only [repairedPulsePath, Path.coe_mk_mk]
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr hs.le h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hs.ne' h))]

lemma repairedPulsePath_mem_allPulseSet (p : PulseShape) (s : unitInterval) :
    repairedPulsePath p s ∈ allPulseSet p := by
  by_cases hlt : (s : ℝ) < 1 / 2
  · rw [repairedPulsePath_apply_of_lt p hlt]
    exact shift_mem_allPulseSet p (div_pos zero_lt_one (by linarith))
  · by_cases heq : (s : ℝ) = 1 / 2
    · rw [repairedPulsePath_apply_half p heq]
      exact zero_mem_allPulseSet p
    · have hgt : 1 / 2 < (s : ℝ) := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      rw [repairedPulsePath_apply_of_gt p hgt]
      exact neg_shift_mem_allPulseSet p (div_pos zero_lt_one (by linarith))

/-- Witness of the sign slip in `arXiv:1704.01154v1`, line 413: evaluating the unnegated third
branch `p_{1/(2s-1)}` at `s = 1` yields `p.shift 1`, which is distinct from `-p.shift 1`. -/
lemma literalThirdBranch_ne_neg_shift_one (p : PulseShape) :
    p.shift (1 / (2 * (1 : ℝ) - 1)) ≠ -p.shift 1 := by
  norm_num
  intro h
  obtain ⟨t₀, ht₀⟩ := p.pos_witness
  have hval := congrArg (fun f : C(ℝ, ℝ) ↦ f (1 + t₀)) h
  simp only [PulseShape.shift_apply, add_sub_cancel_left, ContinuousMap.neg_apply] at hval
  linarith

private lemma joinedIn_allPulseSet_shift_zero (p : PulseShape) {s : ℝ} (hs : 0 < s) :
    JoinedIn (allPulseSet p) (p.shift s) 0 := by
  have h1 : JoinedIn (allPulseSet p) (p.shift s) (p.shift 1) := by
    refine ⟨{
      toFun := fun τ ↦ p.shift ((1 - (τ : ℝ)) * s + (τ : ℝ))
      continuous_toFun := p.continuous_shift.comp
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          continuous_subtype_val)
      source' := by simp
      target' := by simp
    }, fun τ ↦ ?_⟩
    refine shift_mem_allPulseSet p ?_
    by_cases hτ : (τ : ℝ) = 0
    · simp [hτ, hs]
    · have hpos : 0 < (τ : ℝ) := lt_of_le_of_ne τ.2.1 (Ne.symm hτ)
      nlinarith [τ.2.2]
  have h2 : JoinedIn (allPulseSet p) (p.shift 1) 0 := by
    refine ⟨{
      toFun := fun τ ↦ repairedPulsePath p ⟨(τ : ℝ) / 2, by linarith [τ.2.1], by linarith [τ.2.2]⟩
      continuous_toFun := (repairedPulsePath p).continuous.comp
        ((continuous_subtype_val.div_const 2).subtype_mk _)
      source' := by
        have h0 :
            (⟨((0 : unitInterval) : ℝ) / 2, by norm_num, by norm_num⟩ : unitInterval) = 0 := by
          ext; norm_num
        rw [h0, (repairedPulsePath p).source]
      target' := repairedPulsePath_apply_half p (by norm_num)
    }, fun τ ↦ repairedPulsePath_mem_allPulseSet p _⟩
  exact h1.trans h2

/-- The unbounded decision pulse set `allPulseSet p` (`𝒰_∞`) is path-connected
(`arXiv:1704.01154v1`, lines 407–414). -/
theorem isPathConnected_allPulseSet (p : PulseShape) :
    IsPathConnected (allPulseSet p) := by
  refine ⟨0, zero_mem_allPulseSet p, fun f hf ↦ ?_⟩
  rcases hf with ⟨s, hs, rfl | rfl⟩ | rfl
  · exact (joinedIn_allPulseSet_shift_zero p hs).symm
  · obtain ⟨γ, hγ⟩ := joinedIn_allPulseSet_shift_zero p hs
    refine ⟨{
      toFun := fun τ ↦ -(γ.symm τ)
      continuous_toFun := continuous_neg.comp γ.symm.continuous
      source' := by simp
      target' := by simp
    }, fun τ ↦ neg_mem_allPulseSet (hγ (unitInterval.symm τ))⟩
  · exact JoinedIn.refl (zero_mem_allPulseSet p)

end PulseSpaces

section ApproxPulseSpaces

/-- The approximate decided pulse set consisting of continuous maps within Fréchet distance `ε`
of `± p_s` for some `0 < s ≤ r` (`arXiv:1704.01154v1`, lines 416–420). -/
def approxDecidedPulseSet (p : PulseShape) (r ε : ℝ) : Set C(ℝ, ℝ) :=
  {f | ∃ s ∈ Ioc 0 r, frechetDist f (p.shift s) < ε ∨ frechetDist f (-p.shift s) < ε}

@[simp]
lemma mem_approxDecidedPulseSet_iff (p : PulseShape) (r ε : ℝ) (f : C(ℝ, ℝ)) :
    f ∈ approxDecidedPulseSet p r ε ↔
      ∃ s ∈ Ioc 0 r, frechetDist f (p.shift s) < ε ∨ frechetDist f (-p.shift s) < ε :=
  Iff.rfl

/-- The approximate unbounded pulse set consisting of continuous maps within Fréchet distance `ε`
of `± p_s` for some `s > 0` or of `0` (`arXiv:1704.01154v1`, lines 416–420). -/
def approxAllPulseSet (p : PulseShape) (ε : ℝ) : Set C(ℝ, ℝ) :=
  {f | (∃ s : ℝ, 0 < s ∧ (frechetDist f (p.shift s) < ε ∨ frechetDist f (-p.shift s) < ε)) ∨
    frechetDist f 0 < ε}

@[simp]
lemma mem_approxAllPulseSet_iff (p : PulseShape) (ε : ℝ) (f : C(ℝ, ℝ)) :
    f ∈ approxAllPulseSet p ε ↔
      (∃ s : ℝ, 0 < s ∧ (frechetDist f (p.shift s) < ε ∨ frechetDist f (-p.shift s) < ε)) ∨
        frechetDist f 0 < ε :=
  Iff.rfl

/-- For every `r : ℝ`, there exists `ε₀ > 0` such that `p.shift s` and `-p.shift s'` are at
Fréchet distance at least `2 * ε₀` uniformly over `s, s' ∈ (0, r]`. -/
theorem exists_pulse_separation_eps (p : PulseShape) (r : ℝ) :
    ∃ ε₀ > 0, ∀ s ∈ Ioc 0 r, ∀ s' ∈ Ioc 0 r, 2 * ε₀ ≤ frechetDist (p.shift s) (-p.shift s') := by
  obtain ⟨t₀, ht₀⟩ := p.pos_witness
  have ht₀_mem := p.mem_Icc_of_pos ht₀
  obtain ⟨N, hN⟩ := exists_nat_ge (r + p.supportBound)
  set c : ℝ := (1 / 2 : ℝ) ^ (N + 1) * (p.toFun t₀ / (1 + p.toFun t₀))
  have hc_pos : 0 < c := by positivity
  refine ⟨c / 2, half_pos hc_pos, fun s hs s' _ ↦ ?_⟩
  have ht_mem : s + t₀ ∈ Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1) :=
    ⟨by linarith [hs.1, ht₀_mem.1], by linarith [hs.2, ht₀_mem.2, hN]⟩
  have hdist_pt : p.toFun t₀ ≤ dist ((p.shift s) (s + t₀)) ((-p.shift s') (s + t₀)) := by
    rw [Real.dist_eq, ContinuousMap.neg_apply, sub_neg_eq_add, PulseShape.shift_apply,
      add_sub_cancel_left, abs_of_nonneg (by linarith [p.shift_nonneg s' (s + t₀)])]
    linarith [p.shift_nonneg s' (s + t₀)]
  have hd_sup : p.toFun t₀ ≤ intervalSupDist (N + 1) (p.shift s) (-p.shift s') :=
    le_trans hdist_pt (dist_le_intervalSupDist ht_mem (p.shift s) (-p.shift s'))
  set dN : ℝ := intervalSupDist (N + 1) (p.shift s) (-p.shift s')
  have hfrac : p.toFun t₀ / (1 + p.toFun t₀) ≤ dN / (1 + dN) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hterm : c ≤ (1 / 2 : ℝ) ^ (N + 1) * (dN / (1 + dN)) :=
    mul_le_mul_of_nonneg_left hfrac (by positivity)
  linarith [boundedTerm_le_frechetDist N (p.shift s) (-p.shift s')]

/-- For any `r > 0` and `ε > 0` such that no function lies within `ε` in Fréchet distance of
both `p.shift s` and `-p.shift s'` for `s, s' ∈ (0, r]`, `approxDecidedPulseSet p r ε` is not
path-connected (`arXiv:1704.01154v1`, lines 416–420). -/
theorem not_isPathConnected_approxDecidedPulseSet (p : PulseShape) {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε)
    (hsep : ∀ f : C(ℝ, ℝ), ∀ s ∈ Ioc 0 r, ∀ s' ∈ Ioc 0 r,
      ¬ (frechetDist f (p.shift s) < ε ∧ frechetDist f (-p.shift s') < ε)) :
    ¬ IsPathConnected (approxDecidedPulseSet p r ε) := by
  intro hconn
  let m : MetricSpace C(ℝ, ℝ) := frechetMetricSpace
  set U₁ : Set C(ℝ, ℝ) := ⋃ s ∈ Ioc 0 r, {f | frechetDist f (p.shift s) < ε}
  set U₂ : Set C(ℝ, ℝ) := ⋃ s ∈ Ioc 0 r, {f | frechetDist f (-p.shift s) < ε}
  have hU_open : ∀ g : C(ℝ, ℝ), IsOpen {f | frechetDist f g < ε} := fun g ↦
    @Metric.isOpen_ball C(ℝ, ℝ) m.toPseudoMetricSpace g ε
  have hU₁_open : IsOpen U₁ := isOpen_biUnion fun s _ ↦ hU_open (p.shift s)
  have hU₂_open : IsOpen U₂ := isOpen_biUnion fun s _ ↦ hU_open (-p.shift s)
  have hsub : approxDecidedPulseSet p r ε ⊆ U₁ ∪ U₂ := by
    rintro f ⟨s, hs, h1 | h2⟩
    · exact Or.inl (mem_biUnion hs h1)
    · exact Or.inr (mem_biUnion hs h2)
  have hne₁ : (approxDecidedPulseSet p r ε ∩ U₁).Nonempty :=
    ⟨p.shift r, ⟨r, ⟨hr, le_rfl⟩, Or.inl (by simp [hε])⟩, mem_biUnion ⟨hr, le_rfl⟩ (by simp [hε])⟩
  have hne₂ : (approxDecidedPulseSet p r ε ∩ U₂).Nonempty :=
    ⟨-p.shift r, ⟨r, ⟨hr, le_rfl⟩, Or.inr (by simp [hε])⟩, mem_biUnion ⟨hr, le_rfl⟩ (by simp [hε])⟩
  have hdisj : Disjoint (approxDecidedPulseSet p r ε) (U₁ ∩ U₂) := by
    rw [Set.disjoint_left]
    rintro f _ ⟨hf₁, hf₂⟩
    simp only [U₁, U₂, mem_iUnion, exists_prop, mem_ofPred_eq] at hf₁ hf₂
    obtain ⟨s, hs, hfs⟩ := hf₁
    obtain ⟨s', hs', hfs'⟩ := hf₂
    exact hsep f s hs s' hs' ⟨hfs, hfs'⟩
  exact Set.not_disjoint_iff.mpr
    (hconn.isConnected.isPreconnected U₁ U₂ hU₁_open hU₂_open hsub hne₁ hne₂) hdisj

/-- In particular, for any `0 < ε ≤ ε₀` given by `exists_pulse_separation_eps`,
`approxDecidedPulseSet p r ε` is not path-connected. -/
theorem not_isPathConnected_approxDecidedPulseSet_of_dist (p : PulseShape) {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε)
    (hsep : ∀ s ∈ Ioc 0 r, ∀ s' ∈ Ioc 0 r, 2 * ε ≤ frechetDist (p.shift s) (-p.shift s')) :
    ¬ IsPathConnected (approxDecidedPulseSet p r ε) := by
  refine not_isPathConnected_approxDecidedPulseSet p hr hε (fun f s hs s' hs' ⟨h1, h2⟩ ↦ ?_)
  have htri := frechetDist_triangle (p.shift s) f (-p.shift s')
  rw [frechetDist_comm (p.shift s) f] at htri
  linarith [hsep s hs s' hs']

private def lineSeg (f c : C(ℝ, ℝ)) (t : unitInterval) : C(ℝ, ℝ) where
  toFun x := (1 - (t : ℝ)) * f x + (t : ℝ) * c x
  continuous_toFun := by fun_prop

private lemma lineSeg_apply (f c : C(ℝ, ℝ)) (t : unitInterval) (x : ℝ) :
    lineSeg f c t x = (1 - (t : ℝ)) * f x + (t : ℝ) * c x :=
  rfl

private lemma continuous_lineSeg (f c : C(ℝ, ℝ)) :
    Continuous (lineSeg f c) := by
  rw [continuous_compactOpen_iff_intervalSupDist]
  intro t₀ r hr
  have hsub : Tendsto (fun t : unitInterval ↦ (t : ℝ) - (t₀ : ℝ))
      (𝓝 t₀) (𝓝 ((t₀ : ℝ) - (t₀ : ℝ))) :=
    (continuous_subtype_val.tendsto t₀).sub tendsto_const_nhds
  rw [sub_self] at hsub
  have hlim : Tendsto (fun t : unitInterval ↦ |(t : ℝ) - (t₀ : ℝ)| * intervalSupDist r f c)
      (𝓝 t₀) (𝓝 0) := by
    simpa using (Filter.Tendsto.abs hsub).mul_const (intervalSupDist r f c)
  refine squeeze_zero (fun t ↦ intervalSupDist_nonneg r (lineSeg f c t) (lineSeg f c t₀))
    (fun t ↦ ?_) hlim
  rw [intervalSupDist_le_iff hr.le]
  intro x hx
  rw [Real.dist_eq, lineSeg_apply, lineSeg_apply,
    show ((1 - (t : ℝ)) * f x + (t : ℝ) * c x) - ((1 - (t₀ : ℝ)) * f x + (t₀ : ℝ) * c x) =
      ((t₀ : ℝ) - (t : ℝ)) * (f x - c x) by ring, abs_mul, abs_sub_comm (t₀ : ℝ) (t : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.dist_eq] using dist_le_intervalSupDist hx f c) (abs_nonneg _)

private lemma summable_frechet_terms (f g : C(ℝ, ℝ)) :
    Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) *
      (intervalSupDist (n + 1) f g / (1 + intervalSupDist (n + 1) f g))) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective (add_left_injective 1))
  · have hd := intervalSupDist_nonneg (n + 1) f g
    exact mul_nonneg (by positivity) (div_nonneg hd (by linarith))
  · have hd := intervalSupDist_nonneg (n + 1) f g
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))

private lemma frechetDist_eq_tsum (f g : C(ℝ, ℝ)) :
    frechetDist f g = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) *
      (intervalSupDist (n + 1) f g / (1 + intervalSupDist (n + 1) f g)) :=
  rfl

private lemma frechetDist_lineSeg_le (f c : C(ℝ, ℝ)) (t : unitInterval) :
    frechetDist (lineSeg f c t) c ≤ frechetDist f c := by
  rw [frechetDist_eq_tsum, frechetDist_eq_tsum]
  refine (summable_frechet_terms (lineSeg f c t) c).tsum_le_tsum (fun n ↦ ?_)
    (summable_frechet_terms f c)
  have hd_le : intervalSupDist (n + 1) (lineSeg f c t) c ≤ intervalSupDist (n + 1) f c := by
    rw [intervalSupDist_le_iff (by positivity)]
    intro x hx
    rw [Real.dist_eq, lineSeg_apply,
      show ((1 - (t : ℝ)) * f x + (t : ℝ) * c x) - c x = (1 - (t : ℝ)) * (f x - c x) by ring,
      abs_mul, abs_of_nonneg (by linarith [t.2.2])]
    have h1 : 1 - (t : ℝ) ≤ (1 : ℝ) := by linarith [t.2.1]
    have hdx : |f x - c x| ≤ intervalSupDist (n + 1) f c := by
      simpa [Real.dist_eq] using dist_le_intervalSupDist hx f c
    exact le_trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (by linarith)
  have hd1 := intervalSupDist_nonneg (n + 1) (lineSeg f c t) c
  have hd2 := intervalSupDist_nonneg (n + 1) f c
  have hfrac : intervalSupDist (n + 1) (lineSeg f c t) c /
      (1 + intervalSupDist (n + 1) (lineSeg f c t) c) ≤
      intervalSupDist (n + 1) f c / (1 + intervalSupDist (n + 1) f c) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  exact mul_le_mul_of_nonneg_left hfrac (by positivity)

private lemma joinedIn_frechetBall (f c : C(ℝ, ℝ)) {ε : ℝ} (hf : frechetDist f c < ε) :
    JoinedIn {g | frechetDist g c < ε} f c :=
  ⟨{ toFun := lineSeg f c, continuous_toFun := continuous_lineSeg f c,
     source' := by ext x; simp [lineSeg_apply], target' := by ext x; simp [lineSeg_apply] },
   fun t ↦ lt_of_le_of_lt (frechetDist_lineSeg_le f c t) hf⟩

private lemma allPulseSet_subset_approxAllPulseSet (p : PulseShape) {ε : ℝ} (hε : 0 < ε) :
    allPulseSet p ⊆ approxAllPulseSet p ε := by
  rintro f (⟨s, hs, rfl | rfl⟩ | rfl)
  · exact Or.inl ⟨s, hs, Or.inl (by simp [hε])⟩
  · exact Or.inl ⟨s, hs, Or.inr (by simp [hε])⟩
  · exact Or.inr (by simp [hε])

/-- For every `ε > 0`, the approximate unbounded pulse set `approxAllPulseSet p ε` is
path-connected (`arXiv:1704.01154v1`, lines 416–420). -/
theorem isPathConnected_approxAllPulseSet (p : PulseShape) {ε : ℝ} (hε : 0 < ε) :
    IsPathConnected (approxAllPulseSet p ε) := by
  refine ⟨0, Or.inr (by simp [hε]), fun f hf ↦ ?_⟩
  rcases hf with ⟨s, hs, h1 | h2⟩ | h0
  · exact ((joinedIn_allPulseSet_shift_zero p hs).mono
      (allPulseSet_subset_approxAllPulseSet p hε)).symm.trans
      ((joinedIn_frechetBall f (p.shift s) h1).mono (fun g hg ↦ Or.inl ⟨s, hs, Or.inl hg⟩)).symm
  · exact (((isPathConnected_allPulseSet p).joinedIn (-p.shift s)
      (neg_shift_mem_allPulseSet p hs) 0 (zero_mem_allPulseSet p)).mono
      (allPulseSet_subset_approxAllPulseSet p hε)).symm.trans
      ((joinedIn_frechetBall f (-p.shift s) h2).mono (fun g hg ↦ Or.inl ⟨s, hs, Or.inr hg⟩)).symm
  · exact ((joinedIn_frechetBall f 0 h0).mono (fun g hg ↦ Or.inr hg)).symm

end ApproxPulseSpaces

end Papers.arxiv_1704_01154
