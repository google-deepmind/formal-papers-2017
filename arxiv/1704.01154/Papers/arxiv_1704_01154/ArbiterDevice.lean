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

public import Papers.arxiv_1704_01154.PulseSpace
public import Papers.arxiv_1704_01154.GlitchPrinciple

/-!
# Two-Wire Arbitration Device and Arbitrary-Delay Glitch Theorem

This module formalizes the two-wire electronic arbitration device example from Lamport and Palais
(`arXiv:1704.01154v1`, lines 291–312 and 432–442):

- Input pulse pairs `p.inputPair r s = ContinuousMap.prodMk (p.shift r) (p.shift s) : C(ℝ, ℝ × ℝ)`
  and continuity of `(r, s) ↦ p.inputPair r s` into `C(ℝ, ℝ × ℝ)` equipped with the compact-open
  topology.
- Path-connectedness of the two-wire arbiter input space
  `arbiterInputSet p = {p.inputPair r s | 0 < r, s < 1}` via linear interpolation of pulse
  arrival times.
- Non-path-connectedness of `(Δ '' arbiterInputSet p) ∩ decidedPulseSet p r` for `r ≥ r_nom`
  whenever the arbiter separates some input pairs `(r_a, s_a), (r_b, s_b) ∈ (0, 1)²` into
  opposite-sign output pulses decided within `r_nom`.
- The arbitrary-delay glitch theorem `arbiter_glitch_arbitrarily_long`: for every continuous arbiter
  satisfying the separation specification (`0 < δ < 1`) and every finite deadline `r > 0`, there
  exist arrival times `r_a, r_b ∈ (0, 1)` for which
  `Δ (p.inputPair r_a r_b) ∉ decidedPulseSet p r`.
- The perpetual hang-up theorem `arbiter_zero_output_exists`: if all outputs on `arbiterInputSet p`
  lie in `allPulseSet p`, then some input pair `(r_a, r_b)` produces the identically zero output
  `Δ (p.inputPair r_a r_b) = 0`.
- A concrete continuous witness `concreteArbiter` built from `standardPulse` and
  `repairedPulsePath standardPulse` jointly satisfying all hypotheses with `δ = 1 / 4`,
  `r_nom = 1`, and `concreteArbiter (standardPulse.inputPair (3 / 8) (3 / 8)) = 0`.

## Main declarations

- `Papers.arxiv_1704_01154.PulseShape.inputPair`: input trajectory `(p_r, p_s) : C(ℝ, ℝ × ℝ)`.
- `Papers.arxiv_1704_01154.PulseShape.continuous_inputPair`: continuity of
  `(r, s) ↦ p.inputPair r s`.
- `Papers.arxiv_1704_01154.arbiterInputSet`: input space `ℐ` for `0 < r, s < 1`.
- `Papers.arxiv_1704_01154.isPathConnected_arbiterInputSet`: path-connectedness of `ℐ`.
- `Papers.arxiv_1704_01154.arbiter_not_isPathConnected_decided`: non-path-connectedness of
  `(Δ '' ℐ) ∩ 𝒰_r` for `r ≥ r_nom`.
- `Papers.arxiv_1704_01154.arbiter_glitch_arbitrarily_long`: existence of inputs undecided by any
  finite time `r > 0`.
- `Papers.arxiv_1704_01154.arbiter_zero_output_exists`: existence of an input producing `0`.
- `Papers.arxiv_1704_01154.concreteArbiter`,
  `Papers.arxiv_1704_01154.exists_concrete_arbiter_witness`: concrete joint-satisfiability
  witness on `standardPulse`.

## Source correspondence

- `main.tex` (`arXiv:1704.01154v1`), lines 291–312 and 432–442.

## Formalization Notes

- Typographical notes (lines 436–440): line 438 writes `\pi(0)=(p_{r_1},p_{s_1})` as a typo for
  `\pi(1)=(p_{r_1},p_{s_1})` (formalized with `γ 0 = p.inputPair r₀ s₀` and
  `γ 1 = p.inputPair r₁ s₁`). No substantive mathematical discrepancy.
-/

public section

namespace Papers.arxiv_1704_01154

open Filter Set Topology

section ArbiterInputs

/-- Pair of shifted input pulses `(p_r, p_s) : C(ℝ, ℝ × ℝ)` arriving on wire `a` at time `r`
and on wire `b` at time `s` (`arXiv:1704.01154v1`, lines 304–306). -/
def PulseShape.inputPair (p : PulseShape) (r s : ℝ) : C(ℝ, ℝ × ℝ) :=
  ContinuousMap.prodMk (p.shift r) (p.shift s)

/-- Pointwise evaluation of `PulseShape.inputPair`. -/
@[simp]
theorem PulseShape.inputPair_apply (p : PulseShape) (r s t : ℝ) :
    p.inputPair r s t = (p.shift r t, p.shift s t) := by
  dsimp only [PulseShape.inputPair]
  simp

/-- The input pair map `(r, s) ↦ p.inputPair r s` is continuous into `C(ℝ, ℝ × ℝ)` equipped with
the compact-open topology (`arXiv:1704.01154v1`, lines 380–383 and 437–440). -/
theorem PulseShape.continuous_inputPair (p : PulseShape) :
    Continuous (fun q : ℝ × ℝ ↦ p.inputPair q.1 q.2) := by
  rw [continuous_compactOpen_iff_intervalSupDist]
  intro q₀ r hr
  have h1 : Tendsto (fun q : ℝ × ℝ ↦ intervalSupDist r (p.shift q.1) (p.shift q₀.1))
      (𝓝 q₀) (𝓝 0) :=
    ((continuous_compactOpen_iff_intervalSupDist.mp p.continuous_shift) q₀.1 r hr).comp
      continuous_fst.continuousAt
  have h2 : Tendsto (fun q : ℝ × ℝ ↦ intervalSupDist r (p.shift q.2) (p.shift q₀.2))
      (𝓝 q₀) (𝓝 0) :=
    ((continuous_compactOpen_iff_intervalSupDist.mp p.continuous_shift) q₀.2 r hr).comp
      continuous_snd.continuousAt
  have hsum : Tendsto (fun q : ℝ × ℝ ↦
      intervalSupDist r (p.shift q.1) (p.shift q₀.1) +
        intervalSupDist r (p.shift q.2) (p.shift q₀.2)) (𝓝 q₀) (𝓝 (0 + 0)) :=
    h1.add h2
  rw [add_zero] at hsum
  refine squeeze_zero
    (fun q ↦ intervalSupDist_nonneg r (p.inputPair q.1 q.2) (p.inputPair q₀.1 q₀.2))
    (fun q ↦ ?_) hsum
  rw [intervalSupDist_le_iff hr.le]
  intro t ht
  have hd1 : dist (p.shift q.1 t) (p.shift q₀.1 t) ≤
      intervalSupDist r (p.shift q.1) (p.shift q₀.1) :=
    dist_le_intervalSupDist ht (p.shift q.1) (p.shift q₀.1)
  have hd2 : dist (p.shift q.2 t) (p.shift q₀.2 t) ≤
      intervalSupDist r (p.shift q.2) (p.shift q₀.2) :=
    dist_le_intervalSupDist ht (p.shift q.2) (p.shift q₀.2)
  have hpair : dist (p.inputPair q.1 q.2 t) (p.inputPair q₀.1 q₀.2 t) =
      max (dist (p.shift q.1 t) (p.shift q₀.1 t)) (dist (p.shift q.2 t) (p.shift q₀.2 t)) := by
    rw [PulseShape.inputPair_apply, PulseShape.inputPair_apply]; rfl
  rw [hpair]
  exact max_le
    (le_add_of_le_of_nonneg hd1 (intervalSupDist_nonneg r (p.shift q.2) (p.shift q₀.2)))
    (le_add_of_nonneg_of_le (intervalSupDist_nonneg r (p.shift q.1) (p.shift q₀.1)) hd2)

/-- The input trajectory space `ℐ = {(p_r, p_s) | 0 < r, s < 1}` of the two-wire arbitration
device (`arXiv:1704.01154v1`, lines 304–306). -/
def arbiterInputSet (p : PulseShape) : Set C(ℝ, ℝ × ℝ) :=
  {i | ∃ r ∈ Ioo (0 : ℝ) 1, ∃ s ∈ Ioo (0 : ℝ) 1, i = p.inputPair r s}

/-- Membership characterization for `arbiterInputSet`. -/
@[simp]
theorem mem_arbiterInputSet_iff (p : PulseShape) (i : C(ℝ, ℝ × ℝ)) :
    i ∈ arbiterInputSet p ↔ ∃ r ∈ Ioo (0 : ℝ) 1, ∃ s ∈ Ioo (0 : ℝ) 1, i = p.inputPair r s :=
  Iff.rfl

/-- Any input pair `p.inputPair r s` with `r, s ∈ (0, 1)` lies in `arbiterInputSet p`. -/
theorem inputPair_mem_arbiterInputSet (p : PulseShape) {r s : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    p.inputPair r s ∈ arbiterInputSet p :=
  ⟨r, hr, s, hs, rfl⟩

private lemma convex_combo_mem_Ioo {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (t : unitInterval) : (1 - (t : ℝ)) * a + (t : ℝ) * b ∈ Ioo (0 : ℝ) 1 := by
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  refine ⟨?_, ?_⟩
  · by_cases h : (t : ℝ) = 0
    · simp [h, ha.1]
    · have hpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h)
      nlinarith [ha.1, hb.1]
  · by_cases h : (t : ℝ) = 1
    · simp [h, hb.2]
    · have hlt : (t : ℝ) < 1 := lt_of_le_of_ne ht1 h
      nlinarith [ha.2, hb.2]

private noncomputable def linearInputPath (p : PulseShape) (r₀ s₀ r₁ s₁ : ℝ) :
    Path (p.inputPair r₀ s₀) (p.inputPair r₁ s₁) where
  toFun t :=
    p.inputPair ((1 - (t : ℝ)) * r₀ + (t : ℝ) * r₁) ((1 - (t : ℝ)) * s₀ + (t : ℝ) * s₁)
  continuous_toFun := p.continuous_inputPair.comp
    ((((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)).prodMk
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)))
  source' := by simp
  target' := by simp

private lemma linearInputPath_mem_arbiterInputSet (p : PulseShape) {r₀ s₀ r₁ s₁ : ℝ}
    (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hr₁ : r₁ ∈ Ioo (0 : ℝ) 1) (hs₁ : s₁ ∈ Ioo (0 : ℝ) 1) (t : unitInterval) :
    linearInputPath p r₀ s₀ r₁ s₁ t ∈ arbiterInputSet p :=
  inputPair_mem_arbiterInputSet p (convex_combo_mem_Ioo hr₀ hr₁ t) (convex_combo_mem_Ioo hs₀ hs₁ t)

/-- The input space `arbiterInputSet p` (`ℐ`) is path-connected via linear interpolation of
pulse arrival times (`arXiv:1704.01154v1`, lines 436–440). -/
theorem isPathConnected_arbiterInputSet (p : PulseShape) :
    IsPathConnected (arbiterInputSet p) := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨p.inputPair (1 / 2) (1 / 2), inputPair_mem_arbiterInputSet p hhalf hhalf, fun i hi ↦ ?_⟩
  rcases hi with ⟨r₁, hr₁, s₁, hs₁, rfl⟩
  exact ⟨linearInputPath p (1 / 2) (1 / 2) r₁ s₁,
    linearInputPath_mem_arbiterInputSet p hhalf hhalf hr₁ hs₁⟩

end ArbiterInputs

section ArbiterGlitchTheorems

/-- Whenever an arbiter `Δ` maps some input pair `(r_a, s_a) ∈ (0, 1)²` to a positive pulse in
`Ioc 0 r_nom` and some input pair `(r_b, s_b) ∈ (0, 1)²` to a negative pulse in `Ioc 0 r_nom`,
the decided image `(Δ '' arbiterInputSet p) ∩ decidedPulseSet p r` is not path-connected for any
`r ≥ r_nom` (`arXiv:1704.01154v1`, lines 428–429 and 440–441). -/
theorem arbiter_not_isPathConnected_decided (p : PulseShape)
    (Δ : C(ℝ, ℝ × ℝ) → C(ℝ, ℝ)) {r_nom r_a s_a r_b s_b : ℝ}
    (hr_a : r_a ∈ Ioo (0 : ℝ) 1) (hs_a : s_a ∈ Ioo (0 : ℝ) 1)
    (hr_b : r_b ∈ Ioo (0 : ℝ) 1) (hs_b : s_b ∈ Ioo (0 : ℝ) 1)
    (h_pos_out : Δ (p.inputPair r_a s_a) ∈ {f | ∃ u ∈ Ioc 0 r_nom, f = p.shift u})
    (h_neg_out : Δ (p.inputPair r_b s_b) ∈ {f | ∃ u ∈ Ioc 0 r_nom, f = -p.shift u}) :
    ∀ r : ℝ, r_nom ≤ r → ¬ IsPathConnected ((Δ '' arbiterInputSet p) ∩ decidedPulseSet p r) := by
  intro r hr hconn
  obtain ⟨u₀, hu₀_nom, hu₀_eq⟩ := h_pos_out
  obtain ⟨u₁, hu₁_nom, hu₁_eq⟩ := h_neg_out
  have hu₀_r : u₀ ∈ Ioc 0 r := ⟨hu₀_nom.1, le_trans hu₀_nom.2 hr⟩
  have hu₁_r : u₁ ∈ Ioc 0 r := ⟨hu₁_nom.1, le_trans hu₁_nom.2 hr⟩
  have hf₀ : p.shift u₀ ∈ (Δ '' arbiterInputSet p) ∩ decidedPulseSet p r :=
    ⟨⟨p.inputPair r_a s_a, inputPair_mem_arbiterInputSet p hr_a hs_a, hu₀_eq⟩,
      shift_mem_decidedPulseSet p hu₀_r⟩
  have hf₁ : -p.shift u₁ ∈ (Δ '' arbiterInputSet p) ∩ decidedPulseSet p r :=
    ⟨⟨p.inputPair r_b s_b, inputPair_mem_arbiterInputSet p hr_b hs_b, hu₁_eq⟩,
      neg_shift_mem_decidedPulseSet p hu₁_r⟩
  obtain ⟨γ, hγ⟩ := hconn.joinedIn (p.shift u₀) hf₀ (-p.shift u₁) hf₁
  exact not_joinedIn_decidedPulseSet_of_pos_neg p hu₀_r hu₁_r ⟨γ, fun τ ↦ (hγ τ).2⟩

/-- **Arbitrary-delay glitch theorem for the two-wire arbiter** (`arXiv:1704.01154v1`, lines
432–441): for every continuous arbiter `Δ` separating pulse arrivals separated by at least `δ`
(`0 < δ < 1`) within time `r_nom` and every finite deadline `r > 0`, there exist
`r_a, r_b ∈ (0, 1)` such that `Δ (p.inputPair r_a r_b) ∉ decidedPulseSet p r`. -/
theorem arbiter_glitch_arbitrarily_long (p : PulseShape)
    (Δ : C(ℝ, ℝ × ℝ) → C(ℝ, ℝ)) {δ r_nom : ℝ}
    (h_cont : ContinuousOn Δ (arbiterInputSet p))
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (h_a_first : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, δ ≤ s - r →
      ∃ u ∈ Ioc 0 r_nom, Δ (p.inputPair r s) = p.shift u)
    (h_b_first : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, δ ≤ r - s →
      ∃ u ∈ Ioc 0 r_nom, Δ (p.inputPair r s) = -p.shift u) :
    ∀ r : ℝ, 0 < r → ∃ r_a ∈ Ioo (0 : ℝ) 1, ∃ r_b ∈ Ioo (0 : ℝ) 1,
      Δ (p.inputPair r_a r_b) ∉ decidedPulseSet p r := by
  have h_lo : (1 - δ) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h_hi : (1 + δ) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h_pos_out := h_a_first ((1 - δ) / 2) h_lo ((1 + δ) / 2) h_hi (by linarith)
  have h_neg_out := h_b_first ((1 + δ) / 2) h_hi ((1 - δ) / 2) h_lo (by linarith)
  have hr_nom : 0 < r_nom := by
    obtain ⟨u₀, hu₀, _⟩ := h_pos_out
    exact lt_of_lt_of_le hu₀.1 hu₀.2
  intro r _
  set r' : ℝ := max r r_nom
  have hr_nom_le : r_nom ≤ r' := le_max_right r r_nom
  have hr'_pos : 0 < r' := lt_of_lt_of_le hr_nom hr_nom_le
  have h_not_conn' : ¬ IsPathConnected ((Δ '' arbiterInputSet p) ∩ decidedPulseSet p r') :=
    arbiter_not_isPathConnected_decided p Δ h_lo h_hi h_hi h_lo h_pos_out h_neg_out r' hr_nom_le
  obtain ⟨i, hi, hnot'⟩ :=
    principle_of_the_glitch_on (arbiterInputSet p) Δ (fun _ ↦ decidedPulseSet p r')
      h_cont (isPathConnected_arbiterInputSet p) (fun _ _ ↦ h_not_conn') r' hr'_pos
  rcases hi with ⟨r_a, hr_a, r_b, hr_b, rfl⟩
  refine ⟨r_a, hr_a, r_b, hr_b, fun hmem ↦ hnot' ?_⟩
  rcases hmem with ⟨s, hs, hEq⟩
  exact ⟨s, ⟨hs.1, le_trans hs.2 (le_max_left r r_nom)⟩, hEq⟩

/-- **Existence of the zero hang-up output** (`arXiv:1704.01154v1`, lines 307–309): if in addition
every output `Δ (p.inputPair r s)` for `r, s ∈ (0, 1)` belongs to `allPulseSet p`, then there exist
arrival times `r_a, r_b ∈ (0, 1)` for which `Δ (p.inputPair r_a r_b) = 0`. -/
theorem arbiter_zero_output_exists (p : PulseShape)
    (Δ : C(ℝ, ℝ × ℝ) → C(ℝ, ℝ)) {δ r_nom : ℝ}
    (h_cont : ContinuousOn Δ (arbiterInputSet p))
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (h_a_first : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, δ ≤ s - r →
      ∃ u ∈ Ioc 0 r_nom, Δ (p.inputPair r s) = p.shift u)
    (h_b_first : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, δ ≤ r - s →
      ∃ u ∈ Ioc 0 r_nom, Δ (p.inputPair r s) = -p.shift u)
    (h_all : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, Δ (p.inputPair r s) ∈ allPulseSet p) :
    ∃ r_a ∈ Ioo (0 : ℝ) 1, ∃ r_b ∈ Ioo (0 : ℝ) 1, Δ (p.inputPair r_a r_b) = 0 := by
  by_contra h_no_zero
  push Not at h_no_zero
  have h_lo : (1 - δ) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h_hi : (1 + δ) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let α := linearInputPath p ((1 - δ) / 2) ((1 + δ) / 2) ((1 + δ) / 2) ((1 - δ) / 2)
  have hα_mem : ∀ τ : unitInterval, α τ ∈ arbiterInputSet p :=
    linearInputPath_mem_arbiterInputSet p h_lo h_hi h_hi h_lo
  let γ : unitInterval → C(ℝ, ℝ) := fun τ ↦ Δ (α τ)
  have hγ_cont : Continuous γ :=
    h_cont.comp_continuous α.continuous hα_mem
  have hγ_shift : ∀ τ : unitInterval, ∃ s : ℝ, 0 < s ∧ (γ τ = p.shift s ∨ γ τ = -p.shift s) := by
    intro τ
    rcases hα_mem τ with ⟨r_a, hr_a, r_b, hr_b, hEq⟩
    have hmem := h_all r_a hr_a r_b hr_b
    have hne := h_no_zero r_a hr_a r_b hr_b
    rw [← hEq] at hmem hne
    rcases hmem with hsh | h0
    · exact hsh
    · exact False.elim (hne h0)
  choose s_of hs_pos hs_eq using hγ_shift
  obtain ⟨t₀, ht₀⟩ := p.pos_witness
  have ht₀_mem := p.mem_Icc_of_pos ht₀
  let U : unitInterval → Set unitInterval :=
    fun τ ↦ {σ : unitInterval | p.toFun t₀ / 2 < |γ σ (s_of τ + t₀)|}
  have hU_open : ∀ τ : unitInterval, IsOpen (U τ) := by
    intro τ
    exact isOpen_lt continuous_const
      (((continuous_eval_const (s_of τ + t₀)).comp hγ_cont).abs)
  have hU_mem : ∀ τ : unitInterval, τ ∈ U τ := by
    intro τ
    change p.toFun t₀ / 2 < |γ τ (s_of τ + t₀)|
    rcases hs_eq τ with hEq | hEq
    · rw [hEq, PulseShape.shift_apply, add_sub_cancel_left, abs_of_pos ht₀]
      linarith
    · rw [hEq, ContinuousMap.neg_apply, abs_neg, PulseShape.shift_apply,
        add_sub_cancel_left, abs_of_pos ht₀]
      linarith
  obtain ⟨F, hF⟩ :=
    isCompact_univ.elim_finite_subcover U hU_open (fun τ _ ↦ mem_iUnion.mpr ⟨τ, hU_mem τ⟩)
  have hF_ne : F.Nonempty := by
    obtain ⟨τ, hτF, _⟩ := mem_iUnion₂.mp (hF (mem_univ (0 : unitInterval)))
    exact ⟨τ, hτF⟩
  set R : ℝ := max r_nom (F.sup' hF_ne s_of)
  set R_dec : ℝ := R + p.supportBound
  have hγ_dec : ∀ σ : unitInterval, γ σ ∈ decidedPulseSet p R_dec := by
    intro σ
    obtain ⟨τ, hτF, hσU⟩ := mem_iUnion₂.mp (hF (mem_univ σ))
    have hgt : 0 < |γ σ (s_of τ + t₀)| := lt_trans (half_pos ht₀) hσU
    have hp_pos : 0 < p.toFun ((s_of τ + t₀) - s_of σ) := by
      rcases hs_eq σ with hEq | hEq
      · rw [hEq, PulseShape.shift_apply, abs_of_nonneg (p.nonneg _)] at hgt
        exact hgt
      · rw [hEq, ContinuousMap.neg_apply, abs_neg, PulseShape.shift_apply,
          abs_of_nonneg (p.nonneg _)] at hgt
        exact hgt
    have hsupp := p.mem_Icc_of_pos hp_pos
    have hs_le_sup : s_of τ ≤ F.sup' hF_ne s_of := Finset.le_sup' s_of hτF
    have hs_le_R : s_of τ ≤ R := le_trans hs_le_sup (le_max_right r_nom _)
    have hsσ_le : s_of σ ≤ R_dec := by linarith [hsupp.1, ht₀_mem.2, hs_le_R]
    refine ⟨s_of σ, ⟨hs_pos σ, hsσ_le⟩, hs_eq σ⟩
  obtain ⟨u₀, hu₀_nom, hu₀_eq⟩ :=
    h_a_first ((1 - δ) / 2) h_lo ((1 + δ) / 2) h_hi (by linarith)
  obtain ⟨u₁, hu₁_nom, hu₁_eq⟩ :=
    h_b_first ((1 + δ) / 2) h_hi ((1 - δ) / 2) h_lo (by linarith)
  have hu₀_dec : u₀ ∈ Ioc 0 R_dec :=
    ⟨hu₀_nom.1, by linarith [hu₀_nom.2, le_max_left r_nom (F.sup' hF_ne s_of), p.supportBound_pos]⟩
  have hu₁_dec : u₁ ∈ Ioc 0 R_dec :=
    ⟨hu₁_nom.1, by linarith [hu₁_nom.2, le_max_left r_nom (F.sup' hF_ne s_of), p.supportBound_pos]⟩
  have hγ0 : γ 0 = p.shift u₀ := by
    change Δ (α 0) = p.shift u₀
    rw [α.source, hu₀_eq]
  have hγ1 : γ 1 = -p.shift u₁ := by
    change Δ (α 1) = -p.shift u₁
    rw [α.target, hu₁_eq]
  exact not_joinedIn_decidedPulseSet_of_pos_neg p hu₀_dec hu₁_dec
    ⟨{ toFun := γ, continuous_toFun := hγ_cont, source' := hγ0, target' := hγ1 }, hγ_dec⟩

end ArbiterGlitchTheorems

section ConcreteWitness

private lemma standardPulse_shift_one_of_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    standardPulse.shift r 1 = 1 - r := by
  rw [PulseShape.shift_apply, standardPulse_toFun, tentSeq_apply]
  simp only [Nat.cast_one, one_mul]
  have hmin : min (1 - r) (2 - (1 - r)) = 1 - r := min_eq_left (by linarith [hr.1])
  rw [hmin, max_eq_right (by linarith [hr.2])]

/-- Concrete continuous two-wire arbiter constructed from `standardPulse` and
`repairedPulsePath standardPulse` by evaluating the input pair at `t = 1` and clamping
`((i 1).2 - (i 1).1 + 1 / 4) / (1 / 2)` to `[0, 1]`. -/
noncomputable def concreteArbiter (i : C(ℝ, ℝ × ℝ)) : C(ℝ, ℝ) :=
  repairedPulsePath standardPulse
    (Set.projIcc (0 : ℝ) 1 zero_le_one (((i 1).2 - (i 1).1 + 1 / 4) / (1 / 2)))

/-- Definitional evaluation formula for `concreteArbiter`. -/
theorem concreteArbiter_apply (i : C(ℝ, ℝ × ℝ)) :
    concreteArbiter i =
      repairedPulsePath standardPulse
        (Set.projIcc (0 : ℝ) 1 zero_le_one (((i 1).2 - (i 1).1 + 1 / 4) / (1 / 2))) := by
  dsimp only [concreteArbiter]

/-- Continuity of `concreteArbiter` on `C(ℝ, ℝ × ℝ)` with respect to the compact-open
topologies. -/
theorem continuous_concreteArbiter : Continuous concreteArbiter := by
  have heval : Continuous (fun i : C(ℝ, ℝ × ℝ) ↦ i 1) := continuous_eval_const (1 : ℝ)
  have hcoord : Continuous (fun i : C(ℝ, ℝ × ℝ) ↦ ((i 1).2 - (i 1).1 + 1 / 4) / (1 / 2)) :=
    (((continuous_snd.comp heval).sub (continuous_fst.comp heval)).add continuous_const).div_const
      (1 / 2)
  exact (repairedPulsePath standardPulse).continuous.comp (continuous_projIcc.comp hcoord)

private lemma concreteArbiter_inputPair (r s : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    concreteArbiter (standardPulse.inputPair r s) =
      repairedPulsePath standardPulse
        (Set.projIcc (0 : ℝ) 1 zero_le_one ((r - s + 1 / 4) / (1 / 2))) := by
  rw [concreteArbiter_apply, PulseShape.inputPair_apply,
    standardPulse_shift_one_of_mem_Ioo hr, standardPulse_shift_one_of_mem_Ioo hs]
  congr 3
  ring

/-- Concrete joint-satisfiability witness: `concreteArbiter` is globally continuous and satisfies
all hypotheses of `arbiter_glitch_arbitrarily_long` and `arbiter_zero_output_exists` on
`standardPulse` with `δ = 1 / 4` and `r_nom = 1`, hanging up at `0` for the simultaneous arrival
`r = s = 3 / 8`. -/
theorem exists_concrete_arbiter_witness :
    ∃ Δ₀ : C(ℝ, ℝ × ℝ) → C(ℝ, ℝ),
      Continuous Δ₀ ∧
      ContinuousOn Δ₀ (arbiterInputSet standardPulse) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, 1 / 4 ≤ s - r →
        ∃ u ∈ Ioc (0 : ℝ) 1, Δ₀ (standardPulse.inputPair r s) = standardPulse.shift u) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, 1 / 4 ≤ r - s →
        ∃ u ∈ Ioc (0 : ℝ) 1, Δ₀ (standardPulse.inputPair r s) = -standardPulse.shift u) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1,
        Δ₀ (standardPulse.inputPair r s) ∈ allPulseSet standardPulse) ∧
      Δ₀ (standardPulse.inputPair (3 / 8) (3 / 8)) = 0 := by
  refine ⟨concreteArbiter, continuous_concreteArbiter, continuous_concreteArbiter.continuousOn,
    ?_, ?_, ?_, ?_⟩
  · intro r hr s hs hsr
    rw [concreteArbiter_inputPair r s hr hs,
      Set.projIcc_of_le_left zero_le_one (by linarith : (r - s + 1 / 4) / (1 / 2) ≤ 0)]
    exact ⟨1, ⟨zero_lt_one, le_rfl⟩, (repairedPulsePath standardPulse).source⟩
  · intro r hr s hs hrs
    rw [concreteArbiter_inputPair r s hr hs,
      Set.projIcc_of_right_le zero_le_one (by linarith : 1 ≤ (r - s + 1 / 4) / (1 / 2))]
    exact ⟨1, ⟨zero_lt_one, le_rfl⟩, (repairedPulsePath standardPulse).target⟩
  · intro r hr s hs
    rw [concreteArbiter_inputPair r s hr hs]
    exact repairedPulsePath_mem_allPulseSet standardPulse _
  · have h38 : (3 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [concreteArbiter_inputPair (3 / 8) (3 / 8) h38 h38]
    have hval : ((3 / 8 - 3 / 8 + 1 / 4) / (1 / 2) : ℝ) = 1 / 2 := by norm_num
    rw [hval, Set.projIcc_of_mem zero_le_one (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)]
    exact repairedPulsePath_apply_half standardPulse rfl

end ConcreteWitness

end Papers.arxiv_1704_01154
