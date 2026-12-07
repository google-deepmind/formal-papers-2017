module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meysam Masoudi, Cicek Cavdar, "Device vs
   Edge Computing for Mobile Services: Delay-aware Decision Making to Minimize Power
   Consumption", arXiv:1711.03771 (v2), https://arxiv.org/abs/1711.03771. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1711_03771.DCDecomposition
public import PaperLib.Optimization.Convex.TangentMinorant

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Taylor Subproblem, Penalized D.C. Descent, and Refutation of Proposition 3

Formalizes the first-order Taylor linearizations `\tilde{f}_2`, `\tilde{Q}_{i,j}`, and
`\tilde{Z}_i`, the convex linearized J-PAD subproblem `\eqref{DC_joint_final_problem}`, feasibility
preservation and monotone descent of the penalized objective `f_1 - f_2` (Appendix B valid core),
conditional power descent when the prior decision is binary, and the refutation of
Proposition 3 (Section IV-B.1 line 1080 and Appendix B line 1595) of Masoudi and Cavdar
(`arXiv:1711.03771v2`).

## Main declarations

- `Papers.arxiv_1711_03771.MecNetwork.dcF2Grad`,
  `Papers.arxiv_1711_03771.MecNetwork.dcF2Taylor`,
  `Papers.arxiv_1711_03771.MecNetwork.dcF2Taylor_le_dcF2`: First-order affine underestimator
  `\tilde{f}_2` of `f_2` and its Fréchet-derivative derivation.
- `Papers.arxiv_1711_03771.MecNetwork.userQGrad`,
  `Papers.arxiv_1711_03771.MecNetwork.cellZGrad`,
  `Papers.arxiv_1711_03771.MecNetwork.userQTaylor`,
  `Papers.arxiv_1711_03771.MecNetwork.cellZTaylor`,
  `Papers.arxiv_1711_03771.MecNetwork.userQ_le_userQTaylor`,
  `Papers.arxiv_1711_03771.MecNetwork.cellZ_le_cellZTaylor`: First-order affine overestimators
  `\tilde{Q}_{i,j}` and `\tilde{Z}_i` on `nonnegPowerCone`.
- `Papers.arxiv_1711_03771.MecNetwork.IsDCTaylorFeasible`,
  `Papers.arxiv_1711_03771.MecNetwork.dcTaylorObj`,
  `Papers.arxiv_1711_03771.MecNetwork.convex_isDCTaylorFeasible`,
  `Papers.arxiv_1711_03771.MecNetwork.convexOn_dcTaylorObj`,
  `Papers.arxiv_1711_03771.MecNetwork.dcTaylorFeasible_to_continuousRelax`,
  `Papers.arxiv_1711_03771.MecNetwork.dcTaylorStep_descent`,
  `Papers.arxiv_1711_03771.MecNetwork.dcSequence_feasible_and_antitone`: Convexity,
  feasibility preservation, and penalized-objective descent for `\eqref{DC_joint_final_problem}`.
- `Papers.arxiv_1711_03771.MecNetwork.simpleTotalPower_step_le_of_isBinary`: Conditional total
  power descent when the prior iterate is binary.
- `Papers.arxiv_1711_03771.prop3ScaledNet`,
  `Papers.arxiv_1711_03771.prop3CounterexampleNet`,
  `Papers.arxiv_1711_03771.prop3_dc_total_power_not_decreasing`,
  `Papers.arxiv_1711_03771.prop3_dc_reformTotalPower_not_decreasing`: Public counterexample
  refutations of Proposition 3 showing that the unique global minimizer of
  `\eqref{DC_joint_final_problem}` strictly increases total network power.

## Source correspondence

- `MCCFinalTMC_WithoutColor.tex` Section IV-B.1 (lines 1046–1085) & Appendix B (lines 1538–1595):
  - Lines 1049–1055 (`\tilde{f}_2`, `\tilde{Q}_{i,j}`, `\tilde{Z}_i`): `MecNetwork.dcF2Taylor`,
    `MecNetwork.userQTaylor`, `MecNetwork.cellZTaylor`.
  - Eq. `\eqref{DC_joint_final_problem}` (lines 1068–1077): `MecNetwork.dcTaylorObj`,
    `MecNetwork.IsDCTaylorFeasible`, `MecNetwork.convexOn_dcTaylorObj`,
    `MecNetwork.convex_isDCTaylorFeasible`.
  - Appendix B (lines 1538–1595): `MecNetwork.dcTaylorFeasible_to_continuousRelax`,
    `MecNetwork.dcTaylorStep_descent`, `MecNetwork.dcSequence_feasible_and_antitone`.
  - Proposition 3 (line 1080 and Appendix B line 1595): refuted by
    `prop3_dc_total_power_not_decreasing` and `prop3_dc_reformTotalPower_not_decreasing`.

## Formalization notes

- Appendix B lines 1542 and 1547 evaluate `\nabla Q_{i,j}` and `\nabla Z_i` at `\tilde{p}^t`
  rather than `\tilde{p}^{t-1}`, omit `s_{i,j}` on the right-hand side of C2, and omit cell
  index `i` on `R_{max}^{Proc}`. Lines 1553 and 1557 apply the concavity first-order upper bound
  to `Z_{i,j}` and `Q_i`, whereas lines 1568–1575 require it for `Q_{i,j}` and `Z_i`.
- Proposition 3 (line 1080) and Appendix B line 1595 claim that D.C. iterates decrease total
  power `P^{Total}`, whereas the algorithm minimizes the penalized surrogate
  `f_1 - f_2 = P^{Total} + λ ∑ (s - s^2)`. Moving from a fractional point `(p_0 = 1, s_0 = 1/4)`
  to the unique D.C. subproblem minimizer `(0, 0)` strictly reduces the penalty term while strictly
  increasing `P^{Total}` from `7` to `8`.
-/

public section

namespace Papers.arxiv_1711_03771

open Optimization (IsBinary isBinary_iff isBinary_zero isBinary_one)

namespace MecNetwork

/-! ### Gradient Vectors and First-Order Taylor Linearizations -/

/-- Gradient of `f₂` with respect to `s` at `s₀`: `(2 * λ) • s₀` (`\tilde{f}_2`, line 1049). -/
noncomputable def dcF2Grad (net : MecNetwork) (lam : ℝ) (s₀ : OffloadVec net) : OffloadVec net :=
  (2 * lam) • s₀

/-- Definitional characterization of `MecNetwork.dcF2Grad`. -/
theorem dcF2Grad_def (net : MecNetwork) (lam : ℝ) (s₀ : OffloadVec net) :
    net.dcF2Grad lam s₀ = (2 * lam) • s₀ := by
  unfold dcF2Grad
  rfl

/-- Coordinate evaluation of `MecNetwork.dcF2Grad`. -/
@[simp]
theorem dcF2Grad_apply (net : MecNetwork) (lam : ℝ) (s₀ : OffloadVec net) (u : net.UserIdx) :
    (net.dcF2Grad lam s₀).ofLp u = 2 * lam * s₀.ofLp u := by
  rw [dcF2Grad_def]
  rfl

private theorem hasFDerivAt_offload_coord (net : MecNetwork) (u : net.UserIdx)
    (s₀ : OffloadVec net) :
    HasFDerivAt (fun s : OffloadVec net ↦ s.ofLp u)
      (innerSL ℝ (WithLp.toLp 2 (Pi.single u (1 : ℝ)))) s₀ := by
  let e : OffloadVec net := WithLp.toLp 2 (Pi.single u (1 : ℝ))
  have heq : (fun s : OffloadVec net ↦ s.ofLp u) = fun s ↦ innerSL ℝ e s := by
    ext s
    rw [innerSL_apply_apply, PiLp.inner_apply]
    simp [e, Pi.single_apply]
  rw [heq]
  exact (innerSL ℝ e).hasFDerivAt

/-- Fréchet derivative of `MecNetwork.dcF2` at `(p₀, s₀)`. -/
theorem hasFDerivAt_dcF2 (net : MecNetwork) (lam : ℝ) (p₀ : PowerVec net)
    (s₀ : OffloadVec net) :
    HasFDerivAt (net.dcF2 lam)
      ((innerSL ℝ (net.dcF2Grad lam s₀)).comp (ContinuousLinearMap.snd ℝ (PowerVec net) _))
      (p₀, s₀) := by
  have hcoord : ∀ u : net.UserIdx,
      HasFDerivAt (fun s : OffloadVec net ↦ (s.ofLp u) ^ 2)
        ((2 * s₀.ofLp u) • innerSL ℝ (WithLp.toLp 2 (Pi.single u (1 : ℝ)))) s₀ := by
    intro u
    have hpow := (hasFDerivAt_offload_coord net u s₀).pow 2
    convert hpow using 1
    ext s
    simp [smul_apply, smul_eq_mul]
  have hsum :
      HasFDerivAt (fun s : OffloadVec net ↦ ∑ u : net.UserIdx, (s.ofLp u) ^ 2)
        (∑ u : net.UserIdx, (2 * s₀.ofLp u) • innerSL ℝ (WithLp.toLp 2 (Pi.single u (1 : ℝ))))
        s₀ :=
    HasFDerivAt.fun_sum fun u _ ↦ hcoord u
  have hmul :
      HasFDerivAt (fun s : OffloadVec net ↦ lam * ∑ u : net.UserIdx, (s.ofLp u) ^ 2)
        (lam • ∑ u : net.UserIdx,
          (2 * s₀.ofLp u) • innerSL ℝ (WithLp.toLp 2 (Pi.single u (1 : ℝ))))
        s₀ :=
    hsum.const_mul lam
  have hclm :
      (lam • ∑ u : net.UserIdx,
        (2 * s₀.ofLp u) • innerSL ℝ (WithLp.toLp 2 (Pi.single u (1 : ℝ)))) =
        innerSL ℝ (net.dcF2Grad lam s₀) := by
    ext s
    simp only [smul_apply, sum_apply,
      innerSL_apply_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [Pi.single_apply, dcF2Grad_apply]
    ring
  rw [hclm] at hmul
  have hcomp := hmul.comp (p₀, s₀)
    (ContinuousLinearMap.snd ℝ (PowerVec net) (OffloadVec net)).hasFDerivAt
  convert hcomp using 1
  ext x
  simp [dcF2_apply]

/-- First-order Taylor approximation `\tilde{f}_2` of `f_2` at `s₀` (line 1049). -/
noncomputable def dcF2Taylor (net : MecNetwork) (lam : ℝ) (s₀ : OffloadVec net)
    (x : PowerVec net × OffloadVec net) : ℝ :=
  net.dcF2 lam (0, s₀) + inner ℝ (net.dcF2Grad lam s₀) (x.2 - s₀)

/-- Definitional characterization of `MecNetwork.dcF2Taylor`. -/
theorem dcF2Taylor_def (net : MecNetwork) (lam : ℝ) (s₀ : OffloadVec net) :
    net.dcF2Taylor lam s₀ = fun x ↦
      net.dcF2 lam (0, s₀) + inner ℝ (net.dcF2Grad lam s₀) (x.2 - s₀) := by
  unfold dcF2Taylor; rfl

/-- Evaluation formula for `MecNetwork.dcF2Taylor`. -/
@[simp]
theorem dcF2Taylor_apply (net : MecNetwork) (lam : ℝ) (s₀ : OffloadVec net)
    (x : PowerVec net × OffloadVec net) :
    net.dcF2Taylor lam s₀ x = net.dcF2 lam (0, s₀) + inner ℝ (net.dcF2Grad lam s₀) (x.2 - s₀) := by
  unfold dcF2Taylor; rfl

/-- Exact agreement of `MecNetwork.dcF2Taylor` at `s = s₀`. -/
theorem dcF2Taylor_self (net : MecNetwork) (lam : ℝ) (p : PowerVec net) (s₀ : OffloadVec net) :
    net.dcF2Taylor lam s₀ (p, s₀) = net.dcF2 lam (p, s₀) := by
  simp [dcF2Taylor_apply, dcF2_apply]

/-- First-order convexity lower bound `\tilde{f}_2(\tilde{p}, s) ≤ f_2(\tilde{p}, s)` whenever
`0 ≤ λ`. -/
theorem dcF2Taylor_le_dcF2 (net : MecNetwork) {lam : ℝ} (hlam : 0 ≤ lam) (s₀ : OffloadVec net)
    (x : PowerVec net × OffloadVec net) :
    net.dcF2Taylor lam s₀ x ≤ net.dcF2 lam x := by
  have hle := (net.convexOn_dcF2 lam hlam).add_fderiv_le_of_hasFDerivAt
    (Set.mem_univ (0, s₀)) (Set.mem_univ x) (net.hasFDerivAt_dcF2 lam 0 s₀)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hle
  rw [dcF2Taylor_apply]
  exact hle

/-- Coordinate representation vector in `PowerVec net` for the linear interference functional
`\tilde{p} ↦ \tilde{I}_{i,n}`. -/
noncomputable def qCoeffVec (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (n : Fin net.numSubchannels) : PowerVec net :=
  WithLp.toLp 2 fun idx : net.PowerIdx ↦
    if idx.1 ≠ i ∧ idx.2.2 = n then a idx.1 idx.2.1 n * net.interfGain idx.1 idx.2.1 i n else 0

/-- Definitional characterization of `MecNetwork.qCoeffVec`. -/
theorem qCoeffVec_def (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (n : Fin net.numSubchannels) :
    net.qCoeffVec a i n = WithLp.toLp 2 fun idx : net.PowerIdx ↦
      if idx.1 ≠ i ∧ idx.2.2 = n then
        a idx.1 idx.2.1 n * net.interfGain idx.1 idx.2.1 i n
      else 0 := by
  unfold qCoeffVec; rfl

/-- Coordinate evaluation of `MecNetwork.qCoeffVec`. -/
@[simp]
theorem qCoeffVec_ofLp (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (n : Fin net.numSubchannels) (idx : net.PowerIdx) :
    (net.qCoeffVec a i n).ofLp idx =
      if idx.1 ≠ i ∧ idx.2.2 = n then
        a idx.1 idx.2.1 n * net.interfGain idx.1 idx.2.1 i n
      else 0 := by
  rw [qCoeffVec_def]

/-- Exact inner-product representation `⟪qCoeffVec a i n, p⟫ = transInterference a (ofPowerVec p)
i n`. -/
theorem inner_qCoeffVec_eq (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (n : Fin net.numSubchannels) (p : PowerVec net) :
    inner ℝ (net.qCoeffVec a i n) p = net.transInterference a (ofPowerVec p) i n := by
  rw [PiLp.inner_apply, Fintype.sum_sigma, transInterference_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_prod_type]
  by_cases hki : k = i
  · simp [hki]
  · simp only [hki, ↓reduceIte]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_eq_single n]
    · simp only [RCLike.inner_apply, conj_trivial, qCoeffVec_ofLp, ofPowerVec_apply, hki, ne_eq,
        not_false_eq_true, true_and, ↓reduceIte]
      ring
    · intro n' _ hn'
      simp only [RCLike.inner_apply, conj_trivial, qCoeffVec_ofLp]
      split_ifs with h
      · exact absurd h.2 hn'
      · simp
    · intro hmem
      exact absurd (Finset.mem_univ n) hmem

/-- Coordinate representation vector in `PowerVec net` for the linear signal-plus-interference
functional in `zTerm`. -/
noncomputable def zCoeffVec (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) : PowerVec net :=
  (a i j n * net.channelGain i j n) • WithLp.toLp 2 (Pi.single (⟨i, j, n⟩ : net.PowerIdx) 1) +
    net.qCoeffVec a i n

/-- Definitional characterization of `MecNetwork.zCoeffVec`. -/
theorem zCoeffVec_def (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) :
    net.zCoeffVec a i j n =
      (a i j n * net.channelGain i j n) • WithLp.toLp 2 (Pi.single (⟨i, j, n⟩ : net.PowerIdx) 1) +
        net.qCoeffVec a i n := by
  unfold zCoeffVec; rfl

/-- Exact inner-product representation of the signal-plus-interference argument inside
`MecNetwork.zTerm`. -/
theorem inner_zCoeffVec_eq (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) (p : PowerVec net) :
    inner ℝ (net.zCoeffVec a i j n) p =
      a i j n * p.ofLp ⟨i, j, n⟩ * net.channelGain i j n +
        net.transInterference a (ofPowerVec p) i n := by
  rw [zCoeffVec_def, inner_add_left, inner_smul_left, inner_qCoeffVec_eq]
  have hunit :
      inner ℝ (WithLp.toLp 2 (Pi.single (⟨i, j, n⟩ : net.PowerIdx) (1 : ℝ))) p =
        p.ofLp ⟨i, j, n⟩ := by
    rw [PiLp.inner_apply]; simp [Pi.single_apply]
  rw [hunit]; simp only [conj_trivial]; ring

private theorem hasFDerivAt_logb2_inner_add_noise (net : MecNetwork) (cVec p₀ : PowerVec net)
    (hpos : 0 < inner ℝ cVec p₀ + net.noisePower) :
    HasFDerivAt (fun p : PowerVec net ↦ Real.logb 2 (inner ℝ cVec p + net.noisePower))
      (innerSL ℝ ((Real.log 2 * (inner ℝ cVec p₀ + net.noisePower))⁻¹ • cVec)) p₀ := by
  have harg : HasFDerivAt (fun p : PowerVec net ↦ inner ℝ cVec p + net.noisePower)
      (innerSL ℝ cVec) p₀ :=
    (innerSL ℝ cVec).hasFDerivAt.add_const net.noisePower
  have hlog := harg.log hpos.ne'
  have hdiv :
      HasFDerivAt (fun p : PowerVec net ↦ Real.log (inner ℝ cVec p + net.noisePower) / Real.log 2)
        ((Real.log 2)⁻¹ • ((inner ℝ cVec p₀ + net.noisePower)⁻¹ • innerSL ℝ cVec)) p₀ := by
    simpa only [div_eq_inv_mul] using hlog.const_mul (Real.log 2)⁻¹
  have hEq :
      (fun p : PowerVec net ↦ Real.logb 2 (inner ℝ cVec p + net.noisePower)) =
        fun p ↦ Real.log (inner ℝ cVec p + net.noisePower) / Real.log 2 := by
    ext p; rfl
  rw [hEq]
  convert hdiv using 1
  ext p
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left, conj_trivial]
  rw [mul_inv]; ring

/-- Gradient of `qTerm a i n` at `p₀`. -/
noncomputable def qTermGrad (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (n : Fin net.numSubchannels) (p₀ : PowerVec net) : PowerVec net :=
  (Real.log 2 * (net.transInterference a (ofPowerVec p₀) i n + net.noisePower))⁻¹ •
    net.qCoeffVec a i n

/-- Definitional characterization of `MecNetwork.qTermGrad`. -/
theorem qTermGrad_def (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (n : Fin net.numSubchannels) (p₀ : PowerVec net) :
    net.qTermGrad a i n p₀ =
      (Real.log 2 * (net.transInterference a (ofPowerVec p₀) i n + net.noisePower))⁻¹ •
        net.qCoeffVec a i n := by
  unfold qTermGrad; rfl

/-- Evaluation formula for `MecNetwork.qTermGrad`. -/
@[simp]
theorem qTermGrad_apply (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (n : Fin net.numSubchannels) (p₀ : PowerVec net) :
    net.qTermGrad a i n p₀ =
      (Real.log 2 * (net.transInterference a (ofPowerVec p₀) i n + net.noisePower))⁻¹ •
        net.qCoeffVec a i n := by
  unfold qTermGrad; rfl

/-- Gradient of `zTerm a i j n` at `p₀`. -/
noncomputable def zTermGrad (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) (p₀ : PowerVec net) : PowerVec net :=
  (Real.log 2 * (a i j n * p₀.ofLp ⟨i, j, n⟩ * net.channelGain i j n +
      net.transInterference a (ofPowerVec p₀) i n + net.noisePower))⁻¹ •
    net.zCoeffVec a i j n

/-- Definitional characterization of `MecNetwork.zTermGrad`. -/
theorem zTermGrad_def (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) (p₀ : PowerVec net) :
    net.zTermGrad a i j n p₀ =
      (Real.log 2 * (a i j n * p₀.ofLp ⟨i, j, n⟩ * net.channelGain i j n +
          net.transInterference a (ofPowerVec p₀) i n + net.noisePower))⁻¹ •
        net.zCoeffVec a i j n := by
  unfold zTermGrad; rfl

/-- Evaluation formula for `MecNetwork.zTermGrad`. -/
@[simp]
theorem zTermGrad_apply (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) (p₀ : PowerVec net) :
    net.zTermGrad a i j n p₀ =
      (Real.log 2 * (a i j n * p₀.ofLp ⟨i, j, n⟩ * net.channelGain i j n +
          net.transInterference a (ofPowerVec p₀) i n + net.noisePower))⁻¹ •
        net.zCoeffVec a i j n := by
  unfold zTermGrad; rfl

/-- Fréchet derivative of `MecNetwork.qTerm` at `p₀ ∈ nonnegPowerCone net` when `0 ≤ a`. -/
theorem hasFDerivAt_qTerm (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ k m n', 0 ≤ a k m n') (i : Fin net.numCells) (n : Fin net.numSubchannels)
    {p₀ : PowerVec net} (hp₀ : p₀ ∈ nonnegPowerCone net) :
    HasFDerivAt (net.qTerm a i n) (innerSL ℝ (net.qTermGrad a i n p₀)) p₀ := by
  rw [mem_nonnegPowerCone_iff_ofPowerVec] at hp₀
  have hI : 0 ≤ net.transInterference a (ofPowerVec p₀) i n :=
    net.transInterference_nonneg ha hp₀ i n
  have hpos : 0 < inner ℝ (net.qCoeffVec a i n) p₀ + net.noisePower := by
    rw [net.inner_qCoeffVec_eq]
    linarith [net.noisePower_pos]
  have hd := net.hasFDerivAt_logb2_inner_add_noise (net.qCoeffVec a i n) p₀ hpos
  rw [net.inner_qCoeffVec_eq] at hd
  have hfun :
      (fun p : PowerVec net ↦ Real.logb 2 (inner ℝ (net.qCoeffVec a i n) p + net.noisePower)) =
        net.qTerm a i n := by
    ext p
    rw [net.inner_qCoeffVec_eq, qTerm_apply]
  rw [hfun] at hd
  simpa only [qTermGrad_apply] using hd

/-- Fréchet derivative of `MecNetwork.zTerm` at `p₀ ∈ nonnegPowerCone net` when `0 ≤ a`. -/
theorem hasFDerivAt_zTerm (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ k m n', 0 ≤ a k m n') (i : Fin net.numCells) (j : Fin (net.numUsers i))
    (n : Fin net.numSubchannels) {p₀ : PowerVec net} (hp₀ : p₀ ∈ nonnegPowerCone net) :
    HasFDerivAt (net.zTerm a i j n) (innerSL ℝ (net.zTermGrad a i j n p₀)) p₀ := by
  rw [mem_nonnegPowerCone_iff_ofPowerVec] at hp₀
  have hI : 0 ≤ net.transInterference a (ofPowerVec p₀) i n :=
    net.transInterference_nonneg ha hp₀ i n
  have hsig : 0 ≤ a i j n * p₀.ofLp ⟨i, j, n⟩ * net.channelGain i j n :=
    mul_nonneg (mul_nonneg (ha i j n) (by simpa using hp₀ i j n)) (net.channelGain_nonneg i j n)
  have hpos : 0 < inner ℝ (net.zCoeffVec a i j n) p₀ + net.noisePower := by
    rw [net.inner_zCoeffVec_eq]
    linarith [net.noisePower_pos]
  have hd := net.hasFDerivAt_logb2_inner_add_noise (net.zCoeffVec a i j n) p₀ hpos
  rw [net.inner_zCoeffVec_eq] at hd
  have hfun :
      (fun p : PowerVec net ↦ Real.logb 2 (inner ℝ (net.zCoeffVec a i j n) p + net.noisePower)) =
        net.zTerm a i j n := by
    ext p
    rw [net.inner_zCoeffVec_eq, zTerm_apply]
  rw [hfun] at hd
  simpa only [zTermGrad_apply] using hd

/-- Gradient `\nabla_{\tilde{p}} Q_{i,j}` of `userQ` at `p₀`. -/
noncomputable def userQGrad (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (p₀ : PowerVec net) : PowerVec net :=
  ∑ n : Fin net.numSubchannels, net.qTermGrad a i n p₀

/-- Definitional characterization of `MecNetwork.userQGrad`. -/
theorem userQGrad_def (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (p₀ : PowerVec net) :
    net.userQGrad a i p₀ = ∑ n : Fin net.numSubchannels, net.qTermGrad a i n p₀ := by
  unfold userQGrad
  rfl

/-- Evaluation formula for `MecNetwork.userQGrad`. -/
@[simp]
theorem userQGrad_apply (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (p₀ : PowerVec net) :
    net.userQGrad a i p₀ = ∑ n : Fin net.numSubchannels, net.qTermGrad a i n p₀ := by
  unfold userQGrad
  rfl

/-- Fréchet derivative of `MecNetwork.userQ` at `p₀ ∈ nonnegPowerCone net` when `0 ≤ a`. -/
theorem hasFDerivAt_userQ (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ k m n', 0 ≤ a k m n') (i : Fin net.numCells) {p₀ : PowerVec net}
    (hp₀ : p₀ ∈ nonnegPowerCone net) :
    HasFDerivAt (net.userQ a i) (innerSL ℝ (net.userQGrad a i p₀)) p₀ := by
  have hsum := HasFDerivAt.fun_sum fun n (_ : n ∈ Finset.univ) ↦
    net.hasFDerivAt_qTerm ha i n hp₀
  have hfun : (fun p : PowerVec net ↦ ∑ n : Fin net.numSubchannels, net.qTerm a i n p) =
      net.userQ a i := by
    ext p
    rw [userQ_apply]
  have hclm : (∑ n : Fin net.numSubchannels, innerSL ℝ (net.qTermGrad a i n p₀)) =
      innerSL ℝ (net.userQGrad a i p₀) := by
    ext p
    simp [userQGrad_apply]
  rwa [hfun, hclm] at hsum

/-- Gradient `\nabla_{\tilde{p}} Z_i` of `cellZ` at `p₀`. -/
noncomputable def cellZGrad (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (p₀ : PowerVec net) : PowerVec net :=
  ∑ j : Fin (net.numUsers i), ∑ n : Fin net.numSubchannels, net.zTermGrad a i j n p₀

/-- Definitional characterization of `MecNetwork.cellZGrad`. -/
theorem cellZGrad_def (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (p₀ : PowerVec net) :
    net.cellZGrad a i p₀ =
      ∑ j : Fin (net.numUsers i), ∑ n : Fin net.numSubchannels, net.zTermGrad a i j n p₀ := by
  unfold cellZGrad
  rfl

/-- Evaluation formula for `MecNetwork.cellZGrad`. -/
@[simp]
theorem cellZGrad_apply (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (p₀ : PowerVec net) :
    net.cellZGrad a i p₀ =
      ∑ j : Fin (net.numUsers i), ∑ n : Fin net.numSubchannels, net.zTermGrad a i j n p₀ := by
  unfold cellZGrad
  rfl

/-- Fréchet derivative of `MecNetwork.cellZ` at `p₀ ∈ nonnegPowerCone net` when `0 ≤ a`. -/
theorem hasFDerivAt_cellZ (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ k m n', 0 ≤ a k m n') (i : Fin net.numCells) {p₀ : PowerVec net}
    (hp₀ : p₀ ∈ nonnegPowerCone net) :
    HasFDerivAt (net.cellZ a i) (innerSL ℝ (net.cellZGrad a i p₀)) p₀ := by
  have hinner : ∀ j : Fin (net.numUsers i),
      HasFDerivAt (fun p : PowerVec net ↦ ∑ n : Fin net.numSubchannels, net.zTerm a i j n p)
        (innerSL ℝ (∑ n : Fin net.numSubchannels, net.zTermGrad a i j n p₀)) p₀ := by
    intro j
    have hs := HasFDerivAt.fun_sum fun n (_ : n ∈ Finset.univ) ↦
      net.hasFDerivAt_zTerm ha i j n hp₀
    have hclm : (∑ n : Fin net.numSubchannels, innerSL ℝ (net.zTermGrad a i j n p₀)) =
        innerSL ℝ (∑ n : Fin net.numSubchannels, net.zTermGrad a i j n p₀) := by
      ext p
      simp
    rwa [hclm] at hs
  have houter := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hinner j
  have hfun : (fun p : PowerVec net ↦
      ∑ j : Fin (net.numUsers i), ∑ n : Fin net.numSubchannels, net.zTerm a i j n p) =
      net.cellZ a i := by
    ext p
    rw [cellZ_apply]
  have hclm :
      (∑ j : Fin (net.numUsers i),
          innerSL ℝ (∑ n : Fin net.numSubchannels, net.zTermGrad a i j n p₀)) =
        innerSL ℝ (net.cellZGrad a i p₀) := by
    ext p
    simp [cellZGrad_apply]
  rwa [hfun, hclm] at houter

/-- First-order Taylor overestimator `\tilde{Q}_{i,j}(\tilde{p})` around `p₀` (line 1052). -/
noncomputable def userQTaylor (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (p₀ p : PowerVec net) : ℝ :=
  net.userQ a i p₀ + inner ℝ (net.userQGrad a i p₀) (p - p₀)

/-- Definitional characterization of `MecNetwork.userQTaylor`. -/
theorem userQTaylor_def (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (p₀ : PowerVec net) :
    net.userQTaylor a i p₀ =
      fun p ↦ net.userQ a i p₀ + inner ℝ (net.userQGrad a i p₀) (p - p₀) := by
  unfold userQTaylor
  rfl

/-- Evaluation formula for `MecNetwork.userQTaylor`. -/
@[simp]
theorem userQTaylor_apply (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (p₀ p : PowerVec net) :
    net.userQTaylor a i p₀ p = net.userQ a i p₀ + inner ℝ (net.userQGrad a i p₀) (p - p₀) := by
  unfold userQTaylor
  rfl

/-- Exact agreement of `MecNetwork.userQTaylor` at `p = p₀`. -/
theorem userQTaylor_self (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (p₀ : PowerVec net) :
    net.userQTaylor a i p₀ p₀ = net.userQ a i p₀ := by
  simp [userQTaylor_apply]

/-- First-order concavity upper bound `Q_{i,j}(\tilde{p}) ≤ \tilde{Q}_{i,j}(\tilde{p})` on
`nonnegPowerCone net`. -/
theorem userQ_le_userQTaylor (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ k m n', 0 ≤ a k m n') (i : Fin net.numCells) {p₀ p : PowerVec net}
    (hp₀ : p₀ ∈ nonnegPowerCone net) (hp : p ∈ nonnegPowerCone net) :
    net.userQ a i p ≤ net.userQTaylor a i p₀ p := by
  rw [userQTaylor_apply]
  exact (net.concaveOn_userQ ha i).le_add_inner_of_mem_of_hasFDerivAt hp₀ hp
    (net.hasFDerivAt_userQ ha i hp₀)

/-- Affinity of `userQTaylor` under affine combinations `u + v = 1`. -/
theorem userQTaylor_convex_combo (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (p₀ p₁ p₂ : PowerVec net) {u v : ℝ} (huv : u + v = 1) :
    net.userQTaylor a i p₀ (u • p₁ + v • p₂) =
      u * net.userQTaylor a i p₀ p₁ + v * net.userQTaylor a i p₀ p₂ := by
  simp only [userQTaylor_apply]
  have hsub : u • p₁ + v • p₂ - p₀ = u • (p₁ - p₀) + v • (p₂ - p₀) := by
    calc
      u • p₁ + v • p₂ - p₀ = u • p₁ + v • p₂ - (u + v) • p₀ := by rw [huv, one_smul]
      _ = u • (p₁ - p₀) + v • (p₂ - p₀) := by module
  rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h0 : net.userQ a i p₀ = u * net.userQ a i p₀ + v * net.userQ a i p₀ := by
    rw [← add_mul, huv, one_mul]
  linarith

/-- Global convexity of `userQTaylor` (affine in `p`). -/
theorem convexOn_userQTaylor (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (p₀ : PowerVec net) :
    ConvexOn ℝ Set.univ (net.userQTaylor a i p₀) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ u v _ _ huv ↦ ?_⟩
  simp only [smul_eq_mul, net.userQTaylor_convex_combo a i p₀ p₁ p₂ huv, le_rfl]

/-- First-order Taylor overestimator `\tilde{Z}_i(\tilde{p})` around `p₀` (line 1055). -/
noncomputable def cellZTaylor (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (p₀ p : PowerVec net) : ℝ :=
  net.cellZ a i p₀ + inner ℝ (net.cellZGrad a i p₀) (p - p₀)

/-- Definitional characterization of `MecNetwork.cellZTaylor`. -/
theorem cellZTaylor_def (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (p₀ : PowerVec net) :
    net.cellZTaylor a i p₀ =
      fun p ↦ net.cellZ a i p₀ + inner ℝ (net.cellZGrad a i p₀) (p - p₀) := by
  unfold cellZTaylor
  rfl

/-- Evaluation formula for `MecNetwork.cellZTaylor`. -/
@[simp]
theorem cellZTaylor_apply (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (p₀ p : PowerVec net) :
    net.cellZTaylor a i p₀ p = net.cellZ a i p₀ + inner ℝ (net.cellZGrad a i p₀) (p - p₀) := by
  unfold cellZTaylor
  rfl

/-- Exact agreement of `MecNetwork.cellZTaylor` at `p = p₀`. -/
theorem cellZTaylor_self (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (p₀ : PowerVec net) :
    net.cellZTaylor a i p₀ p₀ = net.cellZ a i p₀ := by
  simp [cellZTaylor_apply]

/-- First-order concavity upper bound `Z_i(\tilde{p}) ≤ \tilde{Z}_i(\tilde{p})` on
`nonnegPowerCone net`. -/
theorem cellZ_le_cellZTaylor (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ k m n', 0 ≤ a k m n') (i : Fin net.numCells) {p₀ p : PowerVec net}
    (hp₀ : p₀ ∈ nonnegPowerCone net) (hp : p ∈ nonnegPowerCone net) :
    net.cellZ a i p ≤ net.cellZTaylor a i p₀ p := by
  rw [cellZTaylor_apply]
  exact (net.concaveOn_cellZ ha i).le_add_inner_of_mem_of_hasFDerivAt hp₀ hp
    (net.hasFDerivAt_cellZ ha i hp₀)

/-- Affinity of `cellZTaylor` under affine combinations `u + v = 1`. -/
theorem cellZTaylor_convex_combo (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (p₀ p₁ p₂ : PowerVec net) {u v : ℝ} (huv : u + v = 1) :
    net.cellZTaylor a i p₀ (u • p₁ + v • p₂) =
      u * net.cellZTaylor a i p₀ p₁ + v * net.cellZTaylor a i p₀ p₂ := by
  simp only [cellZTaylor_apply]
  have hsub : u • p₁ + v • p₂ - p₀ = u • (p₁ - p₀) + v • (p₂ - p₀) := by
    calc
      u • p₁ + v • p₂ - p₀ = u • p₁ + v • p₂ - (u + v) • p₀ := by rw [huv, one_smul]
      _ = u • (p₁ - p₀) + v • (p₂ - p₀) := by module
  rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h0 : net.cellZ a i p₀ = u * net.cellZ a i p₀ + v * net.cellZ a i p₀ := by
    rw [← add_mul, huv, one_mul]
  linarith

/-- Global convexity of `cellZTaylor` (affine in `p`). -/
theorem convexOn_cellZTaylor (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (p₀ : PowerVec net) :
    ConvexOn ℝ Set.univ (net.cellZTaylor a i p₀) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ u v _ _ huv ↦ ?_⟩
  simp only [smul_eq_mul, net.cellZTaylor_convex_combo a i p₀ p₁ p₂ huv, le_rfl]

/-! ### Linearized J-PAD Subproblem `\eqref{DC_joint_final_problem}` and Appendix B Descent -/

/-- Feasibility for the convex linearized J-PAD subproblem `\eqref{DC_joint_final_problem}`
centered at `p₀` (lines 1068–1077). -/
def IsDCTaylorFeasible (net : MecNetwork) (a : net.ChannelAlloc) (p₀ : PowerVec net)
    (p : PowerVec net) (s : OffloadVec net) : Prop :=
  p ∈ nonnegPowerCone net ∧
  (∀ i j, ∑ n : Fin net.numSubchannels, a i j n * p.ofLp ⟨i, j, n⟩ ≤
    s.ofLp ⟨i, j⟩ * net.maxTxPower) ∧
  (∀ i j, s.ofLp ⟨i, j⟩ * net.minNormRate i j ≤ net.userZ a i j p - net.userQTaylor a i p₀ p) ∧
  (∀ i, -net.maxProcRate i ≤ net.cellQ a i p - net.cellZTaylor a i p₀ p) ∧
  s ∈ offloadBox net

/-- Definitional characterization of `MecNetwork.IsDCTaylorFeasible`. -/
theorem isDCTaylorFeasible_def (net : MecNetwork) (a : net.ChannelAlloc) (p₀ : PowerVec net)
    (p : PowerVec net) (s : OffloadVec net) :
    net.IsDCTaylorFeasible a p₀ p s ↔
      p ∈ nonnegPowerCone net ∧
      (∀ i j, ∑ n : Fin net.numSubchannels, a i j n * p.ofLp ⟨i, j, n⟩ ≤
        s.ofLp ⟨i, j⟩ * net.maxTxPower) ∧
      (∀ i j, s.ofLp ⟨i, j⟩ * net.minNormRate i j ≤
        net.userZ a i j p - net.userQTaylor a i p₀ p) ∧
      (∀ i, -net.maxProcRate i ≤ net.cellQ a i p - net.cellZTaylor a i p₀ p) ∧
      s ∈ offloadBox net := by
  unfold IsDCTaylorFeasible
  rfl

/-- Convexity of the feasible region of the linearized J-PAD subproblem
`\eqref{DC_joint_final_problem}` when `0 ≤ a`. -/
theorem convex_isDCTaylorFeasible (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ k m n', 0 ≤ a k m n') (p₀ : PowerVec net) :
    Convex ℝ {x : PowerVec net × OffloadVec net | net.IsDCTaylorFeasible a p₀ x.1 x.2} := by
  rintro ⟨p₁, s₁⟩ h₁ ⟨p₂, s₂⟩ h₂ u v hu hv huv
  rw [Set.mem_ofPred_eq, isDCTaylorFeasible_def] at h₁ h₂ ⊢
  rcases h₁ with ⟨hp₁, hc1₁, hc2₁, hc3₁, hs₁⟩
  rcases h₂ with ⟨hp₂, hc1₂, hc2₂, hc3₂, hs₂⟩
  refine ⟨convex_nonnegPowerCone net hp₁ hp₂ hu hv huv, ?_, ?_, ?_,
    convex_offloadBox net hs₁ hs₂ hu hv huv⟩
  · intro i j
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hsum :
        (∑ n : Fin net.numSubchannels,
          a i j n * (u * p₁.ofLp ⟨i, j, n⟩ + v * p₂.ofLp ⟨i, j, n⟩)) =
          u * (∑ n : Fin net.numSubchannels, a i j n * p₁.ofLp ⟨i, j, n⟩) +
            v * (∑ n : Fin net.numSubchannels, a i j n * p₂.ofLp ⟨i, j, n⟩) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [hsum]
    have h1 := mul_le_mul_of_nonneg_left (hc1₁ i j) hu
    have h2 := mul_le_mul_of_nonneg_left (hc1₂ i j) hv
    linarith
  · intro i j
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd]
    have hz := (net.concaveOn_userZ ha i j).2 hp₁ hp₂ hu hv huv
    have hq := net.userQTaylor_convex_combo a i p₀ p₁ p₂ huv
    simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply] at hz hq ⊢
    have h1 := mul_le_mul_of_nonneg_left (hc2₁ i j) hu
    have h2 := mul_le_mul_of_nonneg_left (hc2₂ i j) hv
    have hL : (u * s₁.ofLp ⟨i, j⟩ + v * s₂.ofLp ⟨i, j⟩) * net.minNormRate i j =
        u * (s₁.ofLp ⟨i, j⟩ * net.minNormRate i j) +
          v * (s₂.ofLp ⟨i, j⟩ * net.minNormRate i j) := by ring
    linarith
  · intro i
    simp only [Prod.fst_add, Prod.smul_fst]
    have hq := (net.concaveOn_cellQ ha i).2 hp₁ hp₂ hu hv huv
    have hz := net.cellZTaylor_convex_combo a i p₀ p₁ p₂ huv
    simp only [smul_eq_mul] at hq hz
    have h1 := mul_le_mul_of_nonneg_left (hc3₁ i) hu
    have h2 := mul_le_mul_of_nonneg_left (hc3₂ i) hv
    have hconst : -(net.maxProcRate i) =
        u * -(net.maxProcRate i) + v * -(net.maxProcRate i) := by
      rw [← add_mul, huv, one_mul]
    linarith

/-- Any point feasible for `IsContinuousRelaxFeasible` is self-feasible for
`\eqref{DC_joint_final_problem}` centered at itself. -/
theorem isDCTaylorFeasible_self (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ i j n, IsBinary (a i j n)) {p : PowerVec net} {s : OffloadVec net}
    (hfeas : net.IsContinuousRelaxFeasible a (ofPowerVec p) (ofOffloadVec s)) :
    net.IsDCTaylorFeasible a p p s := by
  rw [net.isContinuousRelaxFeasible_iff_dc ha p s] at hfeas
  rcases hfeas with ⟨hp, hc1, hc2, hc3, hs⟩
  rw [isDCTaylorFeasible_def]
  refine ⟨hp, hc1, ?_, ?_, hs⟩
  · intro i j
    rw [userQTaylor_self]
    exact hc2 i j
  · intro i
    rw [cellZTaylor_self]
    exact hc3 i

/-- Feasibility preservation (Appendix B): any point feasible for the linearized subproblem
`\eqref{DC_joint_final_problem}` centered at `p₀ ∈ nonnegPowerCone net` is feasible for the
`IsContinuousRelaxFeasible` constraints (and `\eqref{DC_joint_main_problem}`). -/
theorem dcTaylorFeasible_to_continuousRelax (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ i j n, IsBinary (a i j n)) {p₀ p : PowerVec net} {s : OffloadVec net}
    (hp₀ : p₀ ∈ nonnegPowerCone net) (hfeas : net.IsDCTaylorFeasible a p₀ p s) :
    net.IsContinuousRelaxFeasible a (ofPowerVec p) (ofOffloadVec s) := by
  have ha_nonneg : ∀ i j n, 0 ≤ a i j n := fun i j n ↦ (ha i j n).nonneg
  rw [isDCTaylorFeasible_def] at hfeas
  rcases hfeas with ⟨hp, hc1, hc2, hc3, hs⟩
  rw [net.isContinuousRelaxFeasible_iff_dc ha p s]
  refine ⟨hp, hc1, ?_, ?_, hs⟩
  · intro i j
    have hq := net.userQ_le_userQTaylor ha_nonneg i hp₀ hp
    linarith [hc2 i j]
  · intro i
    have hz := net.cellZ_le_cellZTaylor ha_nonneg i hp₀ hp
    linarith [hc3 i]

/-- Objective `f₁(\tilde{p}, s) - \tilde{f}_2(\tilde{p}, s)` of `\eqref{DC_joint_final_problem}`
centered at `s₀` (line 1069). -/
noncomputable def dcTaylorObj (net : MecNetwork) (a : net.ChannelAlloc) (lam : ℝ)
    (s₀ : OffloadVec net) (x : PowerVec net × OffloadVec net) : ℝ :=
  net.dcF1 a lam x - net.dcF2Taylor lam s₀ x

/-- Definitional characterization of `MecNetwork.dcTaylorObj`. -/
theorem dcTaylorObj_def (net : MecNetwork) (a : net.ChannelAlloc) (lam : ℝ)
    (s₀ : OffloadVec net) :
    net.dcTaylorObj a lam s₀ = fun x ↦ net.dcF1 a lam x - net.dcF2Taylor lam s₀ x := by
  unfold dcTaylorObj
  rfl

/-- Evaluation formula for `MecNetwork.dcTaylorObj`. -/
@[simp]
theorem dcTaylorObj_apply (net : MecNetwork) (a : net.ChannelAlloc) (lam : ℝ)
    (s₀ : OffloadVec net) (x : PowerVec net × OffloadVec net) :
    net.dcTaylorObj a lam s₀ x = net.dcF1 a lam x - net.dcF2Taylor lam s₀ x := by
  unfold dcTaylorObj
  rfl

/-- Exact agreement of `MecNetwork.dcTaylorObj` with `partialLagrangian` at `s = s₀`. -/
theorem dcTaylorObj_self (net : MecNetwork) (a : net.ChannelAlloc) (lam : ℝ)
    (p : PowerVec net) (s₀ : OffloadVec net) :
    net.dcTaylorObj a lam s₀ (p, s₀) =
      net.partialLagrangian a (ofPowerVec p) (ofOffloadVec s₀) lam := by
  rw [dcTaylorObj_apply, dcF2Taylor_self, net.dcF1_sub_dcF2_eq_partialLagrangian]

/-- Global convexity of the linearized J-PAD subproblem objective `MecNetwork.dcTaylorObj`
for every `λ : ℝ` (line 1066). -/
theorem convexOn_dcTaylorObj (net : MecNetwork) (a : net.ChannelAlloc) (lam : ℝ)
    (s₀ : OffloadVec net) :
    ConvexOn ℝ Set.univ (net.dcTaylorObj a lam s₀) := by
  have hlin : ConvexOn ℝ Set.univ (fun x : PowerVec net × OffloadVec net ↦
      -net.dcF2Taylor lam s₀ x) := by
    refine ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ ?_⟩
    simp only [dcF2Taylor_apply, smul_eq_mul, Prod.snd_add, Prod.smul_snd]
    have hsub : u • x.2 + v • y.2 - s₀ = u • (x.2 - s₀) + v • (y.2 - s₀) := by
      calc
        u • x.2 + v • y.2 - s₀ = u • x.2 + v • y.2 - (u + v) • s₀ := by rw [huv, one_smul]
        _ = u • (x.2 - s₀) + v • (y.2 - s₀) := by module
    rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h0 : -net.dcF2 lam (0, s₀) =
        u * (-net.dcF2 lam (0, s₀)) + v * (-net.dcF2 lam (0, s₀)) := by
      rw [← add_mul, huv, one_mul]
    linarith
  have hsum := (net.convexOn_dcF1 a lam).add hlin
  refine hsum.congr fun x _ ↦ ?_
  simp only [Pi.add_apply, dcTaylorObj_apply, sub_eq_add_neg]

/-- Global majorization `L(\tilde{p}, s, λ) ≤ dcTaylorObj a lam s₀ (\tilde{p}, s)` whenever
`0 ≤ λ`. -/
theorem partialLagrangian_le_dcTaylorObj (net : MecNetwork) (a : net.ChannelAlloc) {lam : ℝ}
    (hlam : 0 ≤ lam) (s₀ : OffloadVec net) (p : PowerVec net) (s : OffloadVec net) :
    net.partialLagrangian a (ofPowerVec p) (ofOffloadVec s) lam ≤
      net.dcTaylorObj a lam s₀ (p, s) := by
  rw [← net.dcF1_sub_dcF2_eq_partialLagrangian a lam p s, dcTaylorObj_apply]
  exact sub_le_sub_left (net.dcF2Taylor_le_dcF2 hlam s₀ (p, s)) _

/-- One-step Appendix B descent: if `(p₁, s₁)` is feasible for `\eqref{DC_joint_final_problem}`
centered at `(p₀, s₀)` and achieves linearized objective at most that of `(p₀, s₀)`, then
`(p₁, s₁)` is feasible for the continuous relaxation and reduces `partialLagrangian`. -/
theorem dcTaylorStep_descent (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ i j n, IsBinary (a i j n)) {lam : ℝ} (hlam : 0 ≤ lam)
    {p₀ p₁ : PowerVec net} {s₀ s₁ : OffloadVec net}
    (hp₀ : p₀ ∈ nonnegPowerCone net)
    (hfeas₁ : net.IsDCTaylorFeasible a p₀ p₁ s₁)
    (hstep : net.dcTaylorObj a lam s₀ (p₁, s₁) ≤ net.dcTaylorObj a lam s₀ (p₀, s₀)) :
    net.IsContinuousRelaxFeasible a (ofPowerVec p₁) (ofOffloadVec s₁) ∧
      net.partialLagrangian a (ofPowerVec p₁) (ofOffloadVec s₁) lam ≤
        net.partialLagrangian a (ofPowerVec p₀) (ofOffloadVec s₀) lam := by
  refine ⟨net.dcTaylorFeasible_to_continuousRelax ha hp₀ hfeas₁, ?_⟩
  calc
    net.partialLagrangian a (ofPowerVec p₁) (ofOffloadVec s₁) lam
      ≤ net.dcTaylorObj a lam s₀ (p₁, s₁) := net.partialLagrangian_le_dcTaylorObj a hlam s₀ p₁ s₁
    _ ≤ net.dcTaylorObj a lam s₀ (p₀, s₀) := hstep
    _ = net.partialLagrangian a (ofPowerVec p₀) (ofOffloadVec s₀) lam :=
      net.dcTaylorObj_self a lam p₀ s₀

/-- Multi-step Appendix B convergence: any iterative sequence solving
`\eqref{DC_joint_final_problem}` from a feasible initial point remains continuous-relaxation
feasible, has `Antitone` penalized objective `partialLagrangian`, and converges to its infimum. -/
theorem dcSequence_feasible_and_antitone (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ i j n, IsBinary (a i j n)) {lam : ℝ} (hlam : 0 ≤ lam)
    {pSeq : ℕ → PowerVec net} {sSeq : ℕ → OffloadVec net}
    (h0 : net.IsContinuousRelaxFeasible a (ofPowerVec (pSeq 0)) (ofOffloadVec (sSeq 0)))
    (hstep : ∀ t : ℕ, net.IsDCTaylorFeasible a (pSeq t) (pSeq (t + 1)) (sSeq (t + 1)) ∧
      net.dcTaylorObj a lam (sSeq t) (pSeq (t + 1), sSeq (t + 1)) ≤
        net.dcTaylorObj a lam (sSeq t) (pSeq t, sSeq t)) :
    (∀ t : ℕ, net.IsContinuousRelaxFeasible a (ofPowerVec (pSeq t)) (ofOffloadVec (sSeq t))) ∧
      Antitone (fun t ↦ net.partialLagrangian a (ofPowerVec (pSeq t)) (ofOffloadVec (sSeq t)) lam) ∧
      ∃ L : ℝ, 0 ≤ L ∧ Filter.Tendsto
        (fun t ↦ net.partialLagrangian a (ofPowerVec (pSeq t)) (ofOffloadVec (sSeq t)) lam)
        Filter.atTop (nhds L) := by
  have hfeas : ∀ t : ℕ,
      net.IsContinuousRelaxFeasible a (ofPowerVec (pSeq t)) (ofOffloadVec (sSeq t)) := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih =>
        have hpt : pSeq t ∈ nonnegPowerCone net :=
          ((net.isContinuousRelaxFeasible_iff_dc ha (pSeq t) (sSeq t)).mp ih).1
        exact (net.dcTaylorStep_descent ha hlam hpt (hstep t).1 (hstep t).2).1
  have hanti : Antitone
      (fun t ↦ net.partialLagrangian a (ofPowerVec (pSeq t)) (ofOffloadVec (sSeq t)) lam) := by
    refine antitone_nat_of_succ_le fun t ↦ ?_
    have hpt : pSeq t ∈ nonnegPowerCone net :=
      ((net.isContinuousRelaxFeasible_iff_dc ha (pSeq t) (sSeq t)).mp (hfeas t)).1
    exact (net.dcTaylorStep_descent ha hlam hpt (hstep t).1 (hstep t).2).2
  have ha0 : ∀ i j n, 0 ≤ a i j n := fun i j n ↦ (ha i j n).nonneg
  have hnonneg : ∀ t : ℕ,
      0 ≤ net.partialLagrangian a (ofPowerVec (pSeq t)) (ofOffloadVec (sSeq t)) lam := by
    intro t
    have hft := hfeas t
    rw [isContinuousRelaxFeasible_def] at hft
    exact net.partialLagrangian_nonneg ha0 hft.1 hft.2.2.2.2 hlam
  have hbdd : BddBelow (Set.range fun t ↦
      net.partialLagrangian a (ofPowerVec (pSeq t)) (ofOffloadVec (sSeq t)) lam) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hnonneg t
  refine ⟨hfeas, hanti, ⨅ t : ℕ,
      net.partialLagrangian a (ofPowerVec (pSeq t)) (ofOffloadVec (sSeq t)) lam,
    le_ciInf hnonneg, tendsto_atTop_ciInf hanti hbdd⟩

/-- Conditional total power descent: if the prior iterate `s₀` is binary and `0 ≤ λ`, then
any feasible D.C. descent step preserves or decreases unpenalized `simpleTotalPower`. -/
theorem simpleTotalPower_step_le_of_isBinary (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ i j n, IsBinary (a i j n)) {lam : ℝ} (hlam : 0 ≤ lam)
    {p₀ p₁ : PowerVec net} {s₀ s₁ : OffloadVec net}
    (hp₀ : p₀ ∈ nonnegPowerCone net)
    (hs₀_bin : ∀ i j, IsBinary (ofOffloadVec s₀ i j))
    (hfeas₁ : net.IsDCTaylorFeasible a p₀ p₁ s₁)
    (hstep : net.dcTaylorObj a lam s₀ (p₁, s₁) ≤ net.dcTaylorObj a lam s₀ (p₀, s₀)) :
    net.simpleTotalPower a (ofPowerVec p₁) (ofOffloadVec s₁) ≤
      net.simpleTotalPower a (ofPowerVec p₀) (ofOffloadVec s₀) := by
  obtain ⟨hcr₁, hdesc⟩ := net.dcTaylorStep_descent ha hlam hp₀ hfeas₁ hstep
  have hs₀ : ∀ i j, 0 ≤ ofOffloadVec s₀ i j ∧ ofOffloadVec s₀ i j ≤ 1 := fun i j ↦
    ⟨(hs₀_bin i j).nonneg, (hs₀_bin i j).le_one⟩
  have hpen₀ : net.penaltySum (ofOffloadVec s₀) = 0 :=
    (net.penaltySum_eq_zero_iff_isBinary hs₀).mpr hs₀_bin
  have hs₁ : ∀ i j, 0 ≤ ofOffloadVec s₁ i j ∧ ofOffloadVec s₁ i j ≤ 1 :=
    ((isContinuousRelaxFeasible_def net a _ _).mp hcr₁).2.2.2.2
  have hpen₁ : 0 ≤ lam * net.penaltySum (ofOffloadVec s₁) :=
    mul_nonneg hlam (net.penaltySum_nonneg hs₁)
  rw [partialLagrangian_apply, partialLagrangian_apply, hpen₀, mul_zero, add_zero] at hdesc
  linarith

end MecNetwork

/-! ### Refutation of Proposition 3 (`MCCFinalTMC_WithoutColor.tex`, line 1080) -/

/-- Scaled strictly positive 1-cell, 1-user, 1-subchannel `MecNetwork` (`B = 1`, `σ² = 1`,
`h = 1`, `h_{interf} = 1`, `L = 4`, `T = 1`, `m = 2`, `R_min = 4`, `p_max = 15`,
`R_max^{Proc} = 100`, `localPower = 16 * lf`) witnessing the refutation of Proposition 3. -/
noncomputable def prop3ScaledNet (η pc lf : ℝ) (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf) :
    MecNetwork where
  numCells := 1
  numUsers := fun _ ↦ 1
  numSubchannels := 1
  bandwidth := 1
  bandwidth_pos := one_pos
  noisePower := 1
  noisePower_pos := one_pos
  channelGain := fun _ _ _ ↦ 1
  channelGain_nonneg := fun _ _ _ ↦ zero_le_one
  interfGain := fun _ _ _ _ ↦ 1
  interfGain_nonneg := fun _ _ _ _ ↦ zero_le_one
  dataLength := fun _ _ ↦ 4
  dataLength_pos := fun _ _ ↦ by norm_num
  delayThreshold := fun _ _ ↦ 1
  delayThreshold_pos := fun _ _ ↦ one_pos
  localFactor := fun _ _ ↦ lf
  localFactor_nonneg := fun _ _ ↦ hlf
  powerExponent := 2
  powerExponent_nonneg := by norm_num
  ampEfficiency := η
  ampEfficiency_pos := hη
  circuitPower := pc
  circuitPower_nonneg := hpc
  maxTxPower := 15
  maxTxPower_nonneg := by norm_num
  maxProcRate := fun _ ↦ 100
  maxProcRate_nonneg := fun _ ↦ by norm_num

/-- Concrete strictly positive `MecNetwork` (`η = 1`, `pc = 0`, `lf = 1 / 2`, so `localPower = 8`)
refuting Proposition 3. -/
noncomputable def prop3CounterexampleNet : MecNetwork :=
  prop3ScaledNet 1 0 (1 / 2) one_pos le_rfl (by norm_num)

/-- Definitional characterization of `prop3CounterexampleNet`. -/
theorem prop3CounterexampleNet_def :
    prop3CounterexampleNet = prop3ScaledNet 1 0 (1 / 2) one_pos le_rfl (by norm_num) := by
  unfold prop3CounterexampleNet
  rfl

/-- All-ones binary OFDMA channel assignment on `prop3ScaledNet`. -/
noncomputable def prop3AllOneAlloc (net : MecNetwork) : net.ChannelAlloc :=
  fun _ _ _ ↦ 1

/-- Evaluation formula for `prop3AllOneAlloc`. -/
@[simp]
theorem prop3AllOneAlloc_apply (net : MecNetwork) (i : Fin net.numCells)
    (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) :
    prop3AllOneAlloc net i j n = 1 := by
  unfold prop3AllOneAlloc
  rfl

/-- Number of cells of `prop3ScaledNet`. -/
theorem prop3ScaledNet_numCells {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf) :
    (prop3ScaledNet η pc lf hη hpc hlf).numCells = 1 := by
  unfold prop3ScaledNet; rfl

/-- Number of users of `prop3ScaledNet`. -/
theorem prop3ScaledNet_numUsers {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (i : Fin (prop3ScaledNet η pc lf hη hpc hlf).numCells) :
    (prop3ScaledNet η pc lf hη hpc hlf).numUsers i = 1 := by
  unfold prop3ScaledNet; rfl

/-- Number of subchannels of `prop3ScaledNet`. -/
theorem prop3ScaledNet_numSubchannels {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf) :
    (prop3ScaledNet η pc lf hη hpc hlf).numSubchannels = 1 := by
  unfold prop3ScaledNet; rfl

private lemma sum_fin_one_p3 {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n = 1) (f : Fin n → M) :
    (∑ k : Fin n, f k) = f ⟨0, by omega⟩ := by
  subst hn; rw [Fin.sum_univ_one]; rfl

private lemma prop3Net_cell_unique {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (i i' : Fin (prop3ScaledNet η pc lf hη hpc hlf).numCells) : i = i' := by
  ext
  have := i.isLt
  have := i'.isLt
  have := prop3ScaledNet_numCells hη hpc hlf
  omega

private lemma prop3Net_user_unique {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (i : Fin (prop3ScaledNet η pc lf hη hpc hlf).numCells)
    (j j' : Fin ((prop3ScaledNet η pc lf hη hpc hlf).numUsers i)) : j = j' := by
  ext
  have := j.isLt
  have := j'.isLt
  have := prop3ScaledNet_numUsers hη hpc hlf i
  omega

private lemma prop3Net_subch_unique {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (n n' : Fin (prop3ScaledNet η pc lf hη hpc hlf).numSubchannels) : n = n' := by
  ext
  have := n.isLt
  have := n'.isLt
  have := prop3ScaledNet_numSubchannels hη hpc hlf
  omega

private lemma prop3ScaledNet_minNormRate {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (i : Fin (prop3ScaledNet η pc lf hη hpc hlf).numCells)
    (j : Fin ((prop3ScaledNet η pc lf hη hpc hlf).numUsers i)) :
    (prop3ScaledNet η pc lf hη hpc hlf).minNormRate i j = 4 := by
  rw [MecNetwork.minNormRate_apply]; unfold prop3ScaledNet; norm_num

private lemma prop3ScaledNet_localPower {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (i : Fin (prop3ScaledNet η pc lf hη hpc hlf).numCells)
    (j : Fin ((prop3ScaledNet η pc lf hη hpc hlf).numUsers i)) :
    (prop3ScaledNet η pc lf hη hpc hlf).localPower i j = 16 * lf := by
  rw [MecNetwork.localPower_apply]; unfold prop3ScaledNet; norm_num; ring

private lemma prop3ScaledNet_transInterference {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc)
    (hlf : 0 ≤ lf) (pTilde : (prop3ScaledNet η pc lf hη hpc hlf).PowerAlloc)
    (i : Fin (prop3ScaledNet η pc lf hη hpc hlf).numCells)
    (n : Fin (prop3ScaledNet η pc lf hη hpc hlf).numSubchannels) :
    (prop3ScaledNet η pc lf hη hpc hlf).transInterference
      (prop3AllOneAlloc (prop3ScaledNet η pc lf hη hpc hlf)) pTilde i n = 0 := by
  rw [MecNetwork.transInterference_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp [prop3Net_cell_unique hη hpc hlf k i]

private lemma prop3ScaledNet_userZ_eq {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (p : PowerVec (prop3ScaledNet η pc lf hη hpc hlf))
    (i : Fin (prop3ScaledNet η pc lf hη hpc hlf).numCells)
    (j : Fin ((prop3ScaledNet η pc lf hη hpc hlf).numUsers i))
    (n0 : Fin (prop3ScaledNet η pc lf hη hpc hlf).numSubchannels) :
    (prop3ScaledNet η pc lf hη hpc hlf).userZ
      (prop3AllOneAlloc (prop3ScaledNet η pc lf hη hpc hlf)) i j p =
      Real.logb 2 (p.ofLp ⟨i, j, n0⟩ + 1) := by
  let net := prop3ScaledNet η pc lf hη hpc hlf
  rw [MecNetwork.userZ_apply, sum_fin_one_p3 (prop3ScaledNet_numSubchannels hη hpc hlf)]
  have hn0 : (⟨0, by rw [prop3ScaledNet_numSubchannels]; decide⟩ : Fin net.numSubchannels) = n0 :=
    prop3Net_subch_unique hη hpc hlf _ n0
  rw [hn0, MecNetwork.zTerm_apply, prop3AllOneAlloc_apply, one_mul,
    prop3ScaledNet_transInterference]
  have hgain : net.channelGain i j n0 = 1 := by unfold net prop3ScaledNet; rfl
  have hnoise : net.noisePower = 1 := by unfold net prop3ScaledNet; rfl
  rw [hgain, hnoise, mul_one, add_zero]

private lemma prop3ScaledNet_userQ_eq {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (p : PowerVec (prop3ScaledNet η pc lf hη hpc hlf))
    (i : Fin (prop3ScaledNet η pc lf hη hpc hlf).numCells) :
    (prop3ScaledNet η pc lf hη hpc hlf).userQ
      (prop3AllOneAlloc (prop3ScaledNet η pc lf hη hpc hlf)) i p = 0 := by
  let net := prop3ScaledNet η pc lf hη hpc hlf
  rw [MecNetwork.userQ_apply, sum_fin_one_p3 (prop3ScaledNet_numSubchannels hη hpc hlf)]
  rw [MecNetwork.qTerm_apply, prop3ScaledNet_transInterference]
  have hnoise : net.noisePower = 1 := by unfold net prop3ScaledNet; rfl
  rw [hnoise, zero_add, Real.logb_one]

private lemma prop3ScaledNet_cellQ_eq {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (p : PowerVec (prop3ScaledNet η pc lf hη hpc hlf))
    (i : Fin (prop3ScaledNet η pc lf hη hpc hlf).numCells) :
    (prop3ScaledNet η pc lf hη hpc hlf).cellQ
      (prop3AllOneAlloc (prop3ScaledNet η pc lf hη hpc hlf)) i p = 0 := by
  rw [MecNetwork.cellQ_apply, sum_fin_one_p3 (prop3ScaledNet_numUsers hη hpc hlf i)]
  rw [← MecNetwork.userQ_apply]
  exact prop3ScaledNet_userQ_eq hη hpc hlf p i

private lemma prop3ScaledNet_userQTaylor_eq {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc)
    (hlf : 0 ≤ lf) (p₀ p : PowerVec (prop3ScaledNet η pc lf hη hpc hlf))
    (i : Fin (prop3ScaledNet η pc lf hη hpc hlf).numCells) :
    (prop3ScaledNet η pc lf hη hpc hlf).userQTaylor
      (prop3AllOneAlloc (prop3ScaledNet η pc lf hη hpc hlf)) i p₀ p = 0 := by
  rw [MecNetwork.userQTaylor_apply, prop3ScaledNet_userQ_eq, zero_add]
  have hq0 : ∀ n, (prop3ScaledNet η pc lf hη hpc hlf).qCoeffVec
      (prop3AllOneAlloc (prop3ScaledNet η pc lf hη hpc hlf)) i n = 0 := by
    intro n
    ext idx
    simp [prop3Net_cell_unique hη hpc hlf idx.1 i]
  have hgrad0 : (prop3ScaledNet η pc lf hη hpc hlf).userQGrad
      (prop3AllOneAlloc (prop3ScaledNet η pc lf hη hpc hlf)) i p₀ = 0 := by
    rw [MecNetwork.userQGrad_apply]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [MecNetwork.qTermGrad_apply, hq0 n, smul_zero]
  rw [hgrad0, inner_zero_left]

/-- Initial power vector `p₀ = 1` on `prop3ScaledNet`. -/
noncomputable def prop3InitPower (net : MecNetwork) : PowerVec net :=
  WithLp.toLp 2 (fun _ : net.PowerIdx ↦ 1)

/-- Definitional characterization of `prop3InitPower`. -/
theorem prop3InitPower_def (net : MecNetwork) :
    prop3InitPower net = WithLp.toLp 2 (fun _ : net.PowerIdx ↦ 1) := by
  unfold prop3InitPower
  rfl

/-- Coordinate evaluation of `prop3InitPower`. -/
@[simp]
theorem prop3InitPower_ofLp (net : MecNetwork) (idx : net.PowerIdx) :
    (prop3InitPower net).ofLp idx = 1 := by
  rw [prop3InitPower_def]

/-- Initial fractional offloading decision `s₀ = 1 / 4` on `prop3ScaledNet`. -/
noncomputable def prop3InitOffload (net : MecNetwork) : OffloadVec net :=
  WithLp.toLp 2 (fun _ : net.UserIdx ↦ 1 / 4)

/-- Definitional characterization of `prop3InitOffload`. -/
theorem prop3InitOffload_def (net : MecNetwork) :
    prop3InitOffload net = WithLp.toLp 2 (fun _ : net.UserIdx ↦ 1 / 4) := by
  unfold prop3InitOffload
  rfl

/-- Coordinate evaluation of `prop3InitOffload`. -/
@[simp]
theorem prop3InitOffload_ofLp (net : MecNetwork) (u : net.UserIdx) :
    (prop3InitOffload net).ofLp u = 1 / 4 := by
  rw [prop3InitOffload_def]

/-- `(prop3InitPower net, prop3InitOffload net)` is continuous-relaxation feasible on
`prop3ScaledNet`. -/
theorem prop3ScaledNet_init_feasible {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf) :
    let net := prop3ScaledNet η pc lf hη hpc hlf
    net.IsContinuousRelaxFeasible (prop3AllOneAlloc net) (ofPowerVec (prop3InitPower net))
      (ofOffloadVec (prop3InitOffload net)) := by
  intro net
  have ha_bin : ∀ i j n, IsBinary (prop3AllOneAlloc net i j n) := fun _ _ _ ↦ isBinary_one
  rw [net.isContinuousRelaxFeasible_iff_dc ha_bin]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_nonnegPowerCone_iff]
    intro idx
    simp
  · intro i j
    rw [sum_fin_one_p3 (prop3ScaledNet_numSubchannels hη hpc hlf)]
    have hmax : net.maxTxPower = 15 := by unfold net prop3ScaledNet; rfl
    simp [hmax]
    norm_num
  · intro i j
    have n0 : Fin net.numSubchannels := ⟨0, by rw [prop3ScaledNet_numSubchannels]; decide⟩
    rw [prop3ScaledNet_userZ_eq hη hpc hlf _ i j n0, prop3ScaledNet_userQ_eq, sub_zero,
      prop3ScaledNet_minNormRate]
    simp only [prop3InitPower_ofLp, prop3InitOffload_ofLp]
    norm_num [show (2 : ℝ) = 2 ^ (1 : ℕ) by norm_num, Real.logb_pow]
  · intro i
    have hmax : net.maxProcRate i = 100 := by unfold net prop3ScaledNet; rfl
    have hcZ : net.cellZ (prop3AllOneAlloc net) i (prop3InitPower net) = 1 := by
      rw [MecNetwork.cellZ_apply, sum_fin_one_p3 (prop3ScaledNet_numUsers hη hpc hlf i)]
      have n0 : Fin net.numSubchannels := ⟨0, by rw [prop3ScaledNet_numSubchannels]; decide⟩
      rw [← MecNetwork.userZ_apply, prop3ScaledNet_userZ_eq hη hpc hlf _ i _ n0]
      simp only [prop3InitPower_ofLp]
      norm_num [show (2 : ℝ) = 2 ^ (1 : ℕ) by norm_num, Real.logb_pow]
    rw [prop3ScaledNet_cellQ_eq, hcZ, hmax]
    norm_num
  · rw [mem_offloadBox_iff]
    intro u
    simp only [prop3InitOffload_ofLp]
    constructor <;> norm_num

private lemma prop3ScaledNet_cellZ_eq {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (p : PowerVec (prop3ScaledNet η pc lf hη hpc hlf))
    (i : Fin (prop3ScaledNet η pc lf hη hpc hlf).numCells)
    (j : Fin ((prop3ScaledNet η pc lf hη hpc hlf).numUsers i))
    (n0 : Fin (prop3ScaledNet η pc lf hη hpc hlf).numSubchannels) :
    (prop3ScaledNet η pc lf hη hpc hlf).cellZ
      (prop3AllOneAlloc (prop3ScaledNet η pc lf hη hpc hlf)) i p =
      Real.logb 2 (p.ofLp ⟨i, j, n0⟩ + 1) := by
  let net := prop3ScaledNet η pc lf hη hpc hlf
  rw [MecNetwork.cellZ_apply, sum_fin_one_p3 (prop3ScaledNet_numUsers hη hpc hlf i)]
  have hj : (⟨0, by rw [prop3ScaledNet_numUsers]; decide⟩ : Fin (net.numUsers i)) = j :=
    prop3Net_user_unique hη hpc hlf i _ j
  rw [hj, ← MecNetwork.userZ_apply]
  exact prop3ScaledNet_userZ_eq hη hpc hlf p i j n0

private lemma prop3ScaledNet_cellZTaylor_zero_le {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc)
    (hlf : 0 ≤ lf) (i : Fin (prop3ScaledNet η pc lf hη hpc hlf).numCells) :
    (prop3ScaledNet η pc lf hη hpc hlf).cellZTaylor
      (prop3AllOneAlloc (prop3ScaledNet η pc lf hη hpc hlf)) i
      (prop3InitPower (prop3ScaledNet η pc lf hη hpc hlf)) 0 ≤ 1 := by
  let net := prop3ScaledNet η pc lf hη hpc hlf
  have hnc : net.numCells = 1 := prop3ScaledNet_numCells hη hpc hlf
  have hnu : net.numUsers i = 1 := prop3ScaledNet_numUsers hη hpc hlf i
  have hns : net.numSubchannels = 1 := prop3ScaledNet_numSubchannels hη hpc hlf
  let u0 : Fin (net.numUsers i) := ⟨0, by omega⟩
  let n0 : Fin net.numSubchannels := ⟨0, by omega⟩
  let idx0 : net.PowerIdx := ⟨i, u0, n0⟩
  have huniq : ∀ idx : net.PowerIdx, idx = idx0 := fun ⟨i', j', n'⟩ ↦ by
    have hi : i' = i := prop3Net_cell_unique hη hpc hlf i' i
    subst hi
    have hj : j' = u0 := prop3Net_user_unique hη hpc hlf i' j' u0
    have hn : n' = n0 := prop3Net_subch_unique hη hpc hlf n' n0
    subst hj; subst hn; rfl
  have hcZ : net.cellZ (prop3AllOneAlloc net) i (prop3InitPower net) = 1 := by
    rw [prop3ScaledNet_cellZ_eq hη hpc hlf _ i u0 n0]
    simp only [prop3InitPower_ofLp]
    norm_num [show (2 : ℝ) = 2 ^ (1 : ℕ) by norm_num, Real.logb_pow]
  have hgrad_pos : 0 ≤ (net.cellZGrad (prop3AllOneAlloc net) i (prop3InitPower net)).ofLp idx0 := by
    rw [MecNetwork.cellZGrad_apply, sum_fin_one_p3 hnu, sum_fin_one_p3 hns,
      MecNetwork.zTermGrad_apply]
    have hden_pos : 0 < Real.log 2 * (prop3AllOneAlloc net i ⟨0, by omega⟩ ⟨0, by omega⟩ *
        (prop3InitPower net).ofLp ⟨i, ⟨0, by omega⟩, ⟨0, by omega⟩⟩ *
          net.channelGain i ⟨0, by omega⟩ ⟨0, by omega⟩ +
        net.transInterference (prop3AllOneAlloc net) (ofPowerVec (prop3InitPower net)) i
          ⟨0, by omega⟩ + net.noisePower) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hgain : net.channelGain i ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
        unfold net prop3ScaledNet; rfl
      have hnoise : net.noisePower = 1 := by unfold net prop3ScaledNet; rfl
      rw [prop3ScaledNet_transInterference, prop3AllOneAlloc_apply, hgain, hnoise,
        prop3InitPower_ofLp]
      positivity
    have hcoeff_nonneg : 0 ≤ (net.zCoeffVec (prop3AllOneAlloc net) i ⟨0, by omega⟩
        ⟨0, by omega⟩).ofLp idx0 := by
      rw [MecNetwork.zCoeffVec_def]
      have hq0 : net.qCoeffVec (prop3AllOneAlloc net) i ⟨0, by omega⟩ = 0 := by
        ext idx
        simp [prop3Net_cell_unique hη hpc hlf idx.1 i]
      rw [hq0, add_zero]
      have hgain : net.channelGain i ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
        unfold net prop3ScaledNet; rfl
      simp [hgain]
      split_ifs <;> norm_num
    change 0 ≤ (_ * (net.zCoeffVec _ _ _ _).ofLp idx0)
    exact mul_nonneg (inv_nonneg.mpr hden_pos.le) hcoeff_nonneg
  rw [MecNetwork.cellZTaylor_apply, hcZ, PiLp.inner_apply]
  change 1 + ∑ idx : net.PowerIdx,
      inner ℝ ((net.cellZGrad (prop3AllOneAlloc net) i (prop3InitPower net)).ofLp idx)
        ((0 - prop3InitPower net).ofLp idx) ≤ 1
  have hinner : ∑ idx : net.PowerIdx,
      inner ℝ ((net.cellZGrad (prop3AllOneAlloc net) i (prop3InitPower net)).ofLp idx)
        ((0 - prop3InitPower net).ofLp idx) ≤ 0 := by
    rw [Fintype.sum_eq_single idx0 (fun idx hne ↦ absurd (huniq idx) hne)]
    simp only [RCLike.inner_apply, conj_trivial]
    have hval : (0 - prop3InitPower net).ofLp idx0 = -1 := by
      rw [PiLp.sub_apply, PiLp.zero_apply, prop3InitPower_ofLp]
      norm_num
    rw [hval]
    linarith [mul_nonneg hgrad_pos zero_le_one]
  linarith

/-- `(0, 0)` is feasible for the linearized J-PAD subproblem `\eqref{DC_joint_final_problem}`
centered at `(prop3InitPower net, prop3InitOffload net)` on `prop3ScaledNet`. -/
theorem prop3ScaledNet_zero_taylorFeasible {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc)
    (hlf : 0 ≤ lf) :
    let net := prop3ScaledNet η pc lf hη hpc hlf
    net.IsDCTaylorFeasible (prop3AllOneAlloc net) (prop3InitPower net) 0 0 := by
  intro net
  rw [MecNetwork.isDCTaylorFeasible_def]
  refine ⟨zero_mem_nonnegPowerCone net, ?_, ?_, ?_, ?_⟩
  · intro i j; simp
  · intro i j
    have n0 : Fin net.numSubchannels := ⟨0, by rw [prop3ScaledNet_numSubchannels]; decide⟩
    rw [prop3ScaledNet_userZ_eq hη hpc hlf _ i j n0, prop3ScaledNet_userQTaylor_eq]
    simp
  · intro i
    have hmax : net.maxProcRate i = 100 := by unfold net prop3ScaledNet; rfl
    rw [prop3ScaledNet_cellQ_eq, zero_sub, hmax]
    linarith [prop3ScaledNet_cellZTaylor_zero_le hη hpc hlf i]
  · rw [mem_offloadBox_iff]
    intro u
    simp

private lemma prop3ScaledNet_sum_cell_user {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc)
    (hlf : 0 ≤ lf)
    (f : (i : Fin (prop3ScaledNet η pc lf hη hpc hlf).numCells) →
      Fin ((prop3ScaledNet η pc lf hη hpc hlf).numUsers i) → ℝ) :
    let net := prop3ScaledNet η pc lf hη hpc hlf
    let i0 : Fin net.numCells := ⟨0, by rw [prop3ScaledNet_numCells]; decide⟩
    let j0 : Fin (net.numUsers i0) := ⟨0, by rw [prop3ScaledNet_numUsers]; decide⟩
    (∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i), f i j) = f i0 j0 := by
  intro net i0 j0
  rw [sum_fin_one_p3 (prop3ScaledNet_numCells hη hpc hlf)]
  have hi : (⟨0, by rw [prop3ScaledNet_numCells]; decide⟩ : Fin net.numCells) = i0 := rfl
  rw [hi, sum_fin_one_p3 (prop3ScaledNet_numUsers hη hpc hlf i0)]

private lemma prop3ScaledNet_sum_subch {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc)
    (hlf : 0 ≤ lf) (f : Fin (prop3ScaledNet η pc lf hη hpc hlf).numSubchannels → ℝ) :
    let net := prop3ScaledNet η pc lf hη hpc hlf
    let n0 : Fin net.numSubchannels := ⟨0, by rw [prop3ScaledNet_numSubchannels]; decide⟩
    (∑ n : Fin net.numSubchannels, f n) = f n0 := by
  intro net n0
  rw [sum_fin_one_p3 (prop3ScaledNet_numSubchannels hη hpc hlf)]

private lemma prop3ScaledNet_dcTaylorObj_diff {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc)
    (hlf : 0 ≤ lf) (lam : ℝ) (p : PowerVec (prop3ScaledNet η pc lf hη hpc hlf))
    (s : OffloadVec (prop3ScaledNet η pc lf hη hpc hlf)) :
    let net := prop3ScaledNet η pc lf hη hpc hlf
    let i0 : Fin net.numCells := ⟨0, by rw [prop3ScaledNet_numCells]; decide⟩
    let j0 : Fin (net.numUsers i0) := ⟨0, by rw [prop3ScaledNet_numUsers]; decide⟩
    let n0 : Fin net.numSubchannels := ⟨0, by rw [prop3ScaledNet_numSubchannels]; decide⟩
    net.dcTaylorObj (prop3AllOneAlloc net) lam (prop3InitOffload net) (p, s) -
      net.dcTaylorObj (prop3AllOneAlloc net) lam (prop3InitOffload net) (0, 0) =
      p.ofLp ⟨i0, j0, n0⟩ + (lam / 2 - 16 * lf) * s.ofLp ⟨i0, j0⟩ := by
  intro net i0 j0 n0
  have hp_sum : ∀ q : PowerVec net,
      (∑ idx : net.PowerIdx, prop3AllOneAlloc net idx.1 idx.2.1 idx.2.2 * q.ofLp idx) =
        q.ofLp ⟨i0, j0, n0⟩ := by
    intro q
    rw [Fintype.sum_sigma]
    simp_rw [Fintype.sum_prod_type]
    rw [prop3ScaledNet_sum_cell_user hη hpc hlf, prop3ScaledNet_sum_subch hη hpc hlf,
      prop3AllOneAlloc_apply, one_mul]
  have hu_sum : ∀ (f : net.UserIdx → ℝ),
      (∑ u : net.UserIdx, f u) = f ⟨i0, j0⟩ := by
    intro f
    rw [Fintype.sum_sigma, prop3ScaledNet_sum_cell_user hη hpc hlf (fun i j ↦ f ⟨i, j⟩)]
  rw [MecNetwork.dcTaylorObj_apply, MecNetwork.dcTaylorObj_apply,
    MecNetwork.dcF1_apply, MecNetwork.dcF1_apply,
    MecNetwork.dcF2Taylor_apply, MecNetwork.dcF2Taylor_apply,
    hp_sum p, hp_sum 0, hu_sum, hu_sum, prop3ScaledNet_localPower,
    PiLp.inner_apply, PiLp.inner_apply, hu_sum, hu_sum]
  simp only [PiLp.zero_apply, RCLike.inner_apply, conj_trivial, MecNetwork.dcF2Grad_apply,
    PiLp.sub_apply, prop3InitOffload_ofLp]
  ring

/-- On `prop3ScaledNet`, for every `λ ≥ 32 * lf`, `(0, 0)` is the unique global minimizer of
`\eqref{DC_joint_final_problem}` centered at `(prop3InitPower net, prop3InitOffload net)`. -/
theorem prop3ScaledNet_zero_unique_min {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    {lam : ℝ} (hlam : 32 * lf ≤ lam) {p : PowerVec (prop3ScaledNet η pc lf hη hpc hlf)}
    {s : OffloadVec (prop3ScaledNet η pc lf hη hpc hlf)}
    (hfeas : (prop3ScaledNet η pc lf hη hpc hlf).IsDCTaylorFeasible
      (prop3AllOneAlloc (prop3ScaledNet η pc lf hη hpc hlf))
      (prop3InitPower (prop3ScaledNet η pc lf hη hpc hlf)) p s) :
    (prop3ScaledNet η pc lf hη hpc hlf).dcTaylorObj
        (prop3AllOneAlloc (prop3ScaledNet η pc lf hη hpc hlf)) lam
        (prop3InitOffload (prop3ScaledNet η pc lf hη hpc hlf)) (0, 0) ≤
      (prop3ScaledNet η pc lf hη hpc hlf).dcTaylorObj
        (prop3AllOneAlloc (prop3ScaledNet η pc lf hη hpc hlf)) lam
        (prop3InitOffload (prop3ScaledNet η pc lf hη hpc hlf)) (p, s) ∧
      ((prop3ScaledNet η pc lf hη hpc hlf).dcTaylorObj
          (prop3AllOneAlloc (prop3ScaledNet η pc lf hη hpc hlf)) lam
          (prop3InitOffload (prop3ScaledNet η pc lf hη hpc hlf)) (p, s) ≤
        (prop3ScaledNet η pc lf hη hpc hlf).dcTaylorObj
          (prop3AllOneAlloc (prop3ScaledNet η pc lf hη hpc hlf)) lam
          (prop3InitOffload (prop3ScaledNet η pc lf hη hpc hlf)) (0, 0) →
        p = 0 ∧ s = 0) := by
  let net := prop3ScaledNet η pc lf hη hpc hlf
  let i0 : Fin net.numCells := ⟨0, by rw [prop3ScaledNet_numCells]; decide⟩
  let j0 : Fin (net.numUsers i0) := ⟨0, by rw [prop3ScaledNet_numUsers]; decide⟩
  let n0 : Fin net.numSubchannels := ⟨0, by rw [prop3ScaledNet_numSubchannels]; decide⟩
  have hdiff := prop3ScaledNet_dcTaylorObj_diff hη hpc hlf lam p s
  rw [MecNetwork.isDCTaylorFeasible_def] at hfeas
  rcases hfeas with ⟨hp_cone, _, hc2, _, hs_box⟩
  rw [mem_nonnegPowerCone_iff] at hp_cone
  rw [mem_offloadBox_iff] at hs_box
  have hp0 : 0 ≤ p.ofLp ⟨i0, j0, n0⟩ := hp_cone ⟨i0, j0, n0⟩
  have hs0 : 0 ≤ s.ofLp ⟨i0, j0⟩ := (hs_box ⟨i0, j0⟩).1
  have hcoeff : 0 ≤ lam / 2 - 16 * lf := by linarith
  have hge0 : 0 ≤ p.ofLp ⟨i0, j0, n0⟩ + (lam / 2 - 16 * lf) * s.ofLp ⟨i0, j0⟩ :=
    add_nonneg hp0 (mul_nonneg hcoeff hs0)
  refine ⟨by linarith, fun hle ↦ ?_⟩
  have heq0 : p.ofLp ⟨i0, j0, n0⟩ + (lam / 2 - 16 * lf) * s.ofLp ⟨i0, j0⟩ = 0 := by linarith
  have hp_eq0 : p.ofLp ⟨i0, j0, n0⟩ = 0 := by
    have hmul : 0 ≤ (lam / 2 - 16 * lf) * s.ofLp ⟨i0, j0⟩ := mul_nonneg hcoeff hs0
    linarith
  have hc20 := hc2 i0 j0
  rw [prop3ScaledNet_userZ_eq hη hpc hlf p i0 j0 n0, hp_eq0, zero_add, Real.logb_one,
    prop3ScaledNet_userQTaylor_eq, sub_zero, prop3ScaledNet_minNormRate] at hc20
  have hs_eq0 : s.ofLp ⟨i0, j0⟩ = 0 := by linarith
  constructor
  · ext ⟨i', j', n'⟩
    have hi : i' = i0 := prop3Net_cell_unique hη hpc hlf i' i0
    subst hi
    have hj : j' = j0 := prop3Net_user_unique hη hpc hlf i0 j' j0
    have hn : n' = n0 := prop3Net_subch_unique hη hpc hlf n' n0
    subst hj; subst hn
    simpa using hp_eq0
  · ext ⟨i', j'⟩
    have hi : i' = i0 := prop3Net_cell_unique hη hpc hlf i' i0
    subst hi
    have hj : j' = j0 := prop3Net_user_unique hη hpc hlf i0 j' j0
    subst hj
    simpa using hs_eq0

private lemma prop3ScaledNet_simplePower_eval {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc)
    (hlf : 0 ≤ lf) (p : PowerVec (prop3ScaledNet η pc lf hη hpc hlf))
    (s : OffloadVec (prop3ScaledNet η pc lf hη hpc hlf)) :
    let net := prop3ScaledNet η pc lf hη hpc hlf
    let i0 : Fin net.numCells := ⟨0, by rw [prop3ScaledNet_numCells]; decide⟩
    let j0 : Fin (net.numUsers i0) := ⟨0, by rw [prop3ScaledNet_numUsers]; decide⟩
    let n0 : Fin net.numSubchannels := ⟨0, by rw [prop3ScaledNet_numSubchannels]; decide⟩
    net.simpleTotalPower (prop3AllOneAlloc net) (ofPowerVec p) (ofOffloadVec s) =
      p.ofLp ⟨i0, j0, n0⟩ + (1 - s.ofLp ⟨i0, j0⟩) * (16 * lf) := by
  intro net i0 j0 n0
  rw [MecNetwork.simpleTotalPower_apply,
    prop3ScaledNet_sum_cell_user hη hpc hlf,
    prop3ScaledNet_sum_cell_user hη hpc hlf,
    prop3ScaledNet_sum_subch hη hpc hlf,
    prop3AllOneAlloc_apply, one_mul, ofPowerVec_apply, ofOffloadVec_apply,
    prop3ScaledNet_localPower]

private lemma prop3ScaledNet_reformPower_eval {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc)
    (hlf : 0 ≤ lf) (p : PowerVec (prop3ScaledNet η pc lf hη hpc hlf))
    (s : OffloadVec (prop3ScaledNet η pc lf hη hpc hlf)) :
    let net := prop3ScaledNet η pc lf hη hpc hlf
    let i0 : Fin net.numCells := ⟨0, by rw [prop3ScaledNet_numCells]; decide⟩
    let j0 : Fin (net.numUsers i0) := ⟨0, by rw [prop3ScaledNet_numUsers]; decide⟩
    let n0 : Fin net.numSubchannels := ⟨0, by rw [prop3ScaledNet_numSubchannels]; decide⟩
    net.reformTotalPower (prop3AllOneAlloc net) (ofPowerVec p) (ofOffloadVec s) =
      s.ofLp ⟨i0, j0⟩ * pc + (1 / η) * p.ofLp ⟨i0, j0, n0⟩ +
        (1 - s.ofLp ⟨i0, j0⟩) * (16 * lf) := by
  intro net i0 j0 n0
  rw [MecNetwork.reformTotalPower_apply,
    prop3ScaledNet_sum_cell_user hη hpc hlf,
    prop3ScaledNet_sum_cell_user hη hpc hlf,
    prop3ScaledNet_sum_subch hη hpc hlf,
    prop3AllOneAlloc_apply, one_mul, ofPowerVec_apply, ofOffloadVec_apply,
    prop3ScaledNet_localPower]
  have hη_eq : net.ampEfficiency = η := by unfold net prop3ScaledNet; rfl
  have hpc_eq : net.circuitPower = pc := by unfold net prop3ScaledNet; rfl
  rw [hη_eq, hpc_eq]

/-- **Refutation of Proposition 3 (`MCCFinalTMC_WithoutColor.tex:1080`, Appendix B
line 1595)**: on the concrete strictly positive network `prop3CounterexampleNet` with binary
OFDMA assignment `prop3AllOneAlloc`, `(p₀, s₀) = (prop3InitPower net, prop3InitOffload net)` is
feasible for `\eqref{main_format_2}` / `\eqref{DC_joint_main_problem}` (`simpleTotalPower = 7`),
`(0, 0)` is the unique global minimizer of the linearized D.C. subproblem
`\eqref{DC_joint_final_problem}` for every penalty parameter `λ ≥ 16`, and EVERY D.C.
subproblem minimizer `(p₁, s₁)` equals `(0, 0)`, strictly **increasing** total power from `7` to
`8` (`simpleTotalPower a p₀ s₀ < simpleTotalPower a p₁ s₁`). -/
theorem prop3_dc_total_power_not_decreasing :
    let net := prop3CounterexampleNet
    let a := prop3AllOneAlloc net
    let p₀ := prop3InitPower net
    let s₀ := prop3InitOffload net
    (∀ i j n, 0 < net.channelGain i j n) ∧
    (∀ k m i n, 0 < net.interfGain k m i n) ∧
    (∀ i j n, IsBinary (a i j n)) ∧
    (∀ i n, ∑ j : Fin (net.numUsers i), a i j n ≤ 1) ∧
    net.IsContinuousRelaxFeasible a (ofPowerVec p₀) (ofOffloadVec s₀) ∧
    net.IsDCTaylorFeasible a p₀ 0 0 ∧
    (∀ lam : ℝ, 16 ≤ lam →
      (∀ p s, net.IsDCTaylorFeasible a p₀ p s →
        net.dcTaylorObj a lam s₀ (0, 0) ≤ net.dcTaylorObj a lam s₀ (p, s)) ∧
      ∀ p₁ s₁,
        net.IsDCTaylorFeasible a p₀ p₁ s₁ →
        (∀ p s, net.IsDCTaylorFeasible a p₀ p s →
          net.dcTaylorObj a lam s₀ (p₁, s₁) ≤ net.dcTaylorObj a lam s₀ (p, s)) →
        p₁ = 0 ∧ s₁ = 0 ∧
          net.simpleTotalPower a (ofPowerVec p₀) (ofOffloadVec s₀) = 7 ∧
          net.simpleTotalPower a (ofPowerVec p₁) (ofOffloadVec s₁) = 8 ∧
          net.simpleTotalPower a (ofPowerVec p₀) (ofOffloadVec s₀) <
            net.simpleTotalPower a (ofPowerVec p₁) (ofOffloadVec s₁)) := by
  intro net a p₀ s₀
  refine ⟨fun _ _ _ ↦ by unfold net prop3CounterexampleNet prop3ScaledNet; norm_num,
    fun _ _ _ _ ↦ by unfold net prop3CounterexampleNet prop3ScaledNet; norm_num,
    fun _ _ _ ↦ isBinary_one, ?_, ?_, ?_, ?_⟩
  · intro i n
    have hnu : net.numUsers i = 1 := by
      dsimp only [net]
      unfold prop3CounterexampleNet prop3ScaledNet
      rfl
    rw [sum_fin_one_p3 hnu]
    exact le_of_eq (prop3AllOneAlloc_apply net i _ n)
  · exact prop3ScaledNet_init_feasible one_pos le_rfl (by norm_num)
  · exact prop3ScaledNet_zero_taylorFeasible one_pos le_rfl (by norm_num)
  · intro lam hlam
    have hlam' : 32 * (1 / 2 : ℝ) ≤ lam := by linarith
    refine ⟨fun p s hfeas ↦ ?_, fun p₁ s₁ hfeas₁ hmin₁ ↦ ?_⟩
    · exact (prop3ScaledNet_zero_unique_min one_pos le_rfl (by norm_num) hlam' hfeas).1
    · have hle := hmin₁ 0 0 (prop3ScaledNet_zero_taylorFeasible one_pos le_rfl (by norm_num))
      obtain ⟨hp1, hs1⟩ :=
        (prop3ScaledNet_zero_unique_min one_pos le_rfl (by norm_num) hlam' hfeas₁).2 hle
      have hp0_val : net.simpleTotalPower a (ofPowerVec p₀) (ofOffloadVec s₀) = 7 := by
        dsimp only [net, a, p₀, s₀, prop3CounterexampleNet]
        rw [prop3ScaledNet_simplePower_eval one_pos le_rfl (by norm_num)]
        simp only [prop3InitPower_ofLp, prop3InitOffload_ofLp]
        norm_num
      have hp1_val : net.simpleTotalPower a (ofPowerVec p₁) (ofOffloadVec s₁) = 8 := by
        subst hp1; subst hs1
        dsimp only [net, a, prop3CounterexampleNet]
        rw [prop3ScaledNet_simplePower_eval one_pos le_rfl (by norm_num)]
        norm_num
      exact ⟨hp1, hs1, hp0_val, hp1_val, by linarith⟩

/-- **Refutation of Proposition 3 for full power `reformTotalPower` with arbitrary `η > 0`
and `p_c ≥ 0`**: setting `lf = 1 + pc / 16 + 1 / (4 * η)` makes `localPower = 16 + pc + 4 / η`,
so starting from `(p₀, s₀) = (1, 1/4)`, for every `λ ≥ 32 * lf`, the unique D.C. subproblem
minimizer is `(0, 0)`, strictly **increasing** `reformTotalPower` by `4` (`12 + pc + 4 / η <
16 + pc + 4 / η`). -/
theorem prop3_dc_reformTotalPower_not_decreasing (η pc : ℝ) (hη : 0 < η) (hpc : 0 ≤ pc) :
    let lf : ℝ := 1 + pc / 16 + 1 / (4 * η)
    let net := prop3ScaledNet η pc lf hη hpc (by positivity)
    let a := prop3AllOneAlloc net
    let p₀ := prop3InitPower net
    let s₀ := prop3InitOffload net
    net.IsContinuousRelaxFeasible a (ofPowerVec p₀) (ofOffloadVec s₀) ∧
    ∀ lam : ℝ, 32 * lf ≤ lam →
      ∀ p₁ s₁,
        net.IsDCTaylorFeasible a p₀ p₁ s₁ →
        (∀ p s, net.IsDCTaylorFeasible a p₀ p s →
          net.dcTaylorObj a lam s₀ (p₁, s₁) ≤ net.dcTaylorObj a lam s₀ (p, s)) →
        p₁ = 0 ∧ s₁ = 0 ∧
          net.reformTotalPower a (ofPowerVec p₀) (ofOffloadVec s₀) <
            net.reformTotalPower a (ofPowerVec p₁) (ofOffloadVec s₁) := by
  intro lf net a p₀ s₀
  have hlf : 0 ≤ lf := by positivity
  refine ⟨prop3ScaledNet_init_feasible hη hpc hlf, fun lam hlam p₁ s₁ hfeas₁ hmin₁ ↦ ?_⟩
  have hle := hmin₁ 0 0 (prop3ScaledNet_zero_taylorFeasible hη hpc hlf)
  obtain ⟨hp1, hs1⟩ := (prop3ScaledNet_zero_unique_min hη hpc hlf hlam hfeas₁).2 hle
  have hp0_val : net.reformTotalPower a (ofPowerVec p₀) (ofOffloadVec s₀) = 12 + pc + 4 / η := by
    rw [prop3ScaledNet_reformPower_eval hη hpc hlf]
    simp only [p₀, s₀, prop3InitPower_ofLp, prop3InitOffload_ofLp, lf]
    field_simp; ring
  have hp1_val : net.reformTotalPower a (ofPowerVec p₁) (ofOffloadVec s₁) = 16 + pc + 4 / η := by
    rw [hp1, hs1, prop3ScaledNet_reformPower_eval hη hpc hlf]
    simp only [PiLp.zero_apply, lf]
    field_simp; ring
  exact ⟨hp1, hs1, by linarith⟩

end Papers.arxiv_1711_03771

end
