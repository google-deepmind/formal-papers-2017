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

public import Papers.arxiv_1711_03771.PenaltyReformulation
public import PaperLib.Optimization.NonlinearProgramming.QuadraticTransform
public import PaperLib.Optimization.NonsmoothOptimization.DifferenceOfConvex
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Difference-of-Convex (DC) Decomposition for J-PAD

Formalizes the difference-of-convex (DC) decomposition of the penalized partial Lagrangian
objective and the rate constraints `C2`–`C3` on canonical finite-dimensional Euclidean spaces from
Section IV-B.1 (`MCCFinalTMC_WithoutColor.tex`, lines 1025–1044) of Masoudi and Cavdar
(`arXiv:1711.03771v2`).

## Main declarations

- `Papers.arxiv_1711_03771.PowerVec`, `Papers.arxiv_1711_03771.OffloadVec`,
  `Papers.arxiv_1711_03771.toPowerVec`, `Papers.arxiv_1711_03771.ofPowerVec`,
  `Papers.arxiv_1711_03771.toOffloadVec`, `Papers.arxiv_1711_03771.ofOffloadVec`,
  `Papers.arxiv_1711_03771.nonnegPowerCone`, `Papers.arxiv_1711_03771.offloadBox`:
  Canonical Euclidean vector spaces `EuclideanSpace ℝ net.PowerIdx` and
  `EuclideanSpace ℝ net.UserIdx`, coordinate conversions, nonnegative power cone, and continuous
  offloading box `[0, 1]^{UserIdx}`.
- `Papers.arxiv_1711_03771.MecNetwork.dcF1`,
  `Papers.arxiv_1711_03771.MecNetwork.dcF2`,
  `Papers.arxiv_1711_03771.MecNetwork.dcF1_sub_dcF2_eq_partialLagrangian`,
  `Papers.arxiv_1711_03771.MecNetwork.convexOn_dcF1`,
  `Papers.arxiv_1711_03771.MecNetwork.convexOn_dcF2`,
  `Papers.arxiv_1711_03771.MecNetwork.isDC_partialLagrangian`: DC decomposition `f₁ - f₂` of the
  partial Lagrangian objective and its certification as `NonsmoothOptimization.IsDC`.
- `Papers.arxiv_1711_03771.MecNetwork.zTerm`, `Papers.arxiv_1711_03771.MecNetwork.qTerm`,
  `Papers.arxiv_1711_03771.MecNetwork.userZ`, `Papers.arxiv_1711_03771.MecNetwork.userQ`,
  `Papers.arxiv_1711_03771.MecNetwork.cellZ`, `Papers.arxiv_1711_03771.MecNetwork.cellQ`,
  `Papers.arxiv_1711_03771.MecNetwork.concaveOn_zTerm`,
  `Papers.arxiv_1711_03771.MecNetwork.concaveOn_qTerm`,
  `Papers.arxiv_1711_03771.MecNetwork.concaveOn_userZ`,
  `Papers.arxiv_1711_03771.MecNetwork.concaveOn_userQ`,
  `Papers.arxiv_1711_03771.MecNetwork.concaveOn_cellZ`,
  `Papers.arxiv_1711_03771.MecNetwork.concaveOn_cellQ`: Log-affine concave rate terms deduced
  from `Optimization.concaveOn_log_one_add_affine`.
- `Papers.arxiv_1711_03771.MecNetwork.zTerm_sub_qTerm_eq`,
  `Papers.arxiv_1711_03771.MecNetwork.userZ_sub_userQ_eq`,
  `Papers.arxiv_1711_03771.MecNetwork.cellQ_sub_cellZ_eq`,
  `Papers.arxiv_1711_03771.MecNetwork.isContinuousRelaxFeasible_iff_dc`: Equivalence between the
  continuous-relaxation rate constraints `C2`–`C3` and difference-of-concave inequalities.

## Source correspondence

- `MCCFinalTMC_WithoutColor.tex` Section IV-B.1 (lines 1025–1044):
  - Line 1025 (`f_1`, `f_2`): `MecNetwork.dcF1`, `MecNetwork.dcF2`,
    `MecNetwork.dcF1_sub_dcF2_eq_partialLagrangian`, `MecNetwork.convexOn_dcF1`,
    `MecNetwork.convexOn_dcF2`, `MecNetwork.isDC_partialLagrangian`.
  - Eqs. `\eqref{z_ijn}`–`\eqref{q_ijn}` (lines 1026–1034): `MecNetwork.zTerm`,
    `MecNetwork.qTerm`, `MecNetwork.concaveOn_zTerm`, `MecNetwork.concaveOn_qTerm`.
  - Lines 1036–1044 (`C2`, `C3`, `Z_{i,j}`, `Q_{i,j}`, `Z_i`, `Q_i`): `MecNetwork.userZ`,
    `MecNetwork.userQ`, `MecNetwork.cellZ`, `MecNetwork.cellQ`, `MecNetwork.concaveOn_userZ`,
    `MecNetwork.concaveOn_userQ`, `MecNetwork.concaveOn_cellZ`, `MecNetwork.concaveOn_cellQ`,
    `MecNetwork.zTerm_sub_qTerm_eq`, `MecNetwork.userZ_sub_userQ_eq`,
    `MecNetwork.cellQ_sub_cellZ_eq`, `MecNetwork.isContinuousRelaxFeasible_iff_dc`.

## Formalization Notes

- As in `PenaltyReformulation.lean`, `\tilde{I}_i^{(n)}` and `\eqref{z_ijn}`–`\eqref{q_ijn}`
  (lines 1025–1034) write `F_i` instead of `F_k` in the inner interference sum and omit the
  fixed sub-channel assignment `a_{i,j,n}`; `zTerm` and `qTerm` include `a_{i,j,n}` and use
  `MecNetwork.transInterference`, summing over `Fin (net.numUsers k)`.
-/

public section

namespace Papers.arxiv_1711_03771

open Optimization (IsBinary isBinary_iff isBinary_zero isBinary_one)

/-! ### Canonical Euclidean Vector Spaces and Constraint Sets -/

/-- Canonical finite-dimensional Euclidean space of transformed transmit power vectors
`\tilde{\mathbf{p}} ∈ ℝ^{PowerIdx}`. -/
abbrev PowerVec (net : MecNetwork) : Type :=
  EuclideanSpace ℝ net.PowerIdx

/-- Canonical finite-dimensional Euclidean space of relaxed offloading decision vectors
`\mathbf{s} ∈ ℝ^{UserIdx}`. -/
abbrev OffloadVec (net : MecNetwork) : Type :=
  EuclideanSpace ℝ net.UserIdx

/-- Convert a dependent power allocation `net.PowerAlloc` into `PowerVec net`. -/
noncomputable def toPowerVec {net : MecNetwork} (p : net.PowerAlloc) : PowerVec net :=
  WithLp.toLp 2 (fun idx : net.PowerIdx ↦ p idx.1 idx.2.1 idx.2.2)

/-- Definitional characterization of `toPowerVec`. -/
theorem toPowerVec_def {net : MecNetwork} (p : net.PowerAlloc) :
    toPowerVec p = WithLp.toLp 2 (fun idx : net.PowerIdx ↦ p idx.1 idx.2.1 idx.2.2) := by
  unfold toPowerVec
  rfl

/-- Coordinate evaluation of `toPowerVec`. -/
@[simp]
theorem toPowerVec_ofLp {net : MecNetwork} (p : net.PowerAlloc) (idx : net.PowerIdx) :
    (toPowerVec p).ofLp idx = p idx.1 idx.2.1 idx.2.2 := by
  rw [toPowerVec_def]

/-- Convert a vector `p : PowerVec net` back to the dependent power allocation `net.PowerAlloc`. -/
noncomputable def ofPowerVec {net : MecNetwork} (p : PowerVec net) : net.PowerAlloc :=
  fun i j n ↦ p.ofLp ⟨i, j, n⟩

/-- Definitional characterization of `ofPowerVec`. -/
theorem ofPowerVec_def {net : MecNetwork} (p : PowerVec net) :
    ofPowerVec p = fun i j n ↦ p.ofLp ⟨i, j, n⟩ := by
  unfold ofPowerVec
  rfl

/-- Coordinate evaluation of `ofPowerVec`. -/
@[simp]
theorem ofPowerVec_apply {net : MecNetwork} (p : PowerVec net)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) :
    ofPowerVec p i j n = p.ofLp ⟨i, j, n⟩ := by
  unfold ofPowerVec
  rfl

/-- Left inverse property `ofPowerVec (toPowerVec p) = p`. -/
@[simp]
theorem ofPowerVec_toPowerVec {net : MecNetwork} (p : net.PowerAlloc) :
    ofPowerVec (toPowerVec p) = p := by
  ext i j n
  rw [ofPowerVec_apply, toPowerVec_ofLp]

/-- Right inverse property `toPowerVec (ofPowerVec p) = p`. -/
@[simp]
theorem toPowerVec_ofPowerVec {net : MecNetwork} (p : PowerVec net) :
    toPowerVec (ofPowerVec p) = p := by
  ext idx
  rw [toPowerVec_ofLp, ofPowerVec_apply]

/-- Additivity of `ofPowerVec`. -/
theorem ofPowerVec_add {net : MecNetwork} (p₁ p₂ : PowerVec net)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) :
    ofPowerVec (p₁ + p₂) i j n = ofPowerVec p₁ i j n + ofPowerVec p₂ i j n := by
  rw [ofPowerVec_apply, ofPowerVec_apply, ofPowerVec_apply]
  rfl

/-- Real homogeneity of `ofPowerVec`. -/
theorem ofPowerVec_smul {net : MecNetwork} (c : ℝ) (p : PowerVec net)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) :
    ofPowerVec (c • p) i j n = c * ofPowerVec p i j n := by
  rw [ofPowerVec_apply, ofPowerVec_apply]
  rfl

/-- Convert a dependent offloading vector `net.OffloadDec` into `OffloadVec net`. -/
noncomputable def toOffloadVec {net : MecNetwork} (s : net.OffloadDec) : OffloadVec net :=
  WithLp.toLp 2 (fun u : net.UserIdx ↦ s u.1 u.2)

/-- Definitional characterization of `toOffloadVec`. -/
theorem toOffloadVec_def {net : MecNetwork} (s : net.OffloadDec) :
    toOffloadVec s = WithLp.toLp 2 (fun u : net.UserIdx ↦ s u.1 u.2) := by
  unfold toOffloadVec
  rfl

/-- Coordinate evaluation of `toOffloadVec`. -/
@[simp]
theorem toOffloadVec_ofLp {net : MecNetwork} (s : net.OffloadDec) (u : net.UserIdx) :
    (toOffloadVec s).ofLp u = s u.1 u.2 := by
  rw [toOffloadVec_def]

/-- Convert a vector `s : OffloadVec net` back to `net.OffloadDec`. -/
noncomputable def ofOffloadVec {net : MecNetwork} (s : OffloadVec net) : net.OffloadDec :=
  fun i j ↦ s.ofLp ⟨i, j⟩

/-- Definitional characterization of `ofOffloadVec`. -/
theorem ofOffloadVec_def {net : MecNetwork} (s : OffloadVec net) :
    ofOffloadVec s = fun i j ↦ s.ofLp ⟨i, j⟩ := by
  unfold ofOffloadVec
  rfl

/-- Coordinate evaluation of `ofOffloadVec`. -/
@[simp]
theorem ofOffloadVec_apply {net : MecNetwork} (s : OffloadVec net)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    ofOffloadVec s i j = s.ofLp ⟨i, j⟩ := by
  unfold ofOffloadVec
  rfl

/-- Left inverse property `ofOffloadVec (toOffloadVec s) = s`. -/
@[simp]
theorem ofOffloadVec_toOffloadVec {net : MecNetwork} (s : net.OffloadDec) :
    ofOffloadVec (toOffloadVec s) = s := by
  ext i j
  rw [ofOffloadVec_apply, toOffloadVec_ofLp]

/-- Right inverse property `toOffloadVec (ofOffloadVec s) = s`. -/
@[simp]
theorem toOffloadVec_ofOffloadVec {net : MecNetwork} (s : OffloadVec net) :
    toOffloadVec (ofOffloadVec s) = s := by
  ext u
  rw [toOffloadVec_ofLp, ofOffloadVec_apply]

/-- Additivity of `ofOffloadVec`. -/
theorem ofOffloadVec_add {net : MecNetwork} (s₁ s₂ : OffloadVec net)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    ofOffloadVec (s₁ + s₂) i j = ofOffloadVec s₁ i j + ofOffloadVec s₂ i j := by
  rw [ofOffloadVec_apply, ofOffloadVec_apply, ofOffloadVec_apply]
  rfl

/-- Real homogeneity of `ofOffloadVec`. -/
theorem ofOffloadVec_smul {net : MecNetwork} (c : ℝ) (s : OffloadVec net)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    ofOffloadVec (c • s) i j = c * ofOffloadVec s i j := by
  rw [ofOffloadVec_apply, ofOffloadVec_apply]
  rfl

/-- Nonnegative power orthant `{p : PowerVec net | ∀ idx, 0 ≤ p.ofLp idx}`. -/
def nonnegPowerCone (net : MecNetwork) : Set (PowerVec net) :=
  {p | ∀ idx, 0 ≤ p.ofLp idx}

/-- Definitional characterization of `nonnegPowerCone`. -/
theorem nonnegPowerCone_def (net : MecNetwork) :
    nonnegPowerCone net = {p | ∀ idx, 0 ≤ p.ofLp idx} := by
  unfold nonnegPowerCone
  rfl

/-- Membership characterization of `nonnegPowerCone`. -/
@[simp]
theorem mem_nonnegPowerCone_iff {net : MecNetwork} {p : PowerVec net} :
    p ∈ nonnegPowerCone net ↔ ∀ idx, 0 ≤ p.ofLp idx := by
  rw [nonnegPowerCone_def]
  rfl

/-- Membership characterization of `nonnegPowerCone` via `ofPowerVec`. -/
theorem mem_nonnegPowerCone_iff_ofPowerVec {net : MecNetwork} {p : PowerVec net} :
    p ∈ nonnegPowerCone net ↔ ∀ i j n, 0 ≤ ofPowerVec p i j n := by
  rw [mem_nonnegPowerCone_iff]
  constructor
  · intro hp i j n
    exact hp ⟨i, j, n⟩
  · intro hp ⟨i, j, n⟩
    exact hp i j n

/-- Convexity of `nonnegPowerCone net`. -/
theorem convex_nonnegPowerCone (net : MecNetwork) : Convex ℝ (nonnegPowerCone net) := by
  intro p₁ hp₁ p₂ hp₂ u v hu hv _ idx
  rw [mem_nonnegPowerCone_iff] at hp₁ hp₂
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg hu (hp₁ idx)) (mul_nonneg hv (hp₂ idx))

/-- Zero vector belongs to `nonnegPowerCone net`. -/
theorem zero_mem_nonnegPowerCone (net : MecNetwork) : (0 : PowerVec net) ∈ nonnegPowerCone net := by
  rw [mem_nonnegPowerCone_iff]
  intro idx
  simp

/-- Continuous offloading box `{s : OffloadVec net | ∀ u, 0 ≤ s.ofLp u ∧ s.ofLp u ≤ 1}`. -/
def offloadBox (net : MecNetwork) : Set (OffloadVec net) :=
  {s | ∀ u, 0 ≤ s.ofLp u ∧ s.ofLp u ≤ 1}

/-- Definitional characterization of `offloadBox`. -/
theorem offloadBox_def (net : MecNetwork) :
    offloadBox net = {s | ∀ u, 0 ≤ s.ofLp u ∧ s.ofLp u ≤ 1} := by
  unfold offloadBox
  rfl

/-- Membership characterization of `offloadBox`. -/
@[simp]
theorem mem_offloadBox_iff {net : MecNetwork} {s : OffloadVec net} :
    s ∈ offloadBox net ↔ ∀ u, 0 ≤ s.ofLp u ∧ s.ofLp u ≤ 1 := by
  rw [offloadBox_def]
  rfl

/-- Membership characterization of `offloadBox` via `ofOffloadVec`. -/
theorem mem_offloadBox_iff_ofOffloadVec {net : MecNetwork} {s : OffloadVec net} :
    s ∈ offloadBox net ↔ ∀ i j, 0 ≤ ofOffloadVec s i j ∧ ofOffloadVec s i j ≤ 1 := by
  rw [mem_offloadBox_iff]
  constructor
  · intro hs i j
    exact hs ⟨i, j⟩
  · intro hs ⟨i, j⟩
    exact hs i j

/-- Convexity of `offloadBox net`. -/
theorem convex_offloadBox (net : MecNetwork) : Convex ℝ (offloadBox net) := by
  intro s₁ hs₁ s₂ hs₂ u v hu hv huv idx
  rw [mem_offloadBox_iff] at hs₁ hs₂
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg hu (hs₁ idx).1) (mul_nonneg hv (hs₂ idx).1), ?_⟩
  calc
    u * s₁.ofLp idx + v * s₂.ofLp idx ≤ u * 1 + v * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left (hs₁ idx).2 hu)
        (mul_le_mul_of_nonneg_left (hs₂ idx).2 hv)
    _ = 1 := by linarith

namespace MecNetwork

private theorem sum_powerIdx (net : MecNetwork) (f : net.PowerIdx → ℝ) :
    ∑ idx : net.PowerIdx, f idx =
      ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i), ∑ n : Fin net.numSubchannels,
        f ⟨i, j, n⟩ := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]

private theorem sum_userIdx (net : MecNetwork) (f : net.UserIdx → ℝ) :
    ∑ u : net.UserIdx, f u =
      ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i), f ⟨i, j⟩ := by
  rw [Fintype.sum_sigma]

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using continuous_const
  | insert i s hi ih =>
      have hi_cont := hf i (Finset.mem_insert_self i s)
      have hs_cont := ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)
      have heq : (fun x ↦ ∑ m ∈ insert i s, f m x) = f i + fun x ↦ ∑ m ∈ s, f m x :=
        funext fun x ↦ Finset.sum_insert hi
      rw [heq]
      exact hi_cont.add hs_cont

private theorem continuous_power_coord (net : MecNetwork) (idx : net.PowerIdx) :
    Continuous (fun p : PowerVec net ↦ p.ofLp idx) :=
  (continuous_apply idx).comp (@PiLp.continuous_ofLp 2 net.PowerIdx (fun _ ↦ ℝ) _)

private theorem continuous_offload_coord (net : MecNetwork) (u : net.UserIdx) :
    Continuous (fun s : OffloadVec net ↦ s.ofLp u) :=
  (continuous_apply u).comp (@PiLp.continuous_ofLp 2 net.UserIdx (fun _ ↦ ℝ) _)

/-! ### Objective D.C. Decomposition (`f₁ - f₂`, line 1025) -/

/-- First convex component `f₁(\tilde{\mathbf{p}}, \mathbf{s})` of the partial Lagrangian
(`MCCFinalTMC_WithoutColor.tex`, line 1025). -/
noncomputable def dcF1 (net : MecNetwork) (a : net.ChannelAlloc) (lam : ℝ)
    (x : PowerVec net × OffloadVec net) : ℝ :=
  (∑ idx : net.PowerIdx, a idx.1 idx.2.1 idx.2.2 * x.1.ofLp idx) +
    ∑ u : net.UserIdx, ((1 - x.2.ofLp u) * net.localPower u.1 u.2 + lam * x.2.ofLp u)

/-- Definitional characterization of `MecNetwork.dcF1`. -/
theorem dcF1_def (net : MecNetwork) (a : net.ChannelAlloc) (lam : ℝ) :
    net.dcF1 a lam = fun x ↦
      (∑ idx : net.PowerIdx, a idx.1 idx.2.1 idx.2.2 * x.1.ofLp idx) +
        ∑ u : net.UserIdx, ((1 - x.2.ofLp u) * net.localPower u.1 u.2 + lam * x.2.ofLp u) := by
  unfold dcF1
  rfl

/-- Evaluation formula for `MecNetwork.dcF1`. -/
@[simp]
theorem dcF1_apply (net : MecNetwork) (a : net.ChannelAlloc) (lam : ℝ)
    (x : PowerVec net × OffloadVec net) :
    net.dcF1 a lam x =
      (∑ idx : net.PowerIdx, a idx.1 idx.2.1 idx.2.2 * x.1.ofLp idx) +
        ∑ u : net.UserIdx, ((1 - x.2.ofLp u) * net.localPower u.1 u.2 + lam * x.2.ofLp u) := by
  unfold dcF1
  rfl

/-- Second convex component `f₂(\tilde{\mathbf{p}}, \mathbf{s}) = λ ∑_{i,j} s_{i,j}^2` of the
partial Lagrangian (`MCCFinalTMC_WithoutColor.tex`, line 1025). -/
noncomputable def dcF2 (net : MecNetwork) (lam : ℝ)
    (x : PowerVec net × OffloadVec net) : ℝ :=
  lam * ∑ u : net.UserIdx, (x.2.ofLp u) ^ 2

/-- Definitional characterization of `MecNetwork.dcF2`. -/
theorem dcF2_def (net : MecNetwork) (lam : ℝ) :
    net.dcF2 lam = fun x ↦ lam * ∑ u : net.UserIdx, (x.2.ofLp u) ^ 2 := by
  unfold dcF2
  rfl

/-- Evaluation formula for `MecNetwork.dcF2`. -/
@[simp]
theorem dcF2_apply (net : MecNetwork) (lam : ℝ) (x : PowerVec net × OffloadVec net) :
    net.dcF2 lam x = lam * ∑ u : net.UserIdx, (x.2.ofLp u) ^ 2 := by
  unfold dcF2
  rfl

/-- Exact D.C. identity `f₁(\tilde{\mathbf{p}}, \mathbf{s}) - f₂(\tilde{\mathbf{p}}, \mathbf{s}) =
L(\tilde{\mathbf{p}}, \mathbf{s}, λ)` relating `dcF1`, `dcF2`, and `partialLagrangian`. -/
theorem dcF1_sub_dcF2_eq_partialLagrangian (net : MecNetwork) (a : net.ChannelAlloc)
    (lam : ℝ) (p : PowerVec net) (s : OffloadVec net) :
    net.dcF1 a lam (p, s) - net.dcF2 lam (p, s) =
      net.partialLagrangian a (ofPowerVec p) (ofOffloadVec s) lam := by
  rw [dcF1_apply, dcF2_apply, partialLagrangian_apply, simpleTotalPower_apply, penaltySum_apply]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ofPowerVec_apply, ofOffloadVec_apply]
  rw [net.sum_powerIdx (fun idx ↦ a idx.1 idx.2.1 idx.2.2 * p.ofLp idx)]
  rw [net.sum_userIdx (fun u ↦ (1 - s.ofLp u) * net.localPower u.1 u.2)]
  rw [net.sum_userIdx (fun u ↦ s.ofLp u)]
  rw [net.sum_userIdx (fun u ↦ s.ofLp u ^ 2)]
  ring

/-- Continuity of `MecNetwork.dcF1`. -/
theorem continuous_dcF1 (net : MecNetwork) (a : net.ChannelAlloc) (lam : ℝ) :
    Continuous (net.dcF1 a lam) := by
  rw [dcF1_def]
  refine Continuous.add ?_ ?_
  · refine continuous_finset_sum_real Finset.univ _ fun idx _ ↦ ?_
    exact continuous_const.mul ((net.continuous_power_coord idx).comp continuous_fst)
  · refine continuous_finset_sum_real Finset.univ _ fun u _ ↦ ?_
    have hs : Continuous (fun x : PowerVec net × OffloadVec net ↦ x.2.ofLp u) :=
      (net.continuous_offload_coord u).comp continuous_snd
    exact ((continuous_const.sub hs).mul continuous_const).add (continuous_const.mul hs)

/-- Continuity of `MecNetwork.dcF2`. -/
theorem continuous_dcF2 (net : MecNetwork) (lam : ℝ) :
    Continuous (net.dcF2 lam) := by
  rw [dcF2_def]
  refine continuous_const.mul (continuous_finset_sum_real Finset.univ _ fun u _ ↦ ?_)
  exact ((net.continuous_offload_coord u).comp continuous_snd).pow 2

/-- Global convexity of `MecNetwork.dcF1` (affine in `(\tilde{\mathbf{p}}, \mathbf{s})`). -/
theorem convexOn_dcF1 (net : MecNetwork) (a : net.ChannelAlloc) (lam : ℝ) :
    ConvexOn ℝ Set.univ (net.dcF1 a lam) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [dcF1_apply, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hpow :
      (∑ idx : net.PowerIdx, a idx.1 idx.2.1 idx.2.2 * (u * x.1.ofLp idx + v * y.1.ofLp idx)) =
        u * (∑ idx : net.PowerIdx, a idx.1 idx.2.1 idx.2.2 * x.1.ofLp idx) +
          v * (∑ idx : net.PowerIdx, a idx.1 idx.2.1 idx.2.2 * y.1.ofLp idx) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    ring
  have hoff :
      (∑ k : net.UserIdx,
        ((1 - (u * x.2.ofLp k + v * y.2.ofLp k)) * net.localPower k.1 k.2 +
          lam * (u * x.2.ofLp k + v * y.2.ofLp k))) =
        u * (∑ k : net.UserIdx,
            ((1 - x.2.ofLp k) * net.localPower k.1 k.2 + lam * x.2.ofLp k)) +
          v * (∑ k : net.UserIdx,
            ((1 - y.2.ofLp k) * net.localPower k.1 k.2 + lam * y.2.ofLp k)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hone : (1 : ℝ) = u + v := huv.symm
    calc
      (1 - (u * x.2.ofLp k + v * y.2.ofLp k)) * net.localPower k.1 k.2 +
          lam * (u * x.2.ofLp k + v * y.2.ofLp k)
        = ((u + v) - (u * x.2.ofLp k + v * y.2.ofLp k)) * net.localPower k.1 k.2 +
            lam * (u * x.2.ofLp k + v * y.2.ofLp k) := by rw [← hone]
      _ = u * ((1 - x.2.ofLp k) * net.localPower k.1 k.2 + lam * x.2.ofLp k) +
            v * ((1 - y.2.ofLp k) * net.localPower k.1 k.2 + lam * y.2.ofLp k) := by ring
  linarith

/-- Global convexity of `MecNetwork.dcF2` for nonnegative penalty weight `0 ≤ λ`. -/
theorem convexOn_dcF2 (net : MecNetwork) (lam : ℝ) (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (net.dcF2 lam) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [dcF2_apply, Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsum :
      (∑ k : net.UserIdx, (u * x.2.ofLp k + v * y.2.ofLp k) ^ 2) ≤
        u * (∑ k : net.UserIdx, (x.2.ofLp k) ^ 2) +
          v * (∑ k : net.UserIdx, (y.2.ofLp k) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hnonneg : 0 ≤ u * v * (x.2.ofLp k - y.2.ofLp k) ^ 2 :=
      mul_nonneg (mul_nonneg hu hv) (sq_nonneg _)
    have hid :
        u * (x.2.ofLp k) ^ 2 + v * (y.2.ofLp k) ^ 2 - (u * x.2.ofLp k + v * y.2.ofLp k) ^ 2 =
          u * v * (x.2.ofLp k - y.2.ofLp k) ^ 2 := by
      calc
        u * (x.2.ofLp k) ^ 2 + v * (y.2.ofLp k) ^ 2 - (u * x.2.ofLp k + v * y.2.ofLp k) ^ 2
          = u * (u + v) * (x.2.ofLp k) ^ 2 + v * (u + v) * (y.2.ofLp k) ^ 2 -
              (u * x.2.ofLp k + v * y.2.ofLp k) ^ 2 := by rw [huv, mul_one, mul_one]
        _ = u * v * (x.2.ofLp k - y.2.ofLp k) ^ 2 := by ring
    linarith
  calc
    lam * ∑ k : net.UserIdx, (u * x.2.ofLp k + v * y.2.ofLp k) ^ 2
      ≤ lam * (u * (∑ k : net.UserIdx, (x.2.ofLp k) ^ 2) +
          v * (∑ k : net.UserIdx, (y.2.ofLp k) ^ 2)) := mul_le_mul_of_nonneg_left hsum hlam
    _ = u * (lam * ∑ k : net.UserIdx, (x.2.ofLp k) ^ 2) +
          v * (lam * ∑ k : net.UserIdx, (y.2.ofLp k) ^ 2) := by ring

/-- The partial Lagrangian objective `dcF1 a lam - dcF2 lam` is a difference-of-convex (`IsDC`)
function on `PowerVec net × OffloadVec net` whenever `0 ≤ λ`. -/
theorem isDC_partialLagrangian (net : MecNetwork) (a : net.ChannelAlloc) (lam : ℝ)
    (hlam : 0 ≤ lam) :
    NonsmoothOptimization.IsDC (fun x ↦ net.dcF1 a lam x - net.dcF2 lam x) :=
  ⟨(net.continuous_dcF1 a lam).sub (net.continuous_dcF2 lam),
    net.dcF1 a lam, net.dcF2 lam, net.convexOn_dcF1 a lam, net.convexOn_dcF2 lam hlam, rfl⟩

/-! ### Log-Affine D.C. Rate Functions (`\eqref{z_ijn}`–`\eqref{q_ijn}`, lines 1026–1044) -/

/-- First concave rate term `z_{i,j,n}(\tilde{\mathbf{p}}) = log₂(a_{i,j,n}\tilde{p}_{i,j,n}
h_{i,j,n} + \tilde{I}_{i,n} + σ²)` (`\eqref{z_ijn}`, line 1028). -/
noncomputable def zTerm (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) (p : PowerVec net) : ℝ :=
  Real.logb 2 (a i j n * p.ofLp ⟨i, j, n⟩ * net.channelGain i j n +
    net.transInterference a (ofPowerVec p) i n + net.noisePower)

/-- Definitional characterization of `MecNetwork.zTerm`. -/
theorem zTerm_def (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) :
    net.zTerm a i j n = fun p ↦
      Real.logb 2 (a i j n * p.ofLp ⟨i, j, n⟩ * net.channelGain i j n +
        net.transInterference a (ofPowerVec p) i n + net.noisePower) := by
  unfold zTerm
  rfl

/-- Evaluation formula for `MecNetwork.zTerm`. -/
@[simp]
theorem zTerm_apply (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) (p : PowerVec net) :
    net.zTerm a i j n p =
      Real.logb 2 (a i j n * p.ofLp ⟨i, j, n⟩ * net.channelGain i j n +
        net.transInterference a (ofPowerVec p) i n + net.noisePower) := by
  unfold zTerm
  rfl

/-- Second concave rate term `q_{i,j,n}(\tilde{\mathbf{p}}) = log₂(\tilde{I}_{i,n} + σ²)`
(`\eqref{q_ijn}`, line 1033). -/
noncomputable def qTerm (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (n : Fin net.numSubchannels) (p : PowerVec net) : ℝ :=
  Real.logb 2 (net.transInterference a (ofPowerVec p) i n + net.noisePower)

/-- Definitional characterization of `MecNetwork.qTerm`. -/
theorem qTerm_def (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (n : Fin net.numSubchannels) :
    net.qTerm a i n = fun p ↦
      Real.logb 2 (net.transInterference a (ofPowerVec p) i n + net.noisePower) := by
  unfold qTerm
  rfl

/-- Evaluation formula for `MecNetwork.qTerm`. -/
@[simp]
theorem qTerm_apply (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (n : Fin net.numSubchannels) (p : PowerVec net) :
    net.qTerm a i n p =
      Real.logb 2 (net.transInterference a (ofPowerVec p) i n + net.noisePower) := by
  unfold qTerm
  rfl

/-- User-level first concave rate sum `Z_{i,j}(\tilde{\mathbf{p}}) = ∑_n z_{i,j,n}`
(line 1044). -/
noncomputable def userZ (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (j : Fin (net.numUsers i)) (p : PowerVec net) : ℝ :=
  ∑ n : Fin net.numSubchannels, net.zTerm a i j n p

/-- Definitional characterization of `MecNetwork.userZ`. -/
theorem userZ_def (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (j : Fin (net.numUsers i)) :
    net.userZ a i j = fun p ↦ ∑ n : Fin net.numSubchannels, net.zTerm a i j n p := by
  unfold userZ
  rfl

/-- Evaluation formula for `MecNetwork.userZ`. -/
@[simp]
theorem userZ_apply (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (j : Fin (net.numUsers i)) (p : PowerVec net) :
    net.userZ a i j p = ∑ n : Fin net.numSubchannels, net.zTerm a i j n p := by
  unfold userZ
  rfl

/-- User-level second concave rate sum `Q_{i,j}(\tilde{\mathbf{p}}) = ∑_n q_{i,j,n}`
(line 1044). -/
noncomputable def userQ (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (p : PowerVec net) : ℝ :=
  ∑ n : Fin net.numSubchannels, net.qTerm a i n p

/-- Definitional characterization of `MecNetwork.userQ`. -/
theorem userQ_def (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells) :
    net.userQ a i = fun p ↦ ∑ n : Fin net.numSubchannels, net.qTerm a i n p := by
  unfold userQ
  rfl

/-- Evaluation formula for `MecNetwork.userQ`. -/
@[simp]
theorem userQ_apply (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (p : PowerVec net) :
    net.userQ a i p = ∑ n : Fin net.numSubchannels, net.qTerm a i n p := by
  unfold userQ
  rfl

/-- Cell-level first concave rate sum `Z_i(\tilde{\mathbf{p}}) = ∑_j ∑_n z_{i,j,n}`
(line 1044). -/
noncomputable def cellZ (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (p : PowerVec net) : ℝ :=
  ∑ j : Fin (net.numUsers i), ∑ n : Fin net.numSubchannels, net.zTerm a i j n p

/-- Definitional characterization of `MecNetwork.cellZ`. -/
theorem cellZ_def (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells) :
    net.cellZ a i = fun p ↦
      ∑ j : Fin (net.numUsers i), ∑ n : Fin net.numSubchannels, net.zTerm a i j n p := by
  unfold cellZ
  rfl

/-- Evaluation formula for `MecNetwork.cellZ`. -/
@[simp]
theorem cellZ_apply (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (p : PowerVec net) :
    net.cellZ a i p =
      ∑ j : Fin (net.numUsers i), ∑ n : Fin net.numSubchannels, net.zTerm a i j n p := by
  unfold cellZ
  rfl

/-- Cell-level second concave rate sum `Q_i(\tilde{\mathbf{p}}) = ∑_j ∑_n q_{i,j,n}`
(line 1044). -/
noncomputable def cellQ (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (p : PowerVec net) : ℝ :=
  ∑ _j : Fin (net.numUsers i), ∑ n : Fin net.numSubchannels, net.qTerm a i n p

/-- Definitional characterization of `MecNetwork.cellQ`. -/
theorem cellQ_def (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells) :
    net.cellQ a i = fun p ↦
      ∑ _j : Fin (net.numUsers i), ∑ n : Fin net.numSubchannels, net.qTerm a i n p := by
  unfold cellQ
  rfl

/-- Evaluation formula for `MecNetwork.cellQ`. -/
@[simp]
theorem cellQ_apply (net : MecNetwork) (a : net.ChannelAlloc) (i : Fin net.numCells)
    (p : PowerVec net) :
    net.cellQ a i p =
      ∑ _j : Fin (net.numUsers i), ∑ n : Fin net.numSubchannels, net.qTerm a i n p := by
  unfold cellQ
  rfl

private noncomputable def transInterferenceLin (net : MecNetwork) (a : net.ChannelAlloc)
    (i : Fin net.numCells) (n : Fin net.numSubchannels) : PowerVec net →ₗ[ℝ] ℝ where
  toFun p := net.transInterference a (ofPowerVec p) i n
  map_add' p₁ p₂ := by
    simp only [transInterference_apply, ofPowerVec_apply, PiLp.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · ring
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
  map_smul' c p := by
    simp only [transInterference_apply, ofPowerVec_apply, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring

private noncomputable def zArgLin (net : MecNetwork) (a : net.ChannelAlloc)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) :
    PowerVec net →ₗ[ℝ] ℝ where
  toFun p :=
    a i j n * p.ofLp ⟨i, j, n⟩ * net.channelGain i j n +
      net.transInterferenceLin a i n p
  map_add' p₁ p₂ := by
    simp only [map_add, PiLp.add_apply]
    ring
  map_smul' c p := by
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem concaveOn_logb2_add_noise (net : MecNetwork) (L : PowerVec net →ₗ[ℝ] ℝ)
    (hL : ∀ p ∈ nonnegPowerCone net, 0 ≤ L p) :
    ConcaveOn ℝ (nonnegPowerCone net) (fun p ↦ Real.logb 2 (L p + net.noisePower)) := by
  have hc_pos : 0 < net.noisePower := net.noisePower_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hscale : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr hlog2_pos.le
  let lin : PowerVec net →ₗ[ℝ] ℝ := (net.noisePower)⁻¹ • L
  have hconc_log := Optimization.concaveOn_log_one_add_affine hscale lin
  have hconc_const : ConcaveOn ℝ {p : PowerVec net | 0 < 1 + lin p}
      (fun _ ↦ (Real.log 2)⁻¹ * Real.log net.noisePower) :=
    concaveOn_const _ hconc_log.1
  have hconc_sum : ConcaveOn ℝ {p : PowerVec net | 0 < 1 + lin p}
      (fun p ↦ (Real.log 2)⁻¹ * Real.log net.noisePower +
        (Real.log 2)⁻¹ * Real.log (1 + lin p)) :=
    hconc_const.add hconc_log
  have hsub : nonnegPowerCone net ⊆ {p : PowerVec net | 0 < 1 + lin p} := by
    intro p hp
    simp only [Set.mem_ofPred_eq, lin, LinearMap.smul_apply, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (inv_nonneg.mpr hc_pos.le) (hL p hp))
  have hconc_cone := hconc_sum.subset hsub (convex_nonnegPowerCone net)
  refine hconc_cone.congr fun p hp ↦ ?_
  have hlin_pos : 0 < 1 + lin p := hsub hp
  have harg : net.noisePower * (1 + lin p) = L p + net.noisePower := by
    simp only [lin, LinearMap.smul_apply, smul_eq_mul]
    field_simp [hc_pos.ne']
    ring
  dsimp only
  rw [Real.logb, div_eq_inv_mul, ← mul_add, ← Real.log_mul hc_pos.ne' hlin_pos.ne', harg]

/-- Concavity of `MecNetwork.zTerm` on `nonnegPowerCone net` when `0 ≤ a`. -/
theorem concaveOn_zTerm (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ k m n', 0 ≤ a k m n') (i : Fin net.numCells) (j : Fin (net.numUsers i))
    (n : Fin net.numSubchannels) :
    ConcaveOn ℝ (nonnegPowerCone net) (net.zTerm a i j n) := by
  rw [zTerm_def]
  refine net.concaveOn_logb2_add_noise (net.zArgLin a i j n) fun p hp ↦ ?_
  rw [mem_nonnegPowerCone_iff_ofPowerVec] at hp
  dsimp [zArgLin, transInterferenceLin]
  exact add_nonneg
    (mul_nonneg (mul_nonneg (ha i j n) (hp i j n)) (net.channelGain_nonneg i j n))
    (net.transInterference_nonneg ha hp i n)

/-- Concavity of `MecNetwork.qTerm` on `nonnegPowerCone net` when `0 ≤ a`. -/
theorem concaveOn_qTerm (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ k m n', 0 ≤ a k m n') (i : Fin net.numCells) (n : Fin net.numSubchannels) :
    ConcaveOn ℝ (nonnegPowerCone net) (net.qTerm a i n) := by
  rw [qTerm_def]
  refine net.concaveOn_logb2_add_noise (net.transInterferenceLin a i n) fun p hp ↦ ?_
  rw [mem_nonnegPowerCone_iff_ofPowerVec] at hp
  exact net.transInterference_nonneg ha hp i n

private theorem concaveOn_finset_sum {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ k ∈ s, ConcaveOn ℝ S (f k)) :
    ConcaveOn ℝ S (fun x ↦ ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using concaveOn_const (0 : ℝ) hS
  | insert k s hk ih =>
      have hk_conc : ConcaveOn ℝ S (f k) := hf k (Finset.mem_insert_self k s)
      have hs_conc : ConcaveOn ℝ S (fun x ↦ ∑ m ∈ s, f m x) :=
        ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)
      have heq : (fun x ↦ ∑ m ∈ insert k s, f m x) = f k + fun x ↦ ∑ m ∈ s, f m x :=
        funext fun x ↦ Finset.sum_insert hk
      rw [heq]
      exact hk_conc.add hs_conc

/-- Concavity of `MecNetwork.userZ` on `nonnegPowerCone net` when `0 ≤ a`. -/
theorem concaveOn_userZ (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ k m n', 0 ≤ a k m n') (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    ConcaveOn ℝ (nonnegPowerCone net) (net.userZ a i j) := by
  rw [userZ_def]
  exact concaveOn_finset_sum (convex_nonnegPowerCone net) Finset.univ _
    fun n _ ↦ net.concaveOn_zTerm ha i j n

/-- Concavity of `MecNetwork.userQ` on `nonnegPowerCone net` when `0 ≤ a`. -/
theorem concaveOn_userQ (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ k m n', 0 ≤ a k m n') (i : Fin net.numCells) :
    ConcaveOn ℝ (nonnegPowerCone net) (net.userQ a i) := by
  rw [userQ_def]
  exact concaveOn_finset_sum (convex_nonnegPowerCone net) Finset.univ _
    fun n _ ↦ net.concaveOn_qTerm ha i n

/-- Concavity of `MecNetwork.cellZ` on `nonnegPowerCone net` when `0 ≤ a`. -/
theorem concaveOn_cellZ (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ k m n', 0 ≤ a k m n') (i : Fin net.numCells) :
    ConcaveOn ℝ (nonnegPowerCone net) (net.cellZ a i) := by
  rw [cellZ_def]
  refine concaveOn_finset_sum (convex_nonnegPowerCone net) Finset.univ _ fun j _ ↦ ?_
  exact concaveOn_finset_sum (convex_nonnegPowerCone net) Finset.univ _
    fun n _ ↦ net.concaveOn_zTerm ha i j n

/-- Concavity of `MecNetwork.cellQ` on `nonnegPowerCone net` when `0 ≤ a`. -/
theorem concaveOn_cellQ (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ k m n', 0 ≤ a k m n') (i : Fin net.numCells) :
    ConcaveOn ℝ (nonnegPowerCone net) (net.cellQ a i) := by
  rw [cellQ_def]
  refine concaveOn_finset_sum (convex_nonnegPowerCone net) Finset.univ _ fun _ _ ↦ ?_
  exact concaveOn_finset_sum (convex_nonnegPowerCone net) Finset.univ _
    fun n _ ↦ net.concaveOn_qTerm ha i n

/-! ### D.C. Constraint Reformulation Identities (lines 1036–1043) -/

/-- Sub-channel log-difference identity: for binary `a_{i,j,n}` and nonnegative `a` and `p`,
`z_{i,j,n}(p) - q_{i,n}(p) = a_{i,j,n} log₂(1 + \tilde{γ}_{i,j,n})`. -/
theorem zTerm_sub_qTerm_eq (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ k m n', 0 ≤ a k m n') {i : Fin net.numCells} {j : Fin (net.numUsers i)}
    {n : Fin net.numSubchannels} (haijn : IsBinary (a i j n)) {p : PowerVec net}
    (hp : ∀ idx, 0 ≤ p.ofLp idx) :
    net.zTerm a i j n p - net.qTerm a i n p =
      a i j n * Real.logb 2 (1 + net.transSinr a (ofPowerVec p) i j n) := by
  rw [zTerm_apply, qTerm_apply, transSinr_apply, ofPowerVec_apply]
  have hp' : ∀ k m n', 0 ≤ ofPowerVec p k m n' := fun k m n' ↦ hp ⟨k, m, n'⟩
  have hden : 0 < net.noisePower + net.transInterference a (ofPowerVec p) i n :=
    net.noise_add_transInterference_pos ha hp' i n
  rcases (isBinary_iff _).mp haijn with h0 | h1
  · simp [h0]
  · rw [h1, one_mul, one_mul]
    have hnum_pos : 0 < p.ofLp ⟨i, j, n⟩ * net.channelGain i j n +
        net.transInterference a (ofPowerVec p) i n + net.noisePower := by
      have hterm : 0 ≤ p.ofLp ⟨i, j, n⟩ * net.channelGain i j n :=
        mul_nonneg (hp ⟨i, j, n⟩) (net.channelGain_nonneg i j n)
      linarith
    have hratio :
        1 + p.ofLp ⟨i, j, n⟩ * net.channelGain i j n /
            (net.noisePower + net.transInterference a (ofPowerVec p) i n) =
          (p.ofLp ⟨i, j, n⟩ * net.channelGain i j n +
            net.transInterference a (ofPowerVec p) i n + net.noisePower) /
            (net.transInterference a (ofPowerVec p) i n + net.noisePower) := by
      have hden' : net.transInterference a (ofPowerVec p) i n + net.noisePower ≠ 0 := by
        linarith
      rw [add_comm net.noisePower _]
      field_simp [hden']
      ring
    rw [hratio, Real.logb_div hnum_pos.ne' (by linarith)]

/-- User-level rate identity `Z_{i,j}(p) - Q_i(p) = transNormRate a (ofPowerVec p) i j`. -/
theorem userZ_sub_userQ_eq (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ k m n', 0 ≤ a k m n') {i : Fin net.numCells} {j : Fin (net.numUsers i)}
    (haij : ∀ n, IsBinary (a i j n)) {p : PowerVec net} (hp : ∀ idx, 0 ≤ p.ofLp idx) :
    net.userZ a i j p - net.userQ a i p = net.transNormRate a (ofPowerVec p) i j := by
  rw [userZ_apply, userQ_apply, transNormRate_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact net.zTerm_sub_qTerm_eq ha (haij n) hp

/-- Cell-level rate identity `Q_i(p) - Z_i(p) = -∑_j transNormRate a (ofPowerVec p) i j`. -/
theorem cellQ_sub_cellZ_eq (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ k m n', 0 ≤ a k m n') {i : Fin net.numCells}
    (hai : ∀ j n, IsBinary (a i j n)) {p : PowerVec net} (hp : ∀ idx, 0 ≤ p.ofLp idx) :
    net.cellQ a i p - net.cellZ a i p =
      -∑ j : Fin (net.numUsers i), net.transNormRate a (ofPowerVec p) i j := by
  rw [cellQ_apply, cellZ_apply, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← net.userZ_sub_userQ_eq ha (hai j) hp, userZ_apply, userQ_apply, neg_sub]

/-- Equivalence between `IsContinuousRelaxFeasible` and the D.C. constraint formulation
(`C1`, `C2`, `C3`, `C6` in `\eqref{DC_joint_main_problem}` and lines 1036–1043) for binary
channel assignment `a`. -/
theorem isContinuousRelaxFeasible_iff_dc (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ i j n, IsBinary (a i j n)) (p : PowerVec net) (s : OffloadVec net) :
    net.IsContinuousRelaxFeasible a (ofPowerVec p) (ofOffloadVec s) ↔
      p ∈ nonnegPowerCone net ∧
      (∀ i j, ∑ n : Fin net.numSubchannels, a i j n * p.ofLp ⟨i, j, n⟩ ≤
        s.ofLp ⟨i, j⟩ * net.maxTxPower) ∧
      (∀ i j, s.ofLp ⟨i, j⟩ * net.minNormRate i j ≤ net.userZ a i j p - net.userQ a i p) ∧
      (∀ i, -net.maxProcRate i ≤ net.cellQ a i p - net.cellZ a i p) ∧
      s ∈ offloadBox net := by
  have ha_nonneg : ∀ i j n, 0 ≤ a i j n := fun i j n ↦ (ha i j n).nonneg
  rw [isContinuousRelaxFeasible_def, mem_nonnegPowerCone_iff_ofPowerVec,
    mem_offloadBox_iff_ofOffloadVec]
  constructor
  · rintro ⟨hp, hc1, hc2, hc3, hs⟩
    have hp' : ∀ idx, 0 ≤ p.ofLp idx := fun ⟨i, j, n⟩ ↦ hp i j n
    refine ⟨hp, ?_, ?_, ?_, hs⟩
    · simpa [ofPowerVec_apply, ofOffloadVec_apply] using hc1
    · intro i j
      rw [net.userZ_sub_userQ_eq ha_nonneg (ha i j) hp']
      simpa [ofOffloadVec_apply] using hc2 i j
    · intro i
      rw [net.cellQ_sub_cellZ_eq ha_nonneg (ha i) hp']
      exact neg_le_neg (hc3 i)
  · rintro ⟨hp, hc1, hc2, hc3, hs⟩
    have hp' : ∀ idx, 0 ≤ p.ofLp idx := fun ⟨i, j, n⟩ ↦ hp i j n
    refine ⟨hp, ?_, ?_, ?_, hs⟩
    · simpa [ofPowerVec_apply, ofOffloadVec_apply] using hc1
    · intro i j
      rw [← net.userZ_sub_userQ_eq ha_nonneg (ha i j) hp']
      simpa [ofOffloadVec_apply] using hc2 i j
    · intro i
      have hi := neg_le_neg (hc3 i)
      rw [neg_neg, net.cellQ_sub_cellZ_eq ha_nonneg (ha i) hp', neg_neg] at hi
      exact hi

end MecNetwork

end Papers.arxiv_1711_03771

end
