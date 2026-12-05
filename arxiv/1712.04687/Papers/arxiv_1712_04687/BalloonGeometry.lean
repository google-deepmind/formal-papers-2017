module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atchutananda Surampudi, Sankalp Shirish
   Chapalgaonkar, Paventhan Arumugam, "Can Balloons Produce Li-Fi? A Disaster Management
   Perspective", arXiv:1712.04687 (v1), https://arxiv.org/abs/1712.04687. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1712_04687.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Balloon 4-Fold Geometric Symmetry and Finite-Configuration SINR

This module formalizes the 2D planar geometry of the circular Li-Fi balloon base from Section II
(Fig. 1, Table I, Section II-A) and the Lambertian half-power identity and
finite-configuration co-channel interference / SINR evaluations from Section III (Eq. (1)) of
Surampudi, Chapalgaonkar, and Arumugam (`arXiv:1712.04687v1`).

## Main declarations

- `Papers.arxiv_1712_04687.balloonBaseDisk`,
  `Papers.arxiv_1712_04687.centralReserveOpenDisk`: circular balloon base disk and central
  open reserve disk on `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_1712_04687.transceiverPadCenter`,
  `Papers.arxiv_1712_04687.wirelessNodeCenter`: 4-fold symmetric centers of the downlink/uplink
  transceiver pads and inter-balloon wireless nodes.
- `Papers.arxiv_1712_04687.quarterTurnRotation`: quarter-turn linear isometric rotation
  `(x, y) ↦ (-y, x)` on `EuclideanSpace ℝ (Fin 2)`, together with rotational equivariance,
  containment in the base disk, pairwise and central disjointness, and zero-sum balance of the
  four transceiver pads and wireless nodes.
- `Papers.arxiv_1712_04687.cos_rpow_lambertianOrder`: half-power identity
  $(\cos \theta_h)^m = 1 / 2$ for the effective Lambertian order $m = -\ln 2 / \ln(\cos \theta_h)$.
- `Papers.arxiv_1712_04687.cochannelInterference_finsetSum_dirac`,
  `Papers.arxiv_1712_04687.sinr1D_finsetSum_dirac`,
  `Papers.arxiv_1712_04687.sinr2D_finsetSum_dirac`: evaluation of co-channel interference and
  1D/2D SINR (Eq. (1)) on finite Dirac point configurations, together with nonnegativity and
  noise-limited upper bounds.

## Source correspondence

- `paperballoon.tex` (`arXiv:1712.04687v1`):
  - Section II (Fig. 1, Table I, Section II-A): `balloonBaseDisk`,
    `centralReserveOpenDisk`, `transceiverPadCenter`, `wirelessNodeCenter`,
    `quarterTurnRotation`, `transceiverPadCenter_quarterTurn`, `wirelessNodeCenter_quarterTurn`,
    `norm_transceiverPadCenter`, `transceiverPad_subset_baseDisk`,
    `philipsBalloon_transceiverPad_subset_baseDisk`, `transceiverPad_disjoint_centralReserve`,
    `transceiverPad_pairwiseDisjoint`, `transceiverPadCenter_sum_zero`,
    `wirelessNodeCenter_sum_zero`.
  - Section III ($m = -\ln(2)/\ln(\cos(\theta_h))$, Eq. (1)): `cos_rpow_lambertianOrder`,
    `cochannelInterference_finsetSum_dirac`, `sinr1D_finsetSum_dirac`, `sinr2D_finsetSum_dirac`,
    `sinr1D_nonneg`, `sinr1D_le_signal_div_noise`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Real

namespace Papers.arxiv_1712_04687

/-! ### 2D Planar Balloon Base Geometry and 4-Fold Rotational Symmetry (Section II) -/

/-- Closed circular disk of radius $D_b / 2$ representing the balloon base in
`EuclideanSpace ℝ (Fin 2)`. -/
def balloonBaseDisk (d : BalloonDimensions) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 d.baseRadius

/-- Defining equation for `balloonBaseDisk`. -/
lemma balloonBaseDisk_def (d : BalloonDimensions) :
    balloonBaseDisk d = Metric.closedBall 0 d.baseRadius :=
  rfl

/-- Membership characterization for `balloonBaseDisk`. -/
lemma mem_balloonBaseDisk_iff (d : BalloonDimensions) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ balloonBaseDisk d ↔ ‖x‖ ≤ d.baseRadius := by
  rw [balloonBaseDisk_def, Metric.mem_closedBall, dist_zero_right]

/-- Central open circular disk of radius $D_l / 2$ reserved for the modem, LED drivers, and
DC power supply. -/
def centralReserveOpenDisk (d : BalloonDimensions) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball 0 d.transceiverAreaRadius

/-- Defining equation for `centralReserveOpenDisk`. -/
lemma centralReserveOpenDisk_def (d : BalloonDimensions) :
    centralReserveOpenDisk d = Metric.ball 0 d.transceiverAreaRadius :=
  rfl

/-- Membership characterization for `centralReserveOpenDisk`. -/
lemma mem_centralReserveOpenDisk_iff (d : BalloonDimensions) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ centralReserveOpenDisk d ↔ ‖x‖ < d.transceiverAreaRadius := by
  rw [centralReserveOpenDisk_def, Metric.mem_ball, dist_zero_right]

/-- Center of the $k$-th circular downlink/uplink transceiver pad at radius $D_l$ and angle
$\pi / 4 + k \pi / 2$. -/
def transceiverPadCenter (d : BalloonDimensions) (k : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![d.transceiverAreaDiameter * Real.cos (π / 4 + (k : ℝ) * (π / 2)),
      d.transceiverAreaDiameter * Real.sin (π / 4 + (k : ℝ) * (π / 2))]

/-- Defining equation for `transceiverPadCenter`. -/
lemma transceiverPadCenter_def (d : BalloonDimensions) (k : Fin 4) :
    transceiverPadCenter d k =
      WithLp.toLp 2
        ![d.transceiverAreaDiameter * Real.cos (π / 4 + (k : ℝ) * (π / 2)),
          d.transceiverAreaDiameter * Real.sin (π / 4 + (k : ℝ) * (π / 2))] :=
  rfl

/-- Center of the $k$-th inter-balloon wireless node at radial distance $r$ and angle
$k \pi / 2$. -/
def wirelessNodeCenter (r : ℝ) (k : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r * Real.cos ((k : ℝ) * (π / 2)), r * Real.sin ((k : ℝ) * (π / 2))]

/-- Defining equation for `wirelessNodeCenter`. -/
lemma wirelessNodeCenter_def (r : ℝ) (k : Fin 4) :
    wirelessNodeCenter r k =
      WithLp.toLp 2 ![r * Real.cos ((k : ℝ) * (π / 2)), r * Real.sin ((k : ℝ) * (π / 2))] :=
  rfl

/-- Counterclockwise quarter-turn linear isometric rotation `(x, y) ↦ (-y, x)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def quarterTurnRotation : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![-v 1, v 0]
  invFun w := WithLp.toLp 2 ![w 1, -w 0]
  left_inv v := by
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    ext i
    fin_cases i <;> simp
  right_inv w := by
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    ext i
    fin_cases i <;> simp
  map_add' u v := by
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c v := by
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    ext i
    fin_cases i <;> simp
  norm_map' v := by
    dsimp
    have hsq : ‖WithLp.toLp 2 ![-v 1, v 0]‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ), Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.norm_eq_abs, sq_abs]
      ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-v 1, v 0]), norm_nonneg v]

/-- Coordinate formula for `quarterTurnRotation`. -/
lemma quarterTurnRotation_apply (v : EuclideanSpace ℝ (Fin 2)) :
    quarterTurnRotation v = WithLp.toLp 2 ![-v 1, v 0] :=
  rfl

/-- First coordinate of `quarterTurnRotation v` is `-v 1`. -/
@[simp]
lemma quarterTurnRotation_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    quarterTurnRotation v 0 = -v 1 :=
  rfl

/-- Second coordinate of `quarterTurnRotation v` is `v 0`. -/
@[simp]
lemma quarterTurnRotation_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    quarterTurnRotation v 1 = v 0 :=
  rfl

/-- Applying `quarterTurnRotation` twice negates any vector in `EuclideanSpace ℝ (Fin 2)`. -/
lemma quarterTurnRotation_twice (v : EuclideanSpace ℝ (Fin 2)) :
    quarterTurnRotation (quarterTurnRotation v) = -v := by
  ext i
  fin_cases i <;> simp

private lemma norm_sub_quarterTurnRotation_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v - quarterTurnRotation v‖ ^ 2 = 2 * ‖v‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ), Fin.sum_univ_two,
    PiLp.sub_apply, quarterTurnRotation_apply_zero, quarterTurnRotation_apply_one,
    Real.norm_eq_abs, sq_abs]
  ring

private lemma norm_add_quarterTurnRotation_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v + quarterTurnRotation v‖ ^ 2 = 2 * ‖v‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ), Fin.sum_univ_two,
    PiLp.add_apply, quarterTurnRotation_apply_zero, quarterTurnRotation_apply_one,
    Real.norm_eq_abs, sq_abs]
  ring

private lemma trig_fin4_succ (θ₀ : ℝ) (k : Fin 4) :
    Real.cos (θ₀ + ((k + 1 : Fin 4) : ℝ) * (π / 2)) =
      -Real.sin (θ₀ + (k : ℝ) * (π / 2)) ∧
    Real.sin (θ₀ + ((k + 1 : Fin 4) : ℝ) * (π / 2)) =
      Real.cos (θ₀ + (k : ℝ) * (π / 2)) := by
  fin_cases k <;> dsimp
  · constructor
    · rw [← Real.cos_add_pi_div_two]; simp
    · rw [← Real.sin_add_pi_div_two]; simp
  · constructor
    · rw [← Real.cos_add_pi_div_two]; congr 1; simp; ring
    · rw [← Real.sin_add_pi_div_two]; congr 1; simp; ring
  · constructor
    · rw [← Real.cos_add_pi_div_two]; congr 1; ring
    · rw [← Real.sin_add_pi_div_two]; congr 1; ring
  · constructor
    · simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [← Real.cos_add_two_pi, ← Real.cos_add_pi_div_two]
      congr 1; ring
    · simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [← Real.sin_add_two_pi, ← Real.sin_add_pi_div_two]
      congr 1; ring

/-- Quarter-turn rotation permutes the four transceiver pad centers cyclically. -/
theorem transceiverPadCenter_quarterTurn (d : BalloonDimensions) (k : Fin 4) :
    quarterTurnRotation (transceiverPadCenter d k) = transceiverPadCenter d (k + 1) := by
  ext i
  obtain ⟨hc, hs⟩ := trig_fin4_succ (π / 4) k
  fin_cases i
  · simp [transceiverPadCenter_def, hc, mul_neg]
  · simp [transceiverPadCenter_def, hs]

/-- Quarter-turn rotation permutes the four wireless node centers cyclically. -/
theorem wirelessNodeCenter_quarterTurn (r : ℝ) (k : Fin 4) :
    quarterTurnRotation (wirelessNodeCenter r k) = wirelessNodeCenter r (k + 1) := by
  ext i
  obtain ⟨hc, hs⟩ := trig_fin4_succ 0 k
  simp only [zero_add] at hc hs
  fin_cases i
  · simp [wirelessNodeCenter_def, hc, mul_neg]
  · simp [wirelessNodeCenter_def, hs]

/-- Every transceiver pad center lies at distance `d.transceiverAreaDiameter` from the origin. -/
theorem norm_transceiverPadCenter {d : BalloonDimensions}
    (hd : 0 ≤ d.transceiverAreaDiameter) (k : Fin 4) :
    ‖transceiverPadCenter d k‖ = d.transceiverAreaDiameter := by
  have hsq : ‖transceiverPadCenter d k‖ ^ 2 = d.transceiverAreaDiameter ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ), Fin.sum_univ_two,
      transceiverPadCenter_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    calc
      (d.transceiverAreaDiameter * Real.cos (π / 4 + (k : ℝ) * (π / 2))) ^ 2 +
          (d.transceiverAreaDiameter * Real.sin (π / 4 + (k : ℝ) * (π / 2))) ^ 2
        = d.transceiverAreaDiameter ^ 2 *
            (Real.cos (π / 4 + (k : ℝ) * (π / 2)) ^ 2 +
              Real.sin (π / 4 + (k : ℝ) * (π / 2)) ^ 2) := by ring
      _ = d.transceiverAreaDiameter ^ 2 := by
        rw [Real.cos_sq_add_sin_sq, mul_one]
  nlinarith [norm_nonneg (transceiverPadCenter d k)]

/-- Every wireless node center at non-negative radius `r` has Euclidean norm `r`. -/
theorem norm_wirelessNodeCenter {r : ℝ} (hr : 0 ≤ r) (k : Fin 4) :
    ‖wirelessNodeCenter r k‖ = r := by
  have hsq : ‖wirelessNodeCenter r k‖ ^ 2 = r ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ), Fin.sum_univ_two,
      wirelessNodeCenter_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    calc
      (r * Real.cos ((k : ℝ) * (π / 2))) ^ 2 + (r * Real.sin ((k : ℝ) * (π / 2))) ^ 2
        = r ^ 2 * (Real.cos ((k : ℝ) * (π / 2)) ^ 2 + Real.sin ((k : ℝ) * (π / 2)) ^ 2) := by
          ring
      _ = r ^ 2 := by
        rw [Real.cos_sq_add_sin_sq, mul_one]
  nlinarith [norm_nonneg (wirelessNodeCenter r k)]

/-- When $0 < D_l$ and $3 D_l \le D_b$, each closed circular transceiver pad of radius $D_l / 2$
is contained in the circular base disk of radius $D_b / 2$. -/
theorem transceiverPad_subset_baseDisk {d : BalloonDimensions}
    (hd0 : 0 < d.transceiverAreaDiameter) (hd : 3 * d.transceiverAreaDiameter ≤ d.baseDiameter)
    (k : Fin 4) :
    Metric.closedBall (transceiverPadCenter d k) d.transceiverAreaRadius ⊆ balloonBaseDisk d := by
  rw [balloonBaseDisk_def]
  refine Metric.closedBall_subset_closedBall' ?_
  rw [dist_zero_right, norm_transceiverPadCenter hd0.le k,
    BalloonDimensions.transceiverAreaRadius_def, BalloonDimensions.baseRadius_def]
  linarith

/-- For the reference Philips balloon dimensions ($D_b = 90$ cm, $D_l = 30$ cm), every closed
circular transceiver pad lies inside the circular base disk. -/
theorem philipsBalloon_transceiverPad_subset_baseDisk (k : Fin 4) :
    Metric.closedBall (transceiverPadCenter philipsBalloonDimensions k)
      philipsBalloonDimensions.transceiverAreaRadius ⊆
      balloonBaseDisk philipsBalloonDimensions := by
  apply transceiverPad_subset_baseDisk
  · rw [philipsBalloonDimensions_def]; norm_num
  · rw [philipsBalloonDimensions_def]; norm_num

/-- Each open circular transceiver pad of radius $D_l / 2$ is disjoint from the central open
reserve disk of radius $D_l / 2$. -/
theorem transceiverPad_disjoint_centralReserve {d : BalloonDimensions}
    (hd : 0 < d.transceiverAreaDiameter) (k : Fin 4) :
    Disjoint (Metric.ball (transceiverPadCenter d k) d.transceiverAreaRadius)
      (centralReserveOpenDisk d) := by
  rw [centralReserveOpenDisk_def]
  refine Metric.ball_disjoint_ball ?_
  rw [dist_zero_right, norm_transceiverPadCenter hd.le k,
    BalloonDimensions.transceiverAreaRadius_def]
  linarith

private lemma fin4_quarterTurn_sq_dist_ge {f : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ k : Fin 4, quarterTurnRotation (f k) = f (k + 1)) {j k : Fin 4} (hjk : j ≠ k) :
    2 * ‖f 0‖ ^ 2 ≤ ‖f j - f k‖ ^ 2 := by
  have h1 : f 1 = quarterTurnRotation (f 0) := (hf 0).symm
  have h2 : f 2 = -f 0 := by
    rw [show (2 : Fin 4) = 1 + 1 from rfl, ← hf 1, h1, quarterTurnRotation_twice]
  have h3 : f 3 = -quarterTurnRotation (f 0) := by
    rw [show (3 : Fin 4) = 2 + 1 from rfl, ← hf 2, h2, map_neg]
  have hsub : ‖f 0 - quarterTurnRotation (f 0)‖ ^ 2 = 2 * ‖f 0‖ ^ 2 :=
    norm_sub_quarterTurnRotation_sq (f 0)
  have hadd : ‖f 0 + quarterTurnRotation (f 0)‖ ^ 2 = 2 * ‖f 0‖ ^ 2 :=
    norm_add_quarterTurnRotation_sq (f 0)
  have h2norm : ‖(2 : ℝ) • f 0‖ ^ 2 = 4 * ‖f 0‖ ^ 2 := by
    rw [norm_smul, Real.norm_ofNat]
    ring
  have h2rot : ‖(2 : ℝ) • quarterTurnRotation (f 0)‖ ^ 2 = 4 * ‖f 0‖ ^ 2 := by
    rw [norm_smul, Real.norm_ofNat, LinearIsometryEquiv.norm_map]
    ring
  have hnn : 0 ≤ ‖f 0‖ ^ 2 := sq_nonneg _
  fin_cases j <;> fin_cases k <;> dsimp
  · exact absurd rfl hjk
  · rw [h1, hsub]
  · rw [h2, sub_neg_eq_add, ← two_smul ℝ, h2norm]; linarith
  · rw [h3, sub_neg_eq_add, hadd]
  · rw [h1, norm_sub_rev, hsub]
  · exact absurd rfl hjk
  · rw [h1, h2, sub_neg_eq_add, add_comm, hadd]
  · rw [h1, h3, sub_neg_eq_add, ← two_smul ℝ, h2rot]; linarith
  · rw [h2, ← neg_add', norm_neg, ← two_smul ℝ, h2norm]; linarith
  · rw [h2, h1, ← neg_add', norm_neg, hadd]
  · exact absurd rfl hjk
  · rw [h2, h3, sub_neg_eq_add, neg_add_eq_sub, norm_sub_rev, hsub]
  · rw [h3, ← neg_add', norm_neg, add_comm, hadd]
  · rw [h3, h1, ← neg_add', norm_neg, ← two_smul ℝ, h2rot]; linarith
  · rw [h3, h2, sub_neg_eq_add, neg_add_eq_sub, hsub]
  · exact absurd rfl hjk

/-- Distinct open circular transceiver pads of radius $D_l / 2$ are pairwise disjoint. -/
theorem transceiverPad_pairwiseDisjoint {d : BalloonDimensions}
    (hd : 0 < d.transceiverAreaDiameter) {j k : Fin 4} (hjk : j ≠ k) :
    Disjoint (Metric.ball (transceiverPadCenter d j) d.transceiverAreaRadius)
      (Metric.ball (transceiverPadCenter d k) d.transceiverAreaRadius) := by
  refine Metric.ball_disjoint_ball ?_
  rw [BalloonDimensions.transceiverAreaRadius_def, dist_eq_norm]
  have hsq : 2 * ‖transceiverPadCenter d 0‖ ^ 2 ≤
      ‖transceiverPadCenter d j - transceiverPadCenter d k‖ ^ 2 :=
    fin4_quarterTurn_sq_dist_ge (transceiverPadCenter_quarterTurn d) hjk
  rw [norm_transceiverPadCenter hd.le 0] at hsq
  have hle : d.transceiverAreaDiameter ≤
      ‖transceiverPadCenter d j - transceiverPadCenter d k‖ := by
    nlinarith [norm_nonneg (transceiverPadCenter d j - transceiverPadCenter d k)]
  linarith

private lemma fin4_quarterTurn_sum_zero {f : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ k : Fin 4, quarterTurnRotation (f k) = f (k + 1)) :
    ∑ k : Fin 4, f k = 0 := by
  have h1 : f 1 = quarterTurnRotation (f 0) := (hf 0).symm
  have h2 : f 2 = -f 0 := by
    rw [show (2 : Fin 4) = 1 + 1 from rfl, ← hf 1, h1, quarterTurnRotation_twice]
  have h3 : f 3 = -quarterTurnRotation (f 0) := by
    rw [show (3 : Fin 4) = 2 + 1 from rfl, ← hf 2, h2, map_neg]
  rw [Fin.sum_univ_four, h1, h2, h3]
  abel

/-- The four transceiver pad centers sum to zero, reflecting balanced weight distribution. -/
theorem transceiverPadCenter_sum_zero (d : BalloonDimensions) :
    ∑ k : Fin 4, transceiverPadCenter d k = 0 :=
  fin4_quarterTurn_sum_zero (transceiverPadCenter_quarterTurn d)

/-- The four wireless node centers sum to zero, reflecting balanced weight distribution. -/
theorem wirelessNodeCenter_sum_zero (r : ℝ) :
    ∑ k : Fin 4, wirelessNodeCenter r k = 0 :=
  fin4_quarterTurn_sum_zero (wirelessNodeCenter_quarterTurn r)

/-! ### Lambertian Half-Power Identity and Finite-Configuration SINR (Section III) -/

/-- For any half-power semi-angle $\theta_h \in (0, \pi / 2)$, the effective Lambertian order
$m = -\ln 2 / \ln(\cos \theta_h)$ satisfies $(\cos \theta_h)^m = 1 / 2$. -/
theorem cos_rpow_lambertianOrder {θh : ℝ} (h0 : 0 < θh) (hpi : θh < π / 2) :
    Real.cos θh ^ lambertianOrder θh = 1 / 2 := by
  rw [lambertianOrder_def]
  have hcos_pos : 0 < Real.cos θh := Real.cos_pos_of_mem_Ioo ⟨by linarith, hpi⟩
  have hcos_lt : Real.cos θh < 1 := by
    simpa [Real.cos_zero] using
      Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) ⟨h0.le, by linarith⟩ h0
  have hlog_ne : Real.log (Real.cos θh) ≠ 0 := ne_of_lt (Real.log_neg hcos_pos hcos_lt)
  rw [Real.rpow_def_of_pos hcos_pos, mul_div_cancel₀ _ hlog_ne, Real.exp_neg,
    Real.exp_log two_pos, one_div]

private lemma restrict_finsetSum {ι X : Type*} [MeasurableSpace X]
    (s : Finset ι) (μ : ι → Measure X) (A : Set X) :
    (∑ i ∈ s, μ i).restrict A = ∑ i ∈ s, (μ i).restrict A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Measure.restrict_add, ih]

/-- Co-channel interference generated by a finite point configuration $\sum_{i \in s} \delta_{x_i}$
sums $f(x_i)$ over all indices with $x_i \ne 0$. -/
theorem cochannelInterference_finsetSum_dirac {ι X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Zero X] [DecidableEq X]
    (s : Finset ι) (x : ι → X) (f : X → ℝ) :
    cochannelInterference f (∑ i ∈ s, Measure.dirac (x i)) =
      ∑ i ∈ s, if x i = 0 then 0 else f (x i) := by
  rw [cochannelInterference_def, restrict_finsetSum, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    classical
    change ∫ y in ({0}ᶜ : Set X), f y ∂Measure.dirac (x i) = _
    rw [setIntegral_dirac]
    split_ifs with h1 h2 h2
    · exact absurd h2 h1
    · rfl
    · rfl
    · exact absurd (by simpa using h1) h2
  · intro i _
    exact (integrable_dirac (eNorm_lt_top)).restrict

/-- Explicit evaluation of the 1D SINR $\gamma(z)$ on a finite balloon configuration
$\sum_{i \in s} \delta_{x_i}$. -/
theorem sinr1D_finsetSum_dirac {ι : Type*} (h θf β z Ω : ℝ) (s : Finset ι) (x : ι → ℝ) :
    sinr1D h θf β z Ω (∑ i ∈ s, Measure.dirac (x i)) =
      signalGain1D h θf β z /
        ((∑ i ∈ s, if x i = 0 then 0 else interfererKernel1D h θf β z (x i)) + Ω) := by
  rw [sinr1D_def, cochannelInterference_finsetSum_dirac]

/-- Explicit evaluation of the 2D SINR $\gamma(d)$ on a finite balloon configuration
$\sum_{i \in s} \delta_{x_i}$. -/
theorem sinr2D_finsetSum_dirac {ι : Type*} (h θf β : ℝ)
    (d : EuclideanSpace ℝ (Fin 2)) (Ω : ℝ) (s : Finset ι) (x : ι → EuclideanSpace ℝ (Fin 2)) :
    sinr2D h θf β d Ω (∑ i ∈ s, Measure.dirac (x i)) =
      signalGain2D h θf β d /
        ((∑ i ∈ s, if x i = 0 then 0 else interfererKernel2D h θf β d (x i)) + Ω) := by
  rw [sinr2D_def, cochannelInterference_finsetSum_dirac]

/-- For strictly positive noise power $\Omega > 0$, the 1D SINR is nonnegative. -/
theorem sinr1D_nonneg (h θf β z : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) (μ : Measure ℝ) :
    0 ≤ sinr1D h θf β z Ω μ := by
  rw [sinr1D_def]
  exact div_nonneg (signalGain1D_nonneg h θf β z)
    (add_nonneg (cochannelInterference_nonneg (interfererKernel1D_nonneg h θf β z) μ) hΩ.le)

/-- For strictly positive noise power $\Omega > 0$, the 1D SINR is bounded above by the
interference-free signal-to-noise ratio. -/
theorem sinr1D_le_signal_div_noise (h θf β z : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) (μ : Measure ℝ) :
    sinr1D h θf β z Ω μ ≤ signalGain1D h θf β z / Ω := by
  rw [sinr1D_def]
  exact div_le_div_of_nonneg_left (signalGain1D_nonneg h θf β z) hΩ
    (le_add_of_nonneg_left (cochannelInterference_nonneg (interfererKernel1D_nonneg h θf β z) μ))

/-- For strictly positive noise power $\Omega > 0$, the 2D SINR is nonnegative. -/
theorem sinr2D_nonneg (h θf β : ℝ) (d : EuclideanSpace ℝ (Fin 2)) {Ω : ℝ} (hΩ : 0 < Ω)
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ sinr2D h θf β d Ω μ := by
  rw [sinr2D_def]
  exact div_nonneg (signalGain2D_nonneg h θf β d)
    (add_nonneg (cochannelInterference_nonneg (interfererKernel2D_nonneg h θf β d) μ) hΩ.le)

/-- For strictly positive noise power $\Omega > 0$, the 2D SINR is bounded above by the
interference-free signal-to-noise ratio. -/
theorem sinr2D_le_signal_div_noise (h θf β : ℝ) (d : EuclideanSpace ℝ (Fin 2)) {Ω : ℝ}
    (hΩ : 0 < Ω) (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    sinr2D h θf β d Ω μ ≤ signalGain2D h θf β d / Ω := by
  rw [sinr2D_def]
  exact div_le_div_of_nonneg_left (signalGain2D_nonneg h θf β d) hΩ
    (le_add_of_nonneg_left (cochannelInterference_nonneg (interfererKernel2D_nonneg h θf β d) μ))

end Papers.arxiv_1712_04687
