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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for the Li-Fi Balloon and LiBNet Interference Model

This module defines the physical balloon dimensions and hardware payload structures from
Section II (Fig. 1, Tables I–II) and the optical channel, field-of-view (FOV),
co-channel interference, and signal-to-interference-plus-noise-ratio (SINR) quantities from
Section III (Eq. (1), Lemmas 1–2) of Surampudi, Chapalgaonkar, and Arumugam
(`arXiv:1712.04687v1`).

## Main declarations

- `Papers.arxiv_1712_04687.BalloonDimensions`,
  `Papers.arxiv_1712_04687.philipsBalloonDimensions`: balloon physical dimensions (Table I).
- `Papers.arxiv_1712_04687.BalloonHardwareSpec`,
  `Papers.arxiv_1712_04687.philipsBalloonHardware`,
  `Papers.arxiv_1712_04687.philipsBalloonHardware_totalPayload`: balloon component counts and
  masses (Table II), verifying the `6.6` kg total payload.
- `Papers.arxiv_1712_04687.lambertianOrder`,
  `Papers.arxiv_1712_04687.pathLossExponent`: effective Lambertian emission order
  $m = -\ln 2 / \ln(\cos \theta_h)$ and path-loss exponent $\beta = m + 3$.
- `Papers.arxiv_1712_04687.fovIndicator`: photodiode FOV constraint indicator $\rho(D_x)$.
- `Papers.arxiv_1712_04687.signalGain1D`, `Papers.arxiv_1712_04687.interfererKernel1D`,
  `Papers.arxiv_1712_04687.annularKernel1D`, `Papers.arxiv_1712_04687.signalGain2D`,
  `Papers.arxiv_1712_04687.interfererKernel2D`, `Papers.arxiv_1712_04687.annularKernel2D`:
  1D and 2D optical path-loss and annular interference kernels.
- `Papers.arxiv_1712_04687.cochannelInterference`, `Papers.arxiv_1712_04687.sinr1D`,
  `Papers.arxiv_1712_04687.sinr2D`: point-process co-channel interference $\mathcal{I}_x$ and
  SINR $\gamma(z)$ (Eq. (1)).
- `Papers.arxiv_1712_04687.lemma1Formula`, `Papers.arxiv_1712_04687.lemma1PfaffFormula`,
  `Papers.arxiv_1712_04687.lemma2Formula`: closed-form 1D hypergeometric and 2D polar-annular
  mean interference expressions.

## Source correspondence

- `paperballoon.tex` (`arXiv:1712.04687v1`):
  - Section II, Table I: `BalloonDimensions`, `philipsBalloonDimensions`,
    `philipsBalloonDimensions_physicallyConsistent`.
  - Section II, Table II: `BalloonHardwareSpec`, `philipsBalloonHardware`,
    `philipsBalloonHardware_totalPayload`, `philipsBalloonHardware_totalComponentCount`.
  - Section III ($m = -\ln(2)/\ln(\cos(\theta_h))$): `lambertianOrder`, `pathLossExponent`,
    `lambertianOrder_pos`, `three_lt_pathLossExponent`, `one_lt_pathLossExponent`.
  - Section III-B, Eq. (1): `fovIndicator`, `signalGain1D`, `interfererKernel1D`,
    `annularKernel1D`, `signalGain2D`, `interfererKernel2D`, `annularKernel2D`,
    `cochannelInterference`, `sinr1D`, `sinr2D`.
  - Section III-B, Lemmas 1–2: `lemma1Formula`, `lemma1PfaffFormula`, `lemma2Formula`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Real

namespace Papers.arxiv_1712_04687

/-! ### Physical Balloon Dimensions and Hardware Specifications (Section II, Tables I–II) -/

/-- Physical geometric dimensions (in centimetres) of a Li-Fi balloon assembly. -/
@[ext]
structure BalloonDimensions where
  /-- Diameter $D_b$ of the circular base basket (cm). -/
  baseDiameter : ℝ
  /-- Height $h_b$ of the closed basket (cm). -/
  basketHeight : ℝ
  /-- Radius $R$ of the upper balloon sheet (cm). -/
  sheetRadius : ℝ
  /-- Diameter $D_l$ of each circular downlink/uplink transceiver region (cm). -/
  transceiverAreaDiameter : ℝ
  /-- Height $h_l$ of each downlink LED unit (cm). -/
  downlinkLedHeight : ℝ
  /-- Height $h_w$ of each wireless node fixed near the basket roof (cm). -/
  wirelessNodeHeight : ℝ
  /-- Length $l_w$ of each wireless node (cm). -/
  wirelessNodeLength : ℝ
  /-- Width $w_w$ of each wireless node (cm). -/
  wirelessNodeWidth : ℝ

namespace BalloonDimensions

/-- Radius $D_b / 2$ of the circular base basket (cm). -/
def baseRadius (d : BalloonDimensions) : ℝ := d.baseDiameter / 2

/-- Defining equation for `BalloonDimensions.baseRadius`. -/
lemma baseRadius_def (d : BalloonDimensions) : d.baseRadius = d.baseDiameter / 2 := rfl

/-- Radius $D_l / 2$ of each circular downlink/uplink transceiver region (cm). -/
def transceiverAreaRadius (d : BalloonDimensions) : ℝ := d.transceiverAreaDiameter / 2

/-- Defining equation for `BalloonDimensions.transceiverAreaRadius`. -/
lemma transceiverAreaRadius_def (d : BalloonDimensions) :
    d.transceiverAreaRadius = d.transceiverAreaDiameter / 2 := rfl

/-- Basic geometric positivity and containment consistency for balloon dimensions. -/
def physicallyConsistent (d : BalloonDimensions) : Prop :=
  0 < d.baseDiameter ∧ 0 < d.basketHeight ∧ 0 < d.sheetRadius ∧
    0 < d.transceiverAreaDiameter ∧ 0 < d.downlinkLedHeight ∧ 0 < d.wirelessNodeHeight ∧
    0 < d.wirelessNodeLength ∧ 0 < d.wirelessNodeWidth ∧
    d.downlinkLedHeight ≤ d.basketHeight ∧ d.wirelessNodeHeight ≤ d.basketHeight ∧
    d.transceiverAreaDiameter ≤ d.baseDiameter ∧ d.baseRadius < d.sheetRadius

/-- Defining equivalence for `BalloonDimensions.physicallyConsistent`. -/
lemma physicallyConsistent_iff (d : BalloonDimensions) :
    d.physicallyConsistent ↔
      0 < d.baseDiameter ∧ 0 < d.basketHeight ∧ 0 < d.sheetRadius ∧
        0 < d.transceiverAreaDiameter ∧ 0 < d.downlinkLedHeight ∧ 0 < d.wirelessNodeHeight ∧
        0 < d.wirelessNodeLength ∧ 0 < d.wirelessNodeWidth ∧
        d.downlinkLedHeight ≤ d.basketHeight ∧ d.wirelessNodeHeight ≤ d.basketHeight ∧
        d.transceiverAreaDiameter ≤ d.baseDiameter ∧ d.baseRadius < d.sheetRadius :=
  Iff.rfl

end BalloonDimensions

/-- Reference balloon dimensions from Table I (`90, 45, 70, 30, 15, 10, 10, 10` cm). -/
def philipsBalloonDimensions : BalloonDimensions where
  baseDiameter := 90
  basketHeight := 45
  sheetRadius := 70
  transceiverAreaDiameter := 30
  downlinkLedHeight := 15
  wirelessNodeHeight := 10
  wirelessNodeLength := 10
  wirelessNodeWidth := 10

/-- Defining equation for `philipsBalloonDimensions`. -/
lemma philipsBalloonDimensions_def :
    philipsBalloonDimensions =
      { baseDiameter := 90, basketHeight := 45, sheetRadius := 70,
        transceiverAreaDiameter := 30, downlinkLedHeight := 15,
        wirelessNodeHeight := 10, wirelessNodeLength := 10, wirelessNodeWidth := 10 } :=
  rfl

/-- The reference Table I balloon dimensions satisfy all geometric consistency bounds. -/
theorem philipsBalloonDimensions_physicallyConsistent :
    philipsBalloonDimensions.physicallyConsistent := by
  rw [BalloonDimensions.physicallyConsistent_iff, BalloonDimensions.baseRadius_def,
    philipsBalloonDimensions_def]
  norm_num

/-- Component counts and unit masses (in kg) carried by a Li-Fi balloon payload. -/
@[ext]
structure BalloonHardwareSpec where
  /-- Number of downlink Li-Fi LED transmitters. -/
  downlinkTransmitterCount : ℕ
  /-- Unit mass (kg) of a downlink Li-Fi LED transmitter. -/
  downlinkTransmitterMass : ℝ
  /-- Number of central signal-processing modem boards. -/
  modemBoardCount : ℕ
  /-- Unit mass (kg) of a modem board. -/
  modemBoardMass : ℝ
  /-- Number of LED power driver sets. -/
  ledDriverCount : ℕ
  /-- Unit mass (kg) of an LED power driver set. -/
  ledDriverMass : ℝ
  /-- Number of uplink infrared receivers. -/
  uplinkReceiverCount : ℕ
  /-- Unit mass (kg) of an uplink infrared receiver. -/
  uplinkReceiverMass : ℝ
  /-- Number of rechargeable DC power supply units. -/
  dcPowerSupplyCount : ℕ
  /-- Unit mass (kg) of a rechargeable DC power supply unit. -/
  dcPowerSupplyMass : ℝ
  /-- Number of inter-balloon wireless access points. -/
  wirelessNodeCount : ℕ
  /-- Unit mass (kg) of a wireless access point. -/
  wirelessNodeMass : ℝ
  /-- Number of motion and position stabilization sensors. -/
  sensorCount : ℕ
  /-- Unit mass (kg) of a motion and position sensor. -/
  sensorMass : ℝ

namespace BalloonHardwareSpec

/-- Total payload mass (kg) of all hardware components on the balloon. -/
def totalPayload (s : BalloonHardwareSpec) : ℝ :=
  (s.downlinkTransmitterCount : ℝ) * s.downlinkTransmitterMass +
    (s.modemBoardCount : ℝ) * s.modemBoardMass +
    (s.ledDriverCount : ℝ) * s.ledDriverMass +
    (s.uplinkReceiverCount : ℝ) * s.uplinkReceiverMass +
    (s.dcPowerSupplyCount : ℝ) * s.dcPowerSupplyMass +
    (s.wirelessNodeCount : ℝ) * s.wirelessNodeMass +
    (s.sensorCount : ℝ) * s.sensorMass

/-- Defining equation for `BalloonHardwareSpec.totalPayload`. -/
lemma totalPayload_def (s : BalloonHardwareSpec) :
    s.totalPayload =
      (s.downlinkTransmitterCount : ℝ) * s.downlinkTransmitterMass +
        (s.modemBoardCount : ℝ) * s.modemBoardMass +
        (s.ledDriverCount : ℝ) * s.ledDriverMass +
        (s.uplinkReceiverCount : ℝ) * s.uplinkReceiverMass +
        (s.dcPowerSupplyCount : ℝ) * s.dcPowerSupplyMass +
        (s.wirelessNodeCount : ℝ) * s.wirelessNodeMass +
        (s.sensorCount : ℝ) * s.sensorMass :=
  rfl

/-- Total number of discrete hardware units mounted on the balloon. -/
def totalComponentCount (s : BalloonHardwareSpec) : ℕ :=
  s.downlinkTransmitterCount + s.modemBoardCount + s.ledDriverCount +
    s.uplinkReceiverCount + s.dcPowerSupplyCount + s.wirelessNodeCount + s.sensorCount

/-- Defining equation for `BalloonHardwareSpec.totalComponentCount`. -/
lemma totalComponentCount_def (s : BalloonHardwareSpec) :
    s.totalComponentCount =
      s.downlinkTransmitterCount + s.modemBoardCount + s.ledDriverCount +
        s.uplinkReceiverCount + s.dcPowerSupplyCount + s.wirelessNodeCount + s.sensorCount :=
  rfl

end BalloonHardwareSpec

/-- Reference Philips Li-Fi balloon hardware bill of materials from Table II. -/
def philipsBalloonHardware : BalloonHardwareSpec where
  downlinkTransmitterCount := 4
  downlinkTransmitterMass := 0.4
  modemBoardCount := 1
  modemBoardMass := 0.2
  ledDriverCount := 1
  ledDriverMass := 0.3
  uplinkReceiverCount := 4
  uplinkReceiverMass := 0.1
  dcPowerSupplyCount := 1
  dcPowerSupplyMass := 2.0
  wirelessNodeCount := 4
  wirelessNodeMass := 0.5
  sensorCount := 1
  sensorMass := 0.1

/-- Defining equation for `philipsBalloonHardware`. -/
lemma philipsBalloonHardware_def :
    philipsBalloonHardware =
      { downlinkTransmitterCount := 4, downlinkTransmitterMass := 0.4,
        modemBoardCount := 1, modemBoardMass := 0.2,
        ledDriverCount := 1, ledDriverMass := 0.3,
        uplinkReceiverCount := 4, uplinkReceiverMass := 0.1,
        dcPowerSupplyCount := 1, dcPowerSupplyMass := 2.0,
        wirelessNodeCount := 4, wirelessNodeMass := 0.5,
        sensorCount := 1, sensorMass := 0.1 } :=
  rfl

/-- The total payload mass of the Table II balloon hardware specification is `6.6` kg. -/
theorem philipsBalloonHardware_totalPayload :
    philipsBalloonHardware.totalPayload = 6.6 := by
  rw [BalloonHardwareSpec.totalPayload_def, philipsBalloonHardware_def]
  norm_num

/-- The Table II balloon hardware specification comprises `16` individual components. -/
theorem philipsBalloonHardware_totalComponentCount :
    philipsBalloonHardware.totalComponentCount = 16 := by
  rw [BalloonHardwareSpec.totalComponentCount_def, philipsBalloonHardware_def]
  norm_num

/-! ### Lambertian Emission Order, FOV Indicator, and Optical Channel Kernels (Section III) -/

/-- Effective Lambertian emission order $m = -\ln 2 / \ln(\cos \theta_h)$ for half-power
semi-angle $\theta_h$ (in radians). -/
def lambertianOrder (θh : ℝ) : ℝ :=
  -Real.log 2 / Real.log (Real.cos θh)

/-- Defining equation for `lambertianOrder`. -/
lemma lambertianOrder_def (θh : ℝ) :
    lambertianOrder θh = -Real.log 2 / Real.log (Real.cos θh) :=
  rfl

/-- For any half-power semi-angle $\theta_h \in (0, \pi / 2)$, the Lambertian emission order
`lambertianOrder θh` is strictly positive. -/
theorem lambertianOrder_pos {θh : ℝ} (h0 : 0 < θh) (hpi : θh < π / 2) :
    0 < lambertianOrder θh := by
  rw [lambertianOrder_def]
  have hcos_pos : 0 < Real.cos θh := Real.cos_pos_of_mem_Ioo ⟨by linarith, hpi⟩
  have hcos_lt : Real.cos θh < 1 := by
    simpa [Real.cos_zero] using
      Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) ⟨h0.le, by linarith⟩ h0
  have hlog_cos : Real.log (Real.cos θh) < 0 := Real.log_neg hcos_pos hcos_lt
  have hlog_two : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hlog_two) hlog_cos

/-- Path-loss exponent $\beta = m + 3$ associated with half-power semi-angle $\theta_h$. -/
def pathLossExponent (θh : ℝ) : ℝ :=
  lambertianOrder θh + 3

/-- Defining equation for `pathLossExponent`. -/
lemma pathLossExponent_def (θh : ℝ) :
    pathLossExponent θh = lambertianOrder θh + 3 :=
  rfl

/-- For $\theta_h \in (0, \pi / 2)$, the path-loss exponent $\beta = m + 3$ strictly exceeds `3`. -/
theorem three_lt_pathLossExponent {θh : ℝ} (h0 : 0 < θh) (hpi : θh < π / 2) :
    3 < pathLossExponent θh := by
  rw [pathLossExponent_def]
  linarith [lambertianOrder_pos h0 hpi]

/-- For $\theta_h \in (0, \pi / 2)$, the path-loss exponent $\beta = m + 3$ strictly exceeds `1`. -/
theorem one_lt_pathLossExponent {θh : ℝ} (h0 : 0 < θh) (hpi : θh < π / 2) :
    1 < pathLossExponent θh := by
  linarith [three_lt_pathLossExponent h0 hpi]

/-- Photodiode field-of-view (FOV) constraint indicator $\rho(D)$: equals `1` when
$|D| \le h \tan(\theta_f)$ and `0` otherwise. -/
def fovIndicator (h θf d : ℝ) : ℝ :=
  if |d| ≤ h * Real.tan θf then 1 else 0

/-- Defining equation for `fovIndicator`. -/
lemma fovIndicator_def (h θf d : ℝ) :
    fovIndicator h θf d = if |d| ≤ h * Real.tan θf then 1 else 0 :=
  rfl

/-- Evaluation of `fovIndicator` inside the FOV cone $|d| \le h \tan(\theta_f)$. -/
@[simp]
lemma fovIndicator_of_le {h θf d : ℝ} (hd : |d| ≤ h * Real.tan θf) :
    fovIndicator h θf d = 1 := by
  rw [fovIndicator_def]
  split_ifs
  rfl

/-- Evaluation of `fovIndicator` outside the FOV cone $|d| > h \tan(\theta_f)$. -/
@[simp]
lemma fovIndicator_of_gt {h θf d : ℝ} (hd : h * Real.tan θf < |d|) :
    fovIndicator h θf d = 0 := by
  rw [fovIndicator_def]
  split_ifs
  · exact False.elim (not_le.mpr hd ‹_›)
  · rfl

/-- `fovIndicator` is everywhere nonnegative. -/
@[simp]
lemma fovIndicator_nonneg (h θf d : ℝ) : 0 ≤ fovIndicator h θf d := by
  rw [fovIndicator_def]
  split_ifs <;> norm_num

/-- `fovIndicator` is bounded above by `1`. -/
lemma fovIndicator_le_one (h θf d : ℝ) : fovIndicator h θf d ≤ 1 := by
  rw [fovIndicator_def]
  split_ifs <;> norm_num

/-- `fovIndicator h θf` is Borel measurable on `ℝ`. -/
@[fun_prop]
lemma measurable_fovIndicator (h θf : ℝ) : Measurable (fovIndicator h θf) := by
  have heq : fovIndicator h θf =
      ({d : ℝ | |d| ≤ h * Real.tan θf}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext d
    rw [fovIndicator_def, indicator_apply]
    rfl
  rw [heq]
  exact measurable_const.indicator (isClosed_le continuous_abs continuous_const).measurableSet

/-- Desired signal channel gain $(z^2 + h^2)^{-\beta} \rho(z)$ from the tagged balloon at the
origin to a 1D victim at coordinate $z$. -/
def signalGain1D (h θf β z : ℝ) : ℝ :=
  (z ^ 2 + h ^ 2) ^ (-β) * fovIndicator h θf z

/-- Defining equation for `signalGain1D`. -/
lemma signalGain1D_def (h θf β z : ℝ) :
    signalGain1D h θf β z = (z ^ 2 + h ^ 2) ^ (-β) * fovIndicator h θf z :=
  rfl

/-- `signalGain1D` is nonnegative everywhere. -/
@[simp]
lemma signalGain1D_nonneg (h θf β z : ℝ) : 0 ≤ signalGain1D h θf β z := by
  rw [signalGain1D_def]
  exact mul_nonneg (Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _)
    (fovIndicator_nonneg h θf z)

/-- Co-channel interference kernel $((x + z)^2 + h^2)^{-\beta} \rho(x + z)$ in 1D (Eq. (1)). -/
def interfererKernel1D (h θf β z x : ℝ) : ℝ :=
  ((x + z) ^ 2 + h ^ 2) ^ (-β) * fovIndicator h θf (x + z)

/-- Defining equation for `interfererKernel1D`. -/
lemma interfererKernel1D_def (h θf β z x : ℝ) :
    interfererKernel1D h θf β z x = ((x + z) ^ 2 + h ^ 2) ^ (-β) * fovIndicator h θf (x + z) :=
  rfl

/-- `interfererKernel1D` is nonnegative everywhere. -/
@[simp]
lemma interfererKernel1D_nonneg (h θf β z x : ℝ) : 0 ≤ interfererKernel1D h θf β z x := by
  rw [interfererKernel1D_def]
  exact mul_nonneg (Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _)
    (fovIndicator_nonneg h θf (x + z))

/-- `interfererKernel1D h θf β z` is Borel measurable on `ℝ`. -/
@[fun_prop]
lemma measurable_interfererKernel1D (h θf β z : ℝ) : Measurable (interfererKernel1D h θf β z) := by
  have heq : interfererKernel1D h θf β z =
      fun x ↦ ((x + z) ^ 2 + h ^ 2) ^ (-β) * fovIndicator h θf (x + z) := rfl
  rw [heq]
  exact ((((measurable_id.add_const z).pow_const 2).add_const (h ^ 2)).pow_const (-β)).mul
    ((measurable_fovIndicator h θf).comp (measurable_id.add_const z))

/-- Victim-centered 1D annular interference kernel equal to $(x^2 + h^2)^{-\beta}$ on
$z \le |x| \le h \tan(\theta_f)$ and `0` elsewhere. -/
def annularKernel1D (h θf β z x : ℝ) : ℝ :=
  if z ≤ |x| ∧ |x| ≤ h * Real.tan θf then (x ^ 2 + h ^ 2) ^ (-β) else 0

/-- Defining equation for `annularKernel1D`. -/
lemma annularKernel1D_def (h θf β z x : ℝ) :
    annularKernel1D h θf β z x =
      if z ≤ |x| ∧ |x| ≤ h * Real.tan θf then (x ^ 2 + h ^ 2) ^ (-β) else 0 :=
  rfl

/-- `annularKernel1D` is nonnegative everywhere. -/
@[simp]
lemma annularKernel1D_nonneg (h θf β z x : ℝ) : 0 ≤ annularKernel1D h θf β z x := by
  rw [annularKernel1D_def]
  split_ifs
  · exact Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _
  · exact le_rfl

/-- `annularKernel1D h θf β z` is Borel measurable on `ℝ`. -/
@[fun_prop]
lemma measurable_annularKernel1D (h θf β z : ℝ) : Measurable (annularKernel1D h θf β z) := by
  have hset : MeasurableSet {x : ℝ | z ≤ |x| ∧ |x| ≤ h * Real.tan θf} :=
    (isClosed_le continuous_const continuous_abs).measurableSet.inter
      (isClosed_le continuous_abs continuous_const).measurableSet
  have heq : annularKernel1D h θf β z =
      ({x : ℝ | z ≤ |x| ∧ |x| ≤ h * Real.tan θf}).indicator (fun x ↦ (x ^ 2 + h ^ 2) ^ (-β)) := by
    ext x
    rw [annularKernel1D_def, indicator_apply]
    rfl
  rw [heq]
  exact (((measurable_id.pow_const 2).add_const (h ^ 2)).pow_const (-β)).indicator hset

/-- Desired signal channel gain $(\|d\|^2 + h^2)^{-\beta} \rho(\|d\|)$ in 2D (Fig. 3). -/
def signalGain2D (h θf β : ℝ) (d : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (‖d‖ ^ 2 + h ^ 2) ^ (-β) * fovIndicator h θf ‖d‖

/-- Defining equation for `signalGain2D`. -/
lemma signalGain2D_def (h θf β : ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    signalGain2D h θf β d = (‖d‖ ^ 2 + h ^ 2) ^ (-β) * fovIndicator h θf ‖d‖ :=
  rfl

/-- `signalGain2D` is nonnegative everywhere. -/
@[simp]
lemma signalGain2D_nonneg (h θf β : ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ signalGain2D h θf β d := by
  rw [signalGain2D_def]
  exact mul_nonneg (Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _)
    (fovIndicator_nonneg h θf ‖d‖)

/-- Co-channel interference kernel $(\|p + d\|^2 + h^2)^{-\beta} \rho(\|p + d\|)$ in 2D. -/
def interfererKernel2D (h θf β : ℝ) (d p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (‖p + d‖ ^ 2 + h ^ 2) ^ (-β) * fovIndicator h θf ‖p + d‖

/-- Defining equation for `interfererKernel2D`. -/
lemma interfererKernel2D_def (h θf β : ℝ) (d p : EuclideanSpace ℝ (Fin 2)) :
    interfererKernel2D h θf β d p =
      (‖p + d‖ ^ 2 + h ^ 2) ^ (-β) * fovIndicator h θf ‖p + d‖ :=
  rfl

/-- `interfererKernel2D` is nonnegative everywhere. -/
@[simp]
lemma interfererKernel2D_nonneg (h θf β : ℝ) (d p : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ interfererKernel2D h θf β d p := by
  rw [interfererKernel2D_def]
  exact mul_nonneg (Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _)
    (fovIndicator_nonneg h θf ‖p + d‖)

/-- `interfererKernel2D h θf β d` is Borel measurable on `EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop]
lemma measurable_interfererKernel2D (h θf β : ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    Measurable (interfererKernel2D h θf β d) := by
  have hnorm : Measurable fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p + d‖ :=
    continuous_norm.measurable.comp (measurable_id.add_const d)
  have heq : interfererKernel2D h θf β d =
      fun p ↦ (‖p + d‖ ^ 2 + h ^ 2) ^ (-β) * fovIndicator h θf ‖p + d‖ := rfl
  rw [heq]
  exact (((hnorm.pow_const 2).add_const (h ^ 2)).pow_const (-β)).mul
    ((measurable_fovIndicator h θf).comp hnorm)

/-- Victim-centered 2D annular interference kernel equal to $(\|p\|^2 + h^2)^{-\beta}$ on
$z \le \|p\| \le h \tan(\theta_f)$ and `0` elsewhere (`Lemma 2`). -/
def annularKernel2D (h θf β z : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if z ≤ ‖p‖ ∧ ‖p‖ ≤ h * Real.tan θf then (‖p‖ ^ 2 + h ^ 2) ^ (-β) else 0

/-- Defining equation for `annularKernel2D`. -/
lemma annularKernel2D_def (h θf β z : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    annularKernel2D h θf β z p =
      if z ≤ ‖p‖ ∧ ‖p‖ ≤ h * Real.tan θf then (‖p‖ ^ 2 + h ^ 2) ^ (-β) else 0 :=
  rfl

/-- `annularKernel2D` is nonnegative everywhere. -/
@[simp]
lemma annularKernel2D_nonneg (h θf β z : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ annularKernel2D h θf β z p := by
  rw [annularKernel2D_def]
  split_ifs
  · exact Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _
  · exact le_rfl

/-- `annularKernel2D h θf β z` is Borel measurable on `EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop]
lemma measurable_annularKernel2D (h θf β z : ℝ) : Measurable (annularKernel2D h θf β z) := by
  have hset : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) | z ≤ ‖p‖ ∧ ‖p‖ ≤ h * Real.tan θf} :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have heq : annularKernel2D h θf β z =
      ({p : EuclideanSpace ℝ (Fin 2) | z ≤ ‖p‖ ∧ ‖p‖ ≤ h * Real.tan θf}).indicator
        (fun p ↦ (‖p‖ ^ 2 + h ^ 2) ^ (-β)) := by
    ext p
    rw [annularKernel2D_def, indicator_apply]
    rfl
  rw [heq]
  exact (((continuous_norm.measurable.pow_const 2).add_const (h ^ 2)).pow_const (-β)).indicator hset

/-! ### Co-Channel Interference, SINR (Eq. (1)), and Closed-Form Expressions -/

/-- Aggregate co-channel interference $\mathcal{I} = \sum_{x \in \psi \setminus \{0\}} f(x)$
generated by a point configuration $\mu$ on $X$, expressed as the integral of $f$ against
$\mu$ restricted to $\{0\}^c$. -/
def cochannelInterference {X : Type*} [MeasurableSpace X] [Zero X]
    (f : X → ℝ) (μ : Measure X) : ℝ :=
  ∫ x, f x ∂(μ.restrict ({0}ᶜ))

/-- Defining equation for `cochannelInterference`. -/
lemma cochannelInterference_def {X : Type*} [MeasurableSpace X] [Zero X]
    (f : X → ℝ) (μ : Measure X) :
    cochannelInterference f μ = ∫ x, f x ∂(μ.restrict ({0}ᶜ)) :=
  rfl

/-- Co-channel interference vanishes for the empty point configuration `0`. -/
@[simp]
lemma cochannelInterference_zero {X : Type*} [MeasurableSpace X] [Zero X] (f : X → ℝ) :
    cochannelInterference f (0 : Measure X) = 0 := by
  simp [cochannelInterference_def]

/-- Co-channel interference is nonnegative whenever the kernel `f` is nonnegative. -/
lemma cochannelInterference_nonneg {X : Type*} [MeasurableSpace X] [Zero X]
    {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (μ : Measure X) :
    0 ≤ cochannelInterference f μ := by
  rw [cochannelInterference_def]
  exact integral_nonneg hf

/-- Signal-to-interference-plus-noise ratio $\gamma(z)$ in the 1D LiBNet (Eq. (1)). -/
def sinr1D (h θf β z Ω : ℝ) (μ : Measure ℝ) : ℝ :=
  signalGain1D h θf β z / (cochannelInterference (interfererKernel1D h θf β z) μ + Ω)

/-- Defining equation for `sinr1D`. -/
lemma sinr1D_def (h θf β z Ω : ℝ) (μ : Measure ℝ) :
    sinr1D h θf β z Ω μ =
      signalGain1D h θf β z / (cochannelInterference (interfererKernel1D h θf β z) μ + Ω) :=
  rfl

/-- Signal-to-interference-plus-noise ratio $\gamma(d)$ in the 2D LiBNet (Fig. 3). -/
def sinr2D (h θf β : ℝ) (d : EuclideanSpace ℝ (Fin 2)) (Ω : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  signalGain2D h θf β d / (cochannelInterference (interfererKernel2D h θf β d) μ + Ω)

/-- Defining equation for `sinr2D`. -/
lemma sinr2D_def (h θf β : ℝ) (d : EuclideanSpace ℝ (Fin 2)) (Ω : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    sinr2D h θf β d Ω μ =
      signalGain2D h θf β d / (cochannelInterference (interfererKernel2D h θf β d) μ + Ω) :=
  rfl

/-- Closed-form hypergeometric expression appearing in Lemma 1. -/
def lemma1Formula (lam h θf β z : ℝ) : ℝ :=
  lam * (h ^ (1 - 2 * β) * Real.tan θf *
    ordinaryHypergeometric (1 / 2) β (3 / 2) (-(Real.tan θf ^ 2)) -
    z * h ^ (-2 * β) * ordinaryHypergeometric (1 / 2) β (3 / 2) (-(z ^ 2 / h ^ 2)))

/-- Defining equation for `lemma1Formula`. -/
lemma lemma1Formula_def (lam h θf β z : ℝ) :
    lemma1Formula lam h θf β z =
      lam * (h ^ (1 - 2 * β) * Real.tan θf *
        ordinaryHypergeometric (1 / 2) β (3 / 2) (-(Real.tan θf ^ 2)) -
        z * h ^ (-2 * β) * ordinaryHypergeometric (1 / 2) β (3 / 2) (-(z ^ 2 / h ^ 2))) :=
  rfl

/-- Pfaff-continued hypergeometric form of Lemma 1 valid for all $\theta_f \in [0, \pi / 2)$
and all $z \ge 0$ without unit-disk restriction on $\tan \theta_f$ or $z / h$. -/
def lemma1PfaffFormula (lam h θf β z : ℝ) : ℝ :=
  lam * h ^ (1 - 2 * β) *
    (Real.sin θf * ordinaryHypergeometric (1 / 2) (3 / 2 - β) (3 / 2) (Real.sin θf ^ 2) -
      (z / Real.sqrt (z ^ 2 + h ^ 2)) *
        ordinaryHypergeometric (1 / 2) (3 / 2 - β) (3 / 2) (z ^ 2 / (z ^ 2 + h ^ 2)))

/-- Defining equation for `lemma1PfaffFormula`. -/
lemma lemma1PfaffFormula_def (lam h θf β z : ℝ) :
    lemma1PfaffFormula lam h θf β z =
      lam * h ^ (1 - 2 * β) *
        (Real.sin θf * ordinaryHypergeometric (1 / 2) (3 / 2 - β) (3 / 2) (Real.sin θf ^ 2) -
          (z / Real.sqrt (z ^ 2 + h ^ 2)) *
            ordinaryHypergeometric (1 / 2) (3 / 2 - β) (3 / 2) (z ^ 2 / (z ^ 2 + h ^ 2))) :=
  rfl

/-- Closed-form polar-annular expression appearing in Lemma 2. -/
def lemma2Formula (lam h θf β z : ℝ) : ℝ :=
  lam * (π * (h ^ 2 + z ^ 2) ^ (1 - β) / (β - 1) -
    π * h ^ (2 - 2 * β) * Real.cos θf ^ (2 * β - 2) / (β - 1))

/-- Defining equation for `lemma2Formula`. -/
lemma lemma2Formula_def (lam h θf β z : ℝ) :
    lemma2Formula lam h θf β z =
      lam * (π * (h ^ 2 + z ^ 2) ^ (1 - β) / (β - 1) -
        π * h ^ (2 - 2 * β) * Real.cos θf ^ (2 * β - 2) / (β - 1)) :=
  rfl

end Papers.arxiv_1712_04687
