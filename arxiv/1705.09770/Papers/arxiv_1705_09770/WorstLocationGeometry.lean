module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Hazim Shakhatreh, Abdallah Khreishah, Bo Ji,
"Providing Wireless Coverage to High-rise Buildings Using UAVs",
arXiv:1705.09770 (v1), https://arxiv.org/abs/1705.09770.
Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1705_09770.SystemModel

/-!
# Worst-Location Building Geometry and dB Power Model (Section IV.A)

This module formalizes the geometric setup, dB transmit-power definitions (Equations (6)–(7)),
angle-parameterized Outdoor-Indoor path loss (Equation (8)), and Pythagorean horizontal distance
formulas (Equations (11)–(12)) from Section IV.A of Shakhatreh, Khreishah, and Ji
(`arXiv:1705.09770v1`).

## Main declarations

* `Papers.arxiv_1705_09770.midBuildingUav`, `worstCorner00`, `worstCorner10`, `worstCorner01`,
  `worstCorner11`: mid-building UAV placement and the four back-wall corners, with symmetry lemmas.
* `Papers.arxiv_1705_09770.indoorDist2D_le_worstCorner00`, `abs_midBuildingUav_alt_sub_le`,
  `distHoriz_midBuildingUav_le_worstCorner00`, `dist3D_midBuildingUav_le_worstCorner00`: box-wide
  dominance of the back-wall corners for $d_{2D}$, $|\Delta z|$, $d_H$, and $d_{3D}$.
* `Papers.arxiv_1705_09770.dist3D_midBuildingUav_vertical_le_zero`,
  `cosIncidentAngle_midBuildingUav_zero_le_vertical`,
  `incidentAngle_midBuildingUav_vertical_le_zero`, `userPathLoss_midBuildingUav_vertical_le_zero`,
  `ituUserPathLoss_midBuildingUav_back_vertical_le_worstCorner00`: vertical-segment dominance.
* `Papers.arxiv_1705_09770.backMidBottom_mem_buildingBox`,
  `incidentAngle_midBuildingUav_worstCorner00_lt_backMid`, `disproof_worstCorner_maxIncidentAngle`:
  refutation of box-wide incident-angle dominance at the back-wall corners (`ICC.tex:138`; the
  companion module `WorstLocationOpt` refutes box-wide path-loss dominance at Theorem 1).
* `Papers.arxiv_1705_09770.minTransmitPowerDb`, `minReceivedPowerDb`, `caseOne*`: Equations
  (6)–(7) and benchmark parameters.
* `Papers.arxiv_1705_09770.anglePathLoss`, `optCornerHorizDist`, `optBuildingHorizDist`:
  angle-parameterized path loss, Pythagorean distance/angle identities, and height monotonicity.

## Source correspondence

* Section IV.A: mid-building placement, back-wall
  corner symmetry, distance dominance, vertical dominance, and incident-angle refutation.
* Section IV.A, Equations (6)–(8) and (11)–(12): dB power model, `anglePathLoss`,
  `optCornerHorizDist`, `optBuildingHorizDist`, Pythagorean derivation, and height monotonicity.

## Formalization notes

* Section IV.A (`ICC.tex:138`) states that the four back-wall corners maximize $\theta_i$ and path
  loss across the building. For every building with $y_b > 0$ and $z_b > 0$, the back-wall midpoint
  $(x_b, 0.5 y_b, 0) \in \mathrm{buildingBox}(x_b, y_b, z_b)$ has strictly larger incident angle
  than `worstCorner00 x_b` (`incidentAngle_midBuildingUav_worstCorner00_lt_backMid`,
  `disproof_worstCorner_maxIncidentAngle`).
-/

public section

namespace Papers.arxiv_1705_09770

/-! ### Mid-Building UAV Placement and Back-Wall Building Corners -/

/-- UAV 3D placement $(x_{\mathrm{UAV}}, 0.5 y_b, 0.5 z_b)$ centered along width and height. -/
def midBuildingUav (x_UAV y_b z_b : ℝ) : ℝ × ℝ × ℝ := (x_UAV, 0.5 * y_b, 0.5 * z_b)
/-- Unfolding lemma for `midBuildingUav`. -/
theorem midBuildingUav_def (x_UAV y_b z_b : ℝ) :
    midBuildingUav x_UAV y_b z_b = (x_UAV, 0.5 * y_b, 0.5 * z_b) := by rfl
/-- First coordinate ($x$-coordinate) of `midBuildingUav`. -/
@[simp, grind =]
theorem midBuildingUav_fst (x_UAV y_b z_b : ℝ) : (midBuildingUav x_UAV y_b z_b).1 = x_UAV := by rfl
/-- Second coordinate ($y$-coordinate) of `midBuildingUav`. -/
@[simp, grind =]
theorem midBuildingUav_snd_fst (x_UAV y_b z_b : ℝ) :
    (midBuildingUav x_UAV y_b z_b).2.1 = 0.5 * y_b := by rfl
/-- Third coordinate ($z$-coordinate) of `midBuildingUav`. -/
@[simp, grind =]
theorem midBuildingUav_snd_snd (x_UAV y_b z_b : ℝ) :
    (midBuildingUav x_UAV y_b z_b).2.2 = 0.5 * z_b := by rfl

/-- The back-left bottom corner $(x_b, 0, 0)$ of the building. -/
def worstCorner00 (x_b : ℝ) : ℝ × ℝ × ℝ := (x_b, 0, 0)
/-- The back-right bottom corner $(x_b, y_b, 0)$ of the building. -/
def worstCorner10 (x_b y_b : ℝ) : ℝ × ℝ × ℝ := (x_b, y_b, 0)
/-- The back-left top corner $(x_b, 0, z_b)$ of the building. -/
def worstCorner01 (x_b z_b : ℝ) : ℝ × ℝ × ℝ := (x_b, 0, z_b)
/-- The back-right top corner $(x_b, y_b, z_b)$ of the building. -/
def worstCorner11 (x_b y_b z_b : ℝ) : ℝ × ℝ × ℝ := (x_b, y_b, z_b)
/-- Unfolding lemma for `worstCorner00`. -/
theorem worstCorner00_def (x_b : ℝ) : worstCorner00 x_b = (x_b, 0, 0) := by rfl
/-- Unfolding lemma for `worstCorner10`. -/
theorem worstCorner10_def (x_b y_b : ℝ) : worstCorner10 x_b y_b = (x_b, y_b, 0) := by rfl
/-- Unfolding lemma for `worstCorner01`. -/
theorem worstCorner01_def (x_b z_b : ℝ) : worstCorner01 x_b z_b = (x_b, 0, z_b) := by rfl
/-- Unfolding lemma for `worstCorner11`. -/
theorem worstCorner11_def (x_b y_b z_b : ℝ) : worstCorner11 x_b y_b z_b = (x_b, y_b, z_b) := by rfl

/-- The corner $(x_b, 0, 0)$ belongs to `buildingBox x_b y_b z_b` for $x_b, y_b, z_b \ge 0$. -/
theorem worstCorner00_mem_buildingBox {x_b y_b z_b : ℝ}
    (hx : 0 ≤ x_b) (hy : 0 ≤ y_b) (hz : 0 ≤ z_b) :
    worstCorner00 x_b ∈ buildingBox x_b y_b z_b := by simp [worstCorner00, hx, hy, hz]
/-- The corner $(x_b, y_b, 0)$ belongs to `buildingBox x_b y_b z_b` for $x_b, y_b, z_b \ge 0$. -/
theorem worstCorner10_mem_buildingBox {x_b y_b z_b : ℝ}
    (hx : 0 ≤ x_b) (hy : 0 ≤ y_b) (hz : 0 ≤ z_b) :
    worstCorner10 x_b y_b ∈ buildingBox x_b y_b z_b := by simp [worstCorner10, hx, hy, hz]
/-- The corner $(x_b, 0, z_b)$ belongs to `buildingBox x_b y_b z_b` for $x_b, y_b, z_b \ge 0$. -/
theorem worstCorner01_mem_buildingBox {x_b y_b z_b : ℝ}
    (hx : 0 ≤ x_b) (hy : 0 ≤ y_b) (hz : 0 ≤ z_b) :
    worstCorner01 x_b z_b ∈ buildingBox x_b y_b z_b := by simp [worstCorner01, hx, hy, hz]
/-- The corner $(x_b, y_b, z_b)$ belongs to `buildingBox x_b y_b z_b` for $x_b, y_b, z_b \ge 0$. -/
theorem worstCorner11_mem_buildingBox {x_b y_b z_b : ℝ}
    (hx : 0 ≤ x_b) (hy : 0 ≤ y_b) (hz : 0 ≤ z_b) :
    worstCorner11 x_b y_b z_b ∈ buildingBox x_b y_b z_b := by simp [worstCorner11, hx, hy, hz]
/-- The back-wall bottom midpoint $(x_b, 0.5 y_b, 0)$ lies in `buildingBox x_b y_b z_b`. -/
theorem backMidBottom_mem_buildingBox {x_b y_b z_b : ℝ}
    (hx : 0 ≤ x_b) (hy : 0 ≤ y_b) (hz : 0 ≤ z_b) :
    (x_b, 0.5 * y_b, 0) ∈ buildingBox x_b y_b z_b := by
  rw [mem_buildingBox_iff]; exact ⟨⟨hx, le_rfl⟩, ⟨by linarith, by linarith⟩, ⟨le_rfl, hz⟩⟩

/-- The 2D indoor penetration distance at `worstCorner00 x_b` is $x_b$. -/
@[simp, grind =]
theorem indoorDist2D_worstCorner00 (x_b : ℝ) : indoorDist2D (worstCorner00 x_b) = x_b := by
  simp [worstCorner00]
/-- The 2D indoor penetration distance at `worstCorner10 x_b y_b` is $x_b$. -/
@[simp, grind =]
theorem indoorDist2D_worstCorner10 (x_b y_b : ℝ) : indoorDist2D (worstCorner10 x_b y_b) = x_b := by
  simp [worstCorner10]
/-- The 2D indoor penetration distance at `worstCorner01 x_b z_b` is $x_b$. -/
@[simp, grind =]
theorem indoorDist2D_worstCorner01 (x_b z_b : ℝ) : indoorDist2D (worstCorner01 x_b z_b) = x_b := by
  simp [worstCorner01]
/-- The 2D indoor penetration distance at `worstCorner11 x_b y_b z_b` is $x_b$. -/
@[simp, grind =]
theorem indoorDist2D_worstCorner11 (x_b y_b z_b : ℝ) :
    indoorDist2D (worstCorner11 x_b y_b z_b) = x_b := by simp [worstCorner11]

/-- Symmetry of `distHoriz` from `midBuildingUav` to `worstCorner10` and `worstCorner00`. -/
@[simp, grind =]
theorem distHoriz_midBuildingUav_worstCorner10 (x_UAV x_b y_b z_b : ℝ) :
    distHoriz (midBuildingUav x_UAV y_b z_b) (worstCorner10 x_b y_b) =
      distHoriz (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) := by
  rw [distHoriz_def, distHoriz_def]; unfold midBuildingUav worstCorner10 worstCorner00
  congr 1; ring
/-- Symmetry of `distHoriz` from `midBuildingUav` to `worstCorner01` and `worstCorner00`. -/
@[simp, grind =]
theorem distHoriz_midBuildingUav_worstCorner01 (x_UAV x_b y_b z_b : ℝ) :
    distHoriz (midBuildingUav x_UAV y_b z_b) (worstCorner01 x_b z_b) =
      distHoriz (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) := by
  rw [distHoriz_def, distHoriz_def]; rfl
/-- Symmetry of `distHoriz` from `midBuildingUav` to `worstCorner11` and `worstCorner00`. -/
@[simp, grind =]
theorem distHoriz_midBuildingUav_worstCorner11 (x_UAV x_b y_b z_b : ℝ) :
    distHoriz (midBuildingUav x_UAV y_b z_b) (worstCorner11 x_b y_b z_b) =
      distHoriz (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) := by
  rw [distHoriz_def, distHoriz_def]; unfold midBuildingUav worstCorner11 worstCorner00
  congr 1; ring

/-- Symmetry of `dist3D` from `midBuildingUav` to `worstCorner10` and `worstCorner00`. -/
@[simp, grind =]
theorem dist3D_midBuildingUav_worstCorner10 (x_UAV x_b y_b z_b : ℝ) :
    dist3D (midBuildingUav x_UAV y_b z_b) (worstCorner10 x_b y_b) =
      dist3D (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) := by
  rw [dist3D_def, dist3D_def]; unfold midBuildingUav worstCorner10 worstCorner00; congr 1; ring
/-- Symmetry of `dist3D` from `midBuildingUav` to `worstCorner01` and `worstCorner00`. -/
@[simp, grind =]
theorem dist3D_midBuildingUav_worstCorner01 (x_UAV x_b y_b z_b : ℝ) :
    dist3D (midBuildingUav x_UAV y_b z_b) (worstCorner01 x_b z_b) =
      dist3D (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) := by
  rw [dist3D_def, dist3D_def]; unfold midBuildingUav worstCorner01 worstCorner00; congr 1; ring
/-- Symmetry of `dist3D` from `midBuildingUav` to `worstCorner11` and `worstCorner00`. -/
@[simp, grind =]
theorem dist3D_midBuildingUav_worstCorner11 (x_UAV x_b y_b z_b : ℝ) :
    dist3D (midBuildingUav x_UAV y_b z_b) (worstCorner11 x_b y_b z_b) =
      dist3D (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) := by
  rw [dist3D_def, dist3D_def]; unfold midBuildingUav worstCorner11 worstCorner00; congr 1; ring

/-- Symmetry of `cosIncidentAngle` from `midBuildingUav` to `worstCorner10` and `worstCorner00`. -/
@[simp, grind =]
theorem cosIncidentAngle_midBuildingUav_worstCorner10 (x_UAV x_b y_b z_b : ℝ) :
    cosIncidentAngle (midBuildingUav x_UAV y_b z_b) (worstCorner10 x_b y_b) =
      cosIncidentAngle (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) := by
  simp [cosIncidentAngle_def]
/-- Symmetry of `cosIncidentAngle` from `midBuildingUav` to `worstCorner01` and `worstCorner00`. -/
@[simp, grind =]
theorem cosIncidentAngle_midBuildingUav_worstCorner01 (x_UAV x_b y_b z_b : ℝ) :
    cosIncidentAngle (midBuildingUav x_UAV y_b z_b) (worstCorner01 x_b z_b) =
      cosIncidentAngle (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) := by
  simp [cosIncidentAngle_def]
/-- Symmetry of `cosIncidentAngle` from `midBuildingUav` to `worstCorner11` and `worstCorner00`. -/
@[simp, grind =]
theorem cosIncidentAngle_midBuildingUav_worstCorner11 (x_UAV x_b y_b z_b : ℝ) :
    cosIncidentAngle (midBuildingUav x_UAV y_b z_b) (worstCorner11 x_b y_b z_b) =
      cosIncidentAngle (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) := by
  simp [cosIncidentAngle_def]

/-- Symmetry of `sinIncidentAngle` from `midBuildingUav` to `worstCorner10` and `worstCorner00`. -/
@[simp, grind =]
theorem sinIncidentAngle_midBuildingUav_worstCorner10 (x_UAV x_b y_b z_b : ℝ) :
    sinIncidentAngle (midBuildingUav x_UAV y_b z_b) (worstCorner10 x_b y_b) =
      sinIncidentAngle (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) := by
  rw [sinIncidentAngle_def, sinIncidentAngle_def, dist3D_midBuildingUav_worstCorner10]; rfl
/-- Symmetry of `sinIncidentAngle` from `midBuildingUav` to `worstCorner01` and `worstCorner00`. -/
@[simp, grind =]
theorem sinIncidentAngle_midBuildingUav_worstCorner01 (x_UAV x_b y_b z_b : ℝ) :
    sinIncidentAngle (midBuildingUav x_UAV y_b z_b) (worstCorner01 x_b z_b) =
      sinIncidentAngle (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) := by
  rw [sinIncidentAngle_def, sinIncidentAngle_def, dist3D_midBuildingUav_worstCorner01]
  congr 1; simp only [midBuildingUav_snd_snd, worstCorner01, worstCorner00, sub_zero]
  rw [show 0.5 * z_b - z_b = -(0.5 * z_b) by ring, abs_neg]
/-- Symmetry of `sinIncidentAngle` from `midBuildingUav` to `worstCorner11` and `worstCorner00`. -/
@[simp, grind =]
theorem sinIncidentAngle_midBuildingUav_worstCorner11 (x_UAV x_b y_b z_b : ℝ) :
    sinIncidentAngle (midBuildingUav x_UAV y_b z_b) (worstCorner11 x_b y_b z_b) =
      sinIncidentAngle (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) := by
  rw [sinIncidentAngle_def, sinIncidentAngle_def, dist3D_midBuildingUav_worstCorner11]
  congr 1; simp only [midBuildingUav_snd_snd, worstCorner11, worstCorner00, sub_zero]
  rw [show 0.5 * z_b - z_b = -(0.5 * z_b) by ring, abs_neg]

/-- Symmetry of `incidentAngle` from `midBuildingUav` to `worstCorner10` and `worstCorner00`. -/
@[simp, grind =]
theorem incidentAngle_midBuildingUav_worstCorner10 (x_UAV x_b y_b z_b : ℝ) :
    incidentAngle (midBuildingUav x_UAV y_b z_b) (worstCorner10 x_b y_b) =
      incidentAngle (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) := by
  simp [incidentAngle_def]
/-- Symmetry of `incidentAngle` from `midBuildingUav` to `worstCorner01` and `worstCorner00`. -/
@[simp, grind =]
theorem incidentAngle_midBuildingUav_worstCorner01 (x_UAV x_b y_b z_b : ℝ) :
    incidentAngle (midBuildingUav x_UAV y_b z_b) (worstCorner01 x_b z_b) =
      incidentAngle (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) := by
  simp [incidentAngle_def]
/-- Symmetry of `incidentAngle` from `midBuildingUav` to `worstCorner11` and `worstCorner00`. -/
@[simp, grind =]
theorem incidentAngle_midBuildingUav_worstCorner11 (x_UAV x_b y_b z_b : ℝ) :
    incidentAngle (midBuildingUav x_UAV y_b z_b) (worstCorner11 x_b y_b z_b) =
      incidentAngle (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) := by
  simp [incidentAngle_def]

/-- Symmetry of `userPathLoss` from `midBuildingUav` to `worstCorner10` and `worstCorner00`. -/
@[simp, grind =]
theorem userPathLoss_midBuildingUav_worstCorner10
    (w f_Ghz g1 g2 g3 g4 x_UAV x_b y_b z_b d2D : ℝ) :
    userPathLoss w f_Ghz g1 g2 g3 g4 (midBuildingUav x_UAV y_b z_b) (worstCorner10 x_b y_b) d2D =
      userPathLoss w f_Ghz g1 g2 g3 g4 (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) d2D := by
  simp [userPathLoss_def]
/-- Symmetry of `userPathLoss` from `midBuildingUav` to `worstCorner01` and `worstCorner00`. -/
@[simp, grind =]
theorem userPathLoss_midBuildingUav_worstCorner01
    (w f_Ghz g1 g2 g3 g4 x_UAV x_b y_b z_b d2D : ℝ) :
    userPathLoss w f_Ghz g1 g2 g3 g4 (midBuildingUav x_UAV y_b z_b) (worstCorner01 x_b z_b) d2D =
      userPathLoss w f_Ghz g1 g2 g3 g4 (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) d2D := by
  simp [userPathLoss_def]
/-- Symmetry of `userPathLoss` from `midBuildingUav` to `worstCorner11` and `worstCorner00`. -/
@[simp, grind =]
theorem userPathLoss_midBuildingUav_worstCorner11
    (w f_Ghz g1 g2 g3 g4 x_UAV x_b y_b z_b d2D : ℝ) :
    userPathLoss w f_Ghz g1 g2 g3 g4
        (midBuildingUav x_UAV y_b z_b) (worstCorner11 x_b y_b z_b) d2D =
      userPathLoss w f_Ghz g1 g2 g3 g4 (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) d2D := by
  simp [userPathLoss_def]

/-- Symmetry of `ituUserPathLoss` from `midBuildingUav` to `worstCorner10` and `worstCorner00`. -/
@[simp, grind =]
theorem ituUserPathLoss_midBuildingUav_worstCorner10 (x_UAV x_b y_b z_b : ℝ) :
    ituUserPathLoss (midBuildingUav x_UAV y_b z_b) (worstCorner10 x_b y_b) =
      ituUserPathLoss (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) := by
  simp [ituUserPathLoss_def]
/-- Symmetry of `ituUserPathLoss` from `midBuildingUav` to `worstCorner01` and `worstCorner00`. -/
@[simp, grind =]
theorem ituUserPathLoss_midBuildingUav_worstCorner01 (x_UAV x_b y_b z_b : ℝ) :
    ituUserPathLoss (midBuildingUav x_UAV y_b z_b) (worstCorner01 x_b z_b) =
      ituUserPathLoss (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) := by
  simp [ituUserPathLoss_def]
/-- Symmetry of `ituUserPathLoss` from `midBuildingUav` to `worstCorner11` and `worstCorner00`. -/
@[simp, grind =]
theorem ituUserPathLoss_midBuildingUav_worstCorner11 (x_UAV x_b y_b z_b : ℝ) :
    ituUserPathLoss (midBuildingUav x_UAV y_b z_b) (worstCorner11 x_b y_b z_b) =
      ituUserPathLoss (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) := by
  simp [ituUserPathLoss_def]

/-! ### Dominance Over the Building Box and Vertical Segments -/

/-- Every $p \in \mathrm{buildingBox}(x_b, y_b, z_b)$ has `indoorDist2D` at most that of
`worstCorner00 x_b`. -/
theorem indoorDist2D_le_worstCorner00 {x_b y_b z_b : ℝ} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ buildingBox x_b y_b z_b) : indoorDist2D p ≤ indoorDist2D (worstCorner00 x_b) := by
  rw [mem_buildingBox_iff] at hp; rw [indoorDist2D_def, indoorDist2D_worstCorner00]; exact hp.1.2

private theorem sq_half_sub_le_sq_half {L u : ℝ} (hu0 : 0 ≤ u) (huL : u ≤ L) :
    (0.5 * L - u) ^ 2 ≤ (0.5 * L - 0) ^ 2 := by
  have hid : (0.5 * L - 0) ^ 2 - (0.5 * L - u) ^ 2 = u * (L - u) := by ring
  linarith [mul_nonneg hu0 (sub_nonneg.mpr huL)]

/-- For $z \in [0, z_b]$, the altitude difference $|0.5 z_b - z|$ is maximized at $z = 0$. -/
theorem abs_midBuildingUav_alt_sub_le {x_UAV y_b z_b z : ℝ} (hz0 : 0 ≤ z) (hzz : z ≤ z_b) :
    |(midBuildingUav x_UAV y_b z_b).2.2 - z| ≤ |(midBuildingUav x_UAV y_b z_b).2.2 - 0| := by
  simp only [midBuildingUav_snd_snd, ← sq_le_sq]; exact sq_half_sub_le_sq_half hz0 hzz

/-- When $x_{\mathrm{UAV}} \le 0$, every $p \in \mathrm{buildingBox}(x_b, y_b, z_b)$ has 2D
horizontal distance from `midBuildingUav x_UAV y_b z_b` at most that of `worstCorner00 x_b`. -/
theorem distHoriz_midBuildingUav_le_worstCorner00 {x_UAV x_b y_b z_b : ℝ} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ buildingBox x_b y_b z_b) (hx : x_UAV ≤ 0) :
    distHoriz (midBuildingUav x_UAV y_b z_b) p ≤
      distHoriz (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) := by
  rw [mem_buildingBox_iff] at hp; rw [distHoriz_def, distHoriz_def]
  unfold midBuildingUav worstCorner00; apply Real.sqrt_le_sqrt
  have hdiff : (x_UAV - x_b) ^ 2 - (x_UAV - p.1) ^ 2 =
      (x_b - p.1) * (x_b + p.1 - 2 * x_UAV) := by ring
  have h1 : 0 ≤ x_b - p.1 := sub_nonneg.mpr hp.1.2
  have h2 : 0 ≤ x_b + p.1 - 2 * x_UAV := by linarith [hp.1.1, hp.1.2]
  linarith [mul_nonneg h1 h2, sq_half_sub_le_sq_half hp.2.1.1 hp.2.1.2]

/-- When $x_{\mathrm{UAV}} \le 0$, every $p \in \mathrm{buildingBox}(x_b, y_b, z_b)$ has 3D
Euclidean distance from `midBuildingUav x_UAV y_b z_b` at most that of `worstCorner00 x_b`. -/
theorem dist3D_midBuildingUav_le_worstCorner00 {x_UAV x_b y_b z_b : ℝ} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ buildingBox x_b y_b z_b) (hx : x_UAV ≤ 0) :
    dist3D (midBuildingUav x_UAV y_b z_b) p ≤
      dist3D (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) := by
  rw [dist3D_eq_sqrt_distHoriz_sq_add_alt_sq,
    dist3D_eq_sqrt_distHoriz_sq_add_alt_sq _ (worstCorner00 x_b)]
  apply Real.sqrt_le_sqrt
  have hdH := distHoriz_midBuildingUav_le_worstCorner00 hp hx
  have h0 := distHoriz_nonneg (midBuildingUav x_UAV y_b z_b) p
  have hdH_sq : distHoriz (midBuildingUav x_UAV y_b z_b) p ^ 2 ≤
      distHoriz (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) ^ 2 := by nlinarith
  rw [mem_buildingBox_iff] at hp
  have hz_sq : ((midBuildingUav x_UAV y_b z_b).2.2 - p.2.2) ^ 2 ≤
      ((midBuildingUav x_UAV y_b z_b).2.2 - (worstCorner00 x_b).2.2) ^ 2 :=
    sq_half_sub_le_sq_half hp.2.2.1 hp.2.2.2
  linarith

/-- Along any vertical segment $(x, y, z)$ with $z \in [0, z_b]$, `dist3D` from
`midBuildingUav x_UAV y_b z_b` is maximized at $z = 0$. -/
theorem dist3D_midBuildingUav_vertical_le_zero {x_UAV y_b z_b x y z : ℝ}
    (hz0 : 0 ≤ z) (hzz : z ≤ z_b) :
    dist3D (midBuildingUav x_UAV y_b z_b) (x, y, z) ≤
      dist3D (midBuildingUav x_UAV y_b z_b) (x, y, 0) := by
  rw [dist3D_def, dist3D_def]; unfold midBuildingUav; apply Real.sqrt_le_sqrt
  linarith [sq_half_sub_le_sq_half hz0 hzz]

/-- Along any vertical segment $(x, y, z)$ with $z \in [0, z_b]$ and positive 3D distance at $z$,
`cosIncidentAngle` from `midBuildingUav x_UAV y_b z_b` is minimized at $z = 0$. -/
theorem cosIncidentAngle_midBuildingUav_zero_le_vertical {x_UAV y_b z_b x y z : ℝ}
    (hz0 : 0 ≤ z) (hzz : z ≤ z_b) (hd : 0 < dist3D (midBuildingUav x_UAV y_b z_b) (x, y, z)) :
    cosIncidentAngle (midBuildingUav x_UAV y_b z_b) (x, y, 0) ≤
      cosIncidentAngle (midBuildingUav x_UAV y_b z_b) (x, y, z) := by
  rw [cosIncidentAngle_def, cosIncidentAngle_def]
  have hdH : distHoriz (midBuildingUav x_UAV y_b z_b) (x, y, 0) =
      distHoriz (midBuildingUav x_UAV y_b z_b) (x, y, z) := by simp [distHoriz_def]
  rw [hdH]
  exact div_le_div_of_nonneg_left (distHoriz_nonneg _ _) hd
    (dist3D_midBuildingUav_vertical_le_zero hz0 hzz)

/-- Along any vertical segment $(x, y, z)$ with $z \in [0, z_b]$ and positive 3D distance at $z$,
`incidentAngle` from `midBuildingUav x_UAV y_b z_b` is maximized at $z = 0$. -/
theorem incidentAngle_midBuildingUav_vertical_le_zero {x_UAV y_b z_b x y z : ℝ}
    (hz0 : 0 ≤ z) (hzz : z ≤ z_b) (hd : 0 < dist3D (midBuildingUav x_UAV y_b z_b) (x, y, z)) :
    incidentAngle (midBuildingUav x_UAV y_b z_b) (x, y, z) ≤
      incidentAngle (midBuildingUav x_UAV y_b z_b) (x, y, 0) := by
  rw [incidentAngle_def, incidentAngle_def]
  exact Real.arccos_le_arccos (cosIncidentAngle_midBuildingUav_zero_le_vertical hz0 hzz hd)

/-- Along any vertical segment $(x, y, z)$ with $z \in [0, z_b]$ and positive 3D distance at $z$,
`userPathLoss` (for $w \ge 0$ and $g_3 \ge 0$) is maximized at $z = 0$. -/
theorem userPathLoss_midBuildingUav_vertical_le_zero
    {w f_Ghz g1 g2 g3 g4 x_UAV y_b z_b x y z d2D : ℝ}
    (hw : 0 ≤ w) (hg3 : 0 ≤ g3) (hz0 : 0 ≤ z) (hzz : z ≤ z_b)
    (hd : 0 < dist3D (midBuildingUav x_UAV y_b z_b) (x, y, z)) :
    userPathLoss w f_Ghz g1 g2 g3 g4 (midBuildingUav x_UAV y_b z_b) (x, y, z) d2D ≤
      userPathLoss w f_Ghz g1 g2 g3 g4 (midBuildingUav x_UAV y_b z_b) (x, y, 0) d2D := by
  rw [userPathLoss_def, userPathLoss_def, outdoorIndoorPathLoss_eq, outdoorIndoorPathLoss_eq]
  have hd_le := dist3D_midBuildingUav_vertical_le_zero (x_UAV := x_UAV) (y_b := y_b)
    (x := x) (y := y) hz0 hzz
  have hF := mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10) hd hd_le) hw
  have hcos_le := cosIncidentAngle_midBuildingUav_zero_le_vertical hz0 hzz hd
  have hcos_le_one := cosIncidentAngle_le_one (midBuildingUav x_UAV y_b z_b) (x, y, z)
  have hsq : (1 - cosIncidentAngle (midBuildingUav x_UAV y_b z_b) (x, y, z)) ^ 2 ≤
      (1 - cosIncidentAngle (midBuildingUav x_UAV y_b z_b) (x, y, 0)) ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hsq hg3]

/-- Along the back vertical edge $(x_b, 0, z)$ with $z \in [0, z_b]$ and $x_{\mathrm{UAV}} \ne x_b$,
`ituUserPathLoss` is maximized at `worstCorner00 x_b`. -/
theorem ituUserPathLoss_midBuildingUav_back_vertical_le_worstCorner00
    {x_UAV x_b y_b z_b z : ℝ} (hx : x_UAV ≠ x_b) (hz0 : 0 ≤ z) (hzz : z ≤ z_b) :
    ituUserPathLoss (midBuildingUav x_UAV y_b z_b) (x_b, 0, z) ≤
      ituUserPathLoss (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) := by
  rw [ituUserPathLoss_def, ituUserPathLoss_def, worstCorner00_def,
    indoorDist2D_apply, indoorDist2D_apply]
  exact userPathLoss_midBuildingUav_vertical_le_zero (le_of_lt ituW_pos) (le_of_lt ituG3_pos)
    hz0 hzz (dist3D_pos_of_distHoriz_pos (distHoriz_pos_of_x_ne hx))

/-! ### Refutation of Box-Wide Incident-Angle Dominance at the Back-Wall Corners -/

/-- For any building with $y_b > 0$ and $z_b > 0$ and any $x_{\mathrm{UAV}}, x_b \in \mathbb{R}$,
the back-wall bottom midpoint $(x_b, 0.5 y_b, 0)$ has strictly larger `incidentAngle` from
`midBuildingUav x_UAV y_b z_b` than `worstCorner00 x_b`. -/
theorem incidentAngle_midBuildingUav_worstCorner00_lt_backMid
    {x_UAV x_b y_b z_b : ℝ} (hy : 0 < y_b) (hz : 0 < z_b) :
    incidentAngle (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) <
      incidentAngle (midBuildingUav x_UAV y_b z_b) (x_b, 0.5 * y_b, 0) := by
  let uav := midBuildingUav x_UAV y_b z_b
  let dH1 := distHoriz uav (x_b, 0.5 * y_b, 0)
  let dH2 := distHoriz uav (worstCorner00 x_b)
  have hdH1_lt : dH1 < dH2 := by
    change distHoriz uav (x_b, 0.5 * y_b, 0) < distHoriz uav (worstCorner00 x_b)
    rw [distHoriz_def, distHoriz_def]; apply Real.sqrt_lt_sqrt (by positivity)
    simp only [uav, midBuildingUav, worstCorner00]; nlinarith
  have h1 : incidentAngle uav (worstCorner00 x_b) =
      Real.arccos (dH2 / Real.sqrt (dH2 ^ 2 + (0.5 * z_b) ^ 2)) := by
    rw [incidentAngle_def, cosIncidentAngle_def, dist3D_eq_sqrt_distHoriz_sq_add_alt_sq]
    simp [uav, dH2, worstCorner00]
  have h2 : incidentAngle uav (x_b, 0.5 * y_b, 0) =
      Real.arccos (dH1 / Real.sqrt (dH1 ^ 2 + (0.5 * z_b) ^ 2)) := by
    rw [incidentAngle_def, cosIncidentAngle_def, dist3D_eq_sqrt_distHoriz_sq_add_alt_sq]
    simp [uav, dH1]
  rw [h1, h2]
  exact arccos_cos_horizDist_strictAnti (by linarith) (distHoriz_nonneg _ _) hdH1_lt

/-- Disproof of box-wide incident-angle dominance at the back-wall corners: for every building
with $x_b \ge 0$, $y_b > 0$, $z_b > 0$ and any $x_{\mathrm{UAV}}$, there exists
$p \in \mathrm{buildingBox}(x_b, y_b, z_b)$ with strictly larger `incidentAngle` than
`worstCorner00 x_b`. -/
theorem disproof_worstCorner_maxIncidentAngle
    {x_UAV x_b y_b z_b : ℝ} (hx : 0 ≤ x_b) (hy : 0 < y_b) (hz : 0 < z_b) :
    ∃ p ∈ buildingBox x_b y_b z_b,
      incidentAngle (midBuildingUav x_UAV y_b z_b) (worstCorner00 x_b) <
        incidentAngle (midBuildingUav x_UAV y_b z_b) p :=
  ⟨(x_b, 0.5 * y_b, 0), backMidBottom_mem_buildingBox hx (le_of_lt hy) (le_of_lt hz),
    incidentAngle_midBuildingUav_worstCorner00_lt_backMid hy hz⟩

/-! ### Minimum Transmit Power and Received Power in dB -/

/-- Minimum UAV transmit power in dB: $P_{t,\min}(\mathrm{dB}) = P_{r,\mathrm{th}} + L_i$. -/
def minTransmitPowerDb (P_r_th L_i : ℝ) : ℝ := P_r_th + L_i
/-- Unfolding lemma for `minTransmitPowerDb`. -/
theorem minTransmitPowerDb_def (P_r_th L_i : ℝ) :
    minTransmitPowerDb P_r_th L_i = P_r_th + L_i := by rfl

/-- Minimum received power threshold in dB: $P_{r,\mathrm{th}}(\mathrm{dB}) = N +
\gamma_{\mathrm{th}}$. -/
def minReceivedPowerDb (N_dBm gamma_th_dB : ℝ) : ℝ := N_dBm + gamma_th_dB
/-- Unfolding lemma for `minReceivedPowerDb`. -/
theorem minReceivedPowerDb_def (N_dBm gamma_th_dB : ℝ) :
    minReceivedPowerDb N_dBm gamma_th_dB = N_dBm + gamma_th_dB := by rfl

/-- Minimum transmit power in dB: $P_{t,\min}(\mathrm{dB}) = N + \gamma_{\mathrm{th}} + L_i$. -/
@[simp, grind =]
theorem minTransmitPowerDb_minReceivedPowerDb (N_dBm gamma_th_dB L_i : ℝ) :
    minTransmitPowerDb (minReceivedPowerDb N_dBm gamma_th_dB) L_i =
      N_dBm + gamma_th_dB + L_i := by rfl

/-- Benchmark noise power $N = -120$ dBm for worst-location building coverage. -/
def caseOneNoiseDbm : ℝ := -120
/-- Benchmark SNR threshold $\gamma_{\mathrm{th}} = 10$ dB for worst-location coverage. -/
def caseOneSnrThresholdDb : ℝ := 10
/-- Benchmark minimum received power threshold $P_{r,\mathrm{th}} = -110$ dBm. -/
def caseOneMinReceivedPowerDb : ℝ := minReceivedPowerDb caseOneNoiseDbm caseOneSnrThresholdDb
/-- Benchmark building depth $x_b = 20$ meters. -/
def caseOneBuildingDepth : ℝ := 20
/-- Benchmark building width $y_b = 50$ meters. -/
def caseOneBuildingWidth : ℝ := 50
/-- Unfolding lemma for `caseOneNoiseDbm`. -/
theorem caseOneNoiseDbm_def : caseOneNoiseDbm = -120 := by rfl
/-- Unfolding lemma for `caseOneSnrThresholdDb`. -/
theorem caseOneSnrThresholdDb_def : caseOneSnrThresholdDb = 10 := by rfl
/-- Unfolding lemma for `caseOneMinReceivedPowerDb`. -/
theorem caseOneMinReceivedPowerDb_def :
    caseOneMinReceivedPowerDb = minReceivedPowerDb caseOneNoiseDbm caseOneSnrThresholdDb := by rfl
/-- Numerical evaluation of `caseOneMinReceivedPowerDb` to $-110$ dBm. -/
@[simp, grind =]
theorem caseOneMinReceivedPowerDb_eq : caseOneMinReceivedPowerDb = -110 := by
  norm_num [caseOneMinReceivedPowerDb, minReceivedPowerDb, caseOneNoiseDbm, caseOneSnrThresholdDb]
/-- Unfolding lemma for `caseOneBuildingDepth`. -/
theorem caseOneBuildingDepth_def : caseOneBuildingDepth = 20 := by rfl
/-- Unfolding lemma for `caseOneBuildingWidth`. -/
theorem caseOneBuildingWidth_def : caseOneBuildingWidth = 50 := by rfl

/-! ### Angle-Parameterized Path Loss and Pythagorean Placement Geometry -/

/-- Outdoor-Indoor path loss $L_i(\Delta h_i, \theta_i)$ parameterized by altitude difference
$\Delta h_i$ and incident angle $\theta_i$. -/
noncomputable def anglePathLoss (w f_Ghz g1 g2 g3 g4 deltaH d2D theta : ℝ) : ℝ :=
  w * Real.logb 10 (deltaH / Real.sin theta) + w * Real.logb 10 f_Ghz + g1 +
    g2 + g3 * (1 - Real.cos theta) ^ 2 + g4 * d2D
/-- Unfolding lemma for `anglePathLoss`. -/
theorem anglePathLoss_def (w f_Ghz g1 g2 g3 g4 deltaH d2D theta : ℝ) :
    anglePathLoss w f_Ghz g1 g2 g3 g4 deltaH d2D theta =
      w * Real.logb 10 (deltaH / Real.sin theta) + w * Real.logb 10 f_Ghz + g1 +
        g2 + g3 * (1 - Real.cos theta) ^ 2 + g4 * d2D := by rfl

/-- `anglePathLoss` coincides with `outdoorIndoorPathLoss` at $d_{3D} = \Delta h / \sin \theta$
and $\cos \theta$. -/
theorem anglePathLoss_eq_outdoorIndoorPathLoss (w f_Ghz g1 g2 g3 g4 deltaH d2D theta : ℝ) :
    anglePathLoss w f_Ghz g1 g2 g3 g4 deltaH d2D theta =
      outdoorIndoorPathLoss w f_Ghz g1 g2 g3 g4
        (deltaH / Real.sin theta) (Real.cos theta) d2D := by
  unfold anglePathLoss; rw [outdoorIndoorPathLoss_eq]; ring

/-- When $z_{\mathrm{UAV}} \ne z_i$, the incident angle $\theta_i$ lies in $(0, \pi / 2]$. -/
theorem incidentAngle_mem_Ioc_of_alt_ne {uav user : ℝ × ℝ × ℝ} (hz : uav.2.2 ≠ user.2.2) :
    incidentAngle uav user ∈ Set.Ioc 0 (Real.pi / 2) := by
  refine ⟨?_, (incidentAngle_mem_Icc uav user).2⟩
  rw [incidentAngle_def, Real.arccos_pos, cosIncidentAngle_def]
  have hne : uav ≠ user := fun h ↦ hz (congrArg (fun p ↦ p.2.2) h)
  rw [div_lt_one (dist3D_pos_of_ne hne), dist3D_eq_sqrt_distHoriz_sq_add_alt_sq]
  have halt : 0 < (uav.2.2 - user.2.2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hz)
  exact (Real.lt_sqrt (distHoriz_nonneg uav user)).mpr (by linarith)

/-- When $z_{\mathrm{UAV}} \ne z_i$, `anglePathLoss` at $\Delta h_i = |z_{\mathrm{UAV}} - z_i|$
and $\theta_i = \mathrm{incidentAngle}(uav, user)$ recovers `userPathLoss`. -/
theorem anglePathLoss_incidentAngle_eq_userPathLoss
    (w f_Ghz g1 g2 g3 g4 : ℝ) {uav user : ℝ × ℝ × ℝ} (hz : uav.2.2 ≠ user.2.2) (d2D : ℝ) :
    anglePathLoss w f_Ghz g1 g2 g3 g4 |uav.2.2 - user.2.2| d2D (incidentAngle uav user) =
      userPathLoss w f_Ghz g1 g2 g3 g4 uav user d2D := by
  have hne : uav ≠ user := fun h ↦ hz (congrArg (fun p ↦ p.2.2) h)
  rw [anglePathLoss_eq_outdoorIndoorPathLoss, userPathLoss_def, cos_incidentAngle,
    sin_incidentAngle hne, ← dist3D_eq_altDiff_div_sinIncidentAngle hz]

/-- Horizontal distance $d_H = \sqrt{(0.5 z_b / \tan \theta)^2 - (0.5 y_b)^2}$ along the $x$-axis
between the UAV and the back wall $x = x_b$ at angle $\theta$. -/
noncomputable def optCornerHorizDist (z_b y_b theta : ℝ) : ℝ :=
  Real.sqrt ((0.5 * z_b / Real.tan theta) ^ 2 - (0.5 * y_b) ^ 2)
/-- Unfolding lemma for `optCornerHorizDist`. -/
theorem optCornerHorizDist_def (z_b y_b theta : ℝ) :
    optCornerHorizDist z_b y_b theta =
      Real.sqrt ((0.5 * z_b / Real.tan theta) ^ 2 - (0.5 * y_b) ^ 2) := by rfl

/-- Optimal horizontal distance $d_{\mathrm{opt}} = \mathrm{optCornerHorizDist}(z_b, y_b, \theta)
- x_b$ between the UAV and the front wall $x = 0$. -/
noncomputable def optBuildingHorizDist (z_b y_b x_b theta : ℝ) : ℝ :=
  optCornerHorizDist z_b y_b theta - x_b
/-- Unfolding lemma for `optBuildingHorizDist`. -/
theorem optBuildingHorizDist_def (z_b y_b x_b theta : ℝ) :
    optBuildingHorizDist z_b y_b x_b theta = optCornerHorizDist z_b y_b theta - x_b := by rfl

/-- Nonnegativity of `optCornerHorizDist`. -/
theorem optCornerHorizDist_nonneg (z_b y_b theta : ℝ) :
    0 ≤ optCornerHorizDist z_b y_b theta := Real.sqrt_nonneg _

/-- Placing the UAV at $x_{\mathrm{UAV}} = -\mathrm{optBuildingHorizDist}(z_b, y_b, x_b, \theta)$
yields $x_b - x_{\mathrm{UAV}} = \mathrm{optCornerHorizDist}(z_b, y_b, \theta)$. -/
theorem sub_neg_optBuildingHorizDist (z_b y_b x_b theta : ℝ) :
    x_b - -optBuildingHorizDist z_b y_b x_b theta = optCornerHorizDist z_b y_b theta := by
  unfold optBuildingHorizDist; ring

private theorem sqrt_div_tan_sq_add_sq {a theta : ℝ} (ha : 0 < a)
    (htheta : theta ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.sqrt ((a / Real.tan theta) ^ 2 + a ^ 2) = a / Real.sin theta := by
  have hsin_pos : 0 < Real.sin theta :=
    Real.sin_pos_of_pos_of_lt_pi htheta.1 (by linarith [Real.pi_pos, htheta.2])
  have hcos_pos : 0 < Real.cos theta :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, htheta.1], htheta.2⟩
  rw [Real.tan_eq_sin_div_cos]
  have hid : (a / (Real.sin theta / Real.cos theta)) ^ 2 + a ^ 2 = (a / Real.sin theta) ^ 2 := by
    have hpyth := Real.sin_sq_add_cos_sq theta
    have hsin_ne : Real.sin theta ≠ 0 := ne_of_gt hsin_pos
    have hcos_ne : Real.cos theta ≠ 0 := ne_of_gt hcos_pos
    field_simp; nlinarith
  rw [hid]; exact Real.sqrt_sq (by positivity)

/-- Trigonometric identity $\arccos((a / \tan \theta) / \sqrt{(a / \tan \theta)^2 + a^2}) = \theta$
for $a > 0$ and $\theta \in (0, \pi / 2)$. -/
theorem arccos_div_tan_eq {a theta : ℝ} (ha : 0 < a)
    (htheta : theta ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.arccos ((a / Real.tan theta) / Real.sqrt ((a / Real.tan theta) ^ 2 + a ^ 2)) = theta := by
  rw [sqrt_div_tan_sq_add_sq ha htheta, Real.tan_eq_sin_div_cos]
  have hsin_ne : Real.sin theta ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi htheta.1 (by linarith [Real.pi_pos, htheta.2]))
  have hcos_ne : Real.cos theta ≠ 0 :=
    ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, htheta.1], htheta.2⟩)
  have ha_ne : a ≠ 0 := ne_of_gt ha
  rw [show (a / (Real.sin theta / Real.cos theta)) / (a / Real.sin theta) = Real.cos theta by
    field_simp]
  exact Real.arccos_cos (le_of_lt htheta.1) (by linarith [Real.pi_pos, htheta.2])

/-- Pythagorean relationship for `optBuildingHorizDist`: placing the UAV at
`midBuildingUav (-optBuildingHorizDist z_b y_b x_b theta) y_b z_b` produces 2D horizontal distance
$d_H = 0.5 z_b / \tan \theta$ to `worstCorner00 x_b`. -/
theorem distHoriz_midBuildingUav_optBuildingHorizDist {z_b y_b x_b theta : ℝ}
    (hz : 0 ≤ z_b) (htheta : theta ∈ Set.Ioo 0 (Real.pi / 2))
    (hy : (0.5 * y_b) ^ 2 ≤ (0.5 * z_b / Real.tan theta) ^ 2) :
    distHoriz (midBuildingUav (-optBuildingHorizDist z_b y_b x_b theta) y_b z_b)
        (worstCorner00 x_b) =
      0.5 * z_b / Real.tan theta := by
  rw [distHoriz_def]; unfold midBuildingUav worstCorner00 optBuildingHorizDist optCornerHorizDist
  have hrad :
      (-(Real.sqrt ((0.5 * z_b / Real.tan theta) ^ 2 - (0.5 * y_b) ^ 2) - x_b) - x_b) ^ 2 +
        (0.5 * y_b - 0) ^ 2 =
      Real.sqrt ((0.5 * z_b / Real.tan theta) ^ 2 - (0.5 * y_b) ^ 2) ^ 2 + (0.5 * y_b) ^ 2 := by
    ring
  rw [hrad, Real.sq_sqrt (sub_nonneg.mpr hy), sub_add_cancel]
  have htan_pos : 0 < Real.tan theta := Real.tan_pos_of_pos_of_lt_pi_div_two htheta.1 htheta.2
  exact Real.sqrt_sq (by positivity)

/-- Placing the UAV at `midBuildingUav (-optBuildingHorizDist z_b y_b x_b theta) y_b z_b` produces
3D Euclidean distance $d_{3D} = 0.5 z_b / \sin \theta$ to `worstCorner00 x_b`. -/
theorem dist3D_midBuildingUav_optBuildingHorizDist {z_b y_b x_b theta : ℝ}
    (hz : 0 < z_b) (htheta : theta ∈ Set.Ioo 0 (Real.pi / 2))
    (hy : (0.5 * y_b) ^ 2 ≤ (0.5 * z_b / Real.tan theta) ^ 2) :
    dist3D (midBuildingUav (-optBuildingHorizDist z_b y_b x_b theta) y_b z_b)
        (worstCorner00 x_b) =
      0.5 * z_b / Real.sin theta := by
  rw [dist3D_eq_sqrt_distHoriz_sq_add_alt_sq,
    distHoriz_midBuildingUav_optBuildingHorizDist (le_of_lt hz) htheta hy,
    midBuildingUav_snd_snd, worstCorner00_def, sub_zero]
  exact sqrt_div_tan_sq_add_sq (by linarith) htheta

/-- Placing the UAV at `midBuildingUav (-optBuildingHorizDist z_b y_b x_b theta) y_b z_b` achieves
exact incident angle $\theta$ at `worstCorner00 x_b` (and by symmetry at all four corners). -/
theorem incidentAngle_midBuildingUav_optBuildingHorizDist {z_b y_b x_b theta : ℝ}
    (hz : 0 < z_b) (htheta : theta ∈ Set.Ioo 0 (Real.pi / 2))
    (hy : (0.5 * y_b) ^ 2 ≤ (0.5 * z_b / Real.tan theta) ^ 2) :
    incidentAngle (midBuildingUav (-optBuildingHorizDist z_b y_b x_b theta) y_b z_b)
        (worstCorner00 x_b) =
      theta := by
  rw [incidentAngle_def, cosIncidentAngle_def, dist3D_eq_sqrt_distHoriz_sq_add_alt_sq,
    distHoriz_midBuildingUav_optBuildingHorizDist (le_of_lt hz) htheta hy,
    midBuildingUav_snd_snd, worstCorner00_def, sub_zero]
  exact arccos_div_tan_eq (by linarith) htheta

/-- As the height $z_b$ of the building increases, `optCornerHorizDist` strictly increases. -/
theorem optCornerHorizDist_strictMono_height {z_b1 z_b2 y_b theta : ℝ}
    (hz1 : 0 ≤ z_b1) (h12 : z_b1 < z_b2) (htheta : theta ∈ Set.Ioo 0 (Real.pi / 2))
    (hy : (0.5 * y_b) ^ 2 ≤ (0.5 * z_b1 / Real.tan theta) ^ 2) :
    optCornerHorizDist z_b1 y_b theta < optCornerHorizDist z_b2 y_b theta := by
  unfold optCornerHorizDist; apply Real.sqrt_lt_sqrt (sub_nonneg.mpr hy)
  have htan_pos : 0 < Real.tan theta := Real.tan_pos_of_pos_of_lt_pi_div_two htheta.1 htheta.2
  have hdiv_lt : 0.5 * z_b1 / Real.tan theta < 0.5 * z_b2 / Real.tan theta :=
    div_lt_div_of_pos_right (by linarith) htan_pos
  have hdiv_nonneg : 0 ≤ 0.5 * z_b1 / Real.tan theta := by positivity
  nlinarith

/-- As the height $z_b$ of the building increases, `optBuildingHorizDist` strictly increases. -/
theorem optBuildingHorizDist_strictMono_height {z_b1 z_b2 y_b x_b theta : ℝ}
    (hz1 : 0 ≤ z_b1) (h12 : z_b1 < z_b2) (htheta : theta ∈ Set.Ioo 0 (Real.pi / 2))
    (hy : (0.5 * y_b) ^ 2 ≤ (0.5 * z_b1 / Real.tan theta) ^ 2) :
    optBuildingHorizDist z_b1 y_b x_b theta < optBuildingHorizDist z_b2 y_b x_b theta := by
  unfold optBuildingHorizDist
  linarith [optCornerHorizDist_strictMono_height hz1 h12 htheta hy]

end Papers.arxiv_1705_09770

end
