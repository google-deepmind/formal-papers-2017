# Providing Wireless Coverage to High-rise Buildings Using UAVs

Lean 4 formalization of *"Providing Wireless Coverage to High-rise Buildings Using UAVs"* by Hazim
Shakhatreh, Abdallah Khreishah, and Bo Ji (`arXiv:1705.09770v1`).

> **Note on refuted claims**: Three claims in `arXiv:1705.09770v1` are false as stated and are
> formally disproved under standard Lean axioms in this package: (1) the Section IV.A prose claim
> (`ICC.tex:138`) that the four back-wall corners maximize incident angle and path loss across the
> entire building box; (2) **Theorem 2** (`ICC.tex:203-205`) claiming that $z_{\mathrm{UAV}} =
> 0.5 z_b$ unconditionally minimizes total transmit power for symmetric indoor users; and (3)
> **Theorem 3** (`ICC.tex:268-270`) claiming that $y_{\mathrm{UAV}} = 0.5 y_b$ unconditionally
> minimizes total transmit power for symmetric indoor users. See **Refuted Key Results** and
> **Formalization Notes** below.

## Source & Attribution

* **Title**: Providing Wireless Coverage to High-rise Buildings Using UAVs
* **Authors**: Hazim Shakhatreh, Abdallah Khreishah, Bo Ji (Department of Electrical and Computer
  Engineering, New Jersey Institute of Technology; Department of Computer and Information Sciences,
  Temple University)
* **Copyright**: Copyright © 2017 Hazim Shakhatreh, Abdallah Khreishah, Bo Ji (retained under the
  Creative Commons Attribution 4.0 International license)
* **Source**: https://arxiv.org/abs/1705.09770 (`arXiv:1705.09770v1`, submitted 2017-05-27)
* **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: The original work is provided by its authors "as-is" and
  "as-available" without representations or warranties of any kind, as set forth in Section 5 of
  CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1705_09770.lean` and
  `Papers/arxiv_1705_09770/*.lean` and the companion documentation in
  `Papers/arxiv_1705_09770/README.md` are an AI-generated formalization adapted from the source
  preprint `arXiv:1705.09770v1` by translating and formalizing its mathematical definitions,
  equations, algorithms, and theorems in Lean 4. No endorsement by or affiliation with the original
  authors or copyright holders is implied.

## Refuted Key Results

* **Section IV.A worst-location dominance claim (`ICC.tex:138`, `arXiv:1705.09770v1`)** —
  disproved by `Papers.arxiv_1705_09770.disproof_worstCorner_maxIncidentAngle` (strictly larger
  incident angle at the back-wall midpoint $(x_b, 0.5 y_b, 0)$ for every building with $y_b, z_b >
  0$ and every $x_{\mathrm{UAV}}$) and `Papers.arxiv_1705_09770.disproof_worstCorner_maxPathLoss`
  (strictly larger ITU path loss at $(x_b, 0.5 y_b, 0)$ at the Theorem 1 placement), with concrete
  benchmark witness `Papers.arxiv_1705_09770.caseOne_benchmark_disproof_worstCorner`.
  Theorem 1's prose claim ("minimizes the transmit power required to cover the building") relied on
  this refuted box-wide back-corner dominance claim; accordingly, Theorem 1 is repaired and scoped
  in the formalization to exact global optimality and uniqueness for the four symmetric back-wall
  corners `worstCorner00`–`worstCorner11`, alongside the positive back-edge dominance regime
  (`userPathLoss_midBuildingUav_backEdge_le_worstCorner00`). No further numbered theorems depend on
  the refuted Section IV.A box-wide dominance claim.
* **Theorem 2 (`ICC.tex:203-205`, `arXiv:1705.09770v1`)** — disproved by
  `Papers.arxiv_1705_09770.disproof_theorem_two` (together with
  `Papers.arxiv_1705_09770.ituUavTotalPathLoss_counterexampleUsersZ_lt_mid` and
  `Papers.arxiv_1705_09770.totalTransmitPower_counterexampleUsersZ_lt_mid`): for $4$ distinct
  users strictly inside the Table I building $(0, 20) \times (0, 50) \times (0, 200)$ symmetric
  across both $z = 100$ and $y = 25$, the outdoor placement $(-1, 25, 1)$ strictly beats every
  midplane placement $(x_{\mathrm{UAV}}, y_{\mathrm{UAV}}, 0.5 \times 200)$ in both total path
  loss and total transmit power.
  No further numbered theorems depend on Theorem 2; unconditional midplane stationarity, the
  repaired convexity and stand-off global optimality regimes, Equation (13), and Algorithm 1
  along the midplane line are formalized directly.
* **Theorem 3 (`ICC.tex:268-270`, `arXiv:1705.09770v1`)** — disproved by
  `Papers.arxiv_1705_09770.disproof_theorem_three` (together with
  `Papers.arxiv_1705_09770.ituUavTotalPathLoss_counterexampleUsersY_lt_mid` and
  `Papers.arxiv_1705_09770.totalTransmitPower_counterexampleUsersY_lt_mid`): for $4$ distinct
  users strictly inside $(0, 20) \times (0, 50) \times (0, 200)$ symmetric across both $z = 100$
  and $y = 25$, the outdoor placement $(-1, 1, 100)$ strictly beats every midplane placement
  $(x_{\mathrm{UAV}}, 0.5 \times 50, z_{\mathrm{UAV}})$ in both total path loss and total
  transmit power.
  No further numbered theorems follow Theorem 3; unconditional midplane stationarity, the
  repaired convexity regime, Equation (13), Algorithm 1, and Table I parameters are formalized
  directly.

## Formalization Notes

All formal disproofs and sharpened statements below reside in `namespace Papers.arxiv_1705_09770`
and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Section IV.A (`ICC.tex:138`; Theorem 1, `ICC.tex:154-198`, `arXiv:1705.09770v1`)

* **Incident-angle and path-loss dominance of the four back-wall corners (`ICC.tex:138`)**: For a
  mid-building UAV at $(x_{\mathrm{UAV}}, 0.5 y_b, 0.5 z_b)$ with $x_{\mathrm{UAV}} \le 0$, the
  four back-wall corners $(x_b, 0, 0)$, $(x_b, y_b, 0)$, $(x_b, 0, z_b)$, and $(x_b, y_b, z_b)$
  maximize $d_{2D,i}$, $|\Delta z_i|$, $d_{H,i}$, and $d_{3D,i}$ over the building box
  $[0, x_b] \times [0, y_b] \times [0, z_b]$ (`indoorDist2D_le_worstCorner00`,
  `distHoriz_midBuildingUav_le_worstCorner00`, `dist3D_midBuildingUav_le_worstCorner00`). However,
  for fixed altitude difference $\Delta h = 0.5 z_b > 0$, the incident angle
  $\theta_i = \arccos(d_{H,i} / \sqrt{d_{H,i}^2 + \Delta h^2})$ is strictly *decreasing* in the
  horizontal distance $d_{H,i}$. Consequently, for every building with $y_b > 0$ and $z_b > 0$,
  the back-wall bottom midpoint $(x_b, 0.5 y_b, 0) \in \mathrm{buildingBox}(x_b, y_b, z_b)$ has
  strictly smaller $d_H$ and hence strictly *larger* incident angle $\theta$ than the corner
  $(x_b, 0, 0)$ (`Papers.arxiv_1705_09770.incidentAngle_midBuildingUav_worstCorner00_lt_backMid`,
  `Papers.arxiv_1705_09770.disproof_worstCorner_maxIncidentAngle`). At the Theorem 1 optimal
  placement where the corner attains the unique minimum $\theta^*$ of `anglePathLoss`, the midpoint
  $(x_b, 0.5 y_b, 0)$ lies strictly to the right of $\theta^*$ on the strictly increasing branch of
  `anglePathLoss`, incurring strictly higher ITU path loss than the four back-wall corners
  (`Papers.arxiv_1705_09770.userPathLoss_midBuildingUav_worstCorner00_lt_backMid_at_opt`,
  `Papers.arxiv_1705_09770.disproof_worstCorner_maxPathLoss`,
  `Papers.arxiv_1705_09770.caseOne_benchmark_disproof_worstCorner`). Along the back edge in the
  stand-off regime $0.5 z_b / \tan \theta^* \le x_b - x_{\mathrm{UAV}}$, the corners do dominate
  (`Papers.arxiv_1705_09770.userPathLoss_midBuildingUav_backEdge_le_worstCorner00`).
* **Theorem 1 angle rounding and Pythagorean domain condition (`ICC.tex:154-157, 184`)**: The exact
  unique root of Equation (9) under the ITU-R M.2135 constants ($w = 20$, $g_3 = 15$) satisfies
  $\cos \theta^* \in (0.66061, 0.66063)$ (`Papers.arxiv_1705_09770.ituOptIncidentCos_mem_Ioo_tight`)
  and $\theta^* \in (48.652^\circ, 48.654^\circ)$
  (`Papers.arxiv_1705_09770.ituOptIncidentAngle_deg_mem_Ioo`), whereas rounding $\cos \theta^*$
  to $0.6606$ before applying $\arccos$ gives $\arccos(0.6606) \in (48.654^\circ, 48.655^\circ)$
  (`Papers.arxiv_1705_09770.arccos_paperOptCos_deg_mem_Ioo`). The square root in Equations
  (11)–(12) holds under $(0.5 y_b)^2 \le (0.5 z_b / \tan \theta^*)^2$, verified on the benchmark
  building $[0, 20] \times [0, 50] \times [0, 200]$
  (`Papers.arxiv_1705_09770.caseOne_benchmark_pythag_nonneg`,
  `Papers.arxiv_1705_09770.caseOne_benchmark_optBuildingHorizDist_pos`).

### 2. Section IV.B, Theorems 2 and 3 (`ICC.tex:203-271`, `arXiv:1705.09770v1`)

* **Midplane stationarity vs. unconditional global minimization**: In the proof of Theorem 2
  (`ICC.tex:239-266`, with Theorem 3 noted as analogous on `ICC.tex:271`), differentiating
  $L_{\mathrm{Total}}$ shows that $z_{\mathrm{UAV}} = 0.5 z_b$ and $y_{\mathrm{UAV}} = 0.5 y_b$
  are unconditional first-order stationary points under reflection symmetry
  (`Papers.arxiv_1705_09770.uavTotalPathLoss_reflectZ`,
  `Papers.arxiv_1705_09770.totalPathLossDerivZ_mid_eq_zero`,
  `Papers.arxiv_1705_09770.hasDerivAt_uavTotalPathLoss_z_mid`,
  `Papers.arxiv_1705_09770.hasDerivAt_totalTransmitPower_z_mid`,
  `Papers.arxiv_1705_09770.uavTotalPathLoss_reflectY`,
  `Papers.arxiv_1705_09770.totalPathLossDerivY_mid_eq_zero`,
  `Papers.arxiv_1705_09770.hasDerivAt_uavTotalPathLoss_y_mid`,
  `Papers.arxiv_1705_09770.hasDerivAt_totalTransmitPower_y_mid`). However, because the
  logarithmic free-space term
  $w \log_{10} d_{3D,i} = \frac{w}{2 \ln 10} \ln(d_{H,i}^2 + (z_{\mathrm{UAV}} - z_i)^2)$ becomes
  concave when the horizontal separation is small relative to the user offset from the midplane,
  placing the UAV closer to one half of the symmetric user configuration yields strictly lower
  total path loss and total transmit power than **every** placement on the midplane
  $z_{\mathrm{UAV}} = 0.5 z_b$ (resp. $y_{\mathrm{UAV}} = 0.5 y_b$), even with the remaining
  coordinates optimized freely over $\mathbb{R}^2$.
* **Concrete disproofs on strictly interior Table I users**:
  * **Theorem 2 (`Papers.arxiv_1705_09770.disproof_theorem_two`)**: Four distinct strictly
    interior users `counterexampleUsersZ` at $(1, 24, 1)$, $(1, 26, 1)$, $(1, 24, 199)$, and
    $(1, 26, 199)$ in $(0, 20) \times (0, 50) \times (0, 200)$ are symmetric across both $z = 100$
    and $y = 25$; the outdoor placement $(-1, 25, 1)$ strictly beats every midplane placement
    $(x_{\mathrm{UAV}}, y_{\mathrm{UAV}}, 0.5 \times 200)$ in both total path loss
    (`Papers.arxiv_1705_09770.ituUavTotalPathLoss_counterexampleUsersZ_lt_mid`) and total
    transmit power for all $v, B, N > 0$
    (`Papers.arxiv_1705_09770.totalTransmitPower_counterexampleUsersZ_lt_mid`).
  * **Theorem 3 (`Papers.arxiv_1705_09770.disproof_theorem_three`)**: Four distinct strictly
    interior users `counterexampleUsersY` at $(1, 1, 99)$, $(1, 49, 99)$, $(1, 1, 101)$, and
    $(1, 49, 101)$ in $(0, 20) \times (0, 50) \times (0, 200)$ are symmetric across both $z = 100$
    and $y = 25$; the outdoor placement $(-1, 1, 100)$ strictly beats every midplane placement
    $(x_{\mathrm{UAV}}, 0.5 \times 50, z_{\mathrm{UAV}})$ in both total path loss
    (`Papers.arxiv_1705_09770.ituUavTotalPathLoss_counterexampleUsersY_lt_mid`) and total
    transmit power for all $v, B, N > 0$
    (`Papers.arxiv_1705_09770.totalTransmitPower_counterexampleUsersY_lt_mid`).
* **Sufficient global minimization regimes**: Under convexity, midplane optimality holds globally
  (`Papers.arxiv_1705_09770.uavTotalPathLoss_midZ_le_of_convexOn`,
  `Papers.arxiv_1705_09770.uavTotalPathLoss_midY_le_of_convexOn`). Moreover, under the geometric
  horizontal stand-off condition $d_{H,i} \ge z_b$ (e.g. $x_{\mathrm{UAV}} \le -z_b$), the altitude
  objective is convex on $[0, z_b]$ and minimized over $z \in [0, z_b]$ at $z_{\mathrm{UAV}} = 0.5 z_b$
  (`Papers.arxiv_1705_09770.convexOn_uavTotalPathLoss_z_of_distHoriz_ge`,
  `Papers.arxiv_1705_09770.uavTotalPathLoss_midZ_le_of_distHoriz_ge`,
  `Papers.arxiv_1705_09770.ituUavTotalPathLoss_midZ_le_of_x_le_neg_height`,
  `Papers.arxiv_1705_09770.totalTransmitPower_midZ_le_of_distHoriz_ge`, with non-vacuity witness
  `Papers.arxiv_1705_09770.standOff_midZ_witness`).

## Overview & Mathematical Scope

All declarations are placed inside `namespace Papers.arxiv_1705_09770`. Sound definitions,
equations, theorems, repaired stand-off/convexity results, global refutations of the false claims
above, Algorithm 1, and Table I simulation parameters from `arXiv:1705.09770v1` are formalized
(numerical simulation plots in Figures 2–5 are empirical figures and are not claimed as proved
theorems):

1. **3D System Geometry & ITU-R M.2135 Outdoor-Indoor Path Loss Model (Section II)**:
   * High-rise building domain $[0, x_b] \times [0, y_b] \times [0, z_b]$ (`buildingBox`), 3D
     Euclidean distance $d_{3D,i}$ (`dist3D`), 2D horizontal distance $d_{H,i}$ (`distHoriz`),
     incident angle $\theta_i$ and its trigonometric ratios (`cosIncidentAngle`, `sinIncidentAngle`,
     `incidentAngle`), and 2D indoor penetration distance $d_{2D,i}$ (`indoorDist2D`).
   * The ITU-R M.2135 Outdoor-Indoor path loss decomposition $L_i = L_F + L_B + L_I$ (Equation (1),
     `freeSpacePathLoss`, `buildingPenetrationLoss`, `indoorPathLoss`, `outdoorIndoorPathLoss`,
     `userPathLoss`, `ituUserPathLoss`) with constants $w = 20$, $g_1 = 32.4$, $g_2 = 14$,
     $g_3 = 15$, $g_4 = 0.5$, and $f_{\mathrm{GHz}} = 2$.
   * Horizontal distance tradeoff: for fixed $\Delta h > 0$, increasing $d_H$ strictly increases
     $d_{3D}$ and $L_F$ (`freeSpacePathLoss_strictMono_horizDist`) while strictly decreasing
     $\theta_i$ and $L_B$ (`arccos_cos_horizDist_strictAnti`,
     `buildingPenetrationLoss_strictAnti_horizDist`).
2. **Channel Rate, Minimum Transmit Power & Placement Formulation (Section III)**:
   * Downlink capacity $C_i = B \log_2(1 + (P_{t,i} / L_i) / N)$ (Equation (2), `userRate`),
     equal-bandwidth subchannel rate (`subchannelUserRate`), and minimum transmit power
     $P_{t,i,\min} = (2^{v M / B} - 1) N L_i$ (Equation (3), `minUserTransmitPower`,
     `subchannelUserRate_minUserTransmitPower`,
     `subchannelUserRate_ge_iff_minUserTransmitPower_le`).
   * Total UAV transmit power $P$ (Equation (4), `totalTransmitPower`), total path loss
     $L_{\mathrm{Total}}$ (`totalPathLoss`), maximum allowable path loss $L_{\max}$
     (`maxAllowablePathLoss`), feasible placement constraints (Equation (5),
     `IsFeasibleUavPlacement`), and equivalence between minimizing total transmit power and
     minimizing total path loss (`isMinOn_totalTransmitPower_iff_isMinOn_totalPathLoss`).
3. **Case One: Worst-Location Geometry & Optimal Incident Angle (Section IV.A, Theorem 1)**:
   * Mid-building placement `midBuildingUav` and back-wall corners `worstCorner00`–`worstCorner11`,
     their path-loss symmetry, box-wide dominance for $d_{2D}$, $|\Delta z|$, $d_H$, and $d_{3D}$,
     vertical-segment dominance, and refutation of box-wide incident-angle and path-loss dominance
     (`disproof_worstCorner_maxIncidentAngle`, `disproof_worstCorner_maxPathLoss`) alongside the
     positive back-edge dominance regime (`userPathLoss_midBuildingUav_backEdge_le_worstCorner00`).
   * Minimum transmit and received power in dB (Equations (6)–(7), `minTransmitPowerDb`,
     `minReceivedPowerDb`) and angle-parameterized path loss $L_i(\Delta h_i, \theta_i)$
     (Equation (8), `anglePathLoss`, `anglePathLoss_incidentAngle_eq_userPathLoss`).
   * First and second derivatives, strict convexity on $(0, \pi / 2]$, cubic stationarity equation
     (Equations (9)–(10), `hasDerivAt_anglePathLoss`, `optCosCubic`,
     `anglePathLossSecondDeriv_pos`, `strictConvexOn_anglePathLoss`), existence and uniqueness of
     the valid root $\cos \theta^* \in (0.66061, 0.66063)$ and exact degree bracket
     $\theta^* \in (48.652^\circ, 48.654^\circ)$ alongside $\arccos(0.6606) \in
     (48.654^\circ, 48.655^\circ)$ and the two invalid roots, global optimality and uniqueness of
     `optBuildingHorizDist` (Equations (11)–(12)), height monotonicity, and benchmark witnesses
     (`caseOne_benchmark_pythag_nonneg`, `caseOne_benchmark_optBuildingHorizDist_pos`).
4. **Case Two: Symmetric Placement, Global Disproofs, Gradient Descent & Table I (Sections IV.B & V)**:
   * Reflection symmetries (`reflectZ`, `reflectY`, `IsZSymmetricUsers`, `IsYSymmetricUsers`),
     $m_1 / m_2$ altitude split (`uavTotalPathLoss_eq_split_alt`), and unconditional first-order
     stationarity at $z_{\mathrm{UAV}} = 0.5 z_b$ and $y_{\mathrm{UAV}} = 0.5 y_b$
     (`totalPathLossDerivZ_mid_eq_zero`, `hasDerivAt_uavTotalPathLoss_z_mid`,
     `totalPathLossDerivY_mid_eq_zero`, `hasDerivAt_uavTotalPathLoss_y_mid`).
   * Global optimality under convexity (`uavTotalPathLoss_midZ_le_of_convexOn`,
     `uavTotalPathLoss_midY_le_of_convexOn`) and under the geometric horizontal stand-off condition
     $d_{H,i} \ge z_b$ (`convexOn_uavTotalPathLoss_z_of_distHoriz_ge`,
     `ituUavTotalPathLoss_midZ_le_of_x_le_neg_height`, `standOff_midZ_witness`).
   * Global refutations of unconditional optimality in Theorems 2 and 3 (`disproof_theorem_two`,
     `disproof_theorem_three`), horizontal derivative $\mathrm{d} L_{\mathrm{Total}} /
     \mathrm{d} x_{\mathrm{UAV}}$ (`hasDerivAt_uavTotalPathLoss_x`), Equation (13) and Algorithm 1
     (`gradDescentStep`, `gradDescentAlgo`), and Section V Table I parameters (`tableOneHeights`
     through `tableOneUsersPerFloor`).

## Module Mapping

| Paper Section | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Sections II & III (Equations (1)–(5)) | `Papers/arxiv_1705_09770/SystemModel.lean` | `buildingBox`, `dist3D`, `distHoriz`, `incidentAngle`, `outdoorIndoorPathLoss`, `ituUserPathLoss`, `freeSpacePathLoss_strictMono_horizDist`, `buildingPenetrationLoss_strictAnti_horizDist`, `userRate`, `minUserTransmitPower`, `totalTransmitPower`, `totalPathLoss`, `IsFeasibleUavPlacement`, `isMinOn_totalTransmitPower_iff_isMinOn_totalPathLoss` |
| Section IV.A (Geometry, Equations (6)–(8), (11)–(12)) | `Papers/arxiv_1705_09770/WorstLocationGeometry.lean` | `midBuildingUav`, `worstCorner00`, `dist3D_midBuildingUav_le_worstCorner00`, `disproof_worstCorner_maxIncidentAngle`, `minTransmitPowerDb`, `anglePathLoss`, `optCornerHorizDist`, `optBuildingHorizDist`, `incidentAngle_midBuildingUav_optBuildingHorizDist`, `optBuildingHorizDist_strictMono_height` |
| Section IV.A (Theorem 1, Equations (8)–(12)) | `Papers/arxiv_1705_09770/WorstLocationOpt.lean` | `anglePathLossDeriv`, `optCosCubic`, `strictConvexOn_anglePathLoss`, `optIncidentCos`, `optIncidentAngle`, `ituOptIncidentCos_mem_Ioo_tight`, `ituOptIncidentAngle_deg_mem_Ioo`, `arccos_paperOptCos_deg_mem_Ioo`, `anglePathLoss_optIncidentAngle_le`, `userPathLoss_midBuildingUav_optBuildingHorizDist_le`, `disproof_worstCorner_maxPathLoss`, `caseOne_benchmark_pythag_nonneg` |
| Section IV.B (Theorems 2–3, Stationarity & Stand-Off Convexity) | `Papers/arxiv_1705_09770/SymmetricPlacement.lean` | `reflectZ`, `reflectY`, `IsZSymmetricUsers`, `IsYSymmetricUsers`, `uavTotalPathLoss`, `ituUavTotalPathLoss`, `totalPathLossDerivZ_mid_eq_zero`, `hasDerivAt_uavTotalPathLoss_z_mid`, `totalPathLossDerivY_mid_eq_zero`, `hasDerivAt_uavTotalPathLoss_y_mid`, `uavTotalPathLoss_midZ_le_of_convexOn`, `convexOn_uavTotalPathLoss_z_of_distHoriz_ge`, `ituUavTotalPathLoss_midZ_le_of_x_le_neg_height` |
| Section IV.B & Section V (Disproofs, Equation (13), Algorithm 1, Table I) | `Papers/arxiv_1705_09770/CounterexamplesAndGD.lean` | `counterexampleUsersZ`, `disproof_theorem_two`, `counterexampleUsersY`, `disproof_theorem_three`, `standOff_midZ_witness`, `userPathLossDerivX`, `hasDerivAt_uavTotalPathLoss_x`, `gradDescentStep`, `gradDescentAlgo`, `tableOneHeights` |
| Umbrella Re-export | `Papers/arxiv_1705_09770.lean` | Exports all five modules in `namespace Papers.arxiv_1705_09770` |
