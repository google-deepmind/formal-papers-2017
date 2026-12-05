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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Order.Filter.Extr

/-!
# System Model, Outdoor-Indoor Path Loss, and Placement Problem Formulation

This module formalizes the 3D building and UAV geometry, the ITU-R M.2135 Outdoor-Indoor path loss
model and its horizontal distance path-loss tradeoff, and the channel rate, minimum transmit power,
and total path-loss minimization problem from Sections II and III of Shakhatreh, Khreishah, and Ji
(`arXiv:1705.09770v1`).

## Main declarations

* `Papers.arxiv_1705_09770.buildingBox`: the 3D rectangular region
  $[0, x_b] \times [0, y_b] \times [0, z_b]$ representing the high-rise building (`buildingBox_def`,
  `mem_buildingBox_iff`, `buildingBox_nonempty`).
* `Papers.arxiv_1705_09770.dist3D`: the 3D Euclidean distance $d_{3D,i}$ between the UAV and an
  indoor user (`dist3D_def`, `dist3D_self`, `dist3D_nonneg`, `dist3D_symm`, `sq_dist3D`,
  `dist3D_pos_of_ne`, `dist3D_eq_alt_swap`).
* `Papers.arxiv_1705_09770.distHoriz`: the 2D horizontal outdoor Euclidean distance $d_{H,i}$
  between the UAV and an indoor user (`distHoriz_def`, `distHoriz_self`, `distHoriz_nonneg`,
  `distHoriz_symm`, `sq_distHoriz`, `distHoriz_pos_of_x_ne`, `distHoriz_le_dist3D`,
  `dist3D_pos_of_distHoriz_pos`, `dist3D_eq_sqrt_distHoriz_sq_add_alt_sq`).
* `Papers.arxiv_1705_09770.cosIncidentAngle`, `Papers.arxiv_1705_09770.sinIncidentAngle`,
  `Papers.arxiv_1705_09770.incidentAngle`: the incident angle $\theta_i$ and its cosine and sine
  ratios (`cosIncidentAngle_def`, `sinIncidentAngle_def`, `incidentAngle_def`,
  `cosIncidentAngle_nonneg`, `cosIncidentAngle_le_one`, `sinIncidentAngle_nonneg`,
  `sinIncidentAngle_le_one`, `cosIncidentAngle_sq_add_sinIncidentAngle_sq`, `cos_incidentAngle`,
  `sin_incidentAngle`, `incidentAngle_mem_Icc`, `dist3D_eq_altDiff_div_sinIncidentAngle`).
* `Papers.arxiv_1705_09770.indoorDist2D`: the 2D indoor penetration distance $d_{2D,i}$ of a user
  from the front wall $x = 0$ (`indoorDist2D_def`, `indoorDist2D_apply`).
* `Papers.arxiv_1705_09770.ituW`, `Papers.arxiv_1705_09770.ituG1`,
  `Papers.arxiv_1705_09770.ituG2`, `Papers.arxiv_1705_09770.ituG3`,
  `Papers.arxiv_1705_09770.ituG4`, `Papers.arxiv_1705_09770.ituFreqGhz`: the ITU-R M.2135
  Outdoor-Indoor path loss model constants (`ituW_def`, `ituG1_def`, `ituG2_def`, `ituG3_def`,
  `ituG4_def`, `ituFreqGhz_def`, `ituW_pos`, `ituG1_pos`, `ituG2_pos`, `ituG3_pos`, `ituG4_pos`,
  `ituFreqGhz_pos`).
* `Papers.arxiv_1705_09770.freeSpacePathLoss`,
  `Papers.arxiv_1705_09770.buildingPenetrationLoss`,
  `Papers.arxiv_1705_09770.indoorPathLoss`,
  `Papers.arxiv_1705_09770.outdoorIndoorPathLoss`,
  `Papers.arxiv_1705_09770.userPathLoss`, `Papers.arxiv_1705_09770.ituUserPathLoss`: the free
  space path loss $L_F$, building penetration loss $L_B$, indoor loss $L_I$, and total
  Outdoor-Indoor path loss $L_i$ (`freeSpacePathLoss_def`, `buildingPenetrationLoss_def`,
  `indoorPathLoss_def`, `outdoorIndoorPathLoss_def`, `userPathLoss_def`, `ituUserPathLoss_def`,
  `outdoorIndoorPathLoss_eq`).
* `Papers.arxiv_1705_09770.sqrt_sq_add_alt_sq_strictMono`,
  `Papers.arxiv_1705_09770.freeSpacePathLoss_strictMono_horizDist`,
  `Papers.arxiv_1705_09770.cos_horizDist_strictMono`,
  `Papers.arxiv_1705_09770.arccos_cos_horizDist_strictAnti`,
  `Papers.arxiv_1705_09770.buildingPenetrationLoss_strictAnti_horizDist`: the horizontal distance
  path-loss tradeoff between increasing free space path loss $L_F$ and decreasing building
  penetration loss $L_B$.
* `Papers.arxiv_1705_09770.userRate`, `Papers.arxiv_1705_09770.subchannelUserRate`,
  `Papers.arxiv_1705_09770.minUserTransmitPower`: the user channel rate $C_i$, equal-bandwidth
  subchannel rate, and minimum transmit power $P_{t,i,\min}$ required to meet rate $v$
  (`userRate_def`, `subchannelUserRate_def`, `minUserTransmitPower_def`,
  `subchannelUserRate_minUserTransmitPower`,
  `subchannelUserRate_ge_iff_minUserTransmitPower_le`).
* `Papers.arxiv_1705_09770.totalTransmitPower`, `Papers.arxiv_1705_09770.totalPathLoss`,
  `Papers.arxiv_1705_09770.maxAllowablePathLoss`,
  `Papers.arxiv_1705_09770.IsFeasibleUavPlacement`: the total transmit power $P$, total path loss
  $L_{\mathrm{Total}}$, maximum allowable path loss $L_{\max}$, and feasible UAV placement region
  (`totalTransmitPower_def`, `totalPathLoss_def`, `maxAllowablePathLoss_def`,
  `isFeasibleUavPlacement_def`, `isFeasibleUavPlacement_iff`,
  `totalTransmitPower_eq_const_mul_totalPathLoss`,
  `totalTransmitPower_le_iff_totalPathLoss_le_maxAllowable`,
  `isMinOn_totalTransmitPower_iff_isMinOn_totalPathLoss`).

## Source correspondence

* Section II.A:
  `buildingBox`, `dist3D`, `distHoriz`, `cosIncidentAngle`, `sinIncidentAngle`, `incidentAngle`,
  `indoorDist2D`.
* Section II.B (`\label{subsec:Outdoor-Indoor Path Loss Model}`, Equation (1)):
  `ituW`, `ituG1`, `ituG2`, `ituG3`, `ituG4`, `ituFreqGhz`, `freeSpacePathLoss`,
  `buildingPenetrationLoss`, `indoorPathLoss`, `outdoorIndoorPathLoss`, `userPathLoss`,
  `ituUserPathLoss`, `outdoorIndoorPathLoss_eq`, `sqrt_sq_add_alt_sq_strictMono`,
  `freeSpacePathLoss_strictMono_horizDist`, `cos_horizDist_strictMono`,
  `arccos_cos_horizDist_strictAnti`, `buildingPenetrationLoss_strictAnti_horizDist`.
* Section III (Equations (2)–(5)):
  `userRate`, `subchannelUserRate`, `minUserTransmitPower`,
  `subchannelUserRate_minUserTransmitPower`, `subchannelUserRate_ge_iff_minUserTransmitPower_le`,
  `totalTransmitPower`, `totalPathLoss`, `maxAllowablePathLoss`, `IsFeasibleUavPlacement`,
  `totalTransmitPower_eq_const_mul_totalPathLoss`,
  `totalTransmitPower_le_iff_totalPathLoss_le_maxAllowable`,
  `isMinOn_totalTransmitPower_iff_isMinOn_totalPathLoss`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1705_09770

/-! ### Section II.A: 3D System Geometry -/

/-- The 3D rectangular region $[0, x_b] \times [0, y_b] \times [0, z_b]$ representing a high-rise
building of depth $x_b$, width $y_b$, and height $z_b$. -/
def buildingBox (x_b y_b z_b : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Set.Icc 0 x_b ×ˢ (Set.Icc 0 y_b ×ˢ Set.Icc 0 z_b)

/-- Unfolding lemma for `buildingBox`. -/
theorem buildingBox_def (x_b y_b z_b : ℝ) :
    buildingBox x_b y_b z_b = Set.Icc 0 x_b ×ˢ (Set.Icc 0 y_b ×ˢ Set.Icc 0 z_b) := by
  rfl

/-- Membership of a 3D point $p = (x, y, z)$ in `buildingBox x_b y_b z_b` in terms of coordinate
bounds. -/
@[simp, grind =]
theorem mem_buildingBox_iff {x_b y_b z_b : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ buildingBox x_b y_b z_b ↔
      (0 ≤ p.1 ∧ p.1 ≤ x_b) ∧ (0 ≤ p.2.1 ∧ p.2.1 ≤ y_b) ∧ (0 ≤ p.2.2 ∧ p.2.2 ≤ z_b) := by
  simp only [buildingBox, Set.mem_prod, Set.mem_Icc]

/-- The building region $[0, x_b] \times [0, y_b] \times [0, z_b]$ is nonempty whenever its
dimensions $x_b, y_b, z_b$ are nonnegative. -/
theorem buildingBox_nonempty {x_b y_b z_b : ℝ} (hx : 0 ≤ x_b) (hy : 0 ≤ y_b) (hz : 0 ≤ z_b) :
    (buildingBox x_b y_b z_b).Nonempty := by
  refine ⟨(0, 0, 0), ?_⟩
  simp [hx, hy, hz]

/-- The 3D Euclidean distance $d_{3D,i}$ between a UAV at `uav` and an indoor user at `user`. -/
noncomputable def dist3D (uav user : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt ((uav.1 - user.1) ^ 2 + (uav.2.1 - user.2.1) ^ 2 + (uav.2.2 - user.2.2) ^ 2)

/-- Unfolding lemma for `dist3D`. -/
theorem dist3D_def (uav user : ℝ × ℝ × ℝ) :
    dist3D uav user =
      Real.sqrt ((uav.1 - user.1) ^ 2 + (uav.2.1 - user.2.1) ^ 2 + (uav.2.2 - user.2.2) ^ 2) := by
  rfl

/-- The 3D Euclidean distance from any point to itself is zero. -/
@[simp]
theorem dist3D_self (p : ℝ × ℝ × ℝ) : dist3D p p = 0 := by
  simp [dist3D]

/-- The 3D Euclidean distance is always nonnegative. -/
theorem dist3D_nonneg (uav user : ℝ × ℝ × ℝ) : 0 ≤ dist3D uav user :=
  Real.sqrt_nonneg _

/-- The 3D Euclidean distance is symmetric in its two arguments. -/
theorem dist3D_symm (uav user : ℝ × ℝ × ℝ) : dist3D uav user = dist3D user uav := by
  unfold dist3D
  congr 1
  ring

/-- The square of the 3D Euclidean distance equals the sum of squared coordinate differences. -/
theorem sq_dist3D (uav user : ℝ × ℝ × ℝ) :
    dist3D uav user ^ 2 =
      (uav.1 - user.1) ^ 2 + (uav.2.1 - user.2.1) ^ 2 + (uav.2.2 - user.2.2) ^ 2 := by
  unfold dist3D
  exact Real.sq_sqrt (by positivity)

/-- The 3D Euclidean distance between two distinct 3D points is strictly positive. -/
theorem dist3D_pos_of_ne {uav user : ℝ × ℝ × ℝ} (h : uav ≠ user) : 0 < dist3D uav user := by
  unfold dist3D
  apply Real.sqrt_pos.mpr
  by_contra! hle
  have h1 : 0 ≤ (uav.1 - user.1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (uav.2.1 - user.2.1) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (uav.2.2 - user.2.2) ^ 2 := sq_nonneg _
  have hx : uav.1 - user.1 = 0 := by nlinarith
  have hy : uav.2.1 - user.2.1 = 0 := by nlinarith
  have hz : uav.2.2 - user.2.2 = 0 := by nlinarith
  apply h
  rcases uav with ⟨x1, y1, z1⟩
  rcases user with ⟨x2, y2, z2⟩
  simp only [Prod.mk.injEq] at hx hy hz ⊢
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Rewriting `dist3D` with reversed altitude difference $(z_i - z_{\mathrm{UAV}})^2$. -/
theorem dist3D_eq_alt_swap (uav user : ℝ × ℝ × ℝ) :
    dist3D uav user =
      Real.sqrt ((uav.1 - user.1) ^ 2 + (uav.2.1 - user.2.1) ^ 2 + (user.2.2 - uav.2.2) ^ 2) := by
  unfold dist3D
  congr 1
  ring

/-- The 2D horizontal Euclidean distance $d_{H,i}$ between a UAV at `uav` and an indoor user at
`user` projected onto the $(x, y)$-plane. -/
noncomputable def distHoriz (uav user : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt ((uav.1 - user.1) ^ 2 + (uav.2.1 - user.2.1) ^ 2)

/-- Unfolding lemma for `distHoriz`. -/
theorem distHoriz_def (uav user : ℝ × ℝ × ℝ) :
    distHoriz uav user = Real.sqrt ((uav.1 - user.1) ^ 2 + (uav.2.1 - user.2.1) ^ 2) := by
  rfl

/-- The 2D horizontal distance from any point to itself is zero. -/
@[simp]
theorem distHoriz_self (p : ℝ × ℝ × ℝ) : distHoriz p p = 0 := by
  simp [distHoriz]

/-- The 2D horizontal distance is always nonnegative. -/
theorem distHoriz_nonneg (uav user : ℝ × ℝ × ℝ) : 0 ≤ distHoriz uav user :=
  Real.sqrt_nonneg _

/-- The 2D horizontal distance is symmetric in its two arguments. -/
theorem distHoriz_symm (uav user : ℝ × ℝ × ℝ) : distHoriz uav user = distHoriz user uav := by
  unfold distHoriz
  congr 1
  ring

/-- The square of the 2D horizontal distance equals the sum of squared horizontal coordinate
differences. -/
theorem sq_distHoriz (uav user : ℝ × ℝ × ℝ) :
    distHoriz uav user ^ 2 = (uav.1 - user.1) ^ 2 + (uav.2.1 - user.2.1) ^ 2 := by
  unfold distHoriz
  exact Real.sq_sqrt (by positivity)

/-- The 2D horizontal distance is strictly positive whenever the $x$-coordinates of the UAV and user
differ. -/
theorem distHoriz_pos_of_x_ne {uav user : ℝ × ℝ × ℝ} (hx : uav.1 ≠ user.1) :
    0 < distHoriz uav user := by
  unfold distHoriz
  apply Real.sqrt_pos.mpr
  have h1 : 0 < (uav.1 - user.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
  have h2 : 0 ≤ (uav.2.1 - user.2.1) ^ 2 := sq_nonneg _
  linarith

/-- The 2D horizontal distance never exceeds the 3D Euclidean distance. -/
theorem distHoriz_le_dist3D (uav user : ℝ × ℝ × ℝ) : distHoriz uav user ≤ dist3D uav user := by
  unfold distHoriz dist3D
  apply Real.sqrt_le_sqrt
  have : 0 ≤ (uav.2.2 - user.2.2) ^ 2 := sq_nonneg _
  linarith

/-- If the 2D horizontal distance is strictly positive, then the 3D Euclidean distance is strictly
positive. -/
theorem dist3D_pos_of_distHoriz_pos {uav user : ℝ × ℝ × ℝ} (h : 0 < distHoriz uav user) :
    0 < dist3D uav user :=
  lt_of_lt_of_le h (distHoriz_le_dist3D uav user)

/-- Decomposition of the 3D Euclidean distance in terms of the 2D horizontal distance and the
altitude difference. -/
theorem dist3D_eq_sqrt_distHoriz_sq_add_alt_sq (uav user : ℝ × ℝ × ℝ) :
    dist3D uav user = Real.sqrt (distHoriz uav user ^ 2 + (uav.2.2 - user.2.2) ^ 2) := by
  rw [sq_distHoriz, dist3D]

/-- The cosine $\cos \theta_i = d_{H,i} / d_{3D,i}$ of the incident angle between the UAV and an
indoor user. -/
noncomputable def cosIncidentAngle (uav user : ℝ × ℝ × ℝ) : ℝ :=
  distHoriz uav user / dist3D uav user

/-- The sine $\sin \theta_i = |z_{\mathrm{UAV}} - z_i| / d_{3D,i}$ of the incident angle between
the UAV and an indoor user. -/
noncomputable def sinIncidentAngle (uav user : ℝ × ℝ × ℝ) : ℝ :=
  |uav.2.2 - user.2.2| / dist3D uav user

/-- The incident angle $\theta_i = \arccos(d_{H,i} / d_{3D,i}) \in [0, \pi / 2]$ between the UAV and
an indoor user. -/
noncomputable def incidentAngle (uav user : ℝ × ℝ × ℝ) : ℝ :=
  Real.arccos (cosIncidentAngle uav user)

/-- Unfolding lemma for `cosIncidentAngle`. -/
theorem cosIncidentAngle_def (uav user : ℝ × ℝ × ℝ) :
    cosIncidentAngle uav user = distHoriz uav user / dist3D uav user := by
  rfl

/-- Unfolding lemma for `sinIncidentAngle`. -/
theorem sinIncidentAngle_def (uav user : ℝ × ℝ × ℝ) :
    sinIncidentAngle uav user = |uav.2.2 - user.2.2| / dist3D uav user := by
  rfl

/-- Unfolding lemma for `incidentAngle`. -/
theorem incidentAngle_def (uav user : ℝ × ℝ × ℝ) :
    incidentAngle uav user = Real.arccos (cosIncidentAngle uav user) := by
  rfl

/-- The cosine of the incident angle is nonnegative. -/
theorem cosIncidentAngle_nonneg (uav user : ℝ × ℝ × ℝ) : 0 ≤ cosIncidentAngle uav user :=
  div_nonneg (distHoriz_nonneg uav user) (dist3D_nonneg uav user)

/-- The cosine of the incident angle is at most $1$. -/
theorem cosIncidentAngle_le_one (uav user : ℝ × ℝ × ℝ) : cosIncidentAngle uav user ≤ 1 :=
  div_le_one_of_le₀ (distHoriz_le_dist3D uav user) (dist3D_nonneg uav user)

/-- The sine of the incident angle is nonnegative. -/
theorem sinIncidentAngle_nonneg (uav user : ℝ × ℝ × ℝ) : 0 ≤ sinIncidentAngle uav user :=
  div_nonneg (abs_nonneg _) (dist3D_nonneg uav user)

/-- The sine of the incident angle is at most $1$. -/
theorem sinIncidentAngle_le_one (uav user : ℝ × ℝ × ℝ) : sinIncidentAngle uav user ≤ 1 := by
  unfold sinIncidentAngle
  apply div_le_one_of_le₀ _ (dist3D_nonneg uav user)
  rw [← Real.sqrt_sq_eq_abs, dist3D]
  apply Real.sqrt_le_sqrt
  have h1 : 0 ≤ (uav.1 - user.1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (uav.2.1 - user.2.1) ^ 2 := sq_nonneg _
  linarith

/-- The fundamental trigonometric identity $\cos^2 \theta_i + \sin^2 \theta_i = 1$ for distinct UAV
and user positions. -/
theorem cosIncidentAngle_sq_add_sinIncidentAngle_sq {uav user : ℝ × ℝ × ℝ} (h : uav ≠ user) :
    cosIncidentAngle uav user ^ 2 + sinIncidentAngle uav user ^ 2 = 1 := by
  have hd : dist3D uav user ≠ 0 := ne_of_gt (dist3D_pos_of_ne h)
  unfold cosIncidentAngle sinIncidentAngle
  rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hd), one_mul]
  rw [sq_abs, sq_distHoriz, sq_dist3D]

/-- The cosine of `incidentAngle uav user` recovers `cosIncidentAngle uav user`. -/
theorem cos_incidentAngle (uav user : ℝ × ℝ × ℝ) :
    Real.cos (incidentAngle uav user) = cosIncidentAngle uav user := by
  unfold incidentAngle
  apply Real.cos_arccos
  · linarith [cosIncidentAngle_nonneg uav user]
  · exact cosIncidentAngle_le_one uav user

/-- The sine of `incidentAngle uav user` recovers `sinIncidentAngle uav user` whenever the UAV and
user are at distinct 3D positions. -/
theorem sin_incidentAngle {uav user : ℝ × ℝ × ℝ} (h : uav ≠ user) :
    Real.sin (incidentAngle uav user) = sinIncidentAngle uav user := by
  unfold incidentAngle
  rw [Real.sin_arccos]
  have hsq := cosIncidentAngle_sq_add_sinIncidentAngle_sq h
  have hsub : 1 - cosIncidentAngle uav user ^ 2 = sinIncidentAngle uav user ^ 2 := by
    linarith
  rw [hsub, Real.sqrt_sq (sinIncidentAngle_nonneg uav user)]

/-- The incident angle $\theta_i$ always lies in the interval $[0, \pi / 2]$. -/
theorem incidentAngle_mem_Icc (uav user : ℝ × ℝ × ℝ) :
    incidentAngle uav user ∈ Set.Icc 0 (Real.pi / 2) := by
  unfold incidentAngle
  refine ⟨Real.arccos_nonneg _, ?_⟩
  exact Real.arccos_le_pi_div_two.mpr (cosIncidentAngle_nonneg uav user)

/-- When the UAV and user have distinct altitudes, the 3D distance equals the altitude difference
divided by the sine of the incident angle: $d_{3D,i} = |z_{\mathrm{UAV}} - z_i| / \sin \theta_i$. -/
theorem dist3D_eq_altDiff_div_sinIncidentAngle {uav user : ℝ × ℝ × ℝ} (hz : uav.2.2 ≠ user.2.2) :
    dist3D uav user = |uav.2.2 - user.2.2| / sinIncidentAngle uav user := by
  have hne : uav ≠ user := fun h ↦ hz (congrArg (fun p ↦ p.2.2) h)
  have hd : dist3D uav user ≠ 0 := ne_of_gt (dist3D_pos_of_ne hne)
  have habs : |uav.2.2 - user.2.2| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hz)
  unfold sinIncidentAngle
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ habs]

/-- The 2D indoor penetration distance $d_{2D,i} = x_i$ of a user from the building wall $x = 0$
facing the UAV. -/
def indoorDist2D (user : ℝ × ℝ × ℝ) : ℝ :=
  user.1

/-- Unfolding lemma for `indoorDist2D`. -/
theorem indoorDist2D_def (user : ℝ × ℝ × ℝ) : indoorDist2D user = user.1 := by
  rfl

/-- Evaluation of `indoorDist2D` on an explicit 3D coordinate triple $(x, y, z)$. -/
@[simp, grind =]
theorem indoorDist2D_apply (x y z : ℝ) : indoorDist2D (x, y, z) = x := by
  rfl

/-! ### Section II.B: ITU Outdoor-Indoor Path Loss Model -/

/-- The ITU-R M.2135 free-space log-distance coefficient $w = 20$. -/
def ituW : ℝ := 20

/-- The ITU-R M.2135 free-space constant offset $g_1 = 32.4$. -/
def ituG1 : ℝ := 32.4

/-- The ITU-R M.2135 building penetration base loss $g_2 = 14$. -/
def ituG2 : ℝ := 14

/-- The ITU-R M.2135 building penetration grazing-angle coefficient $g_3 = 15$. -/
def ituG3 : ℝ := 15

/-- The ITU-R M.2135 indoor linear attenuation coefficient $g_4 = 0.5$ (in dB/m). -/
def ituG4 : ℝ := 0.5

/-- The carrier frequency $f_{\mathrm{GHz}} = 2$ (in GHz). -/
def ituFreqGhz : ℝ := 2

/-- Unfolding lemma for `ituW`. -/
theorem ituW_def : ituW = 20 := by rfl

/-- Unfolding lemma for `ituG1`. -/
theorem ituG1_def : ituG1 = 32.4 := by rfl

/-- Unfolding lemma for `ituG2`. -/
theorem ituG2_def : ituG2 = 14 := by rfl

/-- Unfolding lemma for `ituG3`. -/
theorem ituG3_def : ituG3 = 15 := by rfl

/-- Unfolding lemma for `ituG4`. -/
theorem ituG4_def : ituG4 = 0.5 := by rfl

/-- Unfolding lemma for `ituFreqGhz`. -/
theorem ituFreqGhz_def : ituFreqGhz = 2 := by rfl

/-- Positivity of `ituW`. -/
theorem ituW_pos : 0 < ituW := by norm_num [ituW]

/-- Positivity of `ituG1`. -/
theorem ituG1_pos : 0 < ituG1 := by norm_num [ituG1]

/-- Positivity of `ituG2`. -/
theorem ituG2_pos : 0 < ituG2 := by norm_num [ituG2]

/-- Positivity of `ituG3`. -/
theorem ituG3_pos : 0 < ituG3 := by norm_num [ituG3]

/-- Positivity of `ituG4`. -/
theorem ituG4_pos : 0 < ituG4 := by norm_num [ituG4]

/-- Positivity of `ituFreqGhz`. -/
theorem ituFreqGhz_pos : 0 < ituFreqGhz := by norm_num [ituFreqGhz]

/-- The free space path loss component
$L_F = w \log_{10} d_{3D,i} + w \log_{10} f_{\mathrm{GHz}} + g_1$. -/
noncomputable def freeSpacePathLoss (w f_Ghz g1 d3D : ℝ) : ℝ :=
  w * Real.logb 10 d3D + w * Real.logb 10 f_Ghz + g1

/-- Unfolding lemma for `freeSpacePathLoss`. -/
theorem freeSpacePathLoss_def (w f_Ghz g1 d3D : ℝ) :
    freeSpacePathLoss w f_Ghz g1 d3D = w * Real.logb 10 d3D + w * Real.logb 10 f_Ghz + g1 := by
  rfl

/-- The building penetration loss component $L_B = g_2 + g_3 (1 - \cos \theta_i)^2$. -/
def buildingPenetrationLoss (g2 g3 cosTheta : ℝ) : ℝ :=
  g2 + g3 * (1 - cosTheta) ^ 2

/-- Unfolding lemma for `buildingPenetrationLoss`. -/
theorem buildingPenetrationLoss_def (g2 g3 cosTheta : ℝ) :
    buildingPenetrationLoss g2 g3 cosTheta = g2 + g3 * (1 - cosTheta) ^ 2 := by
  rfl

/-- The indoor linear path loss component $L_I = g_4 d_{2D,i}$. -/
def indoorPathLoss (g4 d2D : ℝ) : ℝ :=
  g4 * d2D

/-- Unfolding lemma for `indoorPathLoss`. -/
theorem indoorPathLoss_def (g4 d2D : ℝ) : indoorPathLoss g4 d2D = g4 * d2D := by
  rfl

/-- The total Outdoor-Indoor path loss $L_i = L_F + L_B + L_I$ parameterized by model constants and
geometric quantities $(d_{3D,i}, \cos \theta_i, d_{2D,i})$. -/
noncomputable def outdoorIndoorPathLoss (w f_Ghz g1 g2 g3 g4 d3D cosTheta d2D : ℝ) : ℝ :=
  freeSpacePathLoss w f_Ghz g1 d3D + buildingPenetrationLoss g2 g3 cosTheta +
    indoorPathLoss g4 d2D

/-- Unfolding lemma for `outdoorIndoorPathLoss`. -/
theorem outdoorIndoorPathLoss_def (w f_Ghz g1 g2 g3 g4 d3D cosTheta d2D : ℝ) :
    outdoorIndoorPathLoss w f_Ghz g1 g2 g3 g4 d3D cosTheta d2D =
      freeSpacePathLoss w f_Ghz g1 d3D + buildingPenetrationLoss g2 g3 cosTheta +
        indoorPathLoss g4 d2D := by
  rfl

/-- Explicit expansion of `outdoorIndoorPathLoss` into the three additive terms
$(w \log_{10} d_{3D,i} + w \log_{10} f_{\mathrm{GHz}} + g_1) + (g_2 + g_3 (1 - \cos \theta_i)^2) +
(g_4 d_{2D,i})$. -/
theorem outdoorIndoorPathLoss_eq (w f_Ghz g1 g2 g3 g4 d3D cosTheta d2D : ℝ) :
    outdoorIndoorPathLoss w f_Ghz g1 g2 g3 g4 d3D cosTheta d2D =
      (w * Real.logb 10 d3D + w * Real.logb 10 f_Ghz + g1) +
        (g2 + g3 * (1 - cosTheta) ^ 2) + (g4 * d2D) := by
  rfl

/-- The Outdoor-Indoor path loss between a UAV at `uav` and an indoor user at `user` with indoor
penetration distance `d2D`. -/
noncomputable def userPathLoss (w f_Ghz g1 g2 g3 g4 : ℝ) (uav user : ℝ × ℝ × ℝ) (d2D : ℝ) : ℝ :=
  outdoorIndoorPathLoss w f_Ghz g1 g2 g3 g4 (dist3D uav user) (cosIncidentAngle uav user) d2D

/-- Unfolding lemma for `userPathLoss`. -/
theorem userPathLoss_def (w f_Ghz g1 g2 g3 g4 : ℝ) (uav user : ℝ × ℝ × ℝ) (d2D : ℝ) :
    userPathLoss w f_Ghz g1 g2 g3 g4 uav user d2D =
      outdoorIndoorPathLoss w f_Ghz g1 g2 g3 g4 (dist3D uav user) (cosIncidentAngle uav user)
        d2D := by
  rfl

/-- The Outdoor-Indoor path loss between a UAV at `uav` and an indoor user at `user` under the
ITU-R M.2135 parameter constants ($w = 20$, $f_{\mathrm{GHz}} = 2$, $g_1 = 32.4$, $g_2 = 14$,
$g_3 = 15$, $g_4 = 0.5$) and $d_{2D,i} = x_i$. -/
noncomputable def ituUserPathLoss (uav user : ℝ × ℝ × ℝ) : ℝ :=
  userPathLoss ituW ituFreqGhz ituG1 ituG2 ituG3 ituG4 uav user (indoorDist2D user)

/-- Unfolding lemma for `ituUserPathLoss`. -/
theorem ituUserPathLoss_def (uav user : ℝ × ℝ × ℝ) :
    ituUserPathLoss uav user =
      userPathLoss ituW ituFreqGhz ituG1 ituG2 ituG3 ituG4 uav user (indoorDist2D user) := by
  rfl

/-- For fixed altitude difference $\Delta h$, the 3D distance $\sqrt{d_H^2 + \Delta h^2}$ is
strictly increasing with respect to the nonnegative horizontal distance $d_H$. -/
theorem sqrt_sq_add_alt_sq_strictMono {deltaH dH1 dH2 : ℝ} (hd1 : 0 ≤ dH1) (h12 : dH1 < dH2) :
    Real.sqrt (dH1 ^ 2 + deltaH ^ 2) < Real.sqrt (dH2 ^ 2 + deltaH ^ 2) := by
  apply Real.sqrt_lt_sqrt (by positivity)
  have hsq : dH1 ^ 2 < dH2 ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg hd1, abs_of_pos (by linarith)]; exact h12)
  linarith

/-- For fixed positive altitude difference $\Delta h > 0$ and positive path-loss exponent $w > 0$,
the free space path loss $L_F$ strictly increases as the horizontal distance $d_H$ increases. -/
theorem freeSpacePathLoss_strictMono_horizDist {w f_Ghz g1 deltaH dH1 dH2 : ℝ}
    (hw : 0 < w) (hd1 : 0 ≤ dH1) (h12 : dH1 < dH2) (hAlt : 0 < deltaH) :
    freeSpacePathLoss w f_Ghz g1 (Real.sqrt (dH1 ^ 2 + deltaH ^ 2)) <
      freeSpacePathLoss w f_Ghz g1 (Real.sqrt (dH2 ^ 2 + deltaH ^ 2)) := by
  unfold freeSpacePathLoss
  have hpos1 : 0 < Real.sqrt (dH1 ^ 2 + deltaH ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hlt : Real.sqrt (dH1 ^ 2 + deltaH ^ 2) < Real.sqrt (dH2 ^ 2 + deltaH ^ 2) :=
    sqrt_sq_add_alt_sq_strictMono hd1 h12
  have hlog :
      Real.logb 10 (Real.sqrt (dH1 ^ 2 + deltaH ^ 2)) <
        Real.logb 10 (Real.sqrt (dH2 ^ 2 + deltaH ^ 2)) :=
    Real.logb_lt_logb (by norm_num) hpos1 hlt
  have hmul :
      w * Real.logb 10 (Real.sqrt (dH1 ^ 2 + deltaH ^ 2)) <
        w * Real.logb 10 (Real.sqrt (dH2 ^ 2 + deltaH ^ 2)) :=
    mul_lt_mul_of_pos_left hlog hw
  linarith

/-- For fixed positive altitude difference $\Delta h > 0$, the cosine of the incident angle
$\cos \theta = d_H / \sqrt{d_H^2 + \Delta h^2}$ strictly increases as the horizontal distance
$d_H \ge 0$ increases. -/
theorem cos_horizDist_strictMono {deltaH dH1 dH2 : ℝ}
    (hAlt : 0 < deltaH) (hd1 : 0 ≤ dH1) (h12 : dH1 < dH2) :
    dH1 / Real.sqrt (dH1 ^ 2 + deltaH ^ 2) < dH2 / Real.sqrt (dH2 ^ 2 + deltaH ^ 2) := by
  have hd2 : 0 < dH2 := lt_of_le_of_lt hd1 h12
  have hs1 : 0 < Real.sqrt (dH1 ^ 2 + deltaH ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt (dH2 ^ 2 + deltaH ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_div_iff₀ hs1 hs2]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hsq : dH1 ^ 2 < dH2 ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg hd1, abs_of_pos hd2]; exact h12)
  have halt2 : 0 < deltaH ^ 2 := sq_pos_of_pos hAlt
  nlinarith

/-- For fixed positive altitude difference $\Delta h > 0$, the incident angle
$\theta = \arccos(d_H / \sqrt{d_H^2 + \Delta h^2})$ strictly decreases as the horizontal distance
$d_H \ge 0$ increases. -/
theorem arccos_cos_horizDist_strictAnti {deltaH dH1 dH2 : ℝ}
    (hAlt : 0 < deltaH) (hd1 : 0 ≤ dH1) (h12 : dH1 < dH2) :
    Real.arccos (dH2 / Real.sqrt (dH2 ^ 2 + deltaH ^ 2)) <
      Real.arccos (dH1 / Real.sqrt (dH1 ^ 2 + deltaH ^ 2)) := by
  have hcos_lt := cos_horizDist_strictMono hAlt hd1 h12
  have hc1_ge : -1 ≤ dH1 / Real.sqrt (dH1 ^ 2 + deltaH ^ 2) := by
    have : 0 ≤ dH1 / Real.sqrt (dH1 ^ 2 + deltaH ^ 2) := by positivity
    linarith
  have hc2_le : dH2 / Real.sqrt (dH2 ^ 2 + deltaH ^ 2) ≤ 1 := by
    apply div_le_one_of_le₀ _ (Real.sqrt_nonneg _)
    exact Real.le_sqrt_of_sq_le (by linarith [sq_pos_of_pos hAlt])
  exact Real.arccos_lt_arccos hc1_ge hcos_lt hc2_le

/-- For fixed positive altitude difference $\Delta h > 0$ and positive grazing-angle coefficient
$g_3 > 0$, the building penetration loss $L_B = g_2 + g_3 (1 - \cos \theta)^2$ strictly decreases as
the horizontal distance $d_H \ge 0$ increases. -/
theorem buildingPenetrationLoss_strictAnti_horizDist {g2 g3 deltaH dH1 dH2 : ℝ}
    (hg3 : 0 < g3) (hAlt : 0 < deltaH) (hd1 : 0 ≤ dH1) (h12 : dH1 < dH2) :
    buildingPenetrationLoss g2 g3 (dH2 / Real.sqrt (dH2 ^ 2 + deltaH ^ 2)) <
      buildingPenetrationLoss g2 g3 (dH1 / Real.sqrt (dH1 ^ 2 + deltaH ^ 2)) := by
  unfold buildingPenetrationLoss
  have hd2 : 0 < dH2 := lt_of_le_of_lt hd1 h12
  have hcos_lt := cos_horizDist_strictMono hAlt hd1 h12
  have hc2_lt_one : dH2 / Real.sqrt (dH2 ^ 2 + deltaH ^ 2) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by positivity))]
    exact (Real.lt_sqrt (le_of_lt hd2)).mpr (by linarith [sq_pos_of_pos hAlt])
  have hsub_pos : 0 < 1 - dH2 / Real.sqrt (dH2 ^ 2 + deltaH ^ 2) := by linarith
  have hsub_lt :
      1 - dH2 / Real.sqrt (dH2 ^ 2 + deltaH ^ 2) <
        1 - dH1 / Real.sqrt (dH1 ^ 2 + deltaH ^ 2) := by linarith
  have hsq :
      (1 - dH2 / Real.sqrt (dH2 ^ 2 + deltaH ^ 2)) ^ 2 <
        (1 - dH1 / Real.sqrt (dH1 ^ 2 + deltaH ^ 2)) ^ 2 := by
    rw [sq_lt_sq, abs_of_pos hsub_pos, abs_of_pos (by linarith)]
    exact hsub_lt
  have hmul :
      g3 * (1 - dH2 / Real.sqrt (dH2 ^ 2 + deltaH ^ 2)) ^ 2 <
        g3 * (1 - dH1 / Real.sqrt (dH1 ^ 2 + deltaH ^ 2)) ^ 2 :=
    mul_lt_mul_of_pos_left hsq hg3
  linarith

/-! ### Section III: Channel Rate, Minimum Transmit Power, and Placement Problem -/

/-- The downlink transmission rate $C_i = B \log_2 (1 + (P_{t,i} / L_i) / N)$ for indoor user $i$
over bandwidth $B$, transmit power $P_{t,i}$, linear path loss factor $L_i$, and noise power $N$. -/
noncomputable def userRate (B P_ti L_i N : ℝ) : ℝ :=
  B * Real.logb 2 (1 + (P_ti / L_i) / N)

/-- Unfolding lemma for `userRate`. -/
theorem userRate_def (B P_ti L_i N : ℝ) :
    userRate B P_ti L_i N = B * Real.logb 2 (1 + (P_ti / L_i) / N) := by
  rfl

/-- The downlink transmission rate for indoor user $i$ when the total bandwidth $B$ is divided
equally into $M$ orthogonal subchannels of bandwidth $B / M$. -/
noncomputable def subchannelUserRate (B : ℝ) (M : ℕ) (P_ti L_i N : ℝ) : ℝ :=
  (B / (M : ℝ)) * Real.logb 2 (1 + (P_ti / L_i) / N)

/-- Unfolding lemma for `subchannelUserRate`. -/
theorem subchannelUserRate_def (B : ℝ) (M : ℕ) (P_ti L_i N : ℝ) :
    subchannelUserRate B M P_ti L_i N = (B / (M : ℝ)) * Real.logb 2 (1 + (P_ti / L_i) / N) := by
  rfl

/-- The minimum UAV transmit power $P_{t,i,\min} = (2^{v M / B} - 1) N L_i$ required to achieve
target data rate $v$ for indoor user $i$ over a subchannel of bandwidth $B / M$. -/
noncomputable def minUserTransmitPower (v B : ℝ) (M : ℕ) (N L_i : ℝ) : ℝ :=
  (2 ^ (v * (M : ℝ) / B) - 1) * N * L_i

/-- Unfolding lemma for `minUserTransmitPower`. -/
theorem minUserTransmitPower_def (v B : ℝ) (M : ℕ) (N L_i : ℝ) :
    minUserTransmitPower v B M N L_i = (2 ^ (v * (M : ℝ) / B) - 1) * N * L_i := by
  rfl

/-- Allocating transmit power `minUserTransmitPower v B M N L_i` achieves exact subchannel rate $v$
whenever $B, M, N, L_i > 0$. -/
theorem subchannelUserRate_minUserTransmitPower {v B : ℝ} {M : ℕ} {N L_i : ℝ}
    (hB : 0 < B) (hM : 0 < M) (hN : 0 < N) (hL : 0 < L_i) :
    subchannelUserRate B M (minUserTransmitPower v B M N L_i) L_i N = v := by
  unfold subchannelUserRate minUserTransmitPower
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hL_ne : L_i ≠ 0 := ne_of_gt hL
  have hN_ne : N ≠ 0 := ne_of_gt hN
  have hB_ne : B ≠ 0 := ne_of_gt hB
  have hMr_ne : (M : ℝ) ≠ 0 := ne_of_gt hMr
  rw [mul_div_cancel_right₀ _ hL_ne, mul_div_cancel_right₀ _ hN_ne, add_sub_cancel]
  rw [Real.logb_rpow (by norm_num) (by norm_num)]
  field_simp

/-- The subchannel rate of user $i$ is at least $v$ if and only if the transmit power
$P_{t,i} \ge 0$ is at least `minUserTransmitPower v B M N L_i`. -/
theorem subchannelUserRate_ge_iff_minUserTransmitPower_le {v B : ℝ} {M : ℕ} {P_ti L_i N : ℝ}
    (hB : 0 < B) (hM : 0 < M) (hN : 0 < N) (hL : 0 < L_i) (hP : 0 ≤ P_ti) :
    v ≤ subchannelUserRate B M P_ti L_i N ↔ minUserTransmitPower v B M N L_i ≤ P_ti := by
  unfold subchannelUserRate minUserTransmitPower
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hBM : 0 < B / (M : ℝ) := div_pos hB hMr
  have hMB : 0 < (M : ℝ) / B := div_pos hMr hB
  rw [← div_le_iff₀' hBM, div_div_eq_mul_div]
  have h1_pos : 0 < 1 + P_ti / L_i / N := by positivity
  rw [← Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
  rw [Real.rpow_logb (by norm_num) (by norm_num) h1_pos]
  rw [← sub_le_iff_le_add', le_div_iff₀ hN, le_div_iff₀ hL]

/-- The total UAV transmit power $P = \sum_{i=1}^M (2^{v M / B} - 1) N L_i$ required to satisfy the
rate requirement $v$ for all $M$ indoor users. -/
noncomputable def totalTransmitPower (v B : ℝ) (M : ℕ) (N : ℝ) (L : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, (2 ^ (v * (M : ℝ) / B) - 1) * N * L i

/-- Unfolding lemma for `totalTransmitPower`. -/
theorem totalTransmitPower_def (v B : ℝ) (M : ℕ) (N : ℝ) (L : Fin M → ℝ) :
    totalTransmitPower v B M N L = ∑ i : Fin M, (2 ^ (v * (M : ℝ) / B) - 1) * N * L i := by
  rfl

/-- The total path loss $L_{\mathrm{Total}} = \sum_{i=1}^M L_i$ summed across all $M$ indoor
users. -/
def totalPathLoss (M : ℕ) (L : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, L i

/-- Unfolding lemma for `totalPathLoss`. -/
theorem totalPathLoss_def (M : ℕ) (L : Fin M → ℝ) :
    totalPathLoss M L = ∑ i : Fin M, L i := by
  rfl

/-- The maximum allowable total path loss
$L_{\max} = P_{t,\max} / ((2^{v M / B} - 1) N)$ corresponding to a UAV maximum transmit power budget
$P_{t,\max}$. -/
noncomputable def maxAllowablePathLoss (P_tmax v B : ℝ) (M : ℕ) (N : ℝ) : ℝ :=
  P_tmax / ((2 ^ (v * (M : ℝ) / B) - 1) * N)

/-- Unfolding lemma for `maxAllowablePathLoss`. -/
theorem maxAllowablePathLoss_def (P_tmax v B : ℝ) (M : ℕ) (N : ℝ) :
    maxAllowablePathLoss P_tmax v B M N = P_tmax / ((2 ^ (v * (M : ℝ) / B) - 1) * N) := by
  rfl

/-- Feasibility predicate for a 3D UAV placement `uav` subject to box coordinate bounds
$[x_{\min}, x_{\max}] \times [y_{\min}, y_{\max}] \times [z_{\min}, z_{\max}]$ and the maximum
allowable total path-loss constraint $L_{\mathrm{Total}} \le L_{\max}$. -/
def IsFeasibleUavPlacement (x_min x_max y_min y_max z_min z_max L_max : ℝ)
    (M : ℕ) (L : ℝ × ℝ × ℝ → Fin M → ℝ) (uav : ℝ × ℝ × ℝ) : Prop :=
  (x_min ≤ uav.1 ∧ uav.1 ≤ x_max) ∧
    (y_min ≤ uav.2.1 ∧ uav.2.1 ≤ y_max) ∧
    (z_min ≤ uav.2.2 ∧ uav.2.2 ≤ z_max) ∧
    totalPathLoss M (L uav) ≤ L_max

/-- Unfolding lemma for `IsFeasibleUavPlacement`. -/
theorem isFeasibleUavPlacement_def (x_min x_max y_min y_max z_min z_max L_max : ℝ)
    (M : ℕ) (L : ℝ × ℝ × ℝ → Fin M → ℝ) (uav : ℝ × ℝ × ℝ) :
    IsFeasibleUavPlacement x_min x_max y_min y_max z_min z_max L_max M L uav =
      ((x_min ≤ uav.1 ∧ uav.1 ≤ x_max) ∧
        (y_min ≤ uav.2.1 ∧ uav.2.1 ≤ y_max) ∧
        (z_min ≤ uav.2.2 ∧ uav.2.2 ≤ z_max) ∧
        totalPathLoss M (L uav) ≤ L_max) := by
  rfl

/-- Equivalence characterization of `IsFeasibleUavPlacement`. -/
@[simp, grind =]
theorem isFeasibleUavPlacement_iff {x_min x_max y_min y_max z_min z_max L_max : ℝ}
    {M : ℕ} {L : ℝ × ℝ × ℝ → Fin M → ℝ} {uav : ℝ × ℝ × ℝ} :
    IsFeasibleUavPlacement x_min x_max y_min y_max z_min z_max L_max M L uav ↔
      (x_min ≤ uav.1 ∧ uav.1 ≤ x_max) ∧
        (y_min ≤ uav.2.1 ∧ uav.2.1 ≤ y_max) ∧
        (z_min ≤ uav.2.2 ∧ uav.2.2 ≤ z_max) ∧
        totalPathLoss M (L uav) ≤ L_max := by
  rfl

/-- The total transmit power factors as the constant $(2^{v M / B} - 1) N$ times the total path loss
$L_{\mathrm{Total}}$. -/
theorem totalTransmitPower_eq_const_mul_totalPathLoss (v B : ℝ) (M : ℕ) (N : ℝ) (L : Fin M → ℝ) :
    totalTransmitPower v B M N L = (2 ^ (v * (M : ℝ) / B) - 1) * N * totalPathLoss M L := by
  unfold totalTransmitPower totalPathLoss
  rw [Finset.mul_sum]

/-- When $v, B, M, N > 0$, the total transmit power is at most $P_{t,\max}$ if and only if the total
path loss is at most $L_{\max} = P_{t,\max} / ((2^{v M / B} - 1) N)$. -/
theorem totalTransmitPower_le_iff_totalPathLoss_le_maxAllowable {P_tmax v B : ℝ} {M : ℕ} {N : ℝ}
    {L : Fin M → ℝ} (hv : 0 < v) (hB : 0 < B) (hM : 0 < M) (hN : 0 < N) :
    totalTransmitPower v B M N L ≤ P_tmax ↔
      totalPathLoss M L ≤ maxAllowablePathLoss P_tmax v B M N := by
  rw [totalTransmitPower_eq_const_mul_totalPathLoss, maxAllowablePathLoss]
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hexp : 0 < v * (M : ℝ) / B := by positivity
  have hpow : 1 < (2 : ℝ) ^ (v * (M : ℝ) / B) :=
    Real.one_lt_rpow (by norm_num) hexp
  have hconst : 0 < (2 ^ (v * (M : ℝ) / B) - 1) * N :=
    mul_pos (sub_pos.mpr hpow) hN
  rw [mul_comm _ (totalPathLoss M L), le_div_iff₀ hconst]

/-- When $v, B, M, N > 0$, a UAV location `uav` minimizes total transmit power over a feasible set
$S$ if and only if it minimizes total path loss over $S$. -/
theorem isMinOn_totalTransmitPower_iff_isMinOn_totalPathLoss {v B : ℝ} {M : ℕ} {N : ℝ}
    {L : ℝ × ℝ × ℝ → Fin M → ℝ} {S : Set (ℝ × ℝ × ℝ)} {uav : ℝ × ℝ × ℝ}
    (hv : 0 < v) (hB : 0 < B) (hM : 0 < M) (hN : 0 < N) :
    IsMinOn (fun p ↦ totalTransmitPower v B M N (L p)) S uav ↔
      IsMinOn (fun p ↦ totalPathLoss M (L p)) S uav := by
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hexp : 0 < v * (M : ℝ) / B := by positivity
  have hpow : 1 < (2 : ℝ) ^ (v * (M : ℝ) / B) :=
    Real.one_lt_rpow (by norm_num) hexp
  have hconst : 0 < (2 ^ (v * (M : ℝ) / B) - 1) * N :=
    mul_pos (sub_pos.mpr hpow) hN
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal,
    totalTransmitPower_eq_const_mul_totalPathLoss]
  refine ⟨fun h p hp ↦ (mul_le_mul_iff_right₀ hconst).mp (h p hp),
    fun h p hp ↦ (mul_le_mul_iff_right₀ hconst).mpr (h p hp)⟩

end Papers.arxiv_1705_09770

end
