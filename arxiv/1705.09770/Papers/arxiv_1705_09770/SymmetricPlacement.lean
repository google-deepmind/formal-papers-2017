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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_1705_09770.SystemModel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Symmetric Indoor User Placement and Midplane Optimality

Formalization of Section IV.B of Shakhatreh, Khreishah, and Ji (`arXiv:1705.09770v1`) in
`Papers.arxiv_1705_09770`: midplane reflections (`reflectZ`, `reflectY`, `IsZSymmetricUsers`,
`IsYSymmetricUsers`), total path loss and $m_1 / m_2$ altitude split (`uavTotalPathLoss`,
`ituUavTotalPathLoss`, `pathLossConstK`, `uavTotalPathLoss_eq_split_alt`), first-order midplane
stationarity in $z_{\mathrm{UAV}}$ and $y_{\mathrm{UAV}}$ (`totalPathLossDerivZ_mid_eq_zero`,
`hasDerivAt_uavTotalPathLoss_z_mid`, `totalPathLossDerivY_mid_eq_zero`,
`hasDerivAt_uavTotalPathLoss_y_mid`), and convexity/stand-off global optimality theorems
(`uavTotalPathLoss_midZ_le_of_convexOn`, `uavTotalPathLoss_midY_le_of_convexOn`,
`userPathLossSecondDerivZ`, `convexOn_uavTotalPathLoss_z_of_distHoriz_ge`,
`uavTotalPathLoss_midZ_le_of_distHoriz_ge`, `ituUavTotalPathLoss_midZ_le_of_x_le_neg_height`,
`totalTransmitPower_midZ_le_of_distHoriz_ge`).

## Source correspondence & errata

* Section IV.B, Theorems 2 & 3: The paper proves first-order stationarity at $z_{\mathrm{UAV}} =
  0.5 z_b$ and $y_{\mathrm{UAV}} = 0.5 y_b$; global minimization requires convexity or horizontal
  stand-off (e.g. $d_{H,i} \ge z_b$, satisfied when $x_{\mathrm{UAV}} \le -z_b$). Explicit
  small-stand-off counterexamples are formalized in the companion module.
-/

public section

namespace Papers.arxiv_1705_09770

/-! ### Section IV.B: Reflection Symmetries Across the $xy$ and $xz$ Midplanes -/

/-- Reflection of $p = (x, y, z)$ across the horizontal midplane $z = 0.5 z_b$. -/
def reflectZ (z_b : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, p.2.1, z_b - p.2.2)
/-- Unfolding lemma for `reflectZ`. -/
theorem reflectZ_def (z_b : ℝ) (p : ℝ × ℝ × ℝ) :
    reflectZ z_b p = (p.1, p.2.1, z_b - p.2.2) := by rfl
/-- Coordinate evaluation of `reflectZ`. -/
@[simp, grind =] theorem reflectZ_apply (z_b x y z : ℝ) :
    reflectZ z_b (x, y, z) = (x, y, z_b - z) := by rfl
/-- Reflecting twice across $z = 0.5 z_b$ is the identity. -/
@[simp] theorem reflectZ_reflectZ (z_b : ℝ) (p : ℝ × ℝ × ℝ) :
    reflectZ z_b (reflectZ z_b p) = p := by rcases p with ⟨x, y, z⟩; simp [reflectZ]
/-- Every point on $z = 0.5 z_b$ is fixed by `reflectZ z_b`. -/
theorem reflectZ_mid (z_b x y : ℝ) : reflectZ z_b (x, y, 0.5 * z_b) = (x, y, 0.5 * z_b) := by
  ext <;> simp; linarith
/-- The building box $[0, x_b] \times [0, y_b] \times [0, z_b]$ is invariant under `reflectZ`. -/
theorem mem_buildingBox_reflectZ {x_b y_b z_b : ℝ} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ buildingBox x_b y_b z_b) : reflectZ z_b p ∈ buildingBox x_b y_b z_b := by
  rcases p with ⟨x, y, z⟩; simp only [mem_buildingBox_iff, reflectZ_apply] at hp ⊢
  exact ⟨hp.1, hp.2.1, by linarith, by linarith⟩
/-- Reflection of $p = (x, y, z)$ across the vertical midplane $y = 0.5 y_b$. -/
def reflectY (y_b : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, y_b - p.2.1, p.2.2)
/-- Unfolding lemma for `reflectY`. -/
theorem reflectY_def (y_b : ℝ) (p : ℝ × ℝ × ℝ) :
    reflectY y_b p = (p.1, y_b - p.2.1, p.2.2) := by rfl
/-- Coordinate evaluation of `reflectY`. -/
@[simp, grind =] theorem reflectY_apply (y_b x y z : ℝ) :
    reflectY y_b (x, y, z) = (x, y_b - y, z) := by rfl
/-- Reflecting twice across $y = 0.5 y_b$ is the identity. -/
@[simp] theorem reflectY_reflectY (y_b : ℝ) (p : ℝ × ℝ × ℝ) :
    reflectY y_b (reflectY y_b p) = p := by rcases p with ⟨x, y, z⟩; simp [reflectY]
/-- Every point on $y = 0.5 y_b$ is fixed by `reflectY y_b`. -/
theorem reflectY_mid (y_b x z : ℝ) : reflectY y_b (x, 0.5 * y_b, z) = (x, 0.5 * y_b, z) := by
  ext <;> simp; linarith
/-- The building box $[0, x_b] \times [0, y_b] \times [0, z_b]$ is invariant under `reflectY`. -/
theorem mem_buildingBox_reflectY {x_b y_b z_b : ℝ} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ buildingBox x_b y_b z_b) : reflectY y_b p ∈ buildingBox x_b y_b z_b := by
  rcases p with ⟨x, y, z⟩; simp only [mem_buildingBox_iff, reflectY_apply] at hp ⊢
  exact ⟨hp.1, ⟨by linarith, by linarith⟩, hp.2.2⟩
/-- Reflections across $z = 0.5 z_b$ and $y = 0.5 y_b$ commute. -/
theorem reflectZ_comm_reflectY (y_b z_b : ℝ) (p : ℝ × ℝ × ℝ) :
    reflectZ z_b (reflectY y_b p) = reflectY y_b (reflectZ z_b p) := by rcases p with ⟨x, y, z⟩; rfl
/-- Four corner points defining the horizontal $xy$-symmetry midplane $z = 0.5 z_b$. -/
noncomputable def xySymmetryPlaneCorners (x_b y_b z_b : ℝ) : Fin 4 → ℝ × ℝ × ℝ :=
  ![(0, 0, 0.5 * z_b), (x_b, 0, 0.5 * z_b), (x_b, y_b, 0.5 * z_b), (0, y_b, 0.5 * z_b)]
/-- Unfolding lemma for `xySymmetryPlaneCorners`. -/
theorem xySymmetryPlaneCorners_def (x_b y_b z_b : ℝ) : xySymmetryPlaneCorners x_b y_b z_b =
    ![(0, 0, 0.5 * z_b), (x_b, 0, 0.5 * z_b), (x_b, y_b, 0.5 * z_b), (0, y_b, 0.5 * z_b)] := by rfl
/-- Each corner of the $xy$-symmetry midplane is fixed by `reflectZ z_b`. -/
@[simp] theorem reflectZ_xySymmetryPlaneCorners (x_b y_b z_b : ℝ) (i : Fin 4) :
    reflectZ z_b (xySymmetryPlaneCorners x_b y_b z_b i) = xySymmetryPlaneCorners x_b y_b z_b i := by
  fin_cases i <;> exact reflectZ_mid z_b _ _
/-- Each corner of the $xy$-symmetry midplane lies in `buildingBox` when $x_b, y_b, z_b \ge 0$. -/
theorem xySymmetryPlaneCorners_mem_buildingBox {x_b y_b z_b : ℝ} (hx : 0 ≤ x_b) (hy : 0 ≤ y_b)
    (hz : 0 ≤ z_b) (i : Fin 4) : xySymmetryPlaneCorners x_b y_b z_b i ∈ buildingBox x_b y_b z_b :=
  by fin_cases i <;> simp [xySymmetryPlaneCorners, hx, hy, show 0 ≤ 0.5 * z_b by linarith,
    show 0.5 * z_b ≤ z_b by linarith]
/-- Four corner points defining the vertical $xz$-symmetry midplane $y = 0.5 y_b$. -/
noncomputable def xzSymmetryPlaneCorners (x_b y_b z_b : ℝ) : Fin 4 → ℝ × ℝ × ℝ :=
  ![(0, 0.5 * y_b, 0), (x_b, 0.5 * y_b, 0), (x_b, 0.5 * y_b, z_b), (0, 0.5 * y_b, z_b)]
/-- Unfolding lemma for `xzSymmetryPlaneCorners`. -/
theorem xzSymmetryPlaneCorners_def (x_b y_b z_b : ℝ) : xzSymmetryPlaneCorners x_b y_b z_b =
    ![(0, 0.5 * y_b, 0), (x_b, 0.5 * y_b, 0), (x_b, 0.5 * y_b, z_b), (0, 0.5 * y_b, z_b)] := by rfl
/-- Each corner of the $xz$-symmetry midplane is fixed by `reflectY y_b`. -/
@[simp] theorem reflectY_xzSymmetryPlaneCorners (x_b y_b z_b : ℝ) (i : Fin 4) :
    reflectY y_b (xzSymmetryPlaneCorners x_b y_b z_b i) = xzSymmetryPlaneCorners x_b y_b z_b i := by
  fin_cases i <;> exact reflectY_mid y_b _ _
/-- Each corner of the $xz$-symmetry midplane lies in `buildingBox` when $x_b, y_b, z_b \ge 0$. -/
theorem xzSymmetryPlaneCorners_mem_buildingBox {x_b y_b z_b : ℝ} (hx : 0 ≤ x_b) (hy : 0 ≤ y_b)
    (hz : 0 ≤ z_b) (i : Fin 4) : xzSymmetryPlaneCorners x_b y_b z_b i ∈ buildingBox x_b y_b z_b :=
  by fin_cases i <;> simp [xzSymmetryPlaneCorners, hx, show 0 ≤ 0.5 * y_b by linarith,
    show 0.5 * y_b ≤ y_b by linarith, hz]
/-- Symmetry predicate for indoor users across $z = 0.5 z_b$ via permutation $\sigma$. -/
def IsZSymmetricUsers (z_b : ℝ) {M : ℕ} (users : Fin M → ℝ × ℝ × ℝ) (σ : Fin M ≃ Fin M) : Prop :=
  ∀ i : Fin M, users (σ i) = reflectZ z_b (users i)
/-- Unfolding lemma for `IsZSymmetricUsers`. -/
theorem isZSymmetricUsers_def (z_b : ℝ) {M : ℕ} (users : Fin M → ℝ × ℝ × ℝ) (σ : Fin M ≃ Fin M) :
    IsZSymmetricUsers z_b users σ = (∀ i : Fin M, users (σ i) = reflectZ z_b (users i)) := by rfl
/-- Equivalence characterization of `IsZSymmetricUsers`. -/
@[simp, grind =] theorem isZSymmetricUsers_iff {z_b : ℝ} {M : ℕ} {users : Fin M → ℝ × ℝ × ℝ}
    {σ : Fin M ≃ Fin M} :
    IsZSymmetricUsers z_b users σ ↔ ∀ i : Fin M, users (σ i) = reflectZ z_b (users i) := by rfl
/-- Symmetry predicate for indoor users across $y = 0.5 y_b$ via permutation $\sigma$. -/
def IsYSymmetricUsers (y_b : ℝ) {M : ℕ} (users : Fin M → ℝ × ℝ × ℝ) (σ : Fin M ≃ Fin M) : Prop :=
  ∀ i : Fin M, users (σ i) = reflectY y_b (users i)
/-- Unfolding lemma for `IsYSymmetricUsers`. -/
theorem isYSymmetricUsers_def (y_b : ℝ) {M : ℕ} (users : Fin M → ℝ × ℝ × ℝ) (σ : Fin M ≃ Fin M) :
    IsYSymmetricUsers y_b users σ = (∀ i : Fin M, users (σ i) = reflectY y_b (users i)) := by rfl
/-- Equivalence characterization of `IsYSymmetricUsers`. -/
@[simp, grind =] theorem isYSymmetricUsers_iff {y_b : ℝ} {M : ℕ} {users : Fin M → ℝ × ℝ × ℝ}
    {σ : Fin M ≃ Fin M} :
    IsYSymmetricUsers y_b users σ ↔ ∀ i : Fin M, users (σ i) = reflectY y_b (users i) := by rfl

/-! ### Reflection Invariance of Geometric Distances and Single-User Path Loss -/

/-- `distHoriz` is invariant under `reflectZ z_b` in the user argument. -/
@[simp] theorem distHoriz_reflectZ_right (z_b : ℝ) (uav user : ℝ × ℝ × ℝ) :
    distHoriz uav (reflectZ z_b user) = distHoriz uav user := by
  rw [distHoriz_def, distHoriz_def, reflectZ_def]
/-- `distHoriz` is invariant under `reflectZ z_b` in the UAV argument. -/
@[simp] theorem distHoriz_reflectZ_left (z_b : ℝ) (uav user : ℝ × ℝ × ℝ) :
    distHoriz (reflectZ z_b uav) user = distHoriz uav user := by
  rw [distHoriz_def, distHoriz_def, reflectZ_def]
/-- `dist3D` is preserved under `reflectZ z_b` on both arguments. -/
@[simp] theorem dist3D_reflectZ (z_b : ℝ) (uav user : ℝ × ℝ × ℝ) :
    dist3D (reflectZ z_b uav) (reflectZ z_b user) = dist3D uav user := by
  rw [dist3D_def, dist3D_def, reflectZ_def, reflectZ_def]; congr 1; ring
/-- `cosIncidentAngle` is preserved under `reflectZ z_b` on both arguments. -/
@[simp] theorem cosIncidentAngle_reflectZ (z_b : ℝ) (uav user : ℝ × ℝ × ℝ) :
    cosIncidentAngle (reflectZ z_b uav) (reflectZ z_b user) = cosIncidentAngle uav user := by
  rw [cosIncidentAngle_def, cosIncidentAngle_def, distHoriz_reflectZ_left,
    distHoriz_reflectZ_right, dist3D_reflectZ]
/-- `indoorDist2D` is invariant under `reflectZ z_b`. -/
@[simp] theorem indoorDist2D_reflectZ (z_b : ℝ) (user : ℝ × ℝ × ℝ) :
    indoorDist2D (reflectZ z_b user) = indoorDist2D user := by
  rw [indoorDist2D_def, indoorDist2D_def, reflectZ_def]
/-- `userPathLoss` is preserved under `reflectZ z_b` on both arguments. -/
@[simp] theorem userPathLoss_reflectZ (w f_Ghz g1 g2 g3 g4 z_b : ℝ) (uav user : ℝ × ℝ × ℝ)
    (d2D : ℝ) : userPathLoss w f_Ghz g1 g2 g3 g4 (reflectZ z_b uav) (reflectZ z_b user) d2D =
      userPathLoss w f_Ghz g1 g2 g3 g4 uav user d2D := by
  rw [userPathLoss_def, userPathLoss_def, dist3D_reflectZ, cosIncidentAngle_reflectZ]
/-- `distHoriz` is preserved under `reflectY y_b` on both arguments. -/
@[simp] theorem distHoriz_reflectY (y_b : ℝ) (uav user : ℝ × ℝ × ℝ) :
    distHoriz (reflectY y_b uav) (reflectY y_b user) = distHoriz uav user := by
  rw [distHoriz_def, distHoriz_def, reflectY_def, reflectY_def]; congr 1; ring
/-- `dist3D` is preserved under `reflectY y_b` on both arguments. -/
@[simp] theorem dist3D_reflectY (y_b : ℝ) (uav user : ℝ × ℝ × ℝ) :
    dist3D (reflectY y_b uav) (reflectY y_b user) = dist3D uav user := by
  rw [dist3D_def, dist3D_def, reflectY_def, reflectY_def]; congr 1; ring
/-- `cosIncidentAngle` is preserved under `reflectY y_b` on both arguments. -/
@[simp] theorem cosIncidentAngle_reflectY (y_b : ℝ) (uav user : ℝ × ℝ × ℝ) :
    cosIncidentAngle (reflectY y_b uav) (reflectY y_b user) = cosIncidentAngle uav user := by
  rw [cosIncidentAngle_def, cosIncidentAngle_def, distHoriz_reflectY, dist3D_reflectY]
/-- `indoorDist2D` is invariant under `reflectY y_b`. -/
@[simp] theorem indoorDist2D_reflectY (y_b : ℝ) (user : ℝ × ℝ × ℝ) :
    indoorDist2D (reflectY y_b user) = indoorDist2D user := by
  rw [indoorDist2D_def, indoorDist2D_def, reflectY_def]
/-- `userPathLoss` is preserved under `reflectY y_b` on both arguments. -/
@[simp] theorem userPathLoss_reflectY (w f_Ghz g1 g2 g3 g4 y_b : ℝ) (uav user : ℝ × ℝ × ℝ)
    (d2D : ℝ) : userPathLoss w f_Ghz g1 g2 g3 g4 (reflectY y_b uav) (reflectY y_b user) d2D =
      userPathLoss w f_Ghz g1 g2 g3 g4 uav user d2D := by
  rw [userPathLoss_def, userPathLoss_def, dist3D_reflectY, cosIncidentAngle_reflectY]

/-! ### Total Path Loss Decomposition and $m_1 / m_2$ Altitude Split -/

section PathLossParams
variable (w f_Ghz g1 g2 g3 g4 : ℝ) {M : ℕ}

/-- Total path loss $L_{\mathrm{Total}}$ across $M$ indoor users at UAV position `uav`. -/
noncomputable def uavTotalPathLoss (users : Fin M → ℝ × ℝ × ℝ) (d2D : Fin M → ℝ)
    (uav : ℝ × ℝ × ℝ) : ℝ :=
  totalPathLoss M (fun i ↦ userPathLoss w f_Ghz g1 g2 g3 g4 uav (users i) (d2D i))
/-- Unfolding lemma for `uavTotalPathLoss`. -/
theorem uavTotalPathLoss_def (users : Fin M → ℝ × ℝ × ℝ) (d2D : Fin M → ℝ) (uav : ℝ × ℝ × ℝ) :
    uavTotalPathLoss w f_Ghz g1 g2 g3 g4 users d2D uav =
      totalPathLoss M (fun i ↦ userPathLoss w f_Ghz g1 g2 g3 g4 uav (users i) (d2D i)) := by rfl
/-- Total path loss $L_{\mathrm{Total}}$ under ITU-R M.2135 constants and $d_{2D,i} = x_i$. -/
noncomputable def ituUavTotalPathLoss (users : Fin M → ℝ × ℝ × ℝ) (uav : ℝ × ℝ × ℝ) : ℝ :=
  totalPathLoss M (fun i ↦ ituUserPathLoss uav (users i))
/-- Unfolding lemma for `ituUavTotalPathLoss`. -/
theorem ituUavTotalPathLoss_def (users : Fin M → ℝ × ℝ × ℝ) (uav : ℝ × ℝ × ℝ) :
    ituUavTotalPathLoss users uav =
      totalPathLoss M (fun i ↦ ituUserPathLoss uav (users i)) := by rfl
/-- `ituUavTotalPathLoss` equals `uavTotalPathLoss` at ITU-R M.2135 constants. -/
theorem ituUavTotalPathLoss_eq_uavTotalPathLoss (users : Fin M → ℝ × ℝ × ℝ) (uav : ℝ × ℝ × ℝ) :
    ituUavTotalPathLoss users uav = uavTotalPathLoss ituW ituFreqGhz ituG1 ituG2 ituG3 ituG4 users
      (fun i ↦ indoorDist2D (users i)) uav := by
  simp only [ituUavTotalPathLoss_def, uavTotalPathLoss_def, ituUserPathLoss_def]
/-- UAV-independent additive constant $K$. -/
noncomputable def pathLossConstK (d2D : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, (w * Real.logb 10 f_Ghz + g1 + g2 + g4 * d2D i)
/-- Unfolding lemma for `pathLossConstK`. -/
theorem pathLossConstK_def (d2D : Fin M → ℝ) : pathLossConstK w f_Ghz g1 g2 g4 d2D =
    ∑ i : Fin M, (w * Real.logb 10 f_Ghz + g1 + g2 + g4 * d2D i) := by rfl
/-- Decomposition of `uavTotalPathLoss` into the UAV-dependent sum plus constant $K$. -/
theorem uavTotalPathLoss_eq_sum_add_pathLossConstK (users : Fin M → ℝ × ℝ × ℝ) (d2D : Fin M → ℝ)
    (uav : ℝ × ℝ × ℝ) : uavTotalPathLoss w f_Ghz g1 g2 g3 g4 users d2D uav =
      (∑ i : Fin M, (w * Real.logb 10 (dist3D uav (users i)) +
        g3 * (1 - cosIncidentAngle uav (users i)) ^ 2)) + pathLossConstK w f_Ghz g1 g2 g4 d2D := by
  simp only [uavTotalPathLoss_def, totalPathLoss_def, pathLossConstK_def, userPathLoss_def,
    outdoorIndoorPathLoss_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Splitting total path loss into users below ($m_1$), above ($m_2$), and at the UAV altitude. -/
theorem uavTotalPathLoss_eq_split_alt (users : Fin M → ℝ × ℝ × ℝ) (d2D : Fin M → ℝ)
    (uav : ℝ × ℝ × ℝ) [DecidablePred (fun i ↦ (users i).2.2 < uav.2.2)]
    [DecidablePred (fun i ↦ uav.2.2 < (users i).2.2)]
    [DecidablePred (fun i ↦ (users i).2.2 = uav.2.2)] :
    uavTotalPathLoss w f_Ghz g1 g2 g3 g4 users d2D uav =
      (∑ i ∈ Finset.univ.filter (fun i ↦ (users i).2.2 < uav.2.2),
        (w * Real.logb 10 (dist3D uav (users i)) +
          g3 * (1 - cosIncidentAngle uav (users i)) ^ 2)) +
      (∑ i ∈ Finset.univ.filter (fun i ↦ uav.2.2 < (users i).2.2),
        (w * Real.logb 10 (dist3D uav (users i)) +
          g3 * (1 - cosIncidentAngle uav (users i)) ^ 2)) +
      (∑ i ∈ Finset.univ.filter (fun i ↦ (users i).2.2 = uav.2.2),
        (w * Real.logb 10 (dist3D uav (users i)) +
          g3 * (1 - cosIncidentAngle uav (users i)) ^ 2)) +
      pathLossConstK w f_Ghz g1 g2 g4 d2D := by
  rw [uavTotalPathLoss_eq_sum_add_pathLossConstK]
  let s1 := Finset.univ.filter (fun i : Fin M ↦ (users i).2.2 < uav.2.2)
  let s2 := Finset.univ.filter (fun i : Fin M ↦ uav.2.2 < (users i).2.2)
  let s3 := Finset.univ.filter (fun i : Fin M ↦ (users i).2.2 = uav.2.2)
  have hd12 : Disjoint s1 s2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hd123 : Disjoint (s1 ∪ s2) s3 := Finset.disjoint_left.mpr fun i hi h3 ↦ by
    simp only [s1, s2, s3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi h3
    rcases hi with h1 | h2 <;> linarith
  have hu : s1 ∪ s2 ∪ s3 = Finset.univ := by
    ext i; simp only [s1, s2, s3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; rcases lt_trichotomy (users i).2.2 uav.2.2 with h | h | h <;> tauto
  rw [← Finset.sum_union hd12, ← Finset.sum_union hd123, hu]
/-- Derivative of $\sqrt{(t - a)^2 + c}$ with respect to $t$ at $t_0$. -/
theorem hasDerivAt_sqrt_sq_add (t₀ a c : ℝ) (h : (t₀ - a) ^ 2 + c ≠ 0) :
    HasDerivAt (fun t ↦ Real.sqrt ((t - a) ^ 2 + c))
      ((t₀ - a) / Real.sqrt ((t₀ - a) ^ 2 + c)) t₀ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t - a) 1 t₀ := (hasDerivAt_id t₀).sub_const a
  have h2 : HasDerivAt (fun t : ℝ ↦ (t - a) ^ 2) (2 * (t₀ - a)) t₀ := by
    convert h1.pow 2 using 1; ring
  convert (h2.add_const c).sqrt h using 1; ring
/-- Chain rule for `userPathLoss` along a curve $\gamma : \mathbb{R} \to \mathbb{R}^3$. -/
theorem hasDerivAt_userPathLoss_of_coord (d2D t₀ dH' d3D' : ℝ) (γ : ℝ → ℝ × ℝ × ℝ)
    (user : ℝ × ℝ × ℝ) (hd_ne : dist3D (γ t₀) user ≠ 0)
    (hH_deriv : HasDerivAt (fun t ↦ distHoriz (γ t) user) dH' t₀)
    (hd_deriv : HasDerivAt (fun t ↦ dist3D (γ t) user) d3D' t₀) :
    HasDerivAt (fun t ↦ userPathLoss w f_Ghz g1 g2 g3 g4 (γ t) user d2D)
      ((w / Real.log 10) * (d3D' / dist3D (γ t₀) user) + 2 * g3 *
        (1 - distHoriz (γ t₀) user / dist3D (γ t₀) user) *
        (-(dH' * dist3D (γ t₀) user - distHoriz (γ t₀) user * d3D') / dist3D (γ t₀) user ^ 2)) t₀ :=
  by
  have hlog : HasDerivAt (fun t ↦ w * Real.logb 10 (dist3D (γ t) user))
      ((w / Real.log 10) * (d3D' / dist3D (γ t₀) user)) t₀ := by
    convert ((hd_deriv.log hd_ne).div_const (Real.log 10)).const_mul w using 1
    all_goals first | (ext t; simp only [Real.logb]) | ring
  have hcos : HasDerivAt (fun t ↦ 1 - cosIncidentAngle (γ t) user)
      (-(dH' * dist3D (γ t₀) user - distHoriz (γ t₀) user * d3D') / dist3D (γ t₀) user ^ 2) t₀ := by
    convert (hH_deriv.div hd_deriv hd_ne).const_sub 1 using 1
    all_goals first | (ext t; simp only [Pi.div_apply, cosIncidentAngle_def]) | ring
  have hpen : HasDerivAt (fun t ↦ g3 * (1 - cosIncidentAngle (γ t) user) ^ 2) (2 * g3 *
      (1 - distHoriz (γ t₀) user / dist3D (γ t₀) user) *
      (-(dH' * dist3D (γ t₀) user - distHoriz (γ t₀) user * d3D') / dist3D (γ t₀) user ^ 2)) t₀ :=
    by convert (hcos.pow 2).const_mul g3 using 1; simp only [cosIncidentAngle_def]; ring
  convert ((hlog.add hpen).add_const (w * Real.logb 10 f_Ghz + g1 + g2 + g4 * d2D)) using 1
  ext t; simp only [Pi.add_apply, userPathLoss_def, outdoorIndoorPathLoss_eq]; ring

/-! ### Partial Derivative in $z_{\mathrm{UAV}}$ and Midplane Stationarity -/

/-- Partial derivative $\partial L_i / \partial z_{\mathrm{UAV}}$ of single-user path loss. -/
noncomputable def userPathLossDerivZ (uav user : ℝ × ℝ × ℝ) : ℝ :=
  (w / Real.log 10) * ((uav.2.2 - user.2.2) / dist3D uav user ^ 2) + 2 * g3 *
    (1 - distHoriz uav user / dist3D uav user) *
      (distHoriz uav user * (uav.2.2 - user.2.2) / dist3D uav user ^ 3)
/-- Unfolding lemma for `userPathLossDerivZ`. -/
theorem userPathLossDerivZ_def (uav user : ℝ × ℝ × ℝ) : userPathLossDerivZ w g3 uav user =
    (w / Real.log 10) * ((uav.2.2 - user.2.2) / dist3D uav user ^ 2) + 2 * g3 *
      (1 - distHoriz uav user / dist3D uav user) *
        (distHoriz uav user * (uav.2.2 - user.2.2) / dist3D uav user ^ 3) := by rfl
/-- Total partial derivative $\mathrm{d} L_{\mathrm{Total}} / \mathrm{d} z_{\mathrm{UAV}}$. -/
noncomputable def totalPathLossDerivZ (users : Fin M → ℝ × ℝ × ℝ) (uav : ℝ × ℝ × ℝ) : ℝ :=
  ∑ i : Fin M, userPathLossDerivZ w g3 uav (users i)
/-- Unfolding lemma for `totalPathLossDerivZ`. -/
theorem totalPathLossDerivZ_def (users : Fin M → ℝ × ℝ × ℝ) (uav : ℝ × ℝ × ℝ) :
    totalPathLossDerivZ w g3 users uav =
      ∑ i : Fin M, userPathLossDerivZ w g3 uav (users i) := by rfl
/-- Rewriting `userPathLossDerivZ` using $-(z_i - z_{\mathrm{UAV}})$ for $m_2$ users. -/
theorem userPathLossDerivZ_eq_neg_sub (uav user : ℝ × ℝ × ℝ) : userPathLossDerivZ w g3 uav user =
    (w / Real.log 10) * (-(user.2.2 - uav.2.2) / dist3D uav user ^ 2) + 2 * g3 *
      (1 - distHoriz uav user / dist3D uav user) *
        (-distHoriz uav user * (user.2.2 - uav.2.2) / dist3D uav user ^ 3) := by
  unfold userPathLossDerivZ; ring
/-- Derivative of `dist3D (uav.1, uav.2.1, z) user` with respect to $z$ at `uav.2.2`. -/
theorem hasDerivAt_dist3D_z {uav user : ℝ × ℝ × ℝ} (hd : dist3D uav user ≠ 0) :
    HasDerivAt (fun z ↦ dist3D (uav.1, uav.2.1, z) user)
      ((uav.2.2 - user.2.2) / dist3D uav user) uav.2.2 := by
  have hsq : (uav.2.2 - user.2.2) ^ 2 + ((uav.1 - user.1) ^ 2 + (uav.2.1 - user.2.1) ^ 2) ≠ 0 := by
    rw [add_comm, ← sq_dist3D]; exact pow_ne_zero 2 hd
  convert hasDerivAt_sqrt_sq_add uav.2.2 user.2.2 _ hsq using 1
  all_goals (try ext z); simp only [dist3D_def, add_comm]
/-- Single-user path loss has $z$-derivative `userPathLossDerivZ` when `dist3D uav user ≠ 0`. -/
theorem hasDerivAt_userPathLoss_z (d2D : ℝ) {uav user : ℝ × ℝ × ℝ} (hd : dist3D uav user ≠ 0) :
    HasDerivAt (fun z ↦ userPathLoss w f_Ghz g1 g2 g3 g4 (uav.1, uav.2.1, z) user d2D)
      (userPathLossDerivZ w g3 uav user) uav.2.2 := by
  have h := hasDerivAt_userPathLoss_of_coord w f_Ghz g1 g2 g3 g4 d2D uav.2.2 0
    ((uav.2.2 - user.2.2) / dist3D uav user) (fun z ↦ (uav.1, uav.2.1, z)) user
    (by simpa only [Prod.mk.eta] using hd)
    (by simp only [distHoriz_def]; exact hasDerivAt_const uav.2.2 _) (hasDerivAt_dist3D_z hd)
  rw [userPathLossDerivZ_def]; convert h using 1; simp only [Prod.mk.eta]; ring
/-- Total path loss has $z$-derivative `totalPathLossDerivZ` when distinct from all users. -/
theorem hasDerivAt_uavTotalPathLoss_z (users : Fin M → ℝ × ℝ × ℝ) (d2D : Fin M → ℝ)
    {uav : ℝ × ℝ × ℝ} (hd : ∀ i : Fin M, dist3D uav (users i) ≠ 0) :
    HasDerivAt (fun z ↦ uavTotalPathLoss w f_Ghz g1 g2 g3 g4 users d2D (uav.1, uav.2.1, z))
      (totalPathLossDerivZ w g3 users uav) uav.2.2 := by
  simp only [uavTotalPathLoss_def, totalPathLoss_def, totalPathLossDerivZ_def]
  exact HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_userPathLoss_z w f_Ghz g1 g2 g3 g4 (d2D i) (hd i)
/-- Under `reflectZ z_b` on both UAV and user, `userPathLossDerivZ` negates. -/
@[simp] theorem userPathLossDerivZ_reflectZ (z_b : ℝ) (uav user : ℝ × ℝ × ℝ) :
    userPathLossDerivZ w g3 (reflectZ z_b uav) (reflectZ z_b user) =
      -userPathLossDerivZ w g3 uav user := by
  unfold userPathLossDerivZ; rw [dist3D_reflectZ, distHoriz_reflectZ_left, distHoriz_reflectZ_right]
  simp only [reflectZ]; ring
/-- Reflecting the user across $z = 0.5 z_b$ negates `userPathLossDerivZ` at the midplane. -/
theorem userPathLossDerivZ_mid_reflectZ (z_b x_UAV y_UAV : ℝ) (user : ℝ × ℝ × ℝ) :
    userPathLossDerivZ w g3 (x_UAV, y_UAV, 0.5 * z_b) (reflectZ z_b user) =
      -userPathLossDerivZ w g3 (x_UAV, y_UAV, 0.5 * z_b) user := by
  simpa only [reflectZ_mid] using
    userPathLossDerivZ_reflectZ w g3 z_b (x_UAV, y_UAV, 0.5 * z_b) user
/-- Total path loss is invariant under `reflectZ z_b` for $z$-symmetric users. -/
theorem uavTotalPathLoss_reflectZ (z_b : ℝ) {users : Fin M → ℝ × ℝ × ℝ} {d2D : Fin M → ℝ}
    {σ : Fin M ≃ Fin M} (hSym : IsZSymmetricUsers z_b users σ)
    (hd2D : ∀ i : Fin M, d2D (σ i) = d2D i) (uav : ℝ × ℝ × ℝ) :
    uavTotalPathLoss w f_Ghz g1 g2 g3 g4 users d2D (reflectZ z_b uav) =
      uavTotalPathLoss w f_Ghz g1 g2 g3 g4 users d2D uav := by
  simp only [uavTotalPathLoss_def, totalPathLoss_def]; rw [← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hSym i, hd2D i, userPathLoss_reflectZ]
/-- `ituUavTotalPathLoss` is invariant under `reflectZ z_b` for $z$-symmetric users. -/
theorem ituUavTotalPathLoss_reflectZ (z_b : ℝ) {users : Fin M → ℝ × ℝ × ℝ} {σ : Fin M ≃ Fin M}
    (hSym : IsZSymmetricUsers z_b users σ) (uav : ℝ × ℝ × ℝ) :
    ituUavTotalPathLoss users (reflectZ z_b uav) = ituUavTotalPathLoss users uav := by
  rw [ituUavTotalPathLoss_eq_uavTotalPathLoss, ituUavTotalPathLoss_eq_uavTotalPathLoss]
  exact uavTotalPathLoss_reflectZ _ _ _ _ _ _ z_b hSym
    (fun i ↦ by rw [hSym i, indoorDist2D_reflectZ]) uav
/-- For $z$-symmetric users, $\mathrm{d} L_{\mathrm{Total}} / \mathrm{d} z_{\mathrm{UAV}} = 0$
at $0.5 z_b$. -/
theorem totalPathLossDerivZ_mid_eq_zero (z_b x_UAV y_UAV : ℝ) {users : Fin M → ℝ × ℝ × ℝ}
    {σ : Fin M ≃ Fin M} (hSym : IsZSymmetricUsers z_b users σ) :
    totalPathLossDerivZ w g3 users (x_UAV, y_UAV, 0.5 * z_b) = 0 := by
  have hsum : totalPathLossDerivZ w g3 users (x_UAV, y_UAV, 0.5 * z_b) =
      -totalPathLossDerivZ w g3 users (x_UAV, y_UAV, 0.5 * z_b) := by
    unfold totalPathLossDerivZ; conv_lhs => rw [← Equiv.sum_comp σ]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hSym i, userPathLossDerivZ_mid_reflectZ]
  linarith
/-- Unconditional $z$-midplane stationarity of total path loss for $z$-symmetric users. -/
theorem hasDerivAt_uavTotalPathLoss_z_mid (z_b x_UAV y_UAV : ℝ) {users : Fin M → ℝ × ℝ × ℝ}
    (d2D : Fin M → ℝ) {σ : Fin M ≃ Fin M} (hSym : IsZSymmetricUsers z_b users σ)
    (hd : ∀ i : Fin M, dist3D (x_UAV, y_UAV, 0.5 * z_b) (users i) ≠ 0) :
    HasDerivAt (fun z ↦ uavTotalPathLoss w f_Ghz g1 g2 g3 g4 users d2D (x_UAV, y_UAV, z))
      0 (0.5 * z_b) := by
  rw [← totalPathLossDerivZ_mid_eq_zero w g3 z_b x_UAV y_UAV hSym]
  exact hasDerivAt_uavTotalPathLoss_z w f_Ghz g1 g2 g3 g4 users d2D hd
/-- Unconditional $z$-midplane stationarity of total transmit power for $z$-symmetric users. -/
theorem hasDerivAt_totalTransmitPower_z_mid (v B N z_b x_UAV y_UAV : ℝ) {users : Fin M → ℝ × ℝ × ℝ}
    (d2D : Fin M → ℝ) {σ : Fin M ≃ Fin M} (hSym : IsZSymmetricUsers z_b users σ)
    (hd : ∀ i : Fin M, dist3D (x_UAV, y_UAV, 0.5 * z_b) (users i) ≠ 0) :
    HasDerivAt (fun z ↦ totalTransmitPower v B M N
        (fun i ↦ userPathLoss w f_Ghz g1 g2 g3 g4 (x_UAV, y_UAV, z) (users i) (d2D i)))
      0 (0.5 * z_b) := by
  have hmul := (hasDerivAt_uavTotalPathLoss_z_mid w f_Ghz g1 g2 g3 g4 z_b x_UAV y_UAV d2D hSym
    hd).const_mul ((2 ^ (v * (M : ℝ) / B) - 1) * N)
  rw [mul_zero] at hmul; convert hmul using 1; ext z
  rw [totalTransmitPower_eq_const_mul_totalPathLoss, uavTotalPathLoss_def]

/-! ### Partial Derivative in $y_{\mathrm{UAV}}$ and Midplane Stationarity -/

/-- Partial derivative $\partial L_i / \partial y_{\mathrm{UAV}}$ of single-user path loss. -/
noncomputable def userPathLossDerivY (uav user : ℝ × ℝ × ℝ) : ℝ :=
  (w / Real.log 10) * (-(user.2.1 - uav.2.1) / dist3D uav user ^ 2) + 2 * g3 *
    (1 - distHoriz uav user / dist3D uav user) *
      (((user.2.1 - uav.2.1) * dist3D uav user * (distHoriz uav user)⁻¹ / dist3D uav user ^ 2) -
        (distHoriz uav user * (user.2.1 - uav.2.1) * (dist3D uav user)⁻¹ / dist3D uav user ^ 2))
/-- Unfolding lemma for `userPathLossDerivY`. -/
theorem userPathLossDerivY_def (uav user : ℝ × ℝ × ℝ) : userPathLossDerivY w g3 uav user =
    (w / Real.log 10) * (-(user.2.1 - uav.2.1) / dist3D uav user ^ 2) + 2 * g3 *
      (1 - distHoriz uav user / dist3D uav user) *
        (((user.2.1 - uav.2.1) * dist3D uav user * (distHoriz uav user)⁻¹ / dist3D uav user ^ 2) -
          (distHoriz uav user * (user.2.1 - uav.2.1) * (dist3D uav user)⁻¹ /
            dist3D uav user ^ 2)) := by rfl
/-- Total partial derivative $\mathrm{d} L_{\mathrm{Total}} / \mathrm{d} y_{\mathrm{UAV}}$. -/
noncomputable def totalPathLossDerivY (users : Fin M → ℝ × ℝ × ℝ) (uav : ℝ × ℝ × ℝ) : ℝ :=
  ∑ i : Fin M, userPathLossDerivY w g3 uav (users i)
/-- Unfolding lemma for `totalPathLossDerivY`. -/
theorem totalPathLossDerivY_def (users : Fin M → ℝ × ℝ × ℝ) (uav : ℝ × ℝ × ℝ) :
    totalPathLossDerivY w g3 users uav =
      ∑ i : Fin M, userPathLossDerivY w g3 uav (users i) := by rfl
/-- Derivative of `distHoriz (uav.1, y, uav.2.2) user` with respect to $y$ at `uav.2.1`. -/
theorem hasDerivAt_distHoriz_y {uav user : ℝ × ℝ × ℝ} (hH : distHoriz uav user ≠ 0) :
    HasDerivAt (fun y ↦ distHoriz (uav.1, y, uav.2.2) user)
      ((uav.2.1 - user.2.1) / distHoriz uav user) uav.2.1 := by
  have hsq : (uav.2.1 - user.2.1) ^ 2 + (uav.1 - user.1) ^ 2 ≠ 0 := by
    rw [add_comm, ← sq_distHoriz]; exact pow_ne_zero 2 hH
  convert hasDerivAt_sqrt_sq_add uav.2.1 user.2.1 _ hsq using 1
  all_goals (try ext y); simp only [distHoriz_def, add_comm]
/-- Derivative of `dist3D (uav.1, y, uav.2.2) user` with respect to $y$ at `uav.2.1`. -/
theorem hasDerivAt_dist3D_y {uav user : ℝ × ℝ × ℝ} (hd : dist3D uav user ≠ 0) :
    HasDerivAt (fun y ↦ dist3D (uav.1, y, uav.2.2) user)
      ((uav.2.1 - user.2.1) / dist3D uav user) uav.2.1 := by
  have hsq : (uav.2.1 - user.2.1) ^ 2 + ((uav.1 - user.1) ^ 2 + (uav.2.2 - user.2.2) ^ 2) ≠ 0 := by
    rw [show (uav.2.1 - user.2.1) ^ 2 + ((uav.1 - user.1) ^ 2 + (uav.2.2 - user.2.2) ^ 2) =
      (uav.1 - user.1) ^ 2 + (uav.2.1 - user.2.1) ^ 2 + (uav.2.2 - user.2.2) ^ 2 by ring,
      ← sq_dist3D]; exact pow_ne_zero 2 hd
  convert hasDerivAt_sqrt_sq_add uav.2.1 user.2.1 _ hsq using 1
  · ext y; simp only [dist3D_def]; congr 1; ring
  · simp only [dist3D_def]; congr 2; ring
/-- Single-user path loss has $y$-derivative `userPathLossDerivY` when `0 < distHoriz`. -/
theorem hasDerivAt_userPathLoss_y (d2D : ℝ) {uav user : ℝ × ℝ × ℝ} (hH : 0 < distHoriz uav user) :
    HasDerivAt (fun y ↦ userPathLoss w f_Ghz g1 g2 g3 g4 (uav.1, y, uav.2.2) user d2D)
      (userPathLossDerivY w g3 uav user) uav.2.1 := by
  have hd_ne : dist3D uav user ≠ 0 := ne_of_gt (dist3D_pos_of_distHoriz_pos hH)
  have h := hasDerivAt_userPathLoss_of_coord w f_Ghz g1 g2 g3 g4 d2D uav.2.1
    ((uav.2.1 - user.2.1) / distHoriz uav user) ((uav.2.1 - user.2.1) / dist3D uav user)
    (fun y ↦ (uav.1, y, uav.2.2)) user (by simpa only [Prod.mk.eta] using hd_ne)
    (hasDerivAt_distHoriz_y (ne_of_gt hH)) (hasDerivAt_dist3D_y hd_ne)
  rw [userPathLossDerivY_def]; convert h using 1; simp only [Prod.mk.eta]; ring
/-- Total path loss has $y$-derivative `totalPathLossDerivY` when `0 < distHoriz` for all users. -/
theorem hasDerivAt_uavTotalPathLoss_y (users : Fin M → ℝ × ℝ × ℝ) (d2D : Fin M → ℝ)
    {uav : ℝ × ℝ × ℝ} (hH : ∀ i : Fin M, 0 < distHoriz uav (users i)) :
    HasDerivAt (fun y ↦ uavTotalPathLoss w f_Ghz g1 g2 g3 g4 users d2D (uav.1, y, uav.2.2))
      (totalPathLossDerivY w g3 users uav) uav.2.1 := by
  simp only [uavTotalPathLoss_def, totalPathLoss_def, totalPathLossDerivY_def]
  exact HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_userPathLoss_y w f_Ghz g1 g2 g3 g4 (d2D i) (hH i)
/-- Under `reflectY y_b` on both UAV and user, `userPathLossDerivY` negates. -/
@[simp] theorem userPathLossDerivY_reflectY (y_b : ℝ) (uav user : ℝ × ℝ × ℝ) :
    userPathLossDerivY w g3 (reflectY y_b uav) (reflectY y_b user) =
      -userPathLossDerivY w g3 uav user := by
  unfold userPathLossDerivY; rw [dist3D_reflectY, distHoriz_reflectY]; simp only [reflectY]; ring
/-- Reflecting the user across $y = 0.5 y_b$ negates `userPathLossDerivY` at the midplane. -/
theorem userPathLossDerivY_mid_reflectY (y_b x_UAV z_UAV : ℝ) (user : ℝ × ℝ × ℝ) :
    userPathLossDerivY w g3 (x_UAV, 0.5 * y_b, z_UAV) (reflectY y_b user) =
      -userPathLossDerivY w g3 (x_UAV, 0.5 * y_b, z_UAV) user := by
  simpa only [reflectY_mid] using
    userPathLossDerivY_reflectY w g3 y_b (x_UAV, 0.5 * y_b, z_UAV) user
/-- Total path loss is invariant under `reflectY y_b` for $y$-symmetric users. -/
theorem uavTotalPathLoss_reflectY (y_b : ℝ) {users : Fin M → ℝ × ℝ × ℝ} {d2D : Fin M → ℝ}
    {σ : Fin M ≃ Fin M} (hSym : IsYSymmetricUsers y_b users σ)
    (hd2D : ∀ i : Fin M, d2D (σ i) = d2D i) (uav : ℝ × ℝ × ℝ) :
    uavTotalPathLoss w f_Ghz g1 g2 g3 g4 users d2D (reflectY y_b uav) =
      uavTotalPathLoss w f_Ghz g1 g2 g3 g4 users d2D uav := by
  simp only [uavTotalPathLoss_def, totalPathLoss_def]; rw [← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hSym i, hd2D i, userPathLoss_reflectY]
/-- `ituUavTotalPathLoss` is invariant under `reflectY y_b` for $y$-symmetric users. -/
theorem ituUavTotalPathLoss_reflectY (y_b : ℝ) {users : Fin M → ℝ × ℝ × ℝ} {σ : Fin M ≃ Fin M}
    (hSym : IsYSymmetricUsers y_b users σ) (uav : ℝ × ℝ × ℝ) :
    ituUavTotalPathLoss users (reflectY y_b uav) = ituUavTotalPathLoss users uav := by
  rw [ituUavTotalPathLoss_eq_uavTotalPathLoss, ituUavTotalPathLoss_eq_uavTotalPathLoss]
  exact uavTotalPathLoss_reflectY _ _ _ _ _ _ y_b hSym
    (fun i ↦ by rw [hSym i, indoorDist2D_reflectY]) uav
/-- For $y$-symmetric users, $\mathrm{d} L_{\mathrm{Total}} / \mathrm{d} y_{\mathrm{UAV}} = 0$
at $0.5 y_b$. -/
theorem totalPathLossDerivY_mid_eq_zero (y_b x_UAV z_UAV : ℝ) {users : Fin M → ℝ × ℝ × ℝ}
    {σ : Fin M ≃ Fin M} (hSym : IsYSymmetricUsers y_b users σ) :
    totalPathLossDerivY w g3 users (x_UAV, 0.5 * y_b, z_UAV) = 0 := by
  have hsum : totalPathLossDerivY w g3 users (x_UAV, 0.5 * y_b, z_UAV) =
      -totalPathLossDerivY w g3 users (x_UAV, 0.5 * y_b, z_UAV) := by
    unfold totalPathLossDerivY; conv_lhs => rw [← Equiv.sum_comp σ]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hSym i, userPathLossDerivY_mid_reflectY]
  linarith
/-- Unconditional $y$-midplane stationarity of total path loss for $y$-symmetric users. -/
theorem hasDerivAt_uavTotalPathLoss_y_mid (y_b x_UAV z_UAV : ℝ) {users : Fin M → ℝ × ℝ × ℝ}
    (d2D : Fin M → ℝ) {σ : Fin M ≃ Fin M} (hSym : IsYSymmetricUsers y_b users σ)
    (hH : ∀ i : Fin M, 0 < distHoriz (x_UAV, 0.5 * y_b, z_UAV) (users i)) :
    HasDerivAt (fun y ↦ uavTotalPathLoss w f_Ghz g1 g2 g3 g4 users d2D (x_UAV, y, z_UAV))
      0 (0.5 * y_b) := by
  rw [← totalPathLossDerivY_mid_eq_zero w g3 y_b x_UAV z_UAV hSym]
  exact hasDerivAt_uavTotalPathLoss_y w f_Ghz g1 g2 g3 g4 users d2D hH
/-- Unconditional $y$-midplane stationarity of total transmit power for $y$-symmetric users. -/
theorem hasDerivAt_totalTransmitPower_y_mid (v B N y_b x_UAV z_UAV : ℝ) {users : Fin M → ℝ × ℝ × ℝ}
    (d2D : Fin M → ℝ) {σ : Fin M ≃ Fin M} (hSym : IsYSymmetricUsers y_b users σ)
    (hH : ∀ i : Fin M, 0 < distHoriz (x_UAV, 0.5 * y_b, z_UAV) (users i)) :
    HasDerivAt (fun y ↦ totalTransmitPower v B M N
        (fun i ↦ userPathLoss w f_Ghz g1 g2 g3 g4 (x_UAV, y, z_UAV) (users i) (d2D i)))
      0 (0.5 * y_b) := by
  have hmul := (hasDerivAt_uavTotalPathLoss_y_mid w f_Ghz g1 g2 g3 g4 y_b x_UAV z_UAV d2D hSym
    hH).const_mul ((2 ^ (v * (M : ℝ) / B) - 1) * N)
  rw [mul_zero] at hmul; convert hmul using 1; ext y
  rw [totalTransmitPower_eq_const_mul_totalPathLoss, uavTotalPathLoss_def]

/-! ### Convexity and Geometric Stand-Off Global Minimization Theorems -/

/-- Symmetry-plus-convexity global optimality in $z_{\mathrm{UAV}}$ at $0.5 z_b$. -/
theorem uavTotalPathLoss_midZ_le_of_convexOn (z_b x_UAV y_UAV z : ℝ) {users : Fin M → ℝ × ℝ × ℝ}
    {d2D : Fin M → ℝ} {σ : Fin M ≃ Fin M} {S : Set ℝ} (hSym : IsZSymmetricUsers z_b users σ)
    (hd2D : ∀ i : Fin M, d2D (σ i) = d2D i) (hConv : ConvexOn ℝ S
      (fun z' ↦ uavTotalPathLoss w f_Ghz g1 g2 g3 g4 users d2D (x_UAV, y_UAV, z')))
    (hz : z ∈ S) (hz' : z_b - z ∈ S) :
    uavTotalPathLoss w f_Ghz g1 g2 g3 g4 users d2D (x_UAV, y_UAV, 0.5 * z_b) ≤
      uavTotalPathLoss w f_Ghz g1 g2 g3 g4 users d2D (x_UAV, y_UAV, z) := by
  have hmid := hConv.2 hz hz' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hrefl := uavTotalPathLoss_reflectZ w f_Ghz g1 g2 g3 g4 z_b hSym hd2D (x_UAV, y_UAV, z)
  dsimp only at hmid; simp only [reflectZ_apply] at hrefl
  rw [show (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • (z_b - z) = 0.5 * z_b by simp; ring, hrefl] at hmid
  simp only [smul_eq_mul] at hmid; linarith
/-- Symmetry-plus-convexity global optimality in $y_{\mathrm{UAV}}$ at $0.5 y_b$. -/
theorem uavTotalPathLoss_midY_le_of_convexOn (y_b x_UAV y z_UAV : ℝ) {users : Fin M → ℝ × ℝ × ℝ}
    {d2D : Fin M → ℝ} {σ : Fin M ≃ Fin M} {S : Set ℝ} (hSym : IsYSymmetricUsers y_b users σ)
    (hd2D : ∀ i : Fin M, d2D (σ i) = d2D i) (hConv : ConvexOn ℝ S
      (fun y' ↦ uavTotalPathLoss w f_Ghz g1 g2 g3 g4 users d2D (x_UAV, y', z_UAV)))
    (hy : y ∈ S) (hy' : y_b - y ∈ S) :
    uavTotalPathLoss w f_Ghz g1 g2 g3 g4 users d2D (x_UAV, 0.5 * y_b, z_UAV) ≤
      uavTotalPathLoss w f_Ghz g1 g2 g3 g4 users d2D (x_UAV, y, z_UAV) := by
  have hmid := hConv.2 hy hy' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hrefl := uavTotalPathLoss_reflectY w f_Ghz g1 g2 g3 g4 y_b hSym hd2D (x_UAV, y, z_UAV)
  dsimp only at hmid; simp only [reflectY_apply] at hrefl
  rw [show (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (y_b - y) = 0.5 * y_b by simp; ring, hrefl] at hmid
  simp only [smul_eq_mul] at hmid; linarith
/-- Second partial derivative $\partial^2 L_i / \partial z_{\mathrm{UAV}}^2$. -/
noncomputable def userPathLossSecondDerivZ (uav user : ℝ × ℝ × ℝ) : ℝ :=
  (w / Real.log 10) *
      ((distHoriz uav user ^ 2 - (uav.2.2 - user.2.2) ^ 2) / dist3D uav user ^ 4) +
    2 * g3 * (distHoriz uav user * (dist3D uav user - distHoriz uav user) *
      (4 * distHoriz uav user ^ 2 + distHoriz uav user * dist3D uav user -
        2 * dist3D uav user ^ 2) / dist3D uav user ^ 6)
/-- Unfolding lemma for `userPathLossSecondDerivZ`. -/
theorem userPathLossSecondDerivZ_def (uav user : ℝ × ℝ × ℝ) :
    userPathLossSecondDerivZ w g3 uav user =
      (w / Real.log 10) *
          ((distHoriz uav user ^ 2 - (uav.2.2 - user.2.2) ^ 2) / dist3D uav user ^ 4) +
        2 * g3 * (distHoriz uav user * (dist3D uav user - distHoriz uav user) *
          (4 * distHoriz uav user ^ 2 + distHoriz uav user * dist3D uav user -
            2 * dist3D uav user ^ 2) / dist3D uav user ^ 6) := by rfl
/-- `userPathLossDerivZ` has $z$-derivative `userPathLossSecondDerivZ` when `0 < distHoriz`. -/
theorem hasDerivAt_userPathLossDerivZ {uav user : ℝ × ℝ × ℝ} (hH : 0 < distHoriz uav user) :
    HasDerivAt (fun z ↦ userPathLossDerivZ w g3 (uav.1, uav.2.1, z) user)
      (userPathLossSecondDerivZ w g3 uav user) uav.2.2 := by
  have hr_ne : dist3D uav user ≠ 0 := ne_of_gt (dist3D_pos_of_distHoriz_pos hH)
  have hr2 : dist3D uav user ^ 2 = distHoriz uav user ^ 2 + (uav.2.2 - user.2.2) ^ 2 := by
    rw [sq_dist3D, sq_distHoriz]
  have hr := hasDerivAt_dist3D_z hr_ne
  have ht : HasDerivAt (fun z : ℝ ↦ z - user.2.2) 1 uav.2.2 :=
    (hasDerivAt_id uav.2.2).sub_const user.2.2
  have h1 : HasDerivAt (fun z ↦ (z - user.2.2) / dist3D (uav.1, uav.2.1, z) user ^ 2)
      ((distHoriz uav user ^ 2 - (uav.2.2 - user.2.2) ^ 2) / dist3D uav user ^ 4) uav.2.2 := by
    convert ht.div (hr.pow 2) (pow_ne_zero 2 hr_ne) using 1
    simp only [Pi.pow_apply, Prod.mk.eta, Nat.cast_ofNat]
    field_simp [hr_ne]; linear_combination -dist3D uav user * hr2
  have h2 : HasDerivAt (fun z ↦ (1 - distHoriz uav user / dist3D (uav.1, uav.2.1, z) user) *
        (distHoriz uav user * (z - user.2.2) / dist3D (uav.1, uav.2.1, z) user ^ 3))
      (distHoriz uav user * (dist3D uav user - distHoriz uav user) *
        (4 * distHoriz uav user ^ 2 + distHoriz uav user * dist3D uav user -
          2 * dist3D uav user ^ 2) / dist3D uav user ^ 6) uav.2.2 := by
    convert (((hasDerivAt_const uav.2.2 (distHoriz uav user)).div hr hr_ne).const_sub 1).mul
      ((ht.const_mul (distHoriz uav user)).div (hr.pow 3) (pow_ne_zero 3 hr_ne)) using 1
    simp only [Pi.pow_apply, Pi.div_apply, Prod.mk.eta, Nat.cast_ofNat]; field_simp [hr_ne]
    linear_combination (4 * distHoriz uav user * dist3D uav user ^ 2 -
      3 * dist3D uav user ^ 3) * hr2
  rw [userPathLossSecondDerivZ_def]
  convert (h1.const_mul (w / Real.log 10)).add (h2.const_mul (2 * g3)) using 1
  ext z; rw [Pi.add_apply, userPathLossDerivZ_def, show distHoriz (uav.1, uav.2.1, z) user =
    distHoriz uav user by rw [distHoriz_def, distHoriz_def]]; ring
/-- `userPathLossSecondDerivZ` is nonnegative when $w, g_3 \ge 0$ and $|z - z_i| \le d_{H,i}$. -/
theorem userPathLossSecondDerivZ_nonneg {w g3 : ℝ} {uav user : ℝ × ℝ × ℝ}
    (hw : 0 ≤ w) (hg3 : 0 ≤ g3) (hH : 0 < distHoriz uav user)
    (hab : |uav.2.2 - user.2.2| ≤ distHoriz uav user) :
    0 ≤ userPathLossSecondDerivZ w g3 uav user := by
  rw [userPathLossSecondDerivZ_def]
  have hr_pos := dist3D_pos_of_distHoriz_pos hH; have hH_le := distHoriz_le_dist3D uav user
  have ht2 : (uav.2.2 - user.2.2) ^ 2 ≤ distHoriz uav user ^ 2 := by
    rw [← sq_abs (uav.2.2 - user.2.2)]
    exact sq_le_sq' (by linarith [abs_nonneg (uav.2.2 - user.2.2)]) hab
  have hr2 : dist3D uav user ^ 2 = distHoriz uav user ^ 2 + (uav.2.2 - user.2.2) ^ 2 := by
    rw [sq_dist3D, sq_distHoriz]
  refine add_nonneg (mul_nonneg (div_nonneg hw (le_of_lt (Real.log_pos (by norm_num))))
    (div_nonneg (by linarith) (by positivity))) (mul_nonneg (by linarith) (div_nonneg
    (mul_nonneg (mul_nonneg (le_of_lt hH) (by linarith)) (by nlinarith)) (by positivity)))
/-- Single-user path loss is convex in $z_{\mathrm{UAV}}$ on $[z_i - d_{H,i}, z_i + d_{H,i}]$. -/
theorem convexOn_userPathLoss_z_of_abs_sub_le_distHoriz (d2D x_UAV y_UAV : ℝ) (user : ℝ × ℝ × ℝ)
    (hw : 0 ≤ w) (hg3 : 0 ≤ g3) (hH : 0 < distHoriz (x_UAV, y_UAV, 0) user) :
    ConvexOn ℝ (Set.Icc (user.2.2 - distHoriz (x_UAV, y_UAV, 0) user)
        (user.2.2 + distHoriz (x_UAV, y_UAV, 0) user))
      (fun z ↦ userPathLoss w f_Ghz g1 g2 g3 g4 (x_UAV, y_UAV, z) user d2D) := by
  have hHz : ∀ z : ℝ, distHoriz (x_UAV, y_UAV, z) user = distHoriz (x_UAV, y_UAV, 0) user :=
    fun _ ↦ by rw [distHoriz_def, distHoriz_def]
  have hH_pos : ∀ z : ℝ, 0 < distHoriz (x_UAV, y_UAV, z) user := fun z ↦ by rw [hHz]; exact hH
  have hf' : ∀ z : ℝ, HasDerivAt
      (fun t ↦ userPathLoss w f_Ghz g1 g2 g3 g4 (x_UAV, y_UAV, t) user d2D)
      (userPathLossDerivZ w g3 (x_UAV, y_UAV, z) user) z := fun z ↦
    hasDerivAt_userPathLoss_z w f_Ghz g1 g2 g3 g4 d2D
      (ne_of_gt (dist3D_pos_of_distHoriz_pos (hH_pos z)))
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (fun z _ ↦ (hf' z).continuousAt.continuousWithinAt) (fun z _ ↦ (hf' z).hasDerivWithinAt)
    (fun z _ ↦ (hasDerivAt_userPathLossDerivZ w g3 (hH_pos z)).hasDerivWithinAt) fun z hz ↦ ?_
  have hm := interior_subset hz; refine userPathLossSecondDerivZ_nonneg hw hg3 (hH_pos z) ?_
  rw [hHz, abs_le]; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
/-- Total path loss is convex in $z_{\mathrm{UAV}}$ on $[0, z_b]$ when $d_{H,i} \ge z_b$. -/
theorem convexOn_uavTotalPathLoss_z_of_distHoriz_ge (z_b x_UAV y_UAV : ℝ)
    (users : Fin M → ℝ × ℝ × ℝ) (d2D : Fin M → ℝ) (hw : 0 ≤ w) (hg3 : 0 ≤ g3)
    (hUsersZ : ∀ i : Fin M, 0 ≤ (users i).2.2 ∧ (users i).2.2 ≤ z_b)
    (hH_pos : ∀ i : Fin M, 0 < distHoriz (x_UAV, y_UAV, 0) (users i))
    (hH_ge : ∀ i : Fin M, z_b ≤ distHoriz (x_UAV, y_UAV, 0) (users i)) :
    ConvexOn ℝ (Set.Icc 0 z_b)
      (fun z ↦ uavTotalPathLoss w f_Ghz g1 g2 g3 g4 users d2D (x_UAV, y_UAV, z)) := by
  have hterm : ∀ i : Fin M, ConvexOn ℝ (Set.Icc 0 z_b)
      (fun z ↦ userPathLoss w f_Ghz g1 g2 g3 g4 (x_UAV, y_UAV, z) (users i) (d2D i)) := fun i ↦
    (convexOn_userPathLoss_z_of_abs_sub_le_distHoriz w f_Ghz g1 g2 g3 g4 (d2D i)
      x_UAV y_UAV (users i) hw hg3 (hH_pos i)).subset (fun z hz ↦
        ⟨by linarith [(hUsersZ i).2, hH_ge i, hz.1], by linarith [(hUsersZ i).1, hH_ge i, hz.2]⟩)
      (convex_Icc 0 z_b)
  refine ⟨convex_Icc 0 z_b, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [uavTotalPathLoss_def, totalPathLoss_def, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by simpa only [smul_eq_mul] using (hterm i).2 hx hy ha hb hab
/-- Stand-off global minimization: $0.5 z_b$ minimizes `uavTotalPathLoss` when $d_{H,i} \ge z_b$.
-/
theorem uavTotalPathLoss_midZ_le_of_distHoriz_ge (z_b x_UAV y_UAV z : ℝ)
    {users : Fin M → ℝ × ℝ × ℝ} {d2D : Fin M → ℝ} {σ : Fin M ≃ Fin M} (hw : 0 ≤ w) (hg3 : 0 ≤ g3)
    (hUsersZ : ∀ i : Fin M, 0 ≤ (users i).2.2 ∧ (users i).2.2 ≤ z_b)
    (hH_pos : ∀ i : Fin M, 0 < distHoriz (x_UAV, y_UAV, 0) (users i))
    (hH_ge : ∀ i : Fin M, z_b ≤ distHoriz (x_UAV, y_UAV, 0) (users i))
    (hSym : IsZSymmetricUsers z_b users σ) (hd2D : ∀ i : Fin M, d2D (σ i) = d2D i)
    (hz : z ∈ Set.Icc 0 z_b) :
    uavTotalPathLoss w f_Ghz g1 g2 g3 g4 users d2D (x_UAV, y_UAV, 0.5 * z_b) ≤
      uavTotalPathLoss w f_Ghz g1 g2 g3 g4 users d2D (x_UAV, y_UAV, z) :=
  uavTotalPathLoss_midZ_le_of_convexOn w f_Ghz g1 g2 g3 g4 z_b x_UAV y_UAV z hSym hd2D
    (convexOn_uavTotalPathLoss_z_of_distHoriz_ge w f_Ghz g1 g2 g3 g4 z_b x_UAV y_UAV users d2D
      hw hg3 hUsersZ hH_pos hH_ge) hz ⟨by linarith [hz.2], by linarith [hz.1]⟩
/-- ITU-R M.2135 stand-off corollary: $0.5 z_b$ minimizes `ituUavTotalPathLoss` when
$x_{\mathrm{UAV}} \le -z_b$. -/
theorem ituUavTotalPathLoss_midZ_le_of_x_le_neg_height (x_b y_b z_b x_UAV y_UAV z : ℝ)
    {users : Fin M → ℝ × ℝ × ℝ} {σ : Fin M ≃ Fin M} (hz_b : 0 < z_b)
    (hBox : ∀ i : Fin M, users i ∈ buildingBox x_b y_b z_b)
    (hSym : IsZSymmetricUsers z_b users σ) (hx : x_UAV ≤ -z_b) (hz : z ∈ Set.Icc 0 z_b) :
    ituUavTotalPathLoss users (x_UAV, y_UAV, 0.5 * z_b) ≤
      ituUavTotalPathLoss users (x_UAV, y_UAV, z) := by
  rw [ituUavTotalPathLoss_eq_uavTotalPathLoss, ituUavTotalPathLoss_eq_uavTotalPathLoss]
  have hH_ge : ∀ i : Fin M, z_b ≤ distHoriz (x_UAV, y_UAV, 0) (users i) := fun i ↦ by
    have hxi := (mem_buildingBox_iff.mp (hBox i)).1.1
    rw [distHoriz_def]; refine Real.le_sqrt_of_sq_le ?_
    have hsq : z_b ^ 2 ≤ (x_UAV - (users i).1) ^ 2 := by nlinarith
    linarith [sq_nonneg (y_UAV - (users i).2.1)]
  exact uavTotalPathLoss_midZ_le_of_distHoriz_ge ituW ituFreqGhz ituG1 ituG2 ituG3 ituG4 z_b
    x_UAV y_UAV z (le_of_lt ituW_pos) (le_of_lt ituG3_pos)
    (fun i ↦ (mem_buildingBox_iff.mp (hBox i)).2.2) (fun i ↦ lt_of_lt_of_le hz_b (hH_ge i))
    hH_ge hSym (fun i ↦ by rw [hSym i, indoorDist2D_reflectZ]) hz
/-- Stand-off global minimization for `totalTransmitPower` over $z \in [0, z_b]$. -/
theorem totalTransmitPower_midZ_le_of_distHoriz_ge (v B N z_b x_UAV y_UAV z : ℝ)
    {users : Fin M → ℝ × ℝ × ℝ} {d2D : Fin M → ℝ} {σ : Fin M ≃ Fin M} (hv : 0 ≤ v) (hB : 0 < B)
    (hN : 0 ≤ N) (hw : 0 ≤ w) (hg3 : 0 ≤ g3)
    (hUsersZ : ∀ i : Fin M, 0 ≤ (users i).2.2 ∧ (users i).2.2 ≤ z_b)
    (hH_pos : ∀ i : Fin M, 0 < distHoriz (x_UAV, y_UAV, 0) (users i))
    (hH_ge : ∀ i : Fin M, z_b ≤ distHoriz (x_UAV, y_UAV, 0) (users i))
    (hSym : IsZSymmetricUsers z_b users σ) (hd2D : ∀ i : Fin M, d2D (σ i) = d2D i)
    (hz : z ∈ Set.Icc 0 z_b) :
    totalTransmitPower v B M N
        (fun i ↦ userPathLoss w f_Ghz g1 g2 g3 g4 (x_UAV, y_UAV, 0.5 * z_b) (users i) (d2D i)) ≤
      totalTransmitPower v B M N
        (fun i ↦ userPathLoss w f_Ghz g1 g2 g3 g4 (x_UAV, y_UAV, z) (users i) (d2D i)) := by
  rw [totalTransmitPower_eq_const_mul_totalPathLoss, totalTransmitPower_eq_const_mul_totalPathLoss]
  have h1 : (1 : ℝ) ≤ 2 ^ (v * (M : ℝ) / B) := Real.one_le_rpow (by norm_num) (by positivity)
  exact mul_le_mul_of_nonneg_left (uavTotalPathLoss_midZ_le_of_distHoriz_ge w f_Ghz g1 g2 g3 g4
    z_b x_UAV y_UAV z hw hg3 hUsersZ hH_pos hH_ge hSym hd2D hz) (mul_nonneg (by linarith) hN)

end PathLossParams

end Papers.arxiv_1705_09770

end
